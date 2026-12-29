//! Runs compiled functions natively, to confirm what the solver claims.
//!
//! Work happens in a separate helper process (this same program, started with
//! `RUN_COMMAND`), which forks once per input. A crash or abort there is a result,
//! not a failure of the checker.

use anyhow::{Context, Result, anyhow, bail};
use std::ffi::CString;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::process::{Command, Stdio};

pub const RUN_COMMAND: &str = "__run-native";
const PAGE: u64 = 4096;
/// Bytes a function may print.
const MAX_OUTPUT: u64 = 1 << 16;
const SECONDS_PER_INPUT: u32 = 2;
pub const MAX_ARGS: usize = 6;
pub const MAX_FLOATS: usize = 8;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Input {
    /// Register contents, already extended the way the callee expects.
    pub args: Vec<u64>,
    /// Bits of floating-point arguments, which travel in registers of their own.
    pub floats: Vec<u64>,
    /// The result is a floating-point number.
    pub float_result: bool,
    /// Caller memory to set up, and to read back afterwards.
    pub memory: Vec<(u64, u8)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Native {
    /// `output` holds the complete lines written to standard output.
    Returned { value: u64, memory: Vec<u8>, output: Vec<u8> },
    Aborted,
    Crashed(i32),
    TimedOut,
}

/// Runs `symbol` from a shared library on each input.
pub fn run(exe: &Path, lib: &Path, symbol: &str, inputs: &[Input]) -> Result<Vec<Native>> {
    let mut child = Command::new(exe)
        .args([RUN_COMMAND.as_ref(), lib.as_os_str(), symbol.as_ref()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .context("starting the native runner")?;
    let mut text = String::new();
    for i in inputs {
        let args: Vec<_> = i.args.iter().map(u64::to_string).collect();
        let mem: Vec<_> = i.memory.iter().map(|(a, b)| format!("{a}:{b}")).collect();
        let floats: Vec<_> = i.floats.iter().map(u64::to_string).collect();
        text += &format!("{} | {} | {} | {}\n", args.join(" "), floats.join(" "), i.float_result, mem.join(" "));
    }
    let mut stdin = child.stdin.take().unwrap();
    // Written from a thread: the runner answers while it is still being fed.
    let feeder = std::thread::spawn(move || stdin.write_all(text.as_bytes()));
    let out = child.wait_with_output()?;
    let _ = feeder.join();
    if !out.status.success() {
        bail!("{}", String::from_utf8_lossy(&out.stderr).trim());
    }
    let results: Vec<Native> =
        String::from_utf8(out.stdout)?.lines().map(parse_result).collect::<Option<_>>().ok_or_else(|| anyhow!("garbled runner output"))?;
    if results.len() != inputs.len() {
        bail!("native runner answered {} of {} inputs", results.len(), inputs.len());
    }
    Ok(results)
}

/// How many bytes follow, and then those.
fn bytes<'a>(w: &mut impl Iterator<Item = &'a str>) -> Option<Vec<u8>> {
    let n = w.next()?.parse().ok()?;
    (0..n).map(|_| w.next()?.parse().ok()).collect()
}

fn parse_result(line: &str) -> Option<Native> {
    let mut w = line.split(' ');
    Some(match w.next()? {
        "returned" => Native::Returned {
            value: w.next()?.parse().ok()?,
            memory: bytes(&mut w)?,
            output: bytes(&mut w)?,
        },
        "aborted" => Native::Aborted,
        "crashed" => Native::Crashed(w.next()?.parse().ok()?),
        "timeout" => Native::TimedOut,
        _ => return None,
    })
}

/// Entry point of the helper process.
pub fn runner_main(lib: &str, symbol: &str) -> Result<()> {
    let lib = CString::new(lib)?;
    let sym = CString::new(symbol)?;
    // SAFETY: both strings are valid and NUL terminated.
    let f = unsafe {
        let h = libc::dlopen(lib.as_ptr(), libc::RTLD_LAZY);
        if h.is_null() {
            bail!("cannot load the compiled library");
        }
        libc::dlsym(h, sym.as_ptr())
    };
    if f.is_null() {
        bail!("{symbol} is not exported by the compiled library");
    }
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text)?;
    let mut out = std::io::stdout().lock();
    for line in text.lines() {
        let parts: Vec<&str> = line.split('|').collect();
        let [args, floats, float_result, mem] = parts[..] else { bail!("bad input line") };
        let numbers = |s: &str| s.split_whitespace().map(str::parse).collect::<Result<Vec<u64>, _>>();
        let (args, floats, float_result) = (numbers(args)?, numbers(floats)?, float_result.trim() == "true");
        let memory = mem
            .split_whitespace()
            .map(|m| {
                let (a, b) = m.split_once(':').context("bad memory entry")?;
                Ok((a.parse()?, b.parse()?))
            })
            .collect::<Result<Vec<(u64, u8)>>>()?;
        writeln!(out, "{}", run_one(f, &Input { args, floats, float_result, memory })?)?;
    }
    Ok(())
}

fn run_one(f: *mut libc::c_void, input: &Input) -> Result<String> {
    if input.args.len() > MAX_ARGS || input.floats.len() > MAX_FLOATS {
        bail!("too many arguments");
    }
    // SAFETY: this process is single threaded, so the child may allocate. The
    // child only maps fresh pages, calls the function and exits.
    unsafe {
        let mut fds = [0; 2];
        if libc::pipe(fds.as_mut_ptr()) != 0 {
            bail!("pipe failed");
        }
        let text = libc::memfd_create(c"output".as_ptr(), 0);
        if text < 0 {
            bail!("cannot capture output");
        }
        let pid = libc::fork();
        if pid < 0 {
            bail!("fork failed");
        }
        if pid == 0 {
            libc::close(fds[0]);
            child(f, input, fds[1], text);
        }
        libc::close(fds[1]);
        let mut text: std::fs::File = std::os::fd::FromRawFd::from_raw_fd(text);
        let mut buf = vec![];
        let read = std::os::fd::FromRawFd::from_raw_fd(fds[0]);
        let mut read: std::fs::File = read;
        read.read_to_end(&mut buf)?;
        let mut status = 0;
        libc::waitpid(pid, &mut status, 0);
        if libc::WIFSIGNALED(status) {
            return Ok(match libc::WTERMSIG(status) {
                libc::SIGABRT | libc::SIGILL | libc::SIGTRAP => "aborted".into(),
                libc::SIGALRM => "timeout".into(),
                s => format!("crashed {s}"),
            });
        }
        if libc::WEXITSTATUS(status) != 0 || buf.len() != 8 + input.memory.len() {
            bail!("could not set up memory for the call");
        }
        let value = u64::from_le_bytes(buf[..8].try_into().unwrap());
        text.seek(SeekFrom::Start(0))?;
        let mut output = vec![];
        text.read_to_end(&mut output)?;
        // Some languages keep an unfinished line to themselves until they exit.
        output.truncate(output.iter().rposition(|b| *b == b'\n').map_or(0, |i| i + 1));
        let list = |bs: &[u8]| bs.iter().fold(format!(" {}", bs.len()), |s, b| s + &format!(" {b}"));
        Ok(format!("returned {value}{}{}", list(&buf[8..]), list(&output)))
    }
}

unsafe fn child(f: *mut libc::c_void, input: &Input, out: i32, text: i32) -> ! {
    unsafe {
        libc::alarm(SECONDS_PER_INPUT);
        // Crashing is an expected outcome: do not leave core dumps behind.
        libc::prctl(libc::PR_SET_DUMPABLE, 0, 0, 0, 0);
        let null = libc::open(c"/dev/null".as_ptr(), libc::O_WRONLY);
        libc::dup2(text, 1);
        let most = libc::rlimit { rlim_cur: MAX_OUTPUT, rlim_max: MAX_OUTPUT };
        libc::setrlimit(libc::RLIMIT_FSIZE, &most);
        libc::dup2(null, 2);
        let mut pages: Vec<u64> = input.memory.iter().map(|(a, _)| a / PAGE).collect();
        pages.sort_unstable();
        pages.dedup();
        for p in pages {
            let at = (p * PAGE) as *mut libc::c_void;
            let flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_FIXED_NOREPLACE;
            if libc::mmap(at, PAGE as usize, libc::PROT_READ | libc::PROT_WRITE, flags, -1, 0) != at {
                libc::_exit(1);
            }
        }
        for &(a, b) in &input.memory {
            (a as *mut u8).write_volatile(b);
        }
        // Unused registers are ignored by the callee under the C convention.
        type F<R> = unsafe extern "C" fn(u64, u64, u64, u64, u64, u64, f64, f64, f64, f64, f64, f64, f64, f64) -> R;
        let a = |i: usize| input.args.get(i).copied().unwrap_or(0);
        let x = |i: usize| f64::from_bits(input.floats.get(i).copied().unwrap_or(0));
        let value = if input.float_result {
            let f: F<f64> = std::mem::transmute(f);
            f(a(0), a(1), a(2), a(3), a(4), a(5), x(0), x(1), x(2), x(3), x(4), x(5), x(6), x(7)).to_bits()
        } else {
            let f: F<u64> = std::mem::transmute(f);
            f(a(0), a(1), a(2), a(3), a(4), a(5), x(0), x(1), x(2), x(3), x(4), x(5), x(6), x(7))
        };
        libc::fflush(std::ptr::null_mut());
        let mut buf = value.to_le_bytes().to_vec();
        buf.extend(input.memory.iter().map(|&(a, _)| (a as *const u8).read_volatile()));
        let n = libc::write(out, buf.as_ptr().cast(), buf.len());
        libc::_exit(i32::from(n != buf.len() as isize));
    }
}
