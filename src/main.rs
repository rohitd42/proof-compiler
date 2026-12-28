use anyhow::{Result, bail};
use clap::{Args, Parser, Subcommand};
use proof_compiler::equiv::{self, Options, Report, Side, Verdict};
use proof_compiler::languages::{Languages, Program};
use proof_compiler::{replay, suite};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

/// Check that functions written in two languages behave the same.
#[derive(Parser)]
#[command(version, about)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Compare functions from two source files.
    ///
    /// Exit code: 0 proved, 1 different, 2 unknown, 3 proved up to a loop bound,
    /// 64 usage or compile error. With several functions, the worst one counts.
    Check(CheckArgs),
    #[command(name = replay::RUN_COMMAND, hide = true)]
    RunNative { library: String, symbol: String },
}

#[derive(Args)]
struct CheckArgs {
    /// First source file.
    a: PathBuf,
    /// Second source file.
    b: PathBuf,
    /// Function to compare; NAME, or NAME_A=NAME_B when the names differ.
    /// Repeatable. Default: every function both files export.
    #[arg(long = "fn", value_name = "NAME")]
    functions: Vec<String>,
    /// Loop iterations to cover. Default: 8, then 65 if that might be enough for a
    /// full proof.
    #[arg(long)]
    unwind: Option<u32>,
    /// Seconds to spend on each function.
    #[arg(long, default_value_t = 30)]
    timeout: u64,
    /// Skip inputs for which either side is undefined.
    #[arg(long)]
    ignore_undefined: bool,
    /// Optimisation level passed to the compilers.
    #[arg(long, default_value = "1", value_parser = ["0", "1", "2", "3"])]
    opt_level: String,
    /// Language configuration. Default: proof-compiler.toml, if present.
    #[arg(long)]
    config: Option<PathBuf>,
}

fn main() -> ExitCode {
    let cli = match Cli::try_parse() {
        Ok(c) => c,
        Err(e) => {
            let _ = e.print();
            return ExitCode::from(if e.use_stderr() { 64 } else { 0 });
        }
    };
    let result = match cli.command {
        Command::RunNative { library, symbol } => replay::runner_main(&library, &symbol).map(|()| 0),
        Command::Check(args) => check(&args),
    };
    match result {
        Ok(code) => ExitCode::from(code),
        Err(e) => {
            eprintln!("error: {e:#}");
            ExitCode::from(64)
        }
    }
}

fn exported(p: &Program) -> String {
    let mut names: Vec<_> =
        p.module.functions.values().filter(|f| !f.blocks.is_empty() && !f.internal).map(|f| f.name.as_str()).collect();
    names.sort_unstable();
    if names.is_empty() { "none (is it exported? Rust needs #[no_mangle])".into() } else { names.join(", ") }
}

fn check(args: &CheckArgs) -> Result<u8> {
    let languages = Languages::load(args.config.as_deref())?;
    let (a, b) = std::thread::scope(|s| {
        let a = s.spawn(|| languages.compile(&args.a, &args.opt_level));
        let b = languages.compile(&args.b, &args.opt_level);
        (a.join().unwrap(), b)
    });
    let (a, b) = (a?, b?);
    let labels = if a.language == b.language {
        [args.a.display().to_string(), args.b.display().to_string()]
    } else {
        [a.language.clone(), b.language.clone()]
    };

    let pairs: Vec<suite::Pair> = if args.functions.is_empty() {
        suite::shared_functions(&a.module, &b.module)
    } else {
        let split = |f: &String| f.split_once('=').map_or((f.clone(), f.clone()), |(x, y)| (x.into(), y.into()));
        args.functions.iter().map(split).collect()
    };
    for (x, y) in &pairs {
        for (p, name) in [(&a, x), (&b, y)] {
            if p.module.function(name).is_none_or(|f| f.blocks.is_empty()) {
                bail!("{} has no function '{name}'; found: {}", p.file.display(), exported(p));
            }
        }
    }
    if pairs.is_empty() {
        bail!(
            "no function names in common\n  {}: {}\n  {}: {}",
            a.file.display(),
            exported(&a),
            b.file.display(),
            exported(&b)
        );
    }

    let opts = Options {
        unwind: args.unwind,
        timeout: Duration::from_secs(args.timeout),
        ignore_undefined: args.ignore_undefined,
        runner: equiv::runner_from_env(),
    };
    let (lib_a, lib_b) = (|| a.library(), || b.library());
    let side = |i: usize| -> Side {
        let (p, library): (&Program, equiv::Library) = if i == 0 { (&a, &lib_a) } else { (&b, &lib_b) };
        Side { label: &labels[i], module: &p.module, function: "", library: Some(library) }
    };
    let reports = suite::check_all(side(0), side(1), &pairs, &opts);

    let mut worst = 0;
    for ((x, y), r) in pairs.iter().zip(&reports) {
        let name = if x == y { x.clone() } else { format!("{x}={y}") };
        print!("{}", render(&name, r, &labels));
        // From best to worst: proved, up to a bound, unknown, different.
        let rank = |c: u8| [0, 3, 2, 1].iter().position(|x| *x == c);
        let code = match r.verdict {
            Verdict::Proved => 0,
            Verdict::Different(_) => 1,
            Verdict::Unknown(_) => 2,
            Verdict::ProvedUpTo(_) => 3,
        };
        if rank(code) > rank(worst) {
            worst = code;
        }
    }
    Ok(worst)
}

fn render(name: &str, r: &Report, labels: &[String; 2]) -> String {
    let mut out = match &r.verdict {
        Verdict::Proved => format!("PROVED          {name}\n"),
        Verdict::ProvedUpTo(n) => format!("PROVED UP TO {n:<2} {name}  (inputs needing at most {n} iterations of each loop)\n"),
        Verdict::Unknown(why) => {
            // Code from a compiled library is only visible once it is inlined.
            let hint = if why.contains("external function _") { "; a higher --opt-level may help" } else { "" };
            format!("UNKNOWN         {name}  ({why}{hint})\n")
        }
        Verdict::Different(c) => {
            let mut s = format!("DIFFERENT       {name}\n");
            for (n, v) in &c.inputs {
                s += &format!("    {n} = {v}\n");
            }
            let width = labels.iter().map(String::len).max().unwrap_or(0);
            for (l, res) in labels.iter().zip(&c.results) {
                s += &format!("    {l:>width$}: {res}\n");
            }
            match &c.unconfirmed {
                None if c.undefined => s += "    confirmed by running the defined side\n",
                None => s += "    confirmed by running both\n",
                Some(why) => s += &format!("    not confirmed by running: {why}\n"),
            }
            s
        }
    };
    if r.by_induction {
        out += "    by induction, for any number of iterations\n";
    }
    if let (Some(why), Verdict::ProvedUpTo(_)) = (&r.limit, &r.verdict) {
        out += &format!("    no proof for all inputs: {why}\n");
    }
    if !r.assumptions.is_empty() && !matches!(r.verdict, Verdict::Unknown(_)) {
        out += &format!("    assuming {}\n", r.assumptions.join("; "));
    }
    if !r.reused.is_empty() {
        let names: Vec<_> = r.reused.iter().map(|n| n.split('=').next().unwrap_or(n)).collect();
        out += &format!("    using the proof of {}\n", names.join(", "));
    }
    out
}
