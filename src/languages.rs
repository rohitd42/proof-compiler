//! Compiles source files using commands from `languages.toml` and the user's own
//! configuration. The only place that knows languages exist.

use crate::ir::Module;
use crate::parser::parse_module;
use anyhow::{Context, Result, anyhow, bail};
use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use tempfile::TempDir;

const BUILT_IN: &str = include_str!("../languages.toml");
pub const CONFIG_FILE: &str = "proof-compiler.toml";

/// Functions of the C and C++ runtimes that end the program abnormally.
const ABORTS: [&str; 9] = [
    "abort", "__assert_fail", "__assert", "__stack_chk_fail", "__chk_fail", "__fortify_fail", "_ZSt9terminatev", "__cxa_pure_virtual", "__cxa_deleted_virtual",
];

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Language {
    pub extensions: Vec<String>,
    pub ir: Vec<String>,
    /// Also compiles in the library functions used.
    pub whole: Option<Vec<String>>,
    pub shared: Option<Vec<String>>,
    /// Functions that have no effect; see `names::matches` for how they are given.
    #[serde(default)]
    pub ignore: Vec<String>,
    /// Functions that never return and end the program abnormally.
    #[serde(default)]
    pub aborts: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    #[serde(default)]
    language: BTreeMap<String, Language>,
}

pub struct Languages {
    /// Later entries win when two claim the same extension.
    list: Vec<(String, Language)>,
}

impl Languages {
    pub fn load(config: Option<&Path>) -> Result<Languages> {
        let built_in: Config = toml::from_str(BUILT_IN).context("built-in languages")?;
        let mut list: Vec<_> = built_in.language.into_iter().collect();
        let path = match config {
            Some(p) => Some(p.to_path_buf()),
            None => Some(PathBuf::from(CONFIG_FILE)).filter(|p| p.exists()),
        };
        if let Some(p) = path {
            let text = std::fs::read_to_string(&p).with_context(|| format!("reading {}", p.display()))?;
            let user: Config = toml::from_str(&text).with_context(|| format!("in {}", p.display()))?;
            for (name, l) in user.language {
                list.retain(|(n, _)| *n != name);
                list.push((name, l));
            }
        }
        Ok(Languages { list })
    }

    pub fn for_file(&self, file: &Path) -> Result<(&str, &Language)> {
        let ext = file.extension().and_then(|e| e.to_str()).unwrap_or("");
        self.list
            .iter()
            .rev()
            .find(|(_, l)| l.extensions.iter().any(|e| e == ext))
            .map(|(n, l)| (n.as_str(), l))
            .ok_or_else(|| anyhow!("no language is configured for {} (add one to {CONFIG_FILE})", file.display()))
    }

    pub fn compile(&self, file: &Path, opt: &str) -> Result<Program> {
        if !file.exists() {
            bail!("{} does not exist", file.display());
        }
        let (name, language) = self.for_file(file)?;
        let dir = tempfile::tempdir()?;
        let module = compile_module(name, language, &language.ir, file, &dir, opt)?;
        Ok(Program {
            language: name.into(),
            file: file.into(),
            module,
            definition: language.clone(),
            opt: opt.into(),
            dir,
            library: OnceLock::new(),
        })
    }
}

/// One compiled source file.
pub struct Program {
    pub language: String,
    pub file: PathBuf,
    pub module: Module,
    definition: Language,
    opt: String,
    dir: TempDir,
    library: OnceLock<Result<PathBuf, String>>,
}

fn compile_module(name: &str, language: &Language, command: &[String], file: &Path, dir: &TempDir, opt: &str) -> Result<Module> {
    let ll = dir.path().join("out.ll");
    run_compiler(command, file, &ll, opt)?;
    let bytes = std::fs::read(&ll).with_context(|| format!("{name}: the compiler wrote no output"))?;
    let mut module = parse_module(&String::from_utf8_lossy(&bytes)).map_err(|e| anyhow!("reading the LLVM IR of {}: {e}", file.display()))?;
    module.ignored_calls = language.ignore.clone();
    module.aborting_calls = ABORTS.iter().map(|n| n.to_string()).chain(language.aborts.iter().cloned()).collect();
    Ok(module)
}

impl Program {
    /// The same program with its library functions included, if the language can
    /// do that.
    pub fn whole(&self) -> Option<Result<Module>> {
        let command = self.definition.whole.as_ref()?;
        Some(compile_module(&self.language, &self.definition, command, &self.file, &self.dir, &self.opt))
    }

    /// Builds the shared library the first time it is needed.
    pub fn library(&self) -> Result<PathBuf, String> {
        self.library
            .get_or_init(|| {
                let command = self.definition.shared.as_ref().ok_or_else(|| format!("{} has no 'shared' command", self.language))?;
                let out = self.dir.path().join("out.so");
                run_compiler(command, &self.file, &out, &self.opt)
                    .map_err(|_| format!("{} could not build a native library", self.language))?;
                Ok(out)
            })
            .clone()
    }
}

fn run_compiler(command: &[String], input: &Path, output: &Path, opt: &str) -> Result<()> {
    let fill = |a: &String| {
        a.replace("{opt}", opt).replace("{input}", &input.to_string_lossy()).replace("{output}", &output.to_string_lossy())
    };
    let words: Vec<String> = command.iter().map(fill).collect();
    let (program, args) = words.split_first().context("empty compile command")?;
    let out = Command::new(program).args(args).output().with_context(|| format!("cannot run '{program}'"))?;
    if !out.status.success() {
        bail!("{} failed on {}:\n{}", program, input.display(), String::from_utf8_lossy(&out.stderr).trim_end());
    }
    Ok(())
}
