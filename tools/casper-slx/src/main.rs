use anyhow::{Context, Result, ensure};
use casper_slx::{
    catalog::CATALOG,
    slx::{Model, Params, Selection, Summary},
};
use clap::{Args, Parser, Subcommand};
use serde::Serialize;
use std::{
    io::{self, Write},
    path::PathBuf,
};

#[derive(Parser)]
#[command(version, about)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Report the selected system and recursive totals.
    Inspect {
        #[command(flatten)]
        input: Input,
        /// Include all saved blocks, parameters and wires.
        #[arg(long)]
        json: bool,
    },
    /// Emit a Lean topology and proofs for supported native stages and paths.
    Pipeline(Output),
    /// Flatten the saved hierarchy and emit a Lean hardware netlist.
    Netlist(Output),
    /// List CASPER/XPS families and their Lean declarations.
    Catalog {
        #[arg(long)]
        json: bool,
    },
}

#[derive(Args)]
struct Input {
    file: PathBuf,
    /// Simulink path relative to the model root.
    #[arg(long)]
    subsystem: Option<String>,
    /// Define a workspace expression. Later flags override JSON and earlier flags.
    #[arg(long, value_name = "KEY=VAL")]
    param: Vec<String>,
    /// Read a JSON object of workspace expressions, numbers, booleans or vectors.
    #[arg(long, value_name = "FILE")]
    params_json: Option<PathBuf>,
}

impl Input {
    fn open(&self) -> Result<Model> {
        let mut vars = Params::new();
        if let Some(file) = &self.params_json {
            let values: serde_json::Map<String, serde_json::Value> =
                serde_json::from_reader(std::fs::File::open(file)?)?;
            for (key, v) in values {
                let s = match v {
                    serde_json::Value::String(s) => s,
                    serde_json::Value::Bool(_) | serde_json::Value::Number(_) => v.to_string(),
                    serde_json::Value::Array(ref xs)
                        if xs.iter().all(|x| x.is_number() || x.is_boolean()) =>
                    {
                        v.to_string()
                    }
                    _ => anyhow::bail!("invalid workspace value for {key:?}"),
                };
                vars.insert(key, s);
            }
        }
        for arg in &self.param {
            let (k, v) = arg.split_once('=').context("expected --param KEY=VAL")?;
            vars.insert(k.trim().into(), v.trim().into());
        }
        for (k, v) in &vars {
            ensure!(
                casper_slx::expr::identifier(k) && !v.trim().is_empty(),
                "invalid workspace parameter {k:?}"
            );
        }
        Model::open_with_params(&self.file, vars)
    }
}

#[derive(Args)]
struct Output {
    #[command(flatten)]
    input: Input,
    /// Write Lean here instead of stdout.
    #[arg(short, long)]
    output: Option<PathBuf>,
}

#[derive(Serialize)]
struct Report<'a> {
    summary: Summary,
    #[serde(flatten)]
    selection: Selection<'a>,
}

fn main() -> Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let cmd = Cli::parse().command;
    match &cmd {
        Command::Netlist(output) | Command::Pipeline(output) => {
            let model = output.input.open()?;
            let selection = model.select(output.input.subsystem.as_deref())?;
            let translation = if matches!(cmd, Command::Netlist(_)) {
                casper_slx::emit_netlist::translate(&selection)
            } else {
                casper_slx::emit_pipeline::translate(&selection)
            };
            let lean = translation.lean;
            if let Some(first) = translation.diagnostics.first() {
                writeln!(
                    io::stderr().lock(),
                    "{} diagnostics across generated unresolved lists. First: {first}",
                    translation.diagnostics.len()
                )?;
            }
            if let Some(file) = &output.output {
                std::fs::write(file, lean)?;
            } else {
                out.write_all(lean.as_bytes())?;
            }
        }
        Command::Catalog { json } => {
            if *json {
                serde_json::to_writer_pretty(&mut out, CATALOG)?;
                writeln!(out)?;
            } else {
                for e in CATALOG {
                    writeln!(
                        out,
                        "{}/{}  {}  {}  {}  {}",
                        e.library,
                        e.family,
                        e.lean_module,
                        e.simulink_ns,
                        e.kind,
                        e.principal_theorem
                    )?;
                }
            }
        }
        Command::Inspect { input, json } => {
            let model = input.open()?;
            let selection = model.select(input.subsystem.as_deref())?;
            let summary = selection.system.summary();
            if *json {
                serde_json::to_writer_pretty(&mut out, &Report { summary, selection })?;
                writeln!(out)?;
            } else {
                writeln!(
                    out,
                    "{}: {} blocks, {} wires, {} diagnostics (recursive)",
                    selection.path, summary.blocks, summary.wires, summary.diagnostics
                )?;
                writeln!(out, "{:?}", summary.counts)?;
                for b in &selection.system.blocks {
                    writeln!(
                        out,
                        "  {}  {:?}  {:?}  {}",
                        b.sid,
                        b.name,
                        b.kind,
                        b.family.unwrap_or_else(|| b.reference())
                    )?;
                    if !b.evaluated.is_empty() {
                        writeln!(out, "    {:?}", b.evaluated)?;
                    }
                    for d in &b.expressions {
                        writeln!(out, "    ! {d}")?;
                    }
                }
                for d in &selection.system.diagnostics {
                    writeln!(out, "  ! {d}")?;
                }
            }
        }
    }
    out.flush()?;
    Ok(())
}
