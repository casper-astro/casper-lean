//! Per-library emitters only decode masks. This module owns declaration names,
//! proof rendering, imports, and dispatch. The composer consumes the Flow data.
mod accum_bus;
mod delays_reorder;
mod downconv_mult;
mod ffts;
mod flow_comms_scopes_sources;
mod misc;
mod pfbs_correlator;
pub(crate) mod pins;
mod xps;

use crate::{
    catalog::Entry,
    expr::Scope,
    params::Fields,
    slx::{Block, BramBus},
};
use anyhow::{Result, bail};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Flow {
    Pass,
    Packed(u64, Output),
    Sync,
    NoSync,
    Pack,
    /// Inline primitive with zero, one or many ordered data/control pins.
    Primitive(u32, Output),
    /// One software-register field. Reindex Fin 1 and the simulation output.
    Register {
        input: bool,
        output: bool,
        ty: Output,
    },
    Separate(&'static str, &'static str),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Output {
    Packed(u64),
    Power(u32),
    Split(u64, i32),
    Flag,
    Fixed(u32, i32, bool),
    /// Use the stage's output signature, including any type parameters.
    Derived,
}
impl Output {
    pub fn ty(self, derived: &str) -> Result<String> {
        Ok(match self {
            Self::Packed(n) => format!("(packed {n})"),
            Self::Fixed(w, bp, signed) => format!(
                "({} {w} ({bp}))",
                if signed { "signedTy" } else { "unsignedTy" }
            ),
            Self::Flag => "flagTy".into(),
            Self::Power(w) => format!("(Casper.Blocks.PowerFamily.outputTy {w})"),
            Self::Derived => derived.into(),
            Self::Split(..) => bail!("split output needs explicit lane routing"),
        })
    }
}

pub struct StreamStage {
    pub imports: Vec<&'static str>,
    pub flow: Flow,
    pub config: String,
    pub block: String,
    pub spec: String,
    pub sync: Option<(u64, String)>,
}

pub enum StageSpec {
    Streaming(StreamStage),
    Platform {
        imports: Vec<&'static str>,
        block: String,
        contract: String,
    },
}

impl Flow {
    pub fn binders(self) -> (String, String) {
        let (bind, args) = match self {
            Self::Pass | Self::NoSync | Self::Primitive(1, _) => (" (ty : Casper.HW.Ty)", " ty"),
            Self::Pack => (" (re im : Casper.HW.Ty)", " re im"),
            Self::Separate(b, a) => (b, a),
            Self::Primitive(n, _) if n > 1 => {
                return (format!(" (tys : Fin {n} → Casper.HW.Ty)"), " tys".into());
            }
            _ => ("", ""),
        };
        (bind.into(), args.into())
    }
}

impl StageSpec {
    pub fn imports(&self) -> &[&'static str] {
        match self {
            Self::Streaming(s) => &s.imports,
            Self::Platform { imports, .. } => imports,
        }
    }

    pub fn with_import(mut self, module: &'static str) -> Self {
        match &mut self {
            Self::Streaming(s) => s.imports.push(module),
            Self::Platform { imports, .. } => imports.push(module),
        }
        self
    }

    pub fn render(&self, i: usize) -> String {
        let s = match self {
            Self::Platform {
                block, contract, ..
            } => {
                return format!(
                    "def platform{i} : PlatformBlock := {block}\ntheorem contract{i} : statementOf ({contract}) := {contract}\n\n"
                );
            }
            Self::Streaming(s) => s,
        };
        let (bind, args) = s.flow.binders();
        let mut code = format!(
            "{}def stage{i}{bind} := {}\ntheorem spec{i}{bind} : statementOf ({}) := {}\ntheorem shape{i}{bind} : ∀ x, Shape ((stage{i}{args}).run x) := typed _\n",
            s.config, s.block, s.spec, s.spec
        );
        if let Some((latency, sync)) = &s.sync {
            code.push_str(&format!(
                "theorem sync{i}{bind} : SyncContract (stage{i}{args}) {latency} := {sync}\n"
            ));
        }
        if let Flow::Register { input, output, ty } = s.flow {
            code.push_str(&xps::adapter(
                i,
                input,
                output,
                ty,
                s.sync.as_ref().map(|s| s.0),
            ));
        }
        code.push('\n');
        code
    }
}

/// One shared calling convention across emitter modules. The ordinary builder
/// applies the same arguments to block/spec/sync. A module can supply custom
/// proof terms directly in StreamStage when a family's signatures differ.
pub struct StageEmit<'a> {
    pub i: usize,
    pub entry: &'static Entry,
    pub p: Fields<'a>,
    pub bram_bus: std::result::Result<BramBus, &'a str>,
}

impl StageEmit<'_> {
    pub fn config(&self, ty: &str, value: &str) -> String {
        format!("def cfg{} : {ty} := {value}\n", self.i)
    }
    pub fn legal(&self, predicate: &str) -> String {
        format!("theorem ok{0} : {predicate} cfg{0} := by decide\n", self.i)
    }
    pub fn stream(
        &self,
        flow: Flow,
        config: String,
        args: &str,
        latency: Option<u64>,
        extra: &str,
    ) -> StageSpec {
        let ns = self.entry.simulink_ns;
        StageSpec::Streaming(StreamStage {
            imports: vec![self.entry.lean_module],
            flow,
            config,
            block: format!("{ns}.block {args}"),
            spec: format!("{ns}.spec {args}"),
            sync: latency.map(|l| (l, format!("{ns}.sync {args}{extra}"))),
        })
    }
    pub fn platform(&self) -> StageSpec {
        let ns = self.entry.simulink_ns;
        StageSpec::Platform {
            imports: vec![self.entry.lean_module],
            block: format!("{ns}.platform"),
            contract: format!("@{ns}.contract"),
        }
    }
}

type Resolver = fn(&StageEmit<'_>) -> Option<Result<StageSpec>>;
const MODULES: &[(&[&str], Resolver)] = &[
    (ffts::FAMILIES, ffts::resolve),
    (pfbs_correlator::FAMILIES, pfbs_correlator::resolve),
    (accum_bus::FAMILIES, accum_bus::resolve),
    (delays_reorder::FAMILIES, delays_reorder::resolve),
    (downconv_mult::FAMILIES, downconv_mult::resolve),
    (
        flow_comms_scopes_sources::FAMILIES,
        flow_comms_scopes_sources::resolve,
    ),
    (misc::FAMILIES, misc::resolve),
    (xps::FAMILIES, xps::resolve),
];

pub fn resolve(i: usize, b: &Block, scope: &Scope) -> Result<StageSpec> {
    resolve_with_bus(i, b, scope, Ok(BramBus::Standalone))
}

pub fn resolve_with_bus(
    i: usize,
    b: &Block,
    scope: &Scope,
    bram_bus: std::result::Result<BramBus, &str>,
) -> Result<StageSpec> {
    let Some(entry) = b.entry() else {
        bail!("no catalog match")
    };
    let ctx = StageEmit {
        i,
        entry,
        p: Fields(&b.params, scope),
        bram_bus,
    };
    for (families, emit) in MODULES {
        if families.contains(&entry.family)
            && let Some(s) = emit(&ctx)
        {
            return s;
        }
    }
    bail!("no native parameter mapping for {}", entry.family)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn disjoint_and_exhaustive() {
        let mut names = std::collections::BTreeSet::new();
        for ((families, _), expected) in MODULES.iter().zip([21, 23, 22, 25, 26, 23, 26, 29]) {
            assert_eq!(families.len(), expected);
            for family in *families {
                assert!(names.insert(*family), "{family}")
            }
        }
        assert_eq!(
            names,
            crate::catalog::CATALOG.iter().map(|e| e.family).collect()
        );
    }
}
