pub mod catalog;
mod diagram;
pub mod emit_netlist;
pub mod emit_pipeline;
pub mod expr;
mod lean;
mod params;
pub mod slx;
pub mod stages;
pub mod sysgen;
mod sysgen_ext;
mod sysgen_stage;
mod xml;

/// Generated Lean and diagnostics from all of its per-system unresolved lists.
pub struct Translation {
    pub lean: String,
    pub diagnostics: Vec<String>,
}
