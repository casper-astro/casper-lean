use crate::{
    expr::{Scope, Value},
    slx::{Block, Params},
};
use anyhow::{Context, Result, ensure};
use num_traits::ToPrimitive;

/// Enum fields accept the unquoted popup text saved by Simulink. Numeric
/// fields always use the expression evaluator, including bare identifiers.
pub struct Fields<'a>(pub &'a Params, pub &'a Scope);

impl<'a> Fields<'a> {
    pub fn raw(&self, key: &str) -> Result<&'a str> {
        self.0
            .get(key)
            .map(|s| s.trim())
            .with_context(|| format!("missing parameter {key}"))
    }
    pub fn get(&self, key: &str) -> Result<&'a str> {
        let s = self.1.popup(self.raw(key)?)?;
        Ok(s.strip_prefix('\'')
            .and_then(|s| s.strip_suffix('\''))
            .unwrap_or(s))
    }
    pub fn value(&self, key: &str) -> Result<Value> {
        let s = self.raw(key)?;
        self.1
            .eval(s)
            .map_err(|e| anyhow::anyhow!("{key}={s:?}: {e}"))
    }
    pub fn nat(&self, key: &str) -> Result<u32> {
        self.value(key)?
            .integer()?
            .to_u32()
            .with_context(|| format!("expected a natural number for {key}"))
    }
    pub fn int(&self, key: &str) -> Result<i32> {
        self.value(key)?
            .integer()?
            .to_i32()
            .with_context(|| format!("expected an integer for {key}"))
    }
    pub fn flag(&self, key: &str) -> Result<bool> {
        Ok(self.value(key)?.flag()?)
    }
    pub fn require(&self, key: &str, expected: &str) -> Result<()> {
        let v = self.get(key)?;
        ensure!(
            v == expected,
            "unsupported {key}={v:?}, expected {expected:?}"
        );
        Ok(())
    }
}

/// Best-effort inspection of mask arithmetic outside a typed decoder. Avoid
/// interpreting editor metadata, popup labels and callback code as expressions.
pub fn inspect(block: &Block, scope: &Scope) -> (Params, Vec<String>) {
    let mut evaluated = Params::new();
    let mut errors = Vec::new();
    for (k, v) in &block.params {
        // RFDC instances omit the popup type. Both legacy and tile-qualified
        // masks save literal labels such as "Fs/2" and "DUC Fs/4 to Fs/2".
        if block.family == Some("rfdc")
            && (k.ends_with("_coarse_freq") || k.ends_with("_datapath_mode"))
        {
            continue;
        }
        let s = v.trim();
        if k.starts_with("sg")
            || k.contains("infoedit")
            || k.ends_with("Fcn")
            || matches!(
                k.as_str(),
                "AttributesFormatString"
                    | "Position"
                    | "SourceType"
                    | "Description"
                    | "LibraryVersion"
                    | "AncestorBlock"
                    | "GotoTag"
                    | "Ports"
            )
            || matches!(
                s,
                "Lower Bit Location + Width" | "Upper Bit Location + Width" | "0 - no snap"
            )
            || s.is_empty()
        {
            continue;
        }
        let required = matches!(
            k.as_str(),
            "Value"
                | "const"
                | "latency"
                | "n_bits"
                | "nbits"
                | "bin_pt"
                | "local_ip"
                | "fab_ip"
                | "local_mac"
                | "fab_mac"
                | "ttl"
                | "csp_latency"
                | "DelayLen"
        );
        let arithmetic = s.contains(['^', '*'])
            || s.contains(" + ")
            || s.contains(" - ")
            || s.contains(" / ")
            || (s.ends_with(')')
                && s.split_once('(')
                    .is_some_and(|(f, _)| crate::expr::identifier(f)))
            || s.split_once(['+', '-', '/'])
                .is_some_and(|(x, y)| !x.is_empty() && y.starts_with(|c: char| c.is_ascii_digit()));
        if required || arithmetic || scope.contains(s) || s.starts_with(['[', '\'']) {
            match scope.eval(s) {
                Ok(v) => {
                    evaluated.insert(k.clone(), v.to_string());
                }
                Err(e) if required || arithmetic => errors.push(format!("{k}={s:?}: {e}")),
                Err(_) => {}
            }
        }
    }
    (evaluated, errors)
}
