use crate::slx::Params;

/// Only literal strings contain untrusted model text. Lean names are generated separately.
pub fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_ascii_control() => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn list(items: impl IntoIterator<Item = String>) -> String {
    format!(
        "[{}]",
        items.into_iter().collect::<Vec<_>>().join(",\n    ")
    )
}

pub fn pairs(params: &Params) -> String {
    list(
        params
            .iter()
            .map(|(k, v)| format!("({}, {})", quote(k), quote(v))),
    )
}

pub fn header(path: &str, diagnostics: &[String]) -> String {
    format!(
        "\nnamespace SlxGenerated\n\ndef sourcePath : String := {}\n\n-- Inspect these before using the definitions below.\ndef unresolved : List String := {}\n\n",
        quote(path),
        list(diagnostics.iter().map(|s| quote(s)))
    )
}
