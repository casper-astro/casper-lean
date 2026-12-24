//! SysGen masks implemented directly as streaming blocks, outside HW.Prim.
use crate::{
    expr::{Scope, Value, identifier},
    lean::list,
    params::Fields,
    slx::Block,
    stages::{Flow, Output, StageSpec, StreamStage},
};
use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn resolve(i: usize, b: &Block, scope: &Scope) -> Result<StageSpec> {
    let p = Fields(&b.params, scope);
    match b.sysgen_op() {
        "Counter" => counter(i, &p),
        "FIFO" => fifo(i, &p),
        "LFSR" => lfsr(i, &p),
        "BitBasher" => bit_basher(i, &p),
        op => bail!("unknown extended SysGen primitive {op}"),
    }
}

fn stage(ns: &str, flow: Flow, config: String, args: &str, sync: Option<&str>) -> StageSpec {
    StageSpec::Streaming(StreamStage {
        // emit_pipeline includes the common inline primitive helpers even
        // when all the SysGen stages are native streaming models.
        imports: vec!["CasperLean.Core.NetlistPorts"],
        flow,
        config,
        block: format!("SysgenExt.{ns}.block {args}"),
        spec: format!("SysgenExt.{ns}.spec {args}"),
        sync: sync.map(|s| (0, format!("SysgenExt.{ns}.sync {s}"))),
    })
    .with_import("CasperLean.Core.SysgenExt")
}

fn flag(p: &Fields, key: &str) -> Result<bool> {
    Ok(p.0.contains_key(key) && p.flag(key)?)
}

fn ports(p: &Fields) -> Result<Option<(u32, u32)>> {
    if !p.0.contains_key("Ports") {
        return Ok(None);
    }
    let Value::Array(ns, _) = p.value("Ports")? else {
        bail!("expected Ports=[inputs, outputs]")
    };
    let [a, b] = ns.as_slice() else {
        bail!("expected Ports=[inputs, outputs]")
    };
    let count = |v: &Value| v.integer()?.to_u32().context("invalid port count");
    Ok(Some((count(a)?, count(b)?)))
}

fn check_ports(p: &Fields, n: u32, m: u32) -> Result<()> {
    if let Some(saved) = ports(p)? {
        ensure!(
            saved == (n, m),
            "Ports={saved:?} disagrees with mask [{n}, {m}]"
        );
    }
    Ok(())
}

fn word(p: &Fields, w: u32, suffix: &str) -> Result<Output> {
    let a = format!("arith_type{suffix}");
    let b = format!("bin_pt{suffix}");
    let kind = if p.0.contains_key(&a) {
        p.get(&a)?
    } else {
        "Unsigned"
    };
    let signed = match kind {
        "Unsigned" => false,
        "Signed" | "Signed  (2's comp)" | "Signed (2's comp)" => true,
        "Boolean" if w == 1 => return Ok(Output::Flag),
        _ => bail!("unsupported {a}={kind:?} for width {w}"),
    };
    let bp = if p.0.contains_key(&b) { p.int(&b)? } else { 0 };
    Ok(if signed || bp != 0 {
        Output::Fixed(w, bp, signed)
    } else {
        Output::Packed(w.into())
    })
}

fn register_stage(i: usize, ns: &str, n: u32, out: Output, fields: String) -> Result<StageSpec> {
    let cfg = format!("cfg{i}");
    let args = match n {
        0 => cfg.clone(),
        1 => format!("{cfg} (fun _ => ty)"),
        _ => format!("{cfg} tys"),
    };
    let ty = out.ty("")?;
    let sync = (n == 0).then(|| format!("{cfg} rfl"));
    Ok(stage(
        ns,
        Flow::Primitive(n, out),
        format!("def {cfg} : SysgenExt.{ns}Cfg := {{ {fields}, ty := {ty} }}\n"),
        &args,
        sync.as_deref(),
    ))
}

fn counter(i: usize, p: &Fields) -> Result<StageSpec> {
    let w = p.nat("n_bits")?;
    ensure!(w > 0, "zero-width Count Limited counter");
    let up = match p.get("operation")? {
        "Up" => true,
        "Down" => false,
        op => bail!("unsupported Counter operation={op:?}"),
    };
    let natural = |k| {
        p.value(k)?
            .integer()?
            .to_biguint()
            .with_context(|| format!("negative {k}"))
    };
    let start = natural("start_count")?;
    let step = natural("cnt_by_val")?;
    let limit = natural("cnt_to")?;
    let (rst, load, en) = (flag(p, "rst")?, flag(p, "load_pin")?, flag(p, "en")?);
    ensure!(!load, "Count Limited does not support load_pin");
    ensure!(step > 0u32.into(), "Count Limited step must be positive");
    let reachable = if up {
        limit >= start && (&limit - &start) % &step == 0u32.into()
    } else {
        start >= limit && (&start - &limit) % &step == 0u32.into()
    };
    ensure!(
        reachable,
        "Count Limited terminal is unreachable from start_count by cnt_by_val"
    );
    let n = u32::from(rst) + u32::from(en);
    check_ports(p, n, 1)?;
    register_stage(
        i,
        "CountLimited",
        n,
        word(p, w, "")?,
        format!(
            "w := {w}, up := {up}, start := {start}, step := {step}, limit := {limit}, \
         rst := {rst}, load := {load}, en := {en}"
        ),
    )
}

pub(crate) fn depth(p: &Fields) -> Result<u32> {
    let raw = p.get("depth")?;
    let d = match raw.strip_suffix(['K', 'k']) {
        Some(n) if !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => n
            .parse::<u32>()?
            .checked_mul(1024)
            .context("FIFO depth overflow")?,
        _ if raw.bytes().all(|b| b.is_ascii_digit()) => {
            raw.parse().context("invalid FIFO depth")?
        }
        _ => p.nat("depth")?,
    };
    ensure!(d > 0, "FIFO depth must be positive");
    Ok(d)
}

fn fifo(i: usize, p: &Fields) -> Result<StageSpec> {
    let depth = depth(p)?;
    let fwft = match p.get("performance_options")? {
        "First_Word_Fall_Through" | "First Word Fall Through" | "FWFT" => true,
        "Standard_FIFO" | "Standard FIFO" | "Standard" => false,
        mode => bail!("unsupported FIFO performance_options={mode:?}"),
    };
    for key in ["use_rd_rst_busy", "use_wr_rst_busy", "embedded_registers"] {
        ensure!(!flag(p, key)?, "unsupported FIFO {key}");
    }
    let (rst, en) = (flag(p, "rst")?, flag(p, "en")?);
    let latency = if rst && p.0.contains_key("rst_latency") {
        p.nat("rst_latency")?
    } else {
        1
    };
    let dcount = flag(p, "use_dcount")?;
    let optional = |key, field| flag(p, key)?.then(|| p.nat(field)).transpose();
    let ae = optional("use_almost_empty", "almost_empty_thresh")?;
    let af = optional("use_almost_full", "almost_full_thresh")?;
    let pct = optional("use_percent_full_port", "percent_nbits")?;
    ensure!(pct != Some(0), "zero-width percent_nbits");
    ensure!(
        ae.into_iter().chain(af).all(|k| k <= depth),
        "FIFO threshold exceeds depth"
    );
    let n = 3 + u32::from(rst) + u32::from(en);
    let m = 3 + u32::from(dcount) + [ae, af, pct].iter().filter(|p| p.is_some()).count() as u32;
    check_ports(p, n, m)?;
    let opt = |x: Option<u32>| x.map_or_else(|| "none".into(), |k| format!("some {k}"));
    let cfg = format!(
        "def cfg{i} : SysgenExt.FifoCfg := {{ depth := {depth}, fwft := {fwft}, \
         rst := {rst}, rstLatency := {latency}, en := {en}, almostEmpty := {}, \
         dcount := {dcount}, percentBits := {}, almostFull := {} }}\n",
        opt(ae),
        opt(pct),
        opt(af)
    );
    // Preserve every output. The single-output path composer must never
    // route an empty/full flag as if it were the first data output.
    Ok(stage(
        "Fifo",
        Flow::Separate(" (dinTy : Casper.HW.Ty)", " dinTy"),
        cfg,
        &format!("cfg{i} dinTy"),
        None,
    ))
}

fn lfsr(i: usize, p: &Fields) -> Result<StageSpec> {
    let w = p.nat("n_bits")?;
    ensure!((1..=4096).contains(&w), "invalid LFSR width {w}");
    let galois = match p.get("lfsr_type")? {
        "Fibonacci" => false,
        "Galois" => true,
        mode => bail!("unsupported lfsr_type={mode:?}"),
    };
    let xnor = match p.get("gate_type")? {
        "XOR" => false,
        "XNOR" => true,
        gate => bail!("unsupported gate_type={gate:?}"),
    };
    let hex = |key| -> Result<BigUint> {
        let s = p.get(key)?;
        ensure!(
            !s.is_empty() && s.len() <= 4096 && s.bytes().all(|b| b.is_ascii_hexdigit()),
            "invalid hexadecimal {key}={s:?}"
        );
        let x = BigUint::parse_bytes(s.as_bytes(), 16).context("invalid hex digits")?;
        ensure!(x.bits() <= u64::from(w), "{key} exceeds LFSR width {w}");
        Ok(x)
    };
    let polynomial = hex("polynomial")?;
    ensure!(
        polynomial.bit(0),
        "LFSR polynomial must have constant term 1"
    );
    let seed = hex("rst_value")?;
    let (rst, en, reload) = (flag(p, "rst")?, flag(p, "en")?, flag(p, "reloadable_seed")?);
    let parallel_in = !p.0.contains_key("input_type") || p.flag("input_type")?;
    let parallel_out = p.flag("output_type")?;
    let out = if parallel_out {
        word(p, w, "")?
    } else {
        Output::Packed(1)
    };
    let n = 2 * u32::from(reload) + u32::from(rst) + u32::from(en);
    check_ports(p, n, 1)?;
    register_stage(
        i,
        "Lfsr",
        n,
        out,
        format!(
            "w := {w}, galois := {galois}, xnor := {xnor}, polynomial := 0x{polynomial:x}, \
         seed := 0x{seed:x}, rst := {rst}, en := {en}, reloadable := {reload}, \
         parallelIn := {parallel_in}, parallelOut := {parallel_out}"
        ),
    )
}

/// Qt rich text includes a style sheet in the head. Keep text nodes in the
/// body, including expressions split across multiple font spans. Decode only
/// after stripping tags so escaped text cannot turn into markup.
fn plain_text(mut s: &str) -> Result<String> {
    let mut text = String::new();
    let mut hidden = 0usize;
    let html = s.trim_start().starts_with('<');
    while html && let Some((before, rest)) = s.split_once('<') {
        if hidden == 0 {
            text.push_str(before);
        }
        let (tag, after) = rest
            .split_once('>')
            .context("unterminated bitexpr HTML tag")?;
        match tag
            .split_whitespace()
            .next()
            .unwrap_or("")
            .to_ascii_lowercase()
            .as_str()
        {
            "head" | "style" => hidden += 1,
            "/head" | "/style" => {
                hidden = hidden
                    .checked_sub(1)
                    .context("invalid bitexpr HTML header")?
            }
            "/p" | "br" | "br/" => text.push(' '),
            _ => {}
        }
        s = after;
    }
    ensure!(hidden == 0, "unterminated bitexpr HTML header");
    text.push_str(s);
    Ok(text
        .replace("&apos;", "'")
        .replace("&quot;", "\"")
        .replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&nbsp;", " ")
        .replace("&amp;", "&"))
}

/// Read the display's literal port_label calls without executing mask code.
fn input_names<'a>(p: &Fields<'a>) -> Result<(u32, BTreeMap<&'a str, u32>)> {
    let mut names = BTreeMap::new();
    let mut indices = BTreeSet::new();
    if let Some(display) = p.0.get("sg_mask_display") {
        for label in display.split("port_label").skip(1) {
            let Some(args) = label.trim_start().strip_prefix('(') else {
                continue;
            };
            let (args, _) = args.split_once(')').context("unterminated port_label")?;
            let mut args = args.split(',').map(|s| s.trim().trim_matches(['\'', '"']));
            if args.next() != Some("input") {
                continue;
            }
            let n = args
                .next()
                .context("missing port_label index")?
                .parse::<u32>()
                .context("invalid port_label index")?;
            let name = args.next().context("missing port_label name")?;
            ensure!(
                n > 0 && identifier(name),
                "invalid BitBasher input {name:?} at {n}"
            );
            ensure!(
                names.insert(name, n - 1).is_none(),
                "duplicate input name {name:?}"
            );
            ensure!(indices.insert(n), "duplicate BitBasher input index {n}");
        }
    }
    let highest = indices.last().copied().unwrap_or(1);
    let (n, m) = ports(p)?.unwrap_or((highest, 1));
    ensure!(
        m == 1 && n >= highest && (1..=65536).contains(&n),
        "unsupported BitBasher Ports=[{n}, {m}]"
    );
    if n == 1 && names.is_empty() {
        names.insert("in", 0);
    }
    Ok((n, names))
}

struct BitParser<'a> {
    rest: &'a str,
    names: BTreeMap<&'a str, u32>,
    widths: &'a [u32],
}

impl<'a> BitParser<'a> {
    fn eat(&mut self, token: char) -> bool {
        self.rest = self.rest.trim_start();
        if let Some(tail) = self.rest.strip_prefix(token) {
            self.rest = tail;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, token: char) -> Result<()> {
        ensure!(
            self.eat(token),
            "expected {token:?} in BitBasher bitexpr near {:?}",
            self.rest
        );
        Ok(())
    }

    fn token(&mut self) -> &'a str {
        let s = self.rest.trim_start();
        self.rest = s.trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
        &s[..s.len() - self.rest.len()]
    }

    fn index(&mut self) -> Result<u32> {
        self.token()
            .parse()
            .context("expected a nonnegative BitBasher index")
    }

    // None means that the expression includes an entire inherited-width
    // input. Emit its width from the Lean pin signature at specialization.
    fn term(&mut self, depth: usize) -> Result<(String, Option<u32>)> {
        ensure!(depth < 32, "BitBasher nesting too deep");
        if self.eat('{') {
            let term = self.term(depth + 1)?;
            self.expect('}')?;
            return Ok(term);
        }
        let token = self.token();
        if identifier(token) {
            let i = self
                .names
                .get(token)
                .copied()
                .with_context(|| format!("unknown BitBasher input {token:?}"))?;
            if !self.eat('[') {
                return Ok((
                    format!(".slice {i} ((tys {i}).w - 1) 0"),
                    self.widths.get(i as usize).copied(),
                ));
            }
            let hi = self.index()?;
            let lo = if self.eat(':') { self.index()? } else { hi };
            self.expect(']')?;
            ensure!(
                hi >= lo && hi < 65536,
                "invalid BitBasher slice [{hi}:{lo}]"
            );
            return Ok((format!(".slice {i} {hi} {lo}"), Some(hi - lo + 1)));
        }
        let w = token
            .parse::<u32>()
            .with_context(|| format!("expected BitBasher term, found {token:?}"))?;
        ensure!(
            (1..=65536).contains(&w),
            "invalid BitBasher width or repeat count {w}"
        );
        if self.eat('{') {
            let (term, width) = self.term(depth + 1)?;
            self.expect('}')?;
            return Ok((
                format!(".repeat {w} ({term})"),
                width
                    .map(|v| v.checked_mul(w).context("BitBasher repeat overflow"))
                    .transpose()?,
            ));
        }
        self.expect('\'')?;
        let literal = self.token();
        let (base, digits) = literal
            .split_at_checked(1)
            .context("missing BitBasher literal")?;
        let radix = match base {
            "b" | "B" => 2,
            "d" | "D" => 10,
            "h" | "H" => 16,
            _ => bail!("unsupported BitBasher literal base {base:?}"),
        };
        ensure!(
            digits.len() <= 65536 && !digits.contains('_'),
            "invalid BitBasher digits"
        );
        let value = BigUint::parse_bytes(digits.as_bytes(), radix)
            .with_context(|| format!("invalid BitBasher literal {literal:?}"))?;
        ensure!(
            value.bits() <= u64::from(w),
            "BitBasher literal exceeds {w} bits"
        );
        Ok((format!(".constBits {w} {value}"), Some(w)))
    }

    fn expression(&mut self) -> Result<(String, Option<u32>)> {
        ensure!(
            self.token() == "out",
            "expected BitBasher assignment to out"
        );
        self.expect('=')?;
        self.expect('{')?;
        let mut terms = vec![];
        let mut width = Some(0u32);
        loop {
            let (term, w) = self.term(0)?;
            terms.push(term);
            width = width
                .zip(w)
                .map(|(sum, w)| sum.checked_add(w).context("BitBasher width overflow"))
                .transpose()?;
            ensure!(
                width.is_none_or(|w| w <= 65536) && terms.len() <= 65536,
                "BitBasher expression too large"
            );
            if !self.eat(',') {
                break;
            }
        }
        self.expect('}')?;
        self.eat(';');
        ensure!(
            self.rest.trim().is_empty(),
            "unexpected trailing BitBasher expression {:?}",
            self.rest
        );
        Ok((list(terms), width))
    }
}

fn bit_basher(i: usize, p: &Fields) -> Result<StageSpec> {
    let (n, names) = input_names(p)?;
    let text = plain_text(p.raw("bitexpr")?)?;
    let (expr, width) = BitParser {
        rest: &text,
        names,
        widths: &[],
    }
    .expression()?;
    let tys = if n == 1 {
        "(fun _ : Fin 1 => ty)"
    } else {
        "tys"
    };
    let ty = word(p, width.unwrap_or(0), "1")?;
    let (bind, cfg, out) = if width.is_some() {
        (String::new(), format!("cfg{i}"), ty)
    } else {
        (
            format!(" (tys : Fin {n} → Casper.HW.Ty)"),
            format!("(cfg{i} {tys})"),
            Output::Derived,
        )
    };
    let config = format!("def cfg{i}{bind} : SysgenExt.BitExpr := {expr}\n");
    // Use the expression's own packed width for inherited-width words.
    let args = if width.is_none() && matches!(ty, Output::Packed(_)) {
        format!("{cfg} {tys}")
    } else {
        format!("{cfg} {tys} {}", ty.ty("")?)
    };
    Ok(stage(
        "BitBasher",
        Flow::Primitive(n, out),
        config,
        &args,
        Some(&args),
    ))
}

pub(crate) fn inherited_word(p: &Fields, widths: &[u32]) -> Result<Output> {
    let (_, names) = input_names(p)?;
    let text = plain_text(p.raw("bitexpr")?)?;
    let (_, width) = BitParser {
        rest: &text,
        names,
        widths,
    }
    .expression()?;
    word(p, width.context("missing input width")?, "1")
}
