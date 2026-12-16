use super::{Flow, Flow::Separate, StageEmit, StageSpec, StreamStage};
use crate::{
    expr::Value,
    lean::{list, quote},
    params::Fields,
    sysgen,
};
use anyhow::{Context, Result, bail, ensure};
use num_rational::BigRational;
use num_traits::ToPrimitive;

pub(super) const FAMILIES: &[&str] = &[
    "addr_bram_vacc",
    "dsp48e_bram_vacc",
    "simple_bram_vacc",
    "vacc_async",
    "vacc_tvg",
    "bus_accumulator",
    "bus_adder_tree",
    "bus_addsub",
    "bus_constant",
    "bus_convert",
    "bus_delay",
    "bus_dual_port_ram",
    "bus_logical",
    "bus_maddsub",
    "bus_mult",
    "bus_mux",
    "bus_negate",
    "bus_register",
    "bus_relational",
    "bus_replicate",
    "bus_scale",
    "bus_single_port_ram",
];

pub(super) fn resolve(ctx: &StageEmit) -> Option<Result<StageSpec>> {
    let p = Mask { fields: &ctx.p };
    Some(match ctx.entry.family {
        "addr_bram_vacc" | "dsp48e_bram_vacc" | "simple_bram_vacc" | "vacc_async" => vacc(ctx, &p),
        "vacc_tvg" => vacc_tvg(ctx, &p),
        "bus_accumulator" => accumulator(ctx, &p),
        "bus_adder_tree" => adder_tree(ctx, &p),
        "bus_addsub" => addsub(ctx, &p),
        "bus_constant" => constant(ctx, &p),
        "bus_convert" => convert(ctx, &p),
        "bus_delay" | "bus_mux" | "bus_register" => packed_bus(ctx, &p),
        "bus_dual_port_ram" | "bus_single_port_ram" => ram(ctx, &p),
        "bus_logical" => logical(ctx, &p),
        "bus_maddsub" | "bus_mult" => multiply(ctx, &p),
        "bus_negate" => negate(ctx, &p),
        "bus_relational" => relational(ctx, &p),
        "bus_replicate" => replicate(ctx, &p),
        "bus_scale" => scale(ctx, &p),
        _ => return None,
    })
}

const MISC: Flow = Separate(" (miscTy : Casper.HW.Ty)", " miscTy");
const EXPAND: Flow = Separate(
    " (miscTy : Casper.HW.Ty) (v : Casper.Fixed.BusExpand.Value)",
    " miscTy v",
);

// A few spec theorems take extra elaboration evidence after the block arguments.
fn stream(
    ctx: &StageEmit,
    flow: Flow,
    config: String,
    args: &str,
    evidence: &str,
    sync: Option<(u64, &str)>,
) -> StageSpec {
    let ns = ctx.entry.simulink_ns;
    StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow,
        config,
        block: format!("{ns}.block {args}"),
        spec: format!("{ns}.spec {args}{evidence}"),
        sync: sync.map(|(d, h)| (d, format!("{ns}.sync {args}{h}"))),
    })
}

// Defaults apply only to absent fields. In particular, never turn a failed
// workspace lookup into a default value or splice mask text into a Lean term.
struct Mask<'a> {
    fields: &'a Fields<'a>,
}

impl Mask<'_> {
    fn has(&self, key: &str) -> bool {
        self.fields.0.contains_key(key)
    }

    fn nat(&self, key: &str, default: u32) -> Result<u32> {
        if self.has(key) {
            self.fields.nat(key)
        } else {
            Ok(default)
        }
    }

    fn flag(&self, key: &str, default: bool) -> Result<bool> {
        if self.has(key) {
            self.fields.flag(key)
        } else {
            Ok(default)
        }
    }

    fn latency(&self, default: u32) -> Result<u64> {
        let key = if self.has("csp_latency") {
            "csp_latency"
        } else {
            "latency"
        };
        Ok(self.nat(key, default)?.into())
    }

    fn choice(&self, key: &str, options: &[&'static str]) -> Result<&'static str> {
        if !self.has(key) {
            return Ok(options[0]);
        }
        let value = self.fields.get(key)?;
        options
            .iter()
            .copied()
            .find(|&v| v == value)
            .with_context(|| format!("unsupported {key}={value:?}"))
    }

    fn values(&self, key: &str) -> Result<Vec<Value>> {
        // bus_expand normalizes column vectors to rows. Evaluate each element
        // separately so a genuine matrix cannot be flattened into a vector.
        let text = self.fields.1.popup(self.fields.raw(key)?)?;
        if let Some(body) = text.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
            && body.contains(';')
        {
            ensure!(body.split(';').count() <= 65536, "too many lanes in {key}");
            return body
                .split(';')
                .map(|cell| {
                    let v = self.fields.1.eval(cell.trim())?;
                    v.number()?;
                    Ok(v)
                })
                .collect();
        }
        match self.fields.value(key)? {
            Value::Array(xs, len) => {
                ensure!(
                    xs.len() == len && len > 0,
                    "{key} must be a nonempty vector"
                );
                Ok(xs)
            }
            x => Ok(vec![x]),
        }
    }

    fn ints(&self, key: &str, default: &[i32]) -> Result<Vec<i32>> {
        if !self.has(key) {
            return Ok(default.to_vec());
        }
        self.values(key)?
            .iter()
            .map(|v| {
                v.integer()?
                    .to_i32()
                    .with_context(|| format!("expected integer lanes for {key}"))
            })
            .collect()
    }

    fn format(&self, suffix: &str, widths: &[i32], bp: i32) -> Result<Format> {
        Ok(Format {
            w: self.ints(&format!("n_bits_{suffix}"), widths)?,
            bp: self.ints(&format!("bin_pt_{suffix}"), &[bp])?,
            ty: self.ints(&format!("type_{suffix}"), &[1])?,
        })
    }

    fn floating(&self, exp: u32, frac: u32) -> Result<Float> {
        let enabled = self.flag("floating_point", false)?;
        let custom = matches!(
            self.choice("float_type", &["single", "custom", "1", "2"])?,
            "custom" | "2"
        );
        let e = self.nat("exp_width", exp)?;
        let f = self.nat("frac_width", frac)?;
        if enabled && custom {
            ensure!(
                e >= 2 && f >= 2 && u64::from(e) + u64::from(f) <= i32::MAX as u64,
                "invalid custom floating format"
            );
        }
        Ok(Float {
            enabled,
            selector: if custom { 2 } else { 1 },
            exp: e,
            frac: f,
        })
    }
}

struct Float {
    enabled: bool,
    selector: u8,
    exp: u32,
    frac: u32,
}

impl Float {
    fn widths(&self) -> (u32, u32) {
        if self.selector == 2 {
            (self.exp, self.frac)
        } else {
            (8, 24)
        }
    }
}

// MATLAB scalar broadcasting is local to a descriptor group. Some output
// groups may also be repeated as a pattern across the input bus.
fn count(lengths: &[usize]) -> Result<usize> {
    let n = lengths.iter().copied().max().unwrap_or(0);
    ensure!(
        n > 0 && lengths.iter().all(|&k| k == 1 || k == n),
        "incompatible bus descriptor lengths {lengths:?}"
    );
    Ok(n)
}

fn lanes(n: usize, complex: bool) -> impl Iterator<Item = usize> {
    (0..n).flat_map(move |i| std::iter::repeat_n(i, if complex { 2 } else { 1 }))
}

fn select(x: i32, modes: &[&'static str]) -> Result<&'static str> {
    modes
        .get(x as usize)
        .copied()
        .with_context(|| format!("invalid bus selector {x}"))
}

const KINDS: &[&str] = &["unsigned", "signed", "boolean"];

struct Format {
    w: Vec<i32>,
    bp: Vec<i32>,
    ty: Vec<i32>,
}

impl Format {
    fn len(&self) -> Result<usize> {
        count(&[self.w.len(), self.bp.len(), self.ty.len()])
    }
    fn at(&self, i: usize) -> (i32, i32, i32) {
        (
            self.w[i % self.w.len()],
            self.bp[i % self.bp.len()],
            self.ty[i % self.ty.len()],
        )
    }
    fn input(&self) -> Result<usize> {
        let n = self.len()?;
        for i in 0..n {
            let (w, b, t) = self.at(i);
            ensure!(
                w > 0 && b <= w && (0..=2).contains(&t) && (t != 2 || (w == 1 && b == 0)),
                "invalid input format at lane {}",
                i + 1
            );
        }
        Ok(n)
    }
    fn output(&self, logical: bool) -> Result<usize> {
        let n = self.len()?;
        for i in 0..n {
            let (w, b, t) = self.at(i);
            ensure!(
                w > 0 && (logical || b <= w) && (0..=1).contains(&t),
                "invalid output format at lane {}",
                i + 1
            );
        }
        Ok(n)
    }
    fn lean_lanes(&self, n: usize, complex: bool) -> String {
        list(lanes(n, complex).map(|i| {
            let (w, b, t) = self.at(i);
            format!("⟨{w}, {b}, .{}⟩", KINDS[t as usize])
        }))
    }
    fn rows(&self) -> String {
        format!(".row {:?}, .row {:?}, .row {:?}", self.w, self.bp, self.ty)
    }
}

fn vacc(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let family = ctx.entry.family;
    let dsp = family == "dsp48e_bram_vacc";
    let asynchronous = family == "vacc_async";
    let l = p.nat("vec_len", if family == "addr_bram_vacc" { 16 } else { 8 })?;
    let w = p.nat(
        if dsp { "n_bits_out" } else { "n_bits" },
        if asynchronous { 64 } else { 32 },
    )?;
    let bp = p.nat(
        if dsp { "bin_pt_in" } else { "bin_pt" },
        if asynchronous { 32 } else { 0 },
    )?;
    ensure!((1..=4096).contains(&w) && bp <= w, "invalid vacc format");
    let a = if p.has("arith_type") {
        sysgen::arith(p.fields)?
    } else {
        ".signed"
    };
    let delay = u64::from(l);
    let (ty, value, sync, proof) = match family {
        "addr_bram_vacc" => {
            ensure!(l >= 8, "addr_bram_vacc needs vec_len >= 8");
            (
                "Casper.AddrBramVacc.Configuration",
                format!("⟨{l}, {w}, {bp}, {a}⟩"),
                Some(delay + 1),
                " (by unfold Casper.AddrBramVacc.Legal; decide)",
            )
        }
        "dsp48e_bram_vacc" => {
            ensure!(l >= 6 && w <= 32, "invalid DSP48E vacc dimensions");
            (
                "Casper.Dsp48eBramVacc.Config",
                format!("⟨{l}, {w}, {bp}, {a}, by decide, by decide, by decide, by decide⟩"),
                Some(delay),
                "",
            )
        }
        "simple_bram_vacc" => {
            ensure!(l >= 6, "simple_bram_vacc needs vec_len >= 6");
            (
                "Casper.SimpleBramVacc.Config",
                format!(
                    "⟨{}, by decide, {w}, by decide, {bp}, {a}, by decide, by decide⟩",
                    l - 4
                ),
                Some(delay),
                "",
            )
        }
        _ => {
            ensure!(
                (3..=53).contains(&l),
                "invalid asynchronous vacc depth exponent"
            );
            (
                "Casper.VaccAsync.Config",
                format!("⟨{l}, {w}, by decide, {bp}, {a}⟩"),
                None,
                "",
            )
        }
    };
    Ok(stream(
        ctx,
        Separate(" (ty : Casper.HW.Ty)", " ty"),
        ctx.config(ty, &value),
        &format!("ty cfg{}", ctx.i),
        proof,
        sync.map(|d| (d, "")),
    ))
}

fn vacc_tvg(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let len = if p.has("len") {
        p.fields
            .value("len")?
            .integer()?
            .to_u64()
            .context("invalid len")?
    } else {
        139264
    };
    ensure!((1..=1 << 32).contains(&len), "invalid vacc_tvg length");
    let config = format!(
        "def cfg{i} (fmt : Casper.VaccTvg.DataFormat) : Casper.VaccTvg.Config := ⟨{len}, by decide, by decide, fmt⟩\n"
    );
    // Simulink.sync is for withSelector only. The public input can select a different pulse.
    Ok(ctx.stream(
        Separate(
            " (fmt : Casper.VaccTvg.DataFormat) (regs : Nat → Casper.VaccTvg.Registers)",
            " fmt regs",
        ),
        config,
        &format!("(cfg{i} fmt) regs"),
        None,
        "",
    ))
}

fn accumulator(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let input = p.format("in", &[8; 4], 0)?;
    let n = input.input()?;
    let w = p.ints("n_bits_out", &[16])?;
    let ov = p.ints("overflow", &[1])?;
    ensure!(
        n.is_multiple_of(count(&[w.len(), ov.len()])?)
            && w.iter().all(|&x| x > 0)
            && ov.iter().all(|x| (0..=2).contains(x)),
        "invalid accumulator output pattern"
    );
    let (r, e, c, m) = (
        p.flag("reset", true)?,
        p.flag("enable", true)?,
        p.flag("cmplx", false)?,
        p.flag("misc", true)?,
    );
    let raw = format!(
        "⟨{}, .row {w:?}, .row {ov:?}, {r}, {e}, {c}, {m}⟩",
        input.rows()
    );
    let config = ctx.config(
        "Casper.BusAccumulator.Config",
        &format!("(Casper.BusAccumulator.resolve {raw}).toOption.get (by rfl)"),
    );
    Ok(ctx.stream(
        MISC,
        config,
        &format!("cfg{} miscTy", ctx.i),
        (!r && !e).then_some(1),
        " rfl",
    ))
}

fn adder_tree(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let n = p.nat("n_busses", 5)?;
    ensure!(n >= 2, "adder tree needs at least two busses");
    let f = p.floating(8, 24)?;
    let k = p.nat("num_float_vec", 1)?;
    let input = Format {
        w: p.ints("n_bits", &[8, 7, 3, 4])?,
        bp: p.ints("bin_pts", &[6, 6, 2, 2])?,
        ty: p.ints("dtypes", &[0, 1, 0, 1])?,
    };
    if f.enabled {
        let (e, b) = f.widths();
        ensure!(
            k > 0 && (4..=16).contains(&e) && (4..=64).contains(&b) && b + 3 <= 1 << (e - 1),
            "invalid floating adder tree format"
        );
    } else {
        input.input()?;
    }
    let d = p.nat("add_latency", 1)?;
    let first = p.flag("first_stage_hdl", false)?;
    let imp = p.choice("adder_imp", &["Fabric", "Behavioral", "DSP48"])?;
    let misc = p.flag("misc", true)?;
    let config = format!(
        "def raw{i} : Casper.BusAdderTree.Config := ⟨{n}, {:?}, {:?}, {:?}, .numeric [{}], {}, {}, {}, {k}, {d}, {first}, \"{imp}\", {misc}, true⟩\ndef cfg{i} : Casper.BusAdderTree.Resolved :=\n  (show Option Casper.BusAdderTree.Resolved from match Casper.BusAdderTree.resolve raw{i} with\n   | .ready r => some r\n   | _ => none).get (by rfl)\n",
        input.w,
        input.bp,
        input.ty,
        u8::from(f.enabled),
        f.selector,
        f.exp,
        f.frac
    );
    Ok(stream(
        ctx,
        MISC,
        config,
        &format!("cfg{i} miscTy"),
        &format!(" raw{i} rfl"),
        Some((u64::from((n - 1).ilog2() + 1) * u64::from(d), "")),
    ))
}

const ADD_IMPL: &[&str] = &["fabric core", "behavioral HDL", "DSP48 core"];

fn addsub(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let a = p.format("a", &[8], 3)?;
    let b = p.format("b", &[4], 3)?;
    let out = p.format("out", &[8], 3)?;
    let op = p.ints("opmode", &[0])?;
    let ov = p.ints("overflow", &[1])?;
    let q = p.ints("quantization", &[0])?;
    let f = p.floating(6, 19)?;
    let n = if f.enabled {
        count(&[a.w.len(), b.w.len()])?
    } else {
        let n = count(&[a.input()?, b.input()?])?;
        ensure!(
            count(&[n, out.output(false)?, ov.len(), q.len()])? == n
                && ov.iter().all(|x| (0..=2).contains(x))
                && q.iter().all(|x| (0..=1).contains(x)),
            "invalid addsub output pattern"
        );
        n
    };
    ensure!(
        count(&[n, op.len()])? == n && op.iter().all(|x| (0..=1).contains(x)),
        "invalid addsub mode"
    );
    let (complex, misc, asyn) = (
        p.flag("cmplx", true)?,
        p.flag("misc", true)?,
        p.flag("async", false)?,
    );
    let imp = p.choice("add_implementation", ADD_IMPL)?;
    let d = p.latency(1)?;
    let pipe = p.flag("pipeline_en", false)?;
    let pd = p.nat("pipeline_latency", 0)?;
    let [a, b, out] = [&a, &b, &out]
        .map(|x| format!("⟨{:?}, .row⟩, ⟨{:?}, .row⟩, ⟨{:?}, .row⟩", x.w, x.bp, x.ty));
    let raw = format!(
        "⟨⟨{op:?}, .row⟩, {a}, {b}, {out}, ⟨{q:?}, .row⟩, ⟨{ov:?}, .row⟩, {complex}, {misc}, {asyn}, {}, {}, {}, {}, \"{imp}\", {d}, {pipe}, {pd}⟩",
        f.enabled, f.selector, f.exp, f.frac
    );
    let config = format!(
        "def raw{i} : Casper.BusAddsubFamily.Params := {raw}\ndef cfg{i} : Casper.BusAddsubFamily.Config :=\n  (show Option Casper.BusAddsubFamily.Config from match Casper.BusAddsubFamily.resolveConfig raw{i} with\n   | .generated c => some c\n   | _ => none).get (by rfl)\n"
    );
    let delay = d + if pipe { 2 * u64::from(pd) } else { 0 };
    Ok(stream(
        ctx,
        MISC,
        config,
        &format!("cfg{i} miscTy"),
        &format!(" raw{i} rfl"),
        (!asyn).then_some((delay, " rfl")),
    ))
}

fn constant(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let values = if p.has("values") {
        p.values("values")?
    } else {
        vec![Value::Number(BigRational::from_integer(1.into())); 3]
    };
    let fmt = Format {
        w: p.ints("n_bits", &[8, 8, 1])?,
        bp: p.ints("bin_pts", &[7, 0, 0])?,
        ty: p.ints("types", &[1, 0, 2])?,
    };
    let n = count(&[values.len(), fmt.len()?])?;
    let mut ls = Vec::new();
    for i in 0..n {
        let (w, b, t) = fmt.at(i);
        let kind = select(t, KINDS)?;
        let val = &values[i % values.len()];
        let (width, bp) = if t == 2 { (1, 0) } else { (w, b) };
        ensure!(
            width > 0 && bp.unsigned_abs() <= 4096,
            "invalid constant format"
        );
        let scaled = val.number()? * BigRational::from_integer(2.into()).pow(bp);
        ensure!(
            scaled.is_integer(),
            "inexact constant {val} at binary point {bp}"
        );
        let raw = scaled.to_integer();
        let literal = quote(&val.to_string());
        ls.push(format!(
            "⟨⟨{literal}, {w}, {b}, .{kind}⟩, ⟨{width}, {bp}, {raw}⟩⟩"
        ));
    }
    let config = ctx.config("List Casper.Blocks.BusConstantLane", &list(ls));
    Ok(ctx.stream(Separate("", ""), config, &format!("cfg{}", ctx.i), None, ""))
}

fn convert(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let input = p.format("in", &[8; 3], 8)?;
    let out = p.format("out", &[8], 4)?;
    let n = input.input()?;
    let q = p.ints("quantization", &[1])?;
    let ov = p.ints("overflow", &[1])?;
    ensure!(
        n.is_multiple_of(count(&[out.len()?, q.len(), ov.len()])?),
        "invalid conversion output pattern"
    );
    let d = p.latency(2)?;
    let (misc, of, c) = (
        p.flag("misc", true)?,
        p.flag("of", true)?,
        p.flag("cmplx", false)?,
    );
    // Retiming does not affect Configuration, but still validate its mask value.
    p.flag("reg_retiming", true)?;
    let mut ls = Vec::new();
    for i in lanes(n, c) {
        let (w, b, t) = input.at(i);
        let (m, bp, sign) = out.at(i);
        let signed = select(sign, &["false", "true"])?;
        ensure!(m > 0, "invalid conversion output width");
        if of && sign == 1 {
            ensure!(
                w <= 4096 && m <= 4096 && b >= 0 && (0..=m).contains(&bp),
                "invalid signed overflow conversion"
            );
        }
        let kind = KINDS[t as usize];
        let quant = select(q[i % q.len()], &["truncate", "roundAway", "roundEven"])?;
        let overflow = select(ov[i % ov.len()], &["wrap", "saturate", "error"])?;
        ls.push(format!(
            "⟨{w}, {m}, {b}, {bp}, .{kind}, {signed}, .{quant}, .{overflow}⟩"
        ));
    }
    let config = ctx.config(
        "Casper.BusConvertFamily.Configuration",
        &format!("⟨{}, {d}, {misc}, {of}, {c}⟩", list(ls)),
    ) + &ctx.legal("Casper.BusConvertFamily.Valid");
    let proof = format!(" ok{}", ctx.i);
    // The width bound on the caller's busTy remains an explicit premise of spec.
    Ok(stream(
        ctx,
        Separate(" (busTy : Casper.BusConvertFamily.BusType)", " busTy"),
        config,
        &format!("cfg{} busTy", ctx.i),
        &proof,
        Some((d, &proof)),
    ))
}

fn packed_bus(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let (default, register) = match ctx.entry.family {
        "bus_register" => (&[8][..], true),
        "bus_mux" => (&[8, 7, 3, 4][..], false),
        _ => (&[8, 8][..], false),
    };
    let complex = p.flag("cmplx", register)?;
    let m = p.flag("misc", register)?;
    let mut ws = p.ints("n_bits", default)?;
    for w in &mut ws {
        ensure!(*w > 0, "nonpositive bus width");
        if complex {
            *w = w.checked_mul(2).context("complex width overflow")?;
        }
    }
    if ctx.entry.family == "bus_mux" {
        let n = p.nat("n_inputs", 1)?;
        ensure!(
            (1..=1024).contains(&n) && ws.len() <= 1024,
            "invalid bus_mux input count"
        );
        let d = p.nat("mux_latency", 0)?;
        let config = ctx.config(
            "Casper.Fixed.BusMux.Config",
            &format!("⟨{n}, {ws:?}, {d}, {m}⟩"),
        );
        return Ok(stream(
            ctx,
            Separate(
                " (miscTy : Casper.HW.Ty) (v : Casper.Fixed.BusMux.Values)",
                " miscTy v",
            ),
            config,
            &format!("cfg{i} miscTy v"),
            " (by unfold Casper.Fixed.BusMux.Legal; decide)",
            Some((d.into(), "")),
        ));
    }
    let e = p.flag("enable", true)?;
    if register {
        let r = p.flag("reset", true)?;
        let config = ctx.config("List Int", &format!("{ws:?}"));
        // The sync theorem specializes reset and enable to false in its signature.
        let args = format!("cfg{i} {r} {e} {m} miscTy");
        let ns = ctx.entry.simulink_ns;
        return Ok(StageSpec::Streaming(StreamStage {
            imports: vec![ctx.entry.lean_module],
            flow: MISC,
            config,
            block: format!("{ns}.block {args}"),
            spec: format!("{ns}.spec {args}"),
            sync: (!r && !e).then(|| (1, format!("{ns}.sync cfg{i} {m} miscTy rfl"))),
        }));
    }
    let d = p.latency(1)?;
    let retime = p.flag("reg_retiming", true)?;
    ensure!(!e || d > 0, "enabled bus_delay needs positive latency");
    let config = ctx.config(
        "Casper.Fixed.BusDelay.Config",
        &format!("⟨{ws:?}, {d}, {e}, {m}, {retime}⟩"),
    );
    Ok(stream(
        ctx,
        EXPAND,
        config,
        &format!("cfg{i} miscTy v"),
        " (by unfold Casper.Fixed.BusDelay.Legal; decide)",
        (!e).then_some((d, " (by decide)")),
    ))
}

fn relational(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let a = p.format("a", &[8; 2], 0)?;
    let b = p.format("b", &[8], 0)?;
    let (na, nb) = (a.input()?, b.input()?);
    count(&[na, nb])?;
    let mode = match p.choice("mode", &["a=b", "a!=b", "a<b", "a>b", "a<=b", "a>=b"])? {
        "a=b" => "eq",
        "a!=b" => "ne",
        "a<b" => "lt",
        "a>b" => "gt",
        "a<=b" => "le",
        _ => "ge",
    };
    let (d, e, m) = (p.latency(1)?, p.flag("en", false)?, p.flag("misc", false)?);
    let config = ctx.config(
        "Casper.Fixed.BusRelational.Config",
        &format!(
            "⟨{}, {}, .{mode}, {d}, {e}, {m}⟩",
            a.lean_lanes(na, false),
            b.lean_lanes(nb, false)
        ),
    );
    Ok(stream(
        ctx,
        Separate(
            " (miscTy : Casper.HW.Ty) (v : Casper.Fixed.BusRelational.Counts)",
            " miscTy v",
        ),
        config,
        &format!("cfg{} miscTy v", ctx.i),
        " (by decide)",
        (!e || d == 0).then_some((d, " (by decide)")),
    ))
}

fn scale(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let input = p.format("in", &[9; 4], 8)?;
    let fs = p.ints("scale_factor", &[-1])?;
    let n = count(&[input.input()?, fs.len()])?;
    let (c, m) = (p.flag("cmplx", false)?, p.flag("misc", true)?);
    let factors: Vec<_> = lanes(n, c).map(|i| fs[i % fs.len()]).collect();
    let config = ctx.config(
        "Casper.Fixed.BusScale.Config",
        &format!("⟨{}, {factors:?}, .double, {m}⟩", input.lean_lanes(n, c)),
    );
    Ok(stream(
        ctx,
        EXPAND,
        config,
        &format!("cfg{} miscTy v", ctx.i),
        " (by unfold Casper.Fixed.BusScale.Legal Casper.Fixed.BusExpand.Legal; decide)",
        Some((0, "")),
    ))
}

fn replicate(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let n = p.nat("replication", 8)?;
    ensure!(n > 0, "empty bus replication");
    let d = p.latency(4)?;
    let m = if p.flag("misc", true)? { "on" } else { "off" };
    let imp = p.choice("implementation", &["core", "behavioral"])?;
    // floor and ceil of the d-th root, without rounding perfect powers down.
    // At zero latency the initializer never visits a fanout stage.
    let (lo, hi) = if d == 0 {
        (1, 1)
    } else {
        let mut lo = 1u32;
        let mut hi = n;
        while lo < hi {
            let mid = lo + (hi - lo).div_ceil(2);
            if mid.checked_pow(d as u32).is_some_and(|v| v <= n) {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
        (
            lo,
            if lo.checked_pow(d as u32) == Some(n) {
                lo
            } else {
                lo + 1
            },
        )
    };
    let config = ctx.config(
        "Casper.Blocks.BusReplicateResolved.Config",
        &format!("⟨some {n}, {d}, \"{m}\", \"{imp}\", {lo}, {hi}⟩"),
    );
    Ok(ctx.stream(
        Separate(" (dataTy miscTy : Casper.HW.Ty)", " dataTy miscTy"),
        config,
        &format!("cfg{i}.resolve dataTy miscTy cfg{i} rfl"),
        Some(d),
        "",
    ))
}

fn negate(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let mut ws = p.ints("n_bits_in", &[8; 3])?;
    let mut bs = p.ints("bin_pt_in", &[8])?;
    let ov = p.ints("overflow", &[1])?;
    let (c, m, d) = (
        p.flag("cmplx", false)?,
        p.flag("misc", false)?,
        p.latency(2)?,
    );
    let f = p.floating(8, 24)?;
    let k = p.nat("n_vectors", 1)?;
    let (mode, frac) = if f.enabled {
        let (e, frac) = f.widths();
        ensure!((1..=65536).contains(&k), "invalid floating vector count");
        ws = vec![(e + frac) as i32; k as usize];
        bs = vec![0];
        ("floating", frac)
    } else {
        ("fixed", f.frac)
    };
    let n = count(&[ws.len(), bs.len()])?;
    ensure!(n.is_multiple_of(ov.len()), "invalid overflow pattern");
    let mut ls = vec![];
    for i in lanes(n, c) {
        let (w, b) = (ws[i % ws.len()], bs[i % bs.len()]);
        ensure!(w > 0 && b <= w, "invalid negate input");
        let op = select(ov[i % ov.len()], &["wrap", "saturate", "flagError"])?;
        ls.push(format!("⟨{w}, {b}, .{op}⟩"));
    }
    let config = ctx.config(
        "Casper.BusNegateFull.Circuit",
        &format!("⟨{}, .{mode}, {frac}, {d}, {m}⟩", list(ls)),
    ) + &ctx.legal("Casper.BusNegateFull.Circuit.Valid");
    let proof = format!(" ok{}", ctx.i);
    Ok(stream(
        ctx,
        MISC,
        config,
        &format!("cfg{} miscTy", ctx.i),
        &proof,
        Some((d, &proof)),
    ))
}

fn logical(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let a = p.format("a", &[8; 8], 3)?;
    let b = p.format("b", &[4; 8], 3)?;
    let out = p.format("out", &[8], 3)?;
    let (na, nb) = (a.input()?, b.input()?);
    let n = count(&[na, nb])?;
    ensure!(
        count(&[n, out.output(true)?])? == n,
        "excess logical output lanes"
    );
    let (d, en, complex, misc, align) = (
        p.latency(1)?,
        p.flag("en", true)?,
        p.flag("cmplx", true)?,
        p.flag("misc", true)?,
        p.flag("align_bp", false)?,
    );
    ensure!(
        align || (0..n).all(|i| a.at(i).1 == b.at(i).1),
        "logical operands require equal binary points when align_bp is off"
    );
    let op = p
        .choice(
            "logical_function",
            &["AND", "NAND", "OR", "NOR", "XOR", "XNOR"],
        )?
        .to_ascii_lowercase();
    let checked = |fmt: &Format, k| {
        list(lanes(k, complex).map(|i| {
            let (w, b, t) = fmt.at(i);
            format!(
                "⟨⟨{w}, {b}, .{}⟩, by unfold Casper.Blocks.BusExpandMixedLane.Valid; decide⟩",
                KINDS[t as usize]
            )
        }))
    };
    let output = list(lanes(n, complex).map(|i| {
        let (w, b, t) = out.at(i);
        format!("⟨{w}, .{}, {b}, false⟩", KINDS[t as usize])
    }));
    let config = ctx.config(
        "Casper.BusLogical.BusLogicalChecked",
        &format!(
            "⟨{}, {}, {output}, {n}, {d}, {en}, {complex}, {misc}, {align}, .{op},\n\
             by decide, by decide, by decide, by decide, by decide, \
             by unfold Casper.BusLogical.OutputValid; decide, by decide, by decide⟩",
            checked(&a, na),
            checked(&b, nb)
        ),
    );
    Ok(ctx.stream(
        MISC,
        config,
        &format!("cfg{} miscTy", ctx.i),
        (!en || d == 0).then_some(d),
        " (by decide)",
    ))
}

fn multiply(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let madd = ctx.entry.family == "bus_maddsub";
    // bus_mult's zero-width library template has no circuit. Use an active
    // eight-bit A for a missing width only, as for bus_addsub and bus_maddsub.
    let a = if madd {
        p.format("a", &[8; 4], 3)?
    } else {
        p.format("a", &[8], 4)?
    };
    let b = p.format("b", &[4], 3)?;
    let out = p.format("out", &[12], 7)?;
    let ca = p.flag("cmplx_a", false)?;
    let mult = u64::from(p.nat("mult_latency", 3)?);
    let add = u64::from(p.nat("add_latency", 1)?);
    let fan = p.nat("max_fanout", 2)?;
    ensure!(fan > 0, "max_fanout must be positive");
    let imp = p.choice(
        "multiplier_implementation",
        &[
            "behavioral HDL",
            "embedded multiplier core",
            "standard core",
        ],
    )?;
    let ov = p.ints("overflow", &[0])?;
    let q = p.ints("quantization", &[0])?;
    let check_output = |n: usize| -> Result<()> {
        let k = count(&[out.output(false)?, ov.len(), q.len()])?;
        let max_quantization = if madd { 1 } else { 2 };
        ensure!(
            n.is_multiple_of(k)
                && ov.iter().all(|x| (0..=2).contains(x))
                && q.iter().all(|x| (0..=max_quantization).contains(x)),
            "invalid multiplier output pattern"
        );
        Ok(())
    };
    let i = ctx.i;
    if madd {
        let c = p.format("c", &[4; 4], 3)?;
        check_output(a.input()?.max(b.input()?).max(c.input()?))?;
        let ab = p.flag("replicate_ab", p.flag("replication_ab", true)?)?;
        let rc = p.flag("replicate_c", p.flag("replication_c", false)?)?;
        ensure!(!ab || mult > 0, "replicate_ab requires mult_latency >= 1");
        let op = p.choice("opmode", &["Addition", "Subtraction"])?;
        let adder = p.choice("add_implementation", ADD_IMPL)?;
        let asyn = p.flag("async_add", true)?;
        let align = p.flag("align_c", false)?;
        let raw = format!(
            "⟨{}, {ca}, {}, {mult}, \"{imp}\", {ab}, \"{op}\", {}, \"{adder}\", {add}, {asyn}, {align}, {rc}, {}, .row {q:?}, .row {ov:?}, {fan}, 1⟩",
            a.rows(),
            b.rows(),
            c.rows(),
            out.rows()
        );
        let config = ctx.config(
            "Casper.BusMaddsub.Resolved",
            &format!("(Casper.BusMaddsub.resolve {raw}).toOption.join.get (by rfl)"),
        );
        let aligned = !asyn && (align || u64::from(rc) == mult);
        return Ok(ctx.stream(
            Separate("", ""),
            config,
            &format!("cfg{i}"),
            aligned.then_some(mult + add),
            " rfl",
        ));
    }
    let cb = p.flag("cmplx_b", true)?;
    let f = p.floating(8, 24)?;
    let va = p.nat("input_vec_a", 1)?;
    let vb = p.nat("input_vec_b", 1)?;
    if f.enabled {
        ensure!(va > 0 && vb > 0, "invalid multiplier vector count");
    } else {
        let n = a.input()?.max(b.input()?);
        check_output(n)?;
        if ca && cb {
            for j in 0..n {
                let (x, y, z) = (a.at(j), b.at(j), out.at(j));
                ensure!(
                    x.2 != 1 || y.2 != 1 || z.2 != 1 || x.1.min(y.1).min(z.1) >= 0,
                    "negative binary point on signed complex multiplier"
                );
            }
        }
    }
    let pipe = p.flag("pipeline_cmult_en", false)?;
    let pd = u64::from(p.nat("pipeline_latency", 2)?);
    let misc = p.flag("misc", true)?;
    let conv = u64::from(p.nat("conv_latency", 1)?);
    let fd = u64::from(p.nat("fan_latency", 0)?);
    let raw = format!(
        "⟨{}, {ca}, {}, {cb}, {}, .row {ov:?}, .row {q:?}, {}, {}, {}, {}, {va}, {vb}, {pipe}, {pd}, {misc}, {mult}, {add}, {conv}, {fan}, {fd}, \"{imp}\"⟩",
        a.rows(),
        b.rows(),
        out.rows(),
        f.enabled,
        f.selector,
        f.exp,
        f.frac
    );
    let config = ctx.config(
        "Casper.BusMultFamily.Resolved",
        &format!("(Casper.BusMultFamily.resolve {raw}).toOption.join.get (by rfl)"),
    );
    let mut delay = fd + mult;
    if ca && cb {
        delay += add;
        if !f.enabled {
            delay += conv;
        }
        if pipe && imp == "embedded multiplier core" {
            delay += pd;
        }
    }
    Ok(ctx.stream(MISC, config, &format!("cfg{i} miscTy"), Some(delay), ""))
}

// Only the matrix geometry enters Config. The actual initial RAM contents
// are explicit arguments of the Lean block and spec, including nonzero rows.
fn ram_size(p: &Mask, columns: usize) -> Result<(u32, usize)> {
    if !p.has("init_vector") {
        return Ok((p.nat("depth", 8192)?, columns));
    }
    let text = p.fields.1.popup(p.fields.raw("init_vector")?)?;
    let dims = |dims: &str| -> Result<(u32, usize)> {
        let Value::Array(xs, _) = p.fields.1.eval(&format!("[{dims}]"))? else {
            bail!("invalid RAM dimensions")
        };
        ensure!((1..=2).contains(&xs.len()), "invalid RAM dimensions");
        let rows = xs[0].integer()?.to_u32().context("invalid RAM depth")?;
        let cols = xs[xs.len() - 1]
            .integer()?
            .to_usize()
            .context("invalid RAM columns")?;
        Ok((rows, cols))
    };
    // The expression evaluator retains MATLAB length, but not orientation.
    // Read dimensions directly for the conventional zeros/ones initializers.
    if let Some(args) = text
        .strip_prefix("zeros(")
        .or_else(|| text.strip_prefix("ones("))
        .and_then(|s| s.strip_suffix(')'))
    {
        return dims(args);
    }
    if let Some(body) = text.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
        && body.contains(';')
    {
        let mut n = None;
        let mut depth = 0;
        for row in body.split(';') {
            let Value::Array(xs, _) = p.fields.1.eval(&format!("[{row}]"))? else {
                bail!("invalid RAM row")
            };
            for x in &xs {
                x.number()?;
            }
            ensure!(n.is_none_or(|k| k == xs.len()), "unequal RAM rows");
            n = Some(xs.len());
            depth += 1;
        }
        return Ok((depth, n.unwrap_or(0)));
    }
    let transposed = text.ends_with('\'') || text.ends_with("]']");
    let v = if transposed {
        let body = text
            .strip_prefix("[[")
            .and_then(|s| s.strip_suffix("]']"))
            .or_else(|| text.strip_suffix('\''))
            .context("unsupported RAM transpose")?;
        p.fields.1.eval(body)?
    } else {
        p.fields.value("init_vector")?
    };
    match v {
        Value::Array(xs, len) => {
            ensure!(
                xs.len() == len,
                "RAM matrix needs explicit row and column dimensions"
            );
            for x in &xs {
                x.number()?;
            }
            if transposed {
                Ok((xs.len() as u32, 1))
            } else {
                Ok((1, xs.len()))
            }
        }
        scalar => {
            scalar.number()?;
            Ok((1, 1))
        }
    }
}

// BusDualPortRam.layoutFits also governs banked single-port RAM. The
// widest aligned candidate minimizes tile count, replication and bank size.
fn ram_layout(bits: u64, depth: u32, block: bool, lanes: u64, fan: u32) -> Result<()> {
    let rows = if block { (1 << 17) / lanes } else { 1 << 16 };
    let banks = u64::from(depth).div_ceil(rows);
    let tile = 36 / lanes * lanes;
    let tiles = bits.div_ceil(tile);
    let copies = tiles.div_ceil(u64::from(fan));
    let ports = 2 * tiles + 6 * copies;
    let spacing = (4096 / ports).clamp(1, 10);
    let width = 560 + 220 * ((tiles - 1) / 128);
    let height = 20
        + (400 + spacing * ports)
            .max(40 + 95 * tiles.min(128))
            .max(2 * (10 * tiles + 40));
    ensure!(
        tiles * 55 <= 32768 && banks <= (24767 / height) * (32317 / width),
        "infeasible banked RAM layout"
    );
    Ok(())
}

fn ram(ctx: &StageEmit, p: &Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let dual = ctx.entry.family == "bus_dual_port_ram";
    let mut ws = p.ints("n_bits", if dual { &[10; 8] } else { &[36] })?;
    let mut bp = p.ints("bin_pts", &[0])?;
    let (depth, cols) = ram_size(p, ws.len().max(bp.len()))?;
    ensure!(
        depth > 0 && cols > 0 && cols <= 65536 && count(&[cols, ws.len(), bp.len()])? == cols,
        "invalid RAM dimensions"
    );
    ensure!(ws.iter().all(|&w| w > 0), "invalid RAM width");
    ws.resize(cols, ws[0]);
    bp.resize(cols, bp[0]);
    let bits = ws.iter().map(|&w| w as u64).sum::<u64>();
    let fan = p.nat("max_fanout", if dual { 3 } else { 1 })?;
    ensure!(fan > 0, "max_fanout must be positive");
    let fd = p.nat("fan_latency", u32::from(dual))?;
    let rd = p.nat("bram_latency", 1)?;
    let block = if p.has("mem_type") {
        p.choice("mem_type", &["Block RAM", "Distributed memory"])? == "Block RAM"
    } else {
        dual
    };
    let opt = p
        .choice("bram_optimization", &["Speed", "Area"])?
        .to_ascii_lowercase();
    let misc = p.flag("misc", false)?;
    let mut regs = Vec::new();
    let mut imps = Vec::new();
    for suffix in if dual { &["a", "b"][..] } else { &[""][..] } {
        for pin in ["addr", "din", "we", "en"] {
            regs.push(p.flag(&format!("{pin}{suffix}_register"), true)?);
            let imp = p.choice(
                &format!("{pin}{suffix}_implementation"),
                &["behavioral", "core"],
            )?;
            imps.push(format!(".{imp}"));
        }
    }
    let delay = u64::from(rd) + if regs[0] { u64::from(fd) } else { 0 };
    let pins = format!(
        "⟨{}⟩, ⟨{}⟩",
        regs.iter()
            .map(bool::to_string)
            .collect::<Vec<_>>()
            .join(", "),
        imps.join(", ")
    );
    let geometry = format!("{ws:?}, {bp:?}, {depth}, {fd}, {rd}, {fan}");
    if dual {
        let a = p.flag("async_a", false)?;
        let b = p.flag("async_b", true)?;
        let ratio = if p.has("b_to_a_ratio_bits") {
            p.fields.int("b_to_a_ratio_bits")?
        } else {
            0
        };
        ensure!(
            ratio.unsigned_abs() <= 5
                && (block || ratio == 0)
                && depth.is_multiple_of(1 << ratio.max(0))
                && bits.is_multiple_of(1 << (-ratio).max(0)),
            "invalid dual RAM ratio"
        );
        ram_layout(bits, depth, block, 1 << (-ratio).max(0), fan)?;
        let order = p.choice("b_data_order", &["word", "tile"])?;
        let memory = if block { "block" } else { "distributed" };
        let config = ctx.config(
            "Casper.BusDualPortRam.Config",
            &format!(
                "⟨{geometry}, {ratio}, .{memory}, .{opt}, {a}, {b}, {misc}, {pins}, .{order}⟩"
            ),
        );
        let aligned = !a && !b && (fd == 0 || regs[0] == regs[4]);
        return Ok(ctx.stream(
            Separate(
                " (miscTy : Casper.HW.Ty) (initial : Casper.BusDualPortRam.InitialMemory)",
                " miscTy initial",
            ),
            config,
            &format!("cfg{i} miscTy initial"),
            aligned.then_some(delay),
            " rfl",
        ));
    }
    let asyn = p.flag("async", false)?;
    let memory = if block { "blockRam" } else { "distributed" };
    let banked = depth > if block { 1 << 17 } else { 1 << 16 };
    if banked {
        ram_layout(bits, depth, block, 1, fan)?;
    } else {
        ensure!(
            bits.div_ceil(36) * 40 <= 8192,
            "infeasible single RAM layout"
        );
    }
    let aw = p.nat(
        "addr_width",
        if depth <= 2 {
            1
        } else {
            (depth - 1).ilog2() + 1
        },
    )?;
    ensure!(aw > 0, "invalid address width");
    let config = ctx.config(
        "Casper.BusSinglePortRamFamily.Config",
        &format!("⟨{geometry}, .{memory}, .{opt}, {pins}, {asyn}, {misc}, {aw}⟩"),
    );
    let ns = ctx.entry.simulink_ns;
    Ok(StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow: Separate(
            " (miscTy : Casper.HW.Ty) (rows : Nat → Nat)",
            " miscTy rows",
        ),
        config,
        block: format!("{ns}.block cfg{i} miscTy rows"),
        spec: format!(
            "{ns}.spec cfg{i} miscTy (by unfold Casper.BusSinglePortRamFamily.Config.Legal Casper.BusDualPortRam.Config.Legal; decide) rows"
        ),
        sync: (!asyn).then(|| (delay, format!("{ns}.sync cfg{i} miscTy rows rfl"))),
    }))
}
