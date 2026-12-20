use super::{Flow, StageEmit, StageSpec, StreamStage};
use crate::{
    expr::Value,
    lean::{list, quote},
    params::Fields,
};
use anyhow::{Context, Result, bail, ensure};
use num_rational::BigRational;
use num_traits::ToPrimitive;

pub(super) const FAMILIES: &[&str] = &[
    "cosin",
    "dds",
    "dec_fir",
    "dec_fir_async",
    "feedback_osc",
    "fir_col",
    "fir_col_async",
    "fir_dbl_col",
    "fir_dbl_tap",
    "fir_tap",
    "fir_tap_async",
    "lo_const",
    "lo_osc",
    "mixer",
    "rcmult",
    "sincos",
    "cmult",
    "cmult_4bit_br",
    "cmult_4bit_br_conj",
    "cmult_4bit_em",
    "cmult_4bit_em_conj",
    "cmult_4bit_hdl",
    "cmult_4bit_hdl_conj",
    "cmult_4bit_sl",
    "cmult_4bit_sl_conj",
    "cmult_dsp48e",
];

pub(super) fn resolve(ctx: &StageEmit) -> Option<Result<StageSpec>> {
    let p = Mask { fields: &ctx.p };
    Some(match ctx.entry.family {
        "cosin" => cosin(ctx, p),
        "dds" | "mixer" => synthesizer(ctx, p),
        "dec_fir" | "dec_fir_async" => decimator(ctx, p),
        "feedback_osc" => feedback(ctx, p),
        "fir_col" | "fir_col_async" => column(ctx, p),
        "fir_dbl_col" | "fir_dbl_tap" => double_tap(ctx, p),
        "fir_tap" | "fir_tap_async" => tap(ctx, p),
        "lo_const" => lo_const(ctx, p),
        "lo_osc" => lo_osc(ctx, p),
        "rcmult" => rcmult(ctx, p),
        "sincos" => sincos(ctx, p),
        "cmult" => cmult(ctx, p),
        "cmult_4bit_br"
        | "cmult_4bit_br_conj"
        | "cmult_4bit_em"
        | "cmult_4bit_em_conj"
        | "cmult_4bit_hdl"
        | "cmult_4bit_hdl_conj"
        | "cmult_4bit_sl"
        | "cmult_4bit_sl_conj" => four_bit(ctx, p),
        "cmult_dsp48e" => dsp48e(ctx, p),
        _ => return None,
    })
}

// Apply the initializer fallback only to an absent key. A present expression
// must resolve in the enclosing workspace, even for a disabled mask option.
#[derive(Clone, Copy)]
struct Mask<'a> {
    fields: &'a Fields<'a>,
}

const AWAY: &str = "Round  (unbiased: +/- Inf)";
const EVEN: &str = "Round  (unbiased: Even Values)";

impl<'a> Mask<'a> {
    fn has(self, key: &str) -> bool {
        self.fields.0.contains_key(key)
    }

    fn nat(self, key: &str, default: u64) -> Result<u64> {
        if self.has(key) {
            Ok(self.fields.nat(key)?.into())
        } else {
            Ok(default)
        }
    }

    fn int(self, key: &str, default: i32) -> Result<i32> {
        if self.has(key) {
            self.fields.int(key)
        } else {
            Ok(default)
        }
    }

    fn flag(self, key: &str, default: bool) -> Result<bool> {
        if self.has(key) {
            self.fields.flag(key)
        } else {
            Ok(default)
        }
    }

    fn get(self, key: &str, default: &'static str) -> Result<&'a str> {
        if self.has(key) {
            self.fields.get(key)
        } else {
            Ok(default)
        }
    }

    fn value(self, key: &str, default: &str) -> Result<Value> {
        if self.has(key) {
            self.fields.value(key)
        } else {
            Ok(self.fields.1.eval(default)?)
        }
    }

    fn csp_latency(self) -> Result<u64> {
        self.nat(
            if self.has("csp_latency") {
                "csp_latency"
            } else {
                "latency"
            },
            2,
        )
    }

    fn float_type(self) -> Result<u8> {
        match self.get("float_type", "single")? {
            "single" | "1" => Ok(1),
            "custom" | "2" => Ok(2),
            other => bail!("unsupported float_type={other:?}"),
        }
    }

    fn quantization(self, default: &'static str) -> Result<&'static str> {
        let v = self.get("quantization", default)?;
        match v
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
            .to_ascii_lowercase()
            .as_str()
        {
            "truncate" => Ok("Truncate"),
            "round (unbiased: +/- inf)" => Ok(AWAY),
            "round (unbiased: even values)" => Ok(EVEN),
            _ => bail!("unsupported quantization={v:?}"),
        }
    }

    fn overflow(self) -> Result<&'a str> {
        match self.get("overflow", "Wrap")? {
            s @ ("Wrap" | "Saturate" | "Flag as error") => Ok(s),
            other => bail!("unsupported overflow={other:?}"),
        }
    }

    fn adder(self, default: &'static str) -> Result<&'a str> {
        match self.get("adder_imp", default)? {
            s @ ("Behavioral" | "DSP48" | "Fabric") => Ok(s),
            other => bail!("unsupported adder_imp={other:?}"),
        }
    }
}

// Even the fixed-format variants have multiple independent input pins.
const PINS: Flow = Flow::Separate("", "");

fn four_bit(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let mult = p.nat("mult_latency", 1)?;
    let add = p.nat("add_latency", 0)?;
    let (flow, args) = match ctx.entry.family {
        "cmult_4bit_br" | "cmult_4bit_sl" => (PINS, format!("cfg{i}")),
        "cmult_4bit_br_conj" => (
            Flow::Separate(" (w : CasperLean.Cmult4bitBrConj.SplitWidth)", " w"),
            format!("cfg{i} w"),
        ),
        "cmult_4bit_em_conj" => (
            Flow::Separate(" (f : Casper.Cmult4bitEmConj.FormatConfig)", " f"),
            format!("f cfg{i}"),
        ),
        "cmult_4bit_sl_conj" => (
            Flow::Separate(" (f : Casper.Cmult4bitSlConj.Formats)", " f"),
            format!("f cfg{i}"),
        ),
        family => {
            let bind = match family {
                "cmult_4bit_em" => " (ty : Casper.Blocks.Cmult4BitEm.InputPort → Casper.HW.Ty)",
                "cmult_4bit_hdl" => " (ty : Casper.Blocks.Cmult4BitHdl.InputPort → Casper.HW.Ty)",
                "cmult_4bit_hdl_conj" => {
                    " (ty : Casper.Blocks.Cmult4BitHdlConj.InputPort → Casper.HW.Ty)"
                }
                _ => bail!("unsupported four-bit multiplier {family}"),
            };
            (Flow::Separate(bind, " ty"), format!("cfg{i} ty"))
        }
    };
    let ns = ctx.entry.simulink_ns.trim_end_matches(".Simulink");
    let ty = if ctx.entry.family == "cmult_4bit_em_conj" {
        "LatencyConfig"
    } else {
        "Config"
    };
    let config = ctx.config(&format!("{ns}.{ty}"), &format!("⟨{mult}, {add}⟩"));
    Ok(ctx.stream(flow, config, &args, Some(mult + add), ""))
}

fn dsp48e(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let ns = ctx.entry.simulink_ns;
    let (a, ap) = (p.nat("n_bits_a", 18)?, p.nat("bin_pt_a", 17)?);
    let (b, bp) = (p.nat("n_bits_b", 18)?, p.nat("bin_pt_b", 17)?);
    let (c, cp) = (p.nat("n_bits_c", 37)?, p.nat("bin_pt_c", 34)?);
    let cast = p.nat("cast_latency", 0)?;
    let conj = p.flag("conjugated", false)?;
    let full = p.flag("full_precision", true)?;
    let q = quote(p.quantization("Truncate")?);
    let o = quote(p.overflow()?);
    ensure!(
        (1..=25).contains(&a) && (1..=18).contains(&b) && ap <= a && bp <= b,
        "invalid cmult_dsp48e input widths or binary points"
    );
    ensure!(
        full || (c > 0 && cp <= c),
        "invalid cmult_dsp48e output width or binary point"
    );
    let config = ctx.config(
        "Casper.CmultDsp48e.Cfg",
        &format!("⟨{a}, {ap}, {b}, {bp}, {c}, {cp}, {cast}, {conj}, {full}, {q}, {o}⟩"),
    ) + &ctx.legal("Casper.CmultDsp48e.Valid");
    Ok(StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow: PINS,
        config,
        block: format!("{ns}.block cfg{i}"),
        spec: format!("{ns}.spec cfg{i} ok{i}"),
        sync: Some((4 + cast, format!("{ns}.sync cfg{i} ok{i}"))),
    }))
}

fn cmult(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let (a, ap) = (p.nat("n_bits_a", 18)?, p.int("bin_pt_a", 17)?);
    let (b, bp) = (p.nat("n_bits_b", 18)?, p.int("bin_pt_b", 17)?);
    let (ab, abp) = (p.nat("n_bits_ab", 37)?, p.int("bin_pt_ab", 14)?);
    let q = match p.quantization("Truncate")? {
        AWAY => ".roundAway",
        EVEN => ".roundEven",
        _ => ".truncate",
    };
    let o = match p.overflow()? {
        "Saturate" => ".saturate",
        "Flag as error" => ".flagError",
        _ => ".wrap",
    };
    let conj = p.flag("conjugated", false)?;
    let asynchronous = p.flag("async", false)?;
    let pipelined = p.flag("pipelined_enable", true)?;
    let float = p.flag("floating_point", false)?;
    let ft = p.float_type()?;
    let (exp, frac) = (p.nat("exp_width", 8)?, p.nat("frac_width", 24)?);
    let input = p.nat("in_latency", 0)?;
    let mult = p.nat("mult_latency", 3)?;
    let add = p.nat("add_latency", 1)?;
    let conv = p.nat("conv_latency", 1)?;
    let pipeline = p.flag("pipeline_cmult_en", false)?;
    let pipe = p.nat("pipeline_latency", 2)?;
    let implementation = p.get("multiplier_implementation", "behavioral HDL")?;
    let embedded = match implementation {
        "behavioral HDL" | "standard core" => false,
        "embedded multiplier core" => true,
        other => bail!("unsupported multiplier_implementation={other:?}"),
    };
    p.flag("reg_retiming", true)?;
    let config = ctx.config(
        "Casper.CmultFamily.Params",
        &format!(
            "⟨{a}, {ap}, {b}, {bp}, {ab}, {abp}, {q}, {o}, {conj}, {asynchronous}, {pipelined},
    {float}, {ft}, {exp}, {frac}, {input}, {mult}, {add}, {conv}, {pipeline}, {pipe}, {}⟩",
            quote(implementation)
        ),
    );
    // With a shared clock enable the theorem's wall-clock premise is false.
    let delay = input
        + mult
        + add
        + if float { 0 } else { conv }
        + if embedded && pipeline { pipe } else { 0 };
    Ok(ctx.stream(
        PINS,
        config,
        &format!("cfg{}", ctx.i),
        (!asynchronous || pipelined).then_some(delay),
        " (by decide)",
    ))
}

fn rcmult(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let delay = p.nat("mult_latency", 0)?;
    Ok(ctx.stream(
        Flow::Separate(
            " (rc ic : Casper.Rcmult.ChildConfig) (d sin cos : Casper.HW.Ty)",
            " rc ic d sin cos",
        ),
        String::new(),
        &format!("{delay} rc ic d sin cos"),
        Some(delay),
        "",
    ))
}

fn cosin(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let wave = |v: &str| match v {
        "cos" => Ok(".cos"),
        "-cos" => Ok(".negCos"),
        "sin" => Ok(".sin"),
        "-sin" => Ok(".negSin"),
        _ => bail!("unsupported cosin output={v:?}"),
    };
    let first = wave(p.get("output0", "cos")?)?;
    let second = match p.get("output1", "-sin")? {
        "none" => "none".into(),
        v => format!("some {}", wave(v)?),
    };
    let independent = p.flag("indep_theta", false)?;
    let phase = p.value("phase", "0")?.number()?;
    let fraction = p.nat("fraction", 3)?;
    let store = p.int("store", 3)?;
    let depth = p.nat("table_bits", 5)?;
    let width = p.nat("n_bits", 18)?;
    let bp = p.int("bin_pt", 17)?;
    let bram = p.nat("bram_latency", 2)?;
    let add = p.nat("add_latency", 1)?;
    let mux = p.nat("mux_latency", 1)?;
    let neg = p.nat("neg_latency", 1)?;
    let conv = p.nat("conv_latency", 1)?;
    let pack = p.flag("pack", false)?;
    let misc = p.flag("misc", false)?;
    let memory = match p.get("bram", "BRAM")? {
        "BRAM" => ".block",
        "distributed RAM" => ".distributed",
        other => bail!("unsupported bram={other:?}"),
    };
    let float = p.flag("floating_point", false)?;
    let format = match (float, p.float_type()?) {
        (false, _) => ".fixed",
        (true, 2) => ".custom",
        _ => ".single",
    };
    let (exp, frac) = (p.nat("exp_width", 8)?, p.nat("frac_width", 24)?);
    p.flag("reg_retiming", true)?;
    ensure!(
        depth == 0 || (width > 0 && (float || width <= 64)),
        "invalid cosin word width"
    );
    ensure!(
        depth == 0 || format != ".custom" || (exp > 0 && frac > 0),
        "invalid custom floating width"
    );
    // Lean normalizes signed store, packing and the absent second waveform.
    let config = ctx.config(
        "Casper.Blocks.CosinFamily.Config",
        &format!(
            "Casper.Blocks.CosinFamily.adapt
    ⟨{first}, {second}, {independent}, {}, {}, {fraction}, {store}, {depth}, {width}, {bp},
      {bram}, {add}, {mux}, {neg}, {conv}, {pack}, {misc}, {memory}, {format}, {exp}, {frac}⟩",
            phase.numer(),
            phase.denom()
        ),
    );
    let delay = add + 2 * mux + conv + bram + neg + if float { conv } else { 0 };
    Ok(ctx.stream(
        Flow::Separate(
            " (coeff : Casper.Blocks.CosinFamily.Coefficients) (misc : Casper.HW.Ty)",
            " coeff misc",
        ),
        config,
        &format!("cfg{} coeff misc", ctx.i),
        (depth != 0).then_some(delay),
        " (by decide)",
    ))
}

fn sincos(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let mode = match p.get("func", "sine and cosine")? {
        "sine" => ".sine",
        "cosine" => ".cosine",
        "sine and cosine" => ".both",
        other => bail!("unsupported func={other:?}"),
    };
    let sin = p.flag("neg_sin", false)?;
    let cos = p.flag("neg_cos", false)?;
    let symmetric = p.flag("symmetric", true)?;
    let sync = p.flag("handle_sync", false)?;
    let depth = p.nat("depth_bits", 0)?;
    let width = p.nat("bit_width", 16)?;
    let delay = p.nat("bram_latency", 2)?;
    let config = ctx.config(
        "Casper.Blocks.SincosFamily.Config",
        &format!("⟨{mode}, {sin}, {cos}, {symmetric}, {sync}, {depth}, {width}, {delay}⟩"),
    );
    Ok(ctx.stream(
        Flow::Separate(" (images : (c : Casper.Blocks.SincosFamily.Config) → Casper.Blocks.SincosFamily.Images c)", " images"),
        config, &format!("cfg{i} (images cfg{i})"), (depth > 0 && sync).then_some(delay), " (by decide) rfl"))
}

// Use the DDS parent's active 8-bit width for omitted LO widths. Both
// standalone LO library templates start with n_bits=0 (cleared drawing).
fn lo_const(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let bits = p.nat("n_bits", 8)?;
    // Request retains raw phase text. Vendor sine/cosine words are external.
    let phase = if p.has("phase") {
        p.fields.value("phase")?.number()?;
        p.fields.raw("phase")?
    } else {
        "0"
    };
    let config = ctx.config(
        "Casper.LoConst.Request",
        &format!("⟨{bits}, {}⟩", quote(phase)),
    );
    Ok(ctx.stream(
        Flow::Separate(" (r : Casper.LoConst.Resolved)", " r"),
        config,
        &format!("cfg{} r", ctx.i),
        None,
        "",
    ))
}

fn lo_osc(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let bits = p.nat("n_bits", 8)?;
    let width = p.int("counter_width", 4)?;
    let start = p.int("counter_start", 4)?;
    let step = p.int("counter_step", 3)?;
    let delay = p.csp_latency()?;
    ensure!(
        bits > 0 && width >= -1,
        "lo_osc needs positive output and effective counter widths"
    );
    // resolvedConfig widens counters below three bits and scales start/step.
    let config = ctx.config("Casper.Blocks.LoOscFamily.Config",
        &format!("Casper.Blocks.LoOscFamily.resolvedConfig ⟨{bits}, {width}, {start}, {step}, {delay}⟩ (by decide)"));
    Ok(ctx.stream(
        Flow::Separate(" (images : (c : Casper.Blocks.LoOscFamily.Config) → Casper.Blocks.LoOscFamily.Images c)", " images"),
        config, &format!("cfg{i} (images cfg{i})"), Some(delay), ""))
}

fn synthesizer(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let mixer = ctx.entry.family == "mixer";
    let div = p.nat("freq_div", if mixer { 2 } else { 4 })?;
    let freq = p.nat("freq", if mixer { 2 } else { 1 })?;
    let n = p.nat(if mixer { "nstreams" } else { "num_lo" }, 1)?;
    let bits = p.nat("n_bits", 8)?;
    let delay = if mixer {
        p.nat("bram_latency", 2)?
    } else {
        p.csp_latency()?
    };
    ensure!(
        n == 0 || (n.is_power_of_two() && div.is_power_of_two() && div >= n && bits > 0),
        "expected positive n_bits and power-of-two lanes and freq_div with lanes ≤ freq_div"
    );
    let oscillator = n != 0 && !(n * freq).is_multiple_of(div);
    ensure!(
        !oscillator || delay > 0,
        "oscillator ROM latency must be positive"
    );

    if mixer {
        let mult = p.nat("mult_latency", 3)?;
        ensure!(n > 0, "mixer with nstreams=0 has no active ports");
        let config = ctx.config(
            "Casper.Mixer.Request",
            &format!("⟨{div}, {freq}, {n}, {bits}, {delay}, {mult}⟩"),
        );
        let resolved = if oscillator {
            format!("Casper.Mixer.oscillatorConfig cfg{i} (data cfg{i}) (by decide)")
        } else {
            format!("Casper.Mixer.constantConfig cfg{i} (data cfg{i})")
        };
        let latency = mult
            + if oscillator {
                delay.saturating_sub(2)
            } else {
                0
            };
        return Ok(ctx.stream(
            Flow::Separate(" (data : (p : Casper.Mixer.Request) → Casper.Mixer.ResolvedData p) (ty : Nat → Casper.HW.Ty)", " data ty"),
            config, &format!("({resolved}) (fun j => ty j.val)"), Some(latency), ""));
    }
    if n == 0 {
        return Ok(ctx.stream(
            PINS,
            String::new(),
            "0 false (fun _ => .emptyOscillator)",
            None,
            "",
        ));
    }
    let mut config = ctx.config(
        "Casper.Dds.Request",
        &format!("⟨{div}, {freq}, {n}, {bits}, {delay}⟩"),
    );
    let stage = if oscillator {
        config += &format!("def osc{i} := Casper.Dds.oscillatorParams cfg{i} (by decide)\n");
        let ns = ctx.entry.simulink_ns;
        let args =
            format!("osc{i}.lanes true (Casper.Dds.oscillatorChildren osc{i} (images osc{i}))");
        StageSpec::Streaming(StreamStage {
            imports: vec![ctx.entry.lean_module],
            flow: Flow::Separate(
                " (images : (p : Casper.Dds.OscParams) → Casper.Dds.OscImages p)",
                " images",
            ),
            config,
            block: format!("{ns}.block {args}"),
            spec: format!("{ns}.spec {args}"),
            sync: Some((
                delay,
                format!("{ns}.sync osc{i} (images osc{i}) (by decide)"),
            )),
        })
    } else {
        ctx.stream(Flow::Separate(" (constants : Nat → Casper.LoConst.Resolved)", " constants"),
            config, &format!("{n} false (Casper.Dds.constantChildren (Casper.Dds.constantParams cfg{i}) constants)"), None, "")
    };
    Ok(stage.with_import("CasperLean.Blocks.DdsResolved"))
}

fn ceil_log2(n: u64) -> u64 {
    u64::from(u64::BITS - n.saturating_sub(1).leading_zeros())
}

fn feedback(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let ns = ctx.entry.simulink_ns;
    // The generated public mask fixes both extra pins on. The clock
    // contract requires both even if an older drawing stored these flags.
    ensure!(
        p.flag("async", true)? && p.flag("misc", true)?,
        "feedback_osc requires the enable and misc pins"
    );
    let width = p.nat("n_bits", 18)?;
    let rotation = p.nat("n_bits_rotation", 25)?;
    let phase = p.value("phase_initial", "0")?.number()?;
    let step = p.int("phase_step_bits", 8)?;
    let steps = p.nat("phase_steps_bits", 8)?;
    let refs = p.int("ref_values_bits", 1)?;
    let bram = p.nat("bram_latency", 3)?;
    let mult = p.nat("mult_latency", 2)?;
    let add = p.nat("add_latency", 1)?;
    let conv = p.nat("conv_latency", 1)?;
    let memory = match p.get("bram", "Distributed memory")? {
        "Distributed memory" => ".distributed",
        "Block RAM" => ".blockRam",
        other => bail!("unsupported bram={other:?}"),
    };
    let rounding = match p.quantization(AWAY)? {
        AWAY => ".nearestAway",
        EVEN => ".nearestEven",
        _ => ".truncate",
    };
    ensure!(
        (1..=32).contains(&width) && rotation > 0,
        "invalid feedback_osc widths"
    );
    let fits = |latency| ceil_log2(latency) + (refs.max(1) as u64) < steps;
    let full = 6 + mult + add + conv;
    let short = 5 + mult + conv;
    let (timing, latency, mux) = if fits(full) {
        ("fullTiming", full, 2)
    } else {
        ensure!(
            fits(short),
            "feedback_osc references do not fit the phase period"
        );
        ("shortTiming", short, 1)
    };
    ensure!(
        bram <= latency - mux,
        "feedback_osc bram_latency exceeds loop budget"
    );
    let config = ctx.config("Casper.FeedbackOsc.Parameters", &format!(
        "⟨{width}, {rotation}, ({} / {}), {step}, {steps}, {refs}, {bram}, {mult}, {add}, {conv}, {memory}, {rounding}⟩",
        phase.numer(), phase.denom()))
        + &format!("def eff{i} := Casper.FeedbackOsc.effective cfg{i} (Casper.FeedbackOsc.{timing} cfg{i})\n\
            theorem ok{i} : Casper.FeedbackOsc.resolveConfig cfg{i} = .ready eff{i} := rfl\n");
    let args = format!("(Casper.FeedbackOsc.toClockConfig eff{i} rot refs) misc");
    Ok(StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow: Flow::Separate(
            " (rot : Casper.FeedbackOsc.ComplexCode) (refs : Nat → Casper.FeedbackOsc.ComplexCode) (misc : Casper.HW.Ty)",
            " rot refs misc",
        ),
        config,
        block: format!("{ns}.block {args}"),
        spec: format!("{ns}.spec cfg{i} eff{i} ok{i} rot refs misc"),
        sync: Some((latency + 1, format!("{ns}.sync {args}"))),
    }))
}

// The FIR numeric masks are MATLAB doubles. Resolve the evaluator's rational
// once to binary64, then carry its exact dyadic value into Lean. In particular
// 0.1 is 3602879701896397 / 2^55, not an integer coefficient code.
fn coefficient(value: &Value) -> Result<BigRational> {
    value
        .number()?
        .to_f64()
        .and_then(BigRational::from_float)
        .context("FIR coefficient outside finite binary64 range")
}

fn coefficients(p: Mask) -> Result<Vec<BigRational>> {
    match p.value("coeff", "0.1")? {
        Value::Array(xs, _) => xs.iter().map(coefficient).collect(),
        scalar => Ok(vec![coefficient(&scalar)?]),
    }
}

fn fraction(x: &BigRational) -> String {
    format!("⟨{}, {}⟩", x.numer(), x.denom())
}

fn fixed(x: &BigRational) -> String {
    format!("⟨{}, {}⟩", x.numer(), x.denom().bits() - 1)
}

// The single-tap and column models take raw integer codes. Keep the
// unassigned constant rounding mode explicit, as for inherited precision.
fn code(x: &BigRational, point: i32) -> String {
    format!(
        "Casper.Fixed.requant q ({}) {} ({point})",
        x.numer(),
        x.denom().bits() - 1
    )
}

fn setting(flag: bool) -> &'static str {
    if flag { "\"on\"" } else { "\"off\"" }
}

fn coeff_format(p: Mask, bp: i32) -> Result<(u64, i32)> {
    // Empty tap templates have width 0. Use the parent initializer's active
    // default when the width is omitted, never when explicitly cleared.
    let width = p.nat("coeff_bit_width", 25)?;
    ensure!(width > 0, "coeff_bit_width=0 clears the FIR drawing");
    Ok((width, p.int("coeff_bin_pt", bp)?))
}

fn tap(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let (width, bp) = coeff_format(p, 24)?;
    let factor = coefficient(&p.value("factor", "1")?)?;
    if ctx.entry.family == "fir_tap" {
        let delay = p.csp_latency()?;
        let config = ctx.config(
            "Casper.Fixed.Quant → Casper.FirTap.Inherited → Casper.FirTap.Config",
            &format!(
                "fun q inherited => ⟨{width}, {bp}, {}, {delay}, inherited⟩",
                code(&factor, bp)
            ),
        );
        return Ok(ctx.stream(
            Flow::Separate(" (q : Casper.Fixed.Quant) (inherited : Casper.FirTap.Inherited) (ty : Casper.FirTap.Lane → Casper.HW.Ty)", " q inherited ty"),
            config, &format!("(cfg{i} q inherited) ty"), Some(delay), ""));
    }
    let add = p.nat("add_latency", 1)?;
    let mult = p.nat("mult_latency", 2)?;
    let doubled = p.flag("dbl", false)?;
    let asynchronous = p.flag("async", false)?;
    let config = ctx.config(
        "CasperLean.FirTapAsync.Params",
        &format!(
            "{{
    factor := .numeric {}, addLatency := {add}, multLatency := {mult},
    coeffBitWidth := {width}, coeffBinPt := {bp}, asyncSetting := {}, dblSetting := {} }}",
            fixed(&factor),
            setting(asynchronous),
            setting(doubled)
        ),
    );
    let delay = mult + if doubled { add } else { 0 };
    Ok(ctx.stream(
        Flow::Separate(" (policies : CasperLean.FirTapAsync.Policies) (init : CasperLean.FirTapAsync.Initial) (f result : CasperLean.FirTapAsync.WordFormat)", " policies init f result"),
        config, &format!("(CasperLean.FirTapAsync.makeConfig cfg{i} policies {doubled}) init f result"),
        (!asynchronous).then_some(delay), " rfl"))
}

fn double_tap(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let column = ctx.entry.family == "fir_dbl_col";
    let (factor, flow) = if column {
        // FirDblCol.Simulink exposes exactly four data inputs, i.e. the
        // productive single-lane branch with no reduction tree.
        let n = p.nat("n_inputs", 1)?;
        let xs = coefficients(p)?;
        p.flag("first_stage_hdl", false)?;
        p.adder("Fabric")?;
        ensure!(
            n == 1 && xs.len() == 1,
            "fir_dbl_col Simulink requires n_inputs=1 and one coefficient"
        );
        (
            fraction(&xs[0]),
            Flow::Separate(
                " (r : Casper.FirDblTap.Resolution) (f : Casper.FirDblCol.InputPort → Casper.FirDblTap.Format)",
                " r f",
            ),
        )
    } else {
        let x = coefficient(&p.value("factor", "0.073384")?)?;
        (
            fraction(&x),
            Flow::Separate(
                " (r : Casper.FirDblTap.Resolution) (f : Casper.FirDblTap.Lane → Casper.FirDblTap.Format)",
                " r f",
            ),
        )
    };
    let (width, bp) = coeff_format(p, if column { 24 } else { 17 })?;
    // The generated mask and child blocks use separate latencies. The
    // older fir_dbl_tap initializer also reads a shared latency argument.
    let (add_default, mult_default) = if column {
        (2, 3)
    } else if p.has("latency") {
        let shared = u64::from(p.fields.nat("latency")?);
        (shared, shared)
    } else {
        (1, 2)
    };
    let add = p.nat("add_latency", add_default)?;
    let mult = p.nat("mult_latency", mult_default)?;
    let config = ctx.config(
        "Casper.FirDblTap.Resolution → Casper.FirDblTap.Config",
        &format!("fun r => ⟨{factor}, {width}, {bp}, {add}, {mult}, r⟩"),
    );
    Ok(ctx.stream(
        flow,
        config,
        &format!("(cfg{} r) f", ctx.i),
        Some(add + mult),
        "",
    ))
}

// Both asynchronous parent masks forward the same input/bus fields.
fn input_fields(p: Mask) -> Result<(bool, String)> {
    let asynchronous = p.flag("async", false)?;
    let bus = p.flag("bus_input", false)?;
    let width = p.nat("input_width", 16)?;
    let point = p.int("input_bp", 0)?;
    let ty = match p.get("input_type", "Unsigned")? {
        t @ ("Unsigned" | "Signed") => t,
        other => bail!("unsupported input_type={other:?}"),
    };
    ensure!(
        !bus || (width > 0 && i64::from(point) <= width as i64),
        "invalid FIR bus input_width or input_bp"
    );
    Ok((
        asynchronous,
        format!(
            "asyncSetting := {}, busSetting := {}, inputWidth := {width}, inputBinPt := {point}, inputType := {}",
            setting(asynchronous),
            setting(bus),
            quote(ty)
        ),
    ))
}

// The recursive tree depths need propositional reduction to the numeric
// latency recorded by StreamStage. Check that equality in the generated proof.
fn tree_stage(
    ctx: &StageEmit,
    flow: Flow,
    config: String,
    args: &str,
    delay: u64,
    timing: &str,
) -> StageSpec {
    let ns = ctx.entry.simulink_ns;
    StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        config,
        flow,
        block: format!("{ns}.block {args}"),
        spec: format!("{ns}.spec {args}"),
        sync: Some((
            delay,
            format!("by\n  have timing : {timing}\n  rw [← timing]\n  exact {ns}.sync {args}"),
        )),
    })
}

fn column(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let n = p.nat("n_inputs", 1)?;
    let xs = coefficients(p)?;
    ensure!(
        n > 0 && n == xs.len() as u64,
        "expected one coefficient per FIR input, got {} for {n} inputs",
        xs.len()
    );
    let (width, bp) = coeff_format(p, 24)?;
    let add = p.nat("add_latency", 2)?;
    let mult = p.nat("mult_latency", 3)?;
    let first = p.flag("first_stage_hdl", false)?;
    let adder = quote(p.adder("Fabric")?);
    let delay = mult + ceil_log2(n) * add;
    if ctx.entry.family == "fir_col" {
        let codes = list(xs.iter().map(|x| code(x, bp)));
        let config = ctx.config(
            "Casper.Fixed.Quant → Casper.FirCol.Config",
            &format!("fun q => ⟨{codes}, {width}, {bp}, {mult}, {add}, {first}, {adder}⟩"),
        );
        return Ok(tree_stage(
            ctx,
            Flow::Separate(
                " (q : Casper.Fixed.Quant) (r : Casper.FirCol.TapInheritance) (ty : Nat → Casper.FirTap.Lane → Casper.HW.Ty)",
                " q r ty",
            ),
            config,
            &format!("(cfg{i} q) r (fun j => ty j.val)"),
            delay,
            &format!(
                "Casper.FirCol.sumLatency (cfg{i} q) = {delay} := by
    change {mult} + Casper.Blocks.ceilLog2 {n} * {add} = {delay}
    decide"
            ),
        ));
    }
    let (asynchronous, fields) = input_fields(p)?;
    let doubled = p.flag("dbl", false)?;
    let config = ctx.config("CasperLean.FirColAsync.ColumnParams", &format!(
        "{{
    nInputs := {n}, coefficients := {}, addLatency := {add}, multLatency := {mult},
    coeffBitWidth := {width}, coeffBinPt := {bp}, firstStageHdl := {}, adderImplementation := {adder},
    doubleSetting := {}, {fields} }}", list(xs.iter().map(fixed)), setting(first), setting(doubled)));
    Ok(ctx.stream(
        Flow::Separate(" (policies : CasperLean.FirColAsync.ColumnPolicies) (init : CasperLean.FirColAsync.ColumnInitial) (result : CasperLean.FirTapAsync.WordFormat)", " policies init result"),
        config, &format!("(CasperLean.FirColAsync.makeColumnConfig cfg{i} policies) init result"),
        (!asynchronous).then_some(delay + if doubled { add } else { 0 }), " rfl"))
}

fn decimator(ctx: &StageEmit, p: Mask) -> Result<StageSpec> {
    let i = ctx.i;
    let n = p.nat("n_inputs", 1)?;
    let xs = coefficients(p)?;
    let count = xs.len() as u64;
    ensure!(
        n > 0 && count > 0 && count.is_multiple_of(n),
        "expected a nonempty coefficient vector divisible by n_inputs={n}"
    );
    let (width, bp) = coeff_format(p, 24)?;
    let add = p.nat("add_latency", 1)?;
    let mult = p.nat("mult_latency", 2)?;
    let conv = p.nat("conv_latency", 2)?;
    let shift = p.nat("lshift", 1)?;
    let absorb = p.flag("absorb_adders", true)?;
    let adder = p.adder("DSP48")?;
    let quant = p.quantization(AWAY)?;
    // Both Lean decimators fold only exactly symmetric, even column counts.
    let groups = count / n;
    let folded = groups.is_multiple_of(2) && xs.iter().eq(xs.iter().rev());
    let columns = if folded { groups / 2 } else { groups };
    let delay = mult + conv + add * (ceil_log2(n) + ceil_log2(columns) + u64::from(folded));
    if ctx.entry.family == "dec_fir" {
        let out = p.nat("n_bits", 8)?;
        ensure!(out > 0, "dec_fir requires a positive n_bits");
        let out_bp = if p.has("n_bits_bp") {
            i64::from(p.fields.int("n_bits_bp")?)
        } else {
            out as i64 - 1
        };
        let q = match quant {
            AWAY => ".tiesAway",
            EVEN => ".tiesEven",
            _ => ".truncate",
        };
        let implementation = match adder {
            "Fabric" => ".fabric",
            "Behavioral" => ".behavioral",
            _ => ".dsp48",
        };
        let config = ctx.config(
            "Casper.DecFir.Config",
            &format!(
                "{{
    lanes := {n}, columns := {columns}, folded := {folded}, coeffs := {},
    outWidth := {out}, outBP := {out_bp}, coeffWidth := {width}, coeffBP := {bp},
    addLatency := {add}, multLatency := {mult}, convLatency := {conv}, lshift := {shift},
    quantization := {q}, absorbAdders := {absorb}, adderImpl := {implementation} }}",
                list(xs.iter().map(fraction))
            ),
        );
        return Ok(tree_stage(
            ctx,
            Flow::Separate(
                " (r : Casper.DecFir.ArithmeticResolution) (f : Nat → Casper.DecFir.Side → Casper.DecFir.Format)",
                " r f",
            ),
            config,
            &format!("cfg{i} r (fun j => f j.val)"),
            delay,
            &format!(
                "cfg{i}.pipelineDepth = {delay} := by
    simp [Casper.DecFir.Config.pipelineDepth, Casper.DecFir.Config.preSyncLatency,
      Casper.DecFir.Config.outerLatency, cfg{i}, Casper.DecFir.ceilLog2]"
            ),
        ));
    }
    let out = p.nat("output_width", 8)?;
    let out_bp = p.int("output_bp", 7)?;
    ensure!(out > 0, "dec_fir_async requires a positive output_width");
    let (asynchronous, fields) = input_fields(p)?;
    let config = ctx.config(
        "CasperLean.DecFirAsync.Params",
        &format!(
            "{{
    nInputs := {n}, coefficients := {}, outputWidth := {out}, outputBinPt := {out_bp},
    quantization := {}, addLatency := {add}, multLatency := {mult}, convLatency := {conv},
    coeffBitWidth := {width}, coeffBinPt := {bp}, lshift := {shift}, absorbAdders := {},
    adderImplementation := {}, {fields} }}",
            list(xs.iter().map(fixed)),
            quote(quant),
            setting(absorb),
            quote(adder)
        ),
    );
    // Only the three marker pipelines must start clear for fixed wall time.
    // Keep all other initial state and the inherited policies as arguments.
    let (bind, initial) = if asynchronous {
        (
            " (ports : CasperLean.DecFirAsync.Resolution) (policies : CasperLean.FirColAsync.ColumnPolicies) (out : CasperLean.DecFirAsync.OutputPolicies) (init : CasperLean.DecFirAsync.FamilyInitial)",
            "init",
        )
    } else {
        (
            " (ports : CasperLean.DecFirAsync.Resolution) (policies : CasperLean.FirColAsync.ColumnPolicies) (out : CasperLean.DecFirAsync.OutputPolicies) (init : { s : CasperLean.DecFirAsync.FamilyInitial // s.syncFirst = (fun _ => false) ∧ s.syncTree = (fun _ => false) ∧ s.syncConvert = (fun _ => false) })",
            "init.val",
        )
    };
    Ok(ctx.stream(
        Flow::Separate(bind, " ports policies out init"),
        config,
        &format!("(CasperLean.DecFirAsync.makeConfig cfg{i} ports policies) out {initial}"),
        (!asynchronous).then_some(delay),
        " rfl init.property.1 init.property.2.1 init.property.2.2",
    ))
}

#[test]
fn fixed_quarter_wave_cosin_endpoints() {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let entry = crate::catalog::lookup("cosin").unwrap();
    let scope = crate::expr::Scope::default();
    let mut lean = format!(
        "import {}\nopen Casper.Blocks.CosinFamily\n",
        entry.lean_module
    );
    for (i, pack) in ["off", "on"].into_iter().enumerate() {
        let params = [("fraction", "0"), ("store", "2"), ("pack", pack)]
            .map(|(k, v)| (k.to_owned(), v.to_owned()))
            .into();
        let ctx = StageEmit {
            i,
            entry,
            p: Fields(&params, &scope),
            bram_bus: Ok(crate::slx::BramBus::Standalone),
        };
        let StageSpec::Streaming(stage) = resolve(&ctx).unwrap().unwrap() else {
            panic!("expected a cosin stream")
        };
        assert_eq!(stage.sync.unwrap().0, 7);
        lean.push_str(&stage.config);
    }
    // The default outputs are cos and -sin. Shared RAM uses sine for both,
    // while the paired ROM stores the two requested waveforms directly.
    lean.push_str(
        "#guard endpointAt cfg0 false 0 && endpointWord cfg0 false == 131071
#guard paired cfg1 && endpointAt cfg1 false 8 && endpointWord cfg1 false == 0
#guard endpointAt cfg1 true 8 && endpointWord cfg1 true == 131072
",
    );
    if let Some(checker) = std::env::var_os("CASPER_SLX_LEAN_CHECK") {
        let mut child = Command::new(checker)
            .arg("--stdin")
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(lean.as_bytes())
            .unwrap();
        assert!(child.wait().unwrap().success());
    }
}
