use super::Flow::*;
use super::{Flow, Output, StageEmit, StageSpec, StreamStage};
use crate::{expr::Value, params::Fields};
use anyhow::{Context, Result, bail, ensure};
use num_traits::ToPrimitive;

pub(super) const FAMILIES: &[&str] = &[
    "casper_test",
    "complex_addsub",
    "complex_conj",
    "complex_convert",
    "conv",
    "convert",
    "convert_of",
    "edge",
    "edge_detect",
    "freeze_cntr",
    "info_block",
    "negedge",
    "negedge_delay",
    "of1",
    "polynomial",
    "posedge",
    "power",
    "power_dsp48e",
    "pulse_ext",
    "rcs",
    "ri_to_c",
    "sample_and_hold",
    "spect_power",
    "stopwatch",
    "sync_gen",
    "triggered_counter",
];

pub(super) fn resolve(ctx: &StageEmit) -> Option<Result<StageSpec>> {
    Some(emit(ctx))
}

// Only absent edits inherit a default. In particular, a present bare identifier
// must go through Fields and resolve in the enclosing MATLAB scope.
fn nat(p: &Fields, key: &str, default: u32) -> Result<u32> {
    if p.0.contains_key(key) {
        p.nat(key)
    } else {
        Ok(default)
    }
}

fn int(p: &Fields, key: &str, default: i32) -> Result<i32> {
    if p.0.contains_key(key) {
        p.int(key)
    } else {
        Ok(default)
    }
}

fn popup<'a>(p: &Fields<'a>, key: &str, default: &'static str) -> Result<&'a str> {
    if p.0.contains_key(key) {
        p.get(key)
    } else {
        Ok(default)
    }
}

fn latency(p: &Fields, default: u32) -> Result<u32> {
    if p.0.contains_key("csp_latency") {
        p.nat("csp_latency")
    } else {
        nat(p, "latency", default)
    }
}

fn component_width(p: &Fields) -> Result<u32> {
    let w = if p.0.contains_key("BitWidth") {
        p.nat("BitWidth")?
    } else if p.0.contains_key("bitwidth") {
        p.nat("bitwidth")?
    } else {
        nat(p, "n_bits", 18)?
    };
    ensure!(w > 0, "expected a positive component width");
    Ok(w)
}

// The single-lane composer cannot connect control pins, asymmetric sync
// signatures or multiple outputs without an explicit adapter.
const SEPARATE: Flow = Separate("", "");

fn emit(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let i = ctx.i;
    let family = ctx.entry.family;
    let plain = |args: &str| ctx.stream(SEPARATE, String::new(), args, None, "");
    Ok(match family {
        "casper_test" => {
            if p.0.contains_key("stop_first_fail") {
                p.flag("stop_first_fail")?;
            }
            let kind = popup(p, "test_type", "section from block")?;
            ensure!(
                matches!(kind, "all" | "section" | "section from block" | "unit"),
                "unsupported test_type={kind:?}"
            );
            ctx.platform()
        }
        "info_block" => ctx.platform(),
        "rcs" => {
            nat(p, "user_val", 0)?;
            for key in ["app_src", "lib_src"] {
                let source = popup(p, key, "timestamp")?;
                ensure!(
                    matches!(source, "timestamp" | "git" | "svn"),
                    "unsupported {key}={source:?}"
                );
            }
            ctx.platform()
        }
        "complex_addsub" => {
            let w = component_width(p)?;
            let d = nat(p, "add_latency", 2)?;
            let input = 2 * u64::from(w);
            let config = ctx.config(
                "Casper.ComplexAddSub.Config",
                &format!("⟨{w}, {d}, {input}, {input}, by decide, by decide, by decide⟩"),
            );
            ctx.stream(
                SEPARATE,
                config,
                &format!("cfg{i}"),
                Some(2 * u64::from(d)),
                "",
            )
        }
        "complex_conj" => complex_conj(ctx)?,
        "complex_convert" => complex_convert(ctx)?,
        "conv" => ctx.stream(
            Primitive(1, Output::Fixed(8, 7, true)),
            String::new(),
            "ty",
            Some(0),
            "",
        ),
        "convert" => convert(ctx)?,
        "convert_of" => convert_of(ctx)?,
        "posedge" | "negedge" | "edge" => ctx.stream(NoSync, String::new(), "ty", None, ""),
        "edge_detect" => {
            let kind = match popup(p, "edge", "Rising")? {
                "Rising" => "rising",
                "Falling" => "falling",
                "Both" => "both",
                v => bail!("unsupported edge={v:?}"),
            };
            let high = match popup(p, "polarity", "Active High")? {
                "Active High" => true,
                "Active Low" => false,
                v => bail!("unsupported polarity={v:?}"),
            };
            ctx.stream(
                NoSync,
                String::new(),
                &format!("ty .{kind} {high}"),
                None,
                "",
            )
        }
        "freeze_cntr" => plain(&nat(p, "CounterBits", 5)?.to_string()),
        "negedge_delay" | "pulse_ext" => {
            let len = nat(p, "pulse_len", 5)?;
            // ceil(log2(len + 1)), including len = 0 and u32::MAX.
            let bits = u32::BITS - len.leading_zeros();
            if family == "negedge_delay" {
                plain(&format!("{bits} ({})", i64::from(len) - 2))
            } else {
                plain(&format!("{bits} {len}"))
            }
        }
        "of1" => {
            let adc = int(p, "n_adc_bits", 8)?;
            let bit = int(p, "bit_num", 0)?;
            let config = ctx.config(
                "CasperLean.Of1.Resolved",
                &format!("CasperLean.Of1.resolveExact ⟨{adc}, {bit}⟩"),
            );
            ctx.stream(
                Separate(" (a b out : Casper.HW.Ty)", " a b out"),
                config,
                &format!("cfg{i} a b out"),
                Some(0),
                "",
            )
        }
        "polynomial" => polynomial(ctx)?,
        "power" => {
            let w = component_width(p)?;
            let a = nat(p, "add_latency", 2)?;
            let m = nat(p, "mult_latency", 3)?;
            let config = ctx.config("Casper.Blocks.PowerP", &format!("⟨{w}, {a}, {m}⟩"));
            ctx.stream(
                Packed(2 * u64::from(w), Output::Power(w)),
                config,
                &format!("cfg{i}"),
                Some(u64::from(a) + u64::from(m)),
                "",
            )
        }
        "power_dsp48e" => {
            let w = component_width(p)?;
            ensure!(w <= 18, "DSP48E bitwidth exceeds 18");
            let config = ctx.config("Casper.PowerDsp48e.Config", &format!("⟨{w}, {}⟩", 2 * w))
                + &format!(
                    "theorem ok{i} : Casper.PowerDsp48e.Supported cfg{i} := by unfold Casper.PowerDsp48e.Supported; decide\n"
                );
            let proof = format!("cfg{i} ok{i}");
            checked(
                ctx,
                Packed(
                    2 * u64::from(w),
                    Output::Fixed(2 * w, 2 * (w as i32 - 1), false),
                ),
                config,
                &format!("cfg{i}"),
                &proof,
                Some((4, &proof)),
            )
        }
        "ri_to_c" => ctx.stream(Pack, String::new(), "re im", Some(0), ""),
        "sample_and_hold" => {
            let period = nat(p, "period", 1024)?;
            ensure!(period > 0, "sample_and_hold requires a positive period");
            let raw = period - 1;
            let bits = u32::BITS - raw.leading_zeros();
            let config = ctx.config("Casper.SampleAndHold.Config", &format!("⟨{bits}, {raw}⟩"));
            ctx.stream(
                Separate(" (ty : Casper.HW.Ty)", " ty"),
                config,
                &format!("cfg{i} ty"),
                None,
                "",
            )
        }
        "spect_power" => spect_power(ctx)?,
        "stopwatch" => plain(""),
        "sync_gen" => sync_gen(ctx)?,
        "triggered_counter" => plain(&format!("({})", int(p, "len", 8)?)),
        _ => bail!("unknown misc family {family}"),
    })
}

// Some Simulink theorems require proofs interleaved with their data arguments.
fn checked(
    ctx: &StageEmit,
    flow: Flow,
    config: String,
    block: &str,
    spec: &str,
    sync: Option<(u64, &str)>,
) -> StageSpec {
    let ns = ctx.entry.simulink_ns;
    StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow,
        config,
        block: format!("{ns}.block {block}"),
        spec: format!("{ns}.spec {spec}"),
        sync: sync.map(|(delay, args)| (delay, format!("{ns}.sync {args}"))),
    })
}

fn overflow(ctx: &StageEmit) -> Result<&'static str> {
    match popup(&ctx.p, "overflow", "Wrap")? {
        "Wrap" => Ok(".wrap"),
        "Saturate" => Ok(".saturate"),
        "Error" | "Flag as error" => Ok(match ctx.entry.family {
            "convert" | "polynomial" => ".error",
            _ => ".flagError",
        }),
        v => bail!("unsupported overflow={v:?}"),
    }
}

fn quantization(ctx: &StageEmit) -> Result<&'static str> {
    let family = ctx.entry.family;
    match popup(&ctx.p, "quantization", "Truncate")? {
        "Truncate" => Ok(".truncate"),
        "Round  (unbiased: +/- Inf)" => Ok(match family {
            "complex_convert" => ".roundAway",
            "convert" => ".roundInf",
            _ => ".nearestAway",
        }),
        "Round  (unbiased: Even Values)" | "Round  (unbiased: even values)" => Ok(match family {
            "convert" | "complex_convert" => ".roundEven",
            _ => ".nearestEven",
        }),
        "Round  (unbiased: Zero)" if family == "convert" => Ok(".roundZero"),
        "Round  (unbiased: Odd Values)" if family == "convert" => Ok(".roundOdd"),
        "Round  (biased: Up)" if family == "convert" => Ok(".roundUp"),
        "Round  (biased: Down)" if family == "convert" => Ok(".roundDown"),
        v => bail!("unsupported quantization={v:?}"),
    }
}

fn complex_conj(ctx: &StageEmit) -> Result<StageSpec> {
    let i = ctx.i;
    let p = &ctx.p;
    // The initializer's omitted-argument defaults draw one fixed-point lane.
    // SID 415 explicitly sets n_inputs=0 instead, which clears the drawing.
    let count = nat(p, "n_inputs", 1)?;
    let bits = nat(p, "n_bits", 18)?;
    let bp = int(p, "bin_pt", 17)?;
    let floating = p.0.contains_key("floating_point") && p.flag("floating_point")?;
    let custom = match popup(p, "float_type", "single")? {
        "single" | "1" => false,
        "custom" | "2" => true,
        v => bail!("unsupported float_type={v:?}"),
    };
    let exp = nat(p, "exp_width", 8)?;
    let frac = nat(p, "frac_width", 24)?;
    let d = latency(p, 1)?;
    let o = overflow(ctx)?;
    if count == 0 {
        // Simulink.block is only defined for active circuits. Lift the actual
        // empty execution to empty ports and retain its source theorem.
        let ns = "CasperLean.ComplexConjFull";
        let config = ctx.config("CasperLean.ComplexConjFull.RawConfig", "{ nInputs := 0 }")
            + &format!(
                "def cleared{i} : SimulinkBlock empty empty :=
  ⟨fun _ t => ⟨(fun j => nomatch j), match {ns}.executeResolved cfg{i} 0 (fun _ => none) t with
    | .ok [] => false
    | _ => true⟩⟩
theorem clearedSpec{i} : Spec cleared{i} (fun _ _ => ⟨(fun j => nomatch j), false⟩) := by
  intro x
  funext t
  simp only [cleared{i}, {ns}.empty_no_ports cfg{i} rfl]
"
            );
        return Ok(StageSpec::Streaming(StreamStage {
            imports: vec![ctx.entry.lean_module],
            flow: SEPARATE,
            config,
            block: format!("cleared{i}"),
            spec: format!("clearedSpec{i}"),
            sync: None,
        }));
    }
    ensure!(count <= 512, "complex_conj exceeds 1024 munge divisions");
    let (exp, frac) = if floating && custom {
        (exp, frac)
    } else {
        (8, 24)
    };
    let (w, point, mode) = if floating {
        ensure!(
            exp > 0 && frac > 0,
            "expected positive floating-point field widths"
        );
        (u64::from(exp) + u64::from(frac), 0, ".floating")
    } else {
        ensure!(
            bits > 0 && i64::from(bp) <= i64::from(bits),
            "invalid complex_conj fixed-point format"
        );
        (u64::from(bits), bp, ".fixed")
    };
    let total = 2 * u64::from(count) * w;
    let config = ctx.config(
        "CasperLean.ComplexConjFull.Circuit",
        &format!("⟨{count}, {w}, {point}, {mode}, {o}, {d}, {exp}, {frac}⟩"),
    ) + &ctx.legal("CasperLean.ComplexConjFull.Circuit.Valid");
    let args = format!("{total} cfg{i}");
    let proof = format!("{args} ok{i} (by decide)");
    Ok(checked(
        ctx,
        Packed(total, Output::Packed(total)),
        config,
        &args,
        &proof,
        Some((d.into(), &proof)),
    ))
}

fn complex_convert(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let i = ctx.i;
    let wi = nat(p, "n_bits_in", 8)?;
    let wo = nat(p, "n_bits_out", 8)?;
    ensure!(
        wi > 0 && wo > 0,
        "complex_convert requires positive component widths"
    );
    let bi = int(p, "bin_pt_in", 7)?;
    let bo = int(p, "bin_pt_out", 7)?;
    let d = latency(p, 3)?;
    let q = quantization(ctx)?;
    let o = overflow(ctx)?;
    let input = 2 * u64::from(wi);
    let config = ctx.config(
        "Casper.ComplexConvert.Configuration",
        &format!("⟨{wi}, {wo}, {d}, {bi}, {bo}, {q}, {o}⟩"),
    ) + &ctx.legal("Casper.ComplexConvert.Valid")
        + &format!("def input{i} : Casper.ComplexConvert.InputType := {{ width := {input} }}\n");
    let args = format!("cfg{i} input{i}");
    Ok(checked(
        ctx,
        Packed(input, Output::Packed(2 * u64::from(wo))),
        config,
        &args,
        &format!("cfg{i} ok{i} input{i} (by decide)"),
        Some((d.into(), &args)),
    ))
}

fn convert(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let i = ctx.i;
    let bi = int(p, "bin_pt_in", 7)?;
    let wo = nat(p, "n_bits_out", 4)?;
    let bo = int(p, "bin_pt_out", 3)?;
    ensure!(
        0 <= bo && bo <= bi && bi <= 4095,
        "convert requires 0 ≤ bin_pt_out ≤ bin_pt_in ≤ 4095"
    );
    let q = quantization(ctx)?;
    let q = if bi == bo { ".truncate" } else { q };
    let o = overflow(ctx)?;
    let d = latency(p, 4)?;
    let implementation = int(p, "implementation", 0)?;
    let mut config = ctx.config(
        "Casper.Convert.Family.Configuration",
        &format!("⟨{bi}, {wo}, {bo}, {q}, {o}, {d}, {implementation}⟩"),
    );

    // Neither the actual input width nor the old parity/widen paths are
    // mask fields. Parameterize every admissible width by its excess over
    // the minimum. A parity slice at the sign boundary needs an extended path.
    let ns = "Casper.Convert.Family";
    let chop = bi - bo;
    let width = if matches!(q, ".roundEven" | ".roundOdd") {
        config += &format!(
            "def width{i} (old : {ns}.Paths) (extra : Nat) : Nat :=
  if {ns}.extended cfg{i}.model old then {chop} + extra else {chop} + extra + 1
theorem fits{i} (old : {ns}.Paths) (extra : Nat) :
    {ns}.SliceValid cfg{i}.model (width{i} old extra) old := by
  unfold {ns}.SliceValid width{i}
  rw [show {ns}.chop cfg{i}.model = {chop} by decide]
  split
  · exact ⟨by omega, fun _ => Or.imp_right (fun h => ⟨h, by assumption⟩) (by omega)⟩
  · exact ⟨by omega, fun _ => .inl (by omega)⟩
"
        );
        format!("(width{i} old extra)")
    } else {
        config += &format!(
            "theorem fits{i} (old : {ns}.Paths) (extra : Nat) :
    {ns}.SliceValid cfg{i}.model (extra + 1) old :=
  ⟨Nat.succ_pos _, fun h => absurd h (by decide)⟩
"
        );
        "(extra + 1)".into()
    };
    let flow = Separate(
        " (old : Casper.Convert.Family.Paths) (extra : Nat)",
        " old extra",
    );
    Ok(ctx.stream(
        flow,
        config,
        &format!("cfg{i} old {width}"),
        Some(d.into()),
        &format!(" (by decide) (fits{i} old extra)"),
    ))
}

fn convert_of(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let i = ctx.i;
    let wi = nat(p, "bit_width_i", 0)?;
    let bi = int(p, "binary_point_i", 2)?;
    let wo = nat(p, "bit_width_o", 8)?;
    let bo = int(p, "binary_point_o", 7)?;
    let d = latency(p, 2)?;
    let q = quantization(ctx)?;
    let o = overflow(ctx)?;
    let mut config = ctx.config(
        "Casper.ConvertOfFamily.Config",
        &format!("⟨{wi}, {bi}, {wo}, {bo}, {d}, {q}, {o}⟩"),
    );
    let args = format!("cfg{i}");
    if wi == 0 || wo == 0 {
        // The empty drawing has neither a data port nor a sync pin.
        return Ok(checked(
            ctx,
            SEPARATE,
            config,
            &args,
            &format!("{args} (.inl (by decide))"),
            None,
        ));
    }
    ensure!(
        wi <= 4096 && wo <= 4096 && (0..=wi as i32).contains(&bi) && (0..=wo as i32).contains(&bo),
        "invalid convert_of width or binary point"
    );
    config += &ctx.legal("Casper.ConvertOfFamily.Productive");
    Ok(checked(
        ctx,
        SEPARATE,
        config,
        &args,
        &format!("{args} (.inr ok{i})"),
        Some((d.into(), &format!("{args} ok{i}"))),
    ))
}

fn polynomial(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let i = ctx.i;
    let n = int(p, "n_polys", 0)?;
    let degree = nat(p, "degree", 0)?;
    let m = nat(p, "mult_latency", 2)?;
    let d = nat(p, "conv_latency", 2)?;
    let wi = nat(p, "bits_in", 8)?;
    let bi = int(p, "bin_pt_in", 0)?;
    let wo = nat(p, "bits_out", 18)?;
    let bo = int(p, "bin_pt_out", 17)?;
    let q = quantization(ctx)?;
    let o = overflow(ctx)?;
    let (value, delay) = if n <= 0 {
        (".bypass".into(), 0)
    } else {
        ensure!(wo > 0, "active polynomial requires a positive output width");
        let delay = (u64::from(degree) + 1) * u64::from(m) + u64::from(d);
        (
            format!(
                ".active ⟨{n}, {degree}, {m}, {d}, {wi}, {bi}, {wo}, {bo}, {q}, {o}, by decide, by decide, by decide⟩"
            ),
            delay,
        )
    };
    let config = ctx.config("Casper.Polynomial.Resolved", &value);
    let flow = Separate(
        " (layout : Casper.Polynomial.Simulink.Layout) (profile : Casper.Polynomial.Profile)",
        " layout profile",
    );
    Ok(ctx.stream(
        flow,
        config,
        &format!("cfg{i} layout profile"),
        Some(delay),
        "",
    ))
}

fn spect_power(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let i = ctx.i;
    let w = component_width(p)?;
    // generatedConfig uses Int.toNat for nonpositive lane counts and
    // ignores the two editable delays when the DSP child is selected.
    let lanes = int(p, "n_inputs", 4)?;
    let a = int(p, "add_latency", 2)?;
    let m = int(p, "mult_latency", 3)?;
    let mode = popup(p, "mode", "dsp48e")?;
    let delay = match mode {
        "behavioral" => {
            ensure!(a >= 0 && m >= 0, "negative behavioral power latency");
            a as u64 + m as u64
        }
        "dsp48e" => {
            ensure!(w <= 18, "DSP48E bitwidth exceeds 18");
            4
        }
        v => bail!("unsupported mode={v:?}"),
    };
    let config = ctx.config(
        "Casper.SpectPower.Config",
        &format!("Casper.SpectPower.generatedConfig ⟨{w}, {a}, {m}, \"{mode}\", {lanes}⟩"),
    );
    let flow = Separate(" (profile : Casper.SpectPower.OutputProfile)", " profile");
    Ok(ctx.stream(flow, config, &format!("profile cfg{i}"), Some(delay), ""))
}

// SyncGen.Frontend.checkedFold bounds the odd part of the LCM to 64 bits,
// independently of the largest power of two in any input order.
fn reorder_factor(p: &Fields) -> Result<u128> {
    if !p.0.contains_key("reorder_vec") {
        // SyncGen.Frontend.libraryParameters has [5, 2, 2, 2].
        return Ok(10);
    }
    let orders = match p.value("reorder_vec")? {
        Value::Array(xs, _) => xs,
        x => vec![x],
    };
    let (mut odd, mut twos) = (1u64, 0);
    for order in orders {
        let n = order
            .integer()?
            .to_u64()
            .filter(|n| *n > 0)
            .context("reorder_vec requires positive 64-bit integers")?;
        twos = twos.max(n.trailing_zeros());
        let factor = n >> n.trailing_zeros();
        let (mut gcd, mut b) = (odd, factor);
        while b != 0 {
            (gcd, b) = (b, gcd % b);
        }
        odd = odd
            .checked_mul(factor / gcd)
            .context("reorder_vec LCM overflow")?;
    }
    Ok(u128::from(odd) << twos)
}

fn sync_gen(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let scalar = |key: &str, default: f64| -> Result<f64> {
        if !p.0.contains_key(key) {
            return Ok(default);
        }
        p.value(key)?
            .number()?
            .to_f64()
            .with_context(|| format!("invalid {key}"))
    };
    let acc = scalar("sim_acc_len", 7.0)?;
    let fft = scalar("fft_size", 256.0)?;
    let inputs = scalar("fft_simult_inputs", 8.0)?;
    let taps = nat(p, "pfb_fir_taps", 4)?;
    ensure!(taps > 0, "expected positive pfb_fir_taps");
    let scale = scalar("scale", 1.0)?;
    let factor = reorder_factor(p)?;
    // Follow the binary64 operation order and tolerance of Frontend.ordinary.
    let period = scale * acc * f64::from(taps) * fft * factor as f64 / inputs;
    let clocks = period.round();
    ensure!(
        (2.0..=4_294_967_297.0).contains(&clocks)
            && (period - clocks).abs() <= period / (1u64 << 50) as f64,
        "invalid sync_gen period {period}"
    );
    let raw = clocks as u64 - 2;
    let config = ctx.config("Casper.Blocks.SyncGen.CoreConfig", &format!("⟨{raw}⟩"));
    Ok(ctx.stream(SEPARATE, config, &format!("cfg{}", ctx.i), None, ""))
}
