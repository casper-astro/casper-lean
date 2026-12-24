use super::{
    Flow::{self, Separate},
    StageEmit, StageSpec, StreamStage,
};
use crate::{expr::Value, lean::quote, params::Fields};
use anyhow::{Result, bail, ensure};
use num_traits::ToPrimitive;

pub(super) const FAMILIES: &[&str] = &[
    "first_tap",
    "first_tap_real",
    "last_tap",
    "last_tap_async",
    "last_tap_real",
    "pfb_coeff_gen",
    "pfb_fir",
    "pfb_fir_coeff_gen",
    "pfb_fir_generic",
    "pfb_fir_real",
    "pfb_fir_taps",
    "tap",
    "tap_async",
    "tap_real",
    "auto_tap",
    "baseline_tap",
    "cmac",
    "cross_multiplier",
    "dual_pol_cmac",
    "xeng",
    "xeng_descramble",
    "xeng_descramble_4ant",
    "xeng_tvg",
];

pub(super) fn resolve(ctx: &StageEmit) -> Option<Result<StageSpec>> {
    Some(match ctx.entry.family {
        "first_tap" | "first_tap_real" => first_tap(ctx),
        "last_tap" | "last_tap_async" | "last_tap_real" => last_tap(ctx),
        "tap" | "tap_real" => tap(ctx),
        "tap_async" => tap_async(ctx),
        "pfb_coeff_gen" => coeff_gen(ctx),
        "pfb_fir" | "pfb_fir_real" => fir(ctx),
        "pfb_fir_coeff_gen" => fir_coeff_gen(ctx),
        "pfb_fir_generic" => fir_generic(ctx),
        "pfb_fir_taps" => fir_taps(ctx),
        "auto_tap" | "baseline_tap" => correlator_tap(ctx),
        "cmac" | "dual_pol_cmac" => cmac(ctx),
        "cross_multiplier" => cross_multiplier(ctx),
        "xeng" => xeng(ctx),
        "xeng_descramble" | "xeng_descramble_4ant" => descramble(ctx),
        "xeng_tvg" => tvg(ctx),
        _ => return None,
    })
}

// Only an absent key gets a default. In particular, an unevaluated MATLAB
// identifier must reach Fields even when the corresponding control is hidden.
#[derive(Clone, Copy)]
struct Mask<'a>(&'a Fields<'a>);

const EVEN: &str = "Round  (unbiased: Even Values)";
const AWAY: &str = "Round  (unbiased: +/- Inf)";
const IMPLEMENTATIONS: &[&str] = &[
    "behavioral HDL",
    "standard core",
    "embedded multiplier core",
];

impl<'a> Mask<'a> {
    fn has(self, key: &str) -> bool {
        self.0.0.contains_key(key)
    }

    fn nat(self, key: &str, default: u32) -> Result<u32> {
        if self.has(key) {
            self.0.nat(key)
        } else {
            Ok(default)
        }
    }

    fn positive(self, key: &str, default: u32) -> Result<u32> {
        let n = self.nat(key, default)?;
        ensure!(n > 0, "expected positive {key}, got 0");
        Ok(n)
    }

    fn int(self, key: &str, default: i32) -> Result<i32> {
        if self.has(key) {
            self.0.int(key)
        } else {
            Ok(default)
        }
    }

    fn flag(self, key: &str, default: bool) -> Result<bool> {
        if self.has(key) {
            self.0.flag(key)
        } else {
            Ok(default)
        }
    }

    fn switch(self, key: &str, default: bool) -> Result<&'static str> {
        Ok(if self.flag(key, default)? {
            "on"
        } else {
            "off"
        })
    }

    fn choice(self, key: &str, default: &'a str, choices: &[&str]) -> Result<&'a str> {
        let v = if self.has(key) {
            self.0.get(key)?
        } else {
            default
        };
        if !choices.contains(&v) {
            if crate::expr::identifier(v) {
                self.0.value(key)?;
            }
            bail!("unsupported {key}={v:?}")
        }
        Ok(v)
    }

    fn window(self) -> Result<&'a str> {
        self.choice(
            "WindowType",
            "hamming",
            &[
                "bartlett",
                "barthannwin",
                "blackman",
                "blackmanharris",
                "bohamwin",
                "chebwin",
                "flattopwin",
                "gausswin",
                "hamming",
                "hann",
                "kaiser",
                "nuttallwin",
                "parzenwin",
                "rectwin",
                "tukeywin",
                "triang",
                "userwindow",
                "bohmanwin",
                "hanning",
            ],
        )
    }

    fn fwidth(self) -> Result<num_rational::BigRational> {
        if self.has("fwidth") {
            Ok(self.0.value("fwidth")?.number()?)
        } else {
            Ok(num_rational::BigRational::from_integer(1.into()))
        }
    }

    fn quant(self, key: &str, default: &'a str) -> Result<&'static str> {
        Ok(
            match self.choice(
                key,
                default,
                &["Truncate", AWAY, EVEN, "Round  (unbiased: even values)"],
            )? {
                "Truncate" => "truncate",
                AWAY => "nearestAway",
                _ => "nearestEven",
            },
        )
    }

    fn quant_name(self, default: &'a str) -> Result<&'static str> {
        Ok(match self.quant("quantization", default)? {
            "truncate" => "Truncate",
            "nearestAway" => AWAY,
            _ => EVEN,
        })
    }

    fn codes(self, key: &str, default: u32) -> Result<Vec<u32>> {
        if !self.has(key) {
            return Ok(vec![default]);
        }
        let values = match self.0.value(key)? {
            Value::Array(xs, _) => xs,
            x => vec![x],
        };
        values
            .iter()
            .map(|v| {
                v.integer()?
                    .to_u32()
                    .filter(|&n| n <= 2)
                    .ok_or_else(|| anyhow::anyhow!("invalid {key} code {v}"))
            })
            .collect()
    }
}

const SEPARATE: Flow = Separate("", "");

fn config(ctx: &StageEmit, fields: &str) -> String {
    let ns = ctx.entry.simulink_ns.trim_end_matches(".Simulink");
    ctx.config(&format!("{ns}.Config"), &format!("⟨{fields}⟩"))
}

// Some native proofs take validity evidence between the block arguments.
// Keep those arguments out of the actual block application.
fn proved(
    ctx: &StageEmit,
    flow: Flow,
    config: String,
    args: &str,
    spec: &str,
    sync: Option<(u64, String)>,
) -> StageSpec {
    let ns = ctx.entry.simulink_ns;
    StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow,
        config,
        block: format!("{ns}.block {args}"),
        spec: format!("{ns}.spec {spec}"),
        sync,
    })
}

fn ceil_log2(n: u32) -> u32 {
    u32::BITS - n.saturating_sub(1).leading_zeros()
}

fn check_ring(delay: u64, bram: i32) -> Result<()> {
    ensure!(
        bram > 0 && u64::from(bram.unsigned_abs()) + 1 < delay && delay <= 1 << 53,
        "invalid delay {delay} for bram_latency={bram}"
    );
    Ok(())
}

// The isolated tap masks omit physical bus widths. Use the aligned packing
// from the library drawings: real above imaginary, one coefficient per tap.
fn raw_tap(ctx: &StageEmit, raw: &str, latency: Option<u64>, extra: &str) -> StageSpec {
    let cfg = config(ctx, &format!("⟨{raw}⟩, by decide"));
    ctx.stream(SEPARATE, cfg, &format!("cfg{}", ctx.i), latency, extra)
}

fn first_tap(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let real = ctx.entry.family == "first_tap_real";
    let size = p.int("PFBSize", 6)?;
    let inputs = p.int("n_inputs", 2)?;
    let pols = if real {
        p.positive("n_pol_blocks", 8)?
    } else {
        1
    };
    let exponent = i64::from(size) - i64::from(inputs);
    // For real taps a serial polarization factor can cancel a negative exponent.
    ensure!(
        (-31..=53).contains(&exponent),
        "invalid PFB phase exponent {exponent}"
    );
    let divisor = 1u64 << (-exponent).max(0);
    ensure!(u64::from(pols) % divisor == 0, "nonintegral tap delay");
    let delay = (u128::from(pols) << exponent.max(0)) / u128::from(divisor);
    let bram = p.int("bram_latency", if real { 3 } else { 1 })?;
    check_ring(delay.try_into()?, bram)?;
    let taps = p.positive("TotalTaps", 4)?;
    ensure!(taps >= 2, "first tap needs a remaining coefficient");
    let d = p.positive("BitWidthIn", 8)?;
    let c = p.positive("CoeffBitWidth", 8)?;
    let din = u64::from(d) * if real { 1 } else { 2 };
    let bus = u64::from(c) * u64::from(taps);
    let serial = if real {
        format!("{pols}, ")
    } else {
        String::new()
    };
    let raw = format!(
        "{size}, {inputs}, {serial}{d}, {c}, {din}, {bus}, {}, {bram}, {taps}, {}, {}, {}, {}",
        p.nat("mult_latency", 1)?,
        quote(p.window()?),
        quote(&p.fwidth()?.to_string()),
        p.flag("use_hdl", real)?,
        p.flag("use_embedded", !real)?
    );
    Ok(raw_tap(ctx, &raw, None, ""))
}

fn last_tap(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let async_tap = ctx.entry.family == "last_tap_async";
    let hdl = p.flag("use_hdl", ctx.entry.family != "last_tap")?;
    let embedded = p.flag("use_embedded", ctx.entry.family == "last_tap")?;
    let d = p.positive(
        if async_tap {
            "data_in_bits"
        } else {
            "BitWidthIn"
        },
        8,
    )?;
    let c = p.positive(
        if async_tap {
            "coeff_bits"
        } else {
            "CoeffBitWidth"
        },
        8,
    )?;
    let m = u64::from(p.nat("mult_latency", 2)?);
    if ctx.entry.family == "last_tap_real" {
        return Ok(raw_tap(
            ctx,
            &format!("{d}, {c}, {d}, {c}, {m}, {hdl}, {embedded}"),
            Some(m),
            "",
        ));
    }
    let a = u64::from(p.nat("add_latency", 1)?);
    let (taps, raw) = if async_tap {
        let taps = p.positive("total_taps", 2)?;
        let out = p.positive("data_out_bits", 18)?;
        let num = p.int("input_num", 1)?;
        let debug = p.flag("debug_mode", false)?;
        ensure!(!debug || num >= 0, "negative debug input_num");
        let raw = format!(
            "{taps}, {d}, {out}, {c}, {a}, {m}, {num}, {debug}, {}, {hdl}, {embedded}, .{}",
            p.flag("async", true)?,
            p.quant("quantization", "Truncate")?
        );
        (taps, raw)
    } else {
        let taps = p.positive("TotalTaps", 4)?;
        let out = p.positive("BitWidthOut", 18)?;
        let tail = 2 * (u128::from(d) + u128::from(c)) * u128::from(taps - 1);
        let raw = format!(
            "{taps}, {d}, {out}, {c}, {a}, {m}, {}, {hdl}, {embedded}, {}, {c}, {tail}",
            quote(p.quant_name("Truncate")?),
            2 * u64::from(d)
        );
        (taps, raw)
    };
    // The adder tree depth is well-founded recursion. Certify the computed
    // numeric delay in the kernel before specializing the imported theorem.
    let latency = m + (u64::from(ceil_log2(taps)) + 1) * a;
    let field = if async_tap {
        "leadingLatency"
    } else {
        "latency"
    };
    let i = ctx.i;
    let cfg = config(ctx, &format!("⟨{raw}⟩, by decide"));
    let args = format!("cfg{i}");
    let sync = format!(
        "by\n  have h : cfg{i}.{field} = {latency} := by decide +kernel\n  rw [← h]\n  exact {}.sync cfg{i}",
        ctx.entry.simulink_ns
    );
    Ok(proved(
        ctx,
        SEPARATE,
        cfg,
        &args,
        &args,
        Some((latency, sync)),
    ))
}

fn tap(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let real = ctx.entry.family == "tap_real";
    let d = u64::from(p.positive("data_width", 8)?);
    let c = u64::from(p.positive("coeff_width", 12)?);
    let frac = p.int("coeff_frac_width", 3)?;
    let delay = p.nat("delay", 4)?;
    let m = p.nat("mult_latency", 2)?;
    let bram = p.int("bram_latency", 1)?;
    if delay > 0 {
        check_ring(delay.into(), bram)?;
    }
    let hdl = p.flag("use_hdl", real)?;
    let embedded = p.flag("use_embedded", !real)?;
    // A standalone interior tap has two coefficients left and one prior product.
    let raw = if real {
        format!(
            "{delay}, {m}, {c}, {frac}, {d}, {bram}, {d}, {}, {hdl}, {embedded}",
            2 * c
        )
    } else {
        ensure!(
            frac >= 0 && u64::from(frac.unsigned_abs()) <= c,
            "invalid coeff_frac_width"
        );
        format!(
            "{}, {}, {}, {d}, {c}, {frac}, {m}, {delay}, {bram}, {hdl}, {embedded}",
            2 * d,
            2 * c,
            2 * (d + c)
        )
    };
    Ok(raw_tap(
        ctx,
        &raw,
        (delay == 0).then_some(0),
        " (by decide)",
    ))
}

fn tap_async(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let k = p.positive("this_tap", 1)?;
    let taps = p.positive("total_taps", 2)?;
    let size = p.int("pfb_bits", 5)?;
    let inputs = p.int("simul_bits", 1)?;
    ensure!(
        k < taps && inputs <= size,
        "invalid this_tap/total_taps or simul_bits/pfb_bits"
    );
    let d = u128::from(p.positive("data_in_bits", 8)?);
    let c = u128::from(p.positive("coeff_bits", 8)?);
    let bus = c * u128::from(taps - k + 1);
    let tail = 2 * (d + c) * u128::from(k - 1);
    let raw = format!(
        "{k}, {taps}, {size}, {inputs}, {d}, {}, {c}, {bus}, {tail}, {}, {}, {}, {}, {}, {}, {}",
        2 * d,
        p.nat("mult_latency", 2)?,
        p.nat("bram_latency", 3)?,
        p.int("fwidth", 1)?,
        p.flag("debug_mode", false)?,
        p.flag("use_hdl", true)?,
        p.flag("use_embedded", false)?,
        p.flag("async", true)?
    );
    Ok(raw_tap(ctx, &raw, None, ""))
}

fn coeff_gen(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let size = p.nat("PFBSize", 2)?;
    let inputs = p.nat("n_inputs", 0)?;
    let lane = p.nat("nput", 0)?;
    ensure!(
        inputs <= size && (inputs >= 32 || lane < 1 << inputs),
        "invalid n_inputs or nput"
    );
    let fan = u64::from(p.nat("fan_latency", 1)?);
    let bram = u64::from(p.nat("bram_latency", 2)?);
    let fw = p.fwidth()?;
    let cfg = config(
        ctx,
        &format!(
            "{size}, {inputs}, {}, {}, {lane}, {fan}, {bram}, {}, {}, {}, {}, {}",
            p.positive("TotalTaps", 4)?,
            p.positive("CoeffBitWidth", 8)?,
            p.flag("debug_mode", false)?,
            p.flag("CoeffDistMem", false)?,
            quote(p.window()?),
            fw.numer(),
            fw.denom()
        ),
    );
    // Lean infers the dependent width from the numbered config in each application.
    let flow = Separate(
        " (ty : Casper.HW.Ty) (convert : Casper.PfbCoeffGen.CoeffExpr → BitVec _) (initial : BitVec ty.w)",
        " ty convert initial",
    );
    Ok(ctx.stream(
        flow,
        cfg,
        &format!("cfg{} ty convert initial", ctx.i),
        Some(fan + bram + 1),
        "",
    ))
}

fn fir(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let i = ctx.i;
    let real = ctx.entry.family == "pfb_fir_real";
    let size = p.nat("PFBSize", 5)?;
    let inputs = p.nat("n_inputs", 1)?;
    let taps = p.positive("TotalTaps", 2)?;
    let pols = if real {
        p.positive("n_pol_blocks", 1)?
    } else {
        1
    };
    ensure!(
        inputs < size || (real && inputs == size),
        "invalid n_inputs for PFBSize"
    );
    let d = p.positive("BitWidthIn", 8)?;
    let out = p.nat("BitWidthOut", 18)?;
    let c = p.positive("CoeffBitWidth", 18)?;
    let add = p.nat("add_latency", 1)?;
    let mult = p.nat("mult_latency", 2)?;
    let bram = p.nat("bram_latency", 2)?;
    let fan = p.nat("fan_latency", 1)?;
    if taps > 1 {
        ensure!(size - inputs <= 53, "PFB delay exceeds flintmax");
        let spacing = u128::from(pols) << (size - inputs);
        check_ring(spacing.try_into()?, bram.try_into()?)?;
    }
    let codes = p
        .codes("mult_spec", 2)?
        .into_iter()
        .map(|n| format!(".finite {n} 1"))
        .collect::<Vec<_>>()
        .join(", ");
    let options = format!(
        "\"{}\", \"{}\", \"{}\", {}, {}, {}, [{codes}]",
        p.switch("MakeBiplex", false)?,
        p.switch("coeffs_share", !real)?,
        p.switch("CoeffDistMem", false)?,
        quote(p.window()?),
        quote(&p.fwidth()?.to_string()),
        quote(p.quant_name(EVEN)?)
    );
    let fold = p.switch("coeffs_fold", false)?;
    let clocks = format!("{d}, {out}, {c}, {add}, {mult}, {bram}, some {fan}");
    let front = u64::from(bram) + u64::from(fan) + 1 + u64::from(mult);
    let (cfg, flow, args, tail) = if real {
        let conv = p.nat("conv_latency", 1)?;
        let folding = p.switch("adder_folding", true)?;
        let imp = p.choice("adder_imp", "Fabric", &["Behavioral", "Fabric", "DSP48"])?;
        // Growth is a MATLAB callback result, independent of the ROM image.
        // Prove the two growth-dependent width bounds for every natural growth.
        let cfg = format!(
            r#"def raw{i} : Casper.PfbFirReal.RawConfig :=
  ⟨{size}, {inputs}, {taps}, {pols}, {clocks}, {conv}, {options}, "{folding}", "{imp}", "{fold}"⟩
def cfg{i} (growth : Nat) : Casper.PfbFirReal.Config :=
  ⟨raw{i}, growth, by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, ⟨{fan}, rfl, by decide⟩, by decide,
      ?_, ?_, Or.inr (by decide), by decide⟩
    all_goals simp [Casper.PfbFirReal.rawAdderBits, Casper.PfbFirReal.rawOutputBits,
      Casper.PfbFirReal.rawProductBP, raw{i}]
    all_goals omega⟩
"#
        );
        let flow = Separate(
            " (growth : Nat) (coeff : Casper.PfbFirReal.Coefficients _) (width : Fin _ → Fin _ → Nat)",
            " growth coeff width",
        );
        (cfg, flow, format!("(cfg{i} growth) coeff width"), conv)
    } else {
        let cfg = config(
            ctx,
            &format!("⟨{size}, {inputs}, {taps}, {clocks}, {options}, \"{fold}\"⟩, by decide"),
        );
        let flow = Separate(
            " (coeff : Casper.PfbFir.Coefficients _) (width : Fin _ → Fin _ → Nat)",
            " coeff width",
        );
        (cfg, flow, format!("cfg{i} coeff width"), add)
    };
    Ok(ctx.stream(
        flow,
        cfg,
        &args,
        (taps == 1).then_some(front + u64::from(tail)),
        " rfl",
    ))
}

// The saved library templates have zero taps (cleanup). Use the initializer's
// four-tap fallback only for omitted counts, never for an explicit zero.
fn even_taps(p: Mask, key: &str) -> Result<u32> {
    let n = p.nat(key, 4)?;
    ensure!(
        n >= 4 && n % 2 == 0,
        "{key} must be even and at least four for a populated FIR"
    );
    Ok(n)
}

fn fir_coeff_gen(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let i = ctx.i;
    let size = p.nat("pfb_size", 5)?;
    let inputs = p.nat("n_inputs", 0)?;
    ensure!(inputs <= size, "n_inputs exceeds pfb_size");
    let taps = even_taps(p, "n_taps")?;
    let width = p.positive("n_bits_coeff", 12)?;
    let fan = u64::from(p.nat("fan_latency", 1)?);
    let bram = u64::from(p.nat("bram_latency", 2)?);
    let area = p.choice("bram_optimization", "Area", &["Area", "Speed"])? == "Area";
    let fw = p.fwidth()?;
    let cfg = format!(
        "def cfg{i} (coeff : Casper.PfbFirCoeffGen.Coefficients) : Casper.PfbFirCoeffGen.Config :=\n  \
        let base : Casper.PfbFirCoeffGen.Config := ⟨{size}, {inputs}, {taps}, {width}, {fan}, {bram}, {}, {area}, {}, {}, {}, {}, {}, false⟩\n  \
        {{ base with folded := Casper.PfbFirCoeffGen.computeFolded base coeff }}\n",
        p.flag("async", false)?,
        p.positive("max_fanout", 1)?,
        p.int("add_latency", 1)?,
        quote(p.window()?),
        fw.numer(),
        fw.denom()
    );
    let flow = Separate(
        " (policy : Casper.PfbFirCoeffGen.ResetPolicy) (ty : Casper.HW.Ty) (coeff : Casper.PfbFirCoeffGen.Coefficients) (initial : BitVec ty.w)",
        " policy ty coeff initial",
    );
    let args = format!(
        "policy (cfg{i} coeff) ty (Casper.PfbFirCoeffGen.resolveROM (cfg{i} coeff) coeff) initial"
    );
    // The generic parent supplies the concrete Simulink.Readout instance.
    Ok(ctx
        .stream(flow, cfg, &args, Some(fan + bram), "")
        .with_import("CasperLean.Blocks.PfbFirGenericContract"))
}

fn fixed_point(p: Mask) -> Result<()> {
    ensure!(
        !p.flag("floating_point", false)?,
        "Simulink.block models the fixed-point FIR only"
    );
    p.choice("float_type", "single", &["single", "custom", "1", "2"])?;
    for key in ["frac_width", "exp_width", "fixed_float_latency"] {
        p.int(key, 0)?;
    }
    Ok(())
}

fn fir_generic(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let i = ctx.i;
    fixed_point(p)?;
    let streams = p.positive("n_streams", 1)?;
    let inputs = p.nat("n_inputs", 0)?;
    let size = p.nat("PFBSize", 5)?;
    let taps = even_taps(p, "TotalTaps")?;
    let d = p.positive("BitWidthIn", 8)?;
    let c = p.positive("CoeffBitWidth", 12)?;
    let out = match p.nat("BitWidthOut", 18)? {
        0 => format!("{} + gain.val", u64::from(d) + u64::from(c) - 1),
        n => n.to_string(),
    };
    let async_mode = p.flag("async", false)?;
    let fan = p.nat("fan_latency", 1)?;
    ensure!(
        inputs <= size && (!async_mode || fan > 0),
        "invalid n_inputs or async fan_latency"
    );
    let area = p.choice("coeffs_bram_optimization", "Area", &["Area", "Speed"])? == "Area";
    let opt = p.choice("delays_bram_optimization", "Area", &["Area", "Speed"])?;
    p.choice(
        "multiplier_implementation",
        IMPLEMENTATIONS[0],
        IMPLEMENTATIONS,
    )?;
    p.int("fanout", 4)?;
    let fw = p.fwidth()?;
    let fields = format!(
        "{streams}, {inputs}, {size}, {taps}, {d}, {c}, {out}, gain.val, {}, {async_mode}, {fan}, {}, {}, {}, {}, .{}, {area}, \"{opt}\", {}, {}, {}, false",
        p.flag("complex", false)?,
        p.nat("bram_latency", 2)?,
        p.nat("mult_latency", 2)?,
        p.nat("add_latency", 1)?,
        p.nat("conv_latency", 1)?,
        p.quant("quantization", EVEN)?,
        quote(p.window()?),
        fw.numer(),
        fw.denom()
    );
    // Prove folding idempotence for symbolic geometry. Specializing rfl at a
    // concrete PFB size would make Lean unfold the whole coefficient table.
    let bound = format!("(Casper.PfbFirTaps.ceilLog2 {taps} + 3)");
    let cfg = format!(
        r#"def base{i} (gain : Fin {bound}) : Casper.PfbFirGeneric.Resolved :=
  ⟨{fields}⟩
def cfg{i} (gain : Fin {bound}) (coeff : Casper.PfbFirGeneric.Coefficients) :=
  Casper.PfbFirGeneric.bindCoefficientFolding (base{i} gain) coeff
open Casper.PfbFirGeneric in
theorem fold{i} (c : Resolved) (coeff : Coefficients) :
    (bindCoefficientFolding c coeff).coefficientFolded =
    (bindCoefficientFolding (bindCoefficientFolding c coeff) coeff).coefficientFolded := rfl
theorem ok{i} (gain : Fin {bound}) (coeff : Casper.PfbFirGeneric.Coefficients) : (cfg{i} gain coeff).Valid := by
  apply Casper.PfbFirGeneric.coefficient_folding_valid
  dsimp only [base{i}, Casper.PfbFirGeneric.Resolved.Valid]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by omega, by decide, by decide, by decide, by decide, Nat.le_of_lt_succ gain.isLt⟩
"#
    );
    let flow = Separate(
        " (policy : Casper.PfbFirGeneric.ResetPolicy) (gain : Fin _) (coeff : Casper.PfbFirGeneric.Coefficients)",
        " policy gain coeff",
    );
    let args = format!("policy (cfg{i} gain coeff) coeff");
    Ok(proved(
        ctx,
        flow,
        cfg,
        &args,
        &format!("{args} (ok{i} gain coeff) (fold{i} (base{i} gain) coeff)"),
        None,
    ))
}

fn fir_taps(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    fixed_point(p)?;
    let streams = p.positive("n_streams", 1)?;
    let inputs = p.int("n_inputs", 0)?;
    let size = p.int("pfb_size", 5)?;
    let taps = p.positive("n_taps", 4)?;
    let d = p.positive("n_bits_data", 8)?;
    let c = p.positive("n_bits_coeff", 12)?;
    let bp = p.int("bin_pt_coeff", 11)?;
    ensure!(
        i64::from(bp) <= i64::from(c),
        "bin_pt_coeff exceeds n_bits_coeff"
    );
    ensure!(taps == 1 || inputs <= size, "n_inputs exceeds pfb_size");
    let outputs = if inputs < 0 {
        ensure!(
            inputs.unsigned_abs() <= streams.trailing_zeros(),
            "nonintegral FIR output count"
        );
        (streams >> inputs.unsigned_abs()).to_string()
    } else {
        format!("{streams} * 2 ^ {inputs}")
    };
    let mult = u64::from(p.nat("mult_latency", 2)?);
    let fan = u64::from(p.nat("fan_latency", 1)?);
    let bram = u64::from(p.nat("bram_latency", 1)?);
    let opt = p.choice("bram_optimization", "Area", &["Area", "Speed"])?;
    let imp = p.choice(
        "multiplier_implementation",
        IMPLEMENTATIONS[0],
        IMPLEMENTATIONS,
    )?;
    let cfg = ctx.config("Casper.PfbFirTaps.Resolved", &format!(
        "⟨{streams}, {inputs}, {size}, {outputs}, {taps}, {d}, {c}, {bp}, {}, {}, {mult}, {}, {fan}, {bram}, \"{opt}\", \"{imp}\"⟩",
        p.flag("complex", false)?, p.flag("async", false)?, p.nat("add_latency", 1)?));
    let args = format!("cfg{}", ctx.i);
    let sync = (taps == 1).then(|| {
        (
            fan + bram + mult,
            format!("{}.sync {args} (by decide)", ctx.entry.simulink_ns),
        )
    });
    Ok(proved(
        ctx,
        SEPARATE,
        cfg,
        &args,
        &format!("{args} (by decide) (by decide) (by decide)"),
        sync,
    ))
}

fn cmac_latencies(p: Mask, default_mult: u32) -> Result<(u32, u32)> {
    let mult = p.nat("mult_latency", default_mult)?;
    let add = p.nat("add_latency", 1)?;
    ensure!(
        mult > 0 || add > 0,
        "CMAC requires positive total product latency"
    );
    Ok((mult, add))
}

fn correlator_tap(ctx: &StageEmit) -> Result<StageSpec> {
    let i = ctx.i;
    let p = Mask(&ctx.p);
    let auto = ctx.entry.family == "auto_tap";
    let ants = p.positive("n_ants", 4)?;
    let bits = p.positive("n_bits", 4)?;
    let acc = p.nat("acc_len", if auto { 64 } else { 32 })?;
    ensure!(acc >= 2, "acc_len must be at least 2");
    let (mult, add) = cmac_latencies(p, 2)?;
    let bram = p.int("bram_latency", 2)?;
    let kind = p.int("mult_type", if auto { 0 } else { 2 })?;
    let ram = p.int("use_bram_delay", 1)?;
    let common = format!("{bits}, {acc}, {add}, {mult}, {bram}, {kind}");
    if auto {
        let simultaneous = p.int("n_simultan", 2)?;
        if ram != 0 {
            check_ring(
                u64::from(acc) * u64::from(ants.div_ceil(2)) - u64::from(ants / 2),
                bram,
            )?;
        }
        let cfg = config(
            ctx,
            &format!("{ants}, {common}, {}, {simultaneous}", ram != 0),
        ) + &ctx.legal("Casper.AutoTap.Legal");
        let flow = Separate(
            " (w : Nat) (initial : Casper.AutoTap.Startup _ w)",
            " w initial",
        );
        Ok(proved(
            ctx,
            flow,
            cfg,
            &format!("cfg{i} w initial"),
            &format!("cfg{i} ok{i} w initial"),
            None,
        ))
    } else {
        let sep = p.nat("ant_sep", 1)?;
        let threshold = u128::from(sep) * u128::from(acc);
        ensure!(
            threshold < 1u128 << (ceil_log2(ants) + ceil_log2(acc))
                && threshold <= 1 << 53
                && u64::from(ants) * u64::from(acc) <= 1 << 53,
            "baseline period or threshold exceeds counter domain"
        );
        if ram != 0 {
            check_ring(acc.into(), bram)?;
        }
        let cfg = config(ctx, &format!("{ants}, {sep}, {common}, {ram}"))
            + &ctx.legal("CasperLean.BaselineTap.Legal");
        let flow = Separate(" (initial : CasperLean.BaselineTap.Startup _)", " initial");
        let proof = format!("cfg{i} ok{i} initial");
        Ok(proved(
            ctx,
            flow,
            cfg,
            &format!("cfg{i} initial"),
            &proof,
            Some((0, format!("{}.sync {proof}", ctx.entry.simulink_ns))),
        ))
    }
}

fn overflow(p: Mask) -> Result<&'static str> {
    Ok(
        match p.choice(
            "overflow",
            "Wrap",
            &["Wrap", "Saturate", "Error", "Flag as error"],
        )? {
            "Wrap" => "wrap",
            "Saturate" => "saturate",
            _ => "flagError",
        },
    )
}

fn cmac(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let acc = p.positive("acc_len", 128)?;
    let (mult, add) = cmac_latencies(p, 1)?;
    let imp = match p.choice(
        "multiplier_implementation",
        IMPLEMENTATIONS[2],
        IMPLEMENTATIONS,
    )? {
        "behavioral HDL" => "behavioral",
        "standard core" => "standard",
        _ => "embedded",
    };
    let (flow, operands) = if ctx.entry.family == "cmac" {
        // Hidden controls are read by the mask but not propagated to cmult.
        p.int("conv_latency", 0)?;
        p.int("in_latency", 0)?;
        p.quant("quantization", "Truncate")?;
        overflow(p)?;
        let a = p.positive("n_bits_a", 4)?;
        let b = p.positive("n_bits_b", 4)?;
        let ap = p.nat("bin_pt_a", 3)?;
        let bp = p.nat("bin_pt_b", 3)?;
        ensure!(ap <= a && bp <= b, "invalid CMAC binary point");
        (
            Separate(" (initial : Casper.Cmac.Startup _)", " initial"),
            format!("{a}, {ap}, {b}, {bp}"),
        )
    } else {
        let w = p.positive("n_bits_in", 4)?;
        let bp = p.nat("bin_pt_in", 3)?;
        ensure!(bp <= w, "bin_pt_in exceeds n_bits_in");
        (
            Separate(" (initial : Casper.DualPolCmac.Startup _)", " initial"),
            format!("{w}, {bp}"),
        )
    };
    let cfg = config(ctx, &format!("{acc}, {operands}, {mult}, {add}, .{imp}"));
    Ok(ctx.stream(flow, cfg, &format!("cfg{} initial", ctx.i), None, ""))
}

fn cross_multiplier(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    // The saved zero-stream instance still has the source's sync delay.
    let streams = p.nat("streams", 0)?;
    let agg = p.positive("aggregation", 2)?;
    let input = p.positive("bit_width_in", 4)?;
    let output = p.positive("bit_width_out", 9)?;
    let ip = p.nat("binary_point_in", 3)?;
    let op = p.nat("binary_point_out", 6)?;
    ensure!(
        input <= 2047 && output <= 4096 && ip <= input && op <= output,
        "invalid cross-multiplier format"
    );
    let mult = u64::from(p.nat("mult_latency", 2)?);
    let add = u64::from(p.nat("add_latency", 1)?);
    let conv = u64::from(p.nat("conv_latency", 0)?);
    let quant = p.quant("quantisation", "Truncate")?;
    let cfg = config(
        ctx,
        &format!(
            "{streams}, {agg}, {input}, {ip}, {output}, {op}, {mult}, {add}, {conv}, .{quant}, .{}",
            overflow(p)?
        ),
    );
    Ok(ctx.stream(
        SEPARATE,
        cfg,
        &format!("cfg{}", ctx.i),
        Some(1 + mult + add + conv),
        "",
    ))
}

fn demux(p: Mask, default: u32) -> Result<(u32, &'static str)> {
    let n = p.nat("demux_factor", default)?;
    Ok((
        n,
        match n {
            1 => "one",
            2 => "two",
            4 => "four",
            8 => "eight",
            _ => bail!("invalid demux_factor={n}"),
        },
    ))
}

fn check_pivot(ants: u32) -> Result<()> {
    let n = u128::from(ants);
    let quarters = 3 * n * (n / 2 + 1);
    ensure!(
        quarters % 4 == 0 && quarters / 4 < n * (n + 1) / 2,
        "unresolved descrambler pivot for {ants} antennas"
    );
    Ok(())
}

// ship_el_del = floor(acc_len / (num_taps * demux_factor)) - 1.
fn check_shipping(acc: u32, taps: u32, factor: u32) -> Result<()> {
    ensure!(
        u64::from(acc) >= u64::from(taps) * u64::from(factor),
        "negative ship_el_del: acc_len={acc} needs at least {taps} taps × {factor}"
    );
    Ok(())
}

// Mirror XengConfig.ScheduleDomain and XengConfig.ScheduleFits (matching xeng_init.m:94-142).
fn check_xeng_schedule(
    ants: u32,
    bits: u32,
    acc: u32,
    add: u32,
    mult: u32,
    factor: u32,
) -> Result<()> {
    let ants = u64::from(ants);
    let bits = u64::from(bits);
    let acc = u64::from(acc);
    let add = u64::from(add);
    let mult = u64::from(mult);
    let factor = u64::from(factor);
    let taps = ants / 2 + 1;
    let frame = ants * acc;
    let bit_growth = if acc <= 1 {
        0
    } else {
        u64::from((acc - 1).ilog2()) + 1
    };
    let window_delay = add + mult + acc + ants / 2 + 2;
    ensure!(
        frame <= (1u64 << 48)
            && 8 * (2 * bits + 1 + bit_growth) <= (1u64 << 53)
            && window_delay <= (1u64 << 53),
        "X-engine schedule exceeds arithmetic domain bounds"
    );

    let valid_slots = ants * taps;
    let elements = ants * (ants + 1) / 2;
    let word_period = (frame / valid_slots / factor).max(1);
    let read_clocks = factor * elements * word_period;
    ensure!(
        read_clocks <= frame,
        "X-engine descrambler needs {read_clocks} clocks for {} output words, but the frame has {frame} clocks",
        factor * elements
    );

    let mut lower_writes = Vec::new();
    let mut upper_writes = Vec::new();
    for s in 0..valid_slots {
        let slot_clock = (s / taps) * acc + (s % taps);
        let last_triangle = (s % taps) + (s / taps) + 1 < taps;
        if !last_triangle {
            lower_writes.push(slot_clock + 2);
        } else if s % taps != 0 {
            upper_writes.push(slot_clock + 2);
        }
    }
    let pivot_q = if ants == 4 { 36 } else { 3 * valid_slots };
    ensure!(
        4 * (lower_writes.len() as u64) == pivot_q
            && 4 * (upper_writes.len() as u64) + pivot_q == 4 * elements,
        "X-engine descrambler cannot write every baseline once per frame with {ants} antennas"
    );

    let mut writes = lower_writes;
    writes.extend(upper_writes.into_iter().map(|w| w + frame));
    let start_slot = (3 * valid_slots).div_ceil(4) - 1;
    let read_start = (start_slot / taps) * acc + (start_slot % taps) + 3;
    for (addr, &w) in writes.iter().enumerate() {
        let first_read = read_start + ((addr as u64) * factor + 1) * word_period;
        let last_read = first_read + (factor - 1) * word_period;
        ensure!(
            w < first_read && last_read < w + frame,
            "X-engine descrambler reads wide address {addr} outside the lifetime of the requested integration"
        );
    }
    Ok(())
}

fn xeng(ctx: &StageEmit) -> Result<StageSpec> {
    let i = ctx.i;
    let p = Mask(&ctx.p);
    // n_ants = 0 deletes the drawing. Only omission uses the initializer fallback.
    let raw = p.positive("n_ants", 8)?;
    let ants = raw.max(4);
    let bits = p.positive("n_bits", 4)?;
    let acc = p.positive("acc_len", 128)?;
    let (mult, add) = cmac_latencies(p, 1)?;
    let bram = p.int("bram_latency", 2)?;
    let ram = p.int("use_bram_delay", 1)?;
    let (factor, demux) = demux(p, 4)?;
    let dedicated = p.codes("use_ded_mult", 1)?;
    let codes = if p.has("mult_type") {
        p.codes("mult_type", 1)?
    } else {
        dedicated
    };
    let count = ants / 2 + 1;
    check_shipping(acc, count, factor)?;
    ensure!(
        ants != 5 && acc > count && u64::from(ants) * u64::from(acc) <= 1 << 53,
        "invalid X-engine antenna count or accumulation length"
    );
    ensure!(
        codes.len() == 1 || codes.len() == count as usize,
        "expected one multiplier type or {count}"
    );
    ensure!(
        codes.iter().all(|&c| matches!(c, 0..=2)),
        "X-engine multiplier type must be 0, 1, or 2"
    );
    if ants != 4 {
        check_pivot(ants)?;
    }
    if ram != 0 {
        check_ring(acc.into(), bram)?;
    }
    check_xeng_schedule(ants, bits, acc, add, mult, factor)?;
    let cfg = config(
        ctx,
        &format!(
            "{raw}, {bits}, {acc}, {add}, {mult}, {bram}, {ram}, {codes:?}, .{demux}, by decide, by decide"
        ),
    ) + &ctx.legal("Casper.Xeng.DrawLegal");
    let flow = Separate(
        " (mcnt : Casper.HW.Ty) (initial : Casper.Xeng.Startup _)",
        " mcnt initial",
    );
    Ok(proved(
        ctx,
        flow,
        cfg,
        &format!("cfg{i} mcnt initial"),
        &format!("cfg{i} ok{i}.1 mcnt initial"),
        None,
    ))
}

fn descramble(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let args = format!("cfg{}", ctx.i);
    if ctx.entry.family == "xeng_descramble_4ant" {
        let (factor, mode) = demux(p, 1)?;
        let bits = p.int("n_bits", 8)?;
        let acc = p.positive("acc_len", 256)?;
        check_shipping(acc, 3, factor)?;
        ensure!(
            2 * i64::from(bits) + i64::from(ceil_log2(acc)) + 1 > 0,
            "nonpositive descrambler lane width"
        );
        let cfg = config(
            ctx,
            &format!("{bits}, {acc}, .{mode}, by decide, by decide"),
        );
        // The parent supplies the actual RAM interpreter for the Machine class.
        Ok(ctx
            .stream(SEPARATE, cfg, &args, None, "")
            .with_import("CasperLean.Blocks.XengContract"))
    } else {
        let (factor, _) = demux(p, 8)?;
        let ants = p.positive("num_ants", 8)?;
        let acc = p.positive("acc_len", 128)?;
        check_shipping(acc, ants / 2 + 1, factor)?;
        check_pivot(ants)?;
        let cfg = config(
            ctx,
            &format!("{ants}, {}, {acc}, {factor}", p.positive("n_bits", 4)?),
        );
        Ok(proved(
            ctx,
            SEPARATE,
            cfg,
            &args,
            &format!("{args} (by decide)"),
            None,
        ))
    }
}

fn tvg(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let i = ctx.i;
    // The input format and constant nibble are independent of the three mask values.
    let cfg = format!(
        "def cfg{i} (fmt : Casper.Blocks.XengTvg.Format) (nibble : Fin 16) : Casper.Blocks.XengTvg.Config := ⟨{}, {}, {}, fmt, nibble⟩\n",
        p.int("ant_bits", 2)?,
        p.nat("x_int_bits", 5)?,
        p.nat("sync_period", 15)?
    );
    let flow = Separate(
        " (fmt : Casper.Blocks.XengTvg.Format) (nibble : Fin 16) (regs : Nat → Fin 8 → BitVec 32)",
        " fmt nibble regs",
    );
    Ok(ctx.stream(flow, cfg, &format!("(cfg{i} fmt nibble) regs"), None, ""))
}
