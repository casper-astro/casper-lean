use super::{Flow, StageEmit, StageSpec, StreamStage};
use crate::{expr::Value, lean::quote, params::Fields};
use anyhow::{Result, bail, ensure};

pub(super) const FAMILIES: &[&str] = &[
    "biplex_core",
    "butterfly_direct",
    "fft",
    "fft_biplex",
    "fft_biplex_real_2x",
    "fft_biplex_real_4x",
    "fft_direct",
    "fft_stage_n",
    "fft_unscrambler",
    "fft_wideband_real",
    "bi_real_unscr_2x",
    "bi_real_unscr_4x",
    "biplex_cplx_unscrambler",
    "hilbert",
    "mirror_spectrum",
    "twiddle_coeff_0",
    "twiddle_coeff_1",
    "twiddle_general",
    "twiddle_pass_through",
    "twiddle_stage_2",
    "coeff_gen",
];

pub(super) fn resolve(ctx: &StageEmit) -> Option<Result<StageSpec>> {
    Some(match ctx.entry.family {
        "fft" | "fft_direct" | "fft_wideband_real" => network(ctx),
        "biplex_core" | "butterfly_direct" | "fft_biplex" | "fft_biplex_real_2x"
        | "fft_biplex_real_4x" | "fft_stage_n" | "bi_real_unscr_2x" | "bi_real_unscr_4x"
        | "hilbert" | "twiddle_general" | "coeff_gen" => resolved(ctx),
        "fft_unscrambler" => fft_unscrambler(ctx),
        "biplex_cplx_unscrambler" => complex_unscrambler(ctx),
        "mirror_spectrum" => mirror(ctx),
        "twiddle_coeff_0" | "twiddle_coeff_1" | "twiddle_pass_through" | "twiddle_stage_2" => {
            twiddle(ctx)
        }
        _ => return None,
    })
}

fn namespace(ctx: &StageEmit) -> &'static str {
    ctx.entry
        .simulink_ns
        .strip_suffix(".Simulink")
        .expect("catalog namespace")
}

fn int(p: &Fields, key: &str, default: i32) -> Result<i32> {
    if p.0.contains_key(key) {
        p.int(key)
    } else {
        Ok(default)
    }
}

fn flag(p: &Fields, key: &str, default: bool) -> Result<bool> {
    if p.0.contains_key(key) {
        p.flag(key)
    } else {
        Ok(default)
    }
}

// Scalar controls such as mult_spec=2 broadcast from a singleton list. Preserve
// rational shift selectors on the three networks that use MATLAB Rat values.
fn vector(p: &Fields, key: &str, rational: bool) -> Result<Vec<String>> {
    let items = match p.value(key)? {
        Value::Array(xs, _) => xs,
        x => vec![x],
    };
    items
        .iter()
        .map(|x| {
            if rational {
                Ok(x.number()?.to_string())
            } else {
                Ok(x.integer()?.to_string())
            }
        })
        .collect()
}

fn quantization(p: &Fields, enumeration: bool) -> Result<String> {
    let label = p.get("quantization")?;
    let (text, mode) = match label {
        "Truncate" => ("Truncate", ".truncate"),
        "Round  (unbiased: +/- Inf)" | "Round (unbiased: +/- Inf)" => {
            ("Round  (unbiased: +/- Inf)", ".nearestAway")
        }
        "Round  (unbiased: Even Values)" | "Round (unbiased: Even Values)" => {
            ("Round  (unbiased: Even Values)", ".nearestEven")
        }
        _ => bail!("unsupported quantization={label:?}"),
    };
    Ok(if enumeration {
        mode.into()
    } else {
        quote(text)
    })
}

// Group only masks that really share a public interface. In particular, the
// biplex wrappers don't all expose floating point, streams or coefficient
// generation, and the three versions of the binary point have distinct names.
const CLOCKS: &str = "add_latency mult_latency bram_latency conv_latency async";
const FLOAT: &str = "floating_point float_type exp_width frac_width";
const PIPES: &str = "add_pipe_latency mult_pipe_latency";
const ARITH: &str = "FFTSize input_bit_width coeff_bit_width quantization overflow coeffs_bit_limit coeff_sharing coeff_decimation max_fanout";
const SCHEDULE: &str = "bitgrowth max_bits hardcode_shifts shift_schedule mult_spec dsp48_adders";
const GENERATION: &str = "coeff_generation cal_bits n_bits_rotation";
const COEFFS: &str = "Coeffs StepPeriod";
const BUTTERFLY: &str =
    "n_inputs bin_pt_in bitgrowth downshift use_hdl use_embedded hardcode_shifts dsp48_adders";
const REAL: &str = "n_inputs FFTSize n_bits bin_pt async add_latency conv_latency bram_latency bram_map dsp48_adders";

fn keys(family: &str) -> &'static [&'static str] {
    match family {
        "biplex_core" => &[
            ARITH,
            CLOCKS,
            FLOAT,
            PIPES,
            SCHEDULE,
            "n_inputs bin_pt_in delays_bit_limit",
        ],
        "butterfly_direct" => &[
            ARITH, CLOCKS, FLOAT, PIPES, COEFFS, GENERATION, BUTTERFLY, "biplex",
        ],
        "fft" => &[
            ARITH,
            CLOCKS,
            SCHEDULE,
            GENERATION,
            "n_streams n_inputs bin_pt_in delays_bit_limit unscramble",
        ],
        "fft_biplex" => &[
            ARITH,
            CLOCKS,
            SCHEDULE,
            "n_streams n_inputs bin_pt_in delays_bit_limit",
        ],
        "fft_biplex_real_2x" => &[ARITH, CLOCKS, SCHEDULE, "n_inputs bin_pt delays_bit_limit"],
        "fft_biplex_real_4x" => &[
            ARITH,
            CLOCKS,
            SCHEDULE,
            FLOAT,
            PIPES,
            "n_inputs bin_pt_in delays_bit_limit",
        ],
        "fft_direct" => &[
            ARITH,
            CLOCKS,
            SCHEDULE,
            GENERATION,
            FLOAT,
            PIPES,
            "n_streams bin_pt_in map_tail LargerFFTSize StartStage",
        ],
        "fft_stage_n" => &[
            ARITH,
            CLOCKS,
            FLOAT,
            PIPES,
            BUTTERFLY,
            "FFTStage delays_bram",
        ],
        "fft_unscrambler" => &[
            FLOAT,
            "n_streams FFTSize n_inputs n_bits_in bram_latency coeffs_bit_limit async",
        ],
        "fft_wideband_real" => &[
            ARITH,
            CLOCKS,
            SCHEDULE,
            GENERATION,
            FLOAT,
            PIPES,
            "n_streams n_inputs bin_pt_in delays_bit_limit unscramble input_latency biplex_direct_latency",
        ],
        "bi_real_unscr_2x" => &[REAL, "reg_retiming"],
        "bi_real_unscr_4x" => &[REAL, FLOAT, "bram_delays"],
        "biplex_cplx_unscrambler" => &["FFTSize bram_latency coeffs_bit_limit async"],
        "hilbert" => &[
            FLOAT,
            "n_inputs BitWidth bin_pt_in add_latency conv_latency misc",
        ],
        "mirror_spectrum" => &[
            FLOAT,
            "n_inputs FFTSize input_bitwidth bin_pt_in bram_latency negate_latency negate_mode async",
        ],
        "twiddle_coeff_0" => &[CLOCKS, "n_inputs"],
        "twiddle_coeff_1" => &[CLOCKS, "n_inputs input_bit_width bin_pt_in"],
        "twiddle_general" => &[
            ARITH,
            CLOCKS,
            FLOAT,
            PIPES,
            COEFFS,
            GENERATION,
            "n_inputs bin_pt_in use_hdl use_embedded",
        ],
        "twiddle_stage_2" => &[CLOCKS, FLOAT, "n_inputs FFTSize input_bit_width bin_pt_in"],
        "coeff_gen" => &[
            CLOCKS,
            FLOAT,
            GENERATION,
            COEFFS,
            "FFTSize coeff_bit_width misc coeffs_bit_limit coeff_sharing coeff_decimation quantization reg_retiming",
        ],
        "twiddle_pass_through" => &["n_inputs async"],
        _ => unreachable!(),
    }
}

fn scalar(p: &Fields, f: &str, key: &str) -> Result<(&'static str, String)> {
    let name = match key {
        "n_inputs" if f == "fft_unscrambler" => "logLanes",
        "n_inputs" => "nInputs",
        "n_streams" if f == "fft_unscrambler" => "streams",
        "n_streams" => "nStreams",
        "FFTSize" => "fftSize",
        "FFTStage" => "fftStage",
        "LargerFFTSize" => "largerFftSize",
        "StartStage" => "startStage",
        "StepPeriod" => "stepPeriod",
        "input_bit_width" => "inputBitWidth",
        "input_bitwidth" => "inputBitwidth",
        "BitWidth" => "bitWidth",
        "n_bits" => "nBits",
        "n_bits_in" => "bits",
        "bin_pt_in" if f == "hilbert" => "binaryPoint",
        "bin_pt_in" => "binPtIn",
        "bin_pt" if f == "bi_real_unscr_2x" => "binaryPoint",
        "bin_pt" => "binPt",
        "exp_width" if f == "fft_unscrambler" => "exponentWidth",
        "frac_width" if f == "fft_unscrambler" => "fractionWidth",
        "exp_width" => "expWidth",
        "frac_width" => "fracWidth",
        "coeff_bit_width" => "coeffBitWidth",
        "coeffs_bit_limit" => "coeffsBitLimit",
        "delays_bit_limit" => "delaysBitLimit",
        "cal_bits" => "calBits",
        "n_bits_rotation" => "rotationBits",
        "max_fanout" => "maxFanout",
        "max_bits" => "maxBits",
        "add_latency" => "addLatency",
        "mult_latency" => "multLatency",
        "conv_latency" => "convLatency",
        "bram_latency" => "bramLatency",
        "add_pipe_latency" => "addPipeLatency",
        "mult_pipe_latency" => "multPipeLatency",
        "input_latency" => "inputLatency",
        "biplex_direct_latency" => "biplexDirectLatency",
        "negate_latency" => "negateLatency",
        _ => unreachable!("unknown FFT field {key}"),
    };
    let n = p.int(key)?;
    if key == "n_inputs" && f == "twiddle_coeff_1" {
        ensure!(
            n == 0,
            "twiddle_coeff_1: linked block negate_real rejects Latency for nonempty inputs"
        );
    } else if key == "n_inputs" && f == "twiddle_coeff_0" {
        // The zero-count branch has a spec but no timing guarantee.
        return Ok((name, n.to_string()));
    } else if matches!(
        key,
        "FFTSize"
            | "FFTStage"
            | "n_inputs"
            | "n_streams"
            | "input_bitwidth"
            | "input_bit_width"
            | "BitWidth"
            | "n_bits"
            | "n_bits_in"
            | "coeff_bit_width"
    ) {
        ensure!(n > 0, "{key}={n} is not an active FFT configuration");
    } else if key.ends_with("_latency") || key == "max_fanout" {
        ensure!(n >= 0, "negative {key}");
    }
    Ok((name, n.to_string()))
}

// Catch mask errors before asking Lean to extract the successful resolver
// branch. These are input requirements, not assumptions about the outputs.
fn validate(ctx: &StageEmit) -> Result<()> {
    let f = ctx.entry.family;
    let p = &ctx.p;
    // The twiddle library also has an unmasked navigation tile named
    // coeff_gen. The catalog matches its name, but it has no circuit.
    if f == "coeff_gen"
        && p.0
            .get("OpenFcn")
            .is_some_and(|v| v == "casper_library_ffts_twiddle_coeff_gen")
    {
        bail!("coeff_gen library navigation link has no stage");
    }
    if keys(f).contains(&SCHEDULE) {
        let (size, count, cap) = match f {
            "fft" | "fft_wideband_real" => (6, 5, 19),
            "fft_direct" => (2, 3, 19),
            "biplex_core" => (3, 2, 20),
            "fft_biplex" => (2, 2, 18),
            _ => (2, 2, 19),
        };
        if flag(p, "hardcode_shifts", f == "fft_direct")? {
            let shifts = if p.0.contains_key("shift_schedule") {
                vector(p, "shift_schedule", true)?.len()
            } else {
                count
            };
            ensure!(
                shifts >= int(p, "FFTSize", size)? as usize,
                "shift_schedule too short for hardcode_shifts"
            );
        }
        if flag(p, "bitgrowth", f == "biplex_core")? && !flag(p, "floating_point", false)? {
            ensure!(
                int(p, "input_bit_width", 18)? <= int(p, "max_bits", cap)?,
                "max_bits below input_bit_width"
            );
        }
    }
    if matches!(f, "mirror_spectrum" | "bi_real_unscr_4x") {
        ensure!(
            int(p, "n_inputs", 1)? <= 512,
            "more than 1024 complex component slices"
        );
    }
    if !flag(p, "floating_point", false)? {
        let point = match f {
            "hilbert" => Some(("bin_pt_in", "BitWidth")),
            "mirror_spectrum" => Some(("bin_pt_in", "input_bitwidth")),
            "bi_real_unscr_2x" | "bi_real_unscr_4x" => Some(("bin_pt", "n_bits")),
            _ => None,
        };
        if let Some((key, width)) = point {
            let w = int(p, width, 18)?;
            let default = if key == "bin_pt" { 17 } else { w - 1 };
            ensure!(int(p, key, default)? <= w, "{key} exceeds {width}");
        }
        if f == "twiddle_stage_2" && !p.0.contains_key("bin_pt_in") {
            ensure!(
                int(p, "input_bit_width", 18)? >= 17,
                "default bin_pt_in exceeds input_bit_width"
            );
        }
        if f == "coeff_gen" && int(p, "coeff_bit_width", 18)? > 64 {
            ensure!(
                p.0.contains_key("Coeffs") && vector(p, "Coeffs", false)?.len() > 2,
                "static or explicit coefficient width exceeds 64 bits"
            );
        }
    }
    Ok(())
}

// Overlay only supplied mask fields on the pinned initializer defaults. Model
// text never becomes an identifier or an unchecked Lean expression.
fn mask(ctx: &StageEmit, base: &str) -> Result<String> {
    let p = &ctx.p;
    let f = ctx.entry.family;
    let mut fields = Vec::new();
    // Some initializer-only controls do not occur in the Lean record.
    // Evaluate them too, so a missing workspace binding stays diagnostic.
    if matches!(f, "fft_stage_n" | "biplex_core") && p.0.contains_key("drawing_version") {
        p.nat("drawing_version")?;
    }
    if matches!(f, "fft_stage_n" | "fft_direct" | "mirror_spectrum")
        && p.0.contains_key("reg_retiming")
    {
        p.flag("reg_retiming")?;
    }
    for key in keys(f).iter().flat_map(|s| s.split_ascii_whitespace()) {
        if !p.0.contains_key(key) {
            continue;
        }
        let string_flag =
            || -> Result<String> { Ok(quote(if p.flag(key)? { "on" } else { "off" })) };
        let (name, value) = match key {
            "async" if f == "biplex_cplx_unscrambler" => ("asyncText", string_flag()?),
            "async"
                if matches!(
                    f,
                    "bi_real_unscr_2x"
                        | "bi_real_unscr_4x"
                        | "mirror_spectrum"
                        | "twiddle_coeff_0"
                        | "twiddle_pass_through"
                ) =>
            {
                ("async", string_flag()?)
            }
            "async" => ("async", p.flag(key)?.to_string()),
            "misc" if f == "hilbert" => ("misc", string_flag()?),
            "misc" => ("misc", p.flag(key)?.to_string()),
            "bram_map" => ("bramMap", string_flag()?),
            "bram_delays" => ("bramDelays", string_flag()?),
            "reg_retiming" if f == "bi_real_unscr_2x" => ("regRetiming", string_flag()?),
            "reg_retiming" => ("regRetiming", p.flag(key)?.to_string()),
            "dsp48_adders" if matches!(f, "bi_real_unscr_2x" | "bi_real_unscr_4x") => {
                ("dsp48Adders", string_flag()?)
            }
            "dsp48_adders" => ("dsp48Adders", p.flag(key)?.to_string()),
            "bitgrowth" => ("bitgrowth", p.flag(key)?.to_string()),
            "downshift" => ("downshift", p.flag(key)?.to_string()),
            "map_tail" => ("mapTail", p.flag(key)?.to_string()),
            "biplex" => ("biplex", p.flag(key)?.to_string()),
            "delays_bram" => ("delaysBram", p.flag(key)?.to_string()),
            "use_hdl" => ("useHdl", p.flag(key)?.to_string()),
            "use_embedded" => ("useEmbedded", p.flag(key)?.to_string()),
            "hardcode_shifts" => ("hardcodeShifts", p.flag(key)?.to_string()),
            "unscramble" => ("unscramble", p.flag(key)?.to_string()),
            "coeff_sharing" => ("coeffSharing", p.flag(key)?.to_string()),
            "coeff_decimation" => ("coeffDecimation", p.flag(key)?.to_string()),
            "coeff_generation" => ("coeffGeneration", p.flag(key)?.to_string()),
            "floating_point"
                if matches!(
                    f,
                    "fft_biplex_real_4x"
                        | "fft_unscrambler"
                        | "bi_real_unscr_4x"
                        | "hilbert"
                        | "mirror_spectrum"
                ) =>
            {
                ("floatingPoint", u8::from(p.flag(key)?).to_string())
            }
            "floating_point" => ("floating", p.flag(key)?.to_string()),
            "float_type" => {
                let name = if matches!(
                    f,
                    "fft_unscrambler"
                        | "bi_real_unscr_4x"
                        | "hilbert"
                        | "mirror_spectrum"
                        | "twiddle_stage_2"
                ) {
                    "floatType"
                } else {
                    "floatSelection"
                };
                let code = match p.get(key)? {
                    "single" | "Single" => 1,
                    "custom" | "Custom" => 2,
                    _ => p.nat(key)?,
                };
                ensure!(matches!(code, 1 | 2), "unsupported float_type={code}");
                if code == 2 && flag(p, "floating_point", false)? {
                    let min = if matches!(
                        f,
                        "hilbert" | "bi_real_unscr_4x" | "fft_biplex_real_4x" | "fft_wideband_real"
                    ) {
                        2
                    } else {
                        1
                    };
                    ensure!(
                        int(p, "exp_width", 8)? >= min && int(p, "frac_width", 24)? >= min,
                        "custom float requires exp_width and frac_width >= {min}"
                    );
                }
                (name, code.to_string())
            }
            "quantization" => ("quantization", quantization(p, f == "coeff_gen")?),
            "overflow" => {
                let label = p.get(key)?;
                ensure!(
                    matches!(label, "Wrap" | "Saturate" | "Error"),
                    "unsupported overflow={label:?}"
                );
                ("overflow", quote(label))
            }
            "negate_mode" => {
                let mode = p.get(key)?;
                ensure!(
                    mode.eq_ignore_ascii_case("logic") || mode.eq_ignore_ascii_case("dsp48e"),
                    "unsupported negate_mode={mode:?}"
                );
                ("negateMode", quote(mode))
            }
            "Coeffs" | "mult_spec" | "shift_schedule" => {
                let rat =
                    key != "Coeffs" && matches!(f, "fft" | "fft_direct" | "fft_wideband_real");
                let xs = vector(p, key, rat)?;
                let name = match key {
                    "Coeffs" => {
                        ensure!(
                            xs.len().is_power_of_two(),
                            "Coeffs must have a nonzero power-of-two length"
                        );
                        ensure!(
                            xs.len() == 1 || int(p, "StepPeriod", 0)? >= 0,
                            "negative StepPeriod"
                        );
                        ensure!(
                            int(p, "FFTSize", 6)? <= 1 || !xs.iter().any(|x| x.starts_with('-')),
                            "negative coefficient index"
                        );
                        ensure!(
                            f != "twiddle_general"
                                || xs != ["1"]
                                || !flag(p, "floating_point", false)?,
                            "floating quarter-turn has no twiddle_general Simulink.block"
                        );
                        "coeffs"
                    }
                    "mult_spec" => {
                        ensure!(
                            xs.iter().all(|x| matches!(x.as_str(), "0" | "1" | "2")),
                            "invalid mult_spec"
                        );
                        "multSpec"
                    }
                    _ => "shiftSchedule",
                };
                (name, format!("[{}]", xs.join(", ")))
            }
            "bin_pt_in" if f == "twiddle_stage_2" => {
                let xs = vector(p, key, false)?;
                if !flag(p, "floating_point", false)? {
                    ensure!(
                        xs.len() == 1 || xs.len() == int(p, "n_inputs", 1)? as usize,
                        "bin_pt_in must be scalar or per-lane"
                    );
                    let width = int(p, "input_bit_width", 18)?;
                    ensure!(
                        xs.iter()
                            .all(|x| x.parse::<i32>().is_ok_and(|b| b <= width)),
                        "invalid bin_pt_in"
                    );
                }
                ("binPts", format!("[{}]", xs.join(", ")))
            }
            "n_inputs" if f == "twiddle_pass_through" => {
                ("countIsZero", pass_empty(p)?.to_string())
            }
            _ => scalar(p, f, key)?,
        };
        fields.push(format!("{name} := {value}"));
    }
    validate(ctx)?;
    if !p.0.contains_key("bin_pt_in") {
        let default_point = match f {
            "hilbert" => Some(("binaryPoint", "BitWidth")),
            "mirror_spectrum" => Some(("binPtIn", "input_bitwidth")),
            _ => None,
        };
        if let Some((name, key)) = default_point {
            fields.push(format!("{name} := {}", int(p, key, 18)? - 1));
        }
    }
    if f == "fft_direct" && flag(p, "map_tail", true)? {
        let size = int(p, "FFTSize", 2)?;
        let larger = int(p, "LargerFFTSize", 12)?;
        ensure!(larger >= size, "LargerFFTSize is smaller than FFTSize");
        // Both parent initializers index the tail from one. The standalone
        // initializer's fixed 10 is for three stages, and fails for two.
        let start = larger - size + 1;
        if !p.0.contains_key("StartStage") {
            fields.push(format!("startStage := {start}"));
        } else {
            ensure!(
                larger - size <= 1 || p.int("StartStage")? >= start,
                "StartStage produces unsupported coefficient order"
            );
        }
    }
    if f == "fft_biplex" {
        let size = int(p, "FFTSize", 2)?;
        let limit = int(p, "coeffs_bit_limit", 8)?;
        fields.push(format!(
            "storageBram := Casper.BiplexCplxUnscrambler.signedStorageThreshold {size} ({limit})"
        ));
    }
    Ok(if fields.is_empty() {
        base.into()
    } else {
        format!("{{ {base} with\n  {} }}", fields.join("\n  "))
    })
}

// The public ports are multi-pin interfaces. Lean infers dependent binder
// types (such as Environment cfgN.stages) from the specialized block term.
// For large FFTs keep resolver success explicit: reducing an exponential
// coefficient table or reorder map in the kernel can exhaust memory. This
// proof only selects a successful result; it cannot supply a different config.
macro_rules! pins {
    ($conditional:expr, $bind:literal, $args:literal) => {{
        let flow = if $conditional {
            Flow::Separate(concat!(" (ready : _)", $bind), concat!(" ready", $args))
        } else {
            Flow::Separate($bind, $args)
        };
        (flow, $args)
    }};
}

fn select(i: usize, code: &mut String, conditional: bool) -> String {
    if conditional {
        code.push_str(&format!(
            "def cfg{i} (ready : result{i}.isSome = true) := result{i}.get ready\n"
        ));
        format!("(cfg{i} ready)")
    } else {
        code.push_str(&format!(
            "set_option maxHeartbeats 1400000 in\nset_option maxRecDepth 4096 in\ndef cfg{i} := result{i}.get (by decide +kernel)\n"
        ));
        format!("cfg{i}")
    }
}

fn stream(ctx: &StageEmit, flow: Flow, config: String, args: &str, spec_extra: &str) -> StageSpec {
    let ns = ctx.entry.simulink_ns;
    StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow,
        config,
        block: format!("{ns}.block {args}"),
        spec: format!("{ns}.spec {args}{spec_extra}"),
        sync: None,
    })
}

// StreamStage.sync holds a numeric delay for the composer. Here the delay
// depends on runtime coefficient data. Preserve the exact symbolic contract
// (including fft_direct's control-fill hypothesis) on the same block term.
fn symbolic_sync(ctx: &StageEmit, flow: Flow, code: &mut String, cfg: &str) {
    let ns = namespace(ctx);
    let i = ctx.i;
    let (bind, _) = flow.binders();
    let (arg, latency) = match ctx.entry.family {
        "fft_direct" => (
            "env",
            format!("{ns}.Simulink.latency {cfg} env ({ns}.stageCount {cfg}.source - 1)"),
        ),
        "butterfly_direct" => (
            "data",
            format!("{ns}.twiddleLatency {cfg} data + {ns}.controlTailCycles {cfg}"),
        ),
        "twiddle_general" => ("data", format!("{ns}.totalDataLatency {cfg} data")),
        _ => unreachable!(),
    };
    let (bind, extra) = if ctx.entry.family == "fft_direct" {
        (
            format!(
                "{} (fill : ∀ s t, env.controlCompletion s 0 false t = false)",
                bind.replace("(env : _)", &format!("(env : {ns}.Environment {cfg})"))
            ),
            " fill",
        )
    } else {
        (bind, "")
    };
    code.push_str(&format!(
        "theorem sync{i}{bind} :\n    SyncContract ({ns}.Simulink.block {cfg} {arg}) ({latency}) :=\n  {ns}.Simulink.sync {cfg} {arg}{extra}\n"
    ));
}

fn resolved(ctx: &StageEmit) -> Result<StageSpec> {
    let ns = namespace(ctx);
    let i = ctx.i;
    let f = ctx.entry.family;
    let p = &ctx.p;
    let (base, resolver, success) = match f {
        "bi_real_unscr_4x" => ("numericFallback", "compile", "live"),
        "fft_biplex_real_4x" => ("initializerDefaults", "compile", "live"),
        "bi_real_unscr_2x" => ("initializerDefaults", "resolve", "circuit"),
        "hilbert" => ("numericFallbackRepresentative", "resolve", "circuit"),
        _ => ("initializerDefaults", "resolve", "ready"),
    };
    let source = mask(ctx, &format!("{ns}.{base}"))?;
    let size = int(p, "FFTSize", 6)?;
    if matches!(
        f,
        "biplex_core" | "fft_biplex" | "fft_biplex_real_2x" | "fft_biplex_real_4x"
    ) {
        ensure!(size >= 2, "biplex core requires FFTSize >= 2");
    }
    if f == "fft_stage_n" {
        ensure!(
            int(p, "FFTStage", 5)? <= int(p, "FFTSize", 5)?,
            "FFTStage exceeds FFTSize"
        );
    }
    let conditional =
        size > 7 || (p.0.contains_key("Coeffs") && vector(p, "Coeffs", false)?.len() > 64);
    let selected = if f == "bi_real_unscr_2x" {
        format!(
            "if h : c.lanes ≠ 0 then some (⟨c, h⟩ : {{ c : {ns}.Config // c.lanes ≠ 0 }}) else none"
        )
    } else {
        "some c".into()
    };
    let mut code = format!(
        "def mask{i} := {source}\ndef result{i} :=\n  match {ns}.{resolver} mask{i} with\n  | .{success} c => {selected}\n  | _ => none\n"
    );
    let cfg = select(i, &mut code, conditional);
    let (flow, runtime) = match f {
        "fft_biplex_real_2x" => pins!(
            conditional,
            " (env : _) (ei oi : Nat → Casper.ReorderFamily.Word)",
            " env ei oi"
        ),
        "fft_stage_n" => pins!(
            conditional,
            " (policy : Casper.Blocks.FftStageNFamily.Policy) (coeff : _)",
            " policy coeff"
        ),
        "bi_real_unscr_2x" => pins!(
            conditional,
            " (ei oi : Nat → Casper.ReorderFamily.Word)",
            " ei oi"
        ),
        "bi_real_unscr_4x" => pins!(conditional, "", ""),
        "hilbert" => pins!(conditional, " (mw : Nat) (codec : _)", " mw codec"),
        "butterfly_direct" => pins!(conditional, " (data : _)", " data"),
        "twiddle_general" => pins!(
            conditional,
            " (data : Casper.CoeffGenFamily.ResolvedData)",
            " data"
        ),
        "coeff_gen" => pins!(
            conditional,
            " (data : Casper.CoeffGenFamily.ResolvedData) (mw : Nat)",
            " data mw"
        ),
        _ => pins!(conditional, " (env : _)", " env"),
    };
    if matches!(f, "twiddle_general" | "butterfly_direct") {
        symbolic_sync(ctx, flow, &mut code, &cfg);
    }
    if f == "bi_real_unscr_2x" {
        return Ok(stream(
            ctx,
            flow,
            code,
            &format!("{cfg}.val ei oi"),
            &format!(" {cfg}.property"),
        ));
    }
    Ok(stream(ctx, flow, code, &format!("{cfg}{runtime}"), ""))
}

fn complex_unscrambler(ctx: &StageEmit) -> Result<StageSpec> {
    let ns = namespace(ctx);
    let i = ctx.i;
    let raw = mask(ctx, &format!("{ns}.initializerDefaults"))?;
    let config = ctx.config(&format!("{ns}.RawParameters"), &raw);
    let args = format!(
        "cfg{i} enableDefault ({ns}.signedStorageThreshold cfg{i}.fftSize.toNat cfg{i}.coeffsBitLimit) ty"
    );
    Ok(stream(
        ctx,
        Flow::Separate(
            " (enableDefault : Bool) (ty : Casper.HW.Ty)",
            " enableDefault ty",
        ),
        config,
        &args,
        " (by decide) (by decide) (by decide)",
    ))
}

fn mirror(ctx: &StageEmit) -> Result<StageSpec> {
    let ns = namespace(ctx);
    let i = ctx.i;
    let p = &ctx.p;
    let raw = mask(ctx, &format!("{ns}.initializerDefaults"))?;
    let bram = int(p, "bram_latency", 2)? as u64;
    let negate = if p.0.contains_key("negate_mode")
        && p.get("negate_mode")?.eq_ignore_ascii_case("dsp48e")
    {
        3
    } else {
        int(p, "negate_latency", 1)? as u64
    };
    let config = format!(
        "def mask{i} := {raw}\ndef result{i} := ({ns}.resolve mask{i}).toOption.join\n\
         def cfg{i} := result{i}.get (by decide +kernel)\n\
         theorem ok{i} : cfg{i}.Valid := {ns}.resolve_valid mask{i} cfg{i} rfl\n"
    );
    let args = format!("cfg{i} widths");
    let mut stage = ctx.stream(
        Flow::Separate(
            " (widths : CasperLean.MirrorSpectrumFull.InputWidths)",
            " widths",
        ),
        config,
        &args,
        Some(bram + negate + 2),
        &format!(" ok{i}"),
    );
    if let StageSpec::Streaming(s) = &mut stage {
        s.spec.push_str(&format!(" ok{i}"));
    }
    Ok(stage)
}

fn pass_empty(p: &Fields) -> Result<bool> {
    use num_traits::Zero;
    Ok(p.0.contains_key("n_inputs") && p.value("n_inputs")?.number()?.is_zero())
}

fn twiddle(ctx: &StageEmit) -> Result<StageSpec> {
    let i = ctx.i;
    let ns = namespace(ctx);
    let p = &ctx.p;
    let inherited = Flow::Separate(" (ty : Casper.HW.Ty)", " ty");
    let empty = Flow::Separate("", "");
    let latency = || -> Result<u64> {
        Ok(int(p, "mult_latency", 2)? as u64
            + int(p, "add_latency", 1)? as u64
            + int(p, "conv_latency", 2)? as u64)
    };
    Ok(match ctx.entry.family {
        "twiddle_coeff_0" => {
            let raw = mask(ctx, &format!("{ns}.sourceDefaults"))?;
            ctx.stream(
                inherited,
                ctx.config(&format!("{ns}.Config"), &raw),
                &format!("cfg{i} ty"),
                (int(p, "n_inputs", 1)? != 0).then_some(1 + latency()?),
                " (by decide) (by decide)",
            )
        }
        "twiddle_coeff_1" => {
            // Only the stored empty mask generates a block. Simulink.spec
            // covers both outcomes and takes no proof of the zero test.
            let raw = mask(ctx, &format!("{ns}.maskDefaults"))?;
            StageSpec::Streaming(StreamStage {
                imports: vec![ctx.entry.lean_module],
                flow: empty,
                config: ctx.config("Casper.Blocks.TwiddleP", &raw),
                block: format!("{ns}.Simulink.block cfg{i} rfl"),
                spec: format!("{ns}.Simulink.spec cfg{i}"),
                sync: None,
            })
        }
        "twiddle_pass_through" => {
            let raw = mask(ctx, &format!("{ns}.fallbackDefault"))?;
            let live = !pass_empty(p)?;
            ctx.stream(
                inherited,
                ctx.config(&format!("{ns}.ResolvedParams"), &raw),
                &format!("cfg{i} ty"),
                live.then_some(0),
                " rfl",
            )
        }
        "twiddle_stage_2" => {
            let raw = mask(ctx, &format!("{ns}.initializerDefaults"))?;
            let post = latency()?;
            let cycles = post + int(p, "bram_latency", 2)? as u64;
            ensure!(
                int(p, "FFTSize", 5)? >= 2
                    && post >= 1
                    && cycles - int(p, "conv_latency", 2)? as u64 >= 2,
                "invalid twiddle_stage_2 counter or delay"
            );
            ctx.stream(
                empty,
                ctx.config(&format!("{ns}.Config"), &format!("⟨{raw}, by decide⟩")),
                &format!("cfg{i}"),
                Some(cycles),
                "",
            )
        }
        _ => unreachable!(),
    })
}

// Use a node-local namespace so multiple FFTs can be emitted in one system.
// A direct network requires a total function, even outside the generated
// stage/group range. Extend with its first resolved cell, as in FftFamilyResolution.
const DIRECT: &str = r"def checked (p : Prop) [Decidable p] : Option (PLift p) := if h : p then some ⟨h⟩ else none
open Casper.FftDirectFamily in
def direct (p : Parameters) : Option {n : Network // n.source = p} := do
  let _ : Decidable (ReadyForChildren p) := by unfold ReadyForChildren; infer_instance
  let ⟨ok⟩ ← checked (ReadyForChildren p)
  let ⟨live⟩ ← checked (∀ s : Fin (stageCount p), ∀ g : Fin (2 ^ s.val),
      (Casper.FftFamily.resolvedDirectChild? (stageParameters p s g)).isSome = true)
  let fallback := (Casper.FftFamily.resolvedDirectChild? (stageParameters p 0 0)).get
    (live ⟨0, by have := ok.1; unfold stageCount; omega⟩ ⟨0, by change 0 < 1; decide⟩)
  return ⟨{ source := p, sourceReady := ok, aliasFree := all_ports_injective p
            child := fun s g =>
              if h : s < stageCount p ∧ g < 2 ^ s then
                (Casper.FftFamily.resolvedDirectChild? (stageParameters p s g)).get (live ⟨s, h.1⟩ ⟨g, h.2⟩)
              else fallback
            childReady := by
              intro s g hs hg
              rw [dite_eq_left ⟨hs, hg⟩]
              exact Casper.FftFamily.resolved_direct_child_get _ _ }, rfl⟩
";

const CORE: &str = r"open Casper.Blocks.BiplexCoreFamily in
def coreFor (p : Parameters) : Option {c : Config // resolve p = .ready c} :=
  match resolve p with
  | .ready c => some ⟨c, rfl⟩
  | _ => none
";

const FINAL: &str = r"open Casper.FftUnscrambler in
def finalFor (p : Parameters) : Option {c : CircuitConfig // resolveCircuit (resolvedContext p) p true = .ok c} :=
  match resolveCircuit (resolvedContext p) p true with
  | .ok c => some ⟨c, rfl⟩
  | _ => none
";

const FFT: &str = r"open Casper.FftFamily in
def plan (p : Parameters) : Option Network := do
  let ⟨hp⟩ ← checked (FreshReady p)
  let ⟨popup⟩ ← checked (wrapperPopupError p = none)
  let ⟨expand⟩ ← checked (wrapperExpandError p = none)
  let ⟨core, hc⟩ ← coreFor (coreParameters p)
  let ⟨d, hd⟩ ← direct (directParameters p)
  let ⟨hf⟩ ← checked (0 < (bcuParameters p).fftSize)
  let ⟨hb⟩ ← checked (0 ≤ (bcuParameters p).bramLatency)
  let ⟨fits⟩ ← checked (Casper.BiplexCplxUnscrambler.childFits (bcuParameters p))
  let ⟨widths⟩ ← checked (p.unscramble = true → FinalWidthsAgree p)
  let last : FinalStage p true ← if h : p.unscramble then do
      let ⟨c, res⟩ ← finalFor (unscramblerParameters p)
      pure (.reorder c h res)
    else pure (.bypass (by simpa using h))
  return ⟨p, hp, popup, expand, core, hc, d, hd, true, hf, hb, fits, true, last, widths⟩
";

const WIDEBAND: &str = r"open Casper.BiRealUnscr4x in
def realFor (p : RawConfig) : Option {c : Config // c.raw = p} :=
  match compile p with
  | .live c => if h : c.raw = p then some ⟨c, h⟩ else none
  | _ => none
open Casper.FftWidebandReal in
def widePlan (p : Parameters) : Option Network := do
  let ⟨hp⟩ ← checked (ReadyForChildren p)
  let ⟨core, hc⟩ ← coreFor (coreParameters p)
  let ⟨real, hr⟩ ← realFor (realParameters p)
  let ⟨d, hd⟩ ← direct (directParameters p)
  let last : OutputStage p ← if h : effectiveUnscramble p then do
      let ⟨c, res⟩ ← finalFor (unscramblerParameters p)
      pure (.reordered h ⟨c, true, res⟩)
    else pure (.bypass (by simpa using h))
  return ⟨p, hp, core, Casper.Blocks.BiplexCoreFamily.resolve_source _ _ hc, real, hr, d, hd, last⟩
";

fn network(ctx: &StageEmit) -> Result<StageSpec> {
    let f = ctx.entry.family;
    let ns = namespace(ctx);
    let i = ctx.i;
    let p = &ctx.p;
    let source = mask(ctx, &format!("{ns}.initializerDefaults"))?;
    let direct = f == "fft_direct";
    let size = int(p, "FFTSize", if direct { 2 } else { 6 })?;
    let lanes = int(p, "n_inputs", 2)?;
    if direct {
        ensure!(size <= 30, "fft_direct exceeds bus width limit");
    } else {
        ensure!(size - lanes >= 2, "FFTSize - n_inputs must be at least 2");
        let real = f == "fft_wideband_real";
        if real && lanes == 1 {
            ensure!(
                int(p, "n_streams", 1)? % 2 == 0,
                "wideband input count must be a multiple of four"
            );
        } else if flag(p, "unscramble", true)? {
            check_unscrambler(size - i32::from(real), lanes - i32::from(real))?;
        }
    }
    let conditional =
        size > 7 || (direct && flag(p, "map_tail", true)? && int(p, "LargerFFTSize", 12)? > 7);
    let (helpers, result) = match f {
        "fft_direct" => (
            String::new(),
            format!("(Plan{i}.direct mask{i}).map Subtype.val"),
        ),
        "fft" => (
            format!("{CORE}{FINAL}{FFT}"),
            format!("Plan{i}.plan mask{i}"),
        ),
        "fft_wideband_real" => (
            format!("{CORE}{FINAL}{WIDEBAND}"),
            format!("Plan{i}.widePlan mask{i}"),
        ),
        _ => unreachable!(),
    };
    let mut code = format!(
        "def mask{i} := {source}\nnamespace Plan{i}\n{DIRECT}{helpers}end Plan{i}\ndef result{i} := {result}\n"
    );
    let cfg = select(i, &mut code, conditional);
    let (flow, _) = pins!(conditional, " (env : _)", " env");
    if direct {
        symbolic_sync(ctx, flow, &mut code, &cfg);
    }
    Ok(ctx
        .stream(flow, code, &format!("{cfg} env"), None, "")
        .with_import("CasperLean.Blocks.FftFamilyResolution"))
}

fn check_unscrambler(size: i32, lanes: i32) -> Result<()> {
    ensure!(
        lanes > 0 && lanes <= size / 2 && lanes < size - 2,
        "invalid FFT unscrambler geometry (FFTSize={size}, n_inputs={lanes})"
    );
    Ok(())
}

fn fft_unscrambler(ctx: &StageEmit) -> Result<StageSpec> {
    let i = ctx.i;
    let ns = namespace(ctx);
    let raw = mask(ctx, &format!("{ns}.initializerDefaults"))?;
    let size = int(&ctx.p, "FFTSize", 15)?;
    check_unscrambler(size, int(&ctx.p, "n_inputs", 2)?)?;
    let conditional = size > 8;
    let mut code = format!(
        "def mask{i} := {raw}\nnamespace Plan{i}\n{FINAL}end Plan{i}\ndef result{i} := Plan{i}.finalFor mask{i}\n"
    );
    let cfg = select(i, &mut code, conditional);
    let (flow, _) = pins!(
        conditional,
        " (initial : Nat → Casper.ReorderFamily.LaneData)",
        " initial"
    );
    Ok(stream(
        ctx,
        flow,
        code,
        &format!("{cfg}.val initial"),
        &format!(" ({ns}.resolvedContext mask{i}) mask{i} true {cfg}.property"),
    ))
}
