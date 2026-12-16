use super::{Flow, Flow::*, Output, StageEmit, StageSpec, StreamStage};
use crate::{
    expr::Value,
    lean::{list, quote},
    params::Fields,
};
use anyhow::{Context, Result, bail, ensure};
use num_traits::{ToPrimitive, Zero};

pub(super) const FAMILIES: &[&str] = &[
    "bus_create",
    "bus_expand",
    "munge",
    "parallel_to_serial_converter",
    "shifter_unit",
    "frame_len_checker",
    "gbe_mux",
    "pkt_buf",
    "spead_pack",
    "spead_unpack",
    "bitfield_snapshot",
    "snapshot",
    "correlation_control_block",
    "gaussian_random_number_generator",
    "pure_tone_gen",
    "tt800_uprng",
    "u2n",
    "white_gaussian_noise",
    "adder_tree",
    "armed_trigger",
    "bit_reverse",
    "c_to_ri",
    "caddsub_dsp48e",
];

// A Reference can omit values stored on the library mask. Only an absent key
// takes its default. In particular an unresolved expression is never a default.
#[derive(Clone, Copy)]
pub(super) struct Mask<'a>(pub(super) &'a Fields<'a>);

impl<'a> Mask<'a> {
    fn read<T>(
        self,
        key: &str,
        default: T,
        decode: impl FnOnce(&'a Fields<'a>, &str) -> Result<T>,
    ) -> Result<T> {
        let Self(fields) = self;
        if fields.0.contains_key(key) {
            decode(fields, key)
        } else {
            Ok(default)
        }
    }

    pub(super) fn nat(self, key: &str, default: u32) -> Result<u32> {
        self.read(key, default, Fields::nat)
    }

    pub(super) fn int(self, key: &str, default: i32) -> Result<i32> {
        self.read(key, default, Fields::int)
    }

    pub(super) fn flag(self, key: &str, default: bool) -> Result<bool> {
        self.read(key, default, Fields::flag)
    }

    pub(super) fn text(self, key: &str, default: &'a str) -> Result<&'a str> {
        self.read(key, default, Fields::get)
    }

    pub(super) fn vector(self, key: &str, default: &[i32]) -> Result<Vec<i32>> {
        self.read(key, default.to_vec(), |p, key| {
            // bitfield_maskcheck also accepts mixed lists without brackets.
            let v = match p.value(key) {
                Err(_) if key.starts_with("io_") || key.starts_with("extra_") => {
                    let raw = p.raw(key)?;
                    p.1.eval(&format!("[{raw}]"))
                        .map_err(|e| anyhow::anyhow!("{key}={raw:?}: {e}"))?
                }
                result => result?,
            };
            elements(v)
                .into_iter()
                .map(|v| {
                    v.integer()?
                        .to_i32()
                        .with_context(|| format!("expected integers for {key}"))
                })
                .collect()
        })
    }
}

fn elements(v: Value) -> Vec<Value> {
    match v {
        Value::Array(xs, _) => xs,
        scalar => vec![scalar],
    }
}

pub(super) fn broadcast(xs: &[i32], n: usize, key: &str) -> Result<Vec<i32>> {
    match xs {
        [v] => Ok(vec![*v; n]),
        _ if xs.len() == n => Ok(xs.to_vec()),
        _ => bail!("expected one or {n} entries in {key}"),
    }
}

const PINS: Flow = Separate("", "");

pub(super) fn resolve(ctx: &StageEmit) -> Option<Result<StageSpec>> {
    Some(match ctx.entry.family {
        "bus_create" => bus_create(ctx),
        "bus_expand" => bus_expand(ctx),
        "munge" => munge(ctx),
        "parallel_to_serial_converter" => parallel_to_serial(ctx),
        "shifter_unit" => shifter_unit(ctx),
        "frame_len_checker" => frame_len(ctx),
        "gbe_mux" => Ok(ctx.stream(
            Separate(" (f0 f1 : Casper.GbeMux.Format)", " f0 f1"),
            String::new(), "f0 f1", None, "",
        )),
        "pkt_buf" => pkt_buf(ctx),
        "spead_pack" | "spead_unpack" => spead(ctx),
        "bitfield_snapshot" | "snapshot" => snapshot(ctx),
        "correlation_control_block" => Ok(ctx.stream(
            Separate(
                " (seeds : CasperLean.CorrelationControlBlock.Noise.Seeds) (w : CasperLean.CorrelationControlBlock.Mixer.Lane → Nat) (fallback : CasperLean.CorrelationControlBlock.Mixer.Mode)",
                " seeds w fallback",
            ),
            String::new(), "seeds w fallback", Some(10), "",
        )),
        "gaussian_random_number_generator" | "armed_trigger" => Ok(ctx.stream(PINS, String::new(), "", None, "")),
        "pure_tone_gen" => pure_tone(ctx),
        "tt800_uprng" => tt800(ctx),
        "u2n" | "white_gaussian_noise" => noise(ctx),
        "adder_tree" => adder_tree(ctx),
        "bit_reverse" => bit_reverse(ctx),
        "c_to_ri" => c_to_ri(ctx),
        "caddsub_dsp48e" => caddsub(ctx),
        _ => return None,
    })
}

// Some specifications take the raw parameters or a legality proof as
// well as the resolved block. Keep the ordinary block and sync arguments.
fn with_spec(
    ctx: &StageEmit,
    flow: Flow,
    config: String,
    args: &str,
    spec_args: &str,
    latency: Option<u64>,
) -> StageSpec {
    let ns = ctx.entry.simulink_ns;
    StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow,
        config,
        block: format!("{ns}.block {args}"),
        spec: format!("{ns}.spec {spec_args}"),
        sync: latency.map(|l| (l, format!("{ns}.sync {args}"))),
    })
}

fn bus_create(ctx: &StageEmit) -> Result<StageSpec> {
    let n = Mask(&ctx.p).nat("inputNum", 2)?;
    ensure!(n > 0, "bus_create requires a positive inputNum");
    // The remaining hypothesis of spec is positivity of each inherited width.
    Ok(with_spec(
        ctx,
        Separate(" (ty : Nat → Casper.HW.Ty)", " ty"),
        String::new(),
        &format!("{n} ty"),
        &format!("{n} ty (by decide)"),
        Some(0),
    ))
}

fn bus_expand(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, Mask(&ctx.p));
    let count = p.nat("outputNum", 2)?;
    let ws = p.vector("outputWidth", &[16])?;
    let bs = p.vector("outputBinaryPt", &[0])?;
    let ks = p.vector("outputArithmeticType", &[0])?;
    let lane = |w: i32, b: i32, k: i32| -> Result<String> {
        ensure!(
            w > 0 && b <= w,
            "invalid bus_expand lane width or binary point"
        );
        let kind = match k {
            0 => "unsigned",
            1 => "signed",
            2 if w == 1 && b == 0 => "boolean",
            9 => "discard",
            _ => bail!("invalid outputArithmeticType={k} for width {w}, binary point {b}"),
        };
        Ok(format!("⟨{w}, {b}, .{kind}⟩"))
    };
    // The saved mask uses only the leading format in equal mode. In
    // arbitrary mode the width vector overrides the stored output count.
    let (lanes, proof) = match p.text("mode", "divisions of equal size")? {
        "divisions of equal size" => {
            let (Some(&w), Some(&b), Some(&k)) = (ws.first(), bs.first(), ks.first()) else {
                bail!("empty bus_expand lane format")
            };
            let l = lane(w, b, k)?;
            ensure!(
                count > 0 && u64::from(count) * w as u64 <= 1 << 53,
                "invalid bus_expand size"
            );
            (
                format!("List.replicate {count} {l}"),
                format!(
                    "(Casper.Fixed.BusExpand.equal_sound [.int {count}] [.int {w}] [.int ({b})] [.int {k}] cfg{i}.lanes rfl).1"
                ),
            )
        }
        "divisions of arbitrary size" => {
            let bs = broadcast(&bs, ws.len(), "outputBinaryPt")?;
            let ks = broadcast(&ks, ws.len(), "outputArithmeticType")?;
            let ls = ws
                .iter()
                .zip(bs)
                .zip(ks)
                .map(|((&w, b), k)| lane(w, b, k))
                .collect::<Result<Vec<_>>>()?;
            (
                list(ls),
                "by unfold Casper.Fixed.BusExpand.Legal; decide +kernel".into(),
            )
        }
        v => bail!("unsupported bus_expand mode={v:?}"),
    };
    let log = p.flag("outputToWorkspace", false)?;
    let stem = p.text("variablePrefix", "out")?;
    ensure!(
        !log || (crate::expr::identifier(stem) && !stem.starts_with('_')),
        "invalid variablePrefix"
    );
    let config =
        ctx.config(
            "Casper.Fixed.BusExpand.Config",
            &format!(
                "⟨{lanes}, ⟨{log}, {}, {}, {}⟩⟩",
                p.flag("outputToModelAsWell", true)?,
                quote(stem),
                p.flag("show_format", false)?
            ),
        ) + &format!("theorem ok{i} : Casper.Fixed.BusExpand.Legal cfg{i}.lanes := {proof}\n");
    Ok(with_spec(
        ctx,
        PINS,
        config,
        &format!("cfg{i}"),
        &format!("cfg{i} ok{i}"),
        Some(0),
    ))
}

fn munge(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, Mask(&ctx.p));
    let d = p.int("divisions", 0)?;
    let sizes = p.vector("div_size", &[1])?;
    let order = p.vector("order", &[0])?;
    let bp = p.int("bin_pt_out", 0)?;
    let arith = match p.text("arith_type_out", "Unsigned")? {
        "Unsigned" => "unsigned",
        "Signed  (2's comp)" | "Signed (2's comp)" | "Signed" => "signed",
        "Floating-point" => "floating",
        v => bail!("unsupported arith_type_out={v:?}"),
    };
    // Source.resolve accepts the library's empty plan. For a live plan
    // zero-width lanes disappear before the split and join limits apply.
    if d > 0 {
        let live = if sizes.len() == 1 {
            d as usize
        } else {
            sizes.iter().filter(|&&w| w > 0).count()
        };
        ensure!(
            (1..=1024).contains(&live) && sizes.iter().all(|w| *w >= 0),
            "invalid munge split"
        );
        let ws = broadcast(&sizes, d as usize, "div_size")?;
        ensure!(
            order.iter().all(|&j| (0..d).contains(&j)),
            "munge order out of range"
        );
        let selected = order.iter().map(|&j| ws[j as usize]).filter(|&w| w > 0);
        ensure!(
            (1..=1024).contains(&selected.clone().count())
                && selected.map(i64::from).sum::<i64>() >= i64::from(bp),
            "invalid munge join or bin_pt_out"
        );
    }
    // For scalar div_size the library proves the layout directly, without
    // reducing a quadratic sequence of list lookups for long permutations.
    let config = if let [w] = sizes.as_slice()
        && d > 0
        && (d != 1 || order.len() != 1)
    {
        format!(
            r#"set_option maxRecDepth 16384 in
def order{i} : List Nat := {order:?}
def params{i} : Casper.Munge.Source.Params := ⟨{d}, [{w}], order{i}.map Int.ofNat, .{arith}, {bp}⟩
def cfg{i} : Casper.Munge.Circuit :=
  ⟨.split ⟨List.replicate {d} {w}, order{i}, order{i}.length, (order{i}.length * {w} : Nat), false⟩, .{arith}, {bp}⟩
theorem ok{i} : Casper.Munge.full params{i} = .ok cfg{i} := by
  have h := Casper.Munge.Source.scalar_productive {d} {w} order{i} .{arith} ({bp})
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact congrArg (Except.map fun plan => (⟨plan, .{arith}, {bp}⟩ : Casper.Munge.Circuit)) h
"#
        )
    } else {
        // Extract the circuit and the proof together. Only evaluate the
        // initializer once, even for a plan with many zero-width lanes.
        format!(
            r#"set_option maxRecDepth 16384 in
def params{i} : Casper.Munge.Source.Params := ⟨{d}, {sizes:?}, {order:?}, .{arith}, {bp}⟩
def checked{i} (r : Except Casper.Munge.Source.Error Casper.Munge.Circuit)
    (h : r.toOption.isSome) : {{ c // r = .ok c }} :=
  match r with
  | .ok c => ⟨c, rfl⟩
  | .error _ => nomatch h
set_option maxHeartbeats 2000000 in
def resolved{i} := checked{i} (Casper.Munge.full params{i}) (by decide +kernel)
def cfg{i} := resolved{i}.val
theorem ok{i} : Casper.Munge.full params{i} = .ok cfg{i} := resolved{i}.property
"#
        )
    };
    Ok(with_spec(
        ctx,
        Separate(" (w : Nat)", " w"),
        config,
        &format!("cfg{i} w"),
        &format!("params{i} cfg{i} ok{i} w"),
        Some(0),
    ))
}

fn parallel_to_serial(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let (pin, w) = (p.nat("pin_width", 128)?, p.nat("sout_width", 16)?);
    ensure!(
        (1..=4096).contains(&pin) && w > 0 && pin % w == 0 && pin / w <= 1023,
        "invalid converter widths"
    );
    let order = match p.text("chunk_order", "MSB-first")? {
        "MSB-first" => "msb",
        "LSB-first" => "lsb",
        v => bail!("unsupported chunk_order={v:?}"),
    };
    let args = format!(".{order} {} {w}", pin / w);
    Ok(with_spec(
        ctx,
        PINS,
        String::new(),
        &args,
        &format!("{args} (by decide)"),
        None,
    ))
}

fn shifter_unit(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let args = format!(
        "{} pinWidth ({})",
        p.nat("data_width", 16)?,
        p.int("pin_offset", 0)?
    );
    Ok(ctx.stream(
        Separate(" (pinWidth : Nat)", " pinWidth"),
        String::new(),
        &args,
        None,
        "",
    ))
}

fn frame_len(ctx: &StageEmit) -> Result<StageSpec> {
    let n = Mask(&ctx.p).nat("frame_len", 644)?;
    ensure!(n > 0, "frame_len must be positive");
    let width = u32::BITS - (n - 1).leading_zeros() + 1;
    Ok(ctx.stream(PINS, String::new(), &format!("{width} {}", n - 1), None, ""))
}

fn pkt_buf(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, Mask(&ctx.p));
    let (d, h) = (p.nat("depth_data_bits", 10)?, p.nat("depth_hdr_bits", 5)?);
    ensure!(d > 0 && h > 0, "invalid pkt_buf FIFO depth");
    let flow = Separate(
        " (payload : {w : Nat // 64 ≤ w}) (header : {w : Nat // 0 < w}) (startup : Casper.PktBuf.Startup)",
        " payload header startup",
    );
    let config = format!(
        "def cfg{i} (payload header : Nat) : Casper.PktBuf.Config := ⟨{d}, {h}, payload, header⟩\n"
    );
    let c = format!("(cfg{i} payload.val header.val)");
    Ok(with_spec(
        ctx,
        flow,
        config,
        &format!("{c} startup"),
        &format!(
            "{c} ⟨show 0 < {d} by decide, show 0 < {h} by decide, payload.property, header.property⟩ startup"
        ),
        None,
    ))
}

// spead_process_header_string accepts unbracketed comma/space lists and
// unsigned hex literals, in addition to ordinary numeric mask expressions.
fn header_ids(p: &Fields, key: &str, default: &[u64]) -> Result<Vec<u64>> {
    if !p.0.contains_key(key) {
        return Ok(default.to_vec());
    }
    let raw = p.raw(key)?;
    let ids = match p.value(key) {
        Ok(v) => elements(v),
        Err(_) => {
            let body = raw
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
                .unwrap_or(raw);
            let literals = body
                .split(|c: char| c == ',' || c.is_whitespace())
                .filter(|s| !s.is_empty())
                .map(|s| {
                    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                        Ok(u64::from_str_radix(hex, 16)
                            .with_context(|| format!("invalid {key}={raw:?}"))?
                            .to_string())
                    } else {
                        Ok(s.to_owned())
                    }
                })
                .collect::<Result<Vec<_>>>()?;
            elements(
                p.1.eval(&format!("[{}]", literals.join(", ")))
                    .map_err(|e| anyhow::anyhow!("{key}={raw:?}: {e}"))?,
            )
        }
    };
    ids.into_iter()
        .map(|v| {
            v.integer()?
                .to_u64()
                .with_context(|| format!("invalid {key}={raw:?}"))
        })
        .collect()
}

fn spead(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, Mask(&ctx.p));
    let (msw, lsw) = (p.nat("spead_msw", 64)?, p.nat("spead_lsw", 40)?);
    let bits = p.nat("max_pkt_len_bits", 10)?;
    let version = p.int("spead_version", 4)?;
    let direct = header_ids(&ctx.p, "header_ids", &[0x1600, 0x1234])?;
    let indirect = header_ids(&ctx.p, "header_ind_ids", &[0x1800])?;
    ensure!(0 < lsw && lsw < msw && msw <= 64, "invalid SPEAD widths");
    let marker = 1_u64 << (msw - lsw - 1);
    ensure!(
        marker > 4 && direct.iter().chain(&indirect).all(|&id| id < marker),
        "SPEAD ID exceeds available bits"
    );
    let count = direct.len() + indirect.len();
    ensure!(count > 0, "SPEAD requires at least one extra header");
    let (config, latency) = if ctx.entry.family == "spead_pack" {
        let bytes = p.nat("bytes_per_word", 8)?;
        ensure!(
            msw == 64 && lsw % 8 == 0 && (0..256).contains(&version) && count + 4 < 65536,
            "unsupported SPEAD pack format"
        );
        ensure!(
            bytes.is_power_of_two() && bytes.ilog2() < lsw,
            "invalid bytes_per_word"
        );
        // Use the generated header constants, including mandatory direct
        // IDs 1–4, and the saved Convert block's Wrap setting.
        (
            format!(
                "def params{i} : Casper.SpeadPack.Parameters := ⟨{bits}, {msw}, {lsw}, {version}, {bytes}, {direct:?}, {indirect:?}⟩\n\
             def cfg{i} := Casper.SpeadPack.resolvedConfig params{i} (Casper.SpeadPack.redraw params{i}) 0 .wrap\n"
            ),
            None,
        )
    } else {
        let combine = p.flag("combine_errors", true)?;
        (ctx.config("Casper.Blocks.SpeadUnpack.Config", &format!(
            "Casper.Blocks.SpeadUnpack.resolvedConfig ⟨{bits}, {msw}, {lsw}, {version}, {direct:?}, {indirect:?}, {combine}⟩"
        )), Some(3))
    };
    Ok(ctx.stream(PINS, config, &format!("cfg{i}"), latency, ""))
}

fn bitfields(p: Mask, group: &str, limit: Option<u32>) -> Result<String> {
    let primary = group == "io";
    let names = p.text(
        &format!("{group}_names"),
        if primary { "[a b]" } else { "[c d]" },
    )?;
    let names: Vec<_> = names
        .split(|c: char| c.is_whitespace() || matches!(c, '[' | ']' | ','))
        .filter(|s| !s.is_empty())
        .collect();
    let widths = p.vector(
        &format!("{group}_widths"),
        if primary { &[16, 1] } else { &[30, 2] },
    )?;
    let bps = p.vector(
        &format!("{group}_bps"),
        if primary { &[14, 0] } else { &[0, 0] },
    )?;
    let types = p.vector(
        &format!("{group}_types"),
        if primary { &[0, 2] } else { &[0, 0] },
    )?;
    // The wrapper only calls checkNamedFields for the extra group when
    // the snapshot value input is active.
    if let Some(limit) = limit {
        let n = names.len();
        ensure!(
            n > 0
                && names
                    .iter()
                    .collect::<std::collections::BTreeSet<_>>()
                    .len()
                    == n,
            "empty or duplicate {group} names"
        );
        let ws = broadcast(&widths, n, &format!("{group}_widths"))?;
        let bs = broadcast(&bps, n, &format!("{group}_bps"))?;
        let ts = broadcast(&types, n, &format!("{group}_types"))?;
        ensure!(
            ws.iter().map(|&w| i64::from(w)).sum::<i64>() <= i64::from(limit),
            "{group} fields exceed {limit} bits"
        );
        for ((w, b), t) in ws.into_iter().zip(bs).zip(ts) {
            ensure!(
                w > 0 && (t == 0 || t == 1 || (t == 2 && w == 1 && b == 0)),
                "invalid {group} field format"
            );
        }
    }
    Ok(format!(
        "⟨[{}], {widths:?}, {bps:?}, {types:?}⟩",
        names.into_iter().map(quote).collect::<Vec<_>>().join(", ")
    ))
}

fn snapshot(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, Mask(&ctx.p));
    let wrapped = ctx.entry.family == "bitfield_snapshot";
    let key = |name: &str| {
        if wrapped {
            format!("snap_{name}")
        } else {
            name.to_owned()
        }
    };
    ensure!(
        p.text(&key("storage"), "bram")? == "bram",
        "only bram snapshots are supported"
    );
    let (n, w) = (p.nat(&key("nsamples"), 12)?, p.nat(&key("data_width"), 32)?);
    ensure!(
        matches!(w, 8 | 16 | 32 | 64 | 128)
            && n > if w == 8 { 2 } else { 1 }
            && n < 31 - (w / 8).ilog2(),
        "invalid snapshot dimensions"
    );
    let value = p.flag(&key("value"), true)?;
    let raw = format!(
        "{{ storage := \"bram\", nsamples := {n}, dataWidth := {w}, dramDimm := {}, dramClock := {}, offset := {}, circap := {}, value := {value}, extArm := {}, extCirc := {}, provideOutputs := {}, useDsp48 := {} }}",
        p.int(&key("dram_dimm"), 2)?,
        p.int(&key("dram_clock"), 250)?,
        p.flag(&key("offset"), true)?,
        p.flag(&key("circap"), true)?,
        p.flag(&key("ext_arm"), false)?,
        p.flag(&key("ext_circ"), false)?,
        p.flag(&key("provide_outputs"), true)?,
        p.flag(&key("use_dsp48"), true)?
    );
    // Both initializePublicMask and BitfieldSnapshot.childRaw force the
    // public outputs off. SnapshotFamily.sync therefore cannot be applied.
    if wrapped {
        let primary = bitfields(p, "io", Some(w))?;
        let extra = bitfields(p, "extra", value.then_some(32))?;
        let config = ctx.config("Casper.Blocks.BitfieldSnapshot.CircuitConfig", &format!(
            "{{ raw := {{ snapshot := {raw}, delay := {}, primary := {primary}, extra := {extra}, showFormat := {} }} }}",
            p.int("snap_delay", 2)?, p.flag("show_format", true)?
        ));
        let flow = Separate(
            " (g : Nat → Casper.Blocks.BitfieldSnapshot.Simulink.Gateways)",
            " g",
        );
        Ok(ctx.stream(flow, config, &format!("cfg{i} g"), None, ""))
    } else {
        let config = ctx.config(
            "Casper.Blocks.SnapshotFamily.CircuitConfig",
            &format!("{{ raw := Casper.Blocks.SnapshotFamily.initializePublicMask {raw} }}"),
        );
        let flow = Separate(
            " (ty : Casper.HW.Ty) (g : Nat → Casper.Blocks.SnapshotFamily.Simulink.Gateways)",
            " ty g",
        );
        Ok(ctx.stream(flow, config, &format!("cfg{i} ty g"), None, ""))
    }
}

fn pure_tone(ctx: &StageEmit) -> Result<StageSpec> {
    let expr = |key: &str, default: i32| -> Result<String> {
        if !ctx.p.0.contains_key(key) {
            return Ok(format!("(.integer {default})"));
        }
        let r = ctx.p.value(key)?.number()?;
        ensure!(
            key == "tone_channel" || !r.is_zero(),
            "{key} must be nonzero"
        );
        Ok(if r.is_integer() {
            format!("(.integer ({}))", r.numer())
        } else {
            format!("(.div (.integer ({})) (.integer {}))", r.numer(), r.denom())
        })
    };
    let args = format!(
        "ty encode env {} {} {}",
        expr("adc_demux_factor", 8)?,
        expr("num_fft_channels", 1024)?,
        expr("tone_channel", 3)?
    );
    let flow = Separate(
        " (ty : Casper.HW.Ty) (encode : ℝ → BitVec ty.w) (env : Nat → ℝ)",
        " ty encode env",
    );
    let nz = "(by norm_num [CasperLean.PureToneGen.Expr.denote])";
    // Only the stage needs this modifier. Its real-valued source is noncomputable.
    Ok(with_spec(
        ctx,
        flow,
        "noncomputable ".into(),
        &args,
        &format!("{args} {nz} {nz}"),
        None,
    ))
}

fn tt800(ctx: &StageEmit) -> Result<StageSpec> {
    let seed = Mask(&ctx.p).nat("seed", 0x12345678)?;
    Ok(ctx.stream(
        PINS,
        String::new(),
        &format!("(BitVec.ofNat 32 {seed})"),
        Some(26),
        "",
    ))
}

fn noise(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, Mask(&ctx.p));
    let white = ctx.entry.family == "white_gaussian_noise";
    let prefix = if white { "u2n_" } else { "" };
    let w = p.nat(&format!("{prefix}log_lut_bitwidth"), 9)?;
    let bp = p.int(&format!("{prefix}log_lut_binpoint"), 7)?;
    ensure!(w > 0, "invalid log LUT width");
    if white {
        let seed = p.nat("seed", 0x32198754)?;
        ensure!(
            seed != 0,
            "white_gaussian_noise requires a nonzero initial seed"
        );
        let config = ctx.config(
            "Casper.WhiteGaussianNoise.Config",
            &format!("⟨BitVec.ofNat 32 {seed}, {w}, {bp}⟩"),
        );
        let flow = Separate(" (images : Casper.U2n.Images)", " images");
        Ok(ctx.stream(flow, config, &format!("cfg{i} images"), Some(36), ""))
    } else {
        // This checkbox affects the mask display only.
        p.flag("hideme", false)?;
        let config = format!(
            "def cfg{i} (ty : Casper.HW.Ty) : Casper.U2n.Config := ⟨ty.w, {w}, {bp}, ty.arith == .signed, ty.bp⟩\n"
        );
        let flow = Separate(
            " (ty : {t : Casper.HW.Ty // 11 ≤ t.w}) (images : Casper.U2n.Images)",
            " ty images",
        );
        Ok(ctx.stream(
            flow,
            config,
            &format!("(cfg{i} ty.val) images"),
            Some(10),
            "",
        ))
    }
}

fn bit_reverse(ctx: &StageEmit) -> Result<StageSpec> {
    let n = u64::from(Mask(&ctx.p).nat("n_bits", 1)?);
    Ok(ctx.stream(
        Packed(n, Output::Packed(n)),
        String::new(),
        &n.to_string(),
        Some(0),
        "",
    ))
}

fn c_to_ri(ctx: &StageEmit) -> Result<StageSpec> {
    let p = Mask(&ctx.p);
    let (n, bp) = (u64::from(p.nat("n_bits", 8)?), p.int("bin_pt", 7)?);
    Ok(ctx.stream(
        Packed(2 * n, Output::Split(n, bp)),
        String::new(),
        &format!("{n} ({bp})"),
        Some(0),
        "",
    ))
}

fn caddsub(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, Mask(&ctx.p));
    let mode = p.text("mode", "Addition")?;
    ensure!(
        matches!(mode, "Addition" | "Subtraction"),
        "invalid mode={mode:?}"
    );
    let (a, ba) = (p.nat("n_bits_a", 18)?, p.nat("bin_pt_a", 17)?);
    let (b, bb) = (p.nat("n_bits_b", 8)?, p.nat("bin_pt_b", 7)?);
    let (c, bc) = (p.int("n_bits_c", 19)?, p.int("bin_pt_c", 17)?);
    let latency = p.nat("cast_latency", 0)?;
    let full = p.flag("full_precision", true)?;
    ensure!(
        a > 0 && b > 0 && ba <= a && bb <= b,
        "invalid caddsub input format"
    );
    if full {
        ensure!(
            u64::from((a - ba).max(b - bb)) + u64::from(ba.max(bb)) < 24,
            "caddsub full output exceeds 24 bits"
        );
    } else {
        ensure!(
            (1..=24).contains(&c) && (0..=c).contains(&bc),
            "invalid caddsub output format"
        );
    }
    let rounding = match p.text("quantization", "Truncate")? {
        "Truncate" => "truncate",
        "Round  (unbiased: +/- Inf)" => "roundInf",
        "Round  (unbiased: Even Values)" => "roundEven",
        v => bail!("unsupported quantization={v:?}"),
    };
    let overflow = match p.text("overflow", "Wrap")? {
        "Wrap" => "wrap",
        "Saturate" => "saturate",
        "Flag as error" => "flagError",
        v => bail!("unsupported overflow={v:?}"),
    };
    let full = if full { "on" } else { "off" };
    let config = format!(
        "def params{i} : Casper.CaddsubDsp48e.Params := ⟨\"{mode}\", {a}, {ba}, {b}, {bb}, \"{full}\", {c}, {bc}, .{rounding}, .{overflow}, {latency}⟩\n\
         def cfg{i} := Casper.CaddsubDsp48e.resolvedValues params{i}\n"
    );
    Ok(with_spec(
        ctx,
        PINS,
        config,
        &format!("cfg{i}"),
        &format!("params{i} cfg{i} rfl"),
        Some(2 + u64::from(latency)),
    ))
}

fn adder_tree(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p, ns) = (ctx.i, Mask(&ctx.p), ctx.entry.simulink_ns);
    let (n, latency) = (p.nat("n_inputs", 2)?, p.nat("csp_latency", 1)?);
    ensure!(n > 0, "adder_tree needs at least one input");
    let first = p.flag("first_stage_hdl", true)?;
    let imp = p.text("adder_imp", "Fabric")?;
    ensure!(
        matches!(imp, "Fabric" | "Behavioral" | "DSP48" | "on"),
        "unsupported adder_imp={imp:?}"
    );
    let enabled = p.flag("dvalid_en", false)?;
    let float = p.flag("floating_point", false)?;
    let format = match p.text("float_type", "single")? {
        "single" | "1" => 1,
        "custom" | "2" => 2,
        v => bail!("unsupported float_type={v:?}"),
    };
    let (e, f) = (p.nat("exp_width", 0)?, p.nat("frac_width", 0)?);
    let config = ctx.config(
        "Casper.Blocks.AdderTreeFamily.SourceConfig",
        &format!("⟨{n}, {latency}, {first}, \"{imp}\", {enabled}, {float}, {format}, {e}, {f}⟩"),
    );
    if !float {
        return Ok(fixed_tree(ctx, config, enabled));
    }
    let w = if format == 2 {
        ensure!(
            (1..=i32::MAX as u32).contains(&e) && (1..=i32::MAX as u32).contains(&f),
            "invalid custom adder_tree widths"
        );
        ensure!(
            n == 1 || ((4..=16).contains(&e) && (4..=64).contains(&f) && f + 3 <= 1 << (e - 1)),
            "invalid custom floating-point format"
        );
        e + f
    } else {
        32
    };
    let block = format!("{ns}.block cfg{i} {w}");
    if n == 1 {
        // No adders are drawn. The source theorem covers the singleton
        // bypass, outside the 2 ≤ n hypothesis of Simulink.spec.
        let config = config
            + &format!(
                r#"theorem bypass{i} (x : Stream ({ns}.inputs cfg{i} {w})) (t : Nat) :
    (({block}).run x t).data () = (x t).data (.din ⟨0, by decide⟩) ∧
    (({block}).run x t).pulse = (x t).sync := by
  have h := Casper.Blocks.AdderTreeFamily.floating_singleton_passthrough cfg{i} rfl (by decide)
    ({ns}.enabled x) ({ns}.wires x) (fun k => some ⟨.fixed 1 false 0, (x k).sync.toNat⟩)
  simp only [{ns}.block, h.2.2.1 t, h.2.2.2 t]
  constructor
  · change BitVec.ofNat _ ((x t).data (.din ⟨0, by decide⟩)).toNat = _
    simp
    exact BitVec.setWidth_eq _
  · simp
"#
            );
        return Ok(StageSpec::Streaming(StreamStage {
            imports: vec![ctx.entry.lean_module],
            flow: PINS,
            config,
            block,
            spec: format!("bypass{i}"),
            sync: None,
        }));
    }
    let depth = u64::from(u32::BITS - (n - 1).leading_zeros());
    let delay = depth * u64::from(latency);
    let proofs =
        format!("(c := cfg{i}) (w := {w}) rfl (by decide) (by decide) (by decide) (by decide)");
    let sync = (!enabled || delay == 0).then(|| (delay, format!("{ns}.sync {proofs} (by decide)")));
    Ok(StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow: PINS,
        config,
        block,
        spec: format!("{ns}.spec {proofs}"),
        sync,
    }))
}

// The catalog's Simulink.block is exclusively a floating-point evaluator.
// Lift the fixed-point netlists and prove both output pins from their actual
// runner contracts, retaining mixed input types and enabled-cycle history.
fn fixed_tree(ctx: &StageEmit, mut config: String, enabled: bool) -> StageSpec {
    let i = ctx.i;
    let (enable, header) = if enabled {
        (
            "def en (x : Stream (inputs ty)) (k : Nat) := decide (((x k).data (.enable rfl)).toNat % 2 = 1)\n",
            "Bridge.history (fun k => (x k).tv (.enable rfl)) t, ",
        )
    } else {
        ("", "")
    };
    let (run, word, delay) = if enabled {
        (
            "(adderTreeEnabledNetlist n l first imp).run",
            "enabledWord n l (lanes ty) (en ty x)",
            "enabledDelaySpec (ceilLog2 n * l) 0 (en ty x)",
        )
    } else {
        (
            "Netlist.sem 0 (adderTree (adderTreeParams n l first imp))",
            "generalFixedWord n l (lanes ty)",
            "delayed (ceilLog2 n * l) 0",
        )
    };
    // The enabled runner has an extra inport before sync. Discharge the
    // hypotheses for the exact input history sent to the selected runner.
    let (contract, control_proofs, extra) = if enabled {
        (
            "enabled_all_count_run_contract n l first imp positive (lanes ty) flagTy (pulse ty x) (en ty x)",
            "(by intro k hk; simp [syncInput, enHdr, pins, Array.getElem?_append, Bridge.history, show k < t + 1 by omega])\n    \
             (by intro _ _ k hk; simp [pins, Bridge.history, show k < t + 1 by omega, enBit, en, PortFrame.tv])",
            "enHdr, ",
        )
    } else {
        (
            "general_fixed_sem_contract n l first imp positive 0 (lanes ty) flagTy (pulse ty x)",
            "(by intro k hk; simp [pins, Bridge.history, show k < t + 1 by omega])",
            "",
        )
    };
    config.push_str(&format!(r#"namespace FixedTree{i}
open Casper.HW Casper.Blocks Casper.Blocks.AdderTreeFamily
def n := cfg{i}.nInputs.toNat
theorem positive : 0 < n := by unfold n; decide
abbrev l := cfg{i}.latency.toNat
abbrev imp := cfg{i}.adderImp
abbrev first := imp == "on" || cfg{i}.firstStageHdl
def lanes (ty : Nat → Ty) (j : Fin n) := ty j.val
def inputs (ty : Nat → Ty) : Ports :=
  ⟨Casper.Blocks.AdderTreeFamily.Simulink.Pin cfg{i}, fun
    | .din j => lanes ty j
    | .enable _ => flagTy, true⟩
variable (ty : Nat → Ty)
def data (x : Stream (inputs ty)) (j : Fin n) (k : Nat) := ((x k).data (.din j)).toNat
def pulse (x : Stream (inputs ty)) (k : Nat) := (x k).sync.toNat
{enable}def pins (x : Stream (inputs ty)) (t : Nat) : Bridge.Bank :=
  #[{header}Bridge.history (fun k => ⟨flagTy, pulse ty x k⟩) t] ++
  Array.ofFn (fun j : Fin n => Bridge.history (fun k => (x k).tv (.din j)) t)
def run (x : Stream (inputs ty)) (t : Nat) : Bridge.Bank :=
  {run} (pins ty x t) t
def block : SimulinkBlock (inputs ty) (single (treeFixedTy (lanes ty))) :=
  ⟨fun x t => ⟨fun _ => Bridge.unpack _ (Bridge.read (run ty x t) 1 t),
    Bridge.unpack flagTy (Bridge.read (run ty x t) 0 t) == 1⟩⟩
theorem spec (h : ∀ j : Fin n, (ty j.val).arith = .signed → (ty j.val).bool = false ∧ 0 < (ty j.val).w)
    (x : Stream (inputs ty)) (t : Nat) :
    ((block ty).run x t).data () = BitVec.ofNat _ ({word} (data ty x) t).bits ∧
    ((block ty).run x t).pulse = (BitVec.ofNat 1 ({delay} (pulse ty x) t) == 1) := by
  have contract := {contract}
    (data ty x) t (pins ty x t)
    (fun j k _ => ⟨h j, ((x k).data (.din j)).isLt⟩)
    {control_proofs}
    (by intro j k hk; simp [{extra}pins, Array.getElem?_append, Bridge.history,
      show k < t + 1 by omega, data, PortFrame.tv, inputs])
  unfold block run Bridge.read
  simp only [contract.dout t le_rfl, contract.sync_out t le_rfl]
  exact ⟨rfl, rfl⟩
end FixedTree{i}
"#));
    StageSpec::Streaming(StreamStage {
        imports: vec![
            ctx.entry.lean_module,
            "CasperLean.Blocks.AdderTreeContract",
            "CasperLean.Core.NetlistPorts",
        ],
        flow: Separate(" (ty : Nat → Casper.HW.Ty)", " ty"),
        config,
        block: format!("FixedTree{i}.block ty"),
        spec: format!("FixedTree{i}.spec ty"),
        sync: None,
    })
}
