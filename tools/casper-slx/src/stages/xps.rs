use super::{Flow, Output, StageEmit, StageSpec, StreamStage};
use crate::{
    expr::Value,
    lean::{list, quote},
    params::Fields,
    slx::BramBus,
};
use anyhow::{Context, Result, bail, ensure};
use num_traits::ToPrimitive;

pub(super) const FAMILIES: &[&str] = &[
    "adc_sim",
    "dcp",
    "ddr4",
    "exception_constraint",
    "forty_gbe",
    "generic_adc",
    "gpio",
    "gpio_bidir",
    "i2c_interface",
    "ip",
    "of_detect_bus",
    "one_gbe",
    "onehundred_gbe",
    "raw_axi_register",
    "red_pitaya_adc",
    "red_pitaya_dac",
    "rfdc",
    "shared_bram",
    "snap_adc",
    "software_register",
    "ten_gbe",
    "vla_dts",
    "xaui",
    "xil_device",
    "xps_adc_conv",
    "xps_adc_of1",
    "xps_red_pitaya",
    "xps_rfsoc",
    "xps_snap",
];

// The physical output is the simulation field, not the processor gateway.
// These are reindexings only. No casts or data conversions are introduced.
pub(super) fn adapter(
    i: usize,
    input: bool,
    output: bool,
    ty: Output,
    latency: Option<u64>,
) -> String {
    let mut code = String::new();
    let mut stage = format!("stage{i}");
    let mut proof = format!("sync{i}");
    let ns = "Casper.SoftwareRegister.Simulink";
    if input {
        let word = ty.ty("").expect("one register field");
        code += &format!(
            "def fieldIn{i} : SimulinkBlock (single {word}) ({ns}.inputs cfg{i}) :=\n  wire (fun _ => ()) (fun i => by change Fin 1 at i; obtain rfl := Subsingleton.elim i (0 : Fin 1); rfl)\ntheorem fieldInSync{i} : SyncContract fieldIn{i} 0 := ⟨rfl, rfl, fun _ => rfl⟩\n"
        );
        stage = format!("(series fieldIn{i} {stage})");
        proof = format!("(series_sync fieldInSync{i} {proof})");
    }
    if output {
        let pins = format!("({ns}.outputs cfg{i})");
        stage = format!("(series {stage} (project {pins} (.inr (0 : Fin 1))))");
        proof =
            format!("(series_sync {proof} (project_sync (p := {pins}) rfl (.inr (0 : Fin 1))))");
    }
    code += &format!("def routed{i} := {stage}\n");
    if let Some(l) = latency {
        code += &format!("theorem routedSync{i} : SyncContract routed{i} {l} := {proof}\n");
    }
    code
}

const SEPARATE: Flow = Flow::Separate("", "");
const SAMPLES: Flow = Flow::Separate(" (w bp : Nat)", " w bp");

// Only an omitted edit inherits its library value. Supplied expressions always
// go through Fields, including bare identifiers and disabled numeric controls.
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

fn flag(p: &Fields, key: &str, default: bool) -> Result<bool> {
    if p.0.contains_key(key) {
        p.flag(key)
    } else {
        Ok(default)
    }
}

fn label<'a>(p: &Fields<'a>, key: &str, default: &'a str) -> Result<&'a str> {
    if p.0.contains_key(key) {
        p.get(key)
    } else {
        Ok(default)
    }
}

fn check_edits(p: &Fields, keys: &[&str]) -> Result<()> {
    for key in keys {
        if p.0.contains_key(*key) {
            p.value(key)?;
        }
    }
    Ok(())
}

fn check_mts(p: &Fields, master: u32) -> Result<()> {
    let enabled = |tile| flag(p, &format!("Tile{tile}_enable"), false);
    let mts = |tile| flag(p, &format!("t{tile}_enable_mts"), false);
    let master_enabled = enabled(master)?;
    let master_mts = mts(master)?;
    for tile in master..master + 4 {
        // Saved MTS settings on disabled followers are inactive.
        if mts(tile)? && (tile == master || enabled(tile)?) {
            ensure!(
                master_enabled && master_mts,
                "Tile {master} must be enabled with MTS on for tile {tile}"
            );
        }
    }
    Ok(())
}

// PlatformBlock has no mask arguments. Its contract quantifies over the
// planner's inputs. Check numeric edits even though they stay in the topology.
fn platform(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    match ctx.entry.family {
        "exception_constraint" => check_edits(p, &["num_clock_cycles"])?,
        "xil_device" => check_edits(p, &["baseaddr", "memsize"])?,
        "xps_snap" | "xps_rfsoc" | "xps_red_pitaya" => {
            check_edits(
                p,
                &["clk_rate", "pl_clk_rate", "sample_period", "use_microblaze"],
            )?;
        }
        "rfdc" => {
            check_mts(p, 224)?;
            check_mts(p, 228)?;
            // Both the old DT_adc0_* and tile-qualified t224_DT_adc0_* masks.
            // Coarse-frequency menu items such as Fs/2 are literal labels.
            for key in p.0.keys() {
                if key == "ADCRTS"
                    || [
                        "_sample_rate",
                        "_clk_out",
                        "_ref_clk",
                        "_sample_per_cycle",
                        "_req_axis_clk",
                        "_nco_freq",
                        "_nco_phase",
                        "_output_power",
                        "_enable",
                        "_enable_pll",
                        "_enable_mts",
                        "_has_adc_clk",
                        "_has_dac_clk",
                    ]
                    .iter()
                    .any(|suffix| key.ends_with(suffix))
                {
                    p.value(key)?;
                }
            }
        }
        _ => {}
    }
    Ok(ctx.platform())
}

fn adc_bus(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, ns) = (&ctx.p, ctx.entry.simulink_ns);
    let streams = nat(p, "nStreams", 8)?;
    let width = nat(p, "bit_width", 8)?;
    ensure!(
        width > 0 && streams >= 2 && streams.is_multiple_of(2),
        "expected positive bit_width and positive even nStreams"
    );
    let pairs = streams / 2;
    // A single pair feeds a one-input Sum (reduction). Multiple pairs
    // feed an elementwise Sum. The input signal dimension is inherited.
    let (layout, supported) = if pairs == 1 {
        ("(.allElements lanes)", "rfl")
    } else {
        ("(.elementwise lanes)", "(by change 2 ≤ _; decide)")
    };
    let (flow, args, latency) = if ctx.entry.family == "adc_sim" {
        (
            Flow::Separate(
                " (w bp lanes : Nat) (fill : Nat → Casper.Blocks.AdcSim.Trace.Payload)",
                " w bp lanes fill",
            ),
            format!("{width} {pairs} w bp {layout} fill"),
            None,
        )
    } else {
        (
            Flow::Separate(" (w bp lanes : Nat)", " w bp lanes"),
            format!("{pairs} w bp {width} {layout}"),
            Some(0),
        )
    };
    Ok(StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow,
        config: String::new(),
        block: format!("{ns}.block {args}"),
        spec: format!("{ns}.spec {args} (by decide) (by decide) {supported}"),
        sync: latency.map(|d| (d, format!("{ns}.sync {args}"))),
    }))
}

fn generic_adc(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, &ctx.p);
    // The library mask overrides generic_adc_init.m's 'in' and 'sync_support'.
    let inputs = nat(p, "in", 1)?;
    let factor = nat(p, "out", 4)?;
    let bits = nat(p, "bits", 8)?;
    let interleaved = flag(p, "interleaved", false)?;
    let sync = flag(p, "sync_support", true)?;
    ensure!(bits > 0, "expected positive ADC bits");
    ensure!(
        !interleaved || (factor >= 2 && factor.is_multiple_of(2)),
        "interleaved ADC requires a positive even out"
    );
    // Saved Gateway In settings are Round (unbiased: +/- Inf), Saturate.
    // The two delay fills are in the scaled domain. Keep the data fills
    // explicit and use the drawing's low initial sync values.
    let mut config = ctx.config(
        "Casper.Blocks.GenericAdc.Config",
        &format!(
            "⟨{inputs}, {factor}, {}, {interleaved}, {}, {sync}, {}, .nearestAway, .saturate⟩",
            bits - 1,
            flag(p, "or_support", false)?,
            flag(p, "dv_support", false)?
        ),
    );
    config += &format!(
        "def fill{i} (first second : Nat → Nat → Casper.Blocks.GenericAdc.Numeric.Fraction) :
    Casper.Blocks.GenericAdc.Fill cfg{i} :=
  ⟨fun j => first j.val, fun j => second j.val, fun _ => false, fun _ => false⟩\n"
    );
    Ok(ctx.stream(
        Flow::Separate(
            " (first second : Nat → Nat → Casper.Blocks.GenericAdc.Numeric.Fraction) (w bp : Nat)",
            " first second w bp",
        ),
        config,
        &format!("cfg{i} (fill{i} first second) w bp"),
        (sync && factor == 1).then_some(2),
        " (by decide) rfl rfl rfl",
    ))
}

fn adc_conv(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, &ctx.p);
    let bits = nat(p, "bit_width", 8)?;
    ensure!(bits > 0, "expected positive bit_width");
    // Only the low slice / destination width is a mask edit. The high
    // slice reads the MSB of the (possibly differently sized) input.
    let config = format!(
        "def cfg{i} (inputPred : Nat) : CasperLean.XpsAdcConv.Config := ⟨inputPred, {}⟩\n",
        bits - 1
    );
    Ok(ctx.stream(
        Flow::Separate(" (inputPred : Nat)", " inputPred"),
        config,
        &format!("(cfg{i} inputPred)"),
        Some(0),
        "",
    ))
}

fn adc_of1(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let config = ctx.config(
        "CasperLean.XpsAdcOf1.Parameters",
        &format!("⟨{}, {}⟩", int(p, "n_adc_bits", 8)?, int(p, "bit_num", 0)?),
    );
    Ok(ctx.stream(
        Flow::Separate(" (w : Nat)", " w"),
        config,
        &format!("cfg{} w", ctx.i),
        Some(0),
        "",
    ))
}

fn red_pitaya(ctx: &StageEmit) -> Result<StageSpec> {
    let adc = ctx.entry.family == "red_pitaya_adc";
    let bits = nat(&ctx.p, "bits", if adc { 14 } else { 10 })?;
    ensure!(
        matches!(bits, 10 | 14),
        "unsupported Red Pitaya bits={bits}"
    );
    if adc {
        Ok(ctx.stream(SEPARATE, String::new(), &format!(".bits{bits}"), None, ""))
    } else {
        Ok(ctx.stream(
            SAMPLES,
            String::new(),
            &format!(".bits{bits} w bp"),
            Some(0),
            "",
        ))
    }
}

fn snap_adc(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p, ns) = (ctx.i, &ctx.p, ctx.entry.simulink_ns);
    let bits = nat(p, "adc_resolution", 8)?;
    ensure!(bits > 0, "expected positive adc_resolution");
    let inputs = int(p, "snap_inputs", 12)?;
    let rate = if p.0.contains_key("sample_rate") {
        p.value("sample_rate")?.number()?.to_string()
    } else {
        "250".to_owned()
    };
    let mut config = ctx.config(
        "Casper.Blocks.SnapAdc.Parameters",
        &format!("⟨.finite {bits}, ({rate}), {inputs}, sourcePath ++ \"/\" ++ node{i}.name⟩"),
    );
    // The specification covers arbitrary lane schedules. The sync theorem
    // is for the identity schedule, so specialize the synchronous stage to it.
    config += &format!(
        "def scheduled{i} (policies : Casper.Blocks.SnapAdc.Policies) (w bp : Nat)
    (schedule : Casper.Blocks.SnapAdc.SamplingSchedule Nat) :=
  {ns}.block cfg{i} policies w bp schedule
theorem scheduledSpec{i} : statementOf ({ns}.spec cfg{i}) := {ns}.spec cfg{i}\n"
    );
    Ok(StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow: Flow::Separate(
            " (policies : Casper.Blocks.SnapAdc.Policies) (w bp : Nat)",
            " policies w bp",
        ),
        config,
        block: format!("scheduled{i} policies w bp (fun _ t => t)"),
        spec: format!("{ns}.spec cfg{i} policies w bp (fun _ t => t)"),
        sync: Some((0, format!("{ns}.sync cfg{i} policies w bp"))),
    }))
}

fn arithmetic(text: &str) -> Result<&'static str> {
    match text {
        "Boolean" => Ok("boolean"),
        "Signed  (2's comp)" | "Signed (2's comp)" | "Signed" => Ok("signed"),
        "Unsigned" => Ok("unsigned"),
        v => bail!("unsupported arith_type={v:?}"),
    }
}

fn gpio(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, i) = (&ctx.p, ctx.i);
    check_edits(
        p,
        &[
            "bit_index",
            "sample_period",
            "reg_clk_phase",
            "reg_iob",
            "io_group_params_forwarded",
            "use_ddr",
            "use_single_ended",
            "use_iodelay",
        ],
    )?;
    // Gateway In samples directly. The saved outbound Convert has latency 1.
    let (direction, latency) = match label(p, "io_dir", "out")? {
        "in" => ("input", 0),
        "out" => ("output", 1),
        v => bail!("unsupported io_dir={v:?}"),
    };
    let arith = arithmetic(label(p, "arith_type", "Boolean")?)?;
    let width = nat(p, "bitwidth", 1)?;
    let point = int(p, "bin_pt", 0)?;
    let (width, point) = if arith == "boolean" {
        (1, 0)
    } else {
        (width, point)
    };
    ensure!(width > 0, "expected positive bitwidth");
    let config = ctx.config(
        "Casper.Blocks.Gpio.Trace.Format",
        &format!("⟨.{arith}, {width}, {point}⟩"),
    );
    // The callback does not set the primitive's rounding and overflow.
    let bind = concat!(
        " (rounding : Casper.Blocks.Gpio.Trace.Rounding)",
        " (overflow : Casper.Blocks.Gpio.Trace.Overflow) (w : Nat) (bp : Int)"
    );
    Ok(ctx.stream(
        Flow::Separate(bind, " rounding overflow w bp"),
        config,
        &format!(".{direction} cfg{i} ⟨rounding, overflow, {latency}⟩ w bp"),
        Some(latency),
        "",
    ))
}

fn gpio_bidir(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, i) = (&ctx.p, ctx.i);
    let width = nat(p, "bitwidth", 4)?;
    ensure!(width > 0, "expected positive bitwidth");
    check_edits(p, &["bit_index"])?;
    // Restrict the initial and external logic levels to the selected pins.
    let config = format!("def initial{i} (tx rx : Nat → Casper.GpioBidir.Logic) (direction : Casper.GpioBidir.Logic) :
    Casper.GpioBidir.Initial {width} := ⟨fun j => tx j.val, direction, fun j => rx j.val⟩\n");
    let bind = concat!(
        " (tx rx : Nat → Casper.GpioBidir.Logic) (direction : Casper.GpioBidir.Logic)",
        " (external : Nat → Nat → Casper.GpioBidir.Logic)"
    );
    Ok(ctx.stream(
        Flow::Separate(bind, " tx rx direction external"),
        config,
        &format!("(initial{i} tx rx direction) (fun t j => external t j.val)"),
        Some(2),
        "",
    ))
}

fn i2c(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, i, ns) = (&ctx.p, ctx.i, ctx.entry.simulink_ns);
    let sda = quote(label(p, "sda_gpio", "lib_path")?);
    let scl = quote(label(p, "scl_gpio", "ip_name")?);
    let config = format!("def cfg{i} (uniqueName : String) (banks : List (String × Nat)) :
    Casper.Blocks.I2cInterface.Config :=
  ⟨sourcePath ++ \"/\" ++ node{i}.name, uniqueName, {sda}, .integer ({}), {scl}, .integer ({}), banks⟩\n",
        int(p, "sda_gpio_index", 0)?, int(p, "scl_gpio_index", 0)?);
    Ok(StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow: Flow::Separate(" (initial : Casper.Blocks.I2cInterface.State)", " initial"),
        config,
        block: format!("{ns}.block initial"),
        spec: format!("fun name banks => {ns}.spec (cfg{i} name banks) initial"),
        sync: None,
    }))
}

fn vla_dts(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let connector = match label(p, "port", "qsfp_a_b_c")? {
        "qsfp_a_b_c" => "qsfp",
        v @ ("firefly0" | "firefly1") => v,
        v => bail!("unsupported VLA port={v:?}"),
    };
    let mux = int(p, "mux_factor_bits", 2)?;
    ensure!(
        mux <= 9,
        "nonintegral VLA frame width for mux_factor_bits={mux}"
    );
    let config = ctx.config("Casper.Blocks.VlaDts.Config", &format!(
        "⟨⟨.{connector}, {}, {mux}⟩, Casper.Blocks.VlaDts.widthNumerator ({mux}) / Casper.Blocks.VlaDts.widthDenominator ({mux})⟩",
        flag(p, "is_master", true)?));
    Ok(ctx.stream(SEPARATE, config, &format!("cfg{}", ctx.i), None, ""))
}

fn xaui(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let demux = match nat(p, "demux", 1)? {
        1 => "one",
        2 => "two",
        n => bail!("unsupported XAUI demux={n}"),
    };
    let port = label(p, "port", "ROACH:0")?;
    let port = if let Some(index) = port.strip_prefix("ROACH:") {
        index.parse::<u32>().context("invalid XAUI port")?
    } else {
        p.nat("port")?
    };
    let pre = nat(p, "pre_emph", 3)?;
    let swing = nat(p, "swing", 800)?;
    ensure!(
        port < 4 && pre < 4 && (400..=800).contains(&swing) && swing.is_multiple_of(100),
        "invalid XAUI port={port}, pre_emph={pre}, swing={swing}"
    );
    let config = ctx.config(
        "CasperLean.Blocks.Xaui.Config",
        &format!(
            "⟨.{demux}, {port}, {}, {}, {pre}, {}⟩",
            flag(p, "open_phy", true)?,
            flag(p, "show_param", false)?,
            (swing - 400) / 100
        ),
    );
    Ok(ctx.stream(
        Flow::Separate(
            " (runner : CasperLean.Blocks.Xaui.Simulink.Runner)",
            " runner",
        ),
        config,
        &format!("runner cfg{}", ctx.i),
        None,
        "",
    ))
}

fn ddr4(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, &ctx.p);
    check_edits(p, &["width", "sample_period"])?;
    // A 64-byte burst consumes three of the 30 MIG column address bits.
    ensure!(
        (1..=27).contains(&nat(p, "user_addr_width", 27)?),
        "DDR4 user_addr_width must be 1..27 bits"
    );
    // The drawing uses fixed-width ports and preserves both edits as text.
    let config = ctx.config(
        "Casper.Blocks.Ddr4.MaskConfig",
        &format!(
            "⟨sourcePath ++ \"/\" ++ node{i}.name, {}, {}⟩",
            quote(label(p, "width", "512")?),
            quote(label(p, "sample_period", "1")?)
        ),
    );
    Ok(ctx.stream(SEPARATE, config, &format!("cfg{i}"), None, ""))
}

fn shared_bram(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p) = (ctx.i, &ctx.p);
    let bus = ctx.bram_bus.map_err(|e| anyhow::anyhow!("{e}"))?;
    let width = nat(p, "data_width", 32)?;
    let bind = match width {
        8 => " (initial : List (Casper.SharedBram.Word .w8))",
        16 => " (initial : List (Casper.SharedBram.Word .w16))",
        32 => " (initial : List (Casper.SharedBram.Word .w32))",
        64 => " (initial : List (Casper.SharedBram.Word .w64))",
        128 => " (initial : List (Casper.SharedBram.Word .w128))",
        _ => bail!("unsupported BRAM data_width={width}"),
    };
    let signed = match arithmetic(label(p, "arith_type", "Unsigned")?)? {
        "unsigned" => false,
        "signed" => true,
        _ => bail!("BRAM requires a signed or unsigned data type"),
    };
    let addr = nat(p, "addr_width", 10)?;
    let point = int(p, "data_bin_pt", 0)?;
    let prim = flag(p, "reg_prim_output", false)?;
    let core = flag(p, "reg_core_output", false)?;
    let optimization = match label(p, "optimization", "Minimum_Area")? {
        "Minimum_Area" => "minimumArea",
        "Low_Power" => "lowPower",
        v => bail!("unsupported BRAM optimization={v:?}"),
    };
    let rate = if p.0.contains_key("sample_rate") {
        let r = p.value("sample_rate")?.number()?;
        match r.to_string().as_str() {
            "-1" => ".inherited".to_owned(),
            "0" => ".continuous".to_owned(),
            _ => format!(".discrete ({}) {}", r.numer(), r.denom()),
        }
    } else {
        ".discrete 1 1".to_owned()
    };
    // Validate the initialization expression, but keep resolved exact words
    // as an argument. The callback's float-to-word conversion is external.
    check_edits(p, &["init_vals"])?;
    let bus_lean = bus.lean();
    let latency = match bus {
        BramBus::Axi => 1,
        BramBus::Wishbone | BramBus::Standalone => 1 + u64::from(prim) + u64::from(core),
    };
    let config = ctx.config(
        "Casper.SharedBram.ResolvedConfig",
        &format!(
            "⟨⟨{bus_lean}, .w{width}, {signed}, {addr}, {point}, {prim}, {core}, .{optimization}, {rate}⟩, {addr}, rfl⟩"
        ),
    );
    Ok(ctx.stream(
        Flow::Separate(bind, " initial"),
        config,
        &format!("cfg{i} initial"),
        Some(latency),
        "",
    ))
}

// bitfield_maskcheck broadcasts each scalar independently over the saved
// names, in MSB-to-LSB order. A vector must match the number of fields.
fn register_vector(p: &Fields, key: &str, default: i32, count: usize) -> Result<Vec<i32>> {
    if !p.0.contains_key(key) {
        return Ok(vec![default; count]);
    }
    // The MATLAB fallback also accepts unbracketed, comma- or space-separated
    // edits. Try the scalar expression first so "a + b" stays a single value.
    let value = p.value(key).or_else(|err| {
        let raw = p.raw(key)?;
        if raw.starts_with('[') || !raw.contains([',', ' ', '\t']) {
            return Err(err);
        }
        p.1.eval(&format!("[{raw}]"))
            .map_err(|e| anyhow::anyhow!("{key}={raw:?}: {e}"))
    })?;
    let values = match value {
        Value::Array(values, _) => values,
        value => vec![value],
    };
    ensure!(
        values.len() == 1 || values.len() == count,
        "wrong number of {key} for {count} fields"
    );
    let mut values = values
        .iter()
        .map(|v| {
            v.integer()?
                .to_i32()
                .with_context(|| format!("expected integer in {key}"))
        })
        .collect::<Result<Vec<_>>>()?;
    values.resize(count, values[0]);
    Ok(values)
}

pub(super) fn register_fields(p: &Fields, raw: bool) -> Result<(String, Vec<Output>)> {
    let names: Vec<_> = label(p, "names", "reg")?
        .split(|c: char| c.is_whitespace() || matches!(c, '[' | ']' | ','))
        .filter(|name| !name.is_empty())
        .collect();
    let count = names.len();
    ensure!(
        (1..=32).contains(&count),
        "invalid register field count {count}"
    );
    let widths = register_vector(p, "bitwidths", 32, count)?;
    let points = register_vector(p, "bin_pts", 0, count)?;
    let types = register_vector(p, "arith_types", 0, count)?;
    let mut fields = Vec::with_capacity(count);
    let mut total = 0;
    let mut formats = Vec::new();
    for (j, name) in names.iter().enumerate() {
        let (w, bp) = (widths[j], points[j]);
        ensure!((1..=32).contains(&w), "invalid register width {w}");
        total += w;
        ensure!(total <= 32, "register fields exceed 32 bits");
        let w = w as u32;
        let arith = match types[j] {
            0 => "unsigned",
            1 => "signed",
            2 if w == 1 && (raw || bp == 0) => "boolean",
            n => bail!("unsupported register arithmetic {n} for width {w}, binary point {bp}"),
        };
        formats.push(match arith {
            "unsigned" if bp == 0 => Output::Packed(u64::from(w)),
            "boolean" => Output::Flag,
            _ => Output::Fixed(w, bp, arith == "signed"),
        });
        fields.push(format!("⟨{}, {w}, {bp}, .{arith}⟩", quote(name)));
    }
    Ok((list(fields), formats))
}

fn register(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p, ns) = (ctx.i, &ctx.p, ctx.entry.simulink_ns);
    let raw = ctx.entry.family == "raw_axi_register";
    let (fields, formats) = register_fields(p, raw)?;
    // Legacy object masks in golden_snap2 expose only swreg_init's display
    // string to the XML reader. Its "input" means From Processor.
    let default_dir = if !raw
        && p.0
            .get("AttributesFormatString")
            .is_some_and(|s| s.starts_with("1input:"))
    {
        "From Processor"
    } else {
        "To Processor"
    };
    let dir = match label(p, "io_dir", default_dir)? {
        "To Processor" => "toProcessor",
        "From Processor" => "fromProcessor",
        v => bail!("unsupported io_dir={v:?}"),
    };
    let to_cpu = dir == "toProcessor";
    let delay = nat(p, "io_delay", 0)?;
    let sim = flag(p, "sim_port", true)?;
    let show = flag(p, "show_format", true)?;
    check_edits(p, &["sample_period", "init_val"])?;
    let latency = u64::from(delay) + u64::from(to_cpu);
    if raw {
        // The saved cast_gw Convert has one cycle of latency. The imported
        // spec is a conjunction for the two opposite gateway directions.
        let config = format!(
            "def fields{i} : List Casper.Blocks.RawAxiRegister.Format := {fields}
def cfg{i} : Casper.Blocks.RawAxiRegister.ToState := ⟨{delay}, 1, {sim}⟩\n"
        );
        let args = format!("fields{i} cfg{i}");
        let side = if to_cpu { 1 } else { 2 };
        return Ok(StageSpec::Streaming(StreamStage {
            imports: vec![ctx.entry.lean_module],
            flow: SEPARATE,
            config,
            block: format!("{ns}.block {args} .{dir}"),
            spec: format!("({ns}.spec {args}).{side}"),
            sync: Some((latency, format!("{ns}.sync {args} .{dir}"))),
        }));
    }
    let config = ctx.config(
        "Casper.SoftwareRegister.Config",
        &format!(
            "⟨{fields}, .{dir}, {delay}, {sim}, {show}, {}, {}⟩",
            quote(label(p, "sample_period", "1")?),
            // The software mask stores the expression itself as backend metadata.
            quote(label(p, "init_val", "dec2hex(0)")?)
        ),
    );
    let flow = if let &[ty] = formats.as_slice() {
        Flow::Register {
            input: to_cpu || sim,
            output: !to_cpu || sim,
            ty,
        }
    } else {
        SEPARATE
    };
    Ok(ctx.stream(
        flow,
        config,
        &format!("cfg{i}"),
        (to_cpu || sim).then_some(latency),
        " (by decide) (by decide)",
    ))
}

// IP addresses and MACs routinely exceed i32 and u32 respectively.
fn one_gbe(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let mut edits = Vec::new();
    for (key, field) in [
        ("local_en", "localEn"),
        ("dis_cpu_rx", "disCpuRx"),
        ("dis_cpu_tx", "disCpuTx"),
        ("cpu_promiscuous", "cpuPromiscuous"),
        ("local_mac", "localMac"),
        ("local_ip", "localIp"),
        ("local_port", "localPort"),
        ("local_gateway", "localGateway"),
    ] {
        if p.0.contains_key(key) {
            let value = match key {
                "local_mac" | "local_ip" | "local_port" | "local_gateway" => {
                    p.value(key)?.integer()?.to_string()
                }
                _ => p.flag(key)?.to_string(),
            };
            edits.push(format!("{field} := {value}"));
        }
    }
    let default = "Casper.OneGbe.defaultConfig";
    let value = if edits.is_empty() {
        default.into()
    } else {
        format!("{{ {default} with {} }}", edits.join(", "))
    };
    Ok(ctx.stream(
        SEPARATE,
        ctx.config("Casper.OneGbe.Config", &value),
        &format!("cfg{}", ctx.i),
        None,
        "",
    ))
}

// TenGbe.RawConfig uses mask names. FortyGbe.RawConfig renames them.
// Their Lean structure defaults already reproduce the two library masks.
const COUNTERS: [(&str, &str); 11] = [
    ("txctr", "txPacket"),
    ("txerrctr", "txError"),
    ("txofctr", "txOverflow"),
    ("txfullctr", "txFull"),
    ("txvldctr", "txValid"),
    ("rxctr", "rxPacket"),
    ("rxerrctr", "rxError"),
    ("rxofctr", "rxOverflow"),
    ("rxbadctr", "rxBad"),
    ("rxvldctr", "rxValid"),
    ("rxeofctr", "rxEof"),
];

fn snapshot_length(ctx: &StageEmit, key: &str) -> Result<String> {
    let p = &ctx.p;
    let family = ctx.entry.family;
    let length = if !p.0.contains_key(key) {
        if family == "forty_gbe" { 1024 } else { 0 }
    } else if p.get(key)? == "0 - no snap" {
        0
    } else {
        p.nat(key)?
    };
    if length == 0 {
        return Ok(if family == "onehundred_gbe" {
            ".disabled"
        } else {
            ".off"
        }
        .into());
    }
    ensure!(
        (256..=16384).contains(&length) && length.is_power_of_two(),
        "unsupported {key}={length}"
    );
    let prefix = match family {
        "ten_gbe" => "depth",
        "forty_gbe" => "s",
        _ => "samples",
    };
    Ok(format!(".{prefix}{length}"))
}

// These controls are retained as text in the 10 GbE model, resolved integers
// in 40 GbE, and external to the 100 GbE simulation. Always check expressions.
fn gbe_controls(ctx: &StageEmit) -> Result<Vec<String>> {
    let p = &ctx.p;
    let ten = ctx.entry.family == "ten_gbe";
    let mut edits = Vec::new();
    for (key, field) in [
        ("flavour", "flavour"),
        ("slot", "slot"),
        ("port_r1", "portR1"),
        ("port_r2_cx4", "portR2Cx4"),
        ("port_r2_sfpp", "portR2Sfpp"),
        ("rx_dist_ram", "rxDistRam"),
        ("large_frames", "largeFrames"),
        ("show_param", "showParam"),
        ("pre_emph_r2", "preEmphR2"),
        ("pre_emph", "preEmph"),
        ("post_emph_r2", "postEmphR2"),
        ("rxeqmix_r2", "rxEqMixR2"),
        ("swing_r2", "swingR2"),
        ("swing", "swing"),
        ("fab_en", "fabEnable"),
        ("fab_mac", "fabMac"),
        ("fab_ip", "fabIp"),
        ("fab_udp", "fabUdp"),
        ("fab_gate", "fabGateway"),
        ("cpu_rx_en", "cpuRxEnable"),
        ("cpu_tx_en", "cpuTxEnable"),
        ("ttl", "ttl"),
        ("promisc_mode", "promiscMode"),
    ] {
        if !p.0.contains_key(key) {
            continue;
        }
        let value = match key {
            "flavour" => {
                let v = p.get(key)?;
                ensure!(matches!(v, "sfp+" | "cx4"), "unsupported flavour={v:?}");
                quote(v)
            }
            "rx_dist_ram" | "large_frames" | "show_param" | "fab_en" | "cpu_rx_en"
            | "cpu_tx_en" | "promisc_mode" => p.flag(key)?.to_string(),
            "pre_emph_r2" | "post_emph_r2" => {
                p.value(key)?.number()?;
                quote(p.get(key)?)
            }
            "slot" | "port_r1" | "port_r2_cx4" | "port_r2_sfpp" => {
                p.value(key)?.integer()?.to_string()
            }
            _ => {
                let n = p.value(key)?.integer()?;
                if ten {
                    quote(p.raw(key)?)
                } else {
                    n.to_string()
                }
            }
        };
        edits.push(format!("{} := {value}", if ten { key } else { field }));
    }
    Ok(edits)
}

fn gbe(ctx: &StageEmit) -> Result<StageSpec> {
    let (i, p, ns) = (ctx.i, &ctx.p, ctx.entry.simulink_ns);
    let ten = ctx.entry.family == "ten_gbe";
    let forty = ctx.entry.family == "forty_gbe";
    let mut edits = gbe_controls(ctx)?;
    let width = nat(p, "debug_ctr_width", 16)?;
    let tx_len = int(p, "txerrctr_len", 100)?;
    let rx_len = int(p, "rxerrctr_len", 100)?;
    let tx_snap = snapshot_length(ctx, "txsnaplen")?;
    let rx_snap = snapshot_length(ctx, "rxsnaplen")?;
    let enable = !ten && flag(p, "debug_en_all", forty)?;
    let disable = !ten && flag(p, "debug_dis_all", false)?;
    ensure!(width > 0, "debug_ctr_width must be positive");
    let mut cases = Vec::new();
    for (key, field) in COUNTERS {
        let selected = flag(p, key, false)?;
        if (selected || enable) && !disable {
            ensure!(width <= 32, "active {key} exceeds 32 register bits");
            ensure!(
                key != "txerrctr" || tx_len > 0,
                "active txerrctr requires positive txerrctr_len"
            );
            ensure!(
                key != "rxerrctr" || rx_len > 0,
                "active rxerrctr requires positive rxerrctr_len"
            );
        }
        if ten || forty {
            edits.push(format!("{} := {selected}", if ten { key } else { field }));
        } else {
            cases.push(format!("| .{key} => {selected}"));
        }
    }
    if ten {
        edits.push(format!("debug_ctr_width := {width}, txerrctr_len := {tx_len}, rxerrctr_len := {rx_len}, txsnaplen := {tx_snap}, rxsnaplen := {rx_snap}"));
        let mut config = ctx.config(
            "Casper.Blocks.TenGbe.RawConfig",
            &format!("{{\n    {} }}", edits.join(",\n    ")),
        );
        // Use the executable resolver to prove the complete counter domain.
        config += &format!(
            "theorem ok{i} : Casper.Blocks.TenGbe.ResolvedDomain cfg{i} :=
  (Casper.Blocks.TenGbe.configuration_partition cfg{i}).mp rfl\n"
        );
        let args = "castDelay andDelay rx";
        return Ok(StageSpec::Streaming(StreamStage {
            imports: vec![ctx.entry.lean_module],
            flow: Flow::Separate(
                " (castDelay andDelay : Nat) (rx : Nat → Casper.Blocks.TenGbe.RxInput)",
                " castDelay andDelay rx",
            ),
            config,
            block: format!("{ns}.block cfg{i} {args}"),
            spec: format!("{ns}.spec cfg{i} ok{i} {args}"),
            sync: Some((0, format!("{ns}.sync cfg{i} ok{i} {args}"))),
        }));
    }
    let port = nat(p, "port", 0)?;
    let latency = nat(p, "input_pipeline_delay", 0)?;
    let src = flag(p, "rxsrcip", forty)?;
    let dst = flag(p, "rxdstip", forty)?;
    if forty {
        edits.push(format!(
            "port := {port}, pipelineDelay := {latency}, counterWidth := {width},
    debugEnableAll := {enable}, debugDisableAll := {disable},
    txFrameLen := {tx_len}, rxFrameLen := {rx_len}, txSnap := {tx_snap}, rxSnap := {rx_snap},
    rxSourceIp := {src}, rxDestIp := {dst}"
        ));
        let config = ctx.config(
            "Casper.Blocks.FortyGbe.RawConfig",
            &format!("{{\n    {} }}", edits.join(",\n    ")),
        );
        return Ok(ctx.stream(
            Flow::Separate(" (g : Nat → Casper.Blocks.FortyGbe.GatewayInput)", " g"),
            config,
            &format!("cfg{i} g"),
            Some(latency.into()),
            "",
        ));
    }
    let globals = if p.0.contains_key("debug_en_all") || p.0.contains_key("debug_dis_all") {
        format!("some ({enable}, {disable})")
    } else {
        "none".to_owned()
    };
    let individual = cases.join("\n        ");
    let config = ctx.config(
        "Casper.OneHundredGbe.ResolvedConfig",
        &format!(
            "⟨{width}, {latency},\n  ⟨(fun {individual}), {globals}⟩,
  {tx_len}, {rx_len}, {tx_snap}, {rx_snap}, {src}, {dst}⟩"
        ),
    );
    let bind = concat!(
        " (initial : Casper.OneHundredGbe.RegisterState Casper.OneHundredGbe.GatewayInput)",
        " (g : Nat → Casper.OneHundredGbe.GatewayInput)"
    );
    Ok(ctx.stream(
        Flow::Separate(bind, " initial g"),
        config,
        &format!("cfg{i} initial g"),
        Some(latency.into()),
        "",
    ))
}

pub(super) fn resolve(ctx: &StageEmit) -> Option<Result<StageSpec>> {
    Some(match ctx.entry.family {
        "adc_sim" | "of_detect_bus" => adc_bus(ctx),
        "dcp"
        | "exception_constraint"
        | "ip"
        | "rfdc"
        | "xil_device"
        | "xps_red_pitaya"
        | "xps_rfsoc"
        | "xps_snap" => platform(ctx),
        "ddr4" => ddr4(ctx),
        "forty_gbe" | "onehundred_gbe" | "ten_gbe" => gbe(ctx),
        "generic_adc" => generic_adc(ctx),
        "gpio" => gpio(ctx),
        "gpio_bidir" => gpio_bidir(ctx),
        "i2c_interface" => i2c(ctx),
        "one_gbe" => one_gbe(ctx),
        "raw_axi_register" | "software_register" => register(ctx),
        "red_pitaya_adc" | "red_pitaya_dac" => red_pitaya(ctx),
        "shared_bram" => shared_bram(ctx),
        "snap_adc" => snap_adc(ctx),
        "vla_dts" => vla_dts(ctx),
        "xaui" => xaui(ctx),
        "xps_adc_conv" => adc_conv(ctx),
        "xps_adc_of1" => adc_of1(ctx),
        _ => return None,
    })
}
