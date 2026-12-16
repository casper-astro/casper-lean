use super::{Flow, Flow::*, StageEmit, StageSpec, StreamStage};
use crate::{expr::Value, params::Fields};
use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigUint;
use num_traits::ToPrimitive;

pub(super) const FAMILIES: &[&str] = &[
    "datatype_conv_cos",
    "datatype_conv_sine",
    "delay_bram",
    "delay_bram_en_plus",
    "delay_bram_prog",
    "delay_bram_prog_dp",
    "delay_complex",
    "delay_slr",
    "delay_srl",
    "delay_tree",
    "delay_wideband_prog",
    "fine_del_sub_blk",
    "finedelay_fstop_prog",
    "finedelay_fstop_prog_cordic",
    "fringe_sub_blk",
    "partial_delay_prog",
    "pipeline",
    "sync_delay",
    "sync_delay_en",
    "sync_delay_prog",
    "window_delay",
    "barrel_switcher",
    "dbl_buffer",
    "reorder",
    "square_transposer",
];

pub(super) fn resolve(ctx: &StageEmit) -> Option<Result<StageSpec>> {
    Some(match ctx.entry.family {
        "datatype_conv_cos" | "datatype_conv_sine" => converter(ctx),
        "delay_bram" => delay_bram(ctx),
        "delay_bram_en_plus" => bram_en_plus(ctx),
        "delay_bram_prog" => bram_prog(ctx),
        "delay_bram_prog_dp" => bram_prog_dp(ctx),
        "delay_complex" => delay_complex(ctx),
        "delay_slr" | "delay_srl" => shift_register(ctx),
        "delay_tree" => delay_tree(ctx),
        "delay_wideband_prog" => wideband(ctx),
        "fine_del_sub_blk" => fine_del(ctx),
        "finedelay_fstop_prog" => fine_lut(ctx),
        "finedelay_fstop_prog_cordic" => fine_cordic(ctx),
        "fringe_sub_blk" => fringe(ctx),
        "partial_delay_prog" => partial_delay(ctx),
        "pipeline" => pipeline(ctx),
        "sync_delay" | "sync_delay_en" | "sync_delay_prog" => sync_delay(ctx),
        "window_delay" => window_delay(ctx),
        "barrel_switcher" => barrel(ctx),
        "dbl_buffer" => dbl_buffer(ctx),
        "reorder" => reorder(ctx),
        "square_transposer" => transpose(ctx),
        _ => return None,
    })
}

// The saved masks sometimes describe an empty library template. Use the
// populated initializer fallback for missing dimensions in those cases.
// Never substitute a default for a present, unevaluable expression.
trait Mask {
    fn nat_or(&self, key: &str, default: u32) -> Result<u32>;
    fn int_or(&self, key: &str, default: i32) -> Result<i32>;
    fn flag_or(&self, key: &str, default: bool) -> Result<bool>;
}

impl Mask for Fields<'_> {
    fn nat_or(&self, key: &str, default: u32) -> Result<u32> {
        self.0.get(key).map_or(Ok(default), |_| self.nat(key))
    }
    fn int_or(&self, key: &str, default: i32) -> Result<i32> {
        self.0.get(key).map_or(Ok(default), |_| self.int(key))
    }
    fn flag_or(&self, key: &str, default: bool) -> Result<bool> {
        self.0.get(key).map_or(Ok(default), |_| self.flag(key))
    }
}

const MULTI: Flow = Separate(" (ty : Casper.HW.Ty)", " ty");
const STANDALONE: Flow = Separate("", "");

fn ceil_log2(n: u32) -> u32 {
    u32::BITS - n.saturating_sub(1).leading_zeros()
}

// Several specs have additional proof obligations or use a different
// argument list from the executable block. Keep proofs off the data path.
fn stream(
    ctx: &StageEmit,
    flow: Flow,
    config: String,
    block: &str,
    spec: &str,
    sync: Option<(u64, String)>,
) -> StageSpec {
    let ns = ctx.entry.simulink_ns;
    StageSpec::Streaming(StreamStage {
        imports: vec![ctx.entry.lean_module],
        flow,
        config,
        block: format!("{ns}.block {block}"),
        spec: format!("{ns}.spec {spec}"),
        sync: sync.map(|(d, args)| (d, format!("{ns}.sync {args}"))),
    })
}

fn pipeline(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let d = if p.0.contains_key("csp_latency") {
        p.nat("csp_latency")?
    } else {
        p.nat_or("latency", 3)?
    };
    Ok(ctx.stream(Pass, String::new(), &format!("{d} ty"), Some(d.into()), ""))
}

fn delay_bram(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, i) = (&ctx.p, ctx.i);
    let d = p.nat_or("DelayLen", 4)?;
    let l = p.nat_or("bram_latency", 2)?;
    let dsp = p.flag_or("use_dsp48", false)?;
    let gated = p.flag_or("async", false)?;
    ensure!(
        l >= 1 && d.saturating_sub(l) >= 2,
        "delay_bram requires bram_latency ≥ 1 and DelayLen ≥ bram_latency + 2"
    );
    let config = ctx.config(
        "Casper.DelayBram.Config",
        &format!("⟨{d}, {l}, {dsp}, {gated}⟩"),
    ) + &ctx.legal("Casper.DelayBram.HasOutput");
    Ok(ctx.stream(
        if gated { MULTI } else { Pass },
        config,
        &format!("ty cfg{i} ok{i}"),
        (!gated).then_some(d.into()),
        " rfl",
    ))
}

fn bram_en_plus(ctx: &StageEmit) -> Result<StageSpec> {
    let d = ctx.p.nat_or("DelayLen", 7)?;
    let l = ctx.p.nat_or("bram_latency", 4)?;
    ensure!(d > 0, "delay_bram_en_plus requires positive DelayLen");
    let args = format!("ty {d} {l}");
    Ok(stream(
        ctx,
        MULTI,
        String::new(),
        &args,
        &format!("{args} (by decide)"),
        None,
    ))
}

fn bram_prog(ctx: &StageEmit) -> Result<StageSpec> {
    let w = ctx.p.nat_or("MaxDelay", 7)?;
    let l = ctx.p.nat_or("bram_latency", 4)?;
    // MaxDelay sets the RAM address width. The command format is inherited.
    let flow = Separate(
        " (ty : Casper.HW.Ty) (w bp : Nat) (signed : Bool) (seed : Casper.DelayBramProg.Seed)",
        " ty w bp signed seed",
    );
    let config = ctx.config("Casper.DelayBramProg.Config", &format!("⟨{w}, {l}⟩"));
    Ok(ctx.stream(
        flow,
        config,
        &format!("ty w bp signed cfg{} seed", ctx.i),
        None,
        "",
    ))
}

fn bram_prog_dp(ctx: &StageEmit) -> Result<StageSpec> {
    let w = ctx.p.nat_or("ram_bits", 10)?;
    let l = ctx.p.nat_or("bram_latency", 2)?;
    let gated = ctx.p.flag_or("async", false)?;
    ensure!(w > 0, "ram_bits=0 leaves delay_bram_prog_dp empty");
    let config = ctx.config(
        "CasperLean.DelayBramProgDp.Config",
        &format!("⟨{w}, {l}, {gated}⟩"),
    );
    let args = format!("cfg{} ty", ctx.i);
    Ok(stream(
        ctx,
        MULTI,
        config,
        &args,
        &format!("{args} (by unfold CasperLean.DelayBramProgDp.RuntimeConfig; decide)"),
        None,
    ))
}

fn shift_register(ctx: &StageEmit) -> Result<StageSpec> {
    let slr = ctx.entry.family == "delay_slr";
    let d = if slr {
        ctx.p.nat_or("DelayLen", 9)?
    } else {
        // delay_srl has an int32 upper bound and a working zero-delay bypass.
        u32::try_from(ctx.p.int_or("DelayLen", 1)?)
            .context("negative DelayLen leaves delay_srl empty")?
    };
    let gated = ctx.p.flag_or("async", false)?;
    let flow = if gated { MULTI } else { Pass };
    let args = format!("ty {gated} {d}");
    if slr {
        ensure!(d > 0, "DelayLen=0 leaves delay_slr empty");
        let args = format!("{args} (by decide)");
        Ok(stream(
            ctx,
            flow,
            String::new(),
            &args,
            &args,
            (!gated).then(|| (d.into(), format!("ty {d} (by decide)"))),
        ))
    } else {
        Ok(stream(
            ctx,
            flow,
            String::new(),
            &args,
            &format!("{args} (by decide)"),
            (!gated).then(|| (d.into(), format!("ty {d}"))),
        ))
    }
}

fn delay_complex(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, i) = (&ctx.p, ctx.i);
    let d = p.nat_or("delay", 6)?;
    let bits = p.nat_or("n_bits", 18)?;
    let bp = p.int_or("bin_pt", 17)?;
    let bram = p.int_or("use_bram", 1)?;
    let l = p.int_or("bram_latency", 3)?;
    let active = bram != 0 && d > 0;
    ensure!(
        !active || (l > 0 && d.saturating_sub(l as u32) >= 2),
        "delay_complex requires positive BRAM latency at least two clocks below delay"
    );
    let latency = if active { l } else { 0 };
    // Rebuild from a fresh cache and empty child slots, as in DelayComplex.fresh.
    // The incoming port names, linkage, hash function and library mode remain parameters.
    let config = format!(
        "section
open Casper.Fixed.DelayComplex
def cfg{i} : Config := ⟨{d}, {bits}, {bp}, {}, {latency}⟩
def args{i} : Args := callback (.num .double {d}) (.num .double {bits})
  (.num .double ({bp})) (.num .double ({bram})) (.num .double ({l}))
def fresh{i} (s : State) : State := {{ s with cache := empty, re := none, im := none }}
theorem ok{i} : resolve args{i} = .draw cfg{i} := rfl
theorem coherent{i} (h : Hash) : Coherent h args{i} cfg{i} none := by
  simp [Coherent, selection]
end
",
        bram != 0
    );
    let flow = Separate(
        " (h : Casper.Fixed.DelayComplex.Hash) (lib : Bool) (s : Casper.Fixed.DelayComplex.State)",
        " h lib s",
    );
    let args = format!("cfg{i} h lib args{i} (fresh{i} s)");
    let proof = format!(
        "{args} ok{i} (by intro hit; contradiction) (fun _ => ⟨coherent{i} h, coherent{i} h⟩)"
    );
    Ok(stream(
        ctx,
        flow,
        config,
        &args,
        &proof,
        Some((d.into(), proof.clone())),
    ))
}

fn delay_tree(ctx: &StageEmit) -> Result<StageSpec> {
    let i = ctx.i;
    let f = ctx.p.nat_or("fanout", 2)?;
    let b = ctx.p.nat_or("bfac", 2)?;
    ensure!(b >= 2 && b <= f, "delay_tree requires 2 ≤ bfac ≤ fanout");
    let mut leaves = 1u64;
    let mut columns = 0u64;
    while leaves < u64::from(f) {
        leaves *= u64::from(b);
        columns += 1;
    }
    // Prove alignment for *public* rows, even when the final column contains
    // terminators. regular_initialize ties the plan to the mask resolver.
    let config = format!(
        "section
open Casper.Blocks.DelayTree.Resolved
def cfg{i} : Casper.Blocks.DelayTree.Shape := ⟨{f}, {b}, {columns}⟩
def inv{i} : Invocation := ⟨false, ⟨{f}, {b}⟩, regularPlan cfg{i}⟩
def tree{i} := (initializeResolved false inv{i}.params empty inv{i}.plan).graph
theorem wf{i} : WellFormed tree{i} := initialize_wellFormed _ _ _ _ empty_wellFormed
theorem paths{i} : 0 < (outputPorts tree{i}).size ∧
    ∀ i, origin tree{i} (outputNode tree{i} i) = some cfg{i}.latency := by
  have h : Casper.Blocks.DelayTree.resolve inv{i}.params = .ok cfg{i} := by rfl
  have draw : tree{i} = regularDrawing cfg{i} true :=
    congrArg Outcome.graph (regular_initialize _ _ h)
  rw [draw]
  have ports := regular_outport_iff cfg{i} true (Casper.Blocks.DelayTree.resolve_valid h)
  constructor
  · obtain ⟨i, _⟩ := (outputPorts_complete_iff _ _ _).mp
      ((ports (embedVertex (.output 0)) 1).mpr ⟨0, by decide, rfl, rfl⟩)
    exact Nat.zero_lt_of_lt i.isLt
  · intro i
    obtain ⟨r, hr, he, _⟩ := (ports _ _).mp (output_entry_mem _ i)
    rw [he]
    exact regular_output_origin _ _ (Casper.Blocks.DelayTree.resolve_valid h) r hr
end
"
    );
    let ns = "Casper.Blocks.DelayTree.Resolved";
    let latency = columns + 1;
    Ok(stream(
        ctx,
        MULTI,
        config,
        &format!("ty true tree{i}"),
        &format!("ty true {ns}.empty {ns}.empty_wellFormed inv{i}"),
        Some((
            latency,
            format!("ty tree{i} wf{i} {latency} paths{i}.1 paths{i}.2"),
        )),
    )
    .with_import("CasperLean.Blocks.DelayTreeResolvedCorrespondence")
    .with_import("CasperLean.Blocks.DelayTreeResolvedInterface"))
}

fn wideband(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, i) = (&ctx.p, ctx.i);
    let max = p.nat_or("max_delay", 1024)?;
    let n = p.nat_or("n_inputs_bits", 2)?;
    let l = p.nat_or("bram_latency", 2)?;
    let gated = p.flag_or("async", false)?;
    let single = if p.0.contains_key("bram_type") {
        match p.get("bram_type")? {
            "Dual Port" => false,
            "Single Port" => true,
            s => {
                // Saved popup labels need no quotes. Other bare identifiers
                // may refer to a missing variable in the parent workspace.
                if crate::expr::identifier(s) {
                    p.value("bram_type")?;
                }
                bail!("unsupported bram_type={s:?}")
            }
        }
    } else {
        false
    };
    ensure!(max > 0, "max_delay=0 leaves delay_wideband_prog empty");
    let bits = ceil_log2(max).saturating_sub(n);
    ensure!(
        bits > 0 && l > 0,
        "delay_wideband_prog requires max_delay > 2^n_inputs_bits and positive bram_latency"
    );
    ensure!(
        !single || (!gated && u64::from(l) + 1 < (1u64 << bits)),
        "single-port wideband delay requires async off and RAM depth > bram_latency + 1"
    );
    let timing_note = if single {
        "-- Single Port uses Lean's pre-barrel sync latency L+1. The local MATLAB initializer uses L+2+(L+1)*2^n.\n"
    } else {
        ""
    };
    let config = format!("{timing_note}def cfg{i} : Casper.DelayWidebandProg.RuntimeConfig := ⟨{n}, {bits}, {l}, {single}, {gated}⟩
theorem ok{i} : Casper.DelayWidebandProg.SourceLegal cfg{i} := by
  unfold Casper.DelayWidebandProg.SourceLegal
  decide
");
    // Arbitrary RAM and data seeds are allowed. The theorem requires the two
    // initial sync histories to be low, so carry those facts with the seed.
    let flow = Separate(
        " (ty : Casper.HW.Ty) (seed : { s : Casper.DelayWidebandProg.Seed (BitVec ty.w) // (∀ k, s.control.syncPipe k = false) ∧ (∀ k, s.barrel.syncDelay k = false) })",
        " ty seed",
    );
    let args = format!("cfg{i} ty seed.val");
    Ok(stream(
        ctx,
        flow,
        config,
        &args,
        &format!("{args} ok{i}"),
        Some((
            u64::from(l) + 1 + u64::from(n),
            format!("{args} ok{i} seed.property.1 seed.property.2"),
        )),
    ))
}

fn converter(ctx: &StageEmit) -> Result<StageSpec> {
    let i = ctx.i;
    let t = ctx.p.nat_or("theta_binary_bits", 17)?;
    let fft = ctx.p.nat_or("fft_bits", 18)?;
    ensure!(t > 0 && fft > 0, "converter widths must be positive");
    let (ns, flow) = if ctx.entry.family == "datatype_conv_cos" {
        (
            "Casper.DatatypeConvCos",
            Separate(" (f : Casper.DatatypeConvCos.InputFormat)", " f"),
        )
    } else {
        (
            "Casper.DatatypeConvSine",
            Separate(" (f : Casper.DatatypeConvSine.InputFormat)", " f"),
        )
    };
    // Promote the inherited input and the signed 20/17 constants losslessly.
    let config = format!(
        "def cfg{i} (f : {ns}.InputFormat) : {ns}.Config :=
  let bp := max 17 f.binaryPoint.toNat
  let w := f.width + ((bp : Int) - f.binaryPoint).toNat + (if f.signed then 0 else 1)
  ⟨{t}, {fft}, max {t} (max (bp + 3) w), bp⟩
"
    );
    Ok(ctx.stream(flow, config, &format!("(cfg{i} f) f"), Some(1), ""))
}

fn fine_del(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, i) = (&ctx.p, ctx.i);
    let len = p.nat_or("fft_len", 1024)?;
    let theta = p.nat_or("theta_bits", 12)?;
    let bp = p.int_or("theta_binary_bits", 9)?;
    ensure!(
        len > 0 && theta > 0,
        "fft_len and theta_bits must be positive"
    );
    // The two pi constants depend on vendor quantization.
    let flow = Separate(
        " (f : Casper.Blocks.FineDelSubBlk.InputFormat) (low upper : Nat)",
        " f low upper",
    );
    let config = format!(
        "def cfg{i} (f : Casper.Blocks.FineDelSubBlk.InputFormat) (low upper : Nat) :
    Casper.Blocks.FineDelSubBlk.Config :=
  ⟨Casper.Blocks.FineDelSubBlk.counterBitsForLength {len}, {theta}, {bp},
    f.bits, f.signed, f.binaryBits, low, upper⟩
"
    );
    Ok(ctx.stream(flow, config, &format!("(cfg{i} f low upper)"), None, ""))
}

fn fine_lut(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, i) = (&ctx.p, ctx.i);
    let lanes = p.nat_or("n_input", 2)?;
    let len = p.nat_or("fft_len", 512)?;
    let fft = p.nat_or("fft_bits", 18)?;
    let theta = p.nat_or("theta_bits", 14)?;
    let coeff = p.nat_or("sine_cos_bits", 18)?;
    let cycle = p.nat_or("fft_cycle_bits", 12)?;
    ensure!(
        lanes.is_power_of_two() && len.is_power_of_two() && len > lanes,
        "n_input and fft_len must be powers of two with n_input < fft_len"
    );
    ensure!(
        fft > 0 && theta > 0 && coeff > 0 && cycle > 0,
        "FFT, phase, coefficient and cycle widths must be positive"
    );
    let terminal = len / lanes - 1;
    // Reindex the supplied ROM words at the mask's finite address and data widths.
    let config = format!(
        "section
open Casper.Blocks.FineDelayFstopProg
def cfg{i} (fractionBP rateBP : Int) : Config :=
  ⟨{lanes}, {len}, {fft}, {theta}, {coeff}, {cycle}, fractionBP, rateBP, {terminal}⟩
def table{i} (sin cos : Nat → Nat) (signed : Bool) : Table {theta} {coeff} :=
  ⟨fun k => ⟨sin k.val % modulus {coeff}, Nat.mod_lt _ (modulus_pos _)⟩,
   fun k => ⟨cos k.val % modulus {coeff}, Nat.mod_lt _ (modulus_pos _)⟩, signed⟩
end
"
    );
    let flow = Separate(
        " (fractionBits rateBits : Nat) (fractionBP rateBP : Int) (sin cos : Nat → Nat) (signed : Bool)",
        " fractionBits rateBits fractionBP rateBP sin cos signed",
    );
    let args =
        format!("(cfg{i} fractionBP rateBP) fractionBits rateBits (table{i} sin cos signed)");
    Ok(ctx.stream(flow, config, &args, None, ""))
}

fn fine_cordic(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, i) = (&ctx.p, ctx.i);
    let lanes = p.nat_or("n_input", 2)?;
    let len = p.nat_or("fft_len", 1024)?;
    let fft = p.nat_or("fft_bits", 18)?;
    let theta = p.nat_or("theta_bits", 20)?;
    let bp = p.nat_or("theta_binary_bits", 17)?;
    let stages = p.nat_or("stages", 9)?;
    let cycle = p.nat_or("fft_cycle_bits", 17)?;
    let period = p.nat_or("sync_period", 134217728)?;
    ensure!(
        lanes == 2 && len >= 4 && len.is_power_of_two(),
        "CORDIC requires n_input=2 and a power-of-two fft_len ≥ 4"
    );
    ensure!(
        fft > 0 && theta > 0 && bp > 0 && stages > 0 && cycle > 0,
        "CORDIC widths and stages must be positive"
    );
    let terminal = len / 2 - 1;
    let common_bp = bp.max(17);
    let width = (u64::from(common_bp) + 3).max(u64::from(theta) + u64::from(common_bp - bp));
    // Keep all finite CORDIC coefficients external, with exactly 'stages' rotations.
    let config = format!(
        "def cfg{i} (f : Casper.Blocks.FineDelSubBlk.InputFormat) (low upper : Nat)
    (gain pos neg : Int) (angle : Nat → Int) (pol : Casper.FringeSubBlk.Policies) :
    Casper.Blocks.FineDelayFstopProgCordic.Config :=
  ⟨{lanes}, {len}, {fft}, {cycle}, {period},
   ⟨{theta}, {bp}, BitVec.ofInt {theta} gain, BitVec.ofInt {theta} pos, BitVec.ofInt {theta} neg,
    List.ofFn (fun j : Fin {stages} => BitVec.ofInt {theta} (angle j.val))⟩,
   f, low, upper, {terminal}, {width}, {common_bp}, pol⟩
"
    );
    let flow = Separate(
        " (f : Casper.Blocks.FineDelSubBlk.InputFormat) (low upper : Nat) (gain pos neg : Int) (angle : Nat → Int) (pol : Casper.FringeSubBlk.Policies) (rateBits rateBP : Nat)",
        " f low upper gain pos neg angle pol rateBits rateBP",
    );
    let args = format!("(cfg{i} f low upper gain pos neg angle pol) rateBits rateBP");
    Ok(ctx.stream(flow, config, &args, None, ""))
}

fn fringe(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    let len = p.nat_or("fft_len", 1024)?;
    let theta = p.nat_or("theta_bits", 20)?;
    let bp = p.int_or("theta_binary_bits", 17)?;
    let cycle = p.nat_or("fft_cycle_bits", 17)?;
    let period = p.nat_or("sync_period", 27)?;
    ensure!(
        len >= 2 && len.is_multiple_of(2),
        "fringe_sub_blk requires even fft_len for an integral channel target"
    );
    let channel = ceil_log2(len) - 1;
    let target = len / 2 - 1;
    let pulse = u32::BITS - period.leading_zeros();
    let config = ctx.config(
        "Casper.FringeSubBlk.Config",
        &format!("⟨{channel}, {target}, {theta}, {bp}, {cycle}, {pulse}, {period}⟩"),
    );
    let flow = Separate(
        " (rateBits rateBP : Nat) (pol : Casper.FringeSubBlk.Policies)",
        " rateBits rateBP pol",
    );
    Ok(ctx.stream(
        flow,
        config,
        &format!("cfg{} rateBits rateBP pol", ctx.i),
        None,
        "",
    ))
}

fn partial_delay(ctx: &StageEmit) -> Result<StageSpec> {
    let n = ctx.p.nat_or("n_inputs", 4)?;
    let l = ctx.p.nat_or("mux_latency", 2)?;
    ensure!(n >= 2, "partial_delay_prog requires at least two inputs");
    let config = ctx.config("CasperLean.PartialDelayProg.Config", &format!("⟨{n}, {l}⟩"));
    let args = format!("cfg{} ty", ctx.i);
    Ok(stream(
        ctx,
        MULTI,
        config,
        &args,
        &format!("{args} (by unfold CasperLean.PartialDelayProg.Supported; decide)"),
        Some((l.into(), args.clone())),
    ))
}

fn sync_delay(ctx: &StageEmit) -> Result<StageSpec> {
    let p = &ctx.p;
    if ctx.entry.family == "sync_delay_prog" {
        let w = p.nat_or("MaxDelay", 4)?;
        return Ok(ctx.stream(STANDALONE, String::new(), &w.to_string(), None, ""));
    }
    let d = p.nat_or("DelayLen", 4)?;
    let prog = p.flag_or("prog_delay", false)?;
    let (flow, args, sync) = if ctx.entry.family == "sync_delay_en" {
        (
            STANDALONE,
            format!("⟨.floating, {d}, {prog}⟩"),
            (!prog && d == 0).then(|| (0, ".floating".to_owned())),
        )
    } else {
        let en = p.flag_or("use_enable", false)?;
        let fixed = !en && !prog;
        (
            if fixed { Sync } else { STANDALONE },
            format!("⟨.floating, {d}, {en}, {prog}⟩"),
            (fixed && d <= 1).then(|| (d.into(), format!(".floating {d} (by decide)"))),
        )
    };
    Ok(stream(ctx, flow, String::new(), &args, &args, sync))
}

fn window_delay(ctx: &StageEmit) -> Result<StageSpec> {
    let d = ctx.p.nat_or("delay", 10)?;
    ensure!(d > 0, "window_delay requires delay ≥ 1");
    let lag = d - 1;
    // The XML leaves both predecessor bits unspecified. Keep the general
    // window available even when composing its certified low-start instance.
    if lag <= 2 {
        let (ns, i) = (ctx.entry.simulink_ns, ctx.i);
        let config = format!(
            "def window{i} (riseInit fallInit : Bool) := {ns}.block {lag} riseInit fallInit
theorem windowSpec{i} (riseInit fallInit : Bool) :
    statementOf ({ns}.spec {lag} riseInit fallInit) := {ns}.spec {lag} riseInit fallInit
"
        );
        return Ok(StageSpec::Streaming(StreamStage {
            imports: vec![ctx.entry.lean_module],
            flow: Sync,
            config,
            block: format!("window{i} false false"),
            spec: format!("{ns}.spec {lag} false false"),
            sync: Some((d.into(), format!("{ns}.sync {lag} (by decide)"))),
        }));
    }
    let flow = Separate(" (riseInit fallInit : Bool)", " riseInit fallInit");
    Ok(ctx.stream(
        flow,
        String::new(),
        &format!("{lag} riseInit fallInit"),
        None,
        "",
    ))
}

fn barrel(ctx: &StageEmit) -> Result<StageSpec> {
    let n = ctx.p.nat_or("n_inputs", 1)?;
    let gated = ctx.p.flag_or("async", false)?;
    ensure!(n > 0, "n_inputs=0 leaves barrel_switcher empty");
    let i = ctx.i;
    // A wider selector is legal. Its high bits drive the MSB-relative slices.
    let flow = Separate(" (ty : Casper.HW.Ty) (extraBits : Nat)", " ty extraBits");
    let config = format!(
        "def cfg{i} (extraBits : Nat) : Casper.Blocks.BarrelSwitcher.Config :=
  ⟨{n}, {gated}, {n} + extraBits⟩
theorem ok{i} (extraBits : Nat) : Casper.Blocks.BarrelSwitcher.Legal (cfg{i} extraBits) :=
  ⟨by change 1 ≤ {n}; decide, Nat.le_add_right _ _⟩
"
    );
    let args = format!("(cfg{i} extraBits) ty");
    let proof = format!("{args} (ok{i} extraBits)");
    Ok(stream(
        ctx,
        flow,
        config,
        &args,
        &proof,
        Some((n.into(), proof.clone())),
    ))
}

fn dbl_buffer(ctx: &StageEmit) -> Result<StageSpec> {
    let d = ctx.p.nat_or("depth", 32)?;
    let l = ctx.p.nat_or("csp_latency", 2)?;
    ensure!(
        d > 0 && l > 0,
        "dbl_buffer requires positive depth and csp_latency"
    );
    let config = ctx.config(
        "Casper.DblBuffer.Config",
        &format!("⟨{d}, {l}, by decide, by decide⟩"),
    );
    let args = format!("cfg{} ty", ctx.i);
    Ok(stream(
        ctx,
        MULTI,
        config,
        &args,
        &format!("{args} ⟨{d}, {l}⟩ rfl"),
        Some((u64::from(l) + 2, args.clone())),
    ))
}

fn transpose(ctx: &StageEmit) -> Result<StageSpec> {
    let n = ctx.p.nat_or("n_inputs", 1)?;
    let gated = ctx.p.flag_or("async", false)?;
    ensure!(n > 0, "n_inputs=0 leaves square_transposer empty");
    let args = format!("{n} {gated} ty");
    let sync = if gated {
        None
    } else {
        ensure!(n < u64::BITS, "square_transposer sync latency exceeds u64");
        Some(((1u64 << n) - 1 + u64::from(n), format!("{n} ty")))
    };
    Ok(stream(
        ctx,
        MULTI,
        String::new(),
        &args,
        &format!("{args} (by decide)"),
        sync,
    ))
}

// Compute the same LCM as ReorderFamily.computeOrder in one pass over the
// cycles. This avoids reducing repeated linked-list walks during elaboration.
fn permutation_order(map: &[usize]) -> Result<BigUint> {
    let mut seen = vec![false; map.len()];
    let mut order = BigUint::from(1u32);
    for start in 0..map.len() {
        if seen[start] {
            continue;
        }
        let mut at = start;
        let mut length = 0usize;
        while !seen[at] {
            seen[at] = true;
            length += 1;
            at = map[at];
        }
        ensure!(at == start, "in-place reorder requires a permutation");
        let mut a = order.clone();
        let mut b = BigUint::from(length);
        while b != BigUint::ZERO {
            (a, b) = (b.clone(), a % b);
        }
        order *= length;
        order /= a;
    }
    Ok(order)
}

fn reorder(ctx: &StageEmit) -> Result<StageSpec> {
    let (p, i) = (&ctx.p, ctx.i);
    let map = if p.0.contains_key("map") {
        let values = match p.value("map")? {
            Value::Array(values, _) => values,
            scalar => vec![scalar],
        };
        values
            .iter()
            .map(|v| {
                v.integer()?
                    .to_usize()
                    .context("expected nonnegative reorder map index")
            })
            .collect::<Result<Vec<_>>>()?
    } else {
        vec![0, 7, 1, 3, 2, 5, 6, 4]
    };
    let bits = p.nat_or("n_bits", 0)?;
    let lanes = p.nat_or("n_inputs", 1)?;
    let bram = p.nat_or("bram_latency", 1)?;
    let lookup = p.nat_or("map_latency", 2)?;
    let fan = p.nat_or("fanout_latency", 0)?;
    let double = p.flag_or("double_buffer", false)?;
    let rom = p.flag_or("bram_map", true)?;
    let software = p.flag_or("software_controlled", false)?;
    ensure!(!map.is_empty(), "empty map leaves reorder without ports");
    ensure!(
        map.len().is_power_of_two() && map.iter().all(|&v| v < map.len()),
        "reorder map requires power-of-two length and in-range indices"
    );
    ensure!(lanes > 0, "reorder requires positive n_inputs");
    ensure!(
        !software || (1..=3).contains(&lookup),
        "software_controlled requires map_latency between 1 and 3"
    );
    let buffered = double || software;
    let order = if buffered {
        ensure!(
            map.len() > 1,
            "double-buffered reorder requires a nonzero address width"
        );
        BigUint::from(2u32)
    } else {
        permutation_order(&map)?
    };
    // The expression evaluator bounds vectors at 65536 entries. At this
    // depth the single-port packed layout allows up to 8192/40 columns.
    if !buffered && order != BigUint::from(1u32) {
        ensure!(
            bits.div_ceil(36) <= 8192 / 40,
            "reorder packed memory exceeds layout limits"
        );
    }
    let pre = if buffered {
        0
    } else if order == BigUint::from(2u32) {
        1
    } else {
        2
    };
    let max = i32::MAX as u64;
    ensure!(
        u64::from(lookup) + pre + u64::from(ceil_log2(lanes)) <= max
            && u64::from(bram) + u64::from(fan) + if buffered { 2 } else { 0 } <= max,
        "reorder pipeline delay exceeds int32"
    );
    let double = u8::from(double);
    let config = format!(
        "def raw{i} : Casper.ReorderFamily.RawConfig :=
  ⟨{map:?}, {bits}, {lookup}, {bram}, {fan}, {lanes}, {double}, {software}, {rom}⟩
def cfg{i} : Casper.ReorderFamily.Resolved :=
  Casper.ReorderFamily.resolveEmission (Casper.ReorderFamily.makeRawPlan raw{i} {order})
"
    );
    let flow = Separate(
        " (ty : Casper.HW.Ty) (initial : Nat → Casper.ReorderFamily.LaneData)",
        " ty initial",
    );
    Ok(ctx.stream(flow, config, &format!("cfg{i} ty initial"), None, ""))
}
