/- Construct the source-bound biplex parent directly from numerical callbacks.
Only reached BRAM stages require numeric success, and mask success is required
only through max(36, actual stage component width). No matrix-shape, complete
source-loop-success, selected-width, or child-semantic premise remains. -/
import CasperLean.Blocks.BiplexCoreInitSourceGenerator
import CasperLean.Blocks.BusSinglePortRamPackBoundedMasks

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The explicit unresolved numerical source boundary at each stage. Initial
uint64 columns and final bank interpretation may contain arbitrary words.
Failures outside reached stages or the reachable mask range are unrestricted. -/
structure BiplexCoreInitSourceCallbacks (p : BiplexCoreP) where
  unsigned : ∀ k, Unit → Except String
    (BusSpramResolvedColumns (fftStageNDepth (biplexCoreStageParams p k))
      ((fftStageNBramParams (biplexCoreStageParams p k)).lanes.map Prod.fst).length)
  unsignedSuccess : ∀ k, BciSourceIndex p k → ∃ values, unsigned k ()=.ok values
  mask : ℕ → BusSpramPackMask
  maskSuccess : ∀ k, BciSourceIndex p k → ∀ n,
    n ≤ max 36 (biplexCoreStageParams p k).inputBitWidth → ∃ value, mask k n=.ok value
  resolve : ℕ → BusSpramPackResolve

/-- Successful concrete callbacks construct the entire source execution plan.
The actual source loop proves its own acceptance, shape, rows and width. -/
noncomputable def biplexCoreInitSourcePlanOfCallbacks (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (cb : BiplexCoreInitSourceCallbacks p) :
    BiplexCoreInitSourcePlan p where
  stage := fun k hk => fsbPackedSourceExecutionOfBoundedMasks (biplexCoreStageParams p k)
    (by change 0<p.nInputs; exact d.inputs_pos)
    (by exact biplexCore_stage_width_pos p k hk.1 d.input_width_pos d.cap_pos)
    (by
      obtain ⟨word,hd⟩ := d.bram_domain k hk.1 hk.2.1 hk.2.2
      simpa [fsbZeroBits] using hd.capacity)
    (cb.unsigned k) (cb.unsignedSuccess k hk) (cb.mask k) (cb.maskSuccess k hk) (cb.resolve k)

/-- The plan retains precisely the actual packing translator with these
callbacks, even on arguments outside the established success domain. -/
theorem biplexCoreInitSourcePlanOfCallbacks_translate (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (cb : BiplexCoreInitSourceCallbacks p)
    (k : ℕ) (hk : BciSourceIndex p k) :
    ((biplexCoreInitSourcePlanOfCallbacks p d cb).stage k hk).translate=
      fsbPackedTranslator (biplexCoreStageParams p k) (cb.unsigned k) (cb.mask k) (cb.resolve k) := rfl

/-- A resolved-zero uint64 prefix and zero-preserving final interpretation
prove zero source images for the concrete bounded-callback plan. No Float
zero identity is assumed, and mask values need not equal ideal bit masks. -/
theorem biplexCoreInitSourcePlanOfCallbacks_zero (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (cb : BiplexCoreInitSourceCallbacks p)
    (hz : ∀ k, BciSourceIndex p k → cb.unsigned k ()=.ok (fun _ _=>0))
    (hr : ∀ k, BciSourceIndex p k → ∀ w r b, cb.resolve k w r b 0=0)
    (k : ℕ) (hk : BciSourceIndex p k) :
    ∀ r i, (busSpramSourceFinalOutput
      ((biplexCoreInitSourcePlanOfCallbacks p d cb).stage k hk).final).words r i=0 := by
  let sp := biplexCoreStageParams p k
  let e := (biplexCoreInitSourcePlanOfCallbacks p d cb).stage k hk
  have he := e.success
  rw [biplexCoreInitSourcePlanOfCallbacks_translate] at he
  have hb : 0<((fftStageNBramParams sp).lanes.map Prod.fst).sum := by
    simp only [fftStageNBramParams,List.map_replicate,List.sum_replicate]
    exact Nat.mul_pos (Nat.mul_pos (by omega) e.inputsPositive) e.widthPositive
  exact busSpramPackLayout_zero (fftStageNDepth sp) (fftStageNDepth sp) "Speed"
    ((fftStageNBramParams sp).lanes.map Prod.fst) ((fftStageNBramParams sp).lanes.map Prod.snd)
    hb e.capacity (cb.unsigned k) (hz k hk) (cb.mask k) (cb.resolve k) (hr k hk) e.final he

/-- Complete original-parent equality from concrete numerical zero facts,
with all source control, packing, bank binding and parent execution proved.
The source Float quantization and final Xilinx interpretation are precisely
what the explicit callback zero facts still need to justify. -/
theorem biplexCoreInitSource_callbacks_zero (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (cb : BiplexCoreInitSourceCallbacks p) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (hz : ∀ k, BciSourceIndex p k → cb.unsigned k ()=.ok (fun _ _=>0))
    (hr : ∀ k, BciSourceIndex p k → ∀ w r b, cb.resolve k w r b 0=0) :
    biplexCoreInitSource p (biplexCoreInitSourcePlanOfCallbacks p d cb)=biplexCore p :=
  biplexCoreInitSource_zero p d _ q o hq ho
    (biplexCoreInitSourcePlanOfCallbacks_zero p d cb hz hr)

end Casper.Blocks
