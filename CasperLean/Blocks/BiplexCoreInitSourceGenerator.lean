/- Original biplex initializer control flow with explicitly source-generated
stage children. The resolved BRAM numerical callback boundary stays in each
stage execution; original parent errors, masks, ordering and cleanup remain. -/
import CasperLean.Blocks.BiplexCoreInitSourceDomain
import CasperLean.Blocks.BiplexCoreInitStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Literal original parent initializer with only its stage-initializer call
exposed. This preserves every parent guard and the ordered fallible map. -/
def biplexCoreStageSource (p : BiplexCoreP) (stage : ℕ → Except String (Netlist FSN)) :
    Except String (Netlist BiplexNode) := do
  if p.FFTSize=0 ∨ p.nInputs=0 then return Netlist.mk [] [] biplexCoreName
  if p.FFTSize<2 then throw "biplex_core_init: FFTSize must be at least 2"
  if p.hardcodeShifts && p.shiftSchedule.length < p.FFTSize then
    throw "model domain: short hardcoded shift schedule"
  if !((List.range p.FFTSize).all (fun j => biplexCoreMultCode p (j+1) ≤ 2)) then
    throw "model domain: unsupported multiplier specification"
  if !biplexCoreBramTextValid p then
    throw "model domain: non-scalar BRAM latency character comparison"
  let stages ← (List.range p.FFTSize).mapM fun j => do
    let k := j+1
    let child ← stage k
    let prim := Prim.lib "casper_library_ffts/fft_stage_n" (biplexCoreStageMask p k)
      (if p.async then 6 else 5) (if p.async then 5 else 4)
      (fun ins T => child.run ins T)
    pure (BiplexNode.stage k, prim)
  return (biplexCoreRaw p stages).clean

/-- The adapter specializes definitionally to the unchanged original source
initializer. No new guard, fallback or execution semantics is introduced. -/
theorem biplexCoreStageSource_original (p : BiplexCoreP) :
    biplexCoreStageSource p (fun k => fftStageN (biplexCoreStageParams p k))=biplexCore p := rfl

/-- The source parent now invokes the complete resolved source stage initializer
at every reached BRAM stage; distributed children remain the original source. -/
def biplexCoreInitSource (p : BiplexCoreP) (plan : BiplexCoreInitSourcePlan p) :
    Except String (Netlist BiplexNode) := biplexCoreStageSource p (bciSourceStage p plan)

/-- Each actual source callback and selected word produces exactly the stage
child consumed by the proved initialized parent runner. -/
theorem bciSourceStage_success (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (plan : BiplexCoreInitSourcePlan p) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) :
    bciSourceStage p plan k=.ok (bciChild p (bciSourceWords p plan) (bciSourceInits p plan) k) := by
  rw [bciSourceStage_eq_init p plan k hk hN]
  exact bciChild_success p _ _ (biplexCoreInitSource_domain p d plan) q o hq ho k hk hN

private theorem except_mapM {α β : Type} (xs : List α)
    (f : α → Except String β) (g : α → β)
    (h : ∀ x∈xs, f x=.ok (g x)) : xs.mapM f=.ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,List.map_cons,h x (by simp)]
    rw [ih (fun y hy => h y (by simp [hy]))]
    rfl

/-- The actual original ordered initialization creates the exact parent graph
with concrete source-resolved bank payloads, rather than assumed child calls. -/
theorem biplexCoreInitSource_generate (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (plan : BiplexCoreInitSourcePlan p) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    biplexCoreInitSource p plan=
      .ok (biplexCoreInitRaw p (bciSourceWords p plan) (bciSourceInits p plan)) := by
  let children := bciChild p (bciSourceWords p plan) (bciSourceInits p plan)
  have hmap := except_mapM (List.range p.FFTSize)
    (fun j => do
      let k := j+1
      let child ← bciSourceStage p plan k
      let prim := Prim.lib "casper_library_ffts/fft_stage_n" (biplexCoreStageMask p k)
        (if p.async then 6 else 5) (if p.async then 5 else 4)
        (fun ins T => child.run ins T)
      pure (BiplexNode.stage k,prim))
    (fun j => (BiplexNode.stage (j+1),Prim.lib "casper_library_ffts/fft_stage_n"
      (biplexCoreStageMask p (j+1)) (if p.async then 6 else 5) (if p.async then 5 else 4)
      (fun ins T => (children (j+1)).run ins T))) (by
        intro j hj
        have hj' := List.mem_range.mp hj
        simp only [bciSourceStage_success p d plan q o hq ho (j+1) (by omega) (by omega),
          bind,Except.bind,pure,Except.pure]
        rfl)
  have he : ¬(p.FFTSize=0 ∨ p.nInputs=0) := by have := d.inputs_pos; have := d.fft_min; omega
  have hf : ¬p.FFTSize<2 := by have := d.fft_min; omega
  have hshift : (p.hardcodeShifts && p.shiftSchedule.length < p.FFTSize)=false := by
    cases hh : p.hardcodeShifts
    · simp
    · have hs := d.shift_schedule hh
      simp [show ¬p.shiftSchedule.length<p.FFTSize by omega]
  have hmult : (List.range p.FFTSize).all (fun j => biplexCoreMultCode p (j+1)≤2)=true := by
    simp only [List.all_eq_true,decide_eq_true_eq]
    intro j hj
    exact d.multiplier_codes j (List.mem_range.mp hj)
  unfold biplexCoreInitSource biplexCoreStageSource
  simp only [he,↓reduceIte,hf,hshift,hmult,d.bram_text,Bool.not_true,Bool.false_eq_true]
  rw [hmap]
  change (Except.ok (biplexCoreRaw p (biplexCoreBoundStages p children)).clean : Except String (Netlist BiplexNode))=_
  rw [←biplexCoreInitRaw_source p (bciSourceWords p plan) (bciSourceInits p plan) d.synchronous,
    biplexCoreInitRaw_clean p _ _ d.synchronous]

/-- Actual complete optional-stream parent semantics, through source-generated
stage graphs and the original scheduler. Initial words remain unrestricted. -/
theorem biplexCoreInitSource_sem (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (plan : BiplexCoreInitSourcePlan p) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array BcsStream) :
    Netlist.sem fuel (biplexCoreInitSource p plan) ins T=
      #[fsdAt (bciStageOutputs p (bciSourceWords p plan) (bciSourceInits p plan) ins T p.FFTSize) T 3,
        fsdAt (bciStageOutputs p (bciSourceWords p plan) (bciSourceInits p plan) ins T p.FFTSize) T 0,
        fsdAt (bciStageOutputs p (bciSourceWords p plan) (bciSourceInits p plan) ins T p.FFTSize) T 1,
        fsdAt (bciStageOutputs p (bciSourceWords p plan) (bciSourceInits p plan) ins T p.FFTSize) T 2] := by
  rw [biplexCoreInitSource_generate p d plan q o hq ho]
  rw [←biplexCoreInitRaw_clean p (bciSourceWords p plan) (bciSourceInits p plan) d.synchronous]
  exact biplexCoreInitRaw_sem p _ _ (biplexCoreInitSource_domain p d plan) q o hq ho fuel ins T

/-- If the actual accepted source image is zero, that reached stage is exactly
the original initializer. This is a bank-payload fact, not an ideal child law. -/
theorem bciSourceStage_zero (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (plan : BiplexCoreInitSourcePlan p) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (hz : ∀ k (hk : BciSourceIndex p k), ∀ r i,
      (busSpramSourceFinalOutput (plan.stage k hk).final).words r i=0)
    (k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) :
    bciSourceStage p plan k=fftStageN (biplexCoreStageParams p k) := by
  by_cases h : BciSourceIndex p k
  · let sp := biplexCoreStageParams p k
    let e := plan.stage k h
    obtain ⟨word,hd⟩ := d.bram_domain k hk hN h.2.2
    have hctx := fftStageNSyncBramSourceGenerated_resolved_zero sp e hd.distancePositive hd.fanoutPositive (hz k h)
    have dom := fsnInitDomain_bram sp (bciSourceWords p plan k)
      ((biplexCoreInitSource_domain p d plan).stage k hk hN) h.2.2
    have hgen : fftStageN sp=.ok (fsbRaw (fftStageNSyncBramResolved sp)) := by
      cases dom with
      | pass hd => exact fftStageN_sync_bram_pass_generate sp _ hd q o hq ho
      | two hd => exact fftStageN_sync_bram_two_generate sp _ hd q o hq ho
      | table hd => exact fftStageN_sync_bram_table_generate sp _ hd q o hq ho
    simp only [bciSourceStage,h,↓reduceDIte]
    change .ok (fsbRaw (fftStageNSyncBramSourceGenerated sp e)).clean=fftStageN sp
    rw [hctx,fsbRaw_clean,hgen]
  · simp only [bciSourceStage,h,↓reduceDIte]

/-- The complete source-bound parent equals the unchanged original generator
when each real accepted bank image is zero. Concrete zero-callback theorems can
discharge this premise; no Float-to-zero identity is asserted here. -/
theorem biplexCoreInitSource_zero (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (plan : BiplexCoreInitSourcePlan p) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (hz : ∀ k (hk : BciSourceIndex p k), ∀ r i,
      (busSpramSourceFinalOutput (plan.stage k hk).final).words r i=0) :
    biplexCoreInitSource p plan=biplexCore p := by
  let children := bciChild p (bciSourceWords p plan) (bciSourceInits p plan)
  have hshift : (p.hardcodeShifts && p.shiftSchedule.length < p.FFTSize)=false := by
    cases hh : p.hardcodeShifts
    · simp
    · have hs := d.shift_schedule hh
      simp [show ¬p.shiftSchedule.length<p.FFTSize by omega]
  have hmult : (List.range p.FFTSize).all (fun j => biplexCoreMultCode p (j+1)≤2)=true := by
    simp only [List.all_eq_true,decide_eq_true_eq]
    intro j hj
    exact d.multiplier_codes j (List.mem_range.mp hj)
  have hgen := biplexCore_generate_clean p children d.inputs_pos d.fft_min hshift hmult d.bram_text (by
    intro j hj
    rw [←bciSourceStage_zero p d plan q o hq ho hz (j+1) (by omega) (by omega)]
    exact bciSourceStage_success p d plan q o hq ho (j+1) (by omega) (by omega))
  rw [biplexCoreInitSource_generate p d plan q o hq ho,hgen]
  exact congrArg Except.ok (biplexCoreInitRaw_source p (bciSourceWords p plan)
    (bciSourceInits p plan) d.synchronous)

end Casper.Blocks
