/- Source machine arithmetic factored from distributed commutation.
All numeric operations are the already-proved fixed-point operations: pass,
saturating stage-two rotation, stored coefficient words, multiplication,
registered shift selection and actual conversion. No ideal-ring replacement. -/
import CasperLean.Blocks.FftStageNSyncDistFrameMachine
import CasperLean.Blocks.FftStageNSyncValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsdFrameOperandA (p : FftStageNP) (a : ℕ → ℕ) : ℕ → ℕ :=
  if p.FFTStage=1 then a else if p.FFTStage=2 then butterflyStageTwoA (fftStageNButterfly p) a
  else butterflyGeneralTableA (fftStageNButterfly p) (fun s => ⟨{w:=fsdPackedWidth p},a s⟩)

def fsdFrameOperandB (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → ℕ) (marker : ℕ → Bool) : ℕ → ℕ :=
  if p.FFTStage=1 then b else if p.FFTStage=2 then butterflyStageTwoB (fftStageNButterfly p) b marker
  else butterflyGeneralTableB (fftStageNButterfly p) p.FFTStage q o
    (fun s => ⟨{w:=fsdPackedWidth p},b s⟩) marker

/-- The actual numeric butterfly after commutation, on arbitrary packed samples.
The table branch retains its extra internal B component bit and exact ROM startup. -/
def fsdFrameArithmetic (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (a b shift : ℕ → ℕ) (marker : ℕ → Bool) (t port : ℕ) : TV :=
  let A := fsdFrameOperandA p a
  let B := fsdFrameOperandB p q o b marker
  let value := if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o A B t
    else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o A B t
    else butterflyDynamicData (fftStageNButterfly p) q o (fsdShiftBit p shift) A B t
  ⟨{w:=fsnOutputWidth p},Casper.field [fsnOutputWidth p,fsnOutputWidth p] value.bits port⟩

/-- Isolated-sync machine temporal stage, with closed indexed commutation and
all original arithmetic pipelines. The marker precedes the first complete pair. -/
def fsdFrameMachineOutput (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (t0 : ℕ) (x y shift : ℕ → ℕ) (t port : ℕ) : TV :=
  fsdFrameArithmetic p q o (fsdFrameMachineA p t0 x y) (fsdFrameMachineB p t0 x y) shift
    (syncImpulse (fsdFrameStart p t0-1)) t port

/-- The machine reference emits the exact source packed output tag. -/
theorem fsdFrameMachineOutput_ty (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (t0 : ℕ) (x y shift : ℕ → ℕ) (t port : ℕ) :
    (fsdFrameMachineOutput p q o t0 x y shift t port).ty={w:=fsnOutputWidth p} := rfl

/-- Each physical word is fitted by the original final split, independently
of whether any intermediate fixed-point arithmetic overflowed. -/
theorem fsdFrameMachineOutput_fit (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (t0 : ℕ) (x y shift : ℕ → ℕ) (t port : ℕ) (hp : port<2) :
    (fsdFrameMachineOutput p q o t0 x y shift t port).bits<2^(fsnOutputWidth p) := by
  interval_cases port <;> simp only [fsdFrameMachineOutput,fsdFrameArithmetic,Casper.field]
  all_goals exact Nat.mod_lt _ (pow_pos (by omega) _)

/-- Factoring only; every source shift mode and numeric child remains unchanged. -/
theorem fsdFrameArithmetic_eq (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (hd : fftStageNUsesBram p=false) (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) :
    fsnOutput p q o x y shift rst t port=
      fsdFrameArithmetic p q o (fsdDataA p x y rst) (fsdDataB p x y rst) shift (fsdSync p rst) t port := by
  by_cases h1 : p.FFTStage=1
  · simp [fsnOutput,hd,h1,fsdFrameArithmetic,fsdFrameOperandA,fsdFrameOperandB,
      fsdPassOutput,fsdPassData,fsnOutputWidth,fsdTableOutputWidth]
  · by_cases h2 : p.FFTStage=2
    · simp [fsnOutput,hd,h2,fsdFrameArithmetic,fsdFrameOperandA,fsdFrameOperandB,
        fsdTwoOutput,fsdTwoData,fsdTwoOperandA,fsdTwoOperandB,fsnOutputWidth,fsdTableOutputWidth]
    · simp [fsnOutput,hd,h1,h2,fsdFrameArithmetic,fsdFrameOperandA,fsdFrameOperandB,
        fsdTableOutput,fsdTableData,fsdTableOperandA,fsdTableOperandB,
        fsnOutputWidth,fsdTableOutputWidth]
      rfl

/-- Full all-cycle equality, including pre-reset samples and every startup phase. -/
theorem fsdFrameMachineOutput_eq (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (hd : fftStageNUsesBram p=false) (t0 : ℕ) (x y shift : ℕ → ℕ) (t port : ℕ) :
    fsnOutput p q o x y shift (syncImpulse t0) t port=fsdFrameMachineOutput p q o t0 x y shift t port := by
  rw [fsdFrameArithmetic_eq p q o hd,fsdFrameMachineA_eq,fsdFrameMachineB_eq]
  have hs : fsdSync p (syncImpulse t0)=syncImpulse (fsdFrameStart p t0-1) := by
    funext s
    simp only [fsdSync_impulse,syncImpulse,fsdFrameStart,Nat.add_sub_cancel_right]
  rw [hs]
  rfl

/-- Actual generated stage execution equals the machine temporal reference.
Finite input presence, source domain, dynamic-shift timing and tree validity
are inherited from the actual runner theorem; no numeric correctness is assumed. -/
theorem fftStageN_sync_dist_machine_sem_data (p : FftStageNP) (d : FftStageNSyncDomain p)
    (hd : fftStageNUsesBram p=false) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port t0 : ℕ) (ins : Array (Array (Option TV))) (x y shift : ℕ → ℕ)
    (H : FftStageNSyncPrefix p ins T x y (syncImpulse t0)) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid) (ht : t≤T) (hp : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some (fsdFrameMachineOutput p q o t0 x y shift t port) := by
  rw [fftStageN_sync_sem_data p d q o hq ho fuel T t port ins x y shift (syncImpulse t0) H tyShift
    hsw hshift hv ht hp,fsdFrameMachineOutput_eq p q o hd]

end Casper.Blocks
