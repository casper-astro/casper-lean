/- Real stage-two rotation and arithmetic fill, without ideal delay claims. -/
import CasperLean.Blocks.FftStageNSyncDistTwoOutput
import CasperLean.Blocks.ButterflyStageTwoDynamicShift
import CasperLean.Blocks.ButterflyStageTwoStaticShift

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsdTwoLatency (p : FftStageNP) : ℕ :=
  butterflyStageTwoLatency (fftStageNButterfly p)+butterflySyncLatency (fftStageNButterfly p)

/-- Data remains zero during actual stage-two, parent-adder, mux and converter fill. -/
theorem fsdTwoData_startup (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<fsdTwoLatency p) : (fsdTwoData p q o x y shift rst t).bits=0 := by
  unfold fsdTwoLatency at ht
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · rw [butterflyStageTwoDynamicLatency_sync (fftStageNButterfly p) hg hh] at ht
      have h := butterflyStageTwoDynamicData_startup (fftStageNButterfly p) d.mca_pos d.latency_legal q o
        (fsdShiftBit p shift) (fsdDataA p x y rst) (fsdDataB p x y rst) (fsdSync p rst) t ht
      simpa [fsdTwoData,hg,hh,fsdTwoOperandA,fsdTwoOperandB] using h
    · rw [butterflyStageTwoStaticLatency_sync (fftStageNButterfly p) hg hh] at ht
      have h := butterflyStageTwoStaticData_startup (fftStageNButterfly p) d.mca_pos d.latency_legal q o
        (fsdDataA p x y rst) (fsdDataB p x y rst) (fsdSync p rst) t ht
      simpa [fsdTwoData,hg,hh,fsdTwoOperandA,fsdTwoOperandB] using h
  · rw [butterflyStageTwoGrowthLatency_sync (fftStageNButterfly p) hg] at ht
    have h := butterflyStageTwoGrowthData_startup (fftStageNButterfly p) d.mca_pos d.latency_legal q o
      (fsdDataA p x y rst) (fsdDataB p x y rst) (fsdSync p rst) t ht
    simpa [fsdTwoData,hg,fsdTwoOperandA,fsdTwoOperandB] using h

theorem fsdTwoOutput_startup (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ)
    (ht : t<fsdTwoLatency p) : fsdTwoOutput p q o x y shift rst t port=⟨{w:=fsdTableOutputWidth p},0⟩ := by
  simp [fsdTwoOutput,fsdTwoData_startup p d q o x y shift rst t ht,field]

/-- Source-generated finite-prefix startup for both physical stage-two data ports. -/
theorem fftStageN_sync_dist_two_sem_data_startup (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSDStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistTwoPrefix p ins T x y rst)
    (tyShift : Ty) (hsw : 2 ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t ≤ T) (hport : port<2) (hfill : t<fsdTwoLatency p) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=some ⟨{w:=fsdTableOutputWidth p},0⟩ := by
  rw [fftStageN_sync_dist_two_sem_data p d q o hq ho fuel T t port ins x y shift rst H
    tyShift hsw hshift hv ht hport,fsdTwoOutput_startup p d q o x y shift rst t port hfill]

end Casper.Blocks
