/- Complete source stage-two child and butterfly pipeline startup. -/
import CasperLean.Blocks.FftStageNSyncBramTwoOutput
import CasperLean.Blocks.ButterflyStageTwoDynamicShift
import CasperLean.Blocks.ButterflyStageTwoStaticShift

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsbTwoLatency (p : FftStageNP) : ℕ :=
  butterflyStageTwoLatency (fftStageNButterfly p)+butterflySyncLatency (fftStageNButterfly p)

/-- Actual stage-two rotation and the parent arithmetic have zero fill through
all child, adder, optional mux and converter cycles. -/
theorem fsbTwoData_startup_full (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ)
    (ht : t<fsbTwoLatency p) : (fsbTwoData p q o x y shift rst t).bits=0 := by
  unfold fsbTwoLatency at ht
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · rw [butterflyStageTwoDynamicLatency_sync (fftStageNButterfly p) hg hh] at ht
      have h := butterflyStageTwoDynamicData_startup (fftStageNButterfly p) d.mca d.alignment q o
        (fun s => shift s / 2^(p.FFTStage-1)%2) (fsbDataA p x y rst) (fsbDataB p x y rst) (fsbSync p rst) t ht
      simpa [fsbTwoData,hg,hh,fsbTwoOperandA,fsbTwoOperandB] using h
    · rw [butterflyStageTwoStaticLatency_sync (fftStageNButterfly p) hg hh] at ht
      have h := butterflyStageTwoStaticData_startup (fftStageNButterfly p) d.mca d.alignment q o
        (fsbDataA p x y rst) (fsbDataB p x y rst) (fsbSync p rst) t ht
      simpa [fsbTwoData,hg,hh,fsbTwoOperandA,fsbTwoOperandB] using h
  · rw [butterflyStageTwoGrowthLatency_sync (fftStageNButterfly p) hg] at ht
    have h := butterflyStageTwoGrowthData_startup (fftStageNButterfly p) d.mca d.alignment q o
      (fsbDataA p x y rst) (fsbDataB p x y rst) (fsbSync p rst) t ht
    simpa [fsbTwoData,hg,fsbTwoOperandA,fsbTwoOperandB] using h

/-- Both physical data ports start at zero for the complete proved pipeline fill. -/
theorem fftStageN_sync_bram_two_sem_data_startup_full (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) (hstart : t<fsbTwoLatency p) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsbTableOutputWidth p},0⟩ := by
  rw [fftStageN_sync_bram_two_sem_data p word d q o hq ho fuel T t port ins x y shift rst H
    tyShift hsw hshift hv ht hp]
  simp [fsbTwoOutput,fsbTwoData_startup_full p word d q o x y shift rst t hstart,Casper.field]

/-- Sync's two successive ordinary delays combine without changing its Boolean tag. -/
theorem fftStageN_sync_bram_two_sem_sync_combined (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (fsbTwoLatency p) 0
        (fun s => if fsbSync p rst s then 1 else 0) t⟩ := by
  rw [fftStageN_sync_bram_two_sem_sync p word d q o hq ho fuel T t ins x y rst H ht]
  simp only [butterflyStageTwoSync,delayed_delayed,fsbTwoLatency]
  rw [Nat.add_comm (butterflySyncLatency (fftStageNButterfly p))]

/-- The complete source stage-two sync pipeline starts low. -/
theorem fftStageN_sync_bram_two_sem_sync_startup_full (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (ht : t≤T) (hstart : t<fsbTwoLatency p) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=some ⟨{w:=1,bool:=true},0⟩ := by
  rw [fftStageN_sync_bram_two_sem_sync_combined p word d q o hq ho fuel T t ins x y rst H ht,
    delayed_of_lt 0 _ hstart]

end Casper.Blocks
