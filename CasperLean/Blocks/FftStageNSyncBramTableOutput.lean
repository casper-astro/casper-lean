/- Startup and physical-port consequences for the synchronous BRAM table stage. -/
import CasperLean.Blocks.FftStageNSyncBramTableFlags
import CasperLean.Blocks.ButterflyGeneralTableTiming

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Physical outport q is exactly the source-initialized stage sem sample at q-1. -/
theorem fsbTable_out_eq_sem (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTableDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    (fsbRaw (fftStageNSyncBramResolved p)).out inp fuel (port+1) t=
      ((Netlist.sem fuel (fftStageN p) (fsbOutInputs inp t) t)[port]?.bind (·[t]?)).getD none := by
  rw [fsbRaw_out,fftStageN_sync_bram_table_sem p word d q o hq ho]
  simp

section Startup
variable (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTableDomain p word)
  (q : BusConvertQuant) (o : Ovf)
  (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
  (fuel T : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
  (H : FftStageNSyncBramPrefix p ins T x y rst)
include d hq ho H

/-- Growth data starts at zero for the complete actual butterfly startup interval. -/
theorem fsbTable_growth_startup (hg : p.bitgrowth=true) (t port : ℕ) (ht : t≤T) (hp : port<2)
    (hstart : t<butterflyGeneralTableTotalLatency (fftStageNButterfly p)) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},0⟩ := by
  have htime : t<butterflyGeneralTableFixedLatency (fftStageNButterfly p) := by
    simpa only [butterflyGeneralTableTotalLatency_fixed (fftStageNButterfly p) (Or.inl hg)] using hstart
  rw [fsbTable_growth_data p word d q o hq ho fuel T ins x y rst H hg t port ht hp,
    show (butterflyGrowthData (fftStageNButterfly p) q o (fsbTableA p x y rst)
      (fsbTableB p q o x y rst) t).bits=0 from
      butterflyGeneralTableGrowthData_startup (fftStageNButterfly p) p.FFTStage q o
        (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst) t htime]
  simp [Casper.field]

theorem fsbTable_static_startup (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true)
    (t port : ℕ) (ht : t≤T) (hp : port<2)
    (hstart : t<butterflyGeneralTableTotalLatency (fftStageNButterfly p)) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ := by
  have htime : t<butterflyGeneralTableFixedLatency (fftStageNButterfly p) := by
    simpa only [butterflyGeneralTableTotalLatency_fixed (fftStageNButterfly p) (Or.inr hh)] using hstart
  rw [fsbTable_static_data p word d q o hq ho fuel T ins x y rst H hg hh t port ht hp,
    show (butterflyStaticShiftData (fftStageNButterfly p) q o (fsbTableA p x y rst)
      (fsbTableB p q o x y rst) t).bits=0 from
      butterflyGeneralTableStaticShiftData_startup (fftStageNButterfly p) p.FFTStage q o
        (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst) t htime]
  simp [Casper.field]

theorem fsbTable_dynamic_startup (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hv : (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (shiftTy : Ty) (shift : ℕ → ℕ) (hwidth : p.FFTStage ≤ shiftTy.w)
    (hshift : ∀ s≤T, (ins[4]?.bind (·[s]?)).getD none=some ⟨shiftTy,shift s⟩)
    (t port : ℕ) (ht : t≤T) (hp : port<2)
    (hstart : t<butterflyGeneralTableTotalLatency (fftStageNButterfly p)) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},0⟩ := by
  have htime : t<butterflyGeneralTableDynamicLatency (fftStageNButterfly p) := by
    simpa only [butterflyGeneralTableTotalLatency_dynamic (fftStageNButterfly p) hg hh] using hstart
  rw [fsbTable_dynamic_data p word d q o hq ho fuel T ins x y rst H hg hh hv shiftTy shift hwidth hshift t port ht hp,
    show (butterflyDynamicData (fftStageNButterfly p) q o (fun s => shift s / 2^(p.FFTStage-1)%2)
      (fsbTableA p x y rst) (fsbTableB p q o x y rst) t).bits=0 from
      butterflyGeneralTableDynamicData_startup (fftStageNButterfly p) p.FFTStage q o
        (fun s => shift s / 2^(p.FFTStage-1)%2)
        (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst) t htime]
  simp [Casper.field]

/-- Sync starts low through the complete actual butterfly pipeline. -/
theorem fsbTable_sync_startup (t : ℕ) (ht : t≤T)
    (hstart : t<butterflyGeneralTableTotalLatency (fftStageNButterfly p)) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},0⟩ := by
  rw [fsbTable_sync p word d q o hq ho fuel T ins x y rst H t ht,delayed_of_lt 0 _ hstart]

end Startup
end Casper.Blocks
