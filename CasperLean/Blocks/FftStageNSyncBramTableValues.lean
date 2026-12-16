/- Table butterfly results at the original synchronous BRAM stage outputs. -/
import CasperLean.Blocks.FftStageNSyncBramTableInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The table butterfly sees the commutator's two actual packed streams. -/
def fsbTableA (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  butterflyGeneralTableA (fftStageNButterfly p) (fsbPackedA p x y rst)

def fsbTableB (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  butterflyGeneralTableB (fftStageNButterfly p) p.FFTStage q o (fsbPackedB p x y rst) (fsbSync p rst)

section Table
variable (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTableDomain p word)
  (q : BusConvertQuant) (o : Ovf)
  (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
  (fuel T : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
  (H : FftStageNSyncBramPrefix p ins T x y rst)
include d hq ho H

/-- Growth-mode physical data outputs of the actual generated BRAM stage. -/
theorem fsbTable_growth_data (hg : p.bitgrowth=true) (t port : ℕ) (ht : t≤T) (hp : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        Casper.field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
          (butterflyGrowthData (fftStageNButterfly p) q o (fsbTableA p x y rst) (fsbTableB p q o x y rst) t).bits port⟩ := by
  rw [fsbTable_data_sample p word d q o hq ho fuel T t port ins hp]
  exact butterflyGeneralTableGrowth_sem_syncTV_data (fftStageNButterfly p) p.FFTStage
    (fsbTable_butterfly_domain p word d) hg q o hq ho 64 T t (fsbButterflyInputs p ins T)
    (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst)
    (fsbTable_input_prefix p word d ins T x y rst H) ht port hp

/-- Static-shift physical data outputs retain the actual table coefficient sequence. -/
theorem fsbTable_static_data (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true)
    (t port : ℕ) (ht : t≤T) (hp : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        Casper.field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyStaticShiftData (fftStageNButterfly p) q o (fsbTableA p x y rst) (fsbTableB p q o x y rst) t).bits port⟩ := by
  rw [fsbTable_data_sample p word d q o hq ho fuel T t port ins hp]
  exact butterflyGeneralTableStaticShift_sem_syncTV_data (fftStageNButterfly p) p.FFTStage
    (fsbTable_butterfly_domain p word d) hg hh q o hq ho 64 T t (fsbButterflyInputs p ins T)
    (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst)
    (fsbTable_input_prefix p word d ins T x y rst H) ht port hp

/-- Dynamic-shift data output uses the real source shift slice and replication tree. -/
theorem fsbTable_dynamic_data (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hv : (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (shiftTy : Ty) (shift : ℕ → ℕ) (hwidth : p.FFTStage ≤ shiftTy.w)
    (hshift : ∀ s≤T, (ins[4]?.bind (·[s]?)).getD none=some ⟨shiftTy,shift s⟩)
    (t port : ℕ) (ht : t≤T) (hp : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=2*p.nInputs*p.inputBitWidth},
        Casper.field [2*p.nInputs*p.inputBitWidth,2*p.nInputs*p.inputBitWidth]
          (butterflyDynamicData (fftStageNButterfly p) q o
            (fun s => shift s / 2^(p.FFTStage-1)%2) (fsbTableA p x y rst) (fsbTableB p q o x y rst) t).bits port⟩ := by
  rw [fsbTable_data_sample p word d q o hq ho fuel T t port ins hp]
  exact butterflyGeneralTableDynamic_sem_syncTV_data (fftStageNButterfly p) p.FFTStage
    (fsbTable_butterfly_domain p word d) hg hh hv q o hq ho 64 T t (fsbButterflyInputs p ins T)
    (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst)
    (fsbTable_input_prefix p word d ins T x y rst H) {w:=1,bool:=true}
    (fun s => shift s / 2^(p.FFTStage-1)%2) rfl
    (fun s hs => fsbButterflyInputs_shift p ins T shiftTy shift (by have := d.stage_lower; omega) hwidth hshift s hs)
    ht port hp

/-- Physical sync output retains the actual reload-sensitive stage sync sequence. -/
theorem fsbTable_sync (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (butterflyGeneralTableTotalLatency (fftStageNButterfly p)) 0
        (fun s => if fsbSync p rst s then 1 else 0) t⟩ := by
  rw [fsbTable_sync_sample p word d q o hq ho fuel T t ins]
  exact butterflyGeneralTable_sem_syncTV_sync (fftStageNButterfly p) p.FFTStage
    (fsbTable_butterfly_domain p word d) q o hq ho 64 T t (fsbButterflyInputs p ins T)
    (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst)
    (fsbTable_input_prefix p word d ins T x y rst H) ht

end Table
end Casper.Blocks
