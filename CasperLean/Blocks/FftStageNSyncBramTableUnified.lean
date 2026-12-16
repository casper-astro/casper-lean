/- Unified source-selected data and flag contracts for the BRAM table stage. -/
import CasperLean.Blocks.FftStageNSyncBramTableOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsbTableData (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o
    (fsbTableA p x y rst) (fsbTableB p q o x y rst) t
  else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o
    (fsbTableA p x y rst) (fsbTableB p q o x y rst) t
  else butterflyDynamicData (fftStageNButterfly p) q o (fun s => shift s / 2^(p.FFTStage-1)%2)
    (fsbTableA p x y rst) (fsbTableB p q o x y rst) t

def fsbTableOutputWidth (p : FftStageNP) : ℕ :=
  2*p.nInputs*(p.inputBitWidth+if p.bitgrowth then 1 else 0)

def fsbTableOutput (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  ⟨{w:=fsbTableOutputWidth p},Casper.field [fsbTableOutputWidth p,fsbTableOutputWidth p]
    (fsbTableData p q o x y shift rst t).bits port⟩

def fsbTableFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  if p.bitgrowth then fsbTableGrowthFlags p q o x y rst t
  else if p.hardcodeShifts then fsbTableStaticFlags p q o x y rst t
  else fsbTableDynamicFlags p q o x y rst shift t

section Unified
variable (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTableDomain p word)
  (q : BusConvertQuant) (o : Ovf)
  (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
  (fuel T : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
  (H : FftStageNSyncBramPrefix p ins T x y rst) (tyShift : Ty)
  (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
  (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
    (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
  (hv : p.bitgrowth=false → p.hardcodeShifts=false →
    (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
include d hq ho H hsw hshift hv

/-- Both original physical data ports for every source growth/shift branch. -/
theorem fftStageN_sync_bram_table_sem_data (t port : ℕ) (ht : t≤T) (hp : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some (fsbTableOutput p q o x y shift rst t port) := by
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · simpa [fsbTableOutput,fsbTableOutputWidth,fsbTableData,hg,hh] using
        fsbTable_dynamic_data p word d q o hq ho fuel T ins x y rst H hg hh (hv hg hh)
          tyShift shift (hsw hg hh) (hshift hg hh) t port ht hp
    · simpa [fsbTableOutput,fsbTableOutputWidth,fsbTableData,hg,hh] using
        fsbTable_static_data p word d q o hq ho fuel T ins x y rst H hg hh t port ht hp
  · simpa [fsbTableOutput,fsbTableOutputWidth,fsbTableData,hg] using
      fsbTable_growth_data p word d q o hq ho fuel T ins x y rst H hg t port ht hp

/-- The source stock flag bus is bitwise ORed with the physical incoming bus,
then passes through the real one-cycle register. -/
theorem fftStageN_sync_bram_table_sem_flags (ext : ℕ → ℕ)
    (he : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨{w:=p.nInputs},ext s⟩)
    (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},delayed 1 0
        (fun s => fsbOrBits p.nInputs (fsbTableFlags p q o x y shift rst s) (ext s)) t⟩ := by
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · simpa [fsbTableFlags,hg,hh] using
        fsbTable_dynamic_flags p word d q o hq ho fuel T ins x y rst H ext he hg hh (hv hg hh)
          tyShift shift (hsw hg hh) (hshift hg hh) t ht
    · simpa [fsbTableFlags,hg,hh] using
        fsbTable_static_flags p word d q o hq ho fuel T ins x y rst H ext he hg hh t ht
  · simpa [fsbTableFlags,hg] using
      fsbTable_growth_flags p word d q o hq ho fuel T ins x y rst H ext he hg t ht

/-- Every source-selected mode has zero data during the complete butterfly startup. -/
theorem fftStageN_sync_bram_table_sem_startup (t port : ℕ) (ht : t≤T) (hp : port<2)
    (hstart : t<butterflyGeneralTableTotalLatency (fftStageNButterfly p)) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsbTableOutputWidth p},0⟩ := by
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · simpa [fsbTableOutputWidth,hg] using
        fsbTable_dynamic_startup p word d q o hq ho fuel T ins x y rst H hg hh (hv hg hh)
          tyShift shift (hsw hg hh) (hshift hg hh) t port ht hp hstart
    · simpa [fsbTableOutputWidth,hg] using
        fsbTable_static_startup p word d q o hq ho fuel T ins x y rst H hg hh t port ht hp hstart
  · simpa [fsbTableOutputWidth,hg] using
      fsbTable_growth_startup p word d q o hq ho fuel T ins x y rst H hg t port ht hp hstart

end Unified
end Casper.Blocks
