/- The actual registered, bitwise overflow-combination port of the BRAM stage. -/
import CasperLean.Blocks.FftStageNSyncBramTableValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Bitwise OR as implemented by the actual width-n Logical primitive. -/
def fsbOrBits (n a b : ℕ) : ℕ :=
  (List.range n).foldl (fun acc i => acc + if (decide (a / 2^i % 2=1) || decide (b / 2^i % 2=1))
    then 2^i else 0) 0

theorem fsbOr_eval (n a b : ℕ) :
    (Prim.logical .or 2 1).evalComb [⟨{w:=n},a⟩,⟨{w:=n},b⟩]=some ⟨{w:=n},fsbOrBits n a b⟩ := by
  simp [Prim.evalComb,fsbOrBits]

/-- Generic final-port composition: both same-typed flag inputs are present,
and the real source Logical block applies a one-cycle registered bitwise OR. -/
theorem fsbTable_flag_compose (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTableDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (flag ext : ℕ → ℕ)
    (hf : ∀ s≤T,
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsbButterflyInputs p ins T) T)[2]?.bind
        (·[s]?)).getD none=some ⟨{w:=p.nInputs},flag s⟩)
    (he : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨{w:=p.nInputs},ext s⟩)
    (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},delayed 1 0 (fun s => fsbOrBits p.nInputs (flag s) (ext s)) t⟩ := by
  rw [fftStageN_sync_bram_table_sem p word d q o hq ho]
  change ((fsbAt (fsbLogical (fftStageNSyncBramResolved p) ins T) T 0)[t]?.getD none)=_
  rw [fsbAt_sample]
  unfold fsbLogical fsbStep
  change ((runBlockStreams ins T (.logical .or 2 1)
    [fsbAt (fsbButterfly (fftStageNSyncBramResolved p) ins T) T 2,fsbInput ins T 2])[0]?.bind
      (·[t]?)).getD none=_
  apply run_comb_delayed ins T (.logical .or 2 1) _ rfl rfl (by intro n h; cases h)
    (fun s => [⟨{w:=p.nInputs},flag s⟩,⟨{w:=p.nInputs},ext s⟩]) {w:=p.nInputs} _
  · intro s hs
    simp only [List.map_cons,List.map_nil,fsbAt_sample,fsbInput_sample _ _ _ _ hs]
    rw [fsbButterfly_sample p ins T 2 s (by omega),hf s hs,he s hs]
    rfl
  · intro s _
    exact fsbOr_eval p.nInputs (flag s) (ext s)
  · exact ht

/-- The stock flags are the source converter's actual predicate, packed in physical lane order. -/
def fsbTableGrowthFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  Casper.concat ((List.range p.nInputs).map fun i =>
    (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
      (butterflyGrowthFlags (fftStageNButterfly p) q o (fsbTableA p x y rst)
        (fsbTableB p q o x y rst) s).bits i ≠ 0 then 1 else 0) t,1))

def fsbTableStaticFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  Casper.concat ((List.range p.nInputs).map fun i =>
    (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
      (butterflyStaticShiftFlags (fftStageNButterfly p) q o (fsbTableA p x y rst)
        (fsbTableB p q o x y rst) s).bits i ≠ 0 then 1 else 0) t,1))

def fsbTableDynamicFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) (shift : ℕ → ℕ) (t : ℕ) : ℕ :=
  Casper.concat ((List.range p.nInputs).map fun i =>
    (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
      (butterflyDynamicFlags (fftStageNButterfly p) q o
        (fun s => shift s / 2^(p.FFTStage-1)%2) (fsbTableA p x y rst)
        (fsbTableB p q o x y rst) s).bits i ≠ 0 then 1 else 0) t,1))

section Flags
variable (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTableDomain p word)
  (q : BusConvertQuant) (o : Ovf)
  (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
  (fuel T : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
  (H : FftStageNSyncBramPrefix p ins T x y rst) (ext : ℕ → ℕ)
  (he : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨{w:=p.nInputs},ext s⟩)
include d hq ho H he

/-- Growth branch: original stock flags and incoming flag bus pass through the real OR. -/
theorem fsbTable_growth_flags (hg : p.bitgrowth=true) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},delayed 1 0
        (fun s => fsbOrBits p.nInputs (fsbTableGrowthFlags p q o x y rst s) (ext s)) t⟩ := by
  apply fsbTable_flag_compose p word d q o hq ho fuel T t ins _ ext _ he ht
  intro s hs
  exact butterflyGeneralTableGrowth_sem_syncTV_flags (fftStageNButterfly p) p.FFTStage
    (fsbTable_butterfly_domain p word d) hg q o hq ho 64 T s (fsbButterflyInputs p ins T)
    (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst)
    (fsbTable_input_prefix p word d ins T x y rst H) hs

theorem fsbTable_static_flags (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=true)
    (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},delayed 1 0
        (fun s => fsbOrBits p.nInputs (fsbTableStaticFlags p q o x y rst s) (ext s)) t⟩ := by
  apply fsbTable_flag_compose p word d q o hq ho fuel T t ins _ ext _ he ht
  intro s hs
  exact butterflyGeneralTableStaticShift_sem_syncTV_flags (fftStageNButterfly p) p.FFTStage
    (fsbTable_butterfly_domain p word d) hg hh q o hq ho 64 T s (fsbButterflyInputs p ins T)
    (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst)
    (fsbTable_input_prefix p word d ins T x y rst H) hs

theorem fsbTable_dynamic_flags (hg : p.bitgrowth=false) (hh : p.hardcodeShifts=false)
    (hv : (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (shiftTy : Ty) (shift : ℕ → ℕ) (hwidth : p.FFTStage ≤ shiftTy.w)
    (hshift : ∀ s≤T, (ins[4]?.bind (·[s]?)).getD none=some ⟨shiftTy,shift s⟩)
    (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},delayed 1 0
        (fun s => fsbOrBits p.nInputs (fsbTableDynamicFlags p q o x y rst shift s) (ext s)) t⟩ := by
  apply fsbTable_flag_compose p word d q o hq ho fuel T t ins _ ext _ he ht
  intro s hs
  exact butterflyGeneralTableDynamic_sem_syncTV_flags (fftStageNButterfly p) p.FFTStage
    (fsbTable_butterfly_domain p word d) hg hh hv q o hq ho 64 T s (fsbButterflyInputs p ins T)
    (fsbPackedA p x y rst) (fsbPackedB p x y rst) (fsbSync p rst)
    (fsbTable_input_prefix p word d ins T x y rst H) {w:=1,bool:=true}
    (fun u => shift u / 2^(p.FFTStage-1)%2) rfl
    (fun u hu => fsbButterflyInputs_shift p ins T shiftTy shift (by have := d.stage_lower; omega) hwidth hshift u hu) hs

end Flags
end Casper.Blocks
