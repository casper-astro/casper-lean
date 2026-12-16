/- Finite-prefix values for the actual nested relational runner. -/
import CasperLean.Blocks.BusRelationalRunProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Compare the two physical lanes selected by the emitted source wires. -/
def busRelationalRunBit (as bs : List BusExpandLane) (r : BusRelation)
    (aPort bPort : ℕ → ℕ) (x y : TV) (i : ℕ) : ℕ :=
  r.bit (busRelationalLaneValue as x (aPort i)) (busRelationalLaneValue bs y (bPort i))

/-- The one-bit comparison results packed in physical lane order. -/
def busRelationalRunOutput (as bs : List BusExpandLane) (r : BusRelation) (L N : ℕ)
    (aPort bPort : ℕ → ℕ) (x y : ℕ → TV) (t : ℕ) : TV :=
  ⟨{w:=N},Casper.concat ((List.range N).map fun i =>
    (delayed L 0 (fun s => busRelationalRunBit as bs r aPort bPort (x s) (y s) i) t,1))⟩

theorem busRelationalRunSplit_value (ls : List BusExpandLane) (hn : 0 < ls.length)
    (hv : ∀ a ∈ ls, a.Valid) (ins : Array (Array (Option TV))) (T k : ℕ)
    (x : ℕ → TV) (hw : ∀ s ≤ T, (x s).ty.w = (busExpandWidths ls).sum)
    (hx : ∀ s ≤ T, (ins[k]?.bind (·[s]?)).getD none = some (x s))
    (q : ℕ) (hq : q < ls.length) (t : ℕ) (ht : t ≤ T) :
    (busRelationalRunAt (busRelationalRunSplitStreams ls ins T k) T q)[t]?.getD none =
      some (busRelationalLaneValue ls (x t) q) := by
  rw [busRelationalRunAt,run_sample_default]
  unfold busRelationalRunSplitStreams busRelationalRunSplit debusPrim
  simp only [List.length_map]
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ hq]
  have hin : (#[busRelationalRunInput ins T k][0]?.bind (·[t]?)).getD none = some (x t) := by
    simp [busRelationalRunInput,show t < T+1 by omega,hx t ht]
  have h := busExpand_sem_value ls hn hv q 64 T t hq ht
    #[busRelationalRunInput ins T k] (x t) (hw t ht) hin
  simpa [busExpandParams,busRelationalLaneValue,List.getElem?_eq_getElem hq] using h

theorem busRelationalRunLane_value (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (aPort bPort : ℕ → ℕ) (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid)
    (ins : Array (Array (Option TV))) (T : ℕ) (x y : ℕ → TV)
    (hwA : ∀ s ≤ T, (x s).ty.w = (busExpandWidths as).sum)
    (hwB : ∀ s ≤ T, (y s).ty.w = (busExpandWidths bs).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (x s))
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some (y s))
    (i : ℕ) (hai : aPort i < as.length) (hbi : bPort i < bs.length) (t : ℕ) (ht : t ≤ T) :
    (busRelationalRunAt (busRelationalRunLane as bs r L aPort bPort ins T i) T 0)[t]?.getD none =
      some ⟨{w:=1,bool:=true},delayed L 0 (fun s => busRelationalRunBit as bs r aPort bPort (x s) (y s) i) t⟩ := by
  rw [busRelationalRunAt,run_sample_default]
  unfold busRelationalRunLane
  exact run_binary_delayed ins T (.relational r.mode L) _ _ rfl rfl
    (by intro n h; cases h) (fun s => busRelationalLaneValue as (x s) (aPort i))
    (fun s => busRelationalLaneValue bs (y s) (bPort i)) {w:=1,bool:=true} _
    (fun s hs => busRelationalRunSplit_value as (by omega) ha ins T 0 x hwA hx _ hai s hs)
    (fun s hs => busRelationalRunSplit_value bs (by omega) hb ins T 1 y hwB hy _ hbi s hs)
    (fun s _ => r.evalComb L _ _) t ht

theorem busRelationalRunStreams_value (as bs : List BusExpandLane) (r : BusRelation) (L N : ℕ)
    (aPort bPort : ℕ → ℕ) (hn : 0 < N) (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid)
    (hai : ∀ i < N, aPort i < as.length) (hbi : ∀ i < N, bPort i < bs.length)
    (ins : Array (Array (Option TV))) (T : ℕ) (x y : ℕ → TV)
    (hwA : ∀ s ≤ T, (x s).ty.w = (busExpandWidths as).sum)
    (hwB : ∀ s ≤ T, (y s).ty.w = (busExpandWidths bs).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (x s))
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some (y s))
    (t : ℕ) (ht : t ≤ T) :
    ((busRelationalRunStreams as bs r L N aPort bPort ins T)[0]?.bind (·[t]?)).getD none =
      some (busRelationalRunOutput as bs r L N aPort bPort x y t) := by
  simp only [busRelationalRunStreams,Array.getElem?_singleton,ite_true,Option.bind_some,
    busRelationalRunAt,run_sample_default]
  unfold busRelationalRunPack bussifyPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by omega : 0<1)]
  let v (i : ℕ) : TV := ⟨{w:=1,bool:=true},delayed L 0
    (fun s => busRelationalRunBit as bs r aPort bPort (x s) (y s) i) t⟩
  have hsrc : ∀ i < N, ((((List.range N).map fun q => busRelationalRunAt
      (busRelationalRunLane as bs r L aPort bPort ins T q) T 0).toArray)[i]?.bind (·[t]?)).getD none = some (v i) := by
    intro i hi
    simpa [hi,v] using busRelationalRunLane_value as bs r L aPort bPort ha hb ins T x y hwA hwB hx hy
      i (hai i hi) (hbi i hi) t ht
  have h := busCreate_sem_value N hn 64 T t _ v ht hsrc
  simpa [v,busRelationalRunOutput,List.map_const'] using h

/-- Finite-prefix typed values of the actual generated matched-vector semantics. -/
theorem busRelational_sem_value (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (hn : 0 < as.length) (hlen : bs.length=as.length)
    (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid)
    (ins : Array (Array (Option TV))) (fuel T : ℕ) (x y : ℕ → TV)
    (hwA : ∀ s ≤ T, (x s).ty.w = (busExpandWidths as).sum)
    (hwB : ∀ s ≤ T, (y s).ty.w = (busExpandWidths bs).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (x s))
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some (y s))
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (busRelational (busRelationalParams as bs r L)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busRelationalOutput as bs r L x y t) := by
  rw [busRelational_sem as bs r L hn hlen ha hb]
  exact busRelationalRunStreams_value as bs r L as.length id id hn ha hb
    (fun i hi => hi) (fun i hi => by simpa [hlen] using hi) ins T x y hwA hwB hx hy t ht

end Casper.Blocks
