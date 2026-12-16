/- A concrete finite warmup bound for the initialized parent cascade. -/
import CasperLean.Blocks.BiplexCoreInitHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Finite maximum of the actual source-selected stage cutoffs. The bound
includes every initialized BRAM stage and is zero for a distributed-only core. -/
def biplexCoreInitWarmup (p : BiplexCoreP) : ℕ :=
  ((List.range p.FFTSize).map fun j => fsnInitCutoff (biplexCoreStageParams p (j+1))).foldl max 0

private theorem bci_fold_seed (xs : List ℕ) (z : ℕ) : z≤xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left _ _) (ih _)

private theorem bci_fold_mem (xs : List ℕ) (z x : ℕ) (hx : x∈xs) :
    x≤xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hx
    · exact le_trans (Nat.le_max_right _ _) (bci_fold_seed ys _)
    · exact ih _ hx

/-- Every actual stage has passed its own source-selected cutoff by this
explicit finite maximum. -/
theorem biplexCoreInitWarmup_stage (p : BiplexCoreP) (k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) :
    fsnInitCutoff (biplexCoreStageParams p k)≤biplexCoreInitWarmup p := by
  unfold biplexCoreInitWarmup
  apply bci_fold_mem
  apply List.mem_map.mpr
  refine ⟨k-1,List.mem_range.mpr (by omega),?_⟩
  simp [Nat.sub_add_cancel hk]

/-- A marker at or after the computed bound satisfies the cascade warmup. -/
theorem biplexCoreInitWarmup_valid (p : BiplexCoreP) (t0 : ℕ) (h : biplexCoreInitWarmup p≤t0) :
    BiplexCoreInitWarm p t0 := by
  constructor
  intro k hk hN
  exact le_trans (biplexCoreInitWarmup_stage p k hk hN) h

end Casper.Blocks
