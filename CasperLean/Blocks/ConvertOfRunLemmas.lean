/- Local multi-pass certificate for the original convert_of scheduler. -/
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist

abbrev CORTable := Array (Array (Array (Option TV)))

def corReady (rank : ℕ → ℕ) (pass cut i : ℕ) : Prop :=
  rank i < pass ∨ (rank i = pass ∧ i < cut)

instance (rank : ℕ → ℕ) (pass cut i : ℕ) : Decidable (corReady rank pass cut i) :=
  inferInstanceAs (Decidable (_ ∨ _))

def corMask (table : CORTable) (rank : ℕ → ℕ) (pass cut : ℕ) : RunState :=
  table.mapIdx fun i x => if corReady rank pass cut i then some x else none

@[simp] theorem corMask_size (table : CORTable) (rank : ℕ → ℕ) (pass cut : ℕ) :
    (corMask table rank pass cut).size = table.size := by simp [corMask]

@[simp] theorem corMask_get (table : CORTable) (rank : ℕ → ℕ) (pass cut i : ℕ) :
    (corMask table rank pass cut)[i]! = if corReady rank pass cut i then table[i]? else none := by
  by_cases hi : i < table.size
  · simp [corMask,hi]
  · simp [corMask,hi]
    rfl

theorem corMask_zero (table : CORTable) (rank : ℕ → ℕ) :
    corMask table rank 0 0 = Array.replicate table.size none := by
  apply Array.ext
  · simp
  · intro i hi hj
    simp [corMask,corReady]

theorem corMask_next (table : CORTable) (rank : ℕ → ℕ) (pass : ℕ) :
    corMask table rank pass table.size = corMask table rank (pass+1) 0 := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hit : i < table.size := by simpa using hi
    have hr : corReady rank pass table.size i ↔ corReady rank (pass+1) 0 i := by
      unfold corReady
      omega
    simp only [corMask,Array.getElem_mapIdx,hr]

theorem corMask_set (table : CORTable) (rank : ℕ → ℕ) (pass i : ℕ)
    (hi : i < table.size) (hr : rank i = pass) :
    (corMask table rank pass i).set! i (some table[i]) = corMask table rank pass (i+1) := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < table.size
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa using hj)]
    apply congrArg some
    by_cases hji : j = i
    · subst j
      rw [Array.getElem!_set!_self _ _ _ (by simpa using hi)]
      rw [corMask_get]
      simp [corReady,hr,hi]
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hji)]
      have hp : corReady rank pass i j ↔ corReady rank pass (i+1) j := by
        unfold corReady
        omega
      simp only [corMask_get,hp]
  · rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]

theorem corMask_skip (table : CORTable) (rank : ℕ → ℕ) (pass i : ℕ)
    (hr : rank i ≠ pass) :
    corMask table rank pass i = corMask table rank pass (i+1) := by
  apply Array.ext
  · simp
  · intro j hj hj'
    have hp : corReady rank pass i j ↔ corReady rank pass (i+1) j := by
      unfold corReady
      by_cases he : j = i
      · subst j; simp [hr]
      · omega
    simp only [corMask,Array.getElem_mapIdx,hp]

def corChanged (rank : ℕ → ℕ) (pass cut : ℕ) : Bool :=
  decide (∃ j < cut, rank j = pass)

theorem corChanged_next (rank : ℕ → ℕ) (pass i : ℕ) :
    corChanged rank pass (i+1) = (corChanged rank pass i || decide (rank i = pass)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [corChanged,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨j,hj,hr⟩
    by_cases hji : j < i
    · exact Or.inl ⟨j,hji,hr⟩
    · have : j = i := by omega
      exact Or.inr (this ▸ hr)
  · rintro (⟨j,hj,hr⟩ | hr)
    · exact ⟨j,by omega,hr⟩
    · exact ⟨i,by omega,hr⟩

/-- A scan computes precisely its layer in the source block order. Obligations
refer to the actual compiled inputs, including blocks skipped before drivers exist. -/
theorem corScan {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array (Array (Option TV))) (T : ℕ) (table : CORTable) (rank : ℕ → ℕ)
    (pass : ℕ) (hs : table.size = nl.blocks.length) (heq : RunEquations nl ins T table)
    (hready : ∀ i, (hi : i < table.size) → rank i = pass →
      runInputs nl T (corMask table rank pass i) i = runInputs nl T (table.map some) i)
    (hblocked : ∀ i, i < table.size → pass < rank i →
      runInputs nl T (corMask table rank pass i) i = none) :
    runScan nl ins T (corMask table rank pass 0) =
      (corMask table rank (pass+1) 0,corChanged rank pass table.size) := by
  let states := fun i => (corMask table rank pass i,corChanged rank pass i)
  have h := runScan_of_steps nl ins T (corMask table rank pass 0) states
    (by simp [states,corChanged]) (by
      intro i hi
      have hit : i < table.size := by omega
      by_cases hr : rank i = pass
      · obtain ⟨srcs,hin,hval⟩ := heq i hit
        simp only [states,runStep,corMask_get,corReady,hr,Nat.lt_irrefl,false_or,
          true_and,↓reduceIte,Option.isSome_none,Bool.false_eq_true]
        rw [hready i hit hr,hin]
        change ((corMask table rank pass i).set! i (some (runBlockStreams ins T (runPrim nl i) srcs)),true) = _
        rw [← hval,corMask_set table rank pass i hit hr]
        simp [corChanged_next,hr]
      · have hm := corMask_skip table rank pass i hr
        have hc : corChanged rank pass (i+1) = corChanged rank pass i := by
          simp [corChanged_next,hr]
        by_cases hl : rank i < pass
        · simp only [states,runStep,corMask_get,corReady,hl,true_or,ite_true,
            Array.getElem?_eq_getElem hit,Option.isSome_some]
          rw [hm,hc]
        · have hg : pass < rank i := by omega
          simp only [states,runStep,corMask_get,corReady,hl,hr,false_and,or_self,ite_false,
            Option.isSome_none,Bool.false_eq_true,hblocked i hit hg]
          rw [hm,hc])
  simpa [states,← hs,corMask_next] using h

end Casper.Convert
