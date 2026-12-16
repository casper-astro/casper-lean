/- The actual enabled sync-delay runner implements the source countdown. -/
import CasperLean.Blocks.ReorderRunSyncEnProofs
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Blocks.SyncEn

theorem rseConst_zero (D : ℕ) : rseConst D 3 = some ⟨{w:=syncBitWidth D},0⟩ := by
  simp [rseConst,rsePrims,Prim.evalComb,fit,lo,hi,toBits]

theorem rseConst_load (D : ℕ) : rseConst D 4 = some ⟨{w:=syncBitWidth D},D⟩ := by
  have hD : (D : ℤ) < 2 ^ syncBitWidth D := by exact_mod_cast syncBitWidth_fits D
  have hfit : fit .saturate false (syncBitWidth D) (D : ℤ) = D := by
    simp [fit,lo,hi]
    omega
  simp [rseConst,rsePrims,Prim.evalComb,hfit,toBits,
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ D) hD]

theorem rseConst_one (D : ℕ) : rseConst D 2 = some ⟨{w:=syncBitWidth D},1⟩ := by
  have hw : (1 : ℤ) < 2 ^ syncBitWidth D := by
    have h : 2 ≤ syncBitWidth D := le_max_left _ _
    have hp : 2^2 ≤ 2 ^ syncBitWidth D := Nat.pow_le_pow_right (by decide) h
    have hn : (1 : ℕ) < 2 ^ syncBitWidth D := by omega
    exact_mod_cast hn
  have hfit : fit .saturate false (syncBitWidth D) (1 : ℤ) = 1 := by
    simp [fit,lo,hi]
    omega
  simp [rseConst,rsePrims,Prim.evalComb,hfit,toBits,
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ 1) hw]

theorem rseConst_select (D : ℕ) :
    rseConst D 5 = some ⟨{w:=1},if D=0 then 0 else 1⟩ := by
  by_cases hD : D=0 <;> simp [rseConst,rsePrims,Prim.evalComb,fit,lo,hi,toBits,hD]

theorem rse_counter_step (D c : ℕ) (hc : c < 2 ^ syncBitWidth D) (b e : Bool) :
    (Prim.counter {w := syncBitWidth D, up := false, load := true, en := true}).stepState
      (some ⟨{w := syncBitWidth D}, c⟩)
      [some (syncTV b), some ⟨{w := syncBitWidth D}, D⟩,
       some (syncTV (b || (e && decide (c ≠ 0))))] =
    some ⟨{w := syncBitWidth D},
      if b then D else if e && decide (c ≠ 0) then c - 1 else c⟩ := by
  have hw : 1 < 2 ^ syncBitWidth D := by
    have h : 2 ≤ syncBitWidth D := le_max_left _ _
    have : 2^2 ≤ 2 ^ syncBitWidth D := Nat.pow_le_pow_right (by decide) h
    omega
  have hD : (D : ℤ) < 2 ^ syncBitWidth D := by exact_mod_cast syncBitWidth_fits D
  have hload : toBits (syncBitWidth D) (D : ℤ) = D := by
    simp [toBits, Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ D) hD]
  cases b <;> cases e <;> by_cases hz : c = 0
  all_goals simp [Prim.stepState, syncTV, hz, TV.val, ofBits, hload]
  all_goals
    have hcm : c - 1 < 2 ^ syncBitWidth D := by omega
    have hmod : (c + 2 ^ syncBitWidth D - 1 % 2 ^ syncBitWidth D) %
        2 ^ syncBitWidth D = c - 1 := by
      have h1 : 1 % 2 ^ syncBitWidth D = 1 := Nat.mod_eq_of_lt hw
      rw [h1]
      have he : c + 2 ^ syncBitWidth D - 1 = (c - 1) + 2 ^ syncBitWidth D := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hcm]
    simp [hmod]

theorem rseRelation_ne_zero (D c : ℕ) :
    rseRelation "a!=b" (some ⟨{w:=syncBitWidth D},c⟩) (rseConst D 3) =
      some (syncTV (decide (c≠0))) := by
  simp [rseRelation,rseConst_zero,Prim.evalComb,syncTV,TV.val,ofBits]

theorem rseFeedbackLogical_bool (D c : ℕ) (b e : Bool) :
    rseFeedbackLogical2 D (some (syncTV b)) (some (syncTV e))
      (some ⟨{w:=syncBitWidth D},c⟩) =
      some (syncTV (b || (e && decide (c≠0)))) := by
  rw [rseFeedbackLogical2,rseRelation_ne_zero]
  cases b <;> cases e <;> by_cases hc : c=0 <;>
    simp [Prim.evalComb,syncTV,hc,List.range_succ,Bool.or,Bool.and]

theorem rseCountTrace_bool (D T : ℕ) (x en : ℕ → Option TV) (s e : ℕ → Bool)
    (hx : ∀ t≤T, x t = some (syncTV (s t)))
    (he : ∀ t≤T, en t = some (syncTV (e t))) :
    ∀ t≤T, rseCountTrace D x en t = some ⟨{w:=syncBitWidth D},syncCountEn D s e t⟩ := by
  intro t ht
  induction t with
  | zero => simp [rseCountTrace,rseCounterPrim,Prim.initState,syncCountEn]
  | succ t ih =>
    have ht0 : t≤T := by omega
    simp only [rseCountTrace,ih ht0,hx t ht0,he t ht0,rseConst_load,rseFeedbackLogical_bool]
    simpa [rseCounterPrim,syncCountEn] using
      rse_counter_step D (syncCountEn D s e t) (syncCountEn_lt D s e t) (s t) (e t)

theorem rseRelTrace_bool (D T t : ℕ) (x en : ℕ → Option TV) (s e : ℕ → Bool)
    (hx : ∀ u≤T, x u = some (syncTV (s u)))
    (he : ∀ u≤T, en u = some (syncTV (e u))) (ht : t≤T) :
    rseRelTrace D x en t = some (syncTV (decide (syncCountEn D s e t=1))) := by
  simp [rseRelTrace,rseRelation,rseConst_one,rseCountTrace_bool D T x en s e hx he t ht,
    Prim.evalComb,syncTV,TV.val,ofBits]
  norm_cast
  simp [eq_comm]

theorem rseMuxTrace_bool (D T t : ℕ) (x en : ℕ → Option TV) (s e : ℕ → Bool)
    (hx : ∀ u≤T, x u = some (syncTV (s u)))
    (he : ∀ u≤T, en u = some (syncTV (e u))) (ht : t≤T) :
    rseMuxTrace D x en t = some (syncTV (syncOutputEn D s e t)) := by
  simp only [rseMuxTrace,rseConst_select,hx t ht,rseRelTrace_bool D T t x en s e hx he ht]
  by_cases hD : D = 0 <;> cases hst : s t <;>
    by_cases hcnt : syncCountEn D s e t = 1 <;>
    simp [Prim.evalComb,syncOutputEn,syncTV,hD,hst,hcnt]

/-- The real generated runner follows the enabled countdown on a present Boolean prefix. -/
theorem syncDelayEn_sem_value (D fuel T t : ℕ) (ins : Array SDRStream) (s e : ℕ → Bool)
    (ht : t≤T)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (e u))) :
    ((Netlist.sem fuel (syncDelay "sync_delay_en" D) ins T)[0]?.bind (·[t]?)).getD none =
      some (syncTV (syncOutputEn D s e t)) := by
  rw [syncDelayEn_sem_sample D fuel T t ins ht]
  apply rseMuxTrace_bool D T t (rseStageSync ins T) (rseStageEnable ins T) s e
  · intro u hu
    simpa [rseStageSync,rseInput,show u<T+1 by omega] using hs u hu
  · intro u hu
    simpa [rseStageEnable,rseInput,show u<T+1 by omega] using he u hu
  · exact ht

end Casper.Blocks
