/- Typed countdown interpretation of the actual sync_delay feedback trace. -/
import CasperLean.Blocks.SyncDelayEnCompleteRun
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

theorem sdeConst_zero (D : ℕ) : sdeConst D 3 = some ⟨{w:=syncBitWidth D},0⟩ := by
  simp [sdeConst,sdePrims,Prim.evalComb,fit,lo,hi,toBits]

theorem sdeConst_load (D : ℕ) : sdeConst D 4 = some ⟨{w:=syncBitWidth D},D⟩ := by
  have hD : (D : ℤ) < 2 ^ syncBitWidth D := by exact_mod_cast syncBitWidth_fits D
  have hfit : fit .saturate false (syncBitWidth D) (D : ℤ) = D := by
    simp [fit,lo,hi]
    omega
  simp [sdeConst,sdePrims,Prim.evalComb,hfit,toBits,
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ D) hD]

theorem sdeConst_one (D : ℕ) : sdeConst D 2 = some ⟨{w:=syncBitWidth D},1⟩ := by
  have hw : (1 : ℤ) < 2 ^ syncBitWidth D := by
    have h : 2 ≤ syncBitWidth D := le_max_left _ _
    have hp : 2^2 ≤ 2 ^ syncBitWidth D := Nat.pow_le_pow_right (by decide) h
    have hn : (1 : ℕ) < 2 ^ syncBitWidth D := by omega
    exact_mod_cast hn
  have hfit : fit .saturate false (syncBitWidth D) (1 : ℤ) = 1 := by
    simp [fit,lo,hi]
    omega
  simp [sdeConst,sdePrims,Prim.evalComb,hfit,toBits,
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ 1) hw]

theorem sdeConst_select (D : ℕ) :
    sdeConst D 5 = some ⟨{w:=1},if D=0 then 0 else 1⟩ := by
  by_cases hD : D=0 <;> simp [sdeConst,sdePrims,Prim.evalComb,fit,lo,hi,toBits,hD]

theorem sde_counter_step (D c : ℕ) (hc : c < 2 ^ syncBitWidth D) (b e : Bool) :
    (Prim.counter {w := syncBitWidth D, up := false, load := true, en := true}).stepState
      (some ⟨{w := syncBitWidth D}, c⟩)
      [some (syncTV b), some ⟨{w := syncBitWidth D}, D⟩,
       some (syncTV (b || ((b || decide (c ≠ 0)) && e)))] =
    some ⟨{w := syncBitWidth D},
      if b then D else if e && decide (c ≠ 0) then c - 1 else c⟩ := by
  have hw : 1 < 2 ^ syncBitWidth D := by
    have h : 2 ≤ syncBitWidth D := le_max_left _ _
    have : 2^2 ≤ 2 ^ syncBitWidth D := Nat.pow_le_pow_right (by decide) h
    omega
  have hD : (D : ℤ) < 2 ^ syncBitWidth D := by exact_mod_cast syncBitWidth_fits D
  have hload : toBits (syncBitWidth D) (D : ℤ) = D := by
    simp [toBits, Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ D) hD]
  have hmod (hz : c ≠ 0) : (c + 2 ^ syncBitWidth D - 1 % 2 ^ syncBitWidth D) %
      2 ^ syncBitWidth D = c - 1 := by
    rw [Nat.mod_eq_of_lt hw]
    have he : c + 2 ^ syncBitWidth D - 1 = (c-1) + 2 ^ syncBitWidth D := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  cases e <;> cases b <;> by_cases hz : c=0 <;>
    simp [Prim.stepState,syncTV,hz,TV.val,ofBits,hload,hmod]

theorem sdeRelation_ne_zero (D c : ℕ) :
    sdeRelation D "a!=b" (some ⟨{w:=syncBitWidth D},c⟩) (sdeConst D 3) =
      some (syncTV (decide (c≠0))) := by
  simp [sdeRelation,sdeConst_zero,Prim.evalComb,syncTV,TV.val,ofBits]

theorem sdeFeedbackLogical_bool (D c : ℕ) (b : Bool) :
    sdeFeedbackLogical D (some (syncTV b)) (some ⟨{w:=syncBitWidth D},c⟩) =
      some (syncTV (b || decide (c≠0))) := by
  rw [sdeFeedbackLogical,sdeRelation_ne_zero]
  cases b <;> by_cases hc : c=0 <;>
    simp [Prim.evalComb,syncTV,hc,List.range_succ,Bool.or]

theorem sdeAndLogical_bool (D c : ℕ) (b e : Bool) :
    sdeAndLogical D (some (syncTV b)) (some (syncTV e))
      (some ⟨{w:=syncBitWidth D},c⟩) =
      some (syncTV ((b || decide (c≠0)) && e)) := by
  rw [sdeAndLogical,sdeFeedbackLogical_bool]
  cases b <;> cases e <;> by_cases hc : c=0 <;>
    simp [Prim.evalComb,syncTV,hc,List.range_succ,Bool.or]
theorem sdeEnableLogical_bool (D c : ℕ) (b e : Bool) :
    sdeEnableLogical D (some (syncTV b)) (some (syncTV e))
      (some ⟨{w:=syncBitWidth D},c⟩) =
      some (syncTV (b || ((b || decide (c≠0)) && e))) := by
  rw [sdeEnableLogical,sdeAndLogical_bool]
  cases b <;> cases e <;> by_cases hc : c=0 <;>
    simp [Prim.evalComb,syncTV,hc,List.range_succ,Bool.or]

theorem sdeCountTrace_bool (D T : ℕ) (x : ℕ → Option TV × Option TV) (s e : ℕ → Bool)
    (hx : ∀ t≤T, (x t).1 = some (syncTV (s t)))
    (he : ∀ t≤T, (x t).2 = some (syncTV (e t))) :
    ∀ t≤T, sdeCountTrace D x t = some ⟨{w:=syncBitWidth D},SyncEn.syncCountEn D s e t⟩ := by
  intro t ht
  induction t with
  | zero => simp [sdeCountTrace,sdeCounterPrim,Prim.initState,SyncEn.syncCountEn]
  | succ t ih =>
    have ht0 : t≤T := by omega
    simp only [sdeCountTrace,ih ht0,hx t ht0,he t ht0,sdeConst_load,sdeEnableLogical_bool]
    simpa [sdeCounterPrim,SyncEn.syncCountEn,ne_eq,decide_not] using
      sde_counter_step D (SyncEn.syncCountEn D s e t) (SyncEn.syncCountEn_lt D s e t) (s t) (e t)

theorem sdeRelTrace_bool (D T t : ℕ) (x : ℕ → Option TV × Option TV) (s e : ℕ → Bool)
    (hx : ∀ u≤T, (x u).1 = some (syncTV (s u)))
    (he : ∀ u≤T, (x u).2 = some (syncTV (e u))) (ht : t≤T) :
    sdeRelTrace D x t = some (syncTV (decide (SyncEn.syncCountEn D s e t=1))) := by
  simp [sdeRelTrace,sdeRelation,sdeConst_one,sdeCountTrace_bool D T x s e hx he t ht,
    Prim.evalComb,syncTV,TV.val,ofBits]
  norm_cast
  simp [eq_comm]

theorem sdeMuxTrace_bool (D T t : ℕ) (x : ℕ → Option TV × Option TV) (s e : ℕ → Bool)
    (hx : ∀ u≤T, (x u).1 = some (syncTV (s u)))
    (he : ∀ u≤T, (x u).2 = some (syncTV (e u))) (ht : t≤T) :
    sdeMuxTrace D x t = some (syncTV (SyncEn.syncOutputEn D s e t)) := by
  simp only [sdeMuxTrace,sdeConst_select,hx t ht,sdeRelTrace_bool D T t x s e hx he ht]
  by_cases hD : D = 0 <;> cases hst : s t <;>
    by_cases hcnt : SyncEn.syncCountEn D s e t = 1 <;>
    simp [Prim.evalComb,SyncEn.syncOutputEn,syncTV,hD,hst,hcnt]

/-- Arbitrary finite physical input histories determine actual optimized output. -/
theorem syncDelayEnComplete_sem_value (D fuel T t : ℕ) (ins : Array SDRStream)
    (s e : ℕ → Bool) (ht : t≤T)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none = some (syncTV (e u))) :
    ((Netlist.sem fuel (syncDelay "sync_delay_en" D) ins T)[0]?.bind (·[t]?)).getD none =
      some (syncTV (SyncEn.syncOutputEn D s e t)) := by
  rw [syncDelayEnComplete_sem_sample D fuel T t ins ht]
  apply sdeMuxTrace_bool D T t (sdeStageInput ins T) s e
  · intro u hu
    simpa [sdeStageInput,sdeInput,show u<T+1 by omega] using hs u hu
  · intro u hu
    simpa [sdeStageInput,sdeInput,show u<T+1 by omega] using he u hu
  · exact ht
end Casper.Blocks
