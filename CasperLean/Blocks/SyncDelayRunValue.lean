/- Typed countdown interpretation of the actual sync_delay feedback trace. -/
import CasperLean.Blocks.SyncDelayRunProofs
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

theorem sdrConst_zero (D : ℕ) : sdrConst D 2 = some ⟨{w:=syncBitWidth D},0⟩ := by
  simp [sdrConst,sdrPrims,Prim.evalComb,fit,lo,hi,toBits]

theorem sdrConst_load (D : ℕ) : sdrConst D 3 = some ⟨{w:=syncBitWidth D},D⟩ := by
  have hD : (D : ℤ) < 2 ^ syncBitWidth D := by exact_mod_cast syncBitWidth_fits D
  have hfit : fit .saturate false (syncBitWidth D) (D : ℤ) = D := by
    simp [fit,lo,hi]
    omega
  simp [sdrConst,sdrPrims,Prim.evalComb,hfit,toBits,
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ D) hD]

theorem sdrConst_one (D : ℕ) : sdrConst D 1 = some ⟨{w:=syncBitWidth D},1⟩ := by
  have hw : (1 : ℤ) < 2 ^ syncBitWidth D := by
    have h : 2 ≤ syncBitWidth D := le_max_left _ _
    have hp : 2^2 ≤ 2 ^ syncBitWidth D := Nat.pow_le_pow_right (by decide) h
    have hn : (1 : ℕ) < 2 ^ syncBitWidth D := by omega
    exact_mod_cast hn
  have hfit : fit .saturate false (syncBitWidth D) (1 : ℤ) = 1 := by
    simp [fit,lo,hi]
    omega
  simp [sdrConst,sdrPrims,Prim.evalComb,hfit,toBits,
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ 1) hw]

theorem sdrConst_select (D : ℕ) :
    sdrConst D 4 = some ⟨{w:=1},if D=0 then 0 else 1⟩ := by
  by_cases hD : D=0 <;> simp [sdrConst,sdrPrims,Prim.evalComb,fit,lo,hi,toBits,hD]

theorem sdr_counter_step (D c : ℕ) (hc : c < 2 ^ syncBitWidth D) (b : Bool) :
    (Prim.counter {w := syncBitWidth D, up := false, load := true, en := true}).stepState
      (some ⟨{w := syncBitWidth D}, c⟩)
      [some (syncTV b), some ⟨{w := syncBitWidth D}, D⟩,
       some (syncTV (b || decide (c ≠ 0)))] =
    some ⟨{w := syncBitWidth D},
      if b then D else if c ≠ 0 then c - 1 else c⟩ := by
  have hw : 1 < 2 ^ syncBitWidth D := by
    have h : 2 ≤ syncBitWidth D := le_max_left _ _
    have : 2^2 ≤ 2 ^ syncBitWidth D := Nat.pow_le_pow_right (by decide) h
    omega
  have hD : (D : ℤ) < 2 ^ syncBitWidth D := by exact_mod_cast syncBitWidth_fits D
  have hload : toBits (syncBitWidth D) (D : ℤ) = D := by
    simp [toBits, Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ D) hD]
  cases b <;> by_cases hz : c = 0
  · simp [Prim.stepState, syncTV, hz, TV.val, ofBits]
  · have hcm : c - 1 < 2 ^ syncBitWidth D := by omega
    have hmod : (c + 2 ^ syncBitWidth D - 1 % 2 ^ syncBitWidth D) %
        2 ^ syncBitWidth D = c - 1 := by
      have h1 : 1 % 2 ^ syncBitWidth D = 1 := Nat.mod_eq_of_lt hw
      rw [h1]
      have he : c + 2 ^ syncBitWidth D - 1 = (c - 1) + 2 ^ syncBitWidth D := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hcm]
    simp [Prim.stepState, syncTV, hz, TV.val, ofBits, hmod]
  · simp [Prim.stepState, syncTV, TV.val, ofBits, hload]
  · simp [Prim.stepState, syncTV, TV.val, ofBits, hload]

theorem sdrRelation_ne_zero (D c : ℕ) :
    sdrRelation D "a!=b" (some ⟨{w:=syncBitWidth D},c⟩) (sdrConst D 2) =
      some (syncTV (decide (c≠0))) := by
  simp [sdrRelation,sdrConst_zero,Prim.evalComb,syncTV,TV.val,ofBits]

theorem sdrFeedbackLogical_bool (D c : ℕ) (b : Bool) :
    sdrFeedbackLogical D (some (syncTV b)) (some ⟨{w:=syncBitWidth D},c⟩) =
      some (syncTV (b || decide (c≠0))) := by
  rw [sdrFeedbackLogical,sdrRelation_ne_zero]
  cases b <;> by_cases hc : c=0 <;>
    simp [Prim.evalComb,syncTV,hc,List.range_succ,Bool.or]

theorem sdrCountTrace_bool (D T : ℕ) (x : ℕ → Option TV) (s : ℕ → Bool)
    (hx : ∀ t≤T, x t = some (syncTV (s t))) :
    ∀ t≤T, sdrCountTrace D x t = some ⟨{w:=syncBitWidth D},syncCount D s t⟩ := by
  intro t ht
  induction t with
  | zero => simp [sdrCountTrace,sdrCounterPrim,Prim.initState,syncCount]
  | succ t ih =>
    have ht0 : t≤T := by omega
    simp only [sdrCountTrace,ih ht0,hx t ht0,sdrConst_load,sdrFeedbackLogical_bool]
    simpa [sdrCounterPrim,syncCount,ne_eq,decide_not] using
      sdr_counter_step D (syncCount D s t) (syncCount_lt D s t) (s t)

theorem sdrRelTrace_bool (D T t : ℕ) (x : ℕ → Option TV) (s : ℕ → Bool)
    (hx : ∀ u≤T, x u = some (syncTV (s u))) (ht : t≤T) :
    sdrRelTrace D x t = some (syncTV (decide (syncCount D s t=1))) := by
  simp [sdrRelTrace,sdrRelation,sdrConst_one,sdrCountTrace_bool D T x s hx t ht,
    Prim.evalComb,syncTV,TV.val,ofBits]
  norm_cast
  simp [eq_comm]

theorem sdrMuxTrace_bool (D T t : ℕ) (x : ℕ → Option TV) (s : ℕ → Bool)
    (hx : ∀ u≤T, x u = some (syncTV (s u))) (ht : t≤T) :
    sdrMuxTrace D x t = some (syncTV (syncOutput D s t)) := by
  simp only [sdrMuxTrace,sdrConst_select,hx t ht,sdrRelTrace_bool D T t x s hx ht]
  by_cases hD : D = 0 <;> cases hst : s t <;>
    by_cases hcnt : syncCount D s t = 1 <;>
    simp [Prim.evalComb,syncOutput,syncTV,hD,hst,hcnt]

/-- The actual runner follows the source countdown on a present Boolean input prefix. -/
theorem syncDelay_sem_value (D fuel T t : ℕ) (ins : Array SDRStream) (s : ℕ → Bool)
    (ht : t≤T)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none = some (syncTV (s u))) :
    ((Netlist.sem fuel (syncDelay "sync_delay" D) ins T)[0]?.bind (·[t]?)).getD none =
      some (syncTV (syncOutput D s t)) := by
  rw [syncDelay_sem_sample D fuel T t ins ht]
  apply sdrMuxTrace_bool D T t (sdrStageInput ins T) s
  · intro u hu
    simpa [sdrStageInput,sdrInput,show u<T+1 by omega] using hs u hu
  · exact ht

end Casper.Blocks
