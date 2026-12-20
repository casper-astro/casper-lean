/- Discharged arithmetic and primitive obligations for pulse_ext. -/
import CasperLean.Blocks.PulseExtRunProofs
import CasperLean.Blocks.PulseExtSpec
import CasperLean.Blocks.PulseExt
import CasperLean.Blocks.EdgeDetectProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

theorem pulseExtLimit_lt (w L : ℕ) : pulseExtLimit w L < 2^w := by
  have hp : 0 < (2:ℕ)^w := pow_pos (by decide) _
  have hm := min_le_right L (2^w-1)
  unfold pulseExtLimit
  omega

theorem pulseExtLimit_exact (w L : ℕ) (h : L < 2^w) : pulseExtLimit w L = L := by
  unfold pulseExtLimit
  omega

theorem pulseExtWidth_fits (n : ℕ) : n < 2^pulseExtWidth n := by
  by_cases hn : n=0
  · simp [pulseExtWidth,hn]
  · simp only [pulseExtWidth,hn,↓reduceIte]
    simpa [Nat.log2_eq_log_two,Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)

/-- The width is the least natural width that contains the integer mask value,
including the literal zero-width boundary. -/
theorem pulseExtWidth_minimal (n w : ℕ) (h : n < 2^w) : pulseExtWidth n ≤ w := by
  by_cases hn : n=0
  · simp [pulseExtWidth,hn]
  · unfold pulseExtWidth
    simp only [hn,↓reduceIte]
    have hlog : Nat.log 2 n < w := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr h
    rw [Nat.log2_eq_log_two]
    omega

/-- Exact integer form of the source mask expression `ceil(log2(pulse_len+1))`:
the resolved width is Mathlib's ceiling logarithm `Nat.clog 2 (n+1)` for every
natural `n`, including zero. Binary64 evaluation remains an external boundary. -/
theorem pulseExtWidth_eq_clog (n : ℕ) : pulseExtWidth n = Nat.clog 2 (n+1) := by
  apply le_antisymm
  · apply pulseExtWidth_minimal
    have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
    omega
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (pulseExtWidth_fits n)

/-- Constant saturation is proved, including arbitrary oversize constants and
the zero-width model case; no fitting-constant hypothesis is hidden. -/
theorem pulseExtConstant_value (w L : ℕ) :
    (pulseExtConstant w L).evalComb [] = some ⟨{w:=w},pulseExtLimit w L⟩ := by
  have hp : 0 < (2:ℕ)^w := pow_pos (by decide) _
  have hcast : ((2^w-1:ℕ):ℤ) = (2:ℤ)^w-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_pow]
    norm_num
  have hK : (pulseExtLimit w L : ℤ) = min (L:ℤ) ((2:ℤ)^w-1) := by
    simp [pulseExtLimit,Nat.cast_min,hcast]
  have hfit : fit .saturate false w (L:ℤ) = (pulseExtLimit w L:ℤ) := by
    simp only [fit,lo,hi,Bool.false_eq_true,↓reduceIte]
    rw [hK]
    have hpZ : (0:ℤ) < 2^w := by positivity
    omega
  have hk : (pulseExtLimit w L:ℤ) < (2:ℤ)^w := by
    exact_mod_cast pulseExtLimit_lt w L
  simp [pulseExtConstant,Prim.evalComb,hfit,toBits,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hk]

theorem pulseExt_compare_gate (w L c : ℕ) (a : Bool) :
    (do
      let k ← (pulseExtConstant w L).evalComb []
      let r ← (Prim.relational "a!=b" 0).evalComb [⟨{w:=w},c⟩,k]
      pulseExtGate.evalComb [edgeBit a, r]) =
      some (edgeBit (a && decide (c ≠ pulseExtLimit w L))) := by
  rw [pulseExtConstant_value]
  by_cases hc : c = pulseExtLimit w L <;> cases a <;>
    simp [Prim.evalComb, pulseExtGate, edgeBit, TV.val, ofBits, hc]

/-- Exact finite-width primitive update. The reachable-count invariant proves
that increment never wraps; reset wins even when the feedback enable is low. -/
theorem pulseExtCounter_step (w K c : ℕ) (a : Bool) (hK : K < 2^w) (hc : c ≤ K)
    (hunarmed : a = false → c = 0) (v : TV) :
    (pulseExtCounter w).stepState (some ⟨{w:=w},c⟩)
      [some v, some (edgeBit (a && decide (c ≠ K)))] =
      some ⟨{w:=w}, if v.bits % 2 = 1 then 0 else if a then min (c+1) K else 0⟩ := by
  by_cases hr : v.bits % 2 = 1
  · simp [pulseExtCounter, Prim.stepState, edgeBit, hr]
  · cases a
    · have hc0 := hunarmed rfl
      subst c
      simp [pulseExtCounter, Prim.stepState, edgeBit, hr]
    · by_cases he : c=K
      · subst c
        simp [pulseExtCounter, Prim.stepState, edgeBit, hr]
      · have hm : (c+1) % 2^w = c+1 := Nat.mod_eq_of_lt (by omega)
        have hmin : min (c+1) K = c+1 := by omega
        simp [pulseExtCounter, Prim.stepState, edgeBit, hr, he, hm, hmin]

def pulseExtDecodedEvent (edge : ℕ → Option TV) (t : ℕ) : Bool :=
  ((edge t).map fun v => decide (v.bits % 2 = 1)).getD false

/-- Presence is a prefix property, independent of the counter execution.
Missing or ill-typed child samples poison the modeled state at the next clock. -/
def pulseExtHealthy (edge : ℕ → Option TV) (t : ℕ) : Bool :=
  (List.range t).all fun u => (edge u).isSome

theorem pulseExtHealthy_succ (edge : ℕ → Option TV) (t : ℕ) :
    pulseExtHealthy edge (t+1) = (pulseExtHealthy edge t && (edge t).isSome) := by
  simp [pulseExtHealthy,List.range_succ]

theorem pulseExtHealthy_iff (edge : ℕ → Option TV) (t : ℕ) :
    pulseExtHealthy edge t = true ↔ ∀ u, u < t → (edge u).isSome = true := by
  simp [pulseExtHealthy,List.all_eq_true]

@[simp] theorem pulseExtOne_eval : pulseExtOne.evalComb [] = some (edgeBit true) := by
  decide

theorem pulseExtActiveTrace_optional (t : ℕ) (edge : ℕ → Option TV) :
    pulseExtActiveTrace edge t =
      if pulseExtHealthy edge t then
        some (edgeBit (pulseExtArmed (pulseExtDecodedEvent edge) t))
      else none := by
  induction t with
  | zero =>
    simp [pulseExtActiveTrace, pulseExtActive, Prim.initState, edgeBit, toBits,
      pulseExtArmed, pulseExtHealthy]
  | succ t ih =>
    rw [pulseExtActiveTrace, ih, pulseExtHealthy_succ]
    cases hh : pulseExtHealthy edge t
    · simp [pulseExtActive, Prim.stepState]
    · cases he : edge t with
      | none => simp [pulseExtActive, Prim.stepState]
      | some v =>
        simp only [↓reduceIte, Bool.true_and, Option.isSome_some]
        by_cases hv : v.bits % 2 = 1 <;>
          cases ha : pulseExtArmed (pulseExtDecodedEvent edge) t <;>
          simp [pulseExtActive, Prim.stepState, pulseExtArmed, pulseExtDecodedEvent,
            edgeBit, he, hv, ha]

/-- All optional reset streams, including arbitrary metadata and missing samples. -/
theorem pulseExtCountTrace_optional (w L t : ℕ) (edge : ℕ → Option TV) :
    pulseExtCountTrace w L edge t =
      if pulseExtHealthy edge t then
        some ⟨{w:=w},pulseExtCount (pulseExtLimit w L) (pulseExtDecodedEvent edge) t⟩
      else none := by
  unfold pulseExtCountTrace
  induction t with
  | zero => simp [pulseExtCountStepTrace,pulseExtCounter,Prim.initState,pulseExtCount,pulseExtHealthy]
  | succ t ih =>
    rw [pulseExtCountStepTrace, ih, pulseExtActiveTrace_optional t edge, pulseExtHealthy_succ]
    cases hh : pulseExtHealthy edge t
    · simp [pulseExtCounter, Prim.stepState]
    · simp only [↓reduceIte, Bool.true_and, Option.bind_eq_bind, Option.bind_some]
      have hcmp := pulseExt_compare_gate w L
        (pulseExtCount (pulseExtLimit w L) (pulseExtDecodedEvent edge) t)
        (pulseExtArmed (pulseExtDecodedEvent edge) t)
      simp only [Option.bind_eq_bind] at hcmp
      rw [hcmp]
      cases he : edge t with
      | none => simp [pulseExtCounter, Prim.stepState]
      | some v =>
        rw [pulseExtCounter_step w (pulseExtLimit w L) _ _ (pulseExtLimit_lt w L)
          (pulseExtCount_bound _ _ t) (pulseExtCount_zero_when_unarmed _ _ t) v]
        simp [pulseExtCount, pulseExtDecodedEvent, he]

theorem pulseExtOutputTrace_optional (w L t : ℕ) (edge : ℕ → Option TV) :
    pulseExtOutputTrace w L edge t =
      if pulseExtHealthy edge t then
        some (edgeBit (pulseExtLevel (pulseExtLimit w L) (pulseExtDecodedEvent edge) t))
      else none := by
  unfold pulseExtOutputTrace pulseExtOutputStepTrace
  change (do
    let a ← pulseExtActiveTrace edge t
    let c ← pulseExtCountTrace w L edge t
    let k ← (pulseExtConstant w L).evalComb []
    let r ← (Prim.relational "a!=b" 0).evalComb [c, k]
    pulseExtGate.evalComb [a, r]) = _
  rw [pulseExtActiveTrace_optional, pulseExtCountTrace_optional]
  cases hh : pulseExtHealthy edge t
  · simp
  · simp only [↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    have hcmp := pulseExt_compare_gate w L
      (pulseExtCount (pulseExtLimit w L) (pulseExtDecodedEvent edge) t)
      (pulseExtArmed (pulseExtDecodedEvent edge) t)
    simp only [Option.bind_eq_bind] at hcmp
    rw [hcmp, pulseExtCount_level]

theorem pulseExtActiveTrace_congr (t : ℕ) (a b : ℕ → Option TV)
    (h : ∀ u, u < t → a u = b u) :
    pulseExtActiveTrace a t = pulseExtActiveTrace b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pulseExtActiveTrace]
    rw [ih (fun u hu => h u (by omega)), h t (by omega)]

theorem pulseExtCountTrace_congr (w L t : ℕ) (a b : ℕ → Option TV)
    (h : ∀ u, u < t → a u = b u) :
    pulseExtCountTrace w L a t = pulseExtCountTrace w L b t := by
  unfold pulseExtCountTrace
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pulseExtCountStepTrace]
    rw [ih (fun u hu => h u (by omega)),
      pulseExtActiveTrace_congr t a b (fun u hu => h u (by omega)),
      h t (by omega)]

theorem pulseExtOutputTrace_congr (w L t : ℕ) (a b : ℕ → Option TV)
    (h : ∀ u, u < t → a u = b u) :
    pulseExtOutputTrace w L a t = pulseExtOutputTrace w L b t := by
  unfold pulseExtOutputTrace pulseExtOutputStepTrace
  change (do
    let act ← pulseExtActiveTrace a t
    let c ← pulseExtCountTrace w L a t
    let k ← (pulseExtConstant w L).evalComb []
    let r ← (Prim.relational "a!=b" 0).evalComb [c, k]
    pulseExtGate.evalComb [act, r]) = _
  rw [pulseExtActiveTrace_congr t a b h, pulseExtCountTrace_congr w L t a b h]
  rfl

theorem pulseExtDecodedEvent_bool (events : ℕ → Bool) :
    pulseExtDecodedEvent (fun t => some (edgeBit (events t))) = events := by
  funext t
  cases h : events t <;> simp [pulseExtDecodedEvent,edgeBit,h]

theorem pulseExtHealthy_bool (events : ℕ → Bool) (t : ℕ) :
    pulseExtHealthy (fun u => some (edgeBit (events u))) t = true := by
  simp [pulseExtHealthy]

theorem pulseExtOutputTrace_bool (w L t : ℕ) (events : ℕ → Bool) :
    pulseExtOutputTrace w L (fun u => some (edgeBit (events u))) t =
      some (edgeBit (pulseExtLevel (pulseExtLimit w L) events t)) := by
  rw [pulseExtOutputTrace_optional,pulseExtHealthy_bool,pulseExtDecodedEvent_bool]
  rfl

end Casper.Blocks
