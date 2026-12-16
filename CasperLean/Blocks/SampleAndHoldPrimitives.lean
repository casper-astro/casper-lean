/- Arithmetic and shared-primitive obligations for the complete sample_and_hold
model. In particular, no fitting-constant or child-correctness hypothesis is
assumed, and the zero-width model boundary is retained. -/
import CasperLean.Blocks.SampleAndHoldModel

namespace Casper.SampleAndHold
open Casper.HW Casper.Fixed

@[simp] theorem bit_type (b : Bool) : (bit b).ty = boolTy := rfl

@[simp] theorem low_bit (b : Bool) : low (bit b) = b := by
  cases b <;> rfl

theorem bit_canonical (b : Bool) : (bit b).bits < 2 ^ (bit b).ty.w := by
  cases b <;> decide

@[simp] theorem countTV_value (c : Config) (n : ℕ) : (countTV c n).val = (n : ℤ) := by
  simp [countTV, TV.val, ofBits]

theorem capacity_pos (c : Config) : 0 < (2 : ℕ) ^ c.width := by
  positivity

theorem limit_le_max (c : Config) : limit c ≤ 2 ^ c.width - 1 := by
  have h : max (0 : ℤ) (min (((2 ^ c.width : ℕ) - 1 : ℕ) : ℤ) c.raw) ≤
      (((2 ^ c.width : ℕ) - 1 : ℕ) : ℤ) := by
    omega
  simpa [limit] using Int.toNat_le_toNat h

theorem limit_lt_capacity (c : Config) : limit c < 2 ^ c.width := by
  have hp := capacity_pos c
  have hl := limit_le_max c
  omega

theorem period_pos (c : Config) : 0 < period c := by
  simp [period]

theorem period_le_capacity (c : Config) : period c ≤ 2 ^ c.width := by
  have hl := limit_lt_capacity c
  unfold period
  omega

theorem limit_of_nonpositive (c : Config) (h : c.raw ≤ 0) : limit c = 0 := by
  have hm : min (((2 ^ c.width : ℕ) - 1 : ℕ) : ℤ) c.raw ≤ 0 := by
    omega
  simp [limit]; exact Or.inr h

theorem limit_of_negative (c : Config) (h : c.raw < 0) : limit c = 0 :=
  limit_of_nonpositive c (le_of_lt h)

theorem limit_of_large (c : Config)
    (h : (((2 ^ c.width : ℕ) - 1 : ℕ) : ℤ) ≤ c.raw) :
    limit c = 2 ^ c.width - 1 := by
  have hpos : (1 : ℕ) ≤ 2 ^ c.width := Nat.one_le_two_pow
  have hpow : ((2 ^ c.width : ℕ) : ℤ) = (2 : ℤ) ^ c.width := by push_cast; rfl
  simp [limit]
  rw [min_eq_left (by omega), max_eq_right (by omega)]
  omega

theorem limit_of_bounds (c : Config) (h0 : 0 ≤ c.raw)
    (hmax : c.raw ≤ (((2 ^ c.width : ℕ) - 1 : ℕ) : ℤ)) :
    limit c = c.raw.toNat := by
  have hpos : (1 : ℕ) ≤ 2 ^ c.width := Nat.one_le_two_pow
  have hpow : ((2 ^ c.width : ℕ) : ℤ) = (2 : ℤ) ^ c.width := by push_cast; rfl
  simp [limit]
  rw [min_eq_right (by omega), max_eq_right h0]

theorem zero_width_limit (c : Config) (h : c.width = 0) : limit c = 0 := by
  have hl := limit_lt_capacity c
  simp only [h, pow_zero] at hl
  omega

theorem zero_width_period (c : Config) (h : c.width = 0) : period c = 1 := by
  simp [period, zero_width_limit c h]

/-- The entire signed integer mask domain is partitioned without silently
discarding zero or negative inputs. The error text is the Lean adapter's. -/
theorem resolve_positive (p : ℤ) (hp : 0 < p) :
    resolve p = .ok ⟨Nat.clog 2 p.toNat, p - 1⟩ := by
  simp [resolve, hp]

theorem resolve_nonpositive (p : ℤ) (hp : p ≤ 0) :
    resolve p = .error "sample_and_hold: period logarithm has no finite real unsigned width" := by
  simp [resolve, not_lt.mpr hp]

theorem generate_positive (p : ℤ) (hp : 0 < p) :
    generate p = .ok (drawing ⟨Nat.clog 2 p.toNat, p - 1⟩) := by
  simp [generate, resolve, hp, Except.map]

theorem generate_nonpositive (p : ℤ) (hp : p ≤ 0) :
    generate p = .error "sample_and_hold: period logarithm has no finite real unsigned width" := by
  simp [generate, resolve, not_lt.mpr hp, Except.map]

theorem resolve_ok_iff (p : ℤ) (c : Config) :
    resolve p = .ok c ↔ 0 < p ∧ c = ⟨Nat.clog 2 p.toNat, p - 1⟩ := by
  by_cases hp : 0 < p <;> simp [resolve, hp, eq_comm]

theorem resolve_error_iff (p : ℤ) :
    resolve p = .error "sample_and_hold: period logarithm has no finite real unsigned width" ↔
      p ≤ 0 := by
  by_cases hp : 0 < p <;> simp [resolve, hp] <;> omega

theorem resolve_exhaustive (p : ℤ) :
    (0 < p ∧ resolve p = .ok ⟨Nat.clog 2 p.toNat, p - 1⟩) ∨
    (p ≤ 0 ∧ resolve p =
      .error "sample_and_hold: period logarithm has no finite real unsigned width") := by
  by_cases hp : 0 < p
  · exact Or.inl ⟨hp, resolve_positive p hp⟩
  · exact Or.inr ⟨by omega, resolve_nonpositive p (by omega)⟩

theorem resolved_limit (p : ℤ) (hp : 0 < p) :
    limit ⟨Nat.clog 2 p.toNat, p - 1⟩ = p.toNat - 1 := by
  have hcap := Nat.le_pow_clog (by decide : 1 < 2) p.toNat
  rw [limit_of_bounds _ (by dsimp; omega) (by dsimp; omega)]
  dsimp
  omega

theorem resolved_period (p : ℤ) (hp : 0 < p) :
    period ⟨Nat.clog 2 p.toNat, p - 1⟩ = p.toNat := by
  rw [period, resolved_limit p hp]
  omega

theorem resolved_config_period (p : ℤ) (c : Config) (h : resolve p = .ok c) :
    period c = p.toNat := by
  obtain ⟨hp, rfl⟩ := (resolve_ok_iff p c).mp h
  exact resolved_period p hp

theorem resolved_config_width (p : ℤ) (c : Config) (h : resolve p = .ok c) :
    c.width = Nat.clog 2 p.toNat := by
  obtain ⟨_, rfl⟩ := (resolve_ok_iff p c).mp h
  rfl

theorem resolved_config_raw (p : ℤ) (c : Config) (h : resolve p = .ok c) :
    c.raw = p - 1 := by
  obtain ⟨_, rfl⟩ := (resolve_ok_iff p c).mp h
  rfl

/-- The resolved width is exactly the ceiling logarithm, including period one;
it is the least natural width containing all counts below the period. -/
theorem resolved_width_minimal (p : ℤ) (c : Config) (h : resolve p = .ok c) (w : ℕ) :
    c.width ≤ w ↔ p.toNat ≤ 2 ^ w := by
  obtain ⟨_, rfl⟩ := (resolve_ok_iff p c).mp h
  exact Nat.clog_le_iff_le_pow (by decide : 1 < 2)

theorem resolved_width_positive (p : ℤ) (c : Config) (h : resolve p = .ok c)
    (hp : 1 < p) : 0 < c.width := by
  obtain ⟨_, rfl⟩ := (resolve_ok_iff p c).mp h
  exact Nat.clog_pos (by decide : 1 < 2) (by omega)

theorem resolve_one : resolve 1 = .ok ⟨0, 0⟩ := by
  norm_num [resolve]

theorem period_one : period ⟨0, 0⟩ = 1 := by
  exact zero_width_period _ rfl

/-- The source Constant's saturation is discharged for arbitrary integer raw
values and every natural width; wrapping its already-fitted value is inert. -/
theorem constant_primitive (c : Config) :
    (constantPrim c).evalComb [] = some (countTV c (limit c)) := by
  have hp := capacity_pos c
  have hcast : (((2 ^ c.width : ℕ) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ c.width - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow]
    norm_num
  have hlim : (limit c : ℤ) = max 0 (min ((2 : ℤ) ^ c.width - 1) c.raw) := by
    unfold limit
    rw [hcast]
    exact Int.toNat_of_nonneg (le_max_left _ _)
  have hfit : fit .saturate false c.width c.raw = (limit c : ℤ) := by
    simp only [fit, lo, hi, Bool.false_eq_true, ↓reduceIte]
    exact hlim.symm
  have hlt : (limit c : ℤ) < (2 : ℤ) ^ c.width := by
    exact_mod_cast limit_lt_capacity c
  simp [constantPrim, Prim.evalComb, countTV, hfit, toBits,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]

theorem compare_primitive (c : Config) (n : ℕ) :
    (Prim.relational "a>=b" 0).evalComb [countTV c n, countTV c (limit c)] =
      some (bit (decide (limit c ≤ n))) := by
  simp [Prim.evalComb, countTV, bit, boolTy, TV.val, ofBits]

/-- All optional sync values are covered, including noncanonical bits and
metadata mismatch. A Boolean-typed wire is read through its low bit. -/
theorem or_primitive (b : Bool) (s : Option TV) :
    (do let s ← s; (Prim.logical .or 2 0).evalComb [bit b, s]) =
      (do let s ← s; if s.ty = boolTy then some (bit (low s || b)) else none) := by
  cases s with
  | none => rfl
  | some s =>
    cases b <;> simp [Prim.evalComb, bit, boolTy, low, List.range_succ]

theorem gate_primitive (c : Config) (q : Option ℕ) (s : Option TV) :
    (do
      let n ← q.map (countTV c)
      let k ← (constantPrim c).evalComb []
      let cmp ← (Prim.relational "a>=b" 0).evalComb [n, k]
      let s ← s
      (Prim.logical .or 2 0).evalComb [cmp, s]) =
      (wordTriggerAt c q s).map bit := by
  cases q with
  | none => rfl
  | some n =>
    simp [Option.map_some, Option.bind_some, constant_primitive, compare_primitive]
    have hor := or_primitive (decide (limit c ≤ n)) s
    simp only [Option.bind_eq_bind] at hor
    rw [hor]
    cases s with
    | none => rfl
    | some s =>
      by_cases hs : s.ty = boolTy <;> simp [wordTriggerAt, hs]

/-- Counter reset, absence propagation, and modular increment follow directly
from the shared stateful primitive, with no internal correctness hypothesis. -/
theorem counter_primitive (c : Config) (q : Option ℕ) (s : Option TV) :
    (counterPrim c).stepState (q.map (countTV c)) [(wordTriggerAt c q s).map bit] =
      (wordNextCount c q s).map (countTV c) := by
  cases q with
  | none => simp [counterPrim, Prim.stepState, wordNextCount]
  | some n =>
    cases ht : wordTriggerAt c (some n) s with
    | none => simp [counterPrim, Prim.stepState, wordNextCount, ht]
    | some b =>
      cases b <;> simp [counterPrim, Prim.stepState, wordNextCount, ht, bit, boolTy, countTV]

/-- The enabled register copies payload metadata and bits without arithmetic;
even a disabled update still requires present data under the core convention. -/
theorem register_primitive (q d : Option TV) (e : Option Bool) :
    (Prim.regRE false true 0).stepState q [d, e.map bit] = wordNextHeld q d e := by
  cases q with
  | none => rfl
  | some q =>
    cases d with
    | none => rfl
    | some d =>
      cases e with
      | none => simp [Prim.stepState, wordNextHeld]
      | some e =>
        cases e <;> simp [Prim.stepState, wordNextHeld, bit, boolTy]

theorem register_init (d : Option TV) (rest : List (Option TV)) :
    (Prim.regRE false true 0).initState (d :: rest) = d.map zeroLike := by
  cases d <;> simp [Prim.initState, zeroLike, toBits]

end Casper.SampleAndHold
