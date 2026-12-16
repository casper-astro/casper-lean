/- Arithmetic and IEEE-754 binary64 boundary lemmas for the pinned triggered_counter encoding. -/
import Mathlib.Data.Nat.Log

namespace Casper.Blocks.TriggeredCounter

/-- Width of the public low-bit count slice for a resolved integer magnitude. -/
def countBits (L : Nat) : Nat := Nat.clog 2 L

/-- The half-modulus selected by the counter's most significant bit. -/
def capacity (L : Nat) : Nat := 2 ^ countBits L

/-- The unsigned counter has one more bit than the public count slice. -/
def modulus (L : Nat) : Nat := 2 * capacity L

/-- Source constant `2^(nextpow2(len)+1)-len` loaded on a trigger for nonnegative lengths. -/
def startCount (L : Nat) : Nat := modulus L - L

/-- The source expression `2^(nextpow2(len)+1)-len` over all resolved signed integers,
    before unsigned modular normalization by the Counter primitive. -/
def signedStart (len : Int) : Nat := ((modulus len.natAbs : Int) - len).toNat

/-- Independent countdown encoding: zero is idle; a positive remaining count
    is represented by the distance from unsigned wraparound. -/
def encodeRemaining (L r : Nat) : Nat := if r = 0 then 0 else modulus L - r

/-- Boolean most-significant-bit extraction. -/
def msb (L q : Nat) : Bool := q / capacity L % 2 == 1

/-- Exact IEEE-754 binary64 finite integer representability: `|z| = m * 2^e` with
    a 53-bit significand `m < 2^53` and bounded exponent `e ≤ 971` (so `|z| < 2^1024`). -/
def Binary64ExactInt (z : Int) : Prop :=
  ∃ m e : Nat, m < 2 ^ 53 ∧ e ≤ 971 ∧ z.natAbs = m * 2 ^ e

/-- Exact MATLAB binary64 correspondence predicate for `triggered_counter`:
    the resolved parameter `len`, the modulus `2^(nextpow2(len)+1)`, and the exact
    start expression `2^(nextpow2(len)+1) - len` are all exactly representable in
    IEEE-754 binary64 without significand rounding. -/
def Binary64ExactStart (len : Int) : Prop :=
  Binary64ExactInt len ∧
  Binary64ExactInt (modulus len.natAbs : Int) ∧
  Binary64ExactInt (signedStart len : Int)

/-- Concrete positive integer `len = 3 * 2^51 + 1 = 6,755,399,441,055,745` that is exact
    in IEEE-754 binary64 (`< 2^53`), yet whose exact start expression
    `2^54 - len = 5 * 2^51 - 1 = 11,258,999,068,426,239` lies strictly between `2^53` and
    `2^54` at an odd midpoint (ULP = 2) and rounds up by 1 under round-to-nearest-even. -/
def binary64CounterexampleLen : Int := 3 * 2 ^ 51 + 1

/-- The IEEE-754 binary64 round-to-nearest-even value `5 * 2^51 = 11,258,999,068,426,240`
    of `2^54 - binary64CounterexampleLen`. -/
def binary64CounterexampleRoundedStart : Nat := 5 * 2 ^ 51

/-- Concrete negative integer `len = -(2^51 + 1)` with `|len| ≤ 2^52` whose exact start
    `2^53 + 2^51 + 1` is odd above `2^53` and therefore also loses exactness in binary64,
    illustrating why the signed exactness bound is `|len| ≤ 2^51` whereas the nonnegative
    exactness bound is `0 ≤ len ≤ 2^52`. -/
def binary64NegativeCounterexampleLen : Int := -(2 ^ 51 + 1)

theorem capacity_pos (L : Nat) : 0 < capacity L := by
  exact Nat.pow_pos (by decide)

theorem length_le_capacity (L : Nat) : L ≤ capacity L := by
  exact Nat.le_pow_clog (by decide) L

theorem countBits_eq_zero_iff (L : Nat) : countBits L = 0 ↔ L ≤ 1 := by
  change Nat.clog 2 L = 0 ↔ L ≤ 1
  constructor
  · intro h
    have hle : Nat.clog 2 L ≤ 0 := by omega
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hle
    simpa using this
  · intro h
    have hle : Nat.clog 2 L ≤ 0 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by simpa using h)
    omega

theorem countBits_le_of_le_pow (L k : Nat) (h : L ≤ 2 ^ k) : countBits L ≤ k :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h

theorem countBits_eq_of_bounds (L k : Nat) (hlo : 2 ^ k < L) (hhi : L ≤ 2 ^ (k + 1)) :
    countBits L = k + 1 := by
  have hle : countBits L ≤ k + 1 := countBits_le_of_le_pow L (k + 1) hhi
  have hgt : k < countBits L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlo
  omega

theorem modulus_eq_pow (L : Nat) : modulus L = 2 ^ (countBits L + 1) := by
  simp [modulus, capacity, Nat.pow_succ, Nat.mul_comm]

theorem modulus_pos (L : Nat) : 0 < modulus L := by
  have := capacity_pos L
  unfold modulus
  omega

theorem magnitude_lt_modulus (a : Nat) : a < modulus a := by
  have h := length_le_capacity a
  have hp := capacity_pos a
  unfold modulus
  omega

theorem startCount_bounds (L : Nat) (hL : 0 < L) :
    capacity L ≤ startCount L ∧ startCount L < modulus L := by
  have := length_le_capacity L
  have := capacity_pos L
  unfold startCount modulus
  omega

/-- The Nat conversion never truncates a negative source start expression. -/
theorem signedStart_nonnegative (len : Int) : 0 ≤ (modulus len.natAbs : Int) - len := by
  have hlen : len ≤ (len.natAbs : Int) := Int.le_natAbs
  have hm := magnitude_lt_modulus len.natAbs
  omega

theorem signedStart_nat (L : Nat) : signedStart (L : Int) = startCount L := by
  simp only [signedStart, Int.natAbs_natCast, startCount]
  omega

theorem signedStart_neg (a : Nat) : signedStart (-(a : Int)) = modulus a + a := by
  simp only [signedStart, Int.natAbs_neg, Int.natAbs_natCast]
  omega

theorem signedStart_neg_mod (a : Nat) :
    signedStart (-(a : Int)) % modulus a = a := by
  rw [signedStart_neg]
  simp [Nat.mod_eq_of_lt (magnitude_lt_modulus a)]

@[simp] theorem encodeRemaining_zero (L : Nat) : encodeRemaining L 0 = 0 := by
  simp [encodeRemaining]

theorem encodeRemaining_initial (L : Nat) (hL : 0 < L) :
    encodeRemaining L L = startCount L := by
  simp [encodeRemaining, startCount, Nat.ne_of_gt hL]

theorem encodeRemaining_bounds (L r : Nat) (hr : 0 < r) (hrL : r ≤ L) :
    capacity L ≤ encodeRemaining L r ∧ encodeRemaining L r < modulus L := by
  have := length_le_capacity L
  have := capacity_pos L
  simp only [encodeRemaining, Nat.ne_of_gt hr, ite_false]
  unfold modulus
  omega

theorem encodeRemaining_lt_modulus (L r : Nat) (hrL : r ≤ L) :
    encodeRemaining L r < modulus L := by
  by_cases hr : r = 0
  · subst r
    simpa using modulus_pos L
  · exact (encodeRemaining_bounds L r (by omega) hrL).2

theorem msb_encodeRemaining (L r : Nat) (_hL : 0 < L) (hrL : r ≤ L) :
    msb L (encodeRemaining L r) = decide (0 < r) := by
  by_cases hr : r = 0
  · subst r
    simp [msb]
  · have hrpos : 0 < r := by omega
    obtain ⟨hlo, hhi⟩ := encodeRemaining_bounds L r hrpos hrL
    have hdiv : encodeRemaining L r / capacity L = 1 :=
      Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa [modulus] using hhi)
    simp [msb, hdiv, hrpos]

theorem low_encodeRemaining (L r : Nat) (_hL : 0 < L) (hrL : r ≤ L) :
    encodeRemaining L r % capacity L = if r = 0 then 0 else capacity L - r := by
  by_cases hr : r = 0
  · simp [hr]
  · have hrpos : 0 < r := by omega
    have hc := capacity_pos L
    have hLC := length_le_capacity L
    have hdecomp : encodeRemaining L r = capacity L + (capacity L - r) := by
      simp only [encodeRemaining, hr, ite_false]
      unfold modulus
      omega
    have hsmall : capacity L - r < capacity L := by omega
    simp [hdecomp, Nat.mod_eq_of_lt hsmall, hr]

theorem advance_encodeRemaining (L r : Nat) (hr : 0 < r) (hrL : r ≤ L) :
    (encodeRemaining L r + 1) % modulus L = encodeRemaining L (r - 1) := by
  have hLC := length_le_capacity L
  have hc := capacity_pos L
  have hm := modulus_pos L
  by_cases hr1 : r = 1
  · subst r
    have he : encodeRemaining L 1 + 1 = modulus L := by
      simp only [encodeRemaining, Nat.one_ne_zero, ite_false]
      omega
    simp [he]
  · have hpred : r - 1 ≠ 0 := by omega
    have hlt : encodeRemaining L r + 1 < modulus L := by
      simp only [encodeRemaining, Nat.ne_of_gt hr, ite_false]
      unfold modulus at *
      omega
    rw [Nat.mod_eq_of_lt hlt]
    simp only [encodeRemaining, Nat.ne_of_gt hr, hpred, ite_false]
    unfold modulus
    omega

/-- Every integer of magnitude at most `2^53` is exactly representable in IEEE-754 binary64. -/
theorem binary64ExactInt_of_le (z : Int) (h : z.natAbs ≤ 2 ^ 53) : Binary64ExactInt z := by
  by_cases hlt : z.natAbs < 2 ^ 53
  · exact ⟨z.natAbs, 0, hlt, by decide, by simp⟩
  · refine ⟨2 ^ 52, 1, by decide, by decide, ?_⟩
    omega

/-- Sufficient nonnegative bound: for `0 ≤ len ≤ 2^52`, the parameter `len`, the modulus
    `2^(nextpow2(len)+1)`, and the source start expression `2^(nextpow2(len)+1) - len`
    are all at most `2^53` and hence exact in IEEE-754 binary64. -/
theorem binary64ExactStart_of_nonneg_le (len : Int) (h0 : 0 ≤ len) (hhi : len ≤ 2 ^ 52) :
    Binary64ExactStart len := by
  have habs : len.natAbs ≤ 2 ^ 52 := by omega
  have hk : countBits len.natAbs ≤ 52 := countBits_le_of_le_pow len.natAbs 52 habs
  have hcap : capacity len.natAbs ≤ 2 ^ 52 := by
    unfold capacity
    exact Nat.pow_le_pow_right (by decide) hk
  have hmod : modulus len.natAbs ≤ 2 ^ 53 := by
    unfold modulus
    omega
  have hstart : signedStart len ≤ 2 ^ 53 := by
    unfold signedStart
    omega
  refine ⟨binary64ExactInt_of_le len (by omega),
          binary64ExactInt_of_le (modulus len.natAbs : Int) (by simpa using hmod),
          binary64ExactInt_of_le (signedStart len : Int) (by simpa using hstart)⟩

/-- Sufficient signed bound: for every integer `len` with `|len| ≤ 2^51`, the parameter
    `len`, the modulus `2^(nextpow2(len)+1)`, and `2^(nextpow2(len)+1) - len` are all
    strictly below `2^53` and hence exact in IEEE-754 binary64. -/
theorem binary64ExactStart_of_abs_le (len : Int) (h : len.natAbs ≤ 2 ^ 51) :
    Binary64ExactStart len := by
  have hk : countBits len.natAbs ≤ 51 := countBits_le_of_le_pow len.natAbs 51 h
  have hcap : capacity len.natAbs ≤ 2 ^ 51 := by
    unfold capacity
    exact Nat.pow_le_pow_right (by decide) hk
  have hmod : modulus len.natAbs ≤ 2 ^ 52 := by
    unfold modulus
    omega
  have hstart : signedStart len ≤ 2 ^ 53 := by
    unfold signedStart
    omega
  refine ⟨binary64ExactInt_of_le len (by omega),
          binary64ExactInt_of_le (modulus len.natAbs : Int) (by simp; omega),
          binary64ExactInt_of_le (signedStart len : Int) (by simpa using hstart)⟩

/-- No odd integer strictly greater than `2^53` is representable in IEEE-754 binary64. -/
theorem not_binary64ExactInt_of_odd_gt (n : Nat) (hgt : 2 ^ 53 < n) (hodd : n % 2 = 1) :
    ¬ Binary64ExactInt (n : Int) := by
  rintro ⟨m, e, hm, _, heq⟩
  simp only [Int.natAbs_natCast] at heq
  cases e with
  | zero =>
    simp at heq
    omega
  | succ e' =>
    have heven : n % 2 = 0 := by
      rw [heq, Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_mod_left _ 2
    omega

theorem countBits_binary64Counterexample :
    countBits binary64CounterexampleLen.natAbs = 53 := by
  apply countBits_eq_of_bounds binary64CounterexampleLen.natAbs 52
  · decide
  · decide

theorem countBits_binary64RoundedNeighbor :
    countBits (3 * 2 ^ 51) = 53 := by
  apply countBits_eq_of_bounds (3 * 2 ^ 51) 52
  · decide
  · decide

theorem countBits_binary64NegativeCounterexample :
    countBits binary64NegativeCounterexampleLen.natAbs = 52 := by
  apply countBits_eq_of_bounds binary64NegativeCounterexampleLen.natAbs 51
  · decide
  · decide

/-- Kernel-checked arithmetic proof of the `len = 3 * 2^51 + 1` IEEE-754 binary64
    counterexample: `len` itself is exact in binary64 (`< 2^53`), `nextpow2(len) = 53`,
    width is `54`, exact `2^54 - len = 11,258,999,068,426,239` is an odd midpoint in
    `(2^53, 2^54)` (ULP = 2) and therefore not representable in binary64, and its nearest
    even binary64 neighbor is `11,258,999,068,426,240 = exact + 1`, yielding a 1-clock
    shorter distance to wraparound (`6,755,399,441,055,744` vs `6,755,399,441,055,745`). -/
theorem binary64Counterexample_arithmetic :
    binary64CounterexampleLen = 6755399441055745 ∧
    Binary64ExactInt binary64CounterexampleLen ∧
    countBits binary64CounterexampleLen.natAbs = 53 ∧
    countBits binary64CounterexampleLen.natAbs + 1 = 54 ∧
    modulus binary64CounterexampleLen.natAbs = 2 ^ 54 ∧
    signedStart binary64CounterexampleLen = 11258999068426239 ∧
    2 ^ 53 < signedStart binary64CounterexampleLen ∧
    signedStart binary64CounterexampleLen < 2 ^ 54 ∧
    signedStart binary64CounterexampleLen % 2 = 1 ∧
    ¬ Binary64ExactStart binary64CounterexampleLen ∧
    binary64CounterexampleRoundedStart = signedStart binary64CounterexampleLen + 1 ∧
    binary64CounterexampleRoundedStart = 11258999068426240 ∧
    binary64CounterexampleRoundedStart = 2 * (5 * 2 ^ 50) ∧
    (5 * 2 ^ 50) % 2 = 0 ∧
    signedStart binary64CounterexampleLen - 1 = 2 * (5 * 2 ^ 50 - 1) ∧
    (5 * 2 ^ 50 - 1) % 2 = 1 ∧
    modulus binary64CounterexampleLen.natAbs - signedStart binary64CounterexampleLen = 6755399441055745 ∧
    modulus binary64CounterexampleLen.natAbs - binary64CounterexampleRoundedStart = 6755399441055744 := by
  have hcb := countBits_binary64Counterexample
  have hmod : modulus binary64CounterexampleLen.natAbs = 2 ^ 54 := by
    rw [modulus_eq_pow, hcb]
  have hlen : binary64CounterexampleLen = 6755399441055745 := by decide
  have hstart : signedStart binary64CounterexampleLen = 11258999068426239 := by
    unfold signedStart
    rw [hmod, hlen]
    decide
  have hnotExact : ¬ Binary64ExactStart binary64CounterexampleLen := by
    intro h
    have hodd : ¬ Binary64ExactInt (signedStart binary64CounterexampleLen : Int) :=
      not_binary64ExactInt_of_odd_gt (signedStart binary64CounterexampleLen)
        (by rw [hstart]; decide) (by rw [hstart])
    exact hodd h.2.2
  refine ⟨hlen, binary64ExactInt_of_le _ (by decide), hcb, by omega, hmod, hstart,
    by rw [hstart]; decide, by rw [hstart]; decide, by rw [hstart], hnotExact,
    by rw [hstart]; decide, by decide, by decide, by decide,
    by rw [hstart], by decide,
    by rw [hmod, hstart], by rw [hmod]; decide⟩

/-- Negative counterexample with `|len| = 2^51 + 1 ≤ 2^52`: `len` is exact in binary64,
    yet `2^53 - len = 2^53 + 2^51 + 1` is odd above `2^53` and therefore not exact in binary64. -/
theorem binary64NegativeCounterexample_not_exact :
    Binary64ExactInt binary64NegativeCounterexampleLen ∧
    countBits binary64NegativeCounterexampleLen.natAbs = 52 ∧
    signedStart binary64NegativeCounterexampleLen = 2 ^ 53 + 2 ^ 51 + 1 ∧
    ¬ Binary64ExactStart binary64NegativeCounterexampleLen := by
  have hcb := countBits_binary64NegativeCounterexample
  have hmod : modulus binary64NegativeCounterexampleLen.natAbs = 2 ^ 53 := by
    rw [modulus_eq_pow, hcb]
  have hstart : signedStart binary64NegativeCounterexampleLen = 2 ^ 53 + 2 ^ 51 + 1 := by
    unfold signedStart
    rw [hmod]
    decide
  have hnotExact : ¬ Binary64ExactStart binary64NegativeCounterexampleLen := by
    intro h
    have hodd : ¬ Binary64ExactInt (signedStart binary64NegativeCounterexampleLen : Int) :=
      not_binary64ExactInt_of_odd_gt (signedStart binary64NegativeCounterexampleLen)
        (by rw [hstart]; decide) (by rw [hstart])
    exact hodd h.2.2
  exact ⟨binary64ExactInt_of_le _ (by decide), hcb, hstart, hnotExact⟩

end Casper.Blocks.TriggeredCounter
