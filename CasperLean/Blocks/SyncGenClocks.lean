/- Clock selection on evaluated numbers. Rationals represent exact binary values.
   The single path uses exact period comparisons at three scales, avoiding
   double rounding of the endpoints of the rounding interval. -/
import CasperLean.Blocks.SyncGenReorder

namespace Casper.Blocks.SyncGen.Frontend

/-- For nonzero x, find the binade from the leading bits of its numerator and
denominator. The exponent at zero is immaterial to the rounded value. -/
def exponent (x : ℚ) : Int :=
  let e := (x.num.natAbs.log2 : Int) - x.den.log2
  if |x| < (2 : ℚ) ^ e then e - 1 else e

/-- Characterize the exponent by the unique half-open power-of-two interval
containing the magnitude, independently of the numerator/denominator algorithm. -/
theorem exponent_iff (x : ℚ) (hx : x ≠ 0) (k : Int) :
    exponent x = k ↔ (2 : ℚ)^k ≤ |x| ∧ |x| < (2 : ℚ)^(k + 1) := by
  have bounds (n : Nat) (hn : n ≠ 0) :
      (2 : ℚ)^n.log2 ≤ n ∧ (n : ℚ) < 2^(n.log2 + 1) := by
    exact_mod_cast And.intro (Nat.log2_self_le hn) (Nat.lt_log2_self (n := n))
  obtain ⟨nl, nu⟩ := bounds x.num.natAbs (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx))
  obtain ⟨dl, du⟩ := bounds x.den x.den_pos.ne'
  have mag : |x| = (x.num.natAbs : ℚ) / x.den := by
    conv => lhs; rw [← x.num_div_den, abs_div]
    rw [abs_of_pos (by exact_mod_cast x.den_pos : (0 : ℚ) < x.den),
        ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  let e := (x.num.natAbs.log2 : Int) - x.den.log2
  have lo : (2 : ℚ)^(e - 1) ≤ |x| := by
    rw [mag, show e - 1 = (x.num.natAbs.log2 : Int) - ↑(x.den.log2 + 1) by
      dsimp [e]; omega, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    exact div_le_div₀ (by positivity) nl (by exact_mod_cast x.den_pos) du.le
  have hi : |x| < (2 : ℚ)^(e + 1) := by
    rw [mag, show e + 1 = (↑(x.num.natAbs.log2 + 1) : Int) - x.den.log2 by
      dsimp [e]; omega, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    exact div_lt_div₀ nu dl (by positivity) (by positivity)
  have h : (2 : ℚ)^(exponent x) ≤ |x| ∧ |x| < (2 : ℚ)^(exponent x + 1) := by
    unfold exponent
    dsimp only
    split
    · rw [sub_add_cancel]
      exact ⟨lo, by assumption⟩
    · exact ⟨le_of_not_gt (by assumption), hi⟩
  constructor
  · rintro rfl
    exact h
  · rintro ⟨l, u⟩
    have mono := zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)
    have upper := mono.lt_iff_lt.mp (lt_of_le_of_lt h.1 u)
    have lower := mono.lt_iff_lt.mp (lt_of_le_of_lt l h.2)
    omega

def nearestEven (x : ℚ) : Int :=
  let n := ⌊x⌋
  if x - n < 1/2 ∨ (x - n = 1/2 ∧ n % 2 = 0) then n else n + 1

/-- Binary64 round-to-nearest with gradual underflow. A nonfinite product
is represented by zero, an absorbing rejection value in this product chain. -/
def binary64 (x : ℚ) : ℚ :=
  if x.den = 1 ∧ |x| ≤ 2^53 then x
  else
    let step := (2 : ℚ) ^ (max (-1022) (exponent x) - 52)
    let z := (nearestEven (x / step) : ℚ) * step
    if |z| < 2^1024 then z else 0

theorem binary64_int (z : Int) (h : |z| ≤ 2^53) : binary64 z = z := by
  have h' : |(z : ℚ)| ≤ 2^53 := by exact_mod_cast h
  simp [binary64, h']

theorem nearest_even_contract (x : ℚ) :
    |x - nearestEven x| ≤ 1/2 ∧ (|x - nearestEven x| = 1/2 → nearestEven x % 2 = 0) := by
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  unfold nearestEven
  dsimp only
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr lo)]
    rcases h with h | h
    · exact ⟨h.le, fun e => (h.ne e).elim⟩
    · exact ⟨h.1.le, fun _ => h.2⟩
  · rename_i h
    push Not at h
    rw [Int.cast_add, Int.cast_one, abs_of_neg (by linarith)]
    refine ⟨by linarith [h.1], fun e => ?_⟩
    have hn := h.2 (by linarith)
    omega

/-- The binary64 grid is determined by magnitude alone. The integer multiple
is nearest with even ties, including the subnormal grid. Overflow maps to the
product chain's rejection sentinel. -/
theorem binary64_rounding (x : ℚ) (k : Int)
    (lo : (2 : ℚ)^k ≤ |x|) (hi : |x| < (2 : ℚ)^(k + 1)) :
    let u := (2 : ℚ)^(max (-1022) k - 52)
    ∃ n : Int, |x / u - n| ≤ 1/2 ∧ (|x / u - n| = 1/2 → n % 2 = 0) ∧
      binary64 x = if |(n : ℚ) * u| < 2^1024 then (n : ℚ) * u else 0 := by
  have hx : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (zpow_pos (by norm_num) _) lo)
  have he := (exponent_iff x hx k).mpr ⟨lo, hi⟩
  let u := (2 : ℚ)^(max (-1022) k - 52)
  have hu : 0 < u := zpow_pos (by norm_num) _
  unfold binary64
  rw [he]
  split
  · rename_i h
    -- Even the exact-integer fast path lies on this grid. At k = 53
    -- only the two signed endpoints qualify, and their spacing is two.
    have grid : ∃ n : Int, x / u = (n : ℚ) := by
      by_cases hk : k ≤ 52
      · let m := 52 - max (-1022) k
        refine ⟨x.num * 2^m.toNat, ?_⟩
        have num := x.num_div_den
        rw [h.1, Nat.cast_one, div_one] at num
        have step : u = ((2 : ℚ)^m.toNat)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by unfold m; omega), ← zpow_neg]
          unfold u m
          rw [neg_sub]
        rw [step, div_inv_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, num]
      · have hk' : k = 53 := by
          have m := zpow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)
          have le : k ≤ 53 := m.le_iff_le.mp (lo.trans (by exact_mod_cast h.2))
          omega
        subst hk'
        have eq : |x| = 2^53 := le_antisymm h.2 (by exact_mod_cast lo)
        rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 2^53)).mp eq with e | e
        · exact ⟨2^52, by norm_num [u, e]⟩
        · exact ⟨-(2^52), by norm_num [u, e]⟩
    obtain ⟨n, hn⟩ := grid
    have prod := (div_eq_iff hu.ne').mp hn
    refine ⟨n, ?_, ?_, ?_⟩
    · rw [hn]
      norm_num
    · rw [hn]
      norm_num
    · rw [← prod, ite_eq_left (lt_of_le_of_lt h.2 (pow_lt_pow_right₀ (by norm_num) (by decide)))]
  · exact ⟨nearestEven (x / u), (nearest_even_contract _).1, (nearest_even_contract _).2, rfl⟩

/-- Positive ordinary double result. round breaks half-integer ties upward. -/
def ordinary (x : ℚ) : Option Int :=
  let n := ⌊x + 1/2⌋
  if |x - n| ≤ 4 * (2 : ℚ)^(-52 : Int) * x then some n else none

theorem ordinary_iff (x : ℚ) (n : Int) :
    ordinary x = some n ↔
    (n : ℚ) - 1/2 ≤ x ∧ x < (n : ℚ) + 1/2 ∧
      |x - n| ≤ x / 1125899906842624 := by
  have tol : 4 * (2 : ℚ)^(-52 : Int) * x = x / 1125899906842624 := by
    norm_num; ring
  have near : ⌊x + 1/2⌋ = n ↔ (n : ℚ) - 1/2 ≤ x ∧ x < (n : ℚ) + 1/2 := by
    rw [Int.floor_eq_iff]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  simp only [ordinary, tol]
  split
  · rename_i h
    constructor
    · intro e
      cases e
      exact ⟨(near.mp rfl).1, (near.mp rfl).2, h⟩
    · exact fun h => congrArg some (near.mpr ⟨h.1, h.2.1⟩)
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun v => h (by rw [near.mpr ⟨v.1, v.2.1⟩]; exact v.2.2)

/-- Endpoints are exact periods, after multiplication by all factors. -/
def singleClocks (center lo hi : ℚ) (oddBit : Bool) : Option Int :=
  if center = (⌊center⌋ : ℚ) then some ⌊center⌋
  else
    let first := if oddBit then ⌊lo⌋ + 1 else ⌈lo⌉
    let last := if oddBit then ⌈hi⌉ - 1 else ⌊hi⌋
    if first = last then some first else none

def InWindow (lo hi : ℚ) (oddBit : Bool) (n : Int) : Prop :=
  if oddBit then lo < n ∧ (n : ℚ) < hi else lo ≤ n ∧ (n : ℚ) ≤ hi

theorem single_clocks_iff (center lo hi : ℚ) (oddBit : Bool) (n : Int) :
    singleClocks center lo hi oddBit = some n ↔
    center = (n : ℚ) ∨
      ((∀ m : Int, center ≠ (m : ℚ)) ∧ InWindow lo hi oddBit n ∧
       ∀ m, InWindow lo hi oddBit m → m = n) := by
  let first := if oddBit then ⌊lo⌋ + 1 else ⌈lo⌉
  let last := if oddBit then ⌈hi⌉ - 1 else ⌊hi⌋
  have bounds (m : Int) : InWindow lo hi oddBit m ↔ first ≤ m ∧ m ≤ last := by
    cases oddBit <;> simp [InWindow, first, last, ← Int.floor_lt, ← Int.lt_ceil,
      ← Int.ceil_le, ← Int.le_floor]
  unfold singleClocks
  split
  · rename_i eq
    constructor
    · rintro h
      cases h
      exact Or.inl eq
    · rintro (h | h)
      · rw [h, Int.floor_intCast]
      · exact (h.1 _ eq).elim
  · rename_i ne
    have frac (m : Int) : center ≠ (m : ℚ) := by
      intro e
      apply ne
      rw [e, Int.floor_intCast]
    change (if first = last then some first else none) = some n ↔ _
    constructor
    · split
      · intro e
        have := Option.some.inj e
        refine Or.inr ⟨frac, (bounds _).mpr (by omega), fun m h => ?_⟩
        have := (bounds m).mp h
        omega
      · simp
    · rintro (e | ⟨_, h, uniq⟩)
      · exact (frac n e).elim
      have := (bounds n).mp h
      have l := uniq first ((bounds _).mpr (by omega))
      have r := uniq last ((bounds _).mpr (by omega))
      simp [l, r]

/-- At a normal power of two the lower spacing can be half the upper one.
The minimum exponent covers subnormals and the first normal binade. -/
def singleWindow (scale magnitude : ℚ) : ℚ × ℚ × Bool :=
  let up := (2 : ℚ) ^ (max (-126) (exponent scale) - 23)
  let down := if scale = 2^23 * up ∧ up > (2 : ℚ)^(-149 : Int) then up/2 else up
  ((scale - down/2) * magnitude, (scale + up/2) * magnitude,
    decide (⌊scale / up⌋ % 2 = 1))

theorem single_window_exact (s f : ℚ) (e : Int) (he : exponent s = e) :
    let u := (2 : ℚ) ^ (max (-126) e - 23)
    let left := if s = 8388608 * u ∧ (2 : ℚ)^(-149 : Int) < u then s - u/4 else s - u/2
    singleWindow s f = (left * f, (s + u/2) * f, decide (⌊s / u⌋ % 2 = 1)) := by
  dsimp only [singleWindow]
  rw [he, show (2 : ℚ)^23 = 8388608 by norm_num]
  split <;> simp_all
  ring_nf
  simp

end Casper.Blocks.SyncGen.Frontend
