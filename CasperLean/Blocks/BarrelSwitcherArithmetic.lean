import Std

/-!
# Barrel-switcher arithmetic

Pure `Nat` facts used by the barrel-switcher proofs: one-bit mux offsets, the
MSB-relative selector field, modular lane rotation, and its inverse. Nothing
here mentions the circuit; the circuit semantics are in `BarrelSwitcherModel`.
-/

namespace Casper.Blocks.BarrelSwitcher

/-- Lane offset chosen by a one-bit mux with select `b` and stride `s`. -/
def selOffset (b : Bool) (s : Nat) : Nat := if b then s else 0

theorem selOffset_true (s : Nat) : selOffset true s = s := rfl

theorem selOffset_false (s : Nat) : selOffset false s = 0 := rfl

/-- Offset contributed by bit `b` of `x` with weight `2^b`. -/
def bitOffset (b x : Nat) : Nat := if x.testBit b then 2 ^ b else 0

theorem bitOffset_bounded_split {b x : Nat} (hx : x < 2 ^ (b + 1)) :
    bitOffset b x + x % (2 ^ b) = x := by
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  have hx' : x < 2 * (2 ^ b) := by
    simpa only [Nat.pow_succ, Nat.mul_comm] using hx
  unfold bitOffset
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hl : x < 2 ^ b
  · rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]
    simp
  · have hg : 2 ^ b ≤ x := by omega
    have hd : x / 2 ^ b = 1 :=
      Nat.div_eq_of_lt_le (by simpa only [Nat.one_mul] using hg)
        (by simpa using hx')
    rw [hd]
    simp only [Nat.reduceMod, decide_true, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod hg, Nat.mod_eq_of_lt (by omega)]
    omega

theorem bitOffset_mask (b x : Nat) :
    bitOffset b (x % 2 ^ (b + 1)) = bitOffset b x := by
  simp [bitOffset, Nat.testBit_mod_two_pow]

/-- One more selector bit extends the low-bit field by exactly its offset. -/
theorem bitOffset_split (b x : Nat) :
    bitOffset b x + x % (2 ^ b) = x % (2 ^ (b + 1)) := by
  have h := bitOffset_bounded_split
    (Nat.mod_lt x (Nat.two_pow_pos (b + 1)))
  rw [bitOffset_mask, Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega))] at h
  exact h

/-- The top `n` bits of the `w`-bit word `x` (an MSB-relative field). -/
def topField (w n x : Nat) : Nat := x % 2 ^ w / 2 ^ (w - n)

theorem testBit_topField {w n x i : Nat} (hn : n ≤ w) (hi : i < n) :
    (topField w n x).testBit i = x.testBit (i + (w - n)) := by
  unfold topField
  rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  have h : i + (w - n) < w := by omega
  simp [h]

theorem topField_lt {w n : Nat} (hn : n ≤ w) (x : Nat) : topField w n x < 2 ^ n := by
  unfold topField
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  have e : n + (w - n) = w := by omega
  rw [e]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem topField_self (n x : Nat) : topField n n x = x % 2 ^ n := by
  unfold topField
  rw [Nat.sub_self, Nat.pow_zero, Nat.div_one]

/-- Bit `w - m` of the word is bit `n - m` of its top-`n` field. -/
theorem testBit_eq_topField {w n x m : Nat} (hn : n ≤ w) (h1 : 1 ≤ m) (hm : m ≤ n) :
    x.testBit (w - m) = (topField w n x).testBit (n - m) := by
  have hi : n - m < n := by omega
  rw [testBit_topField (x := x) (i := n - m) hn hi]
  have e : n - m + (w - n) = w - m := by omega
  rw [e]

/-- The literal stride `2^n / 2^m` of stage `m` is `2^(n-m)`. -/
theorem stride_pow {n m : Nat} (hm : m ≤ n) : 2 ^ n / 2 ^ m = 2 ^ (n - m) :=
  Nat.pow_div hm (by decide)

/-- Two consecutive modular lane offsets compose additively. -/
theorem rotate_step (N s R l : Nat) :
    ((l + s) % N + R) % N = (l + (R + s)) % N := by
  have h : l + s + R = l + (R + s) := by omega
  rw [Nat.mod_add_mod, h]

/-- Source lane read by output lane `l` of a rotation by `s` lanes. -/
def rotateIndex (N s l : Nat) : Nat := (l + s) % N

/-- Output lane that carries input lane `i` after a rotation by `s` lanes. -/
def unrotateIndex (N s i : Nat) : Nat := (i + (N - s % N)) % N

theorem rotateIndex_lt {N : Nat} (hN : 0 < N) (s l : Nat) : rotateIndex N s l < N :=
  Nat.mod_lt _ hN

theorem unrotateIndex_lt {N : Nat} (hN : 0 < N) (s i : Nat) : unrotateIndex N s i < N :=
  Nat.mod_lt _ hN

theorem unrotate_rotate {N s l : Nat} (hl : l < N) :
    unrotateIndex N s (rotateIndex N s l) = l := by
  have hN : 0 < N := by omega
  obtain ⟨r, hr, hrs⟩ : ∃ r, r < N ∧ s % N = r := ⟨s % N, Nat.mod_lt s hN, rfl⟩
  unfold unrotateIndex rotateIndex
  rw [← Nat.add_mod_mod l s N, hrs]
  by_cases h1 : l + r < N
  · rw [Nat.mod_eq_of_lt h1]
    have h2 : l + r + (N - r) ≥ N := by omega
    have h3 : l + r + (N - r) - N < N := by omega
    rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt h3]
    omega
  · have h2 : l + r ≥ N := by omega
    have h3 : l + r - N < N := by omega
    rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt h3]
    have h4 : l + r - N + (N - r) < N := by omega
    rw [Nat.mod_eq_of_lt h4]
    omega

theorem rotate_unrotate {N s i : Nat} (hi : i < N) :
    rotateIndex N s (unrotateIndex N s i) = i := by
  have hN : 0 < N := by omega
  obtain ⟨r, hr, hrs⟩ : ∃ r, r < N ∧ s % N = r := ⟨s % N, Nat.mod_lt s hN, rfl⟩
  unfold unrotateIndex rotateIndex
  rw [← Nat.add_mod_mod _ s N, hrs]
  by_cases h1 : i + (N - r) < N
  · rw [Nat.mod_eq_of_lt h1]
    have h2 : i + (N - r) + r ≥ N := by omega
    have h3 : i + (N - r) + r - N < N := by omega
    rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt h3]
    omega
  · have h2 : i + (N - r) ≥ N := by omega
    have h3 : i + (N - r) - N < N := by omega
    rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt h3]
    have h4 : i + (N - r) - N + r < N := by omega
    rw [Nat.mod_eq_of_lt h4]
    omega

theorem rotateIndex_injective {N s a b : Nat} (ha : a < N) (hb : b < N)
    (h : rotateIndex N s a = rotateIndex N s b) : a = b := by
  have ea := unrotate_rotate (s := s) ha
  have eb := unrotate_rotate (s := s) hb
  rw [h] at ea
  exact ea.symm.trans eb

end Casper.Blocks.BarrelSwitcher
