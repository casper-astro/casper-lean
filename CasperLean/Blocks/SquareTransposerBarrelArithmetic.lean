import Std

/-!
# Exact arithmetic of the source barrel mux stages

Source stage `j` reads selector bit `n-j` and switches by `2^(n-j)` lanes.
The arithmetic here uses those individual bits, not an assumed barrel-rotation
contract. Pipeline timing is a separate obligation of the circuit semantics.
-/

namespace Casper.Blocks.SquareTransposer

/-- Offset selected by one one-bit mux stage. -/
def muxOffset (bit selector : Nat) : Nat :=
  if selector.testBit bit then 2 ^ bit else 0

/-- Sum of the offsets represented by the low `bits` selector bits. -/
def muxOffsetSum : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, selector => muxOffset n selector + muxOffsetSum n selector

theorem muxOffset_bounded_split {n selector : Nat}
    (hs : selector < 2 ^ (n + 1)) :
    muxOffset n selector + selector % (2 ^ n) = selector := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have hs' : selector < 2 * (2 ^ n) := by
    simpa only [Nat.pow_succ, Nat.mul_comm] using hs
  unfold muxOffset
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hl : selector < 2 ^ n
  · rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]
    simp
  · have hg : 2 ^ n ≤ selector := by omega
    have hd : selector / 2 ^ n = 1 :=
      Nat.div_eq_of_lt_le (by simpa only [Nat.one_mul] using hg)
        (by simpa using hs')
    rw [hd]
    simp only [Nat.reduceMod, decide_true, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod hg, Nat.mod_eq_of_lt (by omega)]
    omega

theorem muxOffset_mask (n selector : Nat) :
    muxOffset n (selector % 2 ^ (n + 1)) = muxOffset n selector := by
  simp [muxOffset, Nat.testBit_mod_two_pow]

theorem muxOffset_split (n selector : Nat) :
    muxOffset n selector + selector % (2 ^ n) = selector % (2 ^ (n + 1)) := by
  have h := muxOffset_bounded_split
    (Nat.mod_lt selector (Nat.two_pow_pos (n + 1)))
  rw [muxOffset_mask, Nat.mod_mod_of_dvd selector (Nat.pow_dvd_pow 2 (by omega))] at h
  exact h

theorem muxOffsetSum_eq (bits selector : Nat) :
    muxOffsetSum bits selector = selector % (2 ^ bits) := by
  induction bits with
  | zero => simp [muxOffsetSum, Nat.mod_one]
  | succ n ih =>
    rw [muxOffsetSum, ih, muxOffset_split]

/-- Source-lane address through a cascade of the individual mux stages.
The first recursive choice is the highest represented selector bit. -/
def muxCascadeRoute (N : Nat) : Nat → Nat → Nat → Nat
  | 0, _, lane => lane % N
  | n + 1, selector, lane =>
    muxCascadeRoute N n selector ((lane + muxOffset n selector) % N)

theorem muxCascadeRoute_eq (N bits selector lane : Nat) :
    muxCascadeRoute N bits selector lane = (lane + selector % (2 ^ bits)) % N := by
  induction bits generalizing lane with
  | zero => simp [muxCascadeRoute, Nat.mod_one]
  | succ n ih =>
    rw [muxCascadeRoute, ih, Nat.mod_add_mod, Nat.add_assoc, muxOffset_split]

theorem muxCascadeRoute_full {bits selector : Nat}
    (hs : selector < 2 ^ bits) (lane : Nat) :
    muxCascadeRoute (2 ^ bits) bits selector lane = (lane + selector) % (2 ^ bits) := by
  rw [muxCascadeRoute_eq, Nat.mod_eq_of_lt hs]

/-- Reversing the order in which a source address is traced through two mux
stages leaves the selected lane unchanged; all offsets are modular rotations. -/
theorem mux_offsets_commute (N lane a b : Nat) :
    ((lane + a) % N + b) % N = ((lane + b) % N + a) % N := by
  simp only [Nat.mod_add_mod]
  congr 1
  omega

end Casper.Blocks.SquareTransposer
