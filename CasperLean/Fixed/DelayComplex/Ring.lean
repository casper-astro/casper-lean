import Std

namespace Casper.Fixed.DelayComplex

/-- The two-output log2 exponent, reduced by one exactly at powers of two. -/
def width (d : Nat) : Nat :=
  max 2 (if 2 ^ d.log2 = d then d.log2 else d.log2 + 1)

theorem width_minimal (d k : Nat) :
    width d ≤ k ↔ 2 ≤ k ∧ d ≤ 2 ^ k := by
  unfold width
  by_cases h : d = 0
  · subst d
    simp
  have hl := Nat.log2_self_le h
  have hu := Nat.lt_log2_self (n := d)
  have hm := Nat.log2_lt (n := d) (k := k) h
  have hp : 2 ^ d.log2 ≤ 2 ^ k ↔ d.log2 ≤ k := Nat.pow_le_pow_iff_right (by decide)
  split
  · omega
  · have : d ≤ 2 ^ k → d.log2 < k := by
      intro hle
      by_cases e : d = 2^k
      · have : d.log2 = k := by rw [e, Nat.log2_two_pow]
        grind
      omega
    omega

theorem width_bounds (d : Nat) :
    2 ≤ width d ∧ d ≤ 2 ^ width d :=
  (width_minimal d _).mp (Nat.le_refl _)

theorem width_power (k : Nat) :
    width (2^k) = max 2 k := by simp [width]

theorem width_above (k : Nat) :
    width (2^k+1) = max 2 (k+1) := by
  apply Nat.le_antisymm
  · apply (width_minimal _ _).mpr
    have h := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right 2 (k+1))
    rw [Nat.pow_succ] at h
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  · have h := width_bounds (2^k+1)
    have : k < width (2^k+1) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    omega

def count (d l : Nat) : Nat := if l < 1 || d - l < 2 then 0 else d - l

def valid (d l : Nat) : Bool :=
  decide (d ≤ 2^53) && (d == 0 || (decide (0 < l) && decide (l ≤ 2^53) && count d l != 0))

theorem count_exact (d l : Nat) :
    count d l = if 1 ≤ l ∧ l + 2 ≤ d then d - l else 0 := by
  unfold count
  split <;> split <;> simp_all <;> omega

theorem valid_iff (d l : Nat) :
    valid d l = true ↔ d ≤ 2^53 ∧ (d = 0 ∨ 1 ≤ l ∧ l+2 ≤ d) := by
  simp [valid, count]
  omega

theorem two_addresses (l : Nat) (hl : 1 ≤ l) (hd : l+2 ≤ 2^53) :
    valid (l+2) l = true ∧ count (l+2) l = 2 ∧ valid (l+1) l = false := by
  refine ⟨(valid_iff _ _).mpr (by omega), ?_, ?_⟩
  · unfold count
    split <;> simp_all <;> omega
  · apply Bool.eq_false_iff.mpr
    intro h
    rw [valid_iff] at h
    omega

theorem upper_boundary :
    valid (2^53) (2^53-2) = true ∧ count (2^53) (2^53-2) = 2 ∧
    valid (2^53+1) 1 = false ∧ width (2^52+1) = 53 := by decide

abbrev Stream := Nat → Nat

def shift (n : Nat) (x : Stream) : Stream :=
  fun t => if n ≤ t then x (t-n) else 0

theorem shift_exact (n : Nat) (x : Stream) (t : Nat) :
    shift n x t = if t < n then 0 else x (t-n) := by
  unfold shift
  split <;> split <;> first | rfl | omega

/-- Contents just before cycle t. One enabled write per clock, initially all zero. -/
def cells (addr x : Stream) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, i => if addr t = i then x t else cells addr x t i

def address (terminal capacity : Nat) : Stream :=
  fun t => t % (terminal+1) % capacity

def ram (terminal capacity latency : Nat) (x : Stream) : Stream :=
  let a := address terminal capacity
  shift latency (fun t => cells a x t (a t))

theorem untouched (a x : Stream) (i s t : Nat) (hs : s ≤ t)
    (h : ∀ j, s ≤ j → j < t → a j ≠ i) :
    cells a x t i = cells a x s i := by
  induction t with
  | zero => have : s = 0 := by omega
            subst s
            rfl
  | succ t ih =>
    by_cases e : s = t+1
    · rw [e]
    rw [cells, ite_eq_right (h t (by omega) (by omega))]
    exact ih (by omega) (fun j hj hj' => h j hj (by omega))

theorem ring_read (r : Nat) (hr : 0 < r) (x : Stream) (t : Nat) :
    cells (fun j => j % r) x t (t % r) = if t < r then 0 else x (t-r) := by
  split
  · rename_i h
    rw [untouched _ _ _ 0 t (by omega) (by
      intro j _ hj
      rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show j < r by omega)]
      omega)]
    rfl
  · rw [untouched _ _ _ (t-r+1) t (by omega) (by
      intro j hj hj' he
      have hh : (j + (t-j)) % r = (j%r + (t-j)%r) % r := Nat.add_mod _ _ _
      rw [Nat.add_sub_of_le (by omega), he, Nat.mod_eq_of_lt (show t-j < r by omega)] at hh
      have ht := Nat.mod_lt t hr
      conv at hh => rhs; rw [Nat.mod_eq_ite (t%r + (t-j)) r]
      split at hh
      · rw [Nat.mod_eq_of_lt (show t%r + (t-j) - r < r by omega)] at hh
        omega
      · omega)]
    have eq : (t-r)%r = t%r := by
      have hh := Nat.add_mod_right (t-r) r
      rw [Nat.sub_add_cancel (by omega)] at hh
      exact hh.symm
    rw [cells, ite_eq_left eq]

theorem ram_delay (r cap l : Nat) (hr : 0 < r) (hc : r ≤ cap) (x : Stream) (t : Nat) :
    ram (r-1) cap l x t = if t < r+l then 0 else x (t-(r+l)) := by
  have ha : address (r-1) cap = fun j => j % r := by
    funext j
    unfold address
    rw [Nat.sub_add_cancel hr, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt j hr) hc)]
  simp only [ram, ha, shift, ring_read r hr, Nat.sub_sub]
  split <;> split <;> first | rfl | omega | (split <;> first | omega | rw [Nat.add_comm l])

theorem address_safe (d l t : Nat) (h : l+2 ≤ d) :
    address (d-l-1) (2 ^ width d) t = t % (d-l) ∧
    t % (d-l) ≤ d-l-1 ∧ d-l-1 < 2 ^ width d := by
  have hw := width_bounds d
  have hh := Nat.mod_lt t (show 0 < d-l by omega)
  unfold address
  rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (show t % (d-l) < 2 ^ width d by omega)]
  omega

end Casper.Fixed.DelayComplex
