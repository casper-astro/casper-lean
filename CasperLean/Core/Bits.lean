/-
  Words as natural numbers, and the two Xilinx primitives every CASPER bus block is drawn from.

  * `xbsIndex_r4/Concat`: input port 1 lands in the most significant bits.        -> `concat`
  * `xbsIndex_r4/Slice` with its library defaults (mode "Upper Bit Location + Width",
    base "MSB of Input") and `bit1 = -a`: the `n` bits that start `a` bits below the MSB
    of a `W`-bit input.                                                           -> `sliceMSB`

  A bus of fields is described by its list of widths, most significant field first.
  `field ws x i` reads field `i` (counting from the MSB, from 0) of the word `x`.
-/
import CasperLean.Mathlib

namespace Casper

-- [B1] The bus lesson works through these definitions with a seven-bit example.
/-- Xilinx `Concat`: a list of `(value, width)` pairs, first pair in the most significant bits. -/
def concat : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (v, _) :: r => v * 2 ^ (r.map Prod.snd).sum + concat r

/-- Xilinx `Slice`, "Upper Bit Location + Width" from the MSB of a `W`-bit input, offset `a`. -/
def sliceMSB (W a n x : ℕ) : ℕ := x / 2 ^ (W - a - n) % 2 ^ n

/-- Field `i` (from the MSB, 0-based) of word `x`, for the field widths `ws`. -/
def field (ws : List ℕ) (x i : ℕ) : ℕ := x / 2 ^ (ws.drop (i + 1)).sum % 2 ^ ws.getD i 0

/-- Every value fits its width. -/
def Fits (l : List (ℕ × ℕ)) : Prop := ∀ p ∈ l, p.1 < 2 ^ p.2

theorem concat_lt (l : List (ℕ × ℕ)) (h : Fits l) : concat l < 2 ^ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp [concat]
  | cons p r ih =>
    obtain ⟨v, n⟩ := p
    have hv : v < 2 ^ n := h (v, n) (by simp)
    have hr := ih (fun q hq => h q (by simp [hq]))
    simp only [concat, List.map_cons, List.sum_cons, pow_add]
    calc v * 2 ^ (r.map Prod.snd).sum + concat r
        < v * 2 ^ (r.map Prod.snd).sum + 2 ^ (r.map Prod.snd).sum := by omega
      _ = (v + 1) * 2 ^ (r.map Prod.snd).sum := by ring
      _ ≤ 2 ^ n * 2 ^ (r.map Prod.snd).sum := Nat.mul_le_mul_right _ hv

/-- The fields after field `j` and field `j` itself fit inside the whole bus. -/
theorem getD_add_drop_le (ws : List ℕ) (j : ℕ) :
    ws.getD j 0 + (ws.drop (j + 1)).sum ≤ ws.sum := by
  induction ws generalizing j with
  | nil => simp
  | cons w ws ih =>
    cases j with
    | zero => simp
    | succ j => have := ih j; simp only [List.getD_cons_succ, List.drop_succ_cons, List.sum_cons]; omega

-- [B3.1] `Fits` is essential here: concatenation itself does not truncate oversized values.
/-- **Reading a field of a concatenation returns that input.** -/
theorem field_concat (l : List (ℕ × ℕ)) (h : Fits l) (i : ℕ) (hi : i < l.length) :
    field (l.map Prod.snd) (concat l) i = (l[i]'hi).1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons p r ih =>
    obtain ⟨v, n⟩ := p
    have hv : v < 2 ^ n := h (v, n) (by simp)
    have hfr : Fits r := fun q hq => h q (by simp [hq])
    have hc := concat_lt r hfr
    set R := (r.map Prod.snd).sum with hR
    cases i with
    | zero =>
      simp only [field, List.map_cons, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero,
        concat, List.getElem_cons_zero]
      rw [← hR, add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add,
        Nat.mod_eq_of_lt hv]
    | succ j =>
      have hj : j < r.length := by simpa using hi
      have key := ih hfr j hj
      simp only [field] at key ⊢
      simp only [List.map_cons, List.drop_succ_cons, List.getD_cons_succ, concat,
        List.getElem_cons_succ]
      rw [← key, ← hR]
      set e := ((r.map Prod.snd).drop (j + 1)).sum
      set m := (r.map Prod.snd).getD j 0
      have hle : m + e ≤ R := getD_add_drop_le _ j
      have hsplit : v * 2 ^ R = (v * 2 ^ (R - e - m) * 2 ^ m) * 2 ^ e := by
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
      rw [hsplit, add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

/-- Every field of a word is narrower than its width. -/
theorem field_lt (ws : List ℕ) (x i : ℕ) : field ws x i < 2 ^ ws.getD i 0 :=
  Nat.mod_lt _ (by positivity)

/-- The Xilinx `Slice` that `bus_expand` draws for field `i` (offset = widths before `i`) reads
exactly `field i`. -/
theorem sliceMSB_eq_field (ws : List ℕ) (x i : ℕ) :
    sliceMSB ws.sum (ws.take i).sum (ws.getD i 0) x = field ws x i := by
  unfold sliceMSB field
  have h1 : (ws.take i).sum + (ws.drop i).sum = ws.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have h2 : (ws.drop i).sum = ws.getD i 0 + (ws.drop (i + 1)).sum := by
    induction ws generalizing i with
    | nil => simp
    | cons w ws ih => cases i with
      | zero => simp
      | succ i => simpa using ih i
  rw [show ws.sum - (ws.take i).sum - ws.getD i 0 = (ws.drop (i + 1)).sum by omega]

end Casper
