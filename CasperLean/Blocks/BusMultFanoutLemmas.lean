/- Natural-number fanout and exact repeated source-port lists in bus_mult. -/
import CasperLean.Blocks.BusMult

namespace Casper.Blocks

/-- The initializer's ceil division produces a positive copy count. -/
theorem busMult_cdiv_pos (n d : ℕ) (hn : 0 < n) (hd : 0 < d) : 0 < cdiv n d := by
  unfold cdiv
  apply Nat.div_pos <;> omega

/-- Repeating that many groups covers all requested components. -/
theorem busMult_cdiv_covers (n d : ℕ) (hd : 0 < d) : n ≤ cdiv n d * d := by
  have hm := Nat.mod_lt (n+d-1) hd
  have he := Nat.mod_add_div (n+d-1) d
  rw [Nat.mul_comm d] at he
  unfold cdiv
  omega

/-- Exact indexing of a repeated physical list; the source's final group may be partial. -/
theorem busMult_repeated_getElem? {α : Type} (xs : List α) (r i : ℕ)
    (hi : i < r*xs.length) :
    ((List.replicate r xs).flatten)[i]? = xs[i % xs.length]? := by
  induction r generalizing i with
  | zero => simp at hi
  | succ r ih =>
    rw [List.replicate_succ,List.flatten_cons]
    by_cases h : i < xs.length
    · rw [List.getElem?_append_left h,Nat.mod_eq_of_lt h]
    · have hle : xs.length ≤ i := by omega
      have hir : i-xs.length < r*xs.length := by
        simp only [Nat.succ_mul] at hi
        omega
      rw [List.getElem?_append_right hle,ih (i-xs.length) hir]
      have hm : i % xs.length = (i-xs.length) % xs.length := by
        conv_lhs => rw [← Nat.sub_add_cancel hle]
        simp
      rw [hm]

/-- The original unspread source vector selects one-based ports cyclically. -/
theorem busMult_sourcePort_getD (n d i : ℕ) (hd : 0 < d) (hi : i < n) :
    ((List.replicate (cdiv n d) ((List.range d).map (·+1))).flatten).getD i 1 =
      i % d + 1 := by
  have hcov := busMult_cdiv_covers n d hd
  have hir : i < cdiv n d * ((List.range d).map (·+1)).length := by simp; omega
  have h := busMult_repeated_getElem? ((List.range d).map (·+1)) (cdiv n d) i hir
  have hmod : i%d < d := Nat.mod_lt i hd
  simpa [List.getD,hmod] using congrArg (fun v => v.getD 1) h

/-- Every actual selected scalar source port is a valid replicated coefficient port. -/
theorem busMult_sourcePort_bounds (n d i : ℕ) (hd : 0 < d) (hi : i < n) :
    1 ≤ ((List.replicate (cdiv n d) ((List.range d).map (·+1))).flatten).getD i 1 ∧
      ((List.replicate (cdiv n d) ((List.range d).map (·+1))).flatten).getD i 1 ≤ d := by
  rw [busMult_sourcePort_getD n d i hd hi]
  have hmod := Nat.mod_lt i hd
  omega

end Casper.Blocks
