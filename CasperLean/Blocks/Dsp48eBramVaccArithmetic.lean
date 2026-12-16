import CasperLean.Blocks.Dsp48eBramVaccBasic

namespace Casper.Dsp48eBramVacc

theorem trunc_bound (w x : Nat) : trunc w x < 2 ^ w := by
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem trunc_idempotent (w x : Nat) : trunc w (trunc w x) = trunc w x := by
  simp [trunc]

theorem trunc_nested (small large x : Nat) (h : small ≤ large) :
    trunc small (trunc large x) = trunc small x := by
  have hd : 2 ^ small ∣ 2 ^ large := by
    refine ⟨2 ^ (large - small), ?_⟩
    rw [← Nat.pow_add]
    congr 1
    omega
  exact Nat.mod_mod_of_dvd x hd

theorem trunc_add (w a b : Nat) :
    trunc w (a + b) = trunc w (trunc w a + trunc w b) := by
  exact Nat.add_mod a b (2 ^ w)

theorem split_join_exact (x : Nat) : splitJoinAB x = trunc 48 x := by
  have h48 := trunc_bound 48 x
  have hhi : trunc 48 x / 2 ^ 18 < 2 ^ 30 := by
    change trunc 48 x < 281474976710656 at h48
    change trunc 48 x / 262144 < 1073741824
    omega
  have hlo : trunc 18 (trunc 48 x) = trunc 18 x := trunc_nested 18 48 x (by decide)
  unfold splitJoinAB
  rw [show trunc 30 (trunc 48 x / 2 ^ 18) = trunc 48 x / 2 ^ 18 from
    Nat.mod_eq_of_lt hhi]
  rw [← hlo]
  have h := Nat.mod_add_div (trunc 48 x) (2 ^ 18)
  unfold trunc at h ⊢
  omega

theorem dsp_arithmetic (c : Config) (feedback : Nat) (valid : Bool) (x : Input) :
    trunc c.width (dspAlu (dspLoad c feedback valid x)) =
      trunc c.width (ingress x.numerator + if valid then 0 else trunc c.width feedback) := by
  have hw : c.width ≤ 48 := by have := c.width_le; omega
  cases valid
  · simp only [dspLoad, opmode, Bool.false_eq_true, ite_false, Nat.reduceAdd,
      dspAlu, Nat.reduceEqDiff, ite_true, split_join_exact]
    rw [trunc_nested c.width 48 _ hw]
    rw [trunc_add c.width (trunc 48 (trunc c.width feedback)) (ingress x.numerator)]
    rw [trunc_nested c.width 48 _ hw, trunc_idempotent]
    rw [trunc_add c.width (ingress x.numerator) (trunc c.width feedback)]
    rw [trunc_idempotent]
    congr 1
    omega
  · simp [dspLoad, opmode, dspAlu, trunc_nested c.width 48 _ hw]

theorem bram_narrowing (c : Config) (p : Nat) :
    trunc c.width (trunc 32 p) = trunc c.width p :=
  trunc_nested c.width 32 p c.width_le

theorem signed_unsigned_bits (c : Config) (x : Nat) :
    (decode c x).bits = trunc c.width x ∧
    (decode c x).bits < 2 ^ c.width := by
  exact ⟨rfl, trunc_bound _ _⟩

end Casper.Dsp48eBramVacc
