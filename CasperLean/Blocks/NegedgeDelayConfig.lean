import CasperLean.Blocks.NegedgeDelayProofs

namespace Casper.Blocks.NegedgeDelay
open Casper.HW

theorem width_fits (n : ℕ) : n < 2^width n := by
  by_cases hn : n=0
  · simp [width,hn]
  · simp only [width,hn,↓reduceIte]
    simpa [Nat.log2_eq_log_two,Nat.succ_eq_add_one] using
      (Nat.lt_pow_succ_log_self (by decide : 1<2) n)

theorem width_minimal (n w : ℕ) (h : n<2^w) : width n≤w := by
  by_cases hn : n=0
  · simp [width,hn]
  · unfold width
    simp only [hn,↓reduceIte]
    have hlog : Nat.log 2 n<w :=
      (Nat.log_lt_iff_lt_pow (by decide : 1<2) hn).mpr h
    rw [Nat.log2_eq_log_two]
    omega

/-- Exact mathematical ceiling-logarithm identity, including width zero. -/
theorem width_eq_clog (n : ℕ) : width n=Nat.clog 2 (n+1) := by
  apply le_antisymm
  · apply width_minimal
    have h := Nat.le_pow_clog (by decide : 1<2) (n+1)
    omega
  · apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    have := width_fits n
    omega

/-- Exhaustive integer configuration partition. A minimum-length dialog is
not encoded as a source exception or a discarded drawing. -/
theorem configuration_partition (n : ℤ) :
    (n < -1 ∧ resolve n = .error .nonreal) ∨
    (n = -1 ∧ resolve n = .error .nonfinite) ∨
    (0≤n ∧ n<3 ∧ resolve n = .ok ⟨width n.toNat,n-2,true⟩) ∨
    (3≤n ∧ resolve n = .ok ⟨width n.toNat,n-2,false⟩) := by
  by_cases hneg : n < -1
  · exact Or.inl ⟨hneg,by simp [resolve,hneg]⟩
  · by_cases hone : n = -1
    · exact Or.inr (Or.inl ⟨hone,by simp [resolve,hone]⟩)
    · by_cases hsmall : n<3
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,hsmall,by simp [resolve,hneg,hone,hsmall]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega,by simp [resolve,hneg,hone,hsmall]⟩))

theorem resolve_nonnegative (n : ℤ) (hn : 0≤n) :
    resolve n=.ok ⟨width n.toNat,n-2,decide (n<3)⟩ := by
  simp [resolve,show ¬n < -1 by omega,show n≠ -1 by omega]

theorem generate_nonnegative (n : ℤ) (hn : 0≤n) :
    generate n=.ok (drawing (width n.toNat) (n-2)) := by
  simp [generate, resolve_nonnegative n hn, Except.map]

theorem default_configuration : resolve 5=.ok ⟨3,3,false⟩ := by decide
theorem minimum_configuration : resolve 3=.ok ⟨2,1,false⟩ := by decide
theorem small_configurations :
    resolve 0=.ok ⟨0,-2,true⟩ ∧ resolve 1=.ok ⟨1,-1,true⟩ ∧
      resolve 2=.ok ⟨2,0,true⟩ := by decide

theorem limit_nonnegative (w n : ℕ) (h : n<2^w) : limit w n=n := by
  have hn : (n:ℤ).toNat=n := Int.toNat_natCast n
  unfold limit
  rw [hn]
  omega

theorem limit_negative (w : ℕ) (n : ℤ) (hn : n≤0) : limit w n=0 := by
  simp [limit,Int.toNat_eq_zero.mpr hn]

theorem integer_limit (n : ℕ) (hn : 2≤n) :
    limit (width n) ((n:ℤ)-2)=n-2 := by
  have hnat : ((n:ℤ)-2).toNat=n-2 := Int.toNat_sub n 2
  have hf := width_fits n
  unfold limit
  rw [hnat]
  omega

/-- The legal mask always stops the counter before its modulus. -/
theorem integer_no_wrap (n : ℕ) (hn : 3≤n) :
    limit (width n) ((n:ℤ)-2)+1 < 2^width n := by
  rw [integer_limit n (by omega)]
  have := width_fits n
  omega

/-- Flattening the named child preserves its separately proved public runner
on the same finite input prefix. This is a child-only interpreter bridge. -/
theorem child_composition (w : ℕ) (raw : ℤ) (x : ℕ → Option TV)
    (f T t : ℕ) (ht : t≤T) :
    (drawing w raw).eval (fun _ u => x u) (f+3) t .edge 1 =
      (((Netlist.sem 0 (edgeDetect "Falling" "Active High")
        #[(List.range (T+1)).toArray.map x] T)[0]?.bind (·[t]?)).getD none) := by
  rw [child_contract]
  have hed := edgeDetect_word_complete .falling true 0 T t #[(List.range (T+1)).toArray.map x] ht
  simpa [EdgeKind.mask, edgePolarity, EdgeWordContract, show t<T+1 by omega, show t-1<T+1 by omega] using hed.symm

end Casper.Blocks.NegedgeDelay
