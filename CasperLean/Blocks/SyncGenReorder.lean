/- Separate the power of two before the checked uint64 multiplication. -/
import CasperLean.Blocks.SyncGen

namespace Casper.Blocks.SyncGen.Frontend

structure Parts where
  odd : Nat
  twos : Nat
  deriving DecidableEq, Repr

def Parts.value (s : Parts) := s.odd * 2 ^ s.twos

def Parts.Valid (s : Parts) : Prop := 0 < s.odd ∧ Nat.Coprime 2 s.odd

def splitOrder (n : Nat) : Parts :=
  if h : 0 < n ∧ n % 2 = 0 then
    let s := splitOrder (n / 2)
    ⟨s.odd, s.twos + 1⟩
  else ⟨n, 0⟩
termination_by n
decreasing_by omega

theorem split_order_exact (n : Nat) (hn : 0 < n) :
    (splitOrder n).value = n ∧ (splitOrder n).Valid := by
  rw [splitOrder]
  split
  · obtain ⟨v, ok⟩ := split_order_exact (n / 2) (by omega)
    refine ⟨?_, ok⟩
    simp only [Parts.value, pow_succ, ← Nat.mul_assoc] at v ⊢
    rw [v]
    omega
  · refine ⟨by simp [Parts.value], hn, ?_⟩
    change Nat.gcd 2 n = 1
    rw [Nat.gcd_rec, show n % 2 = 1 by omega]
    decide
termination_by n
decreasing_by omega

def factor (a b : Nat) := b / Nat.gcd a b

theorem factor_exact (a b : Nat) :
    a * factor a b = Nat.lcm a b := by
  rw [factor, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right a b)]
  rfl

def pushOrder (s t : Parts) : Parts :=
  ⟨s.odd * factor s.odd t.odd, max s.twos t.twos⟩

theorem push_exact {s t : Parts} (hs : s.Valid) (ht : t.Valid) :
    (pushOrder s t).value = Nat.lcm s.value t.value ∧ (pushOrder s t).Valid := by
  have cop : Nat.Coprime 2 (s.odd.lcm t.odd) :=
    (hs.2.mul_right ht.2).of_dvd_right (Nat.lcm_dvd_mul _ _)
  simp only [Parts.Valid, Parts.value, pushOrder, factor_exact]
  refine ⟨Nat.dvd_antisymm ?_ ?_, Nat.lcm_pos hs.1 ht.1, cop⟩
  · apply (cop.pow_left _).symm.mul_dvd_of_dvd_of_dvd
    · exact Nat.lcm_dvd
        (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_left _ _))
        (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_right _ _))
    · rcases le_total s.twos t.twos with h | h
      · rw [max_eq_right h]
        exact dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _)
      · rw [max_eq_left h]
        exact dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_left _ _)
  · exact Nat.lcm_dvd
      (mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.pow_dvd_pow _ (le_max_left _ _)))
      (mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.pow_dvd_pow _ (le_max_right _ _)))

def max64 : Nat := 2 ^ 64 - 1

/-- Multiplication only occurs on the safe branch. -/
def checkedFold (s : Parts) : List Int → Option Parts
  | [] => some s
  | x :: xs =>
    let order := splitOrder x.natAbs
    if s.odd > max64 / factor s.odd order.odd then none
    else checkedFold (pushOrder s order) xs

def fullFold (s : Parts) : List Int → Parts
  | [] => s
  | x :: xs => fullFold (pushOrder s (splitOrder x.natAbs)) xs

theorem fold_contract (xs : List Int) (s : Parts) (hs : s.Valid)
    (hp : ∀ x ∈ xs, 0 < x) :
    (fullFold s xs).value = xs.foldl (fun n x => Nat.lcm n x.natAbs) s.value ∧
    s.odd ≤ (fullFold s xs).odd ∧ (fullFold s xs).Valid := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, le_rfl, hs⟩
  | cons x xs ih =>
    have pos := hp x (by simp)
    obtain ⟨v, ok⟩ := split_order_exact x.natAbs (by omega)
    obtain ⟨eq, valid⟩ := push_exact hs ok
    obtain ⟨fold, bound, res⟩ := ih _ valid (fun a ha => hp a (by simp [ha]))
    simp only [fullFold, List.foldl_cons, fold, eq, v]
    refine ⟨trivial, le_trans ?_ bound, res⟩
    apply Nat.le_of_dvd valid.1
    exact dvd_mul_right _ _

theorem checked_fold_exact (xs : List Int) (s : Parts) (hs : s.Valid)
    (safe : s.odd ≤ max64) (hp : ∀ x ∈ xs, 0 < x) :
    checkedFold s xs =
      if (fullFold s xs).odd ≤ max64 then some (fullFold s xs) else none := by
  induction xs generalizing s with
  | nil => simp [checkedFold, fullFold, safe]
  | cons x xs ih =>
    have pos := hp x (by simp)
    have ok := (split_order_exact x.natAbs (by omega)).2
    have valid := (push_exact hs ok).2
    have rest : ∀ a ∈ xs, 0 < a := fun a ha => hp a (by simp [ha])
    have mult : 0 < factor s.odd (splitOrder x.natAbs).odd :=
      Nat.pos_of_mul_pos_left valid.1
    rw [checkedFold, fullFold]
    split
    · have bound := (fold_contract xs _ valid rest).2.1
      have big : max64 < (pushOrder s (splitOrder x.natAbs)).odd := by
        exact lt_of_not_ge (fun h => by
          have := (Nat.le_div_iff_mul_le mult).mpr h
          omega)
      rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le big bound))]
    · apply ih _ valid _ rest
      apply (Nat.le_div_iff_mul_le mult).mp
      omega

/-- Nonnegative mathematical LCM; the source loop starts at one. -/
def reorderFactor (xs : List Int) : Nat :=
  xs.foldl (fun n x => Nat.lcm n x.natAbs) 1

@[simp] theorem empty_reorder : reorderFactor [] = 1 := rfl

@[simp] theorem singleton_reorder (x : Int) : reorderFactor [x] = x.natAbs := by
  simp [reorderFactor]

theorem reorder_fold_zero (xs : List Int) :
    xs.foldl (fun n x => Nat.lcm n x.natAbs) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.foldl_cons, Nat.lcm_zero_left] using ih

theorem zero_reorder_entry (xs : List Int) : reorderFactor (0 :: xs) = 0 := by
  simp only [reorderFactor, List.foldl_cons, Int.natAbs_zero, Nat.lcm_zero_right]
  exact reorder_fold_zero xs

theorem reorder_signs_do_not_change_lcm (xs : List Int) :
    reorderFactor (xs.map (- ·)) = reorderFactor xs := by
  have aux : ∀ n : Nat,
      (xs.map (- ·)).foldl (fun n x => Nat.lcm n x.natAbs) n =
        xs.foldl (fun n x => Nat.lcm n x.natAbs) n := by
    induction xs with
    | nil => intro n; rfl
    | cons x xs ih =>
        intro n
        simpa only [List.map_cons, List.foldl_cons, Int.natAbs_neg] using
          ih (Nat.lcm n x.natAbs)
  exact aux 1

theorem reorder_contract (xs : List Int) (hp : ∀ x ∈ xs, 0 < x) :
    checkedFold ⟨1, 0⟩ xs =
      (if (fullFold ⟨1, 0⟩ xs).odd ≤ 18446744073709551615
       then some (fullFold ⟨1, 0⟩ xs) else none) ∧
    (fullFold ⟨1, 0⟩ xs).odd * 2 ^ (fullFold ⟨1, 0⟩ xs).twos = reorderFactor xs ∧
    Nat.Coprime 2 (fullFold ⟨1, 0⟩ xs).odd := by
  have start : Parts.Valid ⟨1, 0⟩ := by constructor <;> decide
  have h := fold_contract xs _ start hp
  exact ⟨checked_fold_exact xs _ start (by decide) hp, h.1, h.2.2.2⟩

end Casper.Blocks.SyncGen.Frontend
