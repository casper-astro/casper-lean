/- sync_gen_init after evaluation of the mask arguments. -/
import CasperLean.Blocks.SyncGenArguments
import CasperLean.Blocks.SyncGenClocks

namespace Casper.Blocks.SyncGen.Frontend

structure Parameters where
  accumulation : ℚ
  fftSize : ℚ
  simultaneousInputs : ℚ
  taps : ℚ
  reorder : List Int
  scale : ℚ
  deriving DecidableEq, Repr

structure Arguments where
  accumulation : Option Value
  fftSize : Option Value
  simultaneousInputs : Option Value
  taps : Option Value
  reorder : Option Value
  scale : Option Value
  deriving DecidableEq, Repr

def resolveArguments (xs : Pairs) : Arguments :=
  ⟨getVar xs "sim_acc_len", getVar xs "fft_size", getVar xs "fft_simult_inputs",
   getVar xs "pfb_fir_taps", getVar xs "reorder_vec", getVar xs "scale"⟩

def Reads (xs : Pairs) (k : String) : Option Value → Prop
  | some v => First xs k v
  | none => ∀ p ∈ xs, k ≠ p.1

theorem reads_iff (xs : Pairs) (k : String) (h : k ≠ "defaults") (v : Option Value) :
    getVar xs k = v ↔ Reads xs k v := by
  cases v
  · exact get_absent xs k h
  · exact get_first xs k _ h

theorem resolve_arguments_iff (xs : Pairs) (a : Arguments) :
    resolveArguments xs = a ↔
      Reads xs "sim_acc_len" a.accumulation ∧ Reads xs "fft_size" a.fftSize ∧
      Reads xs "fft_simult_inputs" a.simultaneousInputs ∧ Reads xs "pfb_fir_taps" a.taps ∧
      Reads xs "reorder_vec" a.reorder ∧ Reads xs "scale" a.scale := by
  cases a
  simp only [resolveArguments, Arguments.mk.injEq]
  rw [reads_iff _ _ (by decide), reads_iff _ _ (by decide), reads_iff _ _ (by decide),
    reads_iff _ _ (by decide), reads_iff _ _ (by decide), reads_iff _ _ (by decide)]

def supplied (p : Parameters) : Pairs :=
  [("sim_acc_len", number p.accumulation), ("fft_size", number p.fftSize),
   ("fft_simult_inputs", number p.simultaneousInputs), ("pfb_fir_taps", number p.taps),
   ("reorder_vec", .numeric .double [1,p.reorder.length] (p.reorder.map fun x => .real x)),
   ("scale", number p.scale)]

theorem resolve_supplied (p : Parameters) :
    resolveArguments (supplied p) = ⟨some (number p.accumulation), some (number p.fftSize),
      some (number p.simultaneousInputs), some (number p.taps),
      some (.numeric .double [1,p.reorder.length] (p.reorder.map fun x => .real x)),
      some (number p.scale)⟩ := rfl

theorem resolve_omitted : resolveArguments [] = ⟨none,none,none,none,none,none⟩ := rfl

/-- For the multiplicative period expression only, an absent or nonfinite
operand propagates rejection as zero. Lean division by zero also gives zero. -/
def readNumber (v : Option Value) := (scalar v).getD 0

def parameters (a : Arguments) (xs : List Int) : Parameters :=
  ⟨readNumber a.accumulation, readNumber a.fftSize, readNumber a.simultaneousInputs,
   readNumber a.taps, xs, readNumber a.scale⟩

def periodExpression (p : Parameters) : ℚ :=
  p.scale * p.accumulation * p.taps * p.fftSize * (reorderFactor p.reorder : ℚ) /
    p.simultaneousInputs

def constantArgument (clocks : Int) := clocks - 2

/-- Preserve the initializer's evaluation order and cast each operand. -/
def evaluated (p : Parameters) (lcm : Nat) : ℚ :=
  let a := binary64 (binary64 p.scale * binary64 p.accumulation)
  let b := binary64 (a * binary64 p.taps)
  let c := binary64 (b * binary64 p.fftSize)
  let d := binary64 (c * binary64 lcm)
  binary64 (d / binary64 p.simultaneousInputs)

def selectClock (p : Parameters) (lcm : Nat) (single : Bool) : Option Int :=
  let period := evaluated p lcm
  if 0 < period then
    if single then
      let f := |p.accumulation * p.taps * p.fftSize * lcm / p.simultaneousInputs|
      let (lo,hi,oddBit) := singleWindow |p.scale| f
      singleClocks (|p.scale| * f) lo hi oddBit
    else ordinary period
  else none

/-- The documented formula, including scale, with the numerical acceptance
rule separated from the exact center. -/
def ClockSpec (p : Parameters) (single : Bool) (n : Int) : Prop :=
  let x := evaluated p (reorderFactor p.reorder)
  0 < x ∧
    if single then
      let f := |p.accumulation * p.taps * p.fftSize * (reorderFactor p.reorder : ℚ) /
        p.simultaneousInputs|
      let (lo,hi,oddBit) := singleWindow |p.scale| f
      |periodExpression p| = (n : ℚ) ∨
        ((∀ m : Int, |periodExpression p| ≠ (m : ℚ)) ∧ InWindow lo hi oddBit n ∧
          ∀ m, InWindow lo hi oddBit m → m = n)
    else (n : ℚ) - 1/2 ≤ x ∧ x < (n : ℚ) + 1/2 ∧ |x - n| ≤ x / 1125899906842624

theorem scaled_period (p : Parameters) :
    periodExpression p = p.scale * (p.accumulation * p.taps * p.fftSize *
      (reorderFactor p.reorder : ℚ) / p.simultaneousInputs) := by
  unfold periodExpression
  ring

theorem select_clock_iff (p : Parameters) (single : Bool) (n : Int) :
    selectClock p (reorderFactor p.reorder) single = some n ↔ ClockSpec p single n := by
  cases single <;> simp [selectClock, ClockSpec, ordinary_iff, single_clocks_iff,
    scaled_period, abs_mul, ite_eq_iff]

inductive Failure
  | invalidTaps | invalidReorder | reorderLCMOverflow | invalidSyncPeriod
  | emptyMaskParam | maskTypeMismatch
  deriving DecidableEq, Repr

inductive NumericResult
  | error (why : Failure)
  | accepted (clocks : Int)
  deriving DecidableEq, Repr

def finish (p : Parameters) (lcm : Nat) (single : Bool) : NumericResult :=
  match selectClock p lcm single with
  | none => .error .invalidSyncPeriod
  | some n =>
    if 2 ≤ n ∧ n ≤ 4294967295 + 2 then .accepted n else .error .invalidSyncPeriod

theorem finish_iff (p : Parameters) (single : Bool) (n : Int) :
    finish p (reorderFactor p.reorder) single = .accepted n ↔
      ClockSpec p single n ∧ 2 ≤ n ∧ n ≤ 4294967297 := by
  rw [← select_clock_iff]
  unfold finish
  split <;> simp_all [ite_eq_iff, and_comm]

def resolveNumeric (a : Arguments) : NumericResult :=
  let taps := readNumber a.taps
  if ¬(0 < taps ∧ taps.den = 1) then .error .invalidTaps
  else match orders a.reorder with
    | none => .error .invalidReorder
    | some xs =>
      if xs.any (fun x => decide (x ≥ 2^64)) then .error .reorderLCMOverflow
      else match checkedFold ⟨1,0⟩ xs with
        | none => .error .reorderLCMOverflow
        | some s => finish (parameters a xs) s.value (isSingle a.scale)

/-- The final quotient lies just below four. Rounding in the interval
[2, 4) keeps the result within the initializer's relative tolerance. -/
theorem below_four_accepted :
    resolveNumeric (resolveArguments (supplied ⟨1, 16, 9, 1, [1], 9/4 - 1/2^49⟩)) =
      .accepted 4 := by
  decide +kernel

def ValidTaps (a : Arguments) : Prop :=
  ∃ t : Int, scalar a.taps = some (t : ℚ) ∧ 0 < t

theorem valid_taps_iff (a : Arguments) :
    (0 < readNumber a.taps ∧ (readNumber a.taps).den = 1) ↔ ValidTaps a := by
  unfold ValidTaps readNumber
  cases scalar a.taps with
  | none => simp
  | some q =>
    simp only [Option.getD_some, Option.some.injEq]
    constructor
    · rintro ⟨h,d⟩
      have e := Rat.coe_int_num_of_den_eq_one d
      exact ⟨q.num, e.symm, by exact_mod_cast (show (0 : ℚ) < q.num by rw [e]; exact h)⟩
    · rintro ⟨t,rfl,h⟩
      simp [h]

theorem orders_positive {v : Option Value} {xs : List Int} (h : orders v = some xs) :
    ∀ x ∈ xs, 0 < x := by
  rcases (orders_iff _ _).mp h with h | ⟨_,_,_,_,rfl⟩
  · exact h.2
  · simp

def Fits (xs : List Int) : Prop :=
  (∀ x ∈ xs, x < 18446744073709551616) ∧
    (fullFold ⟨1,0⟩ xs).odd ≤ 18446744073709551615

theorem validated_orders (a : Arguments) (ht : ValidTaps a)
    (xs : List Int) (ho : orders a.reorder = some xs) :
    resolveNumeric a =
      if xs.any (fun x => decide (x ≥ 2^64)) ∨
          (fullFold ⟨1,0⟩ xs).odd > 18446744073709551615 then .error .reorderLCMOverflow
      else finish (parameters a xs) (reorderFactor xs) (isSingle a.scale) := by
  have h := reorder_contract xs (orders_positive ho)
  simp only [resolveNumeric, (valid_taps_iff a).mpr ht, ho, h.1]
  by_cases large : xs.any (fun x => decide (x ≥ 2^64)) = true
  · simp only [large, true_or, ite_true, ite_false, not_true_eq_false, and_self]
  · by_cases safe : (fullFold ⟨1,0⟩ xs).odd ≤ 18446744073709551615
    · simp [safe, not_lt.mpr safe, Parts.value, h.2.1, -List.any_eq_true]
    · simp [safe, lt_of_not_ge safe, -List.any_eq_true]

theorem numeric_iff (a : Arguments) (n : Int) :
    resolveNumeric a = .accepted n ↔
      ValidTaps a ∧ ∃ xs, orders a.reorder = some xs ∧ Fits xs ∧
        ClockSpec (parameters a xs) (isSingle a.scale) n ∧ 2 ≤ n ∧ n ≤ 4294967297 := by
  by_cases ht : ValidTaps a
  · cases ho : orders a.reorder with
    | none => simp [resolveNumeric, valid_taps_iff, ht, ho]
    | some xs =>
      rw [validated_orders a ht xs ho]
      have eq := finish_iff (parameters a xs) (isSingle a.scale) n
      change finish _ (reorderFactor xs) _ = _ ↔ _ at eq
      simp [ht, ite_eq_iff, eq, Fits, List.any_eq_true, and_assoc]
  · simp [resolveNumeric, valid_taps_iff, ht]

theorem numeric_cases_exhaustive (a : Arguments) :
    resolveNumeric a = .error .invalidTaps ∨ resolveNumeric a = .error .invalidReorder ∨
    resolveNumeric a = .error .reorderLCMOverflow ∨ resolveNumeric a = .error .invalidSyncPeriod ∨
    ∃ n, resolveNumeric a = .accepted n ∧ 2 ≤ n ∧ n ≤ 4294967297 := by
  unfold resolveNumeric
  dsimp only
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl rfl)
  split
  · exact Or.inr (Or.inr (Or.inl rfl))
  split
  · exact Or.inr (Or.inr (Or.inl rfl))
  unfold finish
  split
  · simp
  split <;> simp_all


/-- The ordinary branch must retain scale, all factors, and the order of
double conversion and multiplication, even if no rounding occurs at defaults. -/
theorem evaluated_formula (p : Parameters) (lcm : Nat) :
    evaluated p lcm =
      binary64 (binary64 (binary64 (binary64
        (binary64 (binary64 p.scale * binary64 p.accumulation) * binary64 p.taps) *
          binary64 p.fftSize) * binary64 lcm) / binary64 p.simultaneousInputs) := rfl

theorem parameter_fields (a : Arguments) (xs : List Int) :
    parameters a xs =
      ⟨(scalar a.accumulation).getD 0, (scalar a.fftSize).getD 0,
       (scalar a.simultaneousInputs).getD 0, (scalar a.taps).getD 0,
       xs, (scalar a.scale).getD 0⟩ := rfl

theorem invalid_order_rejected (a : Arguments) (ht : ValidTaps a)
    (bad : orders a.reorder = none) : resolveNumeric a = .error .invalidReorder := by
  simp [resolveNumeric, valid_taps_iff, ht, bad]

theorem overflow_iff (a : Arguments) (ht : ValidTaps a) (xs : List Int)
    (ho : orders a.reorder = some xs) :
    resolveNumeric a = .error .reorderLCMOverflow ↔
      (∃ x ∈ xs, 18446744073709551616 ≤ x) ∨
      18446744073709551615 < (fullFold ⟨1,0⟩ xs).odd := by
  rw [validated_orders a ht xs ho]
  split
  · rename_i big
    simpa using big
  · rename_i small
    simp at small
    unfold finish
    split <;> simp [ite_eq_iff, not_lt.mpr small.2] <;> exact small.1

theorem invalid_period_iff (a : Arguments) (ht : ValidTaps a) (xs : List Int)
    (ho : orders a.reorder = some xs) (within : Fits xs) :
    resolveNumeric a = .error .invalidSyncPeriod ↔
    ¬∃ n, ClockSpec (parameters a xs) (isSingle a.scale) n ∧ 2 ≤ n ∧ n ≤ 4294967297 := by
  rw [validated_orders a ht xs ho]
  have e : ∀ n, finish (parameters a xs) (reorderFactor xs) (isSingle a.scale) = .accepted n ↔
      ClockSpec (parameters a xs) (isSingle a.scale) n ∧ 2 ≤ n ∧ n ≤ 4294967297 :=
    finish_iff _ _
  simp_rw [← e]
  have small : ¬((xs.any (fun x => decide (x ≥ 2^64))) = true ∨
      (fullFold ⟨1,0⟩ xs).odd > 18446744073709551615) := by
    simpa [Fits] using within
  rw [ite_eq_right small]
  unfold finish
  split
  · simp
  · split <;> simp
end Casper.Blocks.SyncGen.Frontend
