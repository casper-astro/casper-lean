import Std

/-!
Resolved configuration of the pinned `vacc_async` subsystem (SID 1212).
The circuit also has a mathematical semantics outside the initializer image.
Only successful resolutions give admissible asynchronous hardware parameters.
-/

namespace Casper.VaccAsync

inductive ArithmeticMode where
  | signed
  | unsigned
  deriving DecidableEq, Repr

structure RawConfig where
  vecLen : Int
  width : Int
  binaryPoint : Int
  arithmetic : ArithmeticMode
  deriving DecidableEq, Repr

structure Config where
  exponent : Nat
  width : Nat
  width_pos : 0 < width
  binaryPoint : Int
  arithmetic : ArithmeticMode
  deriving Repr

def depth (c : Config) : Nat := 2 ^ c.exponent

theorem depth_positive (c : Config) : 0 < depth c := by
  unfold depth
  exact Nat.pow_pos (by decide)

theorem width_positive (c : Config) : 0 < c.width := c.width_pos

def libraryDefaults : RawConfig := ⟨8, 64, 32, .signed⟩

def initializerDefaultKeys : List String := []

inductive ResolutionError where
  | vecLen | nBits | binPt | depthRange | terminalPrecision
  deriving DecidableEq, Repr

def numericFault (r : RawConfig) : Option ResolutionError :=
  if r.vecLen ≤ 0 then some .vecLen
  else if r.width ≤ 0 ∨ 4096 < r.width then some .nBits
  else if r.binaryPoint < 0 ∨ r.width < r.binaryPoint then some .binPt
  else none

/-- For positive integral exponents, binary64 overflows at 1024. At 54
and above the previous representable number is at least two below the
power of two, so subtraction by one rounds back (ties to even at 54). -/
def depthFault (e : Int) : Option ResolutionError :=
  if 1024 ≤ e ∨ e ≤ 2 then some .depthRange
  else if 53 < e then some .terminalPrecision
  else none

def resolve (r : RawConfig) : Except ResolutionError Config :=
  match numericFault r with
  | some err => .error err
  | none =>
    match depthFault r.vecLen with
    | some err => .error err
    | none => .ok ⟨r.vecLen.toNat, max r.width.toNat 1, by omega,
        r.binaryPoint, r.arithmetic⟩

theorem numeric_validation_order (r : RawConfig) :
    numericFault r =
      if r.vecLen < 1 then some .vecLen
      else if ¬ (1 ≤ r.width ∧ r.width ≤ 4096) then some .nBits
      else if ¬ (0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.width) then some .binPt
      else none := by
  unfold numericFault
  repeat' first | rfl | omega | split

theorem depth_validation_order (e : Int) :
    depthFault e =
      if e < 3 ∨ 1023 < e then some .depthRange
      else if 54 ≤ e then some .terminalPrecision
      else none := by
  unfold depthFault
  repeat' first | rfl | omega | split

theorem complete_configuration_partition (r : RawConfig) :
    resolve r = .error .vecLen ∨ resolve r = .error .nBits ∨
    resolve r = .error .binPt ∨ resolve r = .error .depthRange ∨
    resolve r = .error .terminalPrecision ∨ (∃ c, resolve r = .ok c) := by
  cases h : resolve r with
  | error e => cases e <;> simp
  | ok c => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))))

theorem invalid_values_abort (r : RawConfig) (err : ResolutionError)
    (h : numericFault r = some err) : resolve r = .error err := by
  simp [resolve, h]

theorem short_vector_rejected (r : RawConfig) (ok : numericFault r = none)
    (h : r.vecLen ≤ 2) : resolve r = .error .depthRange := by
  simp [resolve, ok, depthFault, h]

theorem guards_iff (r : RawConfig) :
    (numericFault r = none ∧ depthFault r.vecLen = none) ↔
    3 ≤ r.vecLen ∧ r.vecLen ≤ 53 ∧ 1 ≤ r.width ∧ r.width ≤ 4096 ∧
    0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.width := by
  unfold numericFault depthFault
  repeat' split
  all_goals simp <;> omega

theorem resolved_parameters (r : RawConfig) (c : Config) (h : resolve r = .ok c) :
    3 ≤ r.vecLen ∧ r.vecLen ≤ 53 ∧ 1 ≤ r.width ∧ r.width ≤ 4096 ∧
    0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.width ∧
    (c.exponent : Int) = r.vecLen ∧ (c.width : Int) = r.width ∧
    c.binaryPoint = r.binaryPoint ∧ c.arithmetic = r.arithmetic := by
  unfold resolve at h
  split at h
  · contradiction
  rename_i hn
  split at h
  · contradiction
  rename_i hd
  have bounds := (guards_iff r).mp ⟨hn, hd⟩
  cases h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by simp only; omega, by simp only; omega, rfl, rfl⟩

theorem resolvable_iff (r : RawConfig) :
    (∃ c, resolve r = .ok c) ↔ 3 ≤ r.vecLen ∧ r.vecLen ≤ 53 ∧
      1 ≤ r.width ∧ r.width ≤ 4096 ∧ 0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.width := by
  constructor
  · rintro ⟨c, hc⟩
    have h := resolved_parameters r c hc
    omega
  · intro h
    obtain ⟨hn, hd⟩ := (guards_iff r).mpr h
    simp [resolve, hn, hd]

theorem every_resolved_configuration_represented (c : Config) :
    (∃ r, resolve r = .ok c) ↔ 3 ≤ c.exponent ∧ c.exponent ≤ 53 ∧
      c.width ≤ 4096 ∧ 0 ≤ c.binaryPoint ∧ c.binaryPoint ≤ c.width := by
  constructor
  · rintro ⟨r, hr⟩
    have h := resolved_parameters r c hr
    omega
  · intro h
    cases c with
    | mk e w hw b a =>
      refine ⟨⟨e, w, b, a⟩, ?_⟩
      simp only at h
      obtain ⟨hn, hd⟩ := (guards_iff ⟨e, w, b, a⟩).mpr (by simp only; omega)
      simp only at hd
      simp only [resolve, hn, hd, Int.toNat_natCast, Nat.max_eq_left hw]

theorem no_initializer_fallbacks : initializerDefaultKeys = [] := rfl

theorem mask_defaults_exact :
    libraryDefaults = ⟨8, 64, 32, .signed⟩ ∧
    resolve libraryDefaults = .ok ⟨8, 64, by decide, 32, .signed⟩ := ⟨rfl, rfl⟩

theorem legal_depth_bounds (r : RawConfig) (c : Config) (ok : resolve r = .ok c) :
    8 ≤ depth c ∧ depth c - 1 ≤ 9007199254740991 := by
  have h := resolved_parameters r c ok
  have lo : 2 ^ 3 ≤ depth c := Nat.pow_le_pow_right (by decide) (by omega)
  have hi : depth c ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

def configFor (exponent : Nat) (width : Nat) (hw : 0 < width)
    (binaryPoint : Int) (arithmetic : ArithmeticMode) : Config :=
  ⟨exponent, width, hw, binaryPoint, arithmetic⟩

theorem zero_exponent_boundary (c : Config) (h : c.exponent = 0) :
    depth c = 1 := by simp [depth, h]

theorem positive_exponent_depth (c : Config) (h : 0 < c.exponent) :
    2 ≤ depth c := by
  cases he : c.exponent with
  | zero => omega
  | succ n =>
    have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
    simp only [depth, he, Nat.pow_succ]
    omega

end Casper.VaccAsync
