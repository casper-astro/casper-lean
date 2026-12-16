import CasperLean.Core.Netlist

namespace Casper.Fixed.BusCreate

/-! Evaluated values. The numeric scalar cases distinguish the predicates of
validateattributes. Codes on rejected values preserve their identities in
other positions of an ordered key. Sizes and contents are in MATLAB order,
with canonical representatives for isequaln, including NaNs. -/
inductive NumClass
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq

inductive Value
  | integral (cls : NumClass) (z : ℤ)
  | fractional (cls : NumClass) (data : ℕ)
  | nonfinite (cls : NumClass) (data : ℕ)
  | complex (cls : NumClass) (data : ℕ)
  | nonscalar (cls : NumClass) (shape data : List ℕ)
  | nonnumeric (className : String) (shape data : List ℕ)
  deriving DecidableEq

abbrev Args := List (String × Value)

def defaultInput : Value := .integral .double 2

def resolve : Args → Value
  | [] => defaultInput
  | (name, v) :: rest => if name = "inputNum" then v else resolve rest

def validate : Value → Option ℕ
  | .integral _ z => if 0 ≤ z then some z.toNat else none
  | _ => none

theorem resolve_first (before after : Args) (v : Value)
    (h : ∀ p ∈ before, p.1 ≠ "inputNum") :
    resolve (before ++ ("inputNum", v) :: after) = v := by
  induction before with
  | nil => simp [resolve]
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at h
    simp [resolve, h.1, ih h.2]

theorem resolve_default (args : Args) (h : ∀ p ∈ args, p.1 ≠ "inputNum") :
    resolve args = .integral .double 2 := by
  induction args with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at h
    simp [resolve, h.1, ih h.2]

/-- Exact validation domain, including zero in every numeric class. -/
theorem validate_iff (v : Value) (n : ℕ) :
    validate v = some n ↔ ∃ c, v = .integral c (n : ℤ) := by
  cases v <;> simp [validate]
  omega

theorem negative_rejected (c : NumClass) (z : ℤ) (hz : z < 0) :
    validate (.integral c z) = none := by
  simp [validate, show ¬ 0 ≤ z by omega]

/-- The fixed first pair is ('defaults', { 'inputNum', double(2) }).
The remainder records the supplied pairs in order, including duplicates. -/
structure Key where
  defaults : Args
  supplied : Args
  deriving DecidableEq

def key (a : Args) : Key := ⟨[("inputNum", defaultInput)], a⟩

/-- A cache image with a parameters field. None models missing fields and
empty state. The parameters log is written in setfield order. -/
structure Cache where
  version : Option ℕ
  state : Option ℕ
  snapshot : Option Key
  parameters : Key

abbrev Hash := Key → ℕ

def sameState (hash : Hash) (old : Cache) (a : Args) : Bool :=
  decide (old.version = some 3) && decide (old.state = some (hash (key a))) &&
    decide (old.snapshot = some (key a))

def invalidate (old : Cache) : Cache := { old with state := none }

def save (hash : Hash) (library : Bool) (a : Args) : Cache :=
  if library then ⟨none, none, none, key a⟩
  else ⟨some 3, some (hash (key a)), some (key a), key a⟩

theorem key_exact (a b : Args) : key a = key b ↔ a = b := by simp [key]

theorem cache_exact (hash : Hash) (old : Cache) (a : Args) :
    sameState hash old a = true ↔
      old.version = some 3 ∧ old.state = some (hash (key a)) ∧
      old.snapshot = some ⟨[("inputNum", .integral .double 2)], a⟩ := by
  simp only [sameState, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rfl

/-- No injectivity of hashcell is assumed. Even equal digests, including 0,
cannot turn different ordered typed snapshots into a hit. -/
theorem collision_miss (hash : Hash) (old : Cache) (a : Args)
    (h : old.snapshot ≠ some (key a)) : sameState hash old a = false := by
  simp [sameState, h]

theorem invalidation (hash : Hash) (old : Cache) (a : Args) :
    (invalidate old).parameters = old.parameters ∧ (invalidate old).state = none ∧
    sameState hash (invalidate old) a = false := by
  simp [invalidate, sameState]

theorem save_exact (hash : Hash) (lib : Bool) (a b : Args) :
    (save hash lib a).parameters = key a ∧
    (sameState hash (save hash lib a) b = true ↔ lib = false ∧ a = b) := by
  cases lib <;> simp [sameState, save, key_exact]
  grind

theorem class_change_miss (hash : Hash) (a b : NumClass) (h : a ≠ b) (n : ℕ) :
    sameState hash (save hash false [("inputNum", .integral a n)])
      [("inputNum", .integral b n)] = false := by
  apply collision_miss
  simp [save, key_exact, h]

theorem shape_change_miss (hash : Hash) (c : NumClass) (s t data : List ℕ) (h : s ≠ t)
    (a : Args) (name : String) :
    sameState hash (save hash false ((name, .nonscalar c s data) :: a))
      ((name, .nonscalar c t data) :: a) = false := by
  apply collision_miss
  simp [save, key_exact, h]

end Casper.Fixed.BusCreate
