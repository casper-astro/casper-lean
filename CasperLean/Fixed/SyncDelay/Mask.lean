import Std

namespace Casper.Fixed.SyncDelay

/-- Branch of isinteger on an already evaluated, nonnegative integral scalar.
    The floating branch carries the represented value after conversion to double. -/
inductive Storage where
  | integer
  | floating
  deriving DecidableEq

structure Config where
  storage : Storage
  delayLen : Nat
  enabled : Bool
  programmable : Bool
  deriving DecidableEq

/-- Typed admission boundary. Other includes arrays, fractions and nonfinite values.
    Flags are resolved truth values of use_enable and prog_delay. -/
inductive MaskValue where
  | scalar (storage : Storage) (value : Int)
  | other

def resolve (raw : MaskValue) (en prog : Bool) : Option Config :=
  match raw with
  | .scalar k (.ofNat d) => some ⟨k, d, en, prog⟩
  | _ => none

theorem resolve_iff (raw : MaskValue) (en prog : Bool) (c : Config) :
    resolve raw en prog = some c ↔
      raw = .scalar c.storage (.ofNat c.delayLen) ∧ c.enabled = en ∧ c.programmable = prog := by
  cases c
  cases raw with
  | other => simp [resolve]
  | scalar k i => cases i <;> simp [resolve, eq_comm, and_assoc] <;> omega

def libraryDefault : Config := ⟨.floating, 4, false, false⟩

theorem default_resolves : resolve (.scalar .floating 4) false false = some libraryDefault := rfl

end Casper.Fixed.SyncDelay
