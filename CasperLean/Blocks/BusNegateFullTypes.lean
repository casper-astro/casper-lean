import CasperLean.Mathlib

/-! Shared resolved types for the complete `casper_library_bus/bus_negate` model.
The integer-valued frontend lives in `BusNegateFullConfig`; positive widths and
nonnegative latency are checked there, rather than silently coerced.
-/
namespace Casper.BusNegateFull

inductive Overflow where
  | wrap | saturate | flagError
  deriving DecidableEq, Repr

inductive Mode where
  | fixed | floating
  deriving DecidableEq, Repr

inductive ArithmeticError where
  | overflow
  deriving DecidableEq, Repr

structure Lane where
  width : Nat
  bp : Int
  overflow : Overflow
  deriving DecidableEq, Repr

/-- Resolved, active circuit. Empty initialization is represented separately. -/
structure Circuit where
  lanes : List Lane
  mode : Mode
  fracWidth : Int
  latency : Nat
  misc : Bool
  deriving DecidableEq, Repr

def Circuit.Valid (c : Circuit) : Prop :=
  c.lanes ≠ [] ∧ ∀ l ∈ c.lanes, 0 < l.width ∧ l.bp ≤ (l.width : Int)

end Casper.BusNegateFull
