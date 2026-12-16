import Init

/-!
Resolved data types for the pinned `casper_library_misc/rcs` family.
The integer fields precede Constant-width validation; they intentionally retain
negative timestamps, out-of-range revisions, and non-Boolean shell statuses.
-/

namespace Casper.Rcs

inductive Mode where
  | timestamp
  | git
  | svn
  deriving DecidableEq

structure SectionValues where
  mode : Mode
  timestamp : Int
  revision : Int
  dirty : Int
  deriving DecidableEq

structure RegisterValues where
  app : SectionValues
  lib : SectionValues
  user : Int
  deriving DecidableEq

theorem mode_exhaustive (m : Mode) :
    m = .timestamp ∨ m = .git ∨ m = .svn := by
  cases m with
  | timestamp => exact Or.inl rfl
  | git => exact Or.inr (Or.inl rfl)
  | svn => exact Or.inr (Or.inr rfl)

end Casper.Rcs
