import CasperLean.Blocks.VaccAsyncInitializer

namespace Casper.VaccAsync

/-- MaskVariables supplies the evaluated marker, the optional style index
and the result of slResolve in this block's workspace. -/
structure Edit where
  expression : String
  evaluated : Bool
  indexedEdit : Bool
  resolved : Option Value

def evalParam (m : Edit) : Option Value :=
  if m.expression.isEmpty || !m.indexedEdit then some (.text m.expression)
  else m.resolved

def emptyCheck (v : Value) (m : Edit) : Option Failure :=
  if isEmptyValue v && m.evaluated && !m.expression.isEmpty then
    match evalParam m with
    | none => some .evaluation
    | some result => if isEmptyValue result then none else some .unexpectedEmpty
  else none

theorem edit_resolution (m : Edit) :
    evalParam m = (if m.expression.isEmpty = true ∨ m.indexedEdit = false then
      some (.text m.expression) else m.resolved) := by simp [evalParam]

theorem empty_check_order (v : Value) (m : Edit) :
    emptyCheck v m =
      if isEmptyValue v = true ∧ m.evaluated = true ∧ m.expression.isEmpty = false then
        match evalParam m with
        | none => some .evaluation
        | some r => if isEmptyValue r then none else some .unexpectedEmpty
      else none := by simp [emptyCheck, and_assoc]

theorem empty_classes (s : String) (n : Int) (b : Bool) (ts : List KeyToken) :
    isEmptyValue (.text s) = s.isEmpty ∧ isEmptyValue (.other b ts) = b ∧
    isEmptyValue (.number s n) = false ∧ isEmptyValue .nan = false ∧
    isEmptyValue (.logical b) = false := ⟨rfl,rfl,rfl,rfl,rfl⟩

def checkEmpty (edits : String → Edit) (key : Args) : Option Failure :=
  key.findSome? (fun p => emptyCheck p.2 (edits p.1))

theorem first_empty_error (edits : String → Edit) (k : String) (v : Value) (tail : Args) :
    checkEmpty edits [] = none ∧ checkEmpty edits ((k,v) :: tail) =
      match emptyCheck v (edits k) with
      | some err => some err
      | none => checkEmpty edits tail := by
  simp only [checkEmpty, List.findSome?_cons]
  cases emptyCheck v (edits k) <;> exact ⟨rfl,rfl⟩

/-- A snapshot is an alternating row cell array. Malformed, non-row or
unreadable snapshots cannot compare equal to the initializer's key. -/
structure Cache where
  version : Value
  hash : Option Nat
  row : Option Args

abbrev HashCell := Args → Nat

/-- The version uses MATLAB isequal on a numeric scalar, without a class
check. The key itself uses same_values, including class and shape. -/
def sameState (hash : HashCell) (old : Option Cache) (key : Args) : Bool :=
  old.any (fun c => asInteger c.version == some 3 &&
    c.hash == some (hash key) && c.row == some key)

theorem same_state_iff (hash : HashCell) (old : Option Cache) (key : Args) :
    sameState hash old key = true ↔
      ∃ c, old = some c ∧ asInteger c.version = some 3 ∧
        c.hash = some (hash key) ∧ c.row = some key := by
  simp [sameState, Option.any_eq_true, and_assoc]

theorem version_cross_class (hash : HashCell) (key : Args) (cls : String) :
    sameState hash (some ⟨.number cls 3, some (hash key), some key⟩) key = true := by
  simp [sameState, asInteger]

theorem hash_collision_misses (hash : HashCell) (key other : Args) (ver : Value)
    (h : other ≠ key) :
    sameState hash (some ⟨ver, some (hash key), some other⟩) key = false := by
  simp [sameState, h]

theorem typed_keys_distinct (n : Int) (a b : String) (ha : a ≠ b)
    (s t : List Nat) (hs : s ≠ t) (p : String) :
    Value.number a n ≠ .number b n ∧
    Value.other false [.cell s,.leaf a [1,1] p] ≠ .other false [.cell t,.leaf a [1,1] p] ∧
    Value.other false [.cell s,.leaf a [1,1] p] ≠ .other false [.cell s,.leaf b [1,1] p] ∧
    Value.nan = .nan := by simp [ha, hs]

structure Saved where
  cache : Option Cache
  parameter : String → Option Value
  persistent : Bool

/-- The first key is the string block_version. This caller always uses
the ordinary pair path, even for libraries. setfield overwrites duplicates. -/
def saveState (hash : HashCell) (library : Bool) (key : Args) : Saved :=
  ⟨if library then none else some ⟨dbl 3, some (hash key), some key⟩,
   fun name => ((key.reverse.find? (fun p => p.1 == name)).map Prod.snd), true⟩

theorem save_exact (hash : HashCell) (lib : Bool) (key : Args) :
    (saveState hash lib key).persistent = true ∧
    (saveState hash lib key).cache =
      (if lib then none else some ⟨.number "double" 3, some (hash key), some key⟩) ∧
    (∀ k, (saveState hash lib key).parameter k =
       (key.reverse.find? (fun p => p.1 == k)).map Prod.snd) := ⟨rfl,rfl,fun _ => rfl⟩

theorem save_reuse (hash : HashCell) (key : Args) :
    sameState hash (saveState hash false key).cache key = true ∧
    sameState hash (saveState hash true key).cache key = false := by
  simp [saveState, sameState, asInteger, dbl]

end Casper.VaccAsync
