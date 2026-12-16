import CasperLean.Fixed.Pipeline.Mask

namespace Casper.Fixed.Pipeline

inductive Datum where
  | cell (pairs : Args)
  | scalar (v : Value)
  deriving DecidableEq

abbrev Key := List (String × Datum)
abbrev Hash := Key → Fin (2^27)

def key (args : Args) : Key :=
  ("defaults", .cell defaults) :: args.map (fun (name,v) => (name,.scalar v))

/-- Missing or unreadable snapshot fields are represented by none. A parameter
    struct is represented by its named fields, in arbitrary order. -/
structure Cache where
  version : Option Nat
  state : Option (Fin (2^27))
  snapshot : Option Key
  parameters : Option Key
  persistent : Bool

def sameState (hash : Hash) (c : Cache) (k : Key) : Bool :=
  decide (c.version = some 3) && decide (c.state = some (hash k)) &&
    decide (c.snapshot = some k)

/-- same_state_exact checks class only at the top of each field. In a cell
    of defaults, isequaln can compare equal numbers across numeric classes. -/
def fieldValue : Datum → Datum
  | .scalar v => .scalar v
  | .cell xs => .cell (xs.map fun (k,v) =>
    (k, match amount v with
        | some z => .number .double z
        | none => v))

theorem scalar_field (v : Value) : fieldValue (.scalar v) = .scalar v := rfl

theorem default_field (s : Storage) (z : Int) :
    fieldValue (.cell [("block_version",.number s z)]) =
      .cell [("block_version",.number .double z)] := rfl

/-- The additional field check is specific to the separate exact helper. -/
def sameStateExact (hash : Hash) (c : Cache) (k : Key) : Bool :=
  sameState hash c k &&
    match c.parameters with
    | none => false
    | some fields => decide (fields.length = k.length) &&
        k.all (fun (name,v) => decide ((fields.lookup name).map fieldValue = some (fieldValue v)))

def saveState (hash : Hash) (library : Bool) (k : Key) : Cache :=
  if library then ⟨none, none, none, some k, true⟩
  else ⟨some 3, some (hash k), some k, some k, true⟩

theorem key_order (v : Value) : key (callback v) =
    [("defaults",.cell [("block_version",.number .double 2)]), ("latency",.scalar v)] := rfl

theorem state_iff (hash : Hash) (c : Cache) (k : Key) :
    sameState hash c k = true ↔ c.version = some 3 ∧ c.state = some (hash k) ∧
      c.snapshot = some k := by simp [sameState, and_assoc]

theorem exact_iff (hash : Hash) (c : Cache) (k : Key) :
    sameStateExact hash c k = true ↔
    c.version = some 3 ∧ c.state = some (hash k) ∧ c.snapshot = some k ∧
    ∃ fields, c.parameters = some fields ∧ fields.length = k.length ∧
      ∀ p ∈ k, (fields.lookup p.1).map fieldValue = some (fieldValue p.2) := by
  cases hp : c.parameters <;> simp [sameStateExact,state_iff,hp,and_assoc]

theorem save_fields (hash : Hash) (k : Key) :
    saveState hash false k = ⟨some 3,some (hash k),some k,some k,true⟩ ∧
    saveState hash true k = ⟨none,none,none,some k,true⟩ := ⟨rfl,rfl⟩

theorem cache_roundtrip (hash : Hash) (k k' : Key) :
    (sameState hash (saveState hash false k) k' = true ↔ k = k') ∧
    sameState hash (saveState hash true k) k' = false := by
  simp [sameState, saveState]
  intro h
  exact congrArg hash h

theorem exact_roundtrip (hash : Hash) (v : Value) :
    sameStateExact hash (saveState hash false (key (callback v))) (key (callback v)) = true := by
  simp [sameStateExact,sameState,saveState,key_order,List.lookup]

theorem exact_fields (hash : Hash) (v : Value) (fields : Option Key) :
    let k := key (callback v)
    sameStateExact hash ⟨some 3,some (hash k),some k,fields,true⟩ k = true ↔
    ∃ ps, fields = some ps ∧ ps.length = 2 ∧
      (ps.lookup "defaults").map fieldValue =
        some (.cell [("block_version",.number .double 2)]) ∧
      ps.lookup "latency" = some (.scalar v) := by
  have single (d : Option Datum) :
      d.map fieldValue = some (.scalar v) ↔ d = some (.scalar v) := by
    cases d with
    | none => simp
    | some x => cases x <;> simp [fieldValue]
  simp [exact_iff,key_order,single,default_field,scalar_field, -Option.map_eq_some_iff]

theorem collision_miss (hash : Hash) (k k' : Key) (h : k ≠ k') (parameters : Option Key) :
    let c : Cache := ⟨some 3,some (hash k'),some k,parameters,true⟩
    sameState hash c k' = false ∧ sameStateExact hash c k' = false := by
  simp [sameStateExact,sameState,h]

theorem class_miss (hash : Hash) (a b : Storage) (h : a ≠ b) (n : Nat) :
    sameState hash (saveState hash false (key (callback (.number a (.ofNat n)))))
      (key (callback (.number b (.ofNat n)))) = false := by
  simp [sameState, saveState, key_order, h]

end Casper.Fixed.Pipeline
