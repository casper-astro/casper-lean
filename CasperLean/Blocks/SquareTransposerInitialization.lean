import CasperLean.Blocks.SquareTransposerConfig

/-!
# Resolved callback control, typed arguments and UserData

The first layer describes the control projection. The executable adapter below
constructs the observations from serialized keys, field metadata, resolved
workspace answers and the previous UserData. Hashing and slResolve are inputs.
-/

namespace Casper.Blocks.SquareTransposer

inductive CacheProbe where
  | failed
  | hit
  | miss
  deriving DecidableEq, Repr

/-- Resolved observations of the source helper, before any mask-type check. -/
structure CacheObservation where
  emptyEvaluationFailed : Bool
  lookupFailed : Bool
  statePresent : Bool
  keyMatches : Bool
  deriving DecidableEq, Repr

def probeCache (observation : CacheObservation) : CacheProbe :=
  if observation.emptyEvaluationFailed then .failed
  else if observation.lookupFailed then .miss
  else if observation.statePresent && observation.keyMatches then .hit else .miss

theorem cache_validation_failure_first (o : CacheObservation)
    (h : o.emptyEvaluationFailed = true) : probeCache o = .failed := by
  simp [probeCache, h]

theorem cache_lookup_failure_is_miss (o : CacheObservation)
    (hv : o.emptyEvaluationFailed = false) (hl : o.lookupFailed = true) :
    probeCache o = .miss := by
  simp [probeCache, hv, hl]

theorem cache_hit_iff (o : CacheObservation) :
    probeCache o = .hit ↔
      o.emptyEvaluationFailed = false ∧ o.lookupFailed = false ∧
      o.statePresent = true ∧ o.keyMatches = true := by
  cases o with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem cache_failed_iff (o : CacheObservation) :
    probeCache o = .failed ↔ o.emptyEvaluationFailed = true := by
  cases o with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

structure InitContext where
  cache : CacheProbe
  maskMatches : Bool
  deriving DecidableEq, Repr

inductive InitOutcome where
  | cacheError
  | cachedNoop
  | maskError
  | parameter (drawing : DrawResult)
  deriving DecidableEq, Repr

def initializerOutcome (context : InitContext) (parameters : Parameters) : InitOutcome :=
  match context.cache with
  | .failed => .cacheError
  | .hit => .cachedNoop
  | .miss => if context.maskMatches then .parameter (resolve parameters) else .maskError

inductive CallbackAction where
  | probeCache
  | raiseCacheError
  | returnCached
  | checkMask
  | raiseMaskError
  | mungeArguments
  | resolveNInputs
  | resolveAsync
  | parameter (action : InitAction)
  deriving DecidableEq, Repr

def initializerActions (context : InitContext) (parameters : Parameters) : List CallbackAction :=
  match context.cache with
  | .failed => [.probeCache, .raiseCacheError]
  | .hit => [.probeCache, .returnCached]
  | .miss =>
    if context.maskMatches then
      [.probeCache, .checkMask, .mungeArguments, .resolveNInputs, .resolveAsync] ++
        (initializationPlan parameters).map CallbackAction.parameter
    else [.probeCache, .checkMask, .raiseMaskError]

/-- Exhaustive control characterization, including the early-return paths.
The final conjunct connects the redraw decision to the full integer partition. -/
theorem initializer_control_contract (context : InitContext) (parameters : Parameters) :
    (initializerOutcome context parameters = .cacheError ↔ context.cache = .failed) ∧
    (initializerOutcome context parameters = .cachedNoop ↔ context.cache = .hit) ∧
    (initializerOutcome context parameters = .maskError ↔
      context.cache = .miss ∧ context.maskMatches = false) ∧
    (∀ drawing, initializerOutcome context parameters = .parameter drawing ↔
      context.cache = .miss ∧ context.maskMatches = true ∧ resolve parameters = drawing) := by
  cases context with
  | mk cache mask => cases cache <;> cases mask <;> simp [initializerOutcome]

theorem initializer_cache_error (mask : Bool) (parameters : Parameters) :
    initializerOutcome ⟨.failed, mask⟩ parameters = .cacheError ∧
    initializerActions ⟨.failed, mask⟩ parameters = [.probeCache, .raiseCacheError] := by
  simp [initializerOutcome, initializerActions]

/-- Cache return precedes mask-type checking and parameter-dependent effects. -/
theorem initializer_cached_noop (mask : Bool) (parameters : Parameters) :
    initializerOutcome ⟨.hit, mask⟩ parameters = .cachedNoop ∧
    initializerActions ⟨.hit, mask⟩ parameters = [.probeCache, .returnCached] := by
  simp [initializerOutcome, initializerActions]

theorem initializer_wrong_mask (parameters : Parameters) :
    initializerOutcome ⟨.miss, false⟩ parameters = .maskError ∧
    initializerActions ⟨.miss, false⟩ parameters =
      [.probeCache, .checkMask, .raiseMaskError] ∧
    CallbackAction.mungeArguments ∉ initializerActions ⟨.miss, false⟩ parameters ∧
    CallbackAction.resolveNInputs ∉ initializerActions ⟨.miss, false⟩ parameters := by
  simp [initializerOutcome, initializerActions]

theorem initializer_redraw_source_order (parameters : Parameters) :
    initializerOutcome ⟨.miss, true⟩ parameters = .parameter (resolve parameters) ∧
    initializerActions ⟨.miss, true⟩ parameters =
      [.probeCache, .checkMask, .mungeArguments, .resolveNInputs, .resolveAsync] ++
        (initializationPlan parameters).map CallbackAction.parameter := by
  simp [initializerOutcome, initializerActions]

/-- The redraw itself remains negative/empty/positive, after the guards. -/
theorem initializer_redraw_partition (parameters : Parameters) :
    (parameters.nInputs < 0 ∧
      initializerOutcome ⟨.miss, true⟩ parameters = .parameter .rejected) ∨
    (parameters.nInputs = 0 ∧
      initializerOutcome ⟨.miss, true⟩ parameters = .parameter .empty) ∨
    (0 < parameters.nInputs ∧
      initializerOutcome ⟨.miss, true⟩ parameters =
        .parameter (.populated parameters.nInputs.toNat parameters.async)) := by
  have h := configuration_partition parameters
  simpa only [initializerOutcome, ↓reduceIte, InitOutcome.parameter.injEq] using h

theorem initializer_negative_before_clear (parameters : Parameters)
    (h : parameters.nInputs < 0) :
    initializerActions ⟨.miss, true⟩ parameters =
      [.probeCache, .checkMask, .mungeArguments, .resolveNInputs, .resolveAsync,
        .parameter .rejectNegative] ∧
    CallbackAction.parameter .deleteLines ∉
      initializerActions ⟨.miss, true⟩ parameters := by
  simp [initializerActions, initializationPlan, h]

theorem initializer_empty_cleans_and_saves (parameters : Parameters)
    (h : parameters.nInputs = 0) :
    initializerActions ⟨.miss, true⟩ parameters =
      [.probeCache, .checkMask, .mungeArguments, .resolveNInputs, .resolveAsync,
        .parameter .deleteLines, .parameter .cleanBlocks,
        .parameter .clearAnnotation, .parameter .saveState] := by
  simp [initializerActions, initializationPlan, h]

theorem initializer_positive_draws_and_saves (parameters : Parameters)
    (h : 0 < parameters.nInputs) :
    initializerActions ⟨.miss, true⟩ parameters =
      [.probeCache, .checkMask, .mungeArguments, .resolveNInputs, .resolveAsync,
        .parameter .deleteLines, .parameter .drawPortsAndChildren,
        .parameter .cleanBlocks, .parameter .setAnnotation, .parameter .saveState] := by
  simp [initializerActions, initializationPlan, show ¬parameters.nInputs < 0 by omega,
    show parameters.nInputs ≠ 0 by omega]

/-- A reported cache hit is not a fresh validation result. Even a negative
resolved argument is not examined on that control path. This is not a claim
that a normal successful prior redraw could have cached that argument. -/
theorem cached_return_does_not_validate_negative (mask async : Bool) :
    resolve ⟨-1, async⟩ = .rejected ∧
    initializerOutcome ⟨.hit, mask⟩ ⟨-1, async⟩ = .cachedNoop ∧
    initializerActions ⟨.hit, mask⟩ ⟨-1, async⟩ = [.probeCache, .returnCached] := by
  simp [resolve, initializerOutcome, initializerActions]


/-! ## MATLAB values in the mask/key domain

Shapes are MATLAB size vectors, with at least two axes and no redundant
trailing singleton dimensions. Data are column-major, already rounded to the
indicated class. A finite component stores that exact value as a rational.
The optional imaginary part records complex storage even when zero. -/
inductive NumericClass where
  | double | single | logical | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq

inductive Component where
  | finite (x : Rat)
  | nan | posInf | negInf
  deriving DecidableEq

structure Scalar where
  re : Component
  im : Option Component := none

inductive Value where
  | numeric (kind : NumericClass) (shape : List Nat) (data : List Scalar)
  | chars (shape : List Nat) (data : List UInt16)
  | cell (shape : List Nat) (data : List Value)

def utf16Unit (c : Char) : List UInt16 :=
  let n := c.toNat
  if n < 65536 then [n.toUInt16] else
    [(55296 + (n - 65536) / 1024).toUInt16, (56320 + (n - 65536) % 1024).toUInt16]

def textValue (s : String) : Value :=
  let u := s.toList.flatMap utf16Unit
  .chars (if u.isEmpty then [0,0] else [1,u.length]) u

def rowCell (xs : List Value) := Value.cell [1,xs.length] xs
def number (x : Rat) (k : NumericClass := .double) : Value :=
  .numeric k [1,1] [{re := .finite x}]

def missingValue : Value := .numeric .double [1,1] [{re := .nan}]

def Value.shape : Value → List Nat
  | .numeric _ s _ | .chars s _ | .cell s _ => s

def Value.empty (v : Value) : Bool := v.shape.contains 0

def Value.sameClass : Value → Value → Bool
  | .numeric k _ _, .numeric l _ _ => k == l
  | .chars .., .chars .. | .cell .., .cell .. => true
  | _, _ => false

def Value.components : Value → List Scalar
  | .numeric _ _ xs => xs
  | .chars _ xs => xs.map fun u => {re := .finite u.toNat}
  | .cell .. => []

def componentEq (nanOK : Bool) (x y : Component) : Bool :=
  x == y && (nanOK || x != .nan)

def scalarEq (nanOK : Bool) (x y : Scalar) : Bool :=
  componentEq nanOK x.re y.re &&
    componentEq nanOK (x.im.getD (.finite 0)) (y.im.getD (.finite 0))

mutual
  def valueEq (strict nanOK : Bool) (a b : Value) : Bool :=
    a.shape == b.shape && (!strict || a.sameClass b) &&
    match a, b with
    | .cell _ xs, .cell _ ys => itemsEq strict nanOK xs ys
    | .cell .., _ | _, .cell .. => false
    | x, y => x.components.length == y.components.length &&
        (List.zipWith (scalarEq nanOK) x.components y.components).all id
  def itemsEq (strict nanOK : Bool) : List Value → List Value → Bool
    | [], [] => true
    | x :: xs, y :: ys => valueEq strict nanOK x y && itemsEq strict nanOK xs ys
    | _, _ => false
end

def isequal := valueEq false false
def isequaln := valueEq false true
def sameValues := valueEq true true

theorem snapshot_cell_contract (s t : List Nat) (xs ys : List Value) :
    sameValues (.cell s xs) (.cell t ys) = (s == t && itemsEq true true xs ys) := by
  simp [sameValues, valueEq, Value.shape, Value.sameClass]

theorem snapshot_cons_contract (x y : Value) (xs ys : List Value) :
    itemsEq true true (x :: xs) (y :: ys) =
      (sameValues x y && itemsEq true true xs ys) := by rw [itemsEq]; rfl

theorem snapshot_numeric_contract (k l : NumericClass) (s t : List Nat) (xs ys : List Scalar) :
    sameValues (.numeric k s xs) (.numeric l t ys) =
      (s == t && k == l && (xs.length == ys.length &&
        (List.zipWith (scalarEq true) xs ys).all id)) := by
  simp [sameValues, valueEq, Value.shape, Value.sameClass, Value.components]

theorem numeric_equality (k l : NumericClass) (s t : List Nat) (xs ys : List Scalar)
    (nanOK : Bool) :
    valueEq false nanOK (.numeric k s xs) (.numeric l t ys) =
      (s == t && (xs.length == ys.length &&
        (List.zipWith (scalarEq nanOK) xs ys).all id)) := by
  simp [valueEq, Value.shape, Value.components]

theorem equality_examples :
    isequal (textValue "𝄞") (.numeric .uint16 [1,2]
      [{re := .finite 55348}, {re := .finite 56606}]) = true ∧
    isequal missingValue missingValue = false ∧ isequaln missingValue missingValue = true ∧
    sameValues (number 3) (.numeric .double [1,1] [{re := .finite 3, im := some (.finite 0)}]) = true ∧
    sameValues (rowCell [rowCell [number 1]]) (rowCell [rowCell [number 1 .logical]]) = false ∧
    isequaln (rowCell [number 1]) (rowCell [number 1 .logical]) = true ∧
    isequal (.chars [0,2] []) (.numeric .double [2,0] []) = false ∧
    sameValues (.cell [0,0] []) (.cell [0,2] []) = false ∧
    isequal (number 3 .int8) (number 3) = true := by decide +kernel

/-! ## Name/value streams. Only odd positions are keys. -/
def directKey (key : Value) : List Value → Option Value
  | name :: v :: rest => if sameValues name key then some v else directKey key rest
  | _ => none

/- The scan descends into the first serialized defaults cell on direct miss. -/
mutual
  def scanDefaults (key : Value) : List Value → Value
    | name :: v :: rest =>
      if sameValues name (textValue "defaults") then fromDefault key v
      else scanDefaults key rest
    | _ => missingValue
  def fromDefault (key : Value) : Value → Value
    | .cell _ nested => (directKey key nested).getD (scanDefaults key nested)
    | _ => missingValue
end

def getVarValue (key : Value) (args : List Value) : Value :=
  (directKey key args).getD (scanDefaults key args)

def getVar (name : String) (args : List Value) := getVarValue (textValue name) args

theorem first_key (key n v : Value) (rest : List Value) :
    directKey key (n :: v :: rest) =
      if sameValues n key then some v else directKey key rest := rfl

theorem recursive_defaults (key : Value) (s : List Nat) (nested rest : List Value)
    (h : directKey key (textValue "defaults" :: .cell s nested :: rest) = none) :
    getVarValue key (textValue "defaults" :: .cell s nested :: rest) =
      getVarValue key nested := by
  unfold getVarValue
  rw [h, Option.getD_none]
  simp only [scanDefaults, fromDefault, show sameValues (textValue "defaults") (textValue "defaults") = true
    from by decide +kernel, ↓reduceIte]

inductive Generator where
  | square | barrel | delay
  deriving DecidableEq

def sizeName : Generator → String
  | .delay => "DelayLen"
  | _ => "n_inputs"

def checkbox (a : Bool) := if a then "on" else "off"

def explicitArgs (g : Generator) (n : Int) (a : Bool) : List Value :=
  [textValue (sizeName g), number n, textValue "async", textValue (checkbox a)]

def defaults : Generator → List Value
  | .square => explicitArgs .square 1 true ++ [textValue "draw_version", number 1]
  | .barrel => explicitArgs .barrel 1 false ++
    [textValue "reg_retiming", textValue "on", textValue "draw_version", number 3]
  | .delay => explicitArgs .delay 9 true ++
    [textValue "reg_retiming", textValue "on", textValue "block_version", number 1]

def serialized (g : Generator) (args : List Value) : List Value :=
  textValue "defaults" :: rowCell (defaults g) :: args

theorem defaults_contract :
    defaults .square = [textValue "n_inputs", number 1, textValue "async", textValue "on",
      textValue "draw_version", number 1] ∧
    defaults .barrel = [textValue "n_inputs", number 1, textValue "async", textValue "off",
      textValue "reg_retiming", textValue "on", textValue "draw_version", number 3] ∧
    defaults .delay = [textValue "DelayLen", number 9, textValue "async", textValue "on",
      textValue "reg_retiming", textValue "on", textValue "block_version", number 1] :=
  ⟨rfl, rfl, rfl⟩

theorem defaults_from_arguments :
    sameValues (getVar "x" [textValue "y", textValue "x", textValue "defaults",
      rowCell [textValue "defaults", rowCell [textValue "x", number 8]],
      textValue "defaults", rowCell [textValue "x", number 7]]) (number 8) = true ∧
    sameValues (getVar "async" (serialized .barrel
      [textValue "async", textValue "on", textValue "async", textValue "off"]))
      (textValue "on") = true := by decide +kernel

/-! ## same_state and eval_param -/
structure MaskField where
  raw : String
  evaluated : Bool
  editSlot : Bool
  resolved : Option Value

def evalParam (f : MaskField) : Option Value :=
  if f.raw.isEmpty || !f.evaluated || !f.editSlot then some (textValue f.raw)
  else f.resolved

def invalidEmpty (f : MaskField) (v : Value) : Bool :=
  v.empty && f.evaluated && !f.raw.isEmpty &&
    match evalParam f with
    | none => true
    | some r => !r.empty

def validatePairs (field : Value → MaskField) : List Value → Bool
  | k :: v :: xs => !invalidEmpty (field k) v && validatePairs field xs
  | _ => true

theorem evaluation_order (f : MaskField) (v k : Value) (field : Value → MaskField)
    (xs : List Value) :
    evalParam f = (if f.raw.isEmpty || !f.evaluated || !f.editSlot
      then some (textValue f.raw) else f.resolved) ∧
    invalidEmpty f v = (v.shape.contains 0 && f.evaluated && !f.raw.isEmpty &&
      match evalParam f with | none => true | some r => !r.shape.contains 0) ∧
    validatePairs field (k :: v :: xs) =
      (!invalidEmpty (field k) v && validatePairs field xs) := ⟨rfl, rfl, rfl⟩

abbrev Fields := List (Value × Value)

/-- A resolved scalar struct. Missing data or failed UserData lookup is none.
A missing state field, like an empty double state, cannot match. -/
structure UserData where
  state : Option Nat
  version : Option Value
  snapshot : Option Value
  parameters : Option Fields

structure Environment where
  field : Value → MaskField
  hash : Value → Nat
  previous : Option UserData
  mask : String
  library : Bool
  persistent : Bool

def cacheKeyMatches (u : UserData) (hash : Value → Nat) (key : Value) : Bool :=
  match u.version, u.state, u.snapshot with
  | some version, some state, some old =>
      isequal version (number 3) && state == hash key && sameValues old key
  | _, _, _ => false

def observe (e : Environment) (args : List Value) : CacheObservation :=
  ⟨!validatePairs e.field args, e.previous.isNone,
    e.previous.any (fun u => u.state.isSome),
    e.previous.any (fun u => cacheKeyMatches u e.hash (rowCell args))⟩

def sameState (e : Environment) (args : List Value) := probeCache (observe e args)

theorem validation_before_lookup (e : Environment) (args : List Value)
    (h : validatePairs e.field args = false) : sameState e args = .failed :=
  cache_validation_failure_first _ (by simp [observe, h])

theorem typed_hit_iff (e : Environment) (args : List Value) :
    sameState e args = .hit ↔ validatePairs e.field args = true ∧
      ∃ u v s old, e.previous = some u ∧ u.version = some v ∧ u.state = some s ∧
        u.snapshot = some old ∧ isequal v (number 3) = true ∧ s = e.hash (rowCell args) ∧
        sameValues old (rowCell args) = true := by
  rw [sameState, cache_hit_iff]
  cases hp : e.previous with
  | none => simp [observe, hp]
  | some u =>
    cases hv : u.version <;> cases hs : u.state <;> cases ho : u.snapshot <;>
      simp [observe, hp, cacheKeyMatches, hv, hs, ho, and_assoc]

/-! ## save_state. The parameter struct has last-assignment semantics.
Order and multiplicity are retained separately in the snapshot. -/
def putField (ps : Fields) (k v : Value) : Fields :=
  (k,v) :: ps.filter fun p => !sameValues p.1 k

def collectFields : List Value → Fields → Fields
  | k :: v :: xs, ps => collectFields xs (putField ps k v)
  | _, ps => ps

def parametersEq (classes : Bool) (ps qs : Fields) : Bool :=
  ps.length == qs.length && ps.all fun p =>
    qs.any fun q => sameValues p.1 q.1 && isequaln p.2 q.2 && (!classes || p.2.sameClass q.2)

def optionalEq (x y : Option Value) : Bool :=
  match x, y with
  | some a, some b => isequaln a b
  | none, none => true
  | _, _ => false

def dataEq (old new : UserData) : Bool :=
  old.state == new.state && optionalEq old.version new.version &&
    optionalEq old.snapshot new.snapshot &&
    match old.parameters, new.parameters with
    | some ps, some qs => parametersEq false ps qs
    | _, _ => false

def makeData (e : Environment) (key : Value) (ps : Fields) : UserData :=
  if e.library then ⟨none, none, none, some ps⟩
  else ⟨some (e.hash key), some (number 3), some key, some ps⟩

inductive SaveResult where
  | odd | unchanged | failed
  | write (data : UserData) (persistent : Bool)

def savePairs (e : Environment) (separate : Bool) (key : Value) (items args : List Value) :
    SaveResult :=
  if args.length % 2 != 0 then .odd else
  let ps := collectFields args []
  let data := makeData e key ps
  if separate && e.persistent && e.previous.any (dataEq · data) then
    match sameState e items with
    | .failed => .failed
    | .hit =>
      if e.previous.any (fun u => u.parameters.any (parametersEq true ps)) then .unchanged
      else .write data true
    | .miss => .write data true
  else .write data true

def saveState (e : Environment) (args : List Value) : SaveResult :=
  match args with
  | .cell s items :: ps => savePairs e true (.cell s items) items ps
  | _ => savePairs e false (rowCell args) args args

theorem save_key_contract (e : Environment) (s : List Nat) (xs args : List Value) (ps : Fields) :
    saveState e (.cell s xs :: args) = savePairs e true (.cell s xs) xs args ∧
    makeData e (.cell s xs) ps =
      (if e.library then ⟨none, none, none, some ps⟩ else
        ⟨some (e.hash (.cell s xs)), some (number 3), some (.cell s xs), some ps⟩) ∧
    savePairs e true (.cell s xs) xs args =
      (if args.length % 2 != 0 then .odd else
       let fields := collectFields args []
       let data := makeData e (.cell s xs) fields
       if e.persistent && e.previous.any (dataEq · data) then
         match sameState e xs with
         | .failed => .failed
         | .hit =>
           if e.previous.any (fun u => u.parameters.any (parametersEq true fields)) then .unchanged
           else .write data true
         | .miss => .write data true
       else .write data true) := ⟨rfl, rfl, by simp [savePairs]⟩

theorem normal_save (e : Environment) (g : Generator) (args : List Value)
    (h : args.length % 2 = 0) :
    saveState e (serialized g args) =
      .write (makeData e (rowCell (serialized g args))
        (collectFields (serialized g args) [])) true := by
  change savePairs e false _ _ _ = _
  have he : (serialized g args).length % 2 = 0 := by simp [serialized]; omega
  simp [savePairs, he]

def invalidate (u : UserData) : UserData :=
  if u.parameters.isSome && u.state.isSome then {u with state := none} else u

def deleteLines (e : Environment) : Environment := {e with previous := e.previous.map invalidate}

theorem invalidation_preserves_parameters (u : UserData) :
    invalidate u = (if u.parameters.isSome && u.state.isSome then {u with state := none} else u) ∧
    (invalidate u).parameters = u.parameters ∧ (invalidate u).snapshot = u.snapshot :=
  ⟨rfl, by unfold invalidate; split <;> rfl, by unfold invalidate; split <;> rfl⟩

theorem incomplete_draw_cannot_hit (e : Environment) (u : UserData) (xs : List Value)
    (h : e.previous = some u) (hp : u.parameters.isSome = true) :
    sameState (deleteLines e) xs ≠ .hit := by
  rw [ne_eq, typed_hit_iff]
  cases hs : u.state <;> simp [deleteLines, h, invalidate, hp, hs]

/-! ## Direct-child identity and reuse -/
structure FoundBlock where
  parent : String
  name : String
  isBlock : Bool
  handle : Nat

def handles (parent name : String) (found : List FoundBlock) : List Nat :=
  ((found.filter fun b => b.isBlock && b.parent == parent && b.name == name).map
    FoundBlock.handle).eraseDups.mergeSort (fun a b => decide (a ≤ b))

theorem handles_membership (parent name : String) (found : List FoundBlock) (h : Nat) :
    h ∈ handles parent name found ↔ ∃ b ∈ found, b.isBlock = true ∧ b.parent = parent ∧
      b.name = name ∧ b.handle = h := by
  simp [handles, List.mem_eraseDups, and_assoc]

theorem unique_handles (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], unique_handles _⟩
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem handles_ascending (parent name : String) (found : List FoundBlock) :
    (handles parent name found).Pairwise (· < ·) := by
  unfold handles
  have sorted := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega)
  apply List.Pairwise.imp (R := fun x y : Nat => decide (x ≤ y) = true ∧ x ≠ y)
    (by simp; omega)
  exact (sorted _).and ((List.mergeSort_perm _ _).nodup_iff.mpr (unique_handles _))

inductive Link where
  | inactive (ancestor : String)
  | resolved (reference : String)
  | unlinked (kind : String)
  | implicit (ancestor kind : String)
  | other

def builtinSource (kind : String) : String :=
  if kind == "SubSystem" || kind == "S-Function" then "" else "built-in/" ++ kind

def linkSource : Link → String
  | .inactive s | .resolved s => s
  | .unlinked k => builtinSource k
  | .implicit s k => if s.isEmpty then builtinSource k else s
  | .other => ""

inductive ReuseAction where
  | add (path : String)
  | multiple
  | setParams (handle : Nat)
  | keep (handle : Nat)
  | replace (handle : Nat) (path : String)
  deriving DecidableEq

def childPath (parent name : String) := parent ++ "/" ++ name.replace "/" "//"

def reuseBlock (parent name ref : String) (found : List FoundBlock)
    (link : Nat → Link) (force hasParams : Bool) : ReuseAction :=
  match handles parent name found with
  | [] => .add (childPath parent name)
  | [h] =>
    if ((linkSource (link h)).replace "\n" " ").toLower == ref.toLower then
      if hasParams then .setParams h else .keep h
    else if force then .setParams h else .replace h (childPath parent name)
  | _ => .multiple

theorem reuse_contract (p n r : String) (bs : List FoundBlock) (link : Nat → Link)
    (force params : Bool) :
    reuseBlock p n r bs link force params =
      match handles p n bs with
      | [] => .add (p ++ "/" ++ n.replace "/" "//")
      | [h] =>
        if ((linkSource (link h)).replace "\n" " ").toLower == r.toLower then
          if params then .setParams h else .keep h
        else if force then .setParams h else .replace h (p ++ "/" ++ n.replace "/" "//")
      | _ => .multiple := by unfold reuseBlock childPath; rfl

/-! ## Typed call path. Only barrel has validateattributes. Square's
integer and delay's integral length are resolved inputs of this adapter. -/
def integerScalar : Value → Option Int
  | .numeric _ [1,1] [⟨.finite x, none⟩] => if x.den == 1 then some x.num else none
  | _ => none

def barrelSize (v : Value) : Option Nat := do
  let n ← integerScalar v
  if n < 0 then none else some n.toNat

theorem barrel_validation (k : NumericClass) (x : Rat) :
    barrelSize (number x k) = (if x.den == 1 then
      if x.num < 0 then none else some x.num.toNat else none) := by
  simp only [barrelSize, number, integerScalar]; split <;> rfl

theorem invalid_barrel_inputs :
    barrelSize (number (-1)) = none ∧ barrelSize (number (1/2)) = none ∧
    barrelSize missingValue = none ∧ barrelSize (textValue "1") = none ∧
    barrelSize (.numeric .double [1,1] [{re := .posInf}]) = none ∧
    barrelSize (.numeric .double [1,1] [{re := .finite 0, im := some (.finite 0)}]) = none ∧
    barrelSize (.numeric .uint8 [0,2] []) = none ∧
    barrelSize (.numeric .double [1,2] [{re := .finite 1}, {re := .finite 2}]) = none ∧
    barrelSize (number 1 .logical) = some 1 ∧ barrelSize (number 0 .uint64) = some 0 := by
  decide +kernel

def maskType : Generator → String
  | .square => "square_transposer"
  | .barrel => "barrel_switcher"
  | .delay => "delay_slr"

inductive Step where
  | checkMask | validateEmpty | lookup | cached | maskError | evalError
  | munge | readSize | readAsync | validateSize | castDouble | invalid | outsideAdapter
  | invalidateState | readLines | deleteEach | draw | clean | clearLabel | label | save
  deriving DecidableEq

structure Decision where
  steps : List Step
  redraw : Option Parameters

def redrawPlan (g : Generator) (p : Parameters) : List Step :=
  if g == .square && p.nInputs < 0 then [.invalid] else
  [.invalidateState, .readLines, .deleteEach] ++
    (if p.nInputs == 0 then [] else [.draw]) ++ [.clean] ++
    (if g == .square then [if p.nInputs == 0 then .clearLabel else .label] else []) ++ [.save]

def resolveCall (g : Generator) (xs : List Value) (steps : List Step) : Decision :=
  let v := getVar (sizeName g) xs
  let a := sameValues (getVar "async" xs) (textValue "on")
  let finish := fun (pre : List Step) (n : Int) =>
    let p : Parameters := ⟨n, a⟩
    Decision.mk (steps ++ pre ++ redrawPlan g p)
      (if g == .square && n < 0 then none else some p)
  if g == .barrel then
    match barrelSize v with
    | none => ⟨steps ++ [.readSize, .readAsync, .validateSize, .invalid], none⟩
    | some n => finish [.readSize, .readAsync, .validateSize, .castDouble, .munge] n
  else
    match integerScalar v with
    | none => ⟨steps ++ [.munge, .readSize, .readAsync, .outsideAdapter], none⟩
    | some n => finish [.munge, .readSize, .readAsync] n

def callback (g : Generator) (e : Environment) (args : List Value) : Decision :=
  let delay := g == .delay
  let ok := e.mask == maskType g
  let xs := serialized g args
  let pre : List Step := if delay then [.checkMask, .validateEmpty] else [.validateEmpty]
  if delay && !ok then ⟨[.checkMask, .maskError], none⟩ else
  match sameState e xs with
  | .failed => ⟨pre ++ [.evalError], none⟩
  | .hit => ⟨pre ++ [.lookup, .cached], none⟩
  | .miss =>
    if ok then resolveCall g xs (pre ++ (if delay then [.lookup] else [.lookup, .checkMask]))
    else ⟨pre ++ [.lookup, .checkMask, .maskError], none⟩

theorem callback_order (e : Environment) (args : List Value) :
    callback .square e args =
      (match sameState e (serialized .square args) with
      | .failed => ⟨[.validateEmpty, .evalError], none⟩
      | .hit => ⟨[.validateEmpty, .lookup, .cached], none⟩
      | .miss =>
        if e.mask == "square_transposer" then resolveCall .square (serialized .square args)
          [.validateEmpty, .lookup, .checkMask]
        else ⟨[.validateEmpty, .lookup, .checkMask, .maskError], none⟩) ∧
    callback .barrel e args =
      (match sameState e (serialized .barrel args) with
      | .failed => ⟨[.validateEmpty, .evalError], none⟩
      | .hit => ⟨[.validateEmpty, .lookup, .cached], none⟩
      | .miss =>
        if e.mask == "barrel_switcher" then resolveCall .barrel (serialized .barrel args)
          [.validateEmpty, .lookup, .checkMask]
        else ⟨[.validateEmpty, .lookup, .checkMask, .maskError], none⟩) ∧
    callback .delay e args =
      (if e.mask == "delay_slr" then
        match sameState e (serialized .delay args) with
        | .failed => ⟨[.checkMask, .validateEmpty, .evalError], none⟩
        | .hit => ⟨[.checkMask, .validateEmpty, .lookup, .cached], none⟩
        | .miss => resolveCall .delay (serialized .delay args) [.checkMask, .validateEmpty, .lookup]
      else ⟨[.checkMask, .maskError], none⟩) := by
  refine ⟨rfl, rfl, ?_⟩
  cases h : e.mask == "delay_slr" <;> simp [callback, maskType, h]

theorem barrel_redraw_order (xs : List Value) (steps : List Step) :
    resolveCall .barrel xs steps =
      match barrelSize (getVar "n_inputs" xs) with
      | none => ⟨steps ++ [.readSize, .readAsync, .validateSize, .invalid], none⟩
      | some n =>
        let p : Parameters := ⟨n, sameValues (getVar "async" xs) (textValue "on")⟩
        ⟨steps ++ [.readSize, .readAsync, .validateSize, .castDouble, .munge] ++
          redrawPlan .barrel p, some p⟩ := rfl

theorem redraw_order (g : Generator) (p : Parameters) :
    redrawPlan g p = (if g == .square && p.nInputs < 0 then [.invalid] else
      [.invalidateState, .readLines, .deleteEach] ++
      (if p.nInputs == 0 then [] else [.draw]) ++ [.clean] ++
      (if g == .square then [if p.nInputs == 0 then .clearLabel else .label] else []) ++
      [.save]) := rfl

theorem key_stream (g : Generator) (xs : List Value) :
    serialized g xs = textValue "defaults" :: .cell [1,(defaults g).length] (defaults g) :: xs ∧
    checkbox true = "on" ∧ checkbox false = "off" := ⟨rfl,rfl,rfl⟩

theorem value_encoding (s : String) (c : Char) (x y : Scalar) (nanOK : Bool) :
    utf16Unit c = (if c.toNat < 0x10000 then [c.toNat.toUInt16] else
      [(0xd800 + (c.toNat - 65536) / 1024).toUInt16,
       (0xdc00 + (c.toNat - 65536) % 1024).toUInt16]) ∧
    textValue s = (let units := s.toList.flatMap utf16Unit
      Value.chars (if units.isEmpty then [0,0] else [1,units.length]) units) ∧
    scalarEq nanOK x y =
      (componentEq nanOK x.re y.re &&
        componentEq nanOK (x.im.getD (.finite 0)) (y.im.getD (.finite 0))) ∧
    componentEq nanOK x.re y.re = (x.re == y.re && (nanOK || x.re != .nan)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem parameter_storage (p q : Fields) (k v : Value) (xs : List Value) (classes : Bool) :
    collectFields (k :: v :: xs) p =
      collectFields xs ((k,v) :: p.filter (fun a => !sameValues a.1 k)) ∧
    parametersEq classes p q =
      (p.length == q.length && p.all fun a =>
        q.any fun b => sameValues a.1 b.1 && isequaln a.2 b.2 &&
          (!classes || a.2.sameClass b.2)) := ⟨rfl,rfl⟩

theorem optionalEq_some (x y : Value) :
    optionalEq (some x) (some y) = isequaln x y := rfl

/-- Repeating a separate drawing key containing NaN skips the persistent write.
The unchanged back-populated fields here contain no NaN. -/
theorem nan_key_skips_save (e : Environment) (hl : e.library = false) (hp : e.persistent = true) :
    let xs := [textValue "x", missingValue]
    let args := [textValue "async", textValue "off"]
    let old := makeData e (rowCell xs) (collectFields args [])
    let prior := {e with previous := some old}
    isequal (rowCell xs) (rowCell xs) = false ∧
    sameState prior xs = .hit ∧ saveState prior (rowCell xs :: args) = .unchanged := by
  dsimp only
  simp only [saveState, rowCell, savePairs, makeData, hl, hp, Bool.false_eq_true, ↓reduceIte,
    sameState, probeCache, observe, Option.any, cacheKeyMatches, dataEq, beq_self_eq_true]
  exact ⟨rfl, rfl, rfl⟩

theorem data_comparison (x y : UserData) :
    dataEq x y = (x.state == y.state && optionalEq x.version y.version &&
      optionalEq x.snapshot y.snapshot &&
      match x.parameters, y.parameters with
      | some ps, some qs => parametersEq false ps qs
      | _, _ => false) := rfl

theorem link_source_contract (s k : String) :
    linkSource (.inactive s) = s ∧ linkSource (.resolved s) = s ∧
    linkSource (.unlinked k) =
      (if k == "SubSystem" || k == "S-Function" then "" else "built-in/" ++ k) ∧
    linkSource (.implicit s k) = (if s.isEmpty then builtinSource k else s) ∧
    linkSource .other = "" := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem parent_delay_lookup (g : Generator) (xs : List Value) (steps : List Step)
    (hg : g ≠ .barrel) :
    resolveCall g xs steps =
      match integerScalar (getVar (sizeName g) xs) with
      | none => ⟨steps ++ [.munge, .readSize, .readAsync, .outsideAdapter], none⟩
      | some n =>
        let p : Parameters := ⟨n, sameValues (getVar "async" xs) (textValue "on")⟩
        ⟨steps ++ [.munge, .readSize, .readAsync] ++ redrawPlan g p,
          if g == .square && n < 0 then none else some p⟩ := by
  cases g <;> first | rfl | contradiction

end Casper.Blocks.SquareTransposer
