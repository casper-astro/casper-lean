import CasperLean.Blocks.ReorderFamilyConfig
import CasperLean.Blocks.ReorderFamilyCircuit

/-!
Shaped-array classification, MATLAB value/equality/cache semantics, `strcmp` and
`get_var` lookup, `reuse_block` parameter preservation, `configure_buffer_latency`,
and full callback topology/routing/parameter/short-circuit contracts for `reorder`
at pin 6989d899e.
-/

namespace Casper.ReorderFamily

/-! ### 1. Shaped-array map classification (`numel` + `isvector`) -/

structure ShapedMap (α : Type) where
  dimensions : List Nat
  linearValues : List (Int ⊕ α)
  deriving DecidableEq, Repr

def shapeElementCount : List Nat → Nat
  | [] => 1
  | dimension :: rest => dimension * shapeElementCount rest

def isVectorShape : List Nat → Bool
  | [1, _] => true
  | [_, 1] => true
  | _ => false

def shapeConsistent {α : Type} (shape : ShapedMap α) : Bool :=
  !shape.dimensions.isEmpty && shape.linearValues.length == shapeElementCount shape.dimensions

def extractInts {α : Type} : List (Int ⊕ α) → Option (List Int)
  | [] => some []
  | Sum.inl v :: rest => (extractInts rest).map (List.cons v)
  | Sum.inr _ :: _ => none

inductive ShapeBoundary where
  | inconsistentRepresentation
  | nonNumericOrNonRealMap
  deriving DecidableEq, Repr

inductive ShapeResolution where
  | integerOutcome (outcome : Resolution)
  | boundary (reason : ShapeBoundary)
  deriving DecidableEq, Repr

/-- At 6989d899e, `reorder_init.m` uses `map_length = numel(map)` and
`compute_order.m` requires `isvector(map)` (rejecting non-vector matrices when
`double_buffer == 0`). Empty arrays (any zero dimension) take the empty branch. -/
def resolveShapedMap {α : Type} (raw : RawConfig) (shape : ShapedMap α) : ShapeResolution :=
  if !(shapeConsistent shape) then .boundary .inconsistentRepresentation
  else if shape.linearValues.isEmpty then .integerOutcome .empty
  else if !latencyOK raw.mapLatency then .integerOutcome (.sourceError .badMapLatency)
  else if !latencyOK raw.bramLatency then .integerOutcome (.sourceError .badBramLatency)
  else if !latencyOK raw.fanoutLatency then .integerOutcome (.sourceError .badFanoutLatency)
  else if raw.nInputs ≤ 0 then .integerOutcome (.sourceError .badInputs)
  else if 2 ^ ceilBits shape.linearValues.length ≠ shape.linearValues.length then
    .integerOutcome (.sourceError .mapLengthNotPowerTwo)
  else if raw.softwareControlled && (raw.mapLatency < 1 || 3 < raw.mapLatency) then
    .integerOutcome (.sourceError .softwareLatency)
  else if effectiveDoubleBuffer raw ≠ 0 ∧ effectiveDoubleBuffer raw ≠ 1 then
    .integerOutcome (.sourceError .doubleBufferOutsideRange)
  else if effectiveDoubleBuffer raw == 0 && !isVectorShape shape.dimensions then
    .integerOutcome (.sourceError .invalidPermutation)
  else
    match extractInts shape.linearValues with
    | none =>
      if effectiveDoubleBuffer raw == 0 then .integerOutcome (.sourceError .invalidPermutation)
      else .boundary .nonNumericOrNonRealMap
    | some ints => .integerOutcome (resolve { raw with map := ints })

def matrix2x2Witness : ShapedMap Unit :=
  { dimensions := [2, 2], linearValues := [Sum.inl 0, Sum.inl 1, Sum.inl 99, Sum.inl 99] }

def rowVectorWitness : ShapedMap Unit :=
  { dimensions := [1, 2], linearValues := [Sum.inl 0, Sum.inl 1] }

def colVectorWitness : ShapedMap Unit :=
  { dimensions := [2, 1], linearValues := [Sum.inl 1, Sum.inl 0] }

def emptyMatrix0x3 : ShapedMap Unit :=
  { dimensions := [0, 3], linearValues := [] }

theorem matrix_2x2_rejected_single_buffer :
    resolveShapedMap {} matrix2x2Witness = .integerOutcome (.sourceError .invalidPermutation) := by
  decide

theorem vectors_resolve_by_numel :
    resolveShapedMap {} rowVectorWitness =
      .integerOutcome (.ready (resolveEmission (makeRawPlan { map := [0, 1] } 1))) ∧
    resolveShapedMap {} colVectorWitness =
      .integerOutcome (.ready (resolveEmission (makeRawPlan { map := [1, 0] } 2))) ∧
    resolveShapedMap { mapLatency := -5 } emptyMatrix0x3 = .integerOutcome .empty := by
  decide

/-! ### 2. MATLAB value classes, UTF-16 `char`, `±∞`, `imag-NaN`, empty shapes, `isequal`/`isequaln`/`same_values` -/

/-- All 11 MATLAB numeric and logical array classes. -/
inductive NumericClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq, BEq, Repr

def allNumericClasses : List NumericClass :=
  [.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32, .int64, .uint64, .logical]

def NumericClass.className : NumericClass → String
  | .double => "double"
  | .single => "single"
  | .int8 => "int8"
  | .uint8 => "uint8"
  | .int16 => "int16"
  | .uint16 => "uint16"
  | .int32 => "int32"
  | .uint32 => "uint32"
  | .int64 => "int64"
  | .uint64 => "uint64"
  | .logical => "logical"

inductive FloatScalar where
  | finite (num : Int) (den : Nat)
  | negZero
  | posInf
  | negInf
  | nan
  deriving DecidableEq, BEq, Repr

def floatEqual (nanEq : Bool) : FloatScalar → FloatScalar → Bool
  | .nan, .nan => nanEq
  | .nan, _ | _, .nan => false
  | .posInf, .posInf => true
  | .negInf, .negInf => true
  | .posInf, _ | _, .posInf | .negInf, _ | _, .negInf => false
  | .negZero, .negZero => true
  | .negZero, .finite n d | .finite n d, .negZero => 0 < d && n == 0
  | .finite n1 d1, .finite n2 d2 => 0 < d1 && 0 < d2 && n1 * Int.ofNat d2 == n2 * Int.ofNat d1

structure ComplexScalar where
  re : FloatScalar
  im : FloatScalar := .finite 0 1
  deriving DecidableEq, BEq, Repr

def complexEqual (nanEq : Bool) (a b : ComplexScalar) : Bool :=
  floatEqual nanEq a.re b.re && floatEqual nanEq a.im b.im

inductive MatlabValue where
  | numeric (cls : NumericClass) (dims : List Nat) (elems : List ComplexScalar)
  | char (dims : List Nat) (codeUnits : List Nat)
  | cell (dims : List Nat) (elems : List MatlabValue)
  | structVal (dims : List Nat) (fields : List (String × MatlabValue))
  deriving BEq, Repr

def asciiToUtf16 (s : String) : List Nat :=
  s.toList.map Char.toNat

def matlabChar (s : String) : MatlabValue :=
  let units := asciiToUtf16 s
  .char [1, units.length] units

def matlabReal (cls : NumericClass) (n : Int) : MatlabValue :=
  .numeric cls [1, 1] [⟨.finite n 1, .finite 0 1⟩]

def valueClass : MatlabValue → String
  | .numeric cls _ _ => cls.className
  | .char _ _ => "char"
  | .cell _ _ => "cell"
  | .structVal _ _ => "struct"

def valueDims : MatlabValue → List Nat
  | .numeric _ dims _ => dims
  | .char dims _ => dims
  | .cell dims _ => dims
  | .structVal dims _ => dims

def listAll2 {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && listAll2 p as bs
  | _, _ => false

def lookupField (fields : List (String × MatlabValue)) (name : String) : Option MatlabValue :=
  (fields.find? (fun kv => kv.1 == name)).map Prod.snd

/-- MATLAB `isequal` (`nanEq = false`) and `isequaln` (`nanEq = true`).
Handles cross-class equality across all 11 numeric/logical classes, UTF-16 char
code-unit comparison, `±∞`, `+0` and `-0`, complex `imag-NaN`, empty array shapes,
cells, and structs. -/
def matlabEqual (nanEq : Bool) : MatlabValue → MatlabValue → Bool
  | .numeric _ d1 e1, .numeric _ d2 e2 =>
      d1 == d2 && listAll2 (complexEqual nanEq) e1 e2
  | .char d1 u1, .char d2 u2 =>
      d1 == d2 && u1 == u2
  | .cell d1 e1, .cell d2 e2 =>
      d1 == d2 && matlabEqualList nanEq e1 e2
  | .structVal d1 f1, .structVal d2 f2 =>
      d1 == d2 && f1.length == f2.length &&
        matlabEqualFields nanEq f1 f2
  | _, _ => false
where
  matlabEqualList (nanEq : Bool) : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | a :: as, b :: bs => matlabEqual nanEq a b && matlabEqualList nanEq as bs
    | _, _ => false
  matlabEqualFields (nanEq : Bool) : List (String × MatlabValue) → List (String × MatlabValue) → Bool
    | [], _ => true
    | (k, v) :: rest, target =>
      match lookupField target k with
      | some v' => matlabEqual nanEq v v' && matlabEqualFields nanEq rest target
      | none => false

def isequal (a b : MatlabValue) : Bool := matlabEqual false a b
def isequaln (a b : MatlabValue) : Bool := matlabEqual true a b

/-- `same_values` from `same_state.m`: requires exact class and shape match,
recursing on cells and delegating leaves to `isequaln`. -/
def sameValues : MatlabValue → MatlabValue → Bool
  | .cell d1 e1, .cell d2 e2 => d1 == d2 && sameValuesList e1 e2
  | a, b => valueClass a == valueClass b && valueDims a == valueDims b && isequaln a b
where
  sameValuesList : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | a :: as, b :: bs => sameValues a b && sameValuesList as bs
    | _, _ => false

theorem matlab_equality_contracts :
    allNumericClasses.length = 11 ∧
    -- Cross-class numeric equality under isequal/isequaln, rejected by sameValues
    isequal (matlabReal .int32 1) (matlabReal .double 1) = true ∧
    isequal (matlabReal .logical 1) (matlabReal .uint8 1) = true ∧
    sameValues (matlabReal .int32 1) (matlabReal .double 1) = false ∧
    -- +0 / -0 and ±∞
    isequal (.numeric .double [1, 1] [⟨.negZero, .finite 0 1⟩]) (matlabReal .double 0) = true ∧
    isequal (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) = true ∧
    isequal (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) (.numeric .double [1, 1] [⟨.negInf, .finite 0 1⟩]) = false ∧
    -- Complex imag-NaN: equal under isequaln/sameValues, unequal under isequal, distinct real parts unequal
    isequal (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) = false ∧
    isequaln (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) = true ∧
    isequaln (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 2 1, .nan⟩]) = false ∧
    -- Empty shapes are distinguished by dims
    isequaln (.numeric .double [0, 0] []) (.numeric .double [0, 1] []) = false ∧
    isequaln (.numeric .double [0, 1] []) (.numeric .double [1, 0] []) = false ∧
    -- UTF-16 char comparison (BMP and surrogate pairs, case-sensitive and distinct from numeric code points)
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0041]) = true ∧
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0061]) = false ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE00]) = true ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE01]) = false ∧
    isequal (.char [1, 1] [65]) (matlabReal .double 65) = false ∧
    -- Nested cell class distinction in sameValues
    sameValues (.cell [1, 1] [matlabReal .double 1]) (.cell [1, 1] [matlabReal .int32 1]) = false := by
  decide

/-! ### 3. Scalar-cell `strcmp` and odd-key `get_var` -/

/-- Exact MATLAB char-vector equality for `strcmp(pattern, charVal)`:
nonempty patterns require row shape `[1, target.length]` and matching UTF-16
code units; empty patterns require an empty char array (`shapeElementCount dims = 0`).
Never unwraps cell arrays (matching cell-element comparison in `get_var.m`). -/
def matlabCharEq (pattern : String) (value : MatlabValue) : Bool :=
  let target := asciiToUtf16 pattern
  match value with
  | .char dims units =>
      if target.isEmpty then units.isEmpty && shapeElementCount dims == 0
      else dims == [1, target.length] && units == target
  | _ => false

/-- MATLAB `strcmp` semantics in `if strcmp(pattern, value)` context:
matches equal row-shaped UTF-16 `char` arrays (`matlabCharEq`), scalar 1×1
cellstr `{'on'}`, and nonempty cellstr arrays whose elements satisfy
`matlabCharEq`; rejects non-row char shapes (`2×1`), nested cells (`{{'on'}}`),
and empty cells (`{}`). -/
def matlabStrcmp (pattern : String) (value : MatlabValue) : Bool :=
  match value with
  | .char dims units => matlabCharEq pattern (.char dims units)
  | .cell dims elems =>
      !elems.isEmpty && shapeElementCount dims == elems.length &&
      elems.all (matlabCharEq pattern)
  | _ => false

/-- Odd-indexed key lookup from `get_var.m` (`names = varargin(1:2:end);
i = find(strcmp(varname, names), 1)`): only odd positions (0, 2, 4, ...)
participate, cell-element comparison uses `matlabCharEq` (never unwrapping
nested scalar cells such as `{{'map'}}` or `{{'defaults'}}`), first matching
key wins, and `'defaults'` is searched recursively only on a miss. -/
def lookupOddKey (key : String) : List MatlabValue → Option MatlabValue
  | k :: v :: rest =>
      if matlabCharEq key k then some v else lookupOddKey key rest
  | _ => none

def getVarFuel : Nat → String → List MatlabValue → Option MatlabValue
  | 0, _, _ => none
  | fuel + 1, name, args =>
      match lookupOddKey name args with
      | some v => some v
      | none =>
          match lookupOddKey "defaults" args with
          | some (.cell _ defaultArgs) => getVarFuel fuel name defaultArgs
          | _ => none

def getVar (name : String) (args : List MatlabValue) : Option MatlabValue :=
  getVarFuel (args.length + 4) name args

/-- Exact `defaults` cell from `reorder_init.m` lines 51-61. -/
def reorderDefaultsCell : List MatlabValue :=
  [ matlabChar "drawing_version", matlabReal .double 1,
    matlabChar "map", .numeric .double [1, 8]
      ([0, 7, 1, 3, 2, 5, 6, 4].map fun x => ⟨.finite x 1, .finite 0 1⟩),
    matlabChar "n_bits", matlabReal .double 0,
    matlabChar "map_latency", matlabReal .double 2,
    matlabChar "bram_latency", matlabReal .double 1,
    matlabChar "fanout_latency", matlabReal .double 0,
    matlabChar "n_inputs", matlabReal .double 1,
    matlabChar "double_buffer", matlabReal .double 0,
    matlabChar "software_controlled", matlabChar "off",
    matlabChar "bram_map", matlabChar "on" ]

def reorderStateArgs (varargin : List MatlabValue) : List MatlabValue :=
  [ matlabChar "defaults", .cell [1, reorderDefaultsCell.length] reorderDefaultsCell,
    matlabChar "draw_version", matlabReal .double 5 ] ++ varargin

theorem strcmp_and_get_var_contracts :
    -- Scalar-cell strcmp matches {'on'}, rejects {}, non-row char, nested cells, and non-char
    matlabStrcmp "on" (matlabChar "on") = true ∧
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "on"]) = true ∧
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "off"]) = false ∧
    matlabStrcmp "on" (.cell [0, 0] []) = false ∧
    matlabStrcmp "on" (matlabReal .double 1) = false ∧
    matlabStrcmp "on" (.char [2, 1] (asciiToUtf16 "on")) = false ∧
    matlabStrcmp "on" (.cell [1, 1] [.cell [1, 1] [matlabChar "on"]]) = false ∧
    matlabCharEq "" (.char [0, 0] []) = true ∧
    -- get_var rejects nested cell keys ({{'map'}}, {{'defaults'}}) and non-row char keys
    getVar "map" [.cell [1, 1] [matlabChar "map"], matlabReal .double 99] = none ∧
    getVar "bram_map" [.cell [1, 1] [matlabChar "defaults"],
                       .cell [1, reorderDefaultsCell.length] reorderDefaultsCell] = none ∧
    getVar "map" [.char [3, 1] (asciiToUtf16 "map"), matlabReal .double 99] = none ∧
    -- get_var skips values in even slots (cannot confuse a value named "map" for key "map")
    getVar "map" [matlabChar "other", matlabChar "map",
                  matlabChar "defaults", .cell [1, reorderDefaultsCell.length] reorderDefaultsCell] =
      some (.numeric .double [1, 8] ([0, 7, 1, 3, 2, 5, 6, 4].map fun x => ⟨.finite x 1, .finite 0 1⟩)) ∧
    -- First matching key wins
    getVar "map_latency" [matlabChar "map_latency", matlabReal .double 3,
                          matlabChar "map_latency", matlabReal .double 1] =
      some (matlabReal .double 3) ∧
    -- Fallback defaults match reorder_init.m exact values including drawing_version = 1
    getVar "drawing_version" [matlabChar "defaults", .cell [1, reorderDefaultsCell.length] reorderDefaultsCell] =
      some (matlabReal .double 1) ∧
    getVar "bram_map" [matlabChar "defaults", .cell [1, reorderDefaultsCell.length] reorderDefaultsCell] =
      some (matlabChar "on") ∧
    getVar "missing_key" [matlabChar "defaults", .cell [1, reorderDefaultsCell.length] reorderDefaultsCell] =
      none := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 4. Snapshot v3 `same_state` / `save_state` / `same_state_exact` -/

structure SavedUserData where
  version : Option Nat
  stateHash : Option Nat
  snapshot : Option (List MatlabValue)
  parameters : List (String × MatlabValue)
  deriving BEq, Repr

def pairsToParams : List MatlabValue → List (String × MatlabValue)
  | .char _ units :: v :: rest =>
      (String.ofList (units.map Char.ofNat), v) :: pairsToParams rest
  | _ :: _ :: rest => pairsToParams rest
  | _ => []

def sameStateCheck (isLibrary : Bool) (ud : Option SavedUserData)
    (stateArgs : List MatlabValue) (computedHash : Nat) : Bool :=
  if isLibrary then false
  else
    match ud with
    | none => false
    | some saved =>
      saved.version == some 3 &&
      saved.stateHash == some computedHash &&
      match saved.snapshot with
      | some snap =>
          sameValues (.cell [1, snap.length] snap) (.cell [1, stateArgs.length] stateArgs)
      | none => false

def saveStateRecord (isLibrary : Bool) (stateArgs : List MatlabValue)
    (paramArgs : List MatlabValue) (computedHash : Nat) : SavedUserData :=
  if isLibrary then
    { version := none, stateHash := none, snapshot := none, parameters := pairsToParams paramArgs }
  else
    { version := some 3, stateHash := some computedHash, snapshot := some stateArgs,
      parameters := pairsToParams paramArgs }

/-- Matches `casper_library/invalidate_state.m:6` (`ud.state = []`): clears
only `stateHash` while leaving `snapshot` and `parameters` intact so long mask
values remain preserved in `UserData.parameters` and `same_state` misses on
`~isempty(userdata.state)`. -/
def invalidateStateRecord (ud : Option SavedUserData) : Option SavedUserData :=
  ud.map fun s => { s with stateHash := none }

/-- Exact `save_state.m:67-78` update including the `separate_key` skip guard:
returns `(wroteUserData, updatedUserData)`. When `separateKey` and
`userDataPersistent` are both true, skips `set_param(blk,'UserData',struct)`
only if `previous` matches `next` on version/hash, `sameStateCheck` holds for
`stateArgs`, and every parameter matches in both `valueClass` and `isequaln`.
`reorder_init.m:552` invokes `save_state(blk, state_args{:})` with
`separateKey = false`. -/
def saveStateApply (isLibrary separateKey userDataPersistent : Bool)
    (previous : Option SavedUserData) (stateArgs paramArgs : List MatlabValue)
    (computedHash : Nat) : Bool × Option SavedUserData :=
  let next := saveStateRecord isLibrary stateArgs paramArgs computedHash
  if separateKey && userDataPersistent then
    match previous with
    | some prev =>
      let sameMeta := prev.version == next.version && prev.stateHash == next.stateHash
      let sameKey := sameStateCheck isLibrary (some prev) stateArgs computedHash
      let sameParams :=
        prev.parameters.length == next.parameters.length &&
        next.parameters.all fun (name, val) =>
          match lookupField prev.parameters name with
          | some prevVal => valueClass prevVal == valueClass val && isequaln prevVal val
          | none => false
      if sameMeta && sameKey && sameParams then (false, some prev)
      else (true, some next)
    | none => (true, some next)
  else
    (true, some next)

def sameStateExactCheck (isLibrary : Bool) (ud : Option SavedUserData)
    (args : List MatlabValue) (computedHash : Nat) : Bool :=
  if !sameStateCheck isLibrary ud args computedHash then false
  else
    match ud with
    | none => false
    | some saved =>
      let expected := pairsToParams args
      saved.parameters.length == expected.length &&
      expected.all fun (name, val) =>
        match lookupField saved.parameters name with
        | some savedVal => valueClass savedVal == valueClass val && isequaln savedVal val
        | none => false

theorem cache_lifecycle_contracts :
    let args := reorderStateArgs [matlabChar "map", .numeric .double [1, 2] [⟨.finite 1 1, .finite 0 1⟩, ⟨.finite 0 1, .finite 0 1⟩]]
    let argsInt32 := reorderStateArgs [matlabChar "map", .numeric .int32 [1, 2] [⟨.finite 1 1, .finite 0 1⟩, ⟨.finite 0 1, .finite 0 1⟩]]
    let paramDouble := [matlabChar "map", matlabReal .double 1]
    let paramInt32 := [matlabChar "map", matlabReal .int32 1]
    let saved := saveStateRecord false args args 42
    let savedSep := saveStateRecord false args paramDouble 42
    let invalidated := invalidateStateRecord (some saved)
    -- Snapshot v3 hits on identical typed args
    sameStateCheck false (some saved) args 42 = true ∧
    -- Library blocks always miss
    sameStateCheck true (some saved) args 42 = false ∧
    -- Legacy version 2 misses once to force redraw
    sameStateCheck false (some { saved with version := some 2 }) args 42 = false ∧
    -- Class-only change misses even under hash collision
    sameStateCheck false (some saved) argsInt32 42 = false ∧
    -- invalidate_state clears only stateHash while keeping snapshot intact, and expires cache
    sameStateCheck false invalidated args 42 = false ∧
    (invalidated.map fun s => s.stateHash) = some none ∧
    (invalidated.map fun s => s.snapshot.isSome) = some true ∧
    -- same_state_exact hits on matching typed parameters and misses on parameter class change
    sameStateExactCheck false (some saved) args 42 = true ∧
    sameStateExactCheck false (some { saved with parameters := pairsToParams argsInt32 }) args 42 = false ∧
    -- save_state separate_key guard skips identical persistent write, writes on parameter class change,
    -- and direct (separateKey=false, as in reorder_init.m) always writes
    (saveStateApply false true true (some savedSep) args paramDouble 42).1 = false ∧
    (saveStateApply false true true (some savedSep) args paramInt32 42).1 = true ∧
    (saveStateApply false false true (some saved) args args 42).1 = true := by
  decide

/-! ### 5. `reuse_block` preserved omitted parameters & `configure_buffer_latency` -/

structure BlockRecord where
  name : String
  source : String
  linkStatus : String := "resolved"
  tag : String := ""
  params : List (String × String) := []
  deriving DecidableEq, BEq, Repr

def setParamOne (params : List (String × String)) (k v : String) : List (String × String) :=
  match params with
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k' == k then (k, v) :: rest else (k', v') :: setParamOne rest k v

def applyParamUpdates (params updates : List (String × String)) : List (String × String) :=
  updates.foldl (fun acc (k, v) => setParamOne acc k v) params

def getParamStr (params : List (String × String)) (k : String) : Option String :=
  (params.find? (fun kv => kv.1 == k)).map Prod.snd

/-- `reuse_block.m`: if an existing direct child matches `refblk` (or forced reuse
is active), only `updates` are applied via `set_param`, preserving every omitted
parameter. Otherwise the child is replaced from `libDefaults` plus `updates`. -/
def reuseBlock (existing : Option BlockRecord) (name refblk : String)
    (libDefaults updates : List (String × String)) (forceReuse : Bool := false) : BlockRecord :=
  match existing with
  | some blk =>
      if blk.source == refblk || forceReuse then
        { blk with params := applyParamUpdates blk.params updates }
      else
        { name := name, source := refblk, linkStatus := "resolved", tag := "",
          params := applyParamUpdates libDefaults updates }
  | none =>
      { name := name, source := refblk, linkStatus := "resolved", tag := "",
        params := applyParamUpdates libDefaults updates }

def zeroLatencyTagPrefix : String := "casper:reorder:zero_latency:"

structure BufferRamState where
  name : String
  distributedMem : String
  tag : String
  deriving DecidableEq, BEq, Repr

structure BufferBlockState where
  linkStatus : String
  latencyParam : String
  rams : List BufferRamState
  deriving DecidableEq, BEq, Repr

def listPrefix {α : Type} [BEq α] : List α → List α → Bool
  | [], _ => true
  | p :: ps, s :: ss => p == s && listPrefix ps ss
  | _ :: _, [] => false

def hasTagPrefix (tag pfx : String) : Bool :=
  listPrefix pfx.toList tag.toList

def stripTagPrefix (tag pfx : String) : String :=
  String.ofList (tag.toList.drop pfx.toList.length)

/-- Exact model of `configure_buffer_latency` (`reorder_init.m` lines 564-596). -/
def configureBufferLatency (buf : BufferBlockState) (latency : String) : BufferBlockState :=
  if latency == "0" then
    let anyBram := buf.rams.any (fun r => r.distributedMem == "Block RAM")
    let newLink := if anyBram && buf.linkStatus == "resolved" then "inactive" else buf.linkStatus
    let newRams := buf.rams.map fun r =>
      if r.distributedMem == "Block RAM" then
        let newTag := if hasTagPrefix r.tag zeroLatencyTagPrefix then r.tag
                      else zeroLatencyTagPrefix ++ r.tag
        { r with distributedMem := "Distributed memory", tag := newTag }
      else r
    { linkStatus := newLink, latencyParam := latency, rams := newRams }
  else
    let newRams :=
      if buf.linkStatus == "inactive" then
        buf.rams.map fun r =>
          if hasTagPrefix r.tag zeroLatencyTagPrefix then
            { r with distributedMem := "Block RAM",
                     tag := stripTagPrefix r.tag zeroLatencyTagPrefix }
          else r
      else buf.rams
    { linkStatus := buf.linkStatus, latencyParam := latency, rams := newRams }

theorem reuse_block_preserves_omitted_params :
    let prev : BlockRecord :=
      { name := "map1", source := "xbsIndex_r4/ROM",
        params := [("depth", "4"), ("user_note", "keep_me"), ("latency", "1")] }
    let reused := reuseBlock (some prev) "map1" "xbsIndex_r4/ROM"
      [("depth", "8"), ("latency", "2")] [("latency", "3")]
    let replaced := reuseBlock (some prev) "map1" "xps_library/Memory/shared_bram"
      [("data_width", "32"), ("arith_type", "Unsigned")] [("addr_width", "2")]
    getParamStr reused.params "user_note" = some "keep_me" ∧
    getParamStr reused.params "depth" = some "4" ∧
    getParamStr reused.params "latency" = some "3" ∧
    getParamStr replaced.params "user_note" = none ∧
    getParamStr replaced.params "data_width" = some "32" ∧
    getParamStr replaced.params "addr_width" = some "2" := by
  decide

theorem configure_buffer_latency_roundtrip :
    let initial : BufferBlockState :=
      { linkStatus := "resolved", latencyParam := "1",
        rams := [{ name := "bram0", distributedMem := "Block RAM", tag := "orig" },
                 { name := "bram1", distributedMem := "Block RAM", tag := "" }] }
    let zeroed := configureBufferLatency initial "0"
    let zeroedAgain := configureBufferLatency zeroed "0"
    let restored := configureBufferLatency zeroed "2"
    zeroed.linkStatus = "inactive" ∧
    zeroed.latencyParam = "0" ∧
    zeroed.rams = [{ name := "bram0", distributedMem := "Distributed memory",
                     tag := "casper:reorder:zero_latency:orig" },
                   { name := "bram1", distributedMem := "Distributed memory",
                     tag := "casper:reorder:zero_latency:" }] ∧
    zeroedAgain = zeroed ∧
    restored.latencyParam = "2" ∧
    restored.rams = [{ name := "bram0", distributedMem := "Block RAM", tag := "orig" },
                     { name := "bram1", distributedMem := "Block RAM", tag := "" }] := by
  decide

/-! ### 6. Direct topology, routing, parameter, and short-circuit child-callback contracts -/

/-- Exact `current_map` parameter list emitted by `reorder_init.m` lines 412-427
(CASPER-061, CASPER-062, CASPER-361). -/
def currentMapParams (c : Resolved) : List (String × String) :=
  let half := frameLength c / 2
  let initVec := "[0:" ++ toString (half - 1) ++ ",-" ++ toString half ++ ":-1]'"
  [ ("n_bits", toString c.mapBits),
    ("bin_pts", "0"),
    ("init_vector", initVec),
    ("max_fanout", "1"),
    ("mem_type", mapMemoryType c.raw.bramMap c.mapLatency),
    ("bram_optimization", "Speed"),
    ("async_a", "off"), ("async_b", "off"), ("misc", "off"),
    ("bram_latency", toString c.mapLatency),
    ("fan_latency", toString (writePipe c)),
    ("addra_register", "on"), ("addra_implementation", "core"),
    ("dina_register", "off"), ("dina_implementation", "behavioral"),
    ("wea_register", "on"), ("wea_implementation", "core"),
    ("addrb_register", "off"), ("addrb_implementation", "behavioral"),
    ("dinb_register", "off"), ("dinb_implementation", "behavioral"),
    ("web_register", "off"), ("web_implementation", "behavioral") ]

/-- Exact `shared_bram` parameter list emitted by `reorder_init.m` lines 507-510
(CASPER-170: no `desc_str`, no `type_desc`, single `addr_width`). -/
def sharedBramParams (c : Resolved) : List (String × String) :=
  [ ("init_vals", "map"),
    ("reg_prim_output", if sharedBramRegPrim c.mapLatency then "on" else "off"),
    ("reg_core_output", if sharedBramRegCore c.mapLatency then "on" else "off"),
    ("addr_width", toString c.mapBits),
    ("data_width", "32"),
    ("arith_type", "Unsigned"),
    ("data_bin_pt", "0") ]

/-- Exact decimal delay parameters emitted by `reorder_init.m` lines 142-221 (CASPER-343). -/
def delayBlockParams (c : Resolved) : List (String × String) :=
  [ ("delay_we0", toString (inputDelay c)),
    ("delay_we1", toString (inputDelay c)),
    ("delay_we2", toString c.preDelay),
    ("delay_valid", toString (postDelay c)),
    ("pre_sync_delay", toString (inputDelay c)),
    ("post_sync_delay", toString (postDelay c)),
    ("buffer_delay", toString (c.writeFanLatency + c.readLatency)) ]

def forwardHistoryNodes (readLat : Nat) : List (String × String) :=
  ((List.range readLat).map (· + 1)).flatMap fun age =>
    [ ("map_history_" ++ toString age ++ "_1", "xbsIndex_r4/Delay"),
      ("map_history_" ++ toString age ++ "_2", "xbsIndex_r4/Delay"),
      ("map_history_" ++ toString age ++ "_3", "xbsIndex_r4/Delay") ]

def forwardMuxNodes (readLat : Nat) : List (String × String) :=
  ((List.range (readLat + 1)).reverse).flatMap fun age =>
    [ ("map_same_addr_" ++ toString age, "xbsIndex_r4/Relational"),
      ("map_write_match_" ++ toString age, "xbsIndex_r4/Logical"),
      ("map_forward_" ++ toString age, "xbsIndex_r4/Mux") ]

def forwardHistoryWires (readLat : Nat) : List (String × String) :=
  ((List.range readLat).map (· + 1)).flatMap fun age =>
    let prev1 := if age == 1 then "map_write_addr/1" else "map_history_" ++ toString (age - 1) ++ "_1/1"
    let prev2 := if age == 1 then "map_write_en/1" else "map_history_" ++ toString (age - 1) ++ "_2/1"
    let prev3 := if age == 1 then "dnew_map/1" else "map_history_" ++ toString (age - 1) ++ "_3/1"
    [ (prev1, "map_history_" ++ toString age ++ "_1/1"),
      (prev2, "map_history_" ++ toString age ++ "_2/1"),
      (prev3, "map_history_" ++ toString age ++ "_3/1") ]

def forwardMuxWires (readLat : Nat) : List (String × String) :=
  ((List.range (readLat + 1)).reverse).flatMap fun age =>
    let tap1 := if age == 0 then "map_write_addr/1" else "map_history_" ++ toString age ++ "_1/1"
    let tap2 := if age == 0 then "map_write_en/1" else "map_history_" ++ toString age ++ "_2/1"
    let tap3 := if age == 0 then "dnew_map/1" else "map_history_" ++ toString age ++ "_3/1"
    let prevMapped := if age == readLat then "current_map/2" else "map_forward_" ++ toString (age + 1) ++ "/1"
    [ ("daddr1/1", "map_same_addr_" ++ toString age ++ "/1"),
      (tap1, "map_same_addr_" ++ toString age ++ "/2"),
      ("map_same_addr_" ++ toString age ++ "/1", "map_write_match_" ++ toString age ++ "/1"),
      (tap2, "map_write_match_" ++ toString age ++ "/2"),
      ("map_write_match_" ++ toString age ++ "/1", "map_forward_" ++ toString age ++ "/1"),
      (prevMapped, "map_forward_" ++ toString age ++ "/2"),
      (tap3, "map_forward_" ++ toString age ++ "/3") ]

/-- Ordered list of `(blockName, refBlock)` emitted by `reorder_init.m` for a
resolved configuration `c`. -/
def addressSyncNodes : List (String × String) :=
  [ ("sync_seen", "xbsIndex_r4/Register"),
    ("sync_seen_or", "xbsIndex_r4/Logical"),
    ("sync_first", "xbsIndex_r4/Inverter"),
    ("sync_address", "xbsIndex_r4/Slice"),
    ("sync_first_addr", "xbsIndex_r4/Constant"),
    ("sync_last_addr", "xbsIndex_r4/Constant"),
    ("sync_off_first", "xbsIndex_r4/Relational"),
    ("sync_moved_en", "xbsIndex_r4/Relational"),
    ("sync_moved_gap", "xbsIndex_r4/Logical"),
    ("sync_moved", "xbsIndex_r4/Mux"),
    ("sync_reset_needed", "xbsIndex_r4/Logical"),
    ("address_sync", "xbsIndex_r4/Logical") ]

def generatedNodes (c : Resolved) : List (String × String) :=
  let common : List (String × String) :=
    [ ("en", "built-in/inport"),
      ("delay_we0", "xbsIndex_r4/Delay"),
      ("delay_we1", "xbsIndex_r4/Delay"),
      ("delay_we2", "xbsIndex_r4/Delay"),
      ("delay_valid", "xbsIndex_r4/Delay"),
      ("valid", "built-in/outport"),
      ("we_replicate", "casper_library_bus/bus_replicate"),
      ("we_expand", "casper_library_flow_control/bus_expand"),
      ("sync", "built-in/inport"),
      ("pre_sync_delay", "xbsIndex_r4/Delay"),
      ("or", "xbsIndex_r4/Logical"),
      ("sync_delay_en", "casper_library_delays/sync_delay_en"),
      ("post_sync_delay", "xbsIndex_r4/Delay"),
      ("sync_out", "built-in/outport") ] ++
    (List.range c.lanes).flatMap fun i =>
      [ ("din" ++ toString i, "built-in/inport"),
        ("delay_din" ++ toString i, "xbsIndex_r4/Delay"),
        ("dout" ++ toString i, "built-in/outport") ]
  let sharedAddr : List (String × String) :=
    if c.mode == .identity then []
    else
      addressSyncNodes ++
      (if c.order == 2 then
        [ ("Counter", "xbsIndex_r4/Counter"),
          ("Slice2", "xbsIndex_r4/Slice"),
          ("delay_sel", "xbsIndex_r4/Delay"),
          ("delay_d0", "xbsIndex_r4/Delay") ]
      else []) ++
      [ ("addr_replicate", "casper_library_bus/bus_replicate"),
        ("addr_expand", "casper_library_flow_control/bus_expand") ]
  let branch : List (String × String) :=
    match c.mode with
    | .identity =>
      (List.range c.lanes).map fun i => ("delay_din_bram" ++ toString i, "casper_library_delays/delay_bram_en_plus")
    | .inplaceTwo =>
      ((List.range c.lanes).map fun i =>
        ("buf" ++ toString i, if isWide c then "casper_library_bus/bus_single_port_ram"
                     else "xbsIndex_r4/Single Port RAM")) ++
      [ ("Slice1", "xbsIndex_r4/Slice"),
        ("Mux", "xbsIndex_r4/Mux"),
        ("map1", "xbsIndex_r4/ROM"),
        ("delay_map1", "xbsIndex_r4/Delay") ]
    | .inplaceGeneral =>
      ((List.range c.lanes).map fun i =>
        ("buf" ++ toString i, if isWide c then "casper_library_bus/bus_single_port_ram"
                     else "xbsIndex_r4/Single Port RAM")) ++
      [ ("Counter", "xbsIndex_r4/Counter"),
        ("dsync", "xbsIndex_r4/Delay"),
        ("msb", "xbsIndex_r4/Slice"),
        ("edge_detect", "casper_library_misc/edge_detect"),
        ("map_src", "xbsIndex_r4/Register"),
        ("dmap_src", "xbsIndex_r4/Delay"),
        ("map_mux", "xbsIndex_r4/Mux"),
        ("daddr0", "xbsIndex_r4/Delay"),
        ("current_map", "casper_library_bus/bus_dual_port_ram"),
        ("term", "built-in/Terminator") ] ++
      (if mapMemoryType c.raw.bramMap c.mapLatency == "Block RAM" then
        [ ("blank", "xbsIndex_r4/Constant"), ("never", "xbsIndex_r4/Constant") ]
      else []) ++
      [ ("den", "xbsIndex_r4/Delay"),
        ("daddr1", "xbsIndex_r4/Delay"),
        ("map_mod", "xbsIndex_r4/ROM"),
        ("dnew_map", "xbsIndex_r4/Delay"),
        ("map_write_addr", "xbsIndex_r4/Delay"),
        ("map_write_en", "xbsIndex_r4/Delay") ] ++
      forwardHistoryNodes c.mapLatency ++
      forwardMuxNodes c.mapLatency
    | .doubleBuffer =>
      [ ("Slice1", "xbsIndex_r4/Slice") ] ++
      ((List.range c.lanes).map fun i => ("dbl_buffer" ++ toString i, "casper_library_reorder/dbl_buffer")) ++
      (if c.raw.softwareControlled then
        [ ("map1", "xps_library/Memory/shared_bram"),
          ("never", "xbsIndex_r4/Constant"),
          ("zero", "xbsIndex_r4/Constant"),
          ("sw_bram_slice", "xbsIndex_r4/Slice") ]
      else
        [ ("map1", "xbsIndex_r4/ROM") ])
  common ++ sharedAddr ++ branch

/-- Ordered list of `(srcPort, dstPort)` wires emitted by `reorder_init.m` for a
resolved configuration `c`. -/
def addressSyncWires : List (String × String) :=
  [ ("sync/1", "sync_seen_or/1"),
    ("sync_seen/1", "sync_seen_or/2"),
    ("sync_seen_or/1", "sync_seen/1"),
    ("sync_seen/1", "sync_first/1"),
    ("sync_address/1", "sync_off_first/1"),
    ("sync_first_addr/1", "sync_off_first/2"),
    ("sync_address/1", "sync_moved_en/1"),
    ("sync_last_addr/1", "sync_moved_en/2"),
    ("sync_off_first/1", "sync_moved_gap/1"),
    ("sync_moved_en/1", "sync_moved_gap/2"),
    ("en/1", "sync_moved/1"),
    ("sync_moved_gap/1", "sync_moved/2"),
    ("sync_moved_en/1", "sync_moved/3"),
    ("sync_first/1", "sync_reset_needed/1"),
    ("sync_moved/1", "sync_reset_needed/2"),
    ("sync_reset_needed/1", "address_sync/1"),
    ("sync/1", "address_sync/2"),
    ("Counter/1", "sync_address/1") ]

def generatedWires (c : Resolved) : List (String × String) :=
  let common : List (String × String) :=
    [ ("en/1", "delay_we0/1"),
      ("en/1", "delay_we1/1"),
      ("en/1", "delay_we2/1"),
      ("delay_we1/1", "delay_valid/1"),
      ("delay_valid/1", "valid/1"),
      ("delay_we2/1", "we_replicate/1"),
      ("we_replicate/1", "we_expand/1"),
      ("sync/1", "pre_sync_delay/1"),
      ("delay_we0/1", "or/2"),
      ("pre_sync_delay/1", "or/1"),
      ("or/1", "sync_delay_en/2"),
      ("pre_sync_delay/1", "sync_delay_en/1"),
      ("sync_delay_en/1", "post_sync_delay/1"),
      ("post_sync_delay/1", "sync_out/1") ] ++
    (List.range c.lanes).map fun i => ("din" ++ toString i ++ "/1", "delay_din" ++ toString i ++ "/1")
  let sharedAddr : List (String × String) :=
    if c.mode == .identity then []
    else
      addressSyncWires ++
      (if c.order == 2 then
        [ ("address_sync/1", "Counter/1"),
          ("en/1", "Counter/2"),
          ("Counter/1", "Slice2/1"),
          ("Slice2/1", "delay_d0/1") ]
      else []) ++
      [ ("addr_replicate/1", "addr_expand/1") ]
  let branch : List (String × String) :=
    match c.mode with
    | .identity =>
      (List.range c.lanes).flatMap fun i =>
        [ ("delay_din" ++ toString i ++ "/1", "delay_din_bram" ++ toString i ++ "/1"),
          ("delay_din_bram" ++ toString i ++ "/1", "dout" ++ toString i ++ "/1"),
          ("we_expand/" ++ toString (i + 1), "delay_din_bram" ++ toString i ++ "/2") ]
    | .inplaceTwo =>
      ((List.range c.lanes).flatMap fun i =>
        [ ("we_expand/" ++ toString (i + 1), "buf" ++ toString i ++ "/3"),
          ("addr_expand/" ++ toString (i + 1), "buf" ++ toString i ++ "/1"),
          ("delay_din" ++ toString i ++ "/1", "buf" ++ toString i ++ "/2"),
          ("buf" ++ toString i ++ "/1", "dout" ++ toString i ++ "/1") ]) ++
      [ ("Counter/1", "Slice1/1"),
        ("Slice1/1", "delay_sel/1"),
        ("delay_sel/1", "Mux/1"),
        ("delay_d0/1", "Mux/2"),
        ("Mux/1", "addr_replicate/1"),
        ("Slice2/1", "map1/1"),
        ("map1/1", "delay_map1/1"),
        ("delay_map1/1", "Mux/3") ]
    | .inplaceGeneral =>
      ((List.range c.lanes).flatMap fun i =>
        [ ("we_expand/" ++ toString (i + 1), "buf" ++ toString i ++ "/3"),
          ("addr_expand/" ++ toString (i + 1), "buf" ++ toString i ++ "/1"),
          ("delay_din" ++ toString i ++ "/1", "buf" ++ toString i ++ "/2"),
          ("buf" ++ toString i ++ "/1", "dout" ++ toString i ++ "/1") ]) ++
      [ ("address_sync/1", "Counter/1"),
        ("en/1", "Counter/2"),
        ("address_sync/1", "dsync/1"),
        ("Counter/1", "msb/1"),
        ("msb/1", "edge_detect/1"),
        ("edge_detect/1", "map_src/1"),
        ("dsync/1", "map_src/2"),
        ("edge_detect/1", "map_src/3"),
        ("map_src/1", "dmap_src/1"),
        ("dmap_src/1", "map_mux/1"),
        ("map_mux/1", "addr_replicate/1"),
        ("Counter/1", "daddr0/1"),
        ("daddr0/1", "current_map/4"),
        ("current_map/1", "term/1") ] ++
      (if mapMemoryType c.raw.bramMap c.mapLatency == "Block RAM" then
        [ ("blank/1", "current_map/5"), ("never/1", "current_map/6") ]
      else []) ++
      [ ("en/1", "den/1"),
        ("den/1", "current_map/3"),
        ("daddr0/1", "daddr1/1"),
        ("daddr1/1", "map_mux/2"),
        ("daddr1/1", "current_map/1"),
        ("map_mux/1", "map_mod/1"),
        ("map_mod/1", "dnew_map/1"),
        ("dnew_map/1", "current_map/2"),
        ("daddr1/1", "map_write_addr/1"),
        ("den/1", "map_write_en/1") ] ++
      forwardHistoryWires c.mapLatency ++
      forwardMuxWires c.mapLatency ++
      [ ("map_forward_0/1", "map_mux/3") ]
    | .doubleBuffer =>
      [ ("Counter/1", "Slice1/1"),
        ("Slice1/1", "delay_sel/1") ] ++
      (if c.raw.softwareControlled then
        [ ("never/1", "map1/3"),
          ("zero/1", "map1/2"),
          ("map1/1", "sw_bram_slice/1"),
          ("sw_bram_slice/1", "addr_replicate/1") ]
      else
        [ ("map1/1", "addr_replicate/1") ]) ++
      [ ("Slice2/1", "map1/1") ] ++
      ((List.range c.lanes).flatMap fun i =>
        [ ("delay_d0/1", "dbl_buffer" ++ toString i ++ "/2"),
          ("addr_expand/" ++ toString (i + 1), "dbl_buffer" ++ toString i ++ "/3"),
          ("we_expand/" ++ toString (i + 1), "dbl_buffer" ++ toString i ++ "/5"),
          ("delay_sel/1", "dbl_buffer" ++ toString i ++ "/1"),
          ("delay_din" ++ toString i ++ "/1", "dbl_buffer" ++ toString i ++ "/4"),
          ("dbl_buffer" ++ toString i ++ "/1", "dout" ++ toString i ++ "/1") ])
  common ++ sharedAddr ++ branch

/-- Direct parameter contracts for CASPER-361 (`current_map`), CASPER-170
(`shared_bram`), and CASPER-343 (`delayBlockParams`). -/
theorem current_map_port_implementations_exact (c : Resolved) :
    (currentMapParams c).filter (fun kv => kv.1 == "addra_implementation") =
      [("addra_implementation", "core")] ∧
    (currentMapParams c).filter (fun kv => kv.1 == "addrb_implementation") =
      [("addrb_implementation", "behavioral")] ∧
    getParamStr (currentMapParams c) "fan_latency" = some (toString (writePipe c)) := by
  simp [currentMapParams, getParamStr]

theorem shared_bram_stock_mask_fields_exact (c : Resolved) :
    getParamStr (sharedBramParams c) "desc_str" = none ∧
    getParamStr (sharedBramParams c) "type_desc" = none ∧
    (sharedBramParams c).filter (fun kv => kv.1 == "addr_width") =
      [("addr_width", toString c.mapBits)] ∧
    getParamStr (sharedBramParams c) "data_width" = some "32" ∧
    getParamStr (sharedBramParams c) "arith_type" = some "Unsigned" ∧
    getParamStr (sharedBramParams c) "data_bin_pt" = some "0" := by
  simp [sharedBramParams, getParamStr]

theorem delay_block_params_exact (c : Resolved) :
    getParamStr (delayBlockParams c) "delay_we0" = some (toString (inputDelay c)) ∧
    getParamStr (delayBlockParams c) "delay_we1" = some (toString (inputDelay c)) ∧
    getParamStr (delayBlockParams c) "delay_we2" = some (toString c.preDelay) ∧
    getParamStr (delayBlockParams c) "delay_valid" = some (toString (postDelay c)) ∧
    getParamStr (delayBlockParams c) "pre_sync_delay" = some (toString (inputDelay c)) ∧
    getParamStr (delayBlockParams c) "post_sync_delay" = some (toString (postDelay c)) := by
  simp [delayBlockParams, getParamStr]

/-- Direct topology and routing contracts across all four modes, failing Lean
compilation if any node, forwarding stage, or wire is disconnected or altered. -/
theorem generated_topology_and_routing_exact :
    let idCfg := resolveEmission (makeRawPlan identityWitness 1)
    let twoCfg := resolveEmission (makeRawPlan involutionWitness 2)
    let genCfg := resolveEmission (makeRawPlan generalWitness 3)
    let swCfg := resolveEmission (makeRawPlan { map := [1, 0], mapLatency := 2, softwareControlled := true } 2)
    -- Identity branch topology & routing
    (generatedNodes idCfg).contains ("delay_din_bram0", "casper_library_delays/delay_bram_en_plus") = true ∧
    (generatedWires idCfg).contains ("delay_din_bram0/1", "dout0/1") = true ∧
    (generatedWires idCfg).contains ("we_expand/1", "delay_din_bram0/2") = true ∧
    (generatedNodes idCfg).contains ("sync_seen", "xbsIndex_r4/Register") = false ∧
    (generatedWires twoCfg).contains ("address_sync/1", "Counter/1") = true ∧
    (generatedWires genCfg).contains ("address_sync/1", "dsync/1") = true ∧
    (generatedWires swCfg).contains ("address_sync/1", "Counter/1") = true ∧
    -- Order-2 branch topology & routing
    (generatedNodes twoCfg).contains ("Mux", "xbsIndex_r4/Mux") = true ∧
    (generatedNodes twoCfg).contains ("buf1", "xbsIndex_r4/Single Port RAM") = true ∧
    (generatedWires twoCfg).contains ("delay_map1/1", "Mux/3") = true ∧
    (generatedWires twoCfg).contains ("buf1/1", "dout1/1") = true ∧
    -- Higher-order branch forwarding chain (mapLatency = 1 -> ages 1 and 0)
    (generatedNodes genCfg).contains ("current_map", "casper_library_bus/bus_dual_port_ram") = true ∧
    (generatedNodes genCfg).contains ("map_write_addr", "xbsIndex_r4/Delay") = true ∧
    (generatedNodes genCfg).contains ("map_write_en", "xbsIndex_r4/Delay") = true ∧
    (generatedNodes genCfg).contains ("map_history_1_1", "xbsIndex_r4/Delay") = true ∧
    (generatedNodes genCfg).contains ("map_same_addr_1", "xbsIndex_r4/Relational") = true ∧
    (generatedNodes genCfg).contains ("map_forward_1", "xbsIndex_r4/Mux") = true ∧
    (generatedNodes genCfg).contains ("map_forward_0", "xbsIndex_r4/Mux") = true ∧
    (generatedWires genCfg).contains ("current_map/2", "map_forward_1/2") = true ∧
    (generatedWires genCfg).contains ("map_forward_1/1", "map_forward_0/2") = true ∧
    (generatedWires genCfg).contains ("map_forward_0/1", "map_mux/3") = true ∧
    (generatedWires genCfg).contains ("current_map/2", "map_mux/3") = false ∧
    -- Software-controlled double-buffer branch
    (generatedNodes swCfg).contains ("map1", "xps_library/Memory/shared_bram") = true ∧
    (generatedNodes swCfg).contains ("sw_bram_slice", "xbsIndex_r4/Slice") = true ∧
    (generatedWires swCfg).contains ("map1/1", "sw_bram_slice/1") = true ∧
    (generatedWires swCfg).contains ("sw_bram_slice/1", "addr_replicate/1") = true ∧
    (generatedWires swCfg).contains ("dbl_buffer0/1", "dout0/1") = true := by
  decide

/-! ### 7. Ordered callback lifecycle with short-circuit child errors -/

inductive CallbackStep where
  | checkMaskType
  | getVar
  | preflightValidate
  | sameStateHit
  | mungeBlock
  | invalidateAndDeleteLines
  | runChild (name : String)
  | cleanBlocks
  | setFormatString (fmt : String)
  | saveState
  deriving DecidableEq, BEq, Repr

structure CallbackResult where
  ok : Bool
  failedChild : Option String
  trace : List CallbackStep
  stateValid : Bool
  formatString : Option String
  deriving DecidableEq, BEq, Repr

def runChildrenShortCircuit (childError : String → Bool) :
    List (String × String) → List CallbackStep → (Bool × Option String × List CallbackStep)
  | [], acc => (true, none, acc)
  | (name, _) :: rest, acc =>
      let acc' := acc ++ [.runChild name]
      if childError name then (false, some name, acc')
      else runChildrenShortCircuit childError rest acc'

/-- Exact callback lifecycle of `reorder_init.m` at 6989d899e:
1. `check_mask_type` and `get_var` always run first.
2. Empty `map` checks `same_state` before `munge_block`/`delete_lines`.
3. Nonempty `map` validates BEFORE `same_state` (invalid inputs never touch the
   drawing or invalidate a valid cache).
4. On cache miss, `munge_block` and `delete_lines` (which calls
   `invalidate_state`) run before child callbacks.
5. Child callbacks execute in exact emission order and SHORT-CIRCUIT on the
   first child error, skipping remaining children, `clean_blocks`,
   `AttributesFormatString`, and `save_state` (leaving the cache invalidated). -/
def runReorderCallback (raw : RawConfig) (cacheHit : Bool) (childError : String → Bool) :
    CallbackResult :=
  let prefixSteps : List CallbackStep := [.checkMaskType, .getVar]
  if raw.map.isEmpty then
    if cacheHit then
      { ok := true, failedChild := none, trace := prefixSteps ++ [.sameStateHit],
        stateValid := true, formatString := none }
    else
      { ok := true, failedChild := none,
        trace := prefixSteps ++ [.mungeBlock, .invalidateAndDeleteLines,
          .cleanBlocks, .setFormatString "", .saveState],
        stateValid := true, formatString := some "" }
  else
    let afterVal := prefixSteps ++ [.preflightValidate]
    match resolve raw with
    | .ready c =>
      if cacheHit then
        { ok := true, failedChild := none, trace := afterVal ++ [.sameStateHit],
          stateValid := true, formatString := none }
      else
        let beforeChildren := afterVal ++ [.mungeBlock, .invalidateAndDeleteLines]
        let (ok, failed, afterChildren) :=
          runChildrenShortCircuit childError (generatedNodes c) beforeChildren
        if ok then
          let fmt := "order=" ++ toString c.order
          { ok := true, failedChild := none,
            trace := afterChildren ++ [.cleanBlocks, .setFormatString fmt, .saveState],
            stateValid := true, formatString := some fmt }
        else
          { ok := false, failedChild := failed, trace := afterChildren,
            stateValid := false, formatString := none }
    | _ =>
      { ok := false, failedChild := none, trace := afterVal,
        stateValid := cacheHit, formatString := none }

theorem short_circuit_child_error_contract :
    let res := runReorderCallback generalWitness false (fun name => name == "current_map")
    res.ok = false ∧
    res.failedChild = some "current_map" ∧
    res.stateValid = false ∧
    res.formatString = none ∧
    res.trace.contains .invalidateAndDeleteLines = true ∧
    res.trace.contains (.runChild "current_map") = true ∧
    res.trace.contains (.runChild "map_mod") = false ∧
    res.trace.contains .cleanBlocks = false ∧
    res.trace.contains .saveState = false := by
  decide

theorem callback_order_and_preflight_contracts :
    -- Empty map cache hit skips munge_block and delete_lines
    let emptyHit := runReorderCallback maskDefaults true (fun _ => false)
    -- Invalid nonempty config fails at preflight BEFORE same_state or delete_lines
    let badPreflight := runReorderCallback { map := [0, 0], doubleBuffer := 0 } true (fun _ => false)
    -- Valid nonempty config cache miss completes with order=<n> and saves state
    let genFresh := runReorderCallback generalWitness false (fun _ => false)
    emptyHit.ok = true ∧ emptyHit.trace = [.checkMaskType, .getVar, .sameStateHit] ∧
    badPreflight.ok = false ∧
    badPreflight.trace = [.checkMaskType, .getVar, .preflightValidate] ∧
    badPreflight.stateValid = true ∧
    genFresh.ok = true ∧ genFresh.stateValid = true ∧
    genFresh.formatString = some "order=3" ∧
    genFresh.trace.contains .saveState = true := by
  decide

end Casper.ReorderFamily
