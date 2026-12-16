import CasperLean.Blocks.BusAddsubFamilyCircuit
import CasperLean.Blocks.BusAddsubFamilyConfig

/-! Source-distinguishing configuration witnesses and parameterized child facts. -/
namespace Casper.BusAddsubFamily

/-- Scalar arguments witnessing every clock latency and optional sideband/pipeline
combination, with productive positive-width unsigned addition. -/
def scalarProductiveParams (lat pipe : Nat) (misc async pipelined : Bool) : Params :=
  { nBitsA := scalar 1, binPtA := scalar 0, typeA := scalar 0,
    nBitsB := scalar 1, binPtB := scalar 0, typeB := scalar 0,
    nBitsOut := scalar 2, binPtOut := scalar 0, typeOut := scalar 0,
    overflow := scalar 0, complex := false, misc := misc, async := async,
    latency := lat, pipelineEnabled := pipelined, pipelineLatency := pipe }

def scalarProductiveConfig (lat pipe : Nat) (misc async pipelined : Bool) : Config :=
  { aFields := [⟨1, 0, 0⟩], bFields := [⟨1, 0, 0⟩],
    lanes := [⟨0, 0, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨2, 0, 0⟩, false, false, 0⟩],
    latency := lat, pipeline := if pipelined then pipe else 0,
    misc := misc, async := async, floatingPoint := false,
    fractionWidth := 24, implementation := "fabric core", complex := false,
    pipelineEnabled := pipelined }

/-- A successful generated configuration for arbitrary natural latency and both
values of every interface-control option. This hypothesis-free witness is about
configuration generation, not an assumption of the arithmetic runner's result. -/
theorem scalar_productive_configuration (lat pipe : Nat) (misc async pipelined : Bool) :
    resolveConfig (scalarProductiveParams lat pipe misc async pipelined) =
      .generated (scalarProductiveConfig lat pipe misc async pipelined) := by
  have hl : ¬ ((lat : Int) < 0) := by omega
  have hp : ¬ ((pipe : Int) < 0) := by omega
  cases pipelined <;>
    simp [resolveConfig, scalarProductiveParams, scalarProductiveConfig, floatSetup,
      prepare, draw, placeholder, setupError, selectorError, modeError, checkOffsets,
      scalar, aLengths, bLengths, outLengths, maximum, componentCount,
      lengthConflict, normalize, expandParameter, generate, childFields,
      childFieldsAux, makeLanes, selectSwitches, Except.pure, Except.bind,
      Except.map, pure, bind, hl, hp]

/-- Source/model generation preserves a negative binary point. Vendor acceptance
is separate: UG958 common fixed-point options specify a nonnegative binary point. -/
theorem signed_negative_binary_point_configuration :
    ∃ c, resolveConfig
      { nBitsA := scalar 4, binPtA := scalar (-2),
        nBitsB := scalar 4, binPtB := scalar (-2),
        nBitsOut := scalar 5, binPtOut := scalar (-2), complex := false } =
        .generated c := by exact ⟨_, rfl⟩

/-- The default FP radio path overrides the fixed-point zero placeholder. -/
theorem single_float_overrides_zero_placeholder :
    ∃ c, resolveConfig { floatingPoint := true } = .generated c ∧
      c.floatingPoint = true ∧ c.fractionWidth = 24 ∧ c.lanes.length = 2 := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Custom precision and subtraction remain a supported generated class. -/
theorem custom_float_subtraction_configuration :
    ∃ c, resolveConfig
      { floatingPoint := true, floatType := 2, opmode := scalar 1,
        exponentWidth := 6, fractionWidth := 19, complex := false } = .generated c ∧
      c.floatingPoint = true ∧ c.fractionWidth = 19 ∧ c.lanes.length = 1 := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- All three implementation selections generate the same resolved arithmetic
fields; implementation choice remains in Config for source identity. -/
theorem dsp_implementation_configuration :
    ∃ c, resolveConfig
      { initializerFallback with implementation := "DSP48 core", complex := false } = .generated c ∧ c.implementation = "DSP48 core" := by exact ⟨_, rfl, rfl⟩

theorem behavioral_implementation_configuration :
    ∃ c, resolveConfig
      { initializerFallback with implementation := "behavioral HDL", complex := false } = .generated c ∧ c.implementation = "behavioral HDL" := by exact ⟨_, rfl, rfl⟩

/-- Arithmetic type 2 follows the reachable bus_expand Boolean branch. -/
theorem boolean_input_configuration :
    ∃ c, resolveConfig
      { nBitsA := scalar 1, binPtA := scalar 0, typeA := scalar 2,
        nBitsB := scalar 1, binPtB := scalar 0, typeB := scalar 2,
        nBitsOut := scalar 2, binPtOut := scalar 0, typeOut := scalar 0,
        complex := false } = .generated c := by exact ⟨_, rfl⟩

theorem type9_rejected_before_draw :
    prepare { initializerFallback with typeA := scalar 9 } =
      .error (.invalidMode "type_a" 1) ∧
    prepare { initializerFallback with typeB := row [0,9] } =
      .error (.invalidMode "type_b" 2) := ⟨rfl,rfl⟩

theorem empty_column_placeholder :
    resolveConfig { nBitsA := row [], nBitsB := ⟨[1, 2], .column⟩ } = .empty := rfl

theorem zero_precedes_invalid_selectors :
    resolveConfig { typeOut := scalar 7, quantization := scalar 7, overflow := scalar 7,
                          opmode := scalar 7, implementation := "unknown", binPtB := scalar 999 } = .empty := rfl

theorem real_input_column_configuration :
    ∃ c, resolveConfig { nBitsA := ⟨[8, 6], .column⟩, complex := false } = .generated c ∧
      c.aFields.map Field.width = [8, 6] ∧ c.lanes.map Lane.bSource = [0, 0] :=
  ⟨_, rfl, rfl, rfl⟩

theorem complex_input_column_configuration :
    ∃ c, resolveConfig { nBitsA := ⟨[8, 6], .column⟩, binPtA := ⟨[3, 1], .column⟩,
                           typeA := ⟨[0, 1], .column⟩, opmode := ⟨[0, 1], .column⟩ } = .generated c ∧
      c.aFields = [⟨8,3,0⟩, ⟨8,3,0⟩, ⟨6,1,1⟩, ⟨6,1,1⟩] ∧
      c.lanes.map Lane.subtract = [false,false,true,true] ∧
      c.lanes.map Lane.bSource = [0,1,0,1] := ⟨_, rfl, rfl, rfl, rfl⟩

theorem length_rejection :
    prepare { nBitsA := row [5,6], nBitsB := row [4,5,6] } = .error .conflictingLengths := rfl

theorem output_rejection :
    prepare { initializerFallback with typeOut := row [1,0] } = .error .excessOutputs := rfl

/-- Raw negative input widths survive the integer frontend and reach the child. -/
theorem negative_width_failure :
    resolveConfig { nBitsA := scalar (-1), complex := false } =
      .failed (.childWidth "a" 0) := rfl

theorem negative_enabled_pipeline_failure :
    resolveConfig { initializerFallback with pipelineEnabled := true, pipelineLatency := -1 } =
      .failed .negativePipeline := rfl

theorem negative_disabled_pipeline_ignored :
    ∃ c, resolveConfig { initializerFallback with pipelineEnabled := false, pipelineLatency := -1 } =
      .generated c ∧ c.pipeline = 0 := by exact ⟨_, rfl, rfl⟩

theorem negative_adder_latency_failure :
    resolveConfig { initializerFallback with latency := -1 } =
      .failed .negativeAddSubLatency := rfl

theorem quantization_real_broadcast :
    ∃ c, resolveConfig { nBitsA := row [8,6], overflow := row [2,1],
                           quantization := scalar 1, complex := false } = .generated c ∧
      c.lanes.map Lane.nearestAway = [true,true] ∧ c.lanes.map Lane.overflowMode = [2,1] :=
  ⟨_, rfl, rfl, rfl⟩

theorem quantization_complex_broadcast :
    ∃ c, resolveConfig { nBitsA := row [8,6], overflow := row [0,1] } = .generated c ∧
      c.lanes.map Lane.nearestAway = [false,false,false,false] ∧
      c.lanes.map Lane.overflowMode = [0,0,1,1] := ⟨_, rfl, rfl, rfl⟩

theorem quantization_vector_interleaved :
    ∃ c, resolveConfig { nBitsB := row [8,6], nBitsA := scalar 4,
                           quantization := ⟨[1,0], .column⟩ } = .generated c ∧
      c.lanes.map Lane.nearestAway = [true,true,false,false] ∧
      c.lanes.map Lane.overflowMode = [1,1,1,1] := ⟨_, rfl, rfl, rfl⟩

theorem later_modes_rejected :
    let p := { initializerFallback with nBitsA := row [8,6] }
    prepare { p with typeOut := row [0,7] } = .error (.invalidMode "type_out" 2) ∧
    prepare { p with opmode := row [1,7] } = .error (.invalidMode "opmode" 2) ∧
    prepare { p with overflow := row [0,3] } = .error (.invalidMode "overflow" 2) ∧
    prepare { p with quantization := row [0,-1] } = .error (.invalidMode "quantization" 2) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem slice_limit :
    resolveConfig { nBitsA := row [2^53,1], complex := false } = .failed (.totalWidth "a" 1) := rfl

/-- Child width validation precedes binary-point/type validation for the same lane. -/
theorem child_validation_order :
    childFieldsAux "a" 0 [-1] [99] [7] = .error (.childWidth "a" 0) := rfl

theorem child_binary_point_precedes_type :
    childFieldsAux "a" 0 [1] [2] [7] = .error (.childBinaryPoint "a" 0) := rfl

/-- Single-pass `childFields` matches `bus_expand_init.m:94-119`: lane 0 type
failure short-circuits before lane 1 width or cumulative offset errors, while
same-lane offset failure still precedes type failure. -/
theorem child_single_pass_type_short_circuit :
    childFields "a" ⟨[8, -1], 1⟩ ⟨[0, 0], 1⟩ ⟨[7, 0], 1⟩ = .error (.childType "a" 0) := rfl

theorem child_single_pass_offset_before_type :
    childFields "a" ⟨[2^53 + 1, 1], 1⟩ ⟨[0, 0], 1⟩ ⟨[7, 0], 1⟩ = .error (.totalWidth "a" 0) := rfl

theorem child_single_pass_type_before_later_offset :
    childFields "a" ⟨[2^53, 1], 1⟩ ⟨[0, 0], 1⟩ ⟨[7, 0], 1⟩ = .error (.childType "a" 0) := rfl

theorem child_single_pass_boolean_before_later_width :
    childFields "a" ⟨[2, -1], 1⟩ ⟨[0, 0], 1⟩ ⟨[2, 0], 1⟩ = .error (.childBoolean "a" 0) := rfl

/-- Empty 1×0/0×1 vectors pass `isvector`, so selector validation runs before
`lengthConflict` rejects `{0, k}`. -/
theorem empty_vector_selector_before_length :
    prepare { initializerFallback with binPtA := row [], typeA := scalar 9 } =
      .error (.invalidMode "type_a" 1) := rfl

theorem empty_vector_conflicting_lengths :
    prepare { initializerFallback with binPtA := row [] } = .error .conflictingLengths := rfl

/-- Row-complex expansion doubles every positive input size without permuting
its component ordering. -/
theorem duplicateRow_length (xs : List Int) :
    (duplicateRow xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change (duplicateRow xs).length + 2 = 2 * (xs.length + 1)
      omega

/-- The bus_expand child accepts arbitrary many nonempty one-bit unsigned lanes;
there is no hidden fixed lane-count bound in its recursive validator. -/
theorem child_fields_positive_size (side : String) (count index : Nat) :
    childFieldsAux side index (List.replicate count 1) (List.replicate count 0)
      (List.replicate count 0) = .ok (List.replicate count ⟨1, 0, 0⟩) := by
  induction count generalizing index with
  | zero => rfl
  | succ count ih =>
      simp [List.replicate_succ, childFieldsAux, ih,
        Except.map, Functor.map]

/-- The child validator has an empty base case. An empty fixed input at the
top level selects the clean placeholder before child construction. -/
theorem child_empty_success (side : String) (index : Nat) (points types : List Int) :
    childFieldsAux side index [] points types = .ok [] := rfl

end Casper.BusAddsubFamily

namespace Casper.BusAddsubFamily.Mask

inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq, Repr

inductive Part where
  | finite (value : Rat)
  | posInf | negInf | nan
  deriving DecidableEq, Repr

structure Number where
  re : Part
  im : Part := .finite 0
  deriving DecidableEq, Repr

/-- Evaluated arrays in MATLAB linear order. Dimensions are the result of size,
including both dimensions of a singleton and all nontrailing dimensions. -/
inductive Value where
  | numeric (cls : Class) (shape : List Nat) (xs : List Number)
  | chars (shape : List Nat) (units : List UInt16)
  | text (s : String)
  | cell (shape : List Nat) (items : List Value)
  deriving Repr

def utf16 (s : String) : List UInt16 :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 65536 then [n.toUInt16]
    else [(55296 + (n-65536)/1024).toUInt16, (56320 + (n-65536)%1024).toUInt16]

def textSize (xs : List UInt16) : List Nat := if xs.isEmpty then [0,0] else [1,xs.length]

def shape : Value → List Nat
  | .text s => textSize (utf16 s)
  | .numeric _ dims _ | .chars dims _ | .cell dims _ => dims

def characterRow : Value → Option (List UInt16)
  | .text s => some (utf16 s)
  | .chars dims xs => if dims == textSize xs then some xs else none
  | _ => none

/-- Key comparison for `get_var`: `names = varargin(1:2:end)` is already a cell
array, so MATLAB `strcmp(varname, names)` does not unwrap nested cell entries. -/
def keyMatch (x : Value) (s : String) : Bool := characterRow x == some (utf16 s)

/-- Scalar control `strcmp(x, s)` as required by short-circuit `||`: a 1×1 cell
unwraps one level, while any non-scalar cell yields a non-scalar logical array
that causes `||` to throw (`none`). -/
def strcmp (x : Value) (s : String) : Option Bool :=
  match x with
  | .cell dims xs =>
    if dims == [1, 1] && xs.length == 1 then some (xs.all (keyMatch · s)) else none
  | _ => some (keyMatch x s)

/-- Statement-level `if strcmp(x, s)` in MATLAB: true iff the logical result is
nonempty and every element is true. Unwraps one cell level without recursing. -/
def strcmpIf (x : Value) (s : String) : Bool :=
  match x with
  | .cell dims xs =>
    !dims.contains 0 && !xs.isEmpty && dims.prod == xs.length && xs.all (keyMatch · s)
  | _ => keyMatch x s

def number (n : Int) : Number := ⟨.finite n, .finite 0⟩
def num (n : Int) : Value := .numeric .double [1,1] [number n]
def asCell (xs : List Value) : Value := .cell [1,xs.length] xs

/-- Canonical comparisons forget numeric class and convert chars to unsigned
code units for isequal(n). Typed keys retain class tags at every depth. -/
inductive Canon where
  | leaf (cls : Option Class) (dims : List Nat) (data : List Number)
  | cell (dims : List Nat) (arity : Nat)
  deriving DecidableEq, Repr

def charKey (strict : Bool) (dims : List Nat) (xs : List UInt16) : List Canon :=
  [.leaf (if strict then none else some .double) dims (xs.map fun u => number u.toNat)]

def key (strict : Bool) : Value → List Canon
  | .text s => charKey strict (textSize (utf16 s)) (utf16 s)
  | .chars dims xs => charKey strict dims xs
  | .numeric cls dims xs => [.leaf (some (if strict then cls else .double)) dims xs]
  | .cell dims xs => .cell dims xs.length :: (xs.map (key strict)).flatten

def noNaN : Value → Bool
  | .numeric _ _ xs => xs.all fun z => z.re != .nan && z.im != .nan
  | .cell _ xs => (xs.map noNaN).all id
  | _ => true

def isequaln (x y : Value) : Bool := key false x == key false y
def isequal (x y : Value) : Bool := noNaN x && noNaN y && isequaln x y
def sameValues (x y : Value) : Bool := key true x == key true y

def pairList : List Value → List (Value × Value)
  | k :: v :: more => (k,v) :: pairList more
  | _ => []

def first (name : String) (args : List Value) : Option Value :=
  ((pairList args).find? (fun p => keyMatch p.1 name)).map Prod.snd

def depth : Value → Nat
  | .cell _ xs => 1 + (xs.map depth).foldl max 0
  | _ => 0

def missing : Value := .numeric .double [1,1] [⟨.nan, .finite 0⟩]

def lookup (name : String) : Nat → List Value → Value
  | 0, _ => missing
  | fuel+1, args =>
    match first name args with
    | some v => v
    | none => match first "defaults" args with
      | some (.cell _ defaults) => lookup name fuel defaults
      | _ => missing

/-- Recursion depth is determined solely by the serialized arguments. -/
def getVar (name : String) (args : List Value) : Value :=
  lookup name (depth (asCell args)) args

abbrev Pairs := List (String × Value)

def serialize (pairs : Pairs) : List Value := pairs.flatMap fun (k,v) => [.text k,v]

def defaults : Pairs :=
  [("drawing_revision", num 4), ("opmode", num 0),
   ("n_bits_a", num 8), ("bin_pt_a", num 3), ("type_a", num 1),
   ("n_bits_b", num 4), ("bin_pt_b", num 3), ("type_b", num 1),
   ("n_bits_out", num 8), ("bin_pt_out", num 3), ("type_out", num 1),
   ("pipeline_en", .text "off"), ("pipeline_latency", num 0),
   ("floating_point", .text "off"), ("float_type", .text "single"),
   ("exp_width", num 6), ("frac_width", num 19), ("overflow", num 1),
   ("quantization", num 0), ("add_implementation", .text "fabric core"),
   ("csp_latency", num 1), ("async", .text "off"), ("cmplx", .text "on"), ("misc", .text "on")]

def callbackOrder : List String :=
  ["opmode","n_bits_a","bin_pt_a","type_a","n_bits_b","bin_pt_b","type_b",
   "n_bits_out","bin_pt_out","floating_point","float_type","exp_width","frac_width",
   "type_out","overflow","quantization","add_implementation","csp_latency",
   "pipeline_en","pipeline_latency","cmplx","misc","async"]

def maskFields : Pairs :=
  [("opmode",num 0), ("n_bits_a",num 0), ("bin_pt_a",num 3), ("type_a",num 1),
   ("n_bits_b",num 4), ("bin_pt_b",num 3), ("type_b",num 1), ("cmplx",.text "on"),
   ("misc",.text "on"), ("async",.text "off"), ("floating_point",num 0),
   ("float_type",num 1), ("exp_width",num 6), ("frac_width",num 19),
   ("n_bits_out",num 8), ("bin_pt_out",num 3), ("type_out",num 1),
   ("quantization",num 0), ("overflow",num 1), ("add_implementation",.text "fabric core"),
   ("csp_latency",num 1), ("pipeline_en",num 0), ("pipeline_latency",num 0)]

def callback (edits : Pairs) : Pairs :=
  callbackOrder.map fun name => (name, getVar name (serialize (edits ++ maskFields)))

def arguments (args : Pairs) : Pairs := ("defaults", asCell (serialize defaults)) :: args

def enabled (v : Value) : Option Bool :=
  (strcmp v "on").map fun b => b || isequal v (num 1)

def customFloat (v : Value) : Option Bool :=
  if isequal v (num 2) then some true else strcmp v "custom"

def integer (subject : Number) : Option Int :=
  match subject with
  | ⟨.finite q, .finite i⟩ => if i == 0 && q.den == 1 then some q.num else none
  | _ => none

def scalarInt (subject : Value) : Option Int :=
  match subject with
  | .numeric _ [1,1] [v] => integer v
  | _ => none

def vectorShape (subject : List Nat) : Bool :=
  match subject with
  | [r,c] => r == 1 || c == 1
  | _ => false

def allZero (x : Value) : Bool :=
  (shape x).contains 0 || match x with
    | .numeric _ _ xs => xs.all (· == number 0)
    | .chars _ xs => xs.all (· == 0)
    | .text s => (utf16 s).all (· == 0)
    | _ => false

def vector (v : Value) : Option Parameter := do
  let .numeric _ dims xs := v | none
  guard (vectorShape dims && dims.prod == xs.length)
  let values ← xs.mapM integer
  pure ⟨values, if dims.headD 0 = 1 then .row else .column⟩

def implementationName (v : Value) : String :=
  (["behavioral HDL", "fabric core", "DSP48 core"].find? (strcmpIf v)).getD ""

inductive Reject where
  | maskType | control (name : String) | pipeline | widths | exponent | fraction | latency | shape | descriptor
  | parameter (e : InitError)
  | emptyEvaluation
  deriving Repr

def readInt (v : Value) (lo : Int) (e : Reject) : Except Reject Int := do
  let some n := scalarInt v | throw e
  if n < lo then throw e
  pure n

def laneParam (v : Value) : Except Reject Parameter :=
  match vector v with
  | none => .error .descriptor
  | some p => .ok p

def floatWidths (v : Value) : Except Reject Parameter := do
  if (shape v).contains 0 then pure (row [])
  else if vectorShape (shape v) then pure (row (List.replicate (shape v).prod 1))
  else throw .widths

/-- Read the same key used by same_state. Inactive mask controls are never
validated. The raw placeholder branch bypasses latency and descriptor checks. -/
def decode (args : Pairs) : Except Reject Params := do
  let val := fun name => getVar name (serialize (arguments args))
  let some fp := enabled (val "floating_point") | throw (.control "floating_point")
  let some pipe := enabled (val "pipeline_en") | throw (.control "pipeline_en")
  let pl ← if pipe then readInt (val "pipeline_latency") 0 .pipeline else pure 0
  let a := val "n_bits_a"
  let b := val "n_bits_b"
  if !fp && (allZero a || allZero b) then
    return { libraryDefaults with pipelineEnabled := pipe, pipelineLatency := pl }
  let aw ← if fp then floatWidths a else pure (row [])
  let bw ← if fp then floatWidths b else pure (row [])
  let custom ← if fp then
      match customFloat (val "float_type") with
      | some c => pure c
      | none => throw (.control "float_type")
    else pure false
  let e ← if fp && custom then readInt (val "exp_width") 1 .exponent else pure 8
  let f ← if fp && custom then readInt (val "frac_width") 1 .fraction else pure 24
  let lat ← readInt (val "csp_latency") 0 .latency
  let names := if fp then ["opmode"] else
    ["n_bits_a","bin_pt_a","type_a","n_bits_b","bin_pt_b","type_b",
     "n_bits_out","bin_pt_out","type_out","opmode","overflow","quantization"]
  if !(names.all fun k => vectorShape (shape (val k))) then throw .shape
  let lane := fun k => laneParam (val k)
  let fixedOnly := fun k => if fp then pure (scalar 0) else lane k
  pure {
    nBitsA := ← if fp then pure aw else lane "n_bits_a"
    nBitsB := ← if fp then pure bw else lane "n_bits_b"
    binPtA := ← fixedOnly "bin_pt_a"
    typeA := ← fixedOnly "type_a"
    binPtB := ← fixedOnly "bin_pt_b"
    typeB := ← fixedOnly "type_b"
    nBitsOut := ← fixedOnly "n_bits_out"
    binPtOut := ← fixedOnly "bin_pt_out"
    typeOut := ← fixedOnly "type_out"
    opmode := ← lane "opmode"
    overflow := ← fixedOnly "overflow"
    quantization := ← fixedOnly "quantization"
    implementation := implementationName (val "add_implementation")
    floatingPoint := fp
    floatType := if custom then 2 else 1
    exponentWidth := e
    fractionWidth := f
    complex := strcmpIf (val "cmplx") "on"
    misc := strcmpIf (val "misc") "on"
    async := strcmpIf (val "async") "on"
    pipelineEnabled := pipe
    pipelineLatency := pl
    latency := lat }


structure Cache where
  version : Value := missing
  state : Option Nat := none
  snapshot : Value := missing
  parameters : Pairs := []
  persistent : Bool := false
  deriving Repr

abbrev Hash := Value → Nat

def snapshot (args : Pairs) := asCell (serialize args)

def sameState (hash : Hash) (saved : Cache) (args : Pairs) : Bool :=
  isequal saved.version (num 3) &&
    saved.state == some (hash (snapshot args)) &&
    sameValues saved.snapshot (snapshot args)

def put (ps : Pairs) (p : String × Value) : Pairs :=
  ps.filter (fun old => old.1 != p.1) ++ [p]

def save (hash : Hash) (library : Bool) (args : Pairs) : Cache :=
  let params := args.foldl put []
  if library then { parameters := params, persistent := true }
  else ⟨num 3, some (hash (snapshot args)), snapshot args, params, true⟩

def invalidate (saved : Cache) : Cache := { saved with state := none }

theorem collision_safe (hash : Hash) (saved : Cache) (args : Pairs)
    (h : sameState hash saved args = true) :
    isequal saved.version (num 3) = true ∧
    saved.state = some (hash (snapshot args)) ∧
    key true saved.snapshot = key true (snapshot args) := by
  simp only [sameState, Bool.and_eq_true, beq_iff_eq, sameValues] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem invalidated_misses (hash : Hash) (saved : Cache) (args : Pairs) :
    sameState hash (invalidate saved) args = false := by
  simp [sameState, invalidate]

def sameExact (hash : Hash) (saved : Cache) (args : Pairs) : Bool :=
  sameState hash saved args && saved.parameters.length == args.length &&
    args.all fun (name,x) => match saved.parameters.lookup name with
      | none => false
      | some y => match x,y with
        | .cell _ _, .cell _ _ => isequaln x y
        | _, _ => sameValues x y

structure Candidate where
  parent : String
  name : String
  handle : Nat
  source : String
  deriving Repr

def insertHandle (h : Nat) : List Nat → List Nat
  | [] => [h]
  | x :: xs => if h < x then h :: x :: xs else if h = x then x :: xs else x :: insertHandle h xs

def directHandles (parent name : String) (hits : List Candidate) : List Nat :=
  ((hits.filter fun c => c.parent == parent && c.name == name).map Candidate.handle).foldr insertHandle []

inductive Reuse where
  | create | replace | update | ambiguous
  deriving DecidableEq, Repr

/-- source is the resolved ancestor/reference or built-in label. -/
def reuse (parent name ref : String) (hits : List Candidate) (force : Bool) : Reuse :=
  match directHandles parent name hits with
  | [] => .create
  | [h] =>
    let src := ((hits.find? fun c => c.handle == h).map Candidate.source).getD ""
    if force || (src.replace "\n" " ").toLower == ref.toLower then .update else .replace
  | _ => .ambiguous

def rowValue (xs : List Int) : Value := .numeric .double [1,xs.length] (xs.map number)

def expandKey (outputNum : Value) (fields : List Field) : Pairs :=
  [("defaults", asCell (serialize [
    ("mode", .text "divisions of equal size"), ("outputNum", num 2), ("outputWidth", num 8),
    ("outputBinaryPt", num 7), ("outputArithmeticType", num 1), ("outputToWorkspace", .text "off"),
    ("variablePrefix", .text "out"), ("outputToModelAsWell", .text "off"),
    ("block_version", num 1), ("draw_version", num 3)])),
   ("mode", .text "divisions of arbitrary size"), ("outputNum", outputNum),
   ("outputWidth", rowValue (fields.map fun f => f.width)),
   ("outputBinaryPt", rowValue (fields.map Field.binaryPoint)),
   ("outputArithmeticType", rowValue (fields.map Field.arithmeticType)),
   ("show_format", .text "on"), ("outputToWorkspace", .text "off"),
   ("variablePrefix", .text ""), ("outputToModelAsWell", .text "on")]

def childKey (c : Config) (outputNum : Value) : Node → Pairs
  | .aExpand => expandKey outputNum c.aFields
  | .bExpand => expandKey outputNum c.bFields
  | .bussify => [("defaults", asCell (serialize [("inputNum", num 2)])),
      ("inputNum", num c.lanes.length)]
  | .pipeA | .pipeB | .pipeOut =>
    [("defaults", asCell (serialize [("block_version", num 2)])), ("latency", num c.pipeline)]
  | _ => []

/-- A delegated child subsystem tracks its saved cache, retained drawing, and the
live `outputNum` mask parameter omitted by `bus_addsub_init` on `bus_expand`
reuse (`reuse_block.m:135,143` preserves omitted parameters on update). -/
structure Child where
  cache : Cache
  graph : Drawing
  outputNum : Value := num 2
  deriving Repr

def refreshChild (hash : Hash) (library : Bool) (childError : Node → Bool) (c : Config)
    (node : Node) (body : Drawing) (prior : Option Child) : Option Child :=
  if childError node then none
  else
    let outputNum := match prior with | some old => old.outputNum | none => num 2
    let args := childKey c outputNum node
    let fresh : Child := ⟨save hash library args, body, outputNum⟩
    match prior with
    | none => some fresh
    | some old =>
      let hit := if node == .aExpand || node == .bExpand then sameExact hash old.cache args
        else sameState hash old.cache args
      some (if hit then old else fresh)

structure Editor where
  cache : Cache
  graph : Drawing
  delegated : List (Node × Child)
  deriving Repr

structure Environment where
  hash : Hash
  library : Bool
  maskType : String
  /-- Nonempty mask expression which errored or evaluated nonempty on recheck. -/
  badEmpty : String → Bool
  parent : String
  hits : List Candidate
  force : Bool
  /-- Observed partial drawing on an editor exception. -/
  partialDrawing : Drawing
  /-- Observed child-side failure during delegated child initialization. -/
  childError : Node → Bool := fun _ => false

def evaluated (name : String) : Bool :=
  !["cmplx","misc","async","add_implementation"].contains name &&
    callbackOrder.contains name

def emptyFailure (env : Environment) (args : Pairs) : Bool :=
  args.any fun (name,v) => (shape v).contains 0 && evaluated name && env.badEmpty name

def validate (env : Environment) (args : Pairs) :
    Except Reject (Params × Option Normalized) := do
  if env.maskType != "bus_addsub" then throw .maskType
  let p ← decode args
  match prepare p with
  | .error e => throw (.parameter e)
  | .ok n =>
    if emptyFailure env (arguments args) then throw .emptyEvaluation
    pure (p,n)

inductive Action where
  | rejected (reason : Reject)
  | hit | redrawError | savedEmpty | generated (c : Config)
  deriving Repr

def oldChild (env : Environment) (old : Editor) (c : Config) (node : Node) : Option Child :=
  let b := blockFor c node
  if reuse env.parent b.name b.source env.hits env.force == .update then
    old.delegated.lookup node
  else none

def putChild (delegated : List (Node × Child)) (node : Node) (child : Child) :
    List (Node × Child) :=
  delegated.filter (fun p => p.1 != node) ++ [(node, child)]

/-- Fold delegated child refreshes sequentially, short-circuiting on the first
ambiguous reuse or child-side failure. On failure, already-completed child
updates are preserved and later children are halted; on full success, only the
active child inventory remains (matching `clean_blocks`). -/
def refreshChildren (env : Environment) (old : Editor) (c : Config) :
    List (Node × Drawing) → List (Node × Child) → List (Node × Child) →
    Except (List (Node × Child)) (List (Node × Child))
  | [], _, completed => .ok completed
  | (node, body) :: rest, current, completed =>
    let b := blockFor c node
    if reuse env.parent b.name b.source env.hits env.force == .ambiguous then
      .error current
    else match refreshChild env.hash env.library env.childError c node body (oldChild env old c node) with
      | none => .error current
      | some updated =>
        refreshChildren env old c rest (putChild current node updated)
          (completed ++ [(node, updated)])

def redraw (env : Environment) (old : Editor) (args : Pairs)
    (p : Params) (n : Option Normalized) : Action × Editor :=
  let expired := invalidate old.cache
  let failure (delegated : List (Node × Child)) : Action × Editor :=
    (.redrawError, ⟨expired, env.partialDrawing, delegated⟩)
  let done := save env.hash env.library (arguments args)
  match draw p n with
  | .failed _ => failure old.delegated
  | .empty => (.savedEmpty, ⟨done, ⟨[],[]⟩, []⟩)
  | .generated c =>
    let (drawing,subs) := render c
    let nonDelegated := drawing.blocks.filter fun b =>
      !subs.any fun (node,_) => nodeName node == b.name
    if nonDelegated.any (fun b => reuse env.parent b.name b.source env.hits env.force == .ambiguous)
      then failure old.delegated
    else match refreshChildren env old c subs old.delegated [] with
      | .error partialDelegated => failure partialDelegated
      | .ok updated => (.generated c, ⟨done, drawing, updated⟩)

def runInit (env : Environment) (old : Editor) (args : Pairs) : Action × Editor :=
  match validate env args with
  | .error e => (.rejected e,old)
  | .ok (p,n) =>
    if sameState env.hash old.cache (arguments args) then (.hit,old)
    else redraw env old args p n

theorem rejection_preserves (env : Environment) (old : Editor) (args : Pairs) (e : Reject)
    (h : validate env args = .error e) :
    runInit env old args = (.rejected e,old) := by simp [runInit,h]

theorem failure_expires (env : Environment) (old : Editor) (args : Pairs)
    (h : (runInit env old args).1 = .redrawError) :
    (runInit env old args).2.cache = invalidate old.cache := by
  unfold runInit at *
  cases hv : validate env args with
  | error e => simp [hv] at h
  | ok pn =>
    rcases pn with ⟨p, n⟩
    simp only [hv] at h ⊢
    cases hs : sameState env.hash old.cache (arguments args) with
    | true => simp [hs] at h
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, redraw] at h ⊢
      cases hd : draw p n with
      | failed e => simp
      | empty => simp [hd] at h
      | generated c =>
        simp only [hd] at h ⊢
        by_cases ha : ((render c).1.blocks.filter fun b =>
            !(render c).2.any fun (node, _) => nodeName node == b.name).any
            (fun b => reuse env.parent b.name b.source env.hits env.force == .ambiguous) = true
        · simp [ha]
        · simp only [ha] at h ⊢
          cases hr : refreshChildren env old c (render c).2 old.delegated [] with
          | error pd => simp
          | ok upd => simp [hr] at h

theorem hit_preserves (env : Environment) (old : Editor) (args : Pairs)
    (p : Params) (n : Option Normalized) (hv : validate env args = .ok (p,n))
    (hh : sameState env.hash old.cache (arguments args) = true) :
    runInit env old args = (.hit,old) := by simp [runInit,hv,hh]

theorem handle_order :
    directHandles "top" "a" [⟨"top","a",7,""⟩,⟨"top","a",1,""⟩,⟨"top","a",7,""⟩,
      ⟨"parent","a",4,""⟩,⟨"top","b",3,""⟩] = [1,7] := by decide


theorem recursive_key (dims : List Nat) (xs : List Value) :
    key true (.cell dims xs) = .cell dims xs.length :: (xs.map (key true)).flatten := by rw [key]

theorem numeric_key (c : Class) (dims : List Nat) (xs : List Number) :
    key true (.numeric c dims xs) = [.leaf (some c) dims xs] := by simp [key]

theorem class_change_misses (a b : Class) (h : a ≠ b) (dims : List Nat) (xs : List Number) :
    sameValues (.numeric a dims xs) (.numeric b dims xs) = false := by
  simp [sameValues, numeric_key, h]

theorem empty_shapes (cls : Class) (dims other : List Nat) :
    sameValues (.numeric cls dims []) (.numeric cls other []) = true ↔ dims = other := by
  simp [sameValues, numeric_key]

theorem text_code_units (s : String) :
    sameValues (.text s) (.chars (textSize (utf16 s)) (utf16 s)) = true ∧
    keyMatch (.chars (textSize (utf16 s)) (utf16 s)) s = true ∧
    strcmp (.chars (textSize (utf16 s)) (utf16 s)) s = some true := by
  simp [sameValues, key, strcmp, keyMatch, characterRow]

theorem unicode_example :
    utf16 "Aλ😀" = [65,955,55357,56832] := by decide

theorem nan_parts :
    let x := Value.numeric .single [1,1] [⟨.finite 1,.nan⟩]
    let y := Value.numeric .single [1,1] [⟨.finite 2,.nan⟩]
    isequal x x = false ∧ isequaln x x = true ∧ sameValues x y = false ∧
    isequaln (.numeric .double [1,1] [⟨.posInf,.finite 0⟩])
      (.numeric .double [1,1] [⟨.negInf,.finite 0⟩]) = false := by
  simp only [isequal, noNaN, isequaln, sameValues, key]
  decide

theorem recursive_defaults :
    getVar "k" [.text "defaults",asCell [.text "defaults",asCell
      [.text "x",.text "k",.chars [1,1] [107],num 2,.text "k",num 9]]] = num 2 := by
  simp only [getVar, asCell, num, depth, List.map_cons, List.map_nil]
  rfl

theorem lookup_step (name : String) (fuel : Nat) (args : List Value) :
    lookup name (fuel+1) args = (match first name args with
    | some v => v
    | none => match first "defaults" args with
      | some (.cell _ defaults) => lookup name fuel defaults
      | _ => missing) := by rw [lookup]

theorem snapshot_collision :
    let a : Pairs := [("x", asCell [asCell [num 1]])]
    let b : Pairs := [("x", asCell [asCell [.numeric .uint8 [1,1] [number 1]]])]
    sameState (fun _ => 7) (save (fun _ => 7) false a) b = false := by
  simp only [sameState, isequal, isequaln, noNaN, save, Bool.false_eq_true, ↓reduceIte, sameValues, snapshot, serialize,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, asCell, num, key, List.map_cons, List.map_nil]
  decide

theorem redraw_child_failure (env : Environment) (old : Editor) (args : Pairs)
    (p : Params) (n : Option Normalized) (e : InitError)
    (h : draw p n = .failed e) :
    redraw env old args p n =
      (.redrawError, ⟨invalidate old.cache, env.partialDrawing, old.delegated⟩) := by
  simp [redraw,h]

theorem fresh_child (env : Environment) (c : Config) (node : Node) (body : Drawing)
    (hok : env.childError node = false) :
    refreshChild env.hash env.library env.childError c node body none =
      some ⟨save env.hash env.library (childKey c (num 2) node), body, num 2⟩ := by
  simp [refreshChild, hok]

/-- `get_var` compares `varname` against `names = varargin(1:2:end)` directly,
so a nested cell key `{'k'}` does not match `'k'`. -/
theorem getVar_no_nested_cell_key :
    getVar "k" [asCell [.text "k"], num 1, .text "k", num 2] = num 2 := by
  simp only [getVar, asCell, num, depth, List.map_cons, List.map_nil]
  rfl

private theorem decode_depth_eval (args : Pairs) (fuel : Nat)
    (h : depth (asCell (serialize (arguments args))) = fuel) (name : String) :
    getVar name (serialize (arguments args)) = lookup name fuel (serialize (arguments args)) := by
  rw [getVar, h]

private theorem isequal_cell_num (dims : List Nat) (xs : List Value) (n : Int) :
    isequal (.cell dims xs) (num n) = false := by
  have hk : isequaln (.cell dims xs) (num n) = false := by
    simp [isequaln, key, num]
  simp [isequal, hk]

/-- Helper to evaluate `enabled` without expanding `isequal` via `brecOn`. -/
private theorem enabled_of_text (s : String) :
    enabled (.text s) = some (utf16 s == utf16 "on" ||
      (charKey false (textSize (utf16 s)) (utf16 s) == [.leaf (some .double) [1, 1] [number 1]])) := by
  have h1 : noNaN (num 1) = true := by simp [noNaN, num, number]
  simp only [enabled, isequal, h1]
  simp [isequaln, noNaN, key, num, strcmp, keyMatch, characterRow]

private theorem enabled_of_cell (dims : List Nat) (xs : List Value) :
    enabled (.cell dims xs) =
      if dims == [1, 1] && xs.length == 1 then some (xs.all (keyMatch · "on")) else none := by
  simp only [enabled, isequal_cell_num, Bool.or_false, strcmp]
  split <;> rfl

private theorem customFloat_of_cell (dims : List Nat) (xs : List Value) :
    customFloat (.cell dims xs) =
      if dims == [1, 1] && xs.length == 1 then some (xs.all (keyMatch · "custom")) else none := by
  simp only [customFloat, isequal_cell_num, Bool.false_eq_true, ↓reduceIte, strcmp]

/-- A 1×1 scalar cell `{'on'}` enters the pipeline branch and validates
`pipeline_latency`. -/
theorem scalar_cell_pipeline_enabled :
    (∃ p, decode [("pipeline_en", asCell [.text "on"]), ("pipeline_latency", num 2)] = .ok p ∧
      p.pipelineEnabled = true ∧ p.pipelineLatency = 2) ∧
    decode [("pipeline_en", asCell [.text "on"]), ("pipeline_latency", num (-1))] =
      .error .pipeline := by
  let a1 : Pairs := [("pipeline_en", asCell [.text "on"]), ("pipeline_latency", num 2)]
  let a2 : Pairs := [("pipeline_en", asCell [.text "on"]), ("pipeline_latency", num (-1))]
  have hd1 : depth (asCell (serialize (arguments a1))) = 2 := by
    simp only [a1, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hd2 : depth (asCell (serialize (arguments a2))) = 2 := by
    simp only [a2, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hf1 : lookup "floating_point" 2 (serialize (arguments a1)) = .text "off" := rfl
  have hp1 : lookup "pipeline_en" 2 (serialize (arguments a1)) = .cell [1, 1] [.text "on"] := rfl
  have hf2 : lookup "floating_point" 2 (serialize (arguments a2)) = .text "off" := rfl
  have hp2 : lookup "pipeline_en" 2 (serialize (arguments a2)) = .cell [1, 1] [.text "on"] := rfl
  constructor
  · change ∃ p, decode a1 = .ok p ∧ p.pipelineEnabled = true ∧ p.pipelineLatency = 2
    simp only [decode, decode_depth_eval a1 2 hd1, hf1, hp1, enabled_of_text, enabled_of_cell]
    exact ⟨_, rfl, rfl, rfl⟩
  · change decode a2 = .error .pipeline
    simp only [decode, decode_depth_eval a2 2 hd2, hf2, hp2, enabled_of_text, enabled_of_cell]
    rfl

/-- A 1×1 scalar cell `{'custom'}` enters the custom floating-point branch and
validates `exp_width`/`frac_width`. -/
theorem scalar_cell_custom_float :
    (∃ p, decode [("floating_point", asCell [.text "on"]),
                  ("float_type", asCell [.text "custom"])] = .ok p ∧
      p.floatingPoint = true ∧ p.floatType = 2 ∧
      p.exponentWidth = 6 ∧ p.fractionWidth = 19) ∧
    decode [("floating_point", .text "on"), ("float_type", asCell [.text "custom"]),
            ("exp_width", num 0)] = .error .exponent := by
  let a1 : Pairs := [("floating_point", asCell [.text "on"]),
                     ("float_type", asCell [.text "custom"])]
  let a2 : Pairs := [("floating_point", .text "on"), ("float_type", asCell [.text "custom"]),
                     ("exp_width", num 0)]
  have hd1 : depth (asCell (serialize (arguments a1))) = 2 := by
    simp only [a1, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hd2 : depth (asCell (serialize (arguments a2))) = 2 := by
    simp only [a2, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hf1 : lookup "floating_point" 2 (serialize (arguments a1)) = .cell [1, 1] [.text "on"] := rfl
  have hp1 : lookup "pipeline_en" 2 (serialize (arguments a1)) = .text "off" := rfl
  have ht1 : lookup "float_type" 2 (serialize (arguments a1)) = .cell [1, 1] [.text "custom"] := rfl
  have hf2 : lookup "floating_point" 2 (serialize (arguments a2)) = .text "on" := rfl
  have hp2 : lookup "pipeline_en" 2 (serialize (arguments a2)) = .text "off" := rfl
  have ht2 : lookup "float_type" 2 (serialize (arguments a2)) = .cell [1, 1] [.text "custom"] := rfl
  constructor
  · change ∃ p, decode a1 = .ok p ∧ p.floatingPoint = true ∧ p.floatType = 2 ∧
      p.exponentWidth = 6 ∧ p.fractionWidth = 19
    simp only [decode, decode_depth_eval a1 2 hd1, hf1, hp1, ht1, enabled_of_text,
      enabled_of_cell, customFloat_of_cell]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  · change decode a2 = .error .exponent
    simp only [decode, decode_depth_eval a2 2 hd2, hf2, hp2, ht2, enabled_of_text,
      customFloat_of_cell]
    rfl

/-- A 1×1 scalar cell `{'DSP48 core'}` selects the DSP48 implementation. -/
theorem scalar_cell_implementation :
    ∃ p, decode [("add_implementation", asCell [.text "DSP48 core"])] = .ok p ∧
      p.implementation = "DSP48 core" := by
  let a : Pairs := [("add_implementation", asCell [.text "DSP48 core"])]
  have hd : depth (asCell (serialize (arguments a))) = 2 := by
    simp only [a, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hf : lookup "floating_point" 2 (serialize (arguments a)) = .text "off" := rfl
  have hp : lookup "pipeline_en" 2 (serialize (arguments a)) = .text "off" := rfl
  change ∃ p, decode a = .ok p ∧ p.implementation = "DSP48 core"
  simp only [decode, decode_depth_eval a 2 hd, hf, hp, enabled_of_text]
  exact ⟨_, rfl, rfl⟩

/-- Nested scalar cell `{{'on'}}` does not unwrap twice and stays disabled. -/
theorem nested_cell_control_not_enabled :
    ∃ p, decode [("pipeline_en", asCell [asCell [.text "on"]]),
                 ("pipeline_latency", num (-1))] = .ok p ∧
      p.pipelineEnabled = false ∧ p.pipelineLatency = 0 := by
  let a : Pairs := [("pipeline_en", asCell [asCell [.text "on"]]),
                    ("pipeline_latency", num (-1))]
  have hd : depth (asCell (serialize (arguments a))) = 3 := by
    simp only [a, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hf : lookup "floating_point" 3 (serialize (arguments a)) = .text "off" := rfl
  have hp : lookup "pipeline_en" 3 (serialize (arguments a)) =
      .cell [1, 1] [asCell [.text "on"]] := rfl
  change ∃ p, decode a = .ok p ∧ p.pipelineEnabled = false ∧ p.pipelineLatency = 0
  simp only [decode, decode_depth_eval a 3 hd, hf, hp, enabled_of_text, enabled_of_cell]
  exact ⟨_, rfl, rfl, rfl⟩

/-- Multi-element and empty cell arrays in short-circuit `||` controls are
rejected because MATLAB `strcmp` produces a non-scalar logical array. -/
theorem nonscalar_cell_control_rejected :
    decode [("pipeline_en", asCell [.text "on", .text "off"])] =
      .error (.control "pipeline_en") ∧
    decode [("floating_point", asCell [.text "on", .text "off"])] =
      .error (.control "floating_point") ∧
    decode [("floating_point", .text "on"),
            ("float_type", asCell [.text "custom", .text "single"])] =
      .error (.control "float_type") ∧
    decode [("pipeline_en", .cell [0, 0] [])] =
      .error (.control "pipeline_en") := by
  let a1 : Pairs := [("pipeline_en", asCell [.text "on", .text "off"])]
  let a2 : Pairs := [("floating_point", asCell [.text "on", .text "off"])]
  let a3 : Pairs := [("floating_point", .text "on"),
                     ("float_type", asCell [.text "custom", .text "single"])]
  let a4 : Pairs := [("pipeline_en", .cell [0, 0] [])]
  have hd1 : depth (asCell (serialize (arguments a1))) = 2 := by
    simp only [a1, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hd2 : depth (asCell (serialize (arguments a2))) = 2 := by
    simp only [a2, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hd3 : depth (asCell (serialize (arguments a3))) = 2 := by
    simp only [a3, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hd4 : depth (asCell (serialize (arguments a4))) = 2 := by
    simp only [a4, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hf1 : lookup "floating_point" 2 (serialize (arguments a1)) = .text "off" := rfl
  have hp1 : lookup "pipeline_en" 2 (serialize (arguments a1)) =
      .cell [1, 2] [.text "on", .text "off"] := rfl
  have hf2 : lookup "floating_point" 2 (serialize (arguments a2)) =
      .cell [1, 2] [.text "on", .text "off"] := rfl
  have hf3 : lookup "floating_point" 2 (serialize (arguments a3)) = .text "on" := rfl
  have hp3 : lookup "pipeline_en" 2 (serialize (arguments a3)) = .text "off" := rfl
  have ht3 : lookup "float_type" 2 (serialize (arguments a3)) =
      .cell [1, 2] [.text "custom", .text "single"] := rfl
  have hf4 : lookup "floating_point" 2 (serialize (arguments a4)) = .text "off" := rfl
  have hp4 : lookup "pipeline_en" 2 (serialize (arguments a4)) = .cell [0, 0] [] := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change decode a1 = .error (.control "pipeline_en")
    simp only [decode, decode_depth_eval a1 2 hd1, hf1, hp1, enabled_of_text, enabled_of_cell]; rfl
  · change decode a2 = .error (.control "floating_point")
    simp only [decode, decode_depth_eval a2 2 hd2, hf2, enabled_of_cell]; rfl
  · change decode a3 = .error (.control "float_type")
    simp only [decode, decode_depth_eval a3 2 hd3, hf3, hp3, ht3, enabled_of_text,
      customFloat_of_cell]; rfl
  · change decode a4 = .error (.control "pipeline_en")
    simp only [decode, decode_depth_eval a4 2 hd4, hf4, hp4, enabled_of_text, enabled_of_cell]; rfl

/-- Inactive `float_type` is never checked when floating-point mode is off. -/
theorem inactive_float_type_nonscalar_ignored :
    ∃ p, decode [("float_type", asCell [.text "custom", .text "single"])] = .ok p ∧
      p.floatingPoint = false := by
  let a : Pairs := [("float_type", asCell [.text "custom", .text "single"])]
  have hd : depth (asCell (serialize (arguments a))) = 2 := by
    simp only [a, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hf : lookup "floating_point" 2 (serialize (arguments a)) = .text "off" := rfl
  have hp : lookup "pipeline_en" 2 (serialize (arguments a)) = .text "off" := rfl
  change ∃ p, decode a = .ok p ∧ p.floatingPoint = false
  simp only [decode, decode_depth_eval a 2 hd, hf, hp, enabled_of_text]
  exact ⟨_, rfl, rfl⟩

/-- A reused `a_debus` preserves its live omitted `outputNum`: when live
`outputNum = 4` matches saved `outputNum = 4`, `same_state_exact` hits and
retains the prior drawing. -/
theorem reused_expand_preserved_outputNum_hit (hash : Hash) (c : Config) (priorBody body : Drawing) :
    let old : Child := ⟨save hash false (expandKey (num 4) c.aFields), priorBody, num 4⟩
    refreshChild hash false (fun _ => false) c .aExpand body (some old) = some old := by
  dsimp only [refreshChild, childKey]
  have hhit : sameExact hash (save hash false (expandKey (num 4) c.aFields))
      (expandKey (num 4) c.aFields) = true := by
    have hstate : sameState hash (save hash false (expandKey (num 4) c.aFields))
        (expandKey (num 4) c.aFields) = true := by
      simp [sameState, save, isequal, isequaln, sameValues, noNaN, num, number]
    have hfold : (expandKey (num 4) c.aFields).foldl put [] = expandKey (num 4) c.aFields := by
      simp [expandKey, put]
    unfold sameExact
    rw [hstate]
    dsimp only [save]
    rw [hfold]
    simp [expandKey, asCell, num, rowValue, List.lookup, sameValues, isequaln]
  simp [hhit]

/-- When a reused `a_debus` has live `outputNum = 4` against a cache saved with
`outputNum = 2`, `same_state_exact` misses, redraws `body`, saves `outputNum = 4`,
and preserves live `outputNum = 4`. -/
theorem reused_expand_preserved_outputNum_miss (hash : Hash) (c : Config) (priorBody body : Drawing) :
    let old : Child := ⟨save hash false (expandKey (num 2) c.aFields), priorBody, num 4⟩
    refreshChild hash false (fun _ => false) c .aExpand body (some old) =
      some ⟨save hash false (expandKey (num 4) c.aFields), body, num 4⟩ := by
  dsimp only [refreshChild, childKey]
  have hmiss : sameExact hash (save hash false (expandKey (num 2) c.aFields))
      (expandKey (num 4) c.aFields) = false := by
    have hsnap : sameValues (snapshot (expandKey (num 2) c.aFields))
        (snapshot (expandKey (num 4) c.aFields)) = false := by
      simp [sameValues, snapshot, serialize, expandKey, asCell, key, charKey, textSize, utf16,
        num, number]
    simp [sameExact, sameState, save, hsnap]
  simp [hmiss]

/-- Sequential child folding short-circuits on a child-side error in `b_debus`:
the already-completed `a_debus` update is preserved, `b_debus` is not replaced,
later child `op_bussify` is halted, parent cache is invalidated, and
`.redrawError` is returned. -/
theorem redraw_child_short_circuit_error :
    let c := scalarProductiveConfig 1 0 false false false
    let oldA : Child := ⟨{}, ⟨[], []⟩, num 2⟩
    let oldB : Child := ⟨{}, ⟨[], []⟩, num 2⟩
    let oldBus : Child := ⟨{}, ⟨[], []⟩, num 2⟩
    let old : Editor := ⟨save (fun _ => 1) false [], ⟨[], []⟩,
      [(.aExpand, oldA), (.bExpand, oldB), (.bussify, oldBus)]⟩
    let env : Environment :=
      { hash := fun _ => 1, library := false, maskType := "bus_addsub",
        badEmpty := fun _ => false, parent := "top", hits := [], force := false,
        partialDrawing := ⟨[], []⟩, childError := fun n => n == .bExpand }
    let p := scalarProductiveParams 1 0 false false false
    let res := redraw env old [] p (match prepare p with | .ok n => n | .error _ => none)
    res.1 = .redrawError ∧
    res.2.cache = invalidate old.cache ∧
    res.2.delegated.lookup .aExpand =
      some ⟨save (fun _ => 1) false (expandKey (num 2) c.aFields), expandDrawing c.aFields, num 2⟩ ∧
    res.2.delegated.lookup .bExpand = some oldB ∧
    res.2.delegated.lookup .bussify = some oldBus := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Ambiguous reuse on `b_debus` also short-circuits after completing `a_debus`,
halting `op_bussify` and expiring the parent cache. -/
theorem redraw_child_short_circuit_ambiguous :
    let c := scalarProductiveConfig 1 0 false false false
    let oldBus : Child := ⟨{}, ⟨[], []⟩, num 2⟩
    let old : Editor := ⟨save (fun _ => 1) false [], ⟨[], []⟩, [(.bussify, oldBus)]⟩
    let env : Environment :=
      { hash := fun _ => 1, library := false, maskType := "bus_addsub",
        badEmpty := fun _ => false, parent := "top",
        hits := [⟨"top", "b_debus", 1, "casper_library_flow_control/bus_expand"⟩,
                 ⟨"top", "b_debus", 2, "casper_library_flow_control/bus_expand"⟩],
        force := false, partialDrawing := ⟨[], []⟩ }
    let p := scalarProductiveParams 1 0 false false false
    let res := redraw env old [] p (match prepare p with | .ok n => n | .error _ => none)
    res.1 = .redrawError ∧
    res.2.cache = invalidate old.cache ∧
    res.2.delegated.lookup .aExpand =
      some ⟨save (fun _ => 1) false (expandKey (num 2) c.aFields), expandDrawing c.aFields, num 2⟩ ∧
    res.2.delegated.lookup .bExpand = none ∧
    res.2.delegated.lookup .bussify = some oldBus := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Empty 1×0 and 0×1 vectors pass MATLAB `isvector`, so `validate` reports an
invalid selector before `conflictingLengths`. -/
theorem validate_empty_row_selector_precedence (env : Environment) (hm : env.maskType = "bus_addsub") :
    validate env [("bin_pt_a", .numeric .double [1, 0] []), ("type_a", num 9)] =
      .error (.parameter (.invalidMode "type_a" 1)) ∧
    validate env [("bin_pt_a", .numeric .double [0, 1] []), ("type_a", num 9)] =
      .error (.parameter (.invalidMode "type_a" 1)) := by
  let a1 : Pairs := [("bin_pt_a", .numeric .double [1, 0] []), ("type_a", num 9)]
  let a2 : Pairs := [("bin_pt_a", .numeric .double [0, 1] []), ("type_a", num 9)]
  have hd1 : depth (asCell (serialize (arguments a1))) = 2 := by
    simp only [a1, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hd2 : depth (asCell (serialize (arguments a2))) = 2 := by
    simp only [a2, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hf1 : lookup "floating_point" 2 (serialize (arguments a1)) = .text "off" := rfl
  have hp1 : lookup "pipeline_en" 2 (serialize (arguments a1)) = .text "off" := rfl
  have hf2 : lookup "floating_point" 2 (serialize (arguments a2)) = .text "off" := rfl
  have hp2 : lookup "pipeline_en" 2 (serialize (arguments a2)) = .text "off" := rfl
  constructor
  · change validate env a1 = .error (.parameter (.invalidMode "type_a" 1))
    simp only [validate, hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      decode, decode_depth_eval a1 2 hd1, hf1, hp1, enabled_of_text]
    rfl
  · change validate env a2 = .error (.parameter (.invalidMode "type_a" 1))
    simp only [validate, hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      decode, decode_depth_eval a2 2 hd2, hf2, hp2, enabled_of_text]
    rfl

/-- With valid selectors, empty 1×0 and 0×1 vectors reach `lengthConflict`
(`{0, 1}`) and return `.conflictingLengths`. -/
theorem validate_empty_row_conflicting_lengths (env : Environment) (hm : env.maskType = "bus_addsub") :
    validate env [("bin_pt_a", .numeric .double [1, 0] [])] =
      .error (.parameter .conflictingLengths) ∧
    validate env [("bin_pt_a", .numeric .double [0, 1] [])] =
      .error (.parameter .conflictingLengths) := by
  let a1 : Pairs := [("bin_pt_a", .numeric .double [1, 0] [])]
  let a2 : Pairs := [("bin_pt_a", .numeric .double [0, 1] [])]
  have hd1 : depth (asCell (serialize (arguments a1))) = 2 := by
    simp only [a1, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hd2 : depth (asCell (serialize (arguments a2))) = 2 := by
    simp only [a2, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hf1 : lookup "floating_point" 2 (serialize (arguments a1)) = .text "off" := rfl
  have hp1 : lookup "pipeline_en" 2 (serialize (arguments a1)) = .text "off" := rfl
  have hf2 : lookup "floating_point" 2 (serialize (arguments a2)) = .text "off" := rfl
  have hp2 : lookup "pipeline_en" 2 (serialize (arguments a2)) = .text "off" := rfl
  constructor
  · change validate env a1 = .error (.parameter .conflictingLengths)
    simp only [validate, hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      decode, decode_depth_eval a1 2 hd1, hf1, hp1, enabled_of_text]
    rfl
  · change validate env a2 = .error (.parameter .conflictingLengths)
    simp only [validate, hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      decode, decode_depth_eval a2 2 hd2, hf2, hp2, enabled_of_text]
    rfl

/-- By contrast, a 0×0 empty matrix fails MATLAB `isvector` with `.shape` before
selector validation. -/
theorem validate_empty_matrix_shape (env : Environment) (hm : env.maskType = "bus_addsub") :
    validate env [("bin_pt_a", .numeric .double [0, 0] []), ("type_a", num 9)] =
      .error .shape := by
  let a : Pairs := [("bin_pt_a", .numeric .double [0, 0] []), ("type_a", num 9)]
  have hd : depth (asCell (serialize (arguments a))) = 2 := by
    simp only [a, arguments, defaults, serialize, asCell, num, depth, List.flatMap_cons,
      List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]; rfl
  have hf : lookup "floating_point" 2 (serialize (arguments a)) = .text "off" := rfl
  have hp : lookup "pipeline_en" 2 (serialize (arguments a)) = .text "off" := rfl
  change validate env a = .error .shape
  simp only [validate, hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    decode, decode_depth_eval a 2 hd, hf, hp, enabled_of_text]
  rfl

theorem scalar_shape (c : Class) (z : Number) :
    scalarInt (.numeric c [1,1] [z]) = integer z := rfl

theorem handle_insert_step (h x : Nat) (xs : List Nat) :
    insertHandle h (x :: xs) =
      if h < x then h :: x :: xs else if h = x then x :: xs else x :: insertHandle h xs := by
  rw [insertHandle]

theorem utf16_exact (s : String) :
    utf16 s = (
      s.toList.flatMap fun c =>
        let n := c.toNat
        if n < 65536 then [n.toUInt16]
        else [(55296 + (n-65536)/1024).toUInt16, (56320 + (n-65536)%1024).toUInt16]) := rfl

theorem textSize_exact (xs : List UInt16) :
    textSize xs = (
      if xs.isEmpty then [0,0] else [1,xs.length]) := rfl

theorem shape_exact (subject : Value) :
    shape subject = (
      match subject with
      | .text s => textSize (utf16 s)
      | .numeric _ dims _ | .chars dims _ | .cell dims _ => dims) := by cases subject <;> rfl

theorem characterRow_exact (subject : Value) :
    characterRow subject = (
      match subject with
      | .text s => some (utf16 s)
      | .chars dims xs => if dims == textSize xs then some xs else none
      | _ => none) := by cases subject <;> rfl

theorem keyMatch_exact (x : Value) (s : String) :
    keyMatch x s = (
      characterRow x == some (utf16 s)) := rfl

theorem strcmp_exact (x : Value) (s : String) :
    strcmp x s = (
      match x with
      | .cell dims xs =>
        if dims == [1, 1] && xs.length == 1 then some (xs.all (keyMatch · s)) else none
      | _ => some (keyMatch x s)) := by cases x <;> rfl

theorem strcmpIf_exact (x : Value) (s : String) :
    strcmpIf x s = (
      match x with
      | .cell dims xs =>
        !dims.contains 0 && !xs.isEmpty && dims.prod == xs.length && xs.all (keyMatch · s)
      | _ => keyMatch x s) := by cases x <;> rfl

theorem number_exact (n : Int) :
    number n = (
      ⟨.finite n, .finite 0⟩) := rfl

theorem num_exact (n : Int) :
    num n = (
      .numeric .double [1,1] [number n]) := rfl

theorem asCell_exact (xs : List Value) :
    asCell xs = (
      .cell [1,xs.length] xs) := rfl

theorem charKey_exact (strict : Bool) (dims : List Nat) (xs : List UInt16) :
    charKey strict dims xs = (
      [.leaf (if strict then none else some .double) dims (xs.map fun u => number u.toNat)]) := rfl

theorem isequaln_exact (x y : Value) :
    isequaln x y = (
      key false x == key false y) := rfl

theorem isequal_exact (x y : Value) :
    isequal x y = (
      noNaN x && noNaN y && isequaln x y) := rfl

theorem sameValues_exact (x y : Value) :
    sameValues x y = (
      key true x == key true y) := rfl

theorem first_exact (name : String) (args : List Value) :
    first name args = (
      ((pairList args).find? (fun p => keyMatch p.1 name)).map Prod.snd) := rfl

theorem getVar_exact (name : String) (args : List Value) :
    getVar name args = (
      lookup name (depth (asCell args)) args) := rfl

theorem serialize_exact (pairs : Pairs) :
    serialize pairs = (
      pairs.flatMap fun (k,v) => [.text k,v]) := rfl

theorem defaults_exact :
    defaults = (
      [("drawing_revision", num 4), ("opmode", num 0),
       ("n_bits_a", num 8), ("bin_pt_a", num 3), ("type_a", num 1),
       ("n_bits_b", num 4), ("bin_pt_b", num 3), ("type_b", num 1),
       ("n_bits_out", num 8), ("bin_pt_out", num 3), ("type_out", num 1),
       ("pipeline_en", .text "off"), ("pipeline_latency", num 0),
       ("floating_point", .text "off"), ("float_type", .text "single"),
       ("exp_width", num 6), ("frac_width", num 19), ("overflow", num 1),
       ("quantization", num 0), ("add_implementation", .text "fabric core"),
       ("csp_latency", num 1), ("async", .text "off"), ("cmplx", .text "on"), ("misc", .text "on")]) := rfl

theorem callbackOrder_exact :
    callbackOrder = (
      ["opmode","n_bits_a","bin_pt_a","type_a","n_bits_b","bin_pt_b","type_b",
       "n_bits_out","bin_pt_out","floating_point","float_type","exp_width","frac_width",
       "type_out","overflow","quantization","add_implementation","csp_latency",
       "pipeline_en","pipeline_latency","cmplx","misc","async"]) := rfl

theorem maskFields_exact :
    maskFields = (
      [("opmode",num 0), ("n_bits_a",num 0), ("bin_pt_a",num 3), ("type_a",num 1),
       ("n_bits_b",num 4), ("bin_pt_b",num 3), ("type_b",num 1), ("cmplx",.text "on"),
       ("misc",.text "on"), ("async",.text "off"), ("floating_point",num 0),
       ("float_type",num 1), ("exp_width",num 6), ("frac_width",num 19),
       ("n_bits_out",num 8), ("bin_pt_out",num 3), ("type_out",num 1),
       ("quantization",num 0), ("overflow",num 1), ("add_implementation",.text "fabric core"),
       ("csp_latency",num 1), ("pipeline_en",num 0), ("pipeline_latency",num 0)]) := rfl

theorem callback_exact (edits : Pairs) :
    callback edits = (
      callbackOrder.map fun name => (name, getVar name (serialize (edits ++ maskFields)))) := rfl

theorem arguments_exact (args : Pairs) :
    arguments args = (
      ("defaults", asCell (serialize defaults)) :: args) := rfl

theorem enabled_exact (v : Value) :
    enabled v = (
      (strcmp v "on").map fun b => b || isequal v (num 1)) := rfl

theorem customFloat_exact (v : Value) :
    customFloat v = (
      if isequal v (num 2) then some true else strcmp v "custom") := rfl

theorem integer_exact (subject : Number) :
    integer subject = (
      match subject with
      | ⟨.finite q, .finite i⟩ => if i == 0 && q.den == 1 then some q.num else none
      | _ => none) := rfl

theorem scalarInt_exact (subject : Value) :
    scalarInt subject = (
      match subject with
      | .numeric _ [1,1] [v] => integer v
      | _ => none) := rfl

theorem vectorShape_exact (subject : List Nat) :
    vectorShape subject = (
      match subject with
      | [r,c] => r == 1 || c == 1
      | _ => false) := rfl

theorem allZero_exact (x : Value) :
    allZero x = (
      (shape x).contains 0 || match x with
        | .numeric _ _ xs => xs.all (· == number 0)
        | .chars _ xs => xs.all (· == 0)
        | .text s => (utf16 s).all (· == 0)
        | _ => false) := rfl

theorem vector_exact (v : Value) :
    vector v = (
      do
      let .numeric _ dims xs := v | none
      guard (vectorShape dims && dims.prod == xs.length)
      let values ← xs.mapM integer
      pure ⟨values, if dims.headD 0 = 1 then .row else .column⟩) := rfl

theorem implementationName_exact (v : Value) :
    implementationName v = (
      (["behavioral HDL", "fabric core", "DSP48 core"].find? (strcmpIf v)).getD "") := rfl

theorem readInt_exact (v : Value) (lo : Int) (e : Reject) :
    readInt v lo e = (
      do
      let some n := scalarInt v | throw e
      if n < lo then throw e
      pure n) := rfl

theorem laneParam_exact (v : Value) :
    laneParam v = (
      match vector v with
      | none => .error .descriptor
      | some p => .ok p) := rfl

theorem floatWidths_exact (v : Value) :
    floatWidths v = (
      do
      if (shape v).contains 0 then pure (row [])
      else if vectorShape (shape v) then pure (row (List.replicate (shape v).prod 1))
      else throw .widths) := rfl

theorem decode_exact (args : Pairs) :
    decode args = (
      do
      let val := fun name => getVar name (serialize (arguments args))
      let some fp := enabled (val "floating_point") | throw (.control "floating_point")
      let some pipe := enabled (val "pipeline_en") | throw (.control "pipeline_en")
      let pl ← if pipe then readInt (val "pipeline_latency") 0 .pipeline else pure 0
      let a := val "n_bits_a"
      let b := val "n_bits_b"
      if !fp && (allZero a || allZero b) then
        return { libraryDefaults with pipelineEnabled := pipe, pipelineLatency := pl }
      let aw ← if fp then floatWidths a else pure (row [])
      let bw ← if fp then floatWidths b else pure (row [])
      let custom ← if fp then
          match customFloat (val "float_type") with
          | some c => pure c
          | none => throw (.control "float_type")
        else pure false
      let e ← if fp && custom then readInt (val "exp_width") 1 .exponent else pure 8
      let f ← if fp && custom then readInt (val "frac_width") 1 .fraction else pure 24
      let lat ← readInt (val "csp_latency") 0 .latency
      let names := if fp then ["opmode"] else
        ["n_bits_a","bin_pt_a","type_a","n_bits_b","bin_pt_b","type_b",
         "n_bits_out","bin_pt_out","type_out","opmode","overflow","quantization"]
      if !(names.all fun k => vectorShape (shape (val k))) then throw .shape
      let lane := fun k => laneParam (val k)
      let fixedOnly := fun k => if fp then pure (scalar 0) else lane k
      pure {
        nBitsA := ← if fp then pure aw else lane "n_bits_a"
        nBitsB := ← if fp then pure bw else lane "n_bits_b"
        binPtA := ← fixedOnly "bin_pt_a"
        typeA := ← fixedOnly "type_a"
        binPtB := ← fixedOnly "bin_pt_b"
        typeB := ← fixedOnly "type_b"
        nBitsOut := ← fixedOnly "n_bits_out"
        binPtOut := ← fixedOnly "bin_pt_out"
        typeOut := ← fixedOnly "type_out"
        opmode := ← lane "opmode"
        overflow := ← fixedOnly "overflow"
        quantization := ← fixedOnly "quantization"
        implementation := implementationName (val "add_implementation")
        floatingPoint := fp
        floatType := if custom then 2 else 1
        exponentWidth := e
        fractionWidth := f
        complex := strcmpIf (val "cmplx") "on"
        misc := strcmpIf (val "misc") "on"
        async := strcmpIf (val "async") "on"
        pipelineEnabled := pipe
        pipelineLatency := pl
        latency := lat }) := rfl

theorem snapshot_exact (args : Pairs) :
    snapshot args = (
      asCell (serialize args)) := rfl

theorem sameState_exact (hash : Hash) (saved : Cache) (args : Pairs) :
    sameState hash saved args = (
      isequal saved.version (num 3) &&
        saved.state == some (hash (snapshot args)) &&
        sameValues saved.snapshot (snapshot args)) := rfl

theorem put_exact (ps : Pairs) (p : String × Value) :
    put ps p = (
      ps.filter (fun old => old.1 != p.1) ++ [p]) := rfl

theorem save_exact (hash : Hash) (library : Bool) (args : Pairs) :
    save hash library args = (
      let params := args.foldl put []
      if library then { parameters := params, persistent := true }
      else ⟨num 3, some (hash (snapshot args)), snapshot args, params, true⟩) := rfl

theorem invalidate_exact (saved : Cache) :
    invalidate saved = (
      { saved with state := none }) := rfl

theorem sameExact_exact (hash : Hash) (saved : Cache) (args : Pairs) :
    sameExact hash saved args = (
      sameState hash saved args && saved.parameters.length == args.length &&
        args.all fun (name,x) => match saved.parameters.lookup name with
          | none => false
          | some y => match x,y with
            | .cell _ _, .cell _ _ => isequaln x y
            | _, _ => sameValues x y) := rfl

theorem directHandles_exact (parent name : String) (hits : List Candidate) :
    directHandles parent name hits = (
      ((hits.filter fun c => c.parent == parent && c.name == name).map Candidate.handle).foldr insertHandle []) := rfl

theorem reuse_exact (parent name ref : String) (hits : List Candidate) (force : Bool) :
    reuse parent name ref hits force = (
      match directHandles parent name hits with
      | [] => .create
      | [h] =>
        let src := ((hits.find? fun c => c.handle == h).map Candidate.source).getD ""
        if force || (src.replace "\n" " ").toLower == ref.toLower then .update else .replace
      | _ => .ambiguous) := rfl

theorem rowValue_exact (xs : List Int) :
    rowValue xs = (
      .numeric .double [1,xs.length] (xs.map number)) := rfl

theorem expandKey_exact (outputNum : Value) (fields : List Field) :
    expandKey outputNum fields = (
      [("defaults", asCell (serialize [
        ("mode", .text "divisions of equal size"), ("outputNum", num 2), ("outputWidth", num 8),
        ("outputBinaryPt", num 7), ("outputArithmeticType", num 1), ("outputToWorkspace", .text "off"),
        ("variablePrefix", .text "out"), ("outputToModelAsWell", .text "off"),
        ("block_version", num 1), ("draw_version", num 3)])),
       ("mode", .text "divisions of arbitrary size"), ("outputNum", outputNum),
       ("outputWidth", rowValue (fields.map fun f => f.width)),
       ("outputBinaryPt", rowValue (fields.map Field.binaryPoint)),
       ("outputArithmeticType", rowValue (fields.map Field.arithmeticType)),
       ("show_format", .text "on"), ("outputToWorkspace", .text "off"),
       ("variablePrefix", .text ""), ("outputToModelAsWell", .text "on")]) := rfl

theorem childKey_exact (c : Config) (outputNum : Value) (subject : Node) :
    childKey c outputNum subject = (
      match subject with
      | .aExpand => expandKey outputNum c.aFields
      | .bExpand => expandKey outputNum c.bFields
      | .bussify => [("defaults", asCell (serialize [("inputNum", num 2)])),
          ("inputNum", num c.lanes.length)]
      | .pipeA | .pipeB | .pipeOut =>
        [("defaults", asCell (serialize [("block_version", num 2)])), ("latency", num c.pipeline)]
      | _ => []) := by cases subject <;> rfl

theorem refreshChild_exact (hash : Hash) (library : Bool) (childError : Node → Bool) (c : Config)
    (node : Node) (body : Drawing) (prior : Option Child) :
    refreshChild hash library childError c node body prior = (
      if childError node then none
      else
        let outputNum := match prior with | some old => old.outputNum | none => num 2
        let args := childKey c outputNum node
        let fresh : Child := ⟨save hash library args, body, outputNum⟩
        match prior with
        | none => some fresh
        | some old =>
          let hit := if node == .aExpand || node == .bExpand then sameExact hash old.cache args
            else sameState hash old.cache args
          some (if hit then old else fresh)) := rfl

theorem evaluated_exact (name : String) :
    evaluated name = (
      !["cmplx","misc","async","add_implementation"].contains name &&
        callbackOrder.contains name) := rfl

theorem emptyFailure_exact (env : Environment) (args : Pairs) :
    emptyFailure env args = (
      args.any fun (name,v) => (shape v).contains 0 && evaluated name && env.badEmpty name) := rfl

theorem validate_exact (env : Environment) (args : Pairs) :
    validate env args = (
      do
      if env.maskType != "bus_addsub" then throw .maskType
      let p ← decode args
      match prepare p with
      | .error e => throw (.parameter e)
      | .ok n =>
        if emptyFailure env (arguments args) then throw .emptyEvaluation
        pure (p,n)) := rfl

theorem oldChild_exact (env : Environment) (old : Editor) (c : Config) (node : Node) :
    oldChild env old c node = (
      let b := blockFor c node
      if reuse env.parent b.name b.source env.hits env.force == .update then
        old.delegated.lookup node
      else none) := rfl

theorem putChild_exact (delegated : List (Node × Child)) (node : Node) (child : Child) :
    putChild delegated node child = (
      delegated.filter (fun p => p.1 != node) ++ [(node, child)]) := rfl

theorem refreshChildren_base (env : Environment) (old : Editor) (c : Config)
    (current completed : List (Node × Child)) :
    refreshChildren env old c [] current completed = (
      .ok completed) := by rw [refreshChildren]

theorem refreshChildren_step (env : Environment) (old : Editor) (c : Config)
    (node : Node) (body : Drawing) (rest : List (Node × Drawing))
    (current completed : List (Node × Child)) :
    refreshChildren env old c ((node, body) :: rest) current completed = (
      let b := blockFor c node
      if reuse env.parent b.name b.source env.hits env.force == .ambiguous then
        .error current
      else match refreshChild env.hash env.library env.childError c node body (oldChild env old c node) with
        | none => .error current
        | some updated =>
          refreshChildren env old c rest (putChild current node updated)
            (completed ++ [(node, updated)])) := by rw [refreshChildren]

theorem redraw_exact (env : Environment) (old : Editor) (args : Pairs)
    (p : Params) (n : Option Normalized) :
    redraw env old args p n = (
      let expired := invalidate old.cache
      let failure (delegated : List (Node × Child)) : Action × Editor :=
        (.redrawError, ⟨expired, env.partialDrawing, delegated⟩)
      let done := save env.hash env.library (arguments args)
      match draw p n with
      | .failed _ => failure old.delegated
      | .empty => (.savedEmpty, ⟨done, ⟨[],[]⟩, []⟩)
      | .generated c =>
        let (drawing,subs) := render c
        let nonDelegated := drawing.blocks.filter fun b =>
          !subs.any fun (node,_) => nodeName node == b.name
        if nonDelegated.any (fun b => reuse env.parent b.name b.source env.hits env.force == .ambiguous)
          then failure old.delegated
        else match refreshChildren env old c subs old.delegated [] with
          | .error partialDelegated => failure partialDelegated
          | .ok updated => (.generated c, ⟨done, drawing, updated⟩)) := rfl

theorem runInit_exact (env : Environment) (old : Editor) (args : Pairs) :
    runInit env old args = (
      match validate env args with
      | .error e => (.rejected e,old)
      | .ok (p,n) =>
        if sameState env.hash old.cache (arguments args) then (.hit,old)
        else redraw env old args p n) := rfl


theorem decode_rejection (env : Environment) (old : Editor) (args : Pairs) (e : Reject)
    (hm : env.maskType = "bus_addsub") (hd : decode args = .error e) :
    runInit env old args = (.rejected e, old) := by
  apply rejection_preserves
  simp [validate,hm,hd,bind,Except.bind]

theorem prepare_rejection (env : Environment) (old : Editor) (args : Pairs)
    (p : Params) (e : InitError) (hm : env.maskType = "bus_addsub")
    (hd : decode args = .ok p) (he : prepare p = .error e) :
    runInit env old args = (.rejected (.parameter e), old) := by
  apply rejection_preserves
  simp [validate,hm,hd,he,bind,Except.bind]
  rfl

theorem saved_hit (hash : Hash) (args : Pairs) :
    sameState hash (save hash false args) args = true := by
  simp [sameState, save, isequal, isequaln, sameValues, noNaN, num, number]

theorem noNaN_cell (dims : List Nat) (xs : List Value) :
    noNaN (.cell dims xs) = (xs.map noNaN).all id := by rw [noNaN]

theorem depth_cell (dims : List Nat) (xs : List Value) :
    depth (.cell dims xs) = 1 + (xs.map depth).foldl max 0 := by rw [depth]

theorem noNaN_numeric (cls : Class) (dims : List Nat) (xs : List Number) :
    noNaN (.numeric cls dims xs) = (xs.all fun z => z.re != .nan && z.im != .nan) := by
  rw [noNaN]

theorem key_text (strict : Bool) (s : String) :
    key strict (.text s) = charKey strict (textSize (utf16 s)) (utf16 s) := by rw [key]

theorem key_chars (strict : Bool) (dims : List Nat) (xs : List UInt16) :
    key strict (.chars dims xs) = charKey strict dims xs := by rw [key]

theorem key_numeric (strict : Bool) (cls : Class) (dims : List Nat) (xs : List Number) :
    key strict (.numeric cls dims xs) =
      [.leaf (some (if strict then cls else .double)) dims xs] := by rw [key]

theorem key_cell (strict : Bool) (dims : List Nat) (xs : List Value) :
    key strict (.cell dims xs) =
      .cell dims xs.length :: (xs.map (key strict)).flatten := by rw [key]

theorem text_leaves (s : String) (dims : List Nat) (xs : List UInt16) :
    noNaN (.text s) = true ∧ noNaN (.chars dims xs) = true ∧
    depth (.text s) = 0 ∧ depth (.chars dims xs) = 0 := by simp [noNaN, depth]

theorem depth_numeric (c : Class) (dims : List Nat) (xs : List Number) :
    depth (.numeric c dims xs) = 0 := by simp [depth]

theorem value_equality (a b : Class) (dims : List Nat) (xs ys : List Number) :
    isequaln (.numeric a dims xs) (.numeric b dims ys) = true ↔ xs = ys := by
  simp [isequaln, key_numeric]

theorem code_unit_equality (c : Class) (dims : List Nat) (xs : List UInt16) :
    let nums := Value.numeric c dims (xs.map fun u => number u.toNat)
    isequaln (.chars dims xs) nums = true ∧ sameValues (.chars dims xs) nums = false := by
  simp [isequaln, sameValues, key_numeric, key_chars, charKey]

theorem pairList_empty (x : Value) : pairList [] = [] ∧ pairList [x] = [] := by
  simp [pairList]

theorem pairList_cons (k v : Value) (args : List Value) :
    pairList (k :: v :: args) = (k,v) :: pairList args := by rw [pairList]

theorem lookup_empty (name : String) (args : List Value) :
    lookup name 0 args = .numeric .double [1,1] [⟨.nan, .finite 0⟩] := by rw [lookup]; rfl

theorem handle_insert_empty (h : Nat) : insertHandle h [] = [h] := by rw [insertHandle]

end Casper.BusAddsubFamily.Mask
