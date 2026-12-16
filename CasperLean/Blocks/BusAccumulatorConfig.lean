import Std

/-!
The bus accumulator at drawing revision 3. The parent validates and flattens
vector descriptors before the cache decision. The child Slice budget, vendor
width check and compact optional ports apply during construction.
-/

namespace Casper.BusAccumulator

def sourceRevision : String := "ae0a1f9e9c6024a59410d6ca41f0443e9f646898"
def catalogEntry : String := "casper_library_bus/bus_accumulator"

inductive Overflow where
  | wrap | saturate | flag
  deriving DecidableEq, Repr, Inhabited

inductive InputKind where
  | unsigned | signed | boolean | discard
  deriving DecidableEq, Repr, Inhabited

structure Lane where
  inputWidth : Nat
  outputWidth : Nat
  binaryPoint : Int
  kind : InputKind
  overflow : Overflow
  deriving DecidableEq, Repr, Inhabited

structure Config where
  lanes : List Lane
  logicalCount : Nat
  reset : Bool
  enable : Bool
  complex : Bool
  misc : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Values are stored in MATLAB column-major linear-index order. Rectangularity
is checked at the resolved-array boundary; malformed lists are not MATLAB arrays. -/
structure IntArray where
  rows : Nat
  cols : Nat
  values : List Int
  deriving DecidableEq, Repr, Inhabited

def IntArray.row (xs : List Int) : IntArray := ⟨1, xs.length, xs⟩
def IntArray.column (xs : List Int) : IntArray := ⟨xs.length, 1, xs⟩
def IntArray.scalar (x : Int) : IntArray := IntArray.row [x]
def IntArray.empty : IntArray := ⟨0, 0, []⟩
def IntArray.isEmpty (a : IntArray) : Bool := a.rows == 0 || a.cols == 0
def IntArray.rectangular (a : IntArray) : Bool := a.values.length == a.rows * a.cols
def IntArray.matlabLength (a : IntArray) : Nat :=
  if a.isEmpty then 0 else max a.rows a.cols

structure RawConfig where
  nBitsIn : IntArray
  binPtIn : IntArray
  typeIn : IntArray
  nBitsOut : IntArray
  overflows : IntArray
  reset : Bool
  enable : Bool
  complex : Bool
  misc : Bool
  deriving DecidableEq, Repr, Inhabited

def libraryDefault : RawConfig :=
  ⟨IntArray.empty, .scalar 3, .scalar 1, .scalar 16, .scalar 1,
    true, true, true, true⟩

def initializerFallback : RawConfig :=
  ⟨.row [8, 8, 8, 8], .scalar 0, .scalar 1, .scalar 16, .scalar 1,
    true, true, false, true⟩

inductive Parameter where
  | inputWidth | binaryPoint | inputType | outputWidth | overflow
  deriving DecidableEq, Repr, Inhabited

inductive ConfigError where
  | malformedArray (parameter : Parameter)
  | inputListConflict
  | outputListConflict
  | repetition (parameter : Parameter)
  | complexReshape (parameter : Parameter)
  | inputWidth (index : Nat) (width : Int)
  | binaryPoint (index : Nat) (width point : Int)
  | inputType (index : Nat) (value : Int)
  | booleanFormat (index : Nat) (width point : Int)
  | unboundOverflow (index : Nat) (value : Int)
  | vendorWidth (index : Nat) (width : Int)
  | missingDataPort (port : Nat)
  | notVector
  | outputDivisor (logical pattern : Nat)
  | sliceRange (index : Nat)
  /-- Defensive destination check against the compact Accumulator signature. -/
  | missingEnablePort (index : Nat)
  deriving DecidableEq, Repr

def emptyConfig (r : RawConfig) : Config :=
  ⟨[], 0, r.reset, r.enable, r.complex, r.misc⟩

def maximumLength (ns : List Nat) : Nat := ns.foldl max 0

/-- Equivalent resolved length partition: one length, or scalar and one
non-scalar length. In particular [0,1] is a conflict and [0,0] is not. -/
def compatibleLengths (ns : List Nat) : Bool :=
  let m := maximumLength ns
  ns.all fun n => n == m || n == 1

def inputLengths (r : RawConfig) : List Nat :=
  [r.nBitsIn.matlabLength, r.binPtIn.matlabLength, r.typeIn.matlabLength]

def outputLengths (r : RawConfig) : List Nat :=
  [r.nBitsOut.matlabLength, r.overflows.matlabLength]

def checkRectangular (p : Parameter) (a : IntArray) : Except ConfigError Unit :=
  if a.rectangular then .ok () else .error (.malformedArray p)

/-- The all-vector guard excludes genuine matrices even for real signals.
A 1×0 or 0×1 descriptor can pass isvector, but cannot serve as a divisor. -/
def vectorShape (a : IntArray) : Bool := a.rectangular && (a.rows == 1 || a.cols == 1)

def vectors (r : RawConfig) : Bool :=
  [r.nBitsIn, r.binPtIn, r.typeIn, r.nBitsOut, r.overflows].all vectorShape

def repeatedValues (count : Nat) (a : IntArray) : List Int :=
  (List.replicate (count / a.matlabLength) a.values).flatten

/-- All five descriptors have been reshaped to a row before repmat. -/
def repeatTo (p : Parameter) (count : Nat) (a : IntArray) : Except ConfigError IntArray :=
  if a.matlabLength == 0 || count % a.matlabLength != 0 then .error (.repetition p)
  else .ok (.row (repeatedValues count a))

def verticalDuplicate (a : IntArray) : List Int := a.values.flatMap fun x => [x, x]

def complexExpand (p : Parameter) (count : Nat) (a : IntArray) : Except ConfigError IntArray :=
  if a.values.length == count then .ok (.row (verticalDuplicate a))
  else .error (.complexReshape p)

def maybeComplex (p : Parameter) (enabled : Bool) (count : Nat) (a : IntArray) :
    Except ConfigError IntArray :=
  if enabled then complexExpand p count a else .ok a

structure InputFormat where
  width : Nat
  point : Int
  kind : InputKind
  deriving DecidableEq, Repr, Inhabited

/-- Child bus_expand validation, in the source's width, point, kind, Boolean order. -/
def resolveInput (index : Nat) (width point kind : Int) : Except ConfigError InputFormat := do
  if width ≤ 0 then throw (.inputWidth index width)
  if width < point then throw (.binaryPoint index width point)
  let k ←
    if kind == 0 then pure InputKind.unsigned
    else if kind == 1 then pure InputKind.signed
    else if kind == 2 then pure InputKind.boolean
    else if kind == 9 then pure InputKind.discard
    else throw (.inputType index kind)
  if k == .boolean && (width != 1 || point != 0) then
    throw (.booleanFormat index width point)
  pure ⟨width.toNat, point, k⟩

/-- uint64(flintmax) in bus_expand. Subtract before addition so an
out-of-range prefix never participates in a Slice offset. -/
def sliceLimit : Nat := 2 ^ 53

def resolveInputsFrom : Nat → Nat → List Int → List Int → List Int → Nat →
    Except ConfigError (List InputFormat)
  | 0, _, _, _, _, _ => .ok []
  | count + 1, index, widths, points, kinds, budget => do
      let w := widths.headD 0
      if budget < w.toNat then throw (.sliceRange index)
      let f ← resolveInput index w (points.headD 0) (kinds.headD 0)
      let fs ← resolveInputsFrom count (index + 1) widths.tail points.tail kinds.tail
        (budget - w.toNat)
      pure (f :: fs)

def resolveInputs (count : Nat) (widths points kinds : IntArray) :
    Except ConfigError (List InputFormat) :=
  resolveInputsFrom count 0 widths.values points.values kinds.values sliceLimit

/-- The preceding parent guard makes any other switch value unreachable.
Even in isolation this decoder cannot inherit an earlier lane's mode. -/
def resolveOverflow (index : Nat) (value : Int) (_previous : Option Overflow) :
    Except ConfigError Overflow :=
  if value == 0 then .ok .wrap
  else if value == 1 then .ok .saturate
  else if value == 2 then .ok .flag
  else .error (.unboundOverflow index value)

def enableDestination (reset : Bool) : Nat := 2 + reset.toNat

def enablePortMissing (reset enable : Bool) : Bool :=
  enable && (enableDestination reset != (if reset then 3 else 2))

/-- One iteration of the source accumulator loop per physical lane, in the
source order: overflow switch, vendor width, data-port line, enable-port line. -/
def resolveLanes (reset enable : Bool) (availablePorts : Nat) : Nat → Option Overflow →
    List InputFormat → List Int → List Int → Except ConfigError (List Lane)
  | _, _, [], _, _ => .ok []
  | index, previous, f :: fs, w :: ws, o :: os => do
      let overflow ← resolveOverflow index o previous
      -- The parent passes n_bits through; positivity belongs to the represented
      -- vendor-resolution boundary, not to a fabricated parent validation.
      if w ≤ 0 then throw (.vendorWidth index w)
      if availablePorts ≤ index then throw (.missingDataPort (index + 1))
      if enablePortMissing reset enable then throw (.missingEnablePort index)
      let rest ← resolveLanes reset enable availablePorts (index + 1) (some overflow) fs ws os
      pure (⟨f.width, w.toNat, f.point, f.kind, overflow⟩ :: rest)
  | _, _, _ :: _, [], _ => .error (.repetition .outputWidth)
  | _, _, _ :: _, _ :: _, [] => .error (.repetition .overflow)

structure Normalized where
  count : Nat
  inputWidths : IntArray
  inputPoints : IntArray
  inputKinds : IntArray
  outputWidths : IntArray
  overflows : IntArray
  deriving DecidableEq, Repr

def modeCode (x : Int) : Bool := x == 0 || x == 1 || x == 2

/-- MATLAB find(...,1) with zero-based model diagnostics. -/
def firstBad (ok : Int → Bool) (xs : List Int) (err : Nat → Int → ConfigError) :
    ConfigError :=
  let i := xs.findIdx fun x => !ok x
  err i (xs[i]?.getD 0)

def preflight (r : RawConfig) : Except ConfigError Unit :=
  if !vectors r then .error .notVector
  else if !r.nBitsIn.values.all (fun w => 0 < w) then
    .error (firstBad (fun w => 0 < w) r.nBitsIn.values .inputWidth)
  else if !r.typeIn.values.all modeCode then .error (firstBad modeCode r.typeIn.values .inputType)
  else if !r.overflows.values.all modeCode then
    .error (firstBad modeCode r.overflows.values .unboundOverflow)
  else if !compatibleLengths (inputLengths r) then .error .inputListConflict
  else if !compatibleLengths (outputLengths r) then .error .outputListConflict
  else
    let count := maximumLength (inputLengths r)
    let pattern := maximumLength (outputLengths r)
    if pattern == 0 || count % pattern != 0 then .error (.outputDivisor count pattern)
    else .ok ()

def expandPattern (complex : Bool) (count : Nat) (a : IntArray) : IntArray :=
  let row := IntArray.row (repeatedValues count a)
  if complex then .row (verticalDuplicate row) else row

def normalizedRows (r : RawConfig) : Normalized :=
  let n := maximumLength (inputLengths r)
  let expand := expandPattern r.complex n
  ⟨n, expand r.nBitsIn, expand r.binPtIn, expand r.typeIn,
    expand r.nBitsOut, expand r.overflows⟩

def normalizeConfig (r : RawConfig) : Except ConfigError Normalized :=
  match preflight r with
  | .error e => .error e
  | .ok () => .ok (normalizedRows r)

/-- Executable resolved initializer. Integer widths, points and overflow codes
remain signed until the corresponding checks; no negative case is dropped. -/
def resolve (r : RawConfig) : Except ConfigError Config := do
  if r.nBitsIn.isEmpty then return emptyConfig r
  let n ← normalizeConfig r
  let physicalCount := if r.complex then n.count * 2 else n.count
  let inputs ← resolveInputs physicalCount n.inputWidths n.inputPoints n.inputKinds
  let availablePorts := (inputs.filter fun f => f.kind != .discard).length
  let lanes ← resolveLanes r.reset r.enable availablePorts 0 none inputs
    n.outputWidths.values n.overflows.values
  return ⟨lanes, n.count, r.reset, r.enable, r.complex, r.misc⟩

inductive InputPort where
  | din | rst | en | misci
  deriving DecidableEq, Repr

inductive OutputPort where
  | dout | misco
  deriving DecidableEq, Repr

def inputPorts (c : Config) : List InputPort :=
  if c.lanes.isEmpty then []
  else [.din] ++ (if c.reset then [.rst] else []) ++
    (if c.enable then [.en] else []) ++ (if c.misc then [.misci] else [])

def outputPorts (c : Config) : List OutputPort :=
  if c.lanes.isEmpty then [] else [.dout] ++ (if c.misc then [.misco] else [])

def controlOwner (c : Config) (physicalLane : Nat) : Nat :=
  if c.complex then physicalLane / 2 else physicalLane

def requestedResetPort (c : Config) : Option Nat := if c.reset then some 2 else none
def requestedEnablePort (c : Config) : Option Nat := if c.enable then some (enableDestination c.reset) else none

/-- Independent vendor signature with disabled controls omitted. -/
def compactEnablePort (c : Config) : Option Nat :=
  if c.enable then some (if c.reset then 3 else 2) else none

inductive Node where
  | input (port : InputPort)
  | output (port : OutputPort)
  | dataSplit | resetSplit | enableSplit
  | accumulator (index : Nat)
  | miscDelay | join
  | expandIn (bus : InputPort)
  | slice (bus : InputPort) (index : Nat)
  | cast (bus : InputPort) (index : Nat)
  | expandOut (bus : InputPort) (index : Nat)
  | packIn (index : Nat)
  | packCast (index : Nat)
  | concat | packOut
  deriving DecidableEq, Repr

structure Edge where
  source : Node
  sourcePort : Nat
  destination : Node
  destinationPort : Nat
  deriving DecidableEq, Repr

def laneEdges (c : Config) (i : Nat) : List Edge :=
  [⟨.dataSplit, i + 1, .accumulator i, 1⟩,
   ⟨.accumulator i, 1, .join, i + 1⟩] ++
  (if c.reset then [⟨.resetSplit, controlOwner c i + 1, .accumulator i, 2⟩] else []) ++
  (if c.enable then [⟨.enableSplit, controlOwner c i + 1, .accumulator i, enableDestination c.reset⟩] else [])

def drawingEdges (c : Config) : List Edge :=
  if c.lanes.isEmpty then [] else
    [⟨.input .din, 1, .dataSplit, 1⟩] ++
    (if c.reset then [⟨.input .rst, 1, .resetSplit, 1⟩] else []) ++
    (if c.enable then [⟨.input .en, 1, .enableSplit, 1⟩] else []) ++
    (List.range c.lanes.length).flatMap (laneEdges c) ++
    [⟨.join, 1, .output .dout, 1⟩] ++
    (if c.misc then
      [⟨.input .misci, 1, .miscDelay, 1⟩, ⟨.miscDelay, 1, .output .misco, 1⟩]
     else [])

def switchText (enabled : Bool) : String := if enabled then "on" else "off"

def overflowText : Overflow → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .flag => "Flag as error"

/-- Exactly the five behavioral parameters supplied to each vendor accumulator. -/
def accumulatorParameters (c : Config) (l : Lane) : List (String × String) :=
  [("rst", switchText c.reset), ("en", switchText c.enable),
   ("hasbypass", switchText c.reset), ("overflow", overflowText l.overflow),
   ("n_bits", toString l.outputWidth)]

theorem empty_configuration (r : RawConfig) (h : r.nBitsIn.isEmpty = true) :
    resolve r = .ok (emptyConfig r) := by
  simp [resolve, h, pure, Except.pure]

theorem library_default_empty : resolve libraryDefault = .ok (emptyConfig libraryDefault) := by
  rfl

theorem defaults_differ : libraryDefault.nBitsIn ≠ initializerFallback.nBitsIn ∧
    libraryDefault.binPtIn ≠ initializerFallback.binPtIn ∧
    libraryDefault.complex ≠ initializerFallback.complex := by
  decide

theorem library_default_has_no_ports :
    inputPorts (emptyConfig libraryDefault) = [] ∧
    outputPorts (emptyConfig libraryDefault) = [] ∧
    drawingEdges (emptyConfig libraryDefault) = [] := by
  decide

theorem empty_ports (r : RawConfig) :
    inputPorts (emptyConfig r) = [] ∧ outputPorts (emptyConfig r) = [] ∧
    drawingEdges (emptyConfig r) = [] := by
  simp [inputPorts, outputPorts, drawingEdges, emptyConfig]

theorem reset_bypass_parameter (c : Config) (l : Lane) :
    ("hasbypass", switchText c.reset) ∈ accumulatorParameters c l := by
  simp [accumulatorParameters]

theorem requested_enable_compact (c : Config) :
    requestedEnablePort c = if c.enable then some (2 + c.reset.toNat) else none := rfl

theorem enable_only_second (c : Config) (hr : c.reset = false) (he : c.enable = true) :
    requestedEnablePort c = some 2 ∧ compactEnablePort c = some 2 := by
  simp [requestedEnablePort, compactEnablePort, enableDestination, hr, he]

theorem enable_port_agrees (c : Config) : requestedEnablePort c = compactEnablePort c := by
  cases hr : c.reset <;> simp [requestedEnablePort, compactEnablePort, enableDestination, hr]

theorem enable_port_present_of (reset enable : Bool) : enablePortMissing reset enable = false := by
  cases reset <;> cases enable <;> rfl

theorem lane_data_edges (c : Config) (i : Nat) :
    Edge.mk .dataSplit (i + 1) (.accumulator i) 1 ∈ laneEdges c i ∧
    Edge.mk (.accumulator i) 1 .join (i + 1) ∈ laneEdges c i := by
  simp [laneEdges]

theorem lane_reset_edge (c : Config) (i : Nat) (hr : c.reset = true) :
    Edge.mk .resetSplit (controlOwner c i + 1) (.accumulator i) 2 ∈ laneEdges c i := by
  simp [laneEdges, hr]

theorem lane_enable_edge (c : Config) (i : Nat) (he : c.enable = true) :
    Edge.mk .enableSplit (controlOwner c i + 1) (.accumulator i) (if c.reset then 3 else 2) ∈ laneEdges c i := by
  cases hr : c.reset <;> simp [laneEdges, he, enableDestination, hr]

theorem real_control_owner (c : Config) (i : Nat) (hc : c.complex = false) :
    controlOwner c i = i := by simp [controlOwner, hc]

theorem complex_control_owner (c : Config) (i : Nat) (hc : c.complex = true) :
    controlOwner c i = i / 2 := by simp [controlOwner, hc]

theorem overflow_wrap (i : Nat) (prior : Option Overflow) :
    resolveOverflow i 0 prior = .ok .wrap := by simp [resolveOverflow]

theorem overflow_saturate (i : Nat) (prior : Option Overflow) :
    resolveOverflow i 1 prior = .ok .saturate := by simp [resolveOverflow]

theorem overflow_flag (i : Nat) (prior : Option Overflow) :
    resolveOverflow i 2 prior = .ok .flag := by simp [resolveOverflow]

theorem invalid_overflow_rejected (i : Nat) (x : Int) (prior : Overflow)
    (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) :
    resolveOverflow i x (some prior) = .error (.unboundOverflow i x) := by
  simp [resolveOverflow, h0, h1, h2]

theorem invalid_first_overflow_unbound (i : Nat) (x : Int)
    (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) :
    resolveOverflow i x none = .error (.unboundOverflow i x) := by
  simp [resolveOverflow, h0, h1, h2]

theorem row_complex_order :
    verticalDuplicate (.row [3, 5]) = [3, 3, 5, 5] := by decide

theorem complex_vector_order (xs : List Int) :
    verticalDuplicate (.column xs) = xs.flatMap (fun x => [x,x]) ∧
    verticalDuplicate (.row xs) = xs.flatMap (fun x => [x,x]) := ⟨rfl, rfl⟩

theorem matrix_complex_rejected :
    complexExpand .inputWidth 2 ⟨2, 2, [3, 5, 7, 9]⟩ =
      .error (.complexReshape .inputWidth) := by rfl

theorem proper_divisor_output_pattern :
    repeatTo .outputWidth 4 (.row [8, 16]) = .ok (.row [8, 16, 8, 16]) := by rfl

theorem nondivisor_output_rejected :
    repeatTo .outputWidth 3 (.row [8, 16]) = .error (.repetition .outputWidth) := by rfl

theorem zero_output_pair_consistent_but_unrepeatable :
    compatibleLengths [0, 0] = true ∧
    repeatTo .outputWidth 1 IntArray.empty = .error (.repetition .outputWidth) := by constructor <;> rfl

theorem negative_input_width_rejected :
    resolveInput 0 (-1) 0 1 = .error (.inputWidth 0 (-1)) := by rfl

theorem negative_binary_point_supported :
    resolveInput 0 8 (-3) 1 = .ok ⟨8, -3, .signed⟩ := by rfl

theorem boolean_input_supported :
    resolveInput 0 1 0 2 = .ok ⟨1, 0, .boolean⟩ := by rfl

theorem discard_input_child_accepted :
    resolveInput 0 8 0 9 = .ok ⟨8, 0, .discard⟩ := by rfl

theorem configurations_exhaustive (r : RawConfig) :
    (∃ c, resolve r = .ok c ∧ c.lanes = []) ∨
    (∃ c, resolve r = .ok c ∧ c.lanes ≠ []) ∨
    (∃ e, resolve r = .error e) := by
  cases h : resolve r with
  | error e => exact Or.inr (Or.inr ⟨e, rfl⟩)
  | ok c =>
    by_cases he : c.lanes = []
    · exact Or.inl ⟨c, rfl, he⟩
    · exact Or.inr (Or.inl ⟨c, rfl, he⟩)

def configKind (signedInput : Bool) : InputKind :=
  if signedInput then .signed else .unsigned

def configKindCode (signedInput : Bool) : Int := if signedInput then 1 else 0

def configOverflowCode : Overflow → Int
  | .wrap => 0
  | .saturate => 1
  | .flag => 2

abbrev uniformRaw (count : Nat) (inputWidth outputWidth point : Int)
    (signedInput reset enable complex misc : Bool) (overflow : Overflow) : RawConfig :=
  ⟨.row (List.replicate count inputWidth), .scalar point,
    .scalar (configKindCode signedInput), .scalar outputWidth,
    .scalar (configOverflowCode overflow), reset, enable, complex, misc⟩

def uniformConfig (count : Nat) (inputWidth outputWidth point : Int)
    (signedInput reset enable complex misc : Bool) (overflow : Overflow) : Config :=
  ⟨List.replicate (if complex then count * 2 else count)
      ⟨inputWidth.toNat, outputWidth.toNat, point, configKind signedInput, overflow⟩,
    count, reset, enable, complex, misc⟩

theorem config_flatten_singletons (n : Nat) (x : Int) :
    (List.replicate n [x]).flatten = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem config_duplicate_replicate (n : Nat) (x : Int) :
    (List.replicate n x).flatMap (fun a => [a, a]) = List.replicate (n * 2) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatMap_cons, ih]
    rw [Nat.succ_mul]
    simp only [List.replicate_succ]
    rfl

theorem config_row_length (n : Nat) (x : Int) (hn : 0 < n) :
    (IntArray.row (List.replicate n x)).matlabLength = n := by
  simp [IntArray.matlabLength, IntArray.isEmpty, IntArray.row,
    Nat.ne_of_gt hn, Nat.max_eq_right (Nat.succ_le_of_lt hn)]

theorem config_repeat_same (p : Parameter) (n : Nat) (x : Int) (hn : 0 < n) :
    repeatTo p n (.row (List.replicate n x)) = .ok (.row (List.replicate n x)) := by
  unfold repeatTo
  rw [config_row_length n x hn]
  simp [repeatedValues, config_row_length n x hn, Nat.ne_of_gt hn, Nat.div_self hn]
  rfl

theorem config_repeat_scalar (p : Parameter) (n : Nat) (x : Int) :
    repeatTo p n (.scalar x) = .ok (.row (List.replicate n x)) := by
  simp [repeatTo, repeatedValues, IntArray.scalar, IntArray.row, IntArray.matlabLength,
    IntArray.isEmpty, Nat.mod_one]

theorem config_maybe_complex (p : Parameter) (enabled : Bool) (n : Nat) (x : Int) :
    maybeComplex p enabled n (.row (List.replicate n x)) =
      .ok (.row (List.replicate (if enabled then n * 2 else n) x)) := by
  cases enabled <;>
    simp [maybeComplex, complexExpand, IntArray.row, verticalDuplicate,
      config_duplicate_replicate]

theorem config_input_resolves (index : Nat) (width point : Int) (signedInput : Bool)
    (hw : 0 < width) (hp : point ≤ width) :
    resolveInput index width point (configKindCode signedInput) =
      .ok ⟨width.toNat, point, configKind signedInput⟩ := by
  cases signedInput <;>
    simp [resolveInput, configKindCode, configKind, Int.not_le.mpr hw,
      Int.not_lt.mpr hp, bind, pure, Except.bind, Except.pure]

theorem config_inputs_resolve (count index : Nat) (width point : Int)
    (signedInput : Bool) (hw : 0 < width) (hp : point ≤ width)
    (budget : Nat) (hb : count * width.toNat ≤ budget) :
    resolveInputsFrom count index (List.replicate count width)
      (List.replicate count point) (List.replicate count (configKindCode signedInput)) budget =
      .ok (List.replicate count ⟨width.toNat, point, configKind signedInput⟩) := by
  induction count generalizing index budget with
  | zero => rfl
  | succ count ih =>
    rw [Nat.succ_mul] at hb
    have h : ¬ budget < width.toNat := by omega
    simp [resolveInputsFrom, List.replicate_succ, config_input_resolves _ _ _ _ hw hp,
      h, ih (index + 1) (budget - width.toNat) (by omega), bind, pure, Except.bind, Except.pure]

theorem config_overflow_resolves (i : Nat) (o : Overflow) (prior : Option Overflow) :
    resolveOverflow i (configOverflowCode o) prior = .ok o := by
  cases o <;> simp [configOverflowCode, resolveOverflow]

theorem config_lanes_resolve (reset enable : Bool) (count index available : Nat)
    (f : InputFormat) (width : Int) (o : Overflow) (prior : Option Overflow)
    (hw : 0 < width) (ha : index + count ≤ available)
    (henable : enablePortMissing reset enable = false) :
    resolveLanes reset enable available index prior (List.replicate count f)
      (List.replicate count width) (List.replicate count (configOverflowCode o)) =
      .ok (List.replicate count ⟨f.width, width.toNat, f.point, f.kind, o⟩) := by
  induction count generalizing index prior with
  | zero => rfl
  | succ count ih =>
    have hi : ¬available ≤ index := by omega
    have hrest : index + 1 + count ≤ available := by omega
    simp [resolveLanes, List.replicate_succ, config_overflow_resolves,
      Int.not_le.mpr hw, hi, henable, ih (index + 1) (some o) hrest,
      bind, pure, Except.bind, Except.pure]

theorem config_row_rectangular (n : Nat) (x : Int) :
    (IntArray.row (List.replicate n x)).rectangular = true := by
  simp [IntArray.rectangular, IntArray.row]

theorem config_scalar_rectangular (x : Int) : (IntArray.scalar x).rectangular = true := rfl
theorem config_scalar_length (x : Int) : (IntArray.scalar x).matlabLength = 1 := rfl

theorem uniform_preflight (n : Nat) (iw ow bp k : Int) (reset enable complex misc : Bool)
    (o : Overflow) (hi : 0 < iw) (hk : modeCode k = true) :
    preflight ⟨.row (List.replicate (n+1) iw), .scalar bp, .scalar k, .scalar ow,
      .scalar (configOverflowCode o), reset, enable, complex, misc⟩ = .ok () := by
  have ho : modeCode (configOverflowCode o) = true := by cases o <;> rfl
  simp [preflight, vectors, vectorShape, inputLengths, outputLengths, compatibleLengths,
    maximumLength, IntArray.scalar, IntArray.row, IntArray.rectangular, IntArray.matlabLength,
    IntArray.isEmpty, hi, hk, ho, Nat.mod_one]

theorem uniform_expand (n : Nat) (x : Int) (c : Bool) :
    expandPattern c (n+1) (.row (List.replicate (n+1) x)) =
      .row (List.replicate (if c then (n+1)*2 else n+1) x) := by
  cases c <;> simp [expandPattern, repeatedValues, config_row_length _ _ (Nat.succ_pos n),
    verticalDuplicate] <;> simp [IntArray.row, config_duplicate_replicate]

theorem scalar_expand (n : Nat) (x : Int) (c : Bool) :
    expandPattern c n (.scalar x) =
      .row (List.replicate (if c then n*2 else n) x) := by
  cases c <;> simp [expandPattern, repeatedValues,
    IntArray.scalar, IntArray.row, IntArray.matlabLength,
    IntArray.isEmpty, verticalDuplicate, config_duplicate_replicate]

theorem uniform_normalizes (n : Nat) (inputWidth outputWidth point : Int)
    (signedInput reset enable complex misc : Bool) (overflow : Overflow) (hi : 0 < inputWidth) :
    normalizeConfig (uniformRaw (n + 1) inputWidth outputWidth point
      signedInput reset enable complex misc overflow) =
      .ok ⟨n + 1,
        .row (List.replicate (if complex then (n + 1) * 2 else n + 1) inputWidth),
        .row (List.replicate (if complex then (n + 1) * 2 else n + 1) point),
        .row (List.replicate (if complex then (n + 1) * 2 else n + 1)
          (configKindCode signedInput)),
        .row (List.replicate (if complex then (n + 1) * 2 else n + 1) outputWidth),
        .row (List.replicate (if complex then (n + 1) * 2 else n + 1)
          (configOverflowCode overflow))⟩ := by
  have hk : modeCode (configKindCode signedInput) = true := by cases signedInput <;> rfl
  simp [normalizeConfig, uniformRaw, uniform_preflight _ _ _ _ _ _ _ _ _ _ hi hk,
    normalizedRows, inputLengths, config_row_length _ _ (Nat.succ_pos n),
    config_scalar_length, maximumLength, uniform_expand, scalar_expand]

theorem uniform_nonempty (n : Nat) (iw ow bp : Int)
    (si r e c m : Bool) (o : Overflow) :
    (uniformRaw (n + 1) iw ow bp si r e c m o).nBitsIn.isEmpty = false := by
  simp [IntArray.row, IntArray.isEmpty]

/-- All four control combinations under the child Slice range bound. -/
theorem uniform_resolves (n : Nat) (inputWidth outputWidth point : Int)
    (signedInput reset enable complex misc : Bool) (overflow : Overflow)
    (hi : 0 < inputWidth) (ho : 0 < outputWidth) (hp : point ≤ inputWidth)
    (hbudget : (if complex then (n+1)*2 else n+1) * inputWidth.toNat ≤ sliceLimit) :
    resolve (uniformRaw (n + 1) inputWidth outputWidth point
      signedInput reset enable complex misc overflow) =
      .ok (uniformConfig (n + 1) inputWidth outputWidth point
        signedInput reset enable complex misc overflow) := by
  have hn : 0 < n + 1 := by omega
  have hdiscard : configKind signedInput ≠ InputKind.discard := by
    cases signedInput <;> decide
  unfold resolve
  rw [ite_eq_right (by rw [uniform_nonempty]; decide)]
  simp only [
    uniform_normalizes _ _ _ _ _ _ _ _ _ _ hi, bind, pure, Except.bind, Except.pure]
  dsimp only [uniformRaw, resolveInputs, IntArray.row]
  rw [config_inputs_resolve (if complex then (n + 1) * 2 else n + 1) 0
    inputWidth point signedInput hi hp sliceLimit hbudget]
  dsimp only
  have hf : (List.filter (fun f : InputFormat => f.kind != .discard)
      (List.replicate (if complex then (n + 1) * 2 else n + 1)
        ⟨inputWidth.toNat, point, configKind signedInput⟩)).length =
      (if complex then (n + 1) * 2 else n + 1) := by
    simp [hdiscard]
  rw [hf]
  rw [config_lanes_resolve reset enable _ 0 _ _ _ _ _ ho (by omega)
    (enable_port_present_of reset enable)]
  rfl

theorem uniform_physical_lane_count (count : Nat) (iw ow bp : Int)
    (signedInput reset enable complex misc : Bool) (o : Overflow) :
    (uniformConfig count iw ow bp signedInput reset enable complex misc o).lanes.length =
      if complex then count * 2 else count := by
  simp [uniformConfig]

theorem uniform_positive_widths (count : Nat) (iw ow bp : Int)
    (signedInput reset enable complex misc : Bool) (o : Overflow)
    (hi : 0 < iw) (ho : 0 < ow) :
    ∀ l ∈ (uniformConfig count iw ow bp signedInput reset enable complex misc o).lanes,
      0 < l.inputWidth ∧ 0 < l.outputWidth := by
  intro l hl
  have he : l = Lane.mk iw.toNat ow.toNat bp (configKind signedInput) o := by
    simp only [uniformConfig, List.mem_replicate] at hl
    exact hl.2
  subst l
  change 0 < iw.toNat ∧ 0 < ow.toNat
  constructor <;> omega

def InputFormatValid (f : InputFormat) : Prop :=
  0 < f.width ∧ f.point ≤ (f.width : Int) ∧
    (f.kind = .boolean → f.width = 1 ∧ f.point = 0)

def laneInputFormat (l : Lane) : InputFormat := ⟨l.inputWidth, l.binaryPoint, l.kind⟩

theorem resolveInput_success (index : Nat) (width point kind : Int) (f : InputFormat)
    (h : resolveInput index width point kind = .ok f) : InputFormatValid f := by
  by_cases hw : width ≤ 0
  · simp [resolveInput, hw, bind, pure, Except.bind, Except.pure, throw, throwThe] at h
  by_cases hp : width < point
  · simp [resolveInput, hw, hp, bind, pure, Except.bind, Except.pure, throw, throwThe] at h
  by_cases h0 : kind = 0
  · simp [resolveInput, hw, hp, h0, bind, pure, Except.bind, Except.pure] at h
    subst f
    simp [InputFormatValid]
    omega
  by_cases h1 : kind = 1
  · simp [resolveInput, hw, hp, h1, bind, pure, Except.bind, Except.pure] at h
    subst f
    simp [InputFormatValid]
    omega
  by_cases h2 : kind = 2
  · by_cases hw1 : width = 1 <;> by_cases hp0 : point = 0 <;>
      simp_all [resolveInput, InputFormatValid, bind, pure, Except.bind, Except.pure,
        throw, throwThe, MonadExceptOf.throw]
    all_goals first | (subst f; decide) | (split at h <;> contradiction)
  by_cases h9 : kind = 9
  · simp [resolveInput, hw, hp, h9, bind, pure, Except.bind, Except.pure] at h
    subst f
    simp [InputFormatValid]
    omega
  · simp [resolveInput, hw, hp, h0, h1, h2, h9, bind, pure, Except.bind, Except.pure,
      throw, throwThe] at h


theorem resolveInputsFrom_success (count index : Nat) (widths points kinds : List Int)
    (budget : Nat) (inputs : List InputFormat)
    (h : resolveInputsFrom count index widths points kinds budget = .ok inputs) :
    inputs.length = count ∧ (∀ f ∈ inputs, InputFormatValid f) ∧
      (inputs.map InputFormat.width).sum ≤ budget := by
  induction count generalizing index widths points kinds inputs budget with
  | zero =>
    simp [resolveInputsFrom] at h
    subst inputs
    simp
  | succ count ih =>
    simp only [resolveInputsFrom, bind, pure, Except.bind, Except.pure] at h
    split at h
    · contradiction
    rename_i hb
    cases hf : resolveInput index (widths.headD 0) (points.headD 0) (kinds.headD 0) with
    | error e => simp only [hf] at h; contradiction
    | ok f =>
      cases hfs : resolveInputsFrom count (index + 1) widths.tail points.tail kinds.tail
          (budget - (widths.headD 0).toNat) with
      | error e => simp only [hf, hfs] at h; contradiction
      | ok fs =>
        simp only [hf, hfs, Except.ok.injEq] at h
        subst inputs
        have ht := ih _ _ _ _ _ _ hfs
        have hw : f.width = (widths.headD 0).toNat := by
          simp only [resolveInput, bind, pure, Except.bind, Except.pure] at hf
          split at hf <;> try contradiction
          split at hf <;> try contradiction
          repeat' first | split at hf | contradiction | (cases hf; rfl)
        refine ⟨by simp [ht.1], ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact resolveInput_success _ _ _ _ _ hf
          · exact ht.2.1 a ha
        · simp only [List.map_cons, List.sum_cons, hw]
          omega

/-- Every successful accumulator-construction pass preserves all physical lane
formats in their original order. Every requested data port exists, and every
resolved output width is positive. None of these facts is a caller assumption. -/
theorem resolveLanes_success (reset enable : Bool) (available index : Nat)
    (prior : Option Overflow)
    (inputs : List InputFormat) (widths overflows : List Int) (lanes : List Lane)
    (hindex : index ≤ available)
    (h : resolveLanes reset enable available index prior inputs widths overflows = .ok lanes) :
    lanes.map laneInputFormat = inputs ∧ index + lanes.length ≤ available ∧
      ∀ l ∈ lanes, 0 < l.outputWidth := by
  induction inputs generalizing index prior widths overflows lanes with
  | nil =>
    simp [resolveLanes] at h
    subst lanes
    simp [hindex]
  | cons f fs ih =>
    cases widths with
    | nil => simp [resolveLanes] at h
    | cons w ws =>
      cases overflows with
      | nil => simp [resolveLanes] at h
      | cons o os =>
        cases hof : resolveOverflow index o prior with
        | error e => simp [resolveLanes, hof, bind, Except.bind] at h
        | ok overflow =>
          by_cases hw : w ≤ 0
          · simp [resolveLanes, hof, hw, bind, pure, Except.bind, Except.pure] at h
          · by_cases hi : available ≤ index
            · simp [resolveLanes, hof, hw, hi, bind, pure, Except.bind, Except.pure] at h
            · by_cases hen : enablePortMissing reset enable = true
              · simp [resolveLanes, hof, hw, hi, hen, bind, pure, Except.bind, Except.pure] at h
              · cases hrest : resolveLanes reset enable available (index + 1) (some overflow)
                    fs ws os with
                | error e =>
                  simp [resolveLanes, hof, hw, hi, hen, hrest, bind,
                    Except.bind] at h
                | ok rest =>
                  simp [resolveLanes, hof, hw, hi, hen, hrest, bind, pure,
                    Except.bind, Except.pure] at h
                  subst lanes
                  have hn : index + 1 ≤ available := by omega
                  have ht := ih (index + 1) (some overflow) ws os rest hn hrest
                  constructor
                  · simp [laneInputFormat, ht.1]
                  constructor
                  · simp only [List.length_cons]
                    omega
                  · intro l hl
                    simp only [List.mem_cons] at hl
                    rcases hl with rfl | hl
                    · dsimp
                      omega
                    · exact ht.2.2 l hl

theorem resolveLanes_enable_present (reset enable : Bool) (available index : Nat)
    (prior : Option Overflow) (inputs : List InputFormat) (widths overflows : List Int)
    (lanes : List Lane)
    (_h : resolveLanes reset enable available index prior inputs widths overflows = .ok lanes)
    (_hne : lanes ≠ []) : enablePortMissing reset enable = false :=
  enable_port_present_of reset enable

theorem resolveLanes_count (reset enable : Bool) (available index : Nat)
    (prior : Option Overflow)
    (inputs : List InputFormat) (widths overflows : List Int) (lanes : List Lane)
    (hindex : index ≤ available)
    (h : resolveLanes reset enable available index prior inputs widths overflows = .ok lanes) :
    lanes.length = inputs.length := by
  have hm := (resolveLanes_success reset enable available index prior inputs widths overflows
    lanes hindex h).1
  have hl := congrArg List.length hm
  simpa using hl

theorem resolveLanes_positive_widths (reset enable : Bool) (available index : Nat)
    (prior : Option Overflow)
    (inputs : List InputFormat) (widths overflows : List Int) (lanes : List Lane)
    (hinputs : ∀ f ∈ inputs, InputFormatValid f) (hindex : index ≤ available)
    (h : resolveLanes reset enable available index prior inputs widths overflows = .ok lanes) :
    ∀ l ∈ lanes, 0 < l.inputWidth ∧ 0 < l.outputWidth := by
  have hs := resolveLanes_success reset enable available index prior inputs widths overflows
    lanes hindex h
  intro l hl
  have hm : laneInputFormat l ∈ inputs := by
    rw [← hs.1]
    exact List.mem_map_of_mem hl
  exact ⟨(hinputs (laneInputFormat l) hm).1, hs.2.2 l hl⟩

theorem config_filter_count_le (inputs : List InputFormat) :
    (inputs.filter fun f => f.kind != .discard).length ≤ inputs.length := by
  induction inputs with
  | nil => simp
  | cons f fs ih =>
    by_cases hd : f.kind = .discard <;> simp [hd] <;> omega

theorem config_filter_count_lt (inputs : List InputFormat) (f : InputFormat)
    (hm : f ∈ inputs) (hd : f.kind = .discard) :
    (inputs.filter fun x => x.kind != .discard).length < inputs.length := by
  induction inputs generalizing f with
  | nil => cases hm
  | cons a rest ih =>
    by_cases ha : a.kind = .discard
    · have hl := config_filter_count_le rest
      simp [ha]
      omega
    · have hr : f ∈ rest := by
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact False.elim (ha hd)
        · exact hm
      have ht := ih f hr hd
      simpa [ha] using ht

/-- A discard accepted by bus_expand cannot silently become a successful full
parent graph. Earlier overflow/vendor resolution failures are still possible. -/
theorem discarded_format_prevents_success (reset enable : Bool) (inputs : List InputFormat)
    (widths overflows : List Int) (lanes : List Lane) (f : InputFormat)
    (hm : f ∈ inputs) (hd : f.kind = .discard) :
    resolveLanes reset enable (inputs.filter fun a => a.kind != .discard).length
      0 none inputs widths overflows ≠ .ok lanes := by
  intro h
  have hs := resolveLanes_success reset enable _ 0 none inputs widths overflows lanes
    (Nat.zero_le _) h
  have hc := resolveLanes_count reset enable _ 0 none inputs widths overflows lanes
    (Nat.zero_le _) h
  have ht := config_filter_count_lt inputs f hm hd
  omega

/-- Structural invariants are conclusions of successful executable resolution:
the exact physical lane count, all public switches, and positive numeric widths. -/
theorem resolve_success (r : RawConfig) (c : Config) (h : resolve r = .ok c) :
    c.lanes.length = (if c.complex then c.logicalCount * 2 else c.logicalCount) ∧
    c.reset = r.reset ∧ c.enable = r.enable ∧ c.complex = r.complex ∧ c.misc = r.misc ∧
    ∀ l ∈ c.lanes, 0 < l.inputWidth ∧ 0 < l.outputWidth ∧ l.kind ≠ .discard := by
  unfold resolve at h
  dsimp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst c
    simp [emptyConfig]
  · cases hn : normalizeConfig r with
    | error e => simp only [hn, bind, Except.bind] at h; contradiction
    | ok n =>
      cases hi : resolveInputs (if r.complex then n.count * 2 else n.count)
          n.inputWidths n.inputPoints n.inputKinds with
      | error e => simp only [hn, hi, bind, Except.bind] at h; contradiction
      | ok inputs =>
        cases hl : resolveLanes r.reset r.enable
            (inputs.filter fun f => f.kind != .discard).length
            0 none inputs n.outputWidths.values n.overflows.values with
        | error e => simp only [hn, hi, hl, bind, Except.bind] at h; contradiction
        | ok lanes =>
          simp only [hn, hi, hl, bind, pure, Except.bind, Except.pure, Except.ok.injEq] at h
          subst c
          have hinput := resolveInputsFrom_success _ 0 n.inputWidths.values
            n.inputPoints.values n.inputKinds.values sliceLimit inputs (by simpa [resolveInputs] using hi)
          have hcount := resolveLanes_count r.reset r.enable _ 0 none inputs
            n.outputWidths.values n.overflows.values lanes (Nat.zero_le _) hl
          have hshape := resolveLanes_success r.reset r.enable _ 0 none inputs
            n.outputWidths.values n.overflows.values lanes (Nat.zero_le _) hl
          have hwidth := resolveLanes_positive_widths r.reset r.enable _ 0 none inputs
            n.outputWidths.values n.overflows.values lanes hinput.2.1 (Nat.zero_le _) hl
          refine ⟨hcount.trans hinput.1, rfl, rfl, rfl, rfl, ?_⟩
          intro l hm
          refine ⟨(hwidth l hm).1, (hwidth l hm).2, ?_⟩
          intro hd
          have hmember : laneInputFormat l ∈ inputs := by
            rw [← hshape.1]
            exact List.mem_map_of_mem hm
          exact discarded_format_prevents_success r.reset r.enable inputs n.outputWidths.values
            n.overflows.values lanes (laneInputFormat l) hmember hd hl

theorem resolve_enable_port_present (r : RawConfig) (c : Config) (_h : resolve r = .ok c)
    (_hne : c.lanes ≠ []) : requestedEnablePort c = compactEnablePort c :=
  enable_port_agrees c

theorem resolved_control_owner_in_range (r : RawConfig) (c : Config)
    (h : resolve r = .ok c) (i : Nat) (hi : i < c.lanes.length) :
    controlOwner c i < c.logicalCount := by
  have hc := (resolve_success r c h).1
  unfold controlOwner
  split
  · rename_i he
    simp [he] at hc
    omega
  · rename_i he
    simp [he] at hc
    omega

abbrev uniformBooleanRaw (count : Nat) (outputWidth : Int)
    (reset enable complex misc : Bool) (overflow : Overflow) : RawConfig :=
  { uniformRaw count 1 outputWidth 0 false reset enable complex misc overflow with
    typeIn := .scalar 2 }

def uniformBooleanConfig (count : Nat) (outputWidth : Int)
    (reset enable complex misc : Bool) (overflow : Overflow) : Config :=
  ⟨List.replicate (if complex then count * 2 else count)
      ⟨1, outputWidth.toNat, 0, .boolean, overflow⟩,
    count, reset, enable, complex, misc⟩

theorem uniform_boolean_normalizes (n : Nat) (outputWidth : Int)
    (reset enable complex misc : Bool) (overflow : Overflow) :
    normalizeConfig (uniformBooleanRaw (n + 1) outputWidth reset enable complex misc overflow) =
      .ok ⟨n + 1,
        .row (List.replicate (if complex then (n + 1) * 2 else n + 1) 1),
        .row (List.replicate (if complex then (n + 1) * 2 else n + 1) 0),
        .row (List.replicate (if complex then (n + 1) * 2 else n + 1) 2),
        .row (List.replicate (if complex then (n + 1) * 2 else n + 1) outputWidth),
        .row (List.replicate (if complex then (n + 1) * 2 else n + 1)
          (configOverflowCode overflow))⟩ := by
  simp [normalizeConfig, uniformBooleanRaw,
    uniform_preflight _ 1 _ _ 2 _ _ _ _ _ (by decide) (by rfl),
    normalizedRows, inputLengths, config_row_length _ _ (Nat.succ_pos n),
    config_scalar_length, maximumLength, uniform_expand, scalar_expand]

theorem config_boolean_inputs_resolve (count index budget : Nat) (hb : count ≤ budget) :
    resolveInputsFrom count index (List.replicate count 1)
      (List.replicate count 0) (List.replicate count 2) budget =
      .ok (List.replicate count ⟨1, 0, .boolean⟩) := by
  induction count generalizing index budget with
  | zero => rfl
  | succ count ih =>
    have h : ¬ budget < 1 := by omega
    simp [resolveInputsFrom, resolveInput, List.replicate_succ, h, ih (index+1) (budget-1) (by omega),
      bind, pure, Except.bind, Except.pure]

theorem uniform_boolean_nonempty (n : Nat) (ow : Int)
    (r e c m : Bool) (o : Overflow) :
    (uniformBooleanRaw (n + 1) ow r e c m o).nBitsIn.isEmpty = false := by
  simp [IntArray.row, IntArray.isEmpty]

/-- The resolved Boolean-as-unsigned primitive interpretation also has a full
positive-count family for every drawable reset/enable choice. Its vendor
correspondence remains explicitly separate. -/
theorem uniform_boolean_resolves (n : Nat) (outputWidth : Int)
    (reset enable complex misc : Bool) (overflow : Overflow) (ho : 0 < outputWidth)
    (hbudget : (if complex then (n+1)*2 else n+1) ≤ sliceLimit) :
    resolve (uniformBooleanRaw (n + 1) outputWidth reset enable complex misc overflow) =
      .ok (uniformBooleanConfig (n + 1) outputWidth reset enable complex misc overflow) := by
  unfold resolve
  rw [ite_eq_right (by rw [uniform_boolean_nonempty]; decide)]
  simp only [
    uniform_boolean_normalizes, bind, pure, Except.bind, Except.pure]
  dsimp only [uniformBooleanRaw, uniformRaw, resolveInputs, IntArray.row]
  rw [config_boolean_inputs_resolve _ 0 sliceLimit hbudget]
  dsimp only
  have hf : (List.filter (fun f : InputFormat => f.kind != .discard)
      (List.replicate (if complex then (n + 1) * 2 else n + 1)
        ⟨1, 0, .boolean⟩)).length = (if complex then (n + 1) * 2 else n + 1) := by
    simp
  rw [hf]
  rw [config_lanes_resolve reset enable _ 0 _ _ _ _ _ ho (by omega)
    (enable_port_present_of reset enable)]
  rfl

theorem later_overflow_rejected :
    resolve { initializerFallback with nBitsIn := .row [8, 8], overflows := .row [0, 7] } =
      .error (.unboundOverflow 1 7) := by rfl

theorem discard_rejected_before_drawing :
    resolve { initializerFallback with nBitsIn := .row [8, 8], typeIn := .row [9, 0] } =
      .error (.inputType 0 9) := by rfl

theorem full_proper_divisor_witness :
    resolve { initializerFallback with nBitsOut := .row [8, 16] } =
      .ok ⟨[⟨8, 8, 0, .signed, .saturate⟩, ⟨8, 16, 0, .signed, .saturate⟩,
        ⟨8, 8, 0, .signed, .saturate⟩, ⟨8, 16, 0, .signed, .saturate⟩],
        4, true, true, false, true⟩ := by rfl

theorem full_nondivisor_witness :
    resolve { initializerFallback with nBitsIn := .row [8, 8, 8], nBitsOut := .row [8, 16] } =
      .error (.outputDivisor 3 2) := by rfl

theorem full_column_complex_paired :
    resolve { initializerFallback with nBitsIn := .column [8, 16], complex := true } =
      .ok ⟨[⟨8, 16, 0, .signed, .saturate⟩, ⟨8, 16, 0, .signed, .saturate⟩,
        ⟨16, 16, 0, .signed, .saturate⟩, ⟨16, 16, 0, .signed, .saturate⟩],
        2, true, true, true, true⟩ := by rfl

theorem enable_only_resolves :
    resolve { initializerFallback with reset := false } =
      .ok (uniformConfig 4 8 16 0 true false true false true .saturate) := by rfl

theorem discard_precedes_enable :
    resolve { initializerFallback with typeIn := .scalar 9, reset := false } =
      .error (.inputType 0 9) := by rfl

/-- Source loop order: the vendor width precedes the enable-port line. -/
theorem vendor_width_precedes_enable_port_witness :
    resolve { initializerFallback with nBitsOut := .scalar 0, reset := false } =
      .error (.vendorWidth 0 0) := by rfl

theorem input_conflict_precedes_output_witness :
    resolve { initializerFallback with binPtIn := .row [0, 0, 0], nBitsOut := .row [8, 16], overflows := .row [0, 1, 2] } =
      .error .inputListConflict := by rfl

theorem preflight_success_iff (r : RawConfig) :
    preflight r = .ok () ↔
    vectors r = true ∧ (∀ w ∈ r.nBitsIn.values, 0 < w) ∧
    (∀ x ∈ r.typeIn.values, x = 0 ∨ x = 1 ∨ x = 2) ∧
    (∀ x ∈ r.overflows.values, x = 0 ∨ x = 1 ∨ x = 2) ∧
    compatibleLengths (inputLengths r) = true ∧ compatibleLengths (outputLengths r) = true ∧
    maximumLength (outputLengths r) ≠ 0 ∧
    maximumLength (inputLengths r) % maximumLength (outputLengths r) = 0 := by
  have guard (p : Prop) [Decidable p] (e : ConfigError) (rest : Except ConfigError Unit) :
      (if p then Except.error e else rest) = .ok () ↔ ¬p ∧ rest = .ok () := by
    by_cases hp : p <;> simp [hp]
  simp only [preflight, guard, Bool.not_eq_true, Bool.or_eq_true,
    not_or, bne_iff_ne, beq_iff_eq, and_true]
  simp [modeCode, or_assoc]

theorem preflight_error (r : RawConfig) (e : ConfigError) (hn : r.nBitsIn.isEmpty = false)
    (h : preflight r = .error e) : resolve r = .error e := by
  simp [resolve, hn, normalizeConfig, h, bind, Except.bind]

theorem invalid_type_before_draw (r : RawConfig) (hn : r.nBitsIn.isEmpty = false)
    (hv : vectors r = true) (hw : ∀ w ∈ r.nBitsIn.values, 0 < w)
    (x : Int) (hx : x ∈ r.typeIn.values) (hb : modeCode x = false) :
    resolve r = .error (firstBad modeCode r.typeIn.values .inputType) := by
  have bad : r.typeIn.values.all modeCode = false := by
    cases h : r.typeIn.values.all modeCode
    · rfl
    · exact absurd (List.all_eq_true.mp h x hx) (by simp [hb])
  apply preflight_error _ _ hn
  have widths : r.nBitsIn.values.all (fun w => 0 < w) = true := List.all_eq_true.mpr (by simpa using hw)
  simp [preflight, hv, bad, widths]

theorem discard_before_draw (r : RawConfig) (hn : r.nBitsIn.isEmpty = false)
    (hv : vectors r = true) (hw : ∀ w ∈ r.nBitsIn.values, 0 < w)
    (hx : 9 ∈ r.typeIn.values) :
    resolve r = .error (firstBad modeCode r.typeIn.values .inputType) :=
  invalid_type_before_draw r hn hv hw 9 hx rfl

theorem invalid_mode_before_draw (r : RawConfig) (hn : r.nBitsIn.isEmpty = false)
    (hv : vectors r = true) (hw : ∀ w ∈ r.nBitsIn.values, 0 < w)
    (ht : r.typeIn.values.all modeCode = true)
    (x : Int) (hx : x ∈ r.overflows.values) (hb : modeCode x = false) :
    resolve r = .error (firstBad modeCode r.overflows.values .unboundOverflow) := by
  have bad : r.overflows.values.all modeCode = false := by
    cases h : r.overflows.values.all modeCode
    · rfl
    · exact absurd (List.all_eq_true.mp h x hx) (by simp [hb])
  apply preflight_error _ _ hn
  have widths : r.nBitsIn.values.all (fun w => 0 < w) = true := List.all_eq_true.mpr (by simpa using hw)
  simp [preflight, hv, ht, bad, widths]

theorem normalized_descriptors (r : RawConfig) (n : Normalized)
    (h : normalizeConfig r = .ok n) :
    preflight r = .ok () ∧ n.count = maximumLength (inputLengths r) ∧
    [n.inputWidths, n.inputPoints, n.inputKinds, n.outputWidths, n.overflows] =
      [r.nBitsIn, r.binPtIn, r.typeIn, r.nBitsOut, r.overflows].map (fun a =>
        let xs := (List.replicate (n.count / a.matlabLength) a.values).flatten
        IntArray.row (if r.complex then xs.flatMap (fun x => [x, x]) else xs)) := by
  unfold normalizeConfig at h
  split at h
  · contradiction
  rename_i hv
  cases h
  cases hc : r.complex <;> simp [normalizedRows, expandPattern, verticalDuplicate, hc, hv, repeatedValues, IntArray.row]

theorem adjacent_pair (xs : List Int) (i : Nat) :
    (xs.flatMap fun x => [x,x])[2*i]? = xs[i]? ∧
    (xs.flatMap fun x => [x,x])[2*i+1]? = xs[i]? := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simpa [Nat.mul_succ] using ih i

theorem complex_descriptors_paired (r : RawConfig) (n : Normalized)
    (h : normalizeConfig r = .ok n) (hc : r.complex = true) (i : Nat) :
    [n.inputWidths, n.inputPoints, n.inputKinds, n.outputWidths, n.overflows].map
        (fun a => (a.values[2*i]?, a.values[2*i+1]?)) =
    [r.nBitsIn, r.binPtIn, r.typeIn, r.nBitsOut, r.overflows].map (fun a =>
        let x := (List.replicate (n.count / a.matlabLength) a.values).flatten[i]?
        (x,x)) := by
  rw [(normalized_descriptors r n h).2.2, List.map_map]
  apply List.map_congr_left
  intro a _
  simp [IntArray.row, hc, (adjacent_pair _ i).1, (adjacent_pair _ i).2]

theorem column_row_pattern (xs : List Int) (count : Nat) (c : Bool) :
    expandPattern c count (.column xs) = expandPattern c count (.row xs) := by
  simp [expandPattern, repeatedValues, IntArray.matlabLength, IntArray.column, IntArray.row,
    IntArray.isEmpty, Nat.max_comm]

theorem overflow_decoded (i : Nat) (x : Int) (prior : Option Overflow) (o : Overflow) :
    resolveOverflow i x prior = .ok o ↔ configOverflowCode o = x := by
  by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> by_cases h2 : x = 2 <;>
    cases o <;> simp_all [resolveOverflow, configOverflowCode] <;> omega

theorem resolved_passes (r : RawConfig) (c : Config)
    (hs : resolve r = .ok c) (hn : r.nBitsIn.isEmpty = false) :
    ∃ n inputs, normalizeConfig r = .ok n ∧
      resolveInputs (if r.complex then n.count * 2 else n.count)
        n.inputWidths n.inputPoints n.inputKinds = .ok inputs ∧
      resolveLanes r.reset r.enable (inputs.filter fun f => f.kind != .discard).length
        0 none inputs n.outputWidths.values n.overflows.values = .ok c.lanes ∧
      c.logicalCount = n.count := by
  simp only [resolve, hn, Bool.false_eq_true, ↓reduceIte, bind, pure, Except.bind, Except.pure] at hs
  split at hs
  · contradiction
  rename_i n hnorm
  split at hs
  · contradiction
  rename_i inputs hi
  split at hs
  · contradiction
  rename_i lanes hl
  cases hs
  exact ⟨n, inputs, hnorm, hi, hl, rfl⟩

theorem resolved_slice_range (r : RawConfig) (c : Config) (hs : resolve r = .ok c) :
    (c.lanes.map Lane.inputWidth).sum ≤ sliceLimit ∧ c.logicalCount ≤ sliceLimit := by
  cases hn : r.nBitsIn.isEmpty with
  | true =>
    rw [empty_configuration _ hn] at hs
    cases hs
    simp [emptyConfig]
  | false =>
    obtain ⟨n, inputs, _, hi, hl, _⟩ := resolved_passes r c hs hn
    have hm := (resolveLanes_success _ _ _ _ _ _ _ _ _ (Nat.zero_le _) hl).1
    have hd := (resolveInputsFrom_success _ _ _ _ _ _ _ hi).2.2
    rw [← hm, List.map_map] at hd
    change (c.lanes.map Lane.inputWidth).sum ≤ sliceLimit at hd
    have hf := resolve_success _ _ hs
    have positive : ∀ l ∈ c.lanes, 0 < l.inputWidth := fun l h => (hf.2.2.2.2.2 l h).1
    have bound (ls : List Lane) (hp : ∀ l ∈ ls, 0 < l.inputWidth) :
        ls.length ≤ (ls.map Lane.inputWidth).sum := by
      induction ls with
      | nil => simp
      | cons a ls ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := hp a (by simp)
        have := ih (fun l h => hp l (List.mem_cons_of_mem _ h))
        omega
    have hb := bound c.lanes positive
    have hlc := hf.1
    split at hlc <;> constructor <;> omega

theorem input_at (count index : Nat) (ws ps ks : List Int) (budget : Nat)
    (fs : List InputFormat) (h : resolveInputsFrom count index ws ps ks budget = .ok fs)
    (j : Nat) (f : InputFormat) (hj : fs[j]? = some f) :
    resolveInput (index+j) (ws[j]?.getD 0) (ps[j]?.getD 0) (ks[j]?.getD 0) = .ok f := by
  induction count generalizing index ws ps ks budget fs j with
  | zero => simp [resolveInputsFrom] at h; simp [h] at hj
  | succ count ih =>
    simp only [resolveInputsFrom, bind, pure, Except.bind, Except.pure] at h
    split at h
    · contradiction
    split at h
    · contradiction
    rename_i a ha
    split at h
    · contradiction
    rename_i rest hr
    cases h
    cases j with
    | zero =>
      simp at hj
      subst f
      simpa [List.head?_eq_getElem?] using ha
    | succ j =>
      simp at hj
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih _ _ _ _ _ _ hr j hj

theorem output_at (reset enable : Bool) (available index : Nat) (prior : Option Overflow)
    (fs : List InputFormat) (ws os : List Int) (lanes : List Lane)
    (h : resolveLanes reset enable available index prior fs ws os = .ok lanes)
    (j : Nat) (l : Lane) (hj : lanes[j]? = some l) :
    ws[j]? = some (Int.ofNat l.outputWidth) ∧ os[j]? = some (configOverflowCode l.overflow) := by
  induction fs generalizing index prior ws os lanes j with
  | nil => simp [resolveLanes] at h; simp [h] at hj
  | cons f fs ih =>
    cases ws with
    | nil => simp [resolveLanes] at h
    | cons w ws =>
      cases os with
      | nil => simp [resolveLanes] at h
      | cons o os =>
        simp only [resolveLanes, enable_port_present_of, Bool.false_eq_true, ↓reduceIte,
          bind, pure, Except.bind, Except.pure] at h
        split at h
        · contradiction
        rename_i mode hm
        split at h
        · contradiction
        rename_i hw
        split at h
        · contradiction
        split at h
        · contradiction
        rename_i rest hr
        cases h
        cases j with
        | zero =>
          simp at hj
          subst l
          simp [(overflow_decoded _ _ _ _).mp hm, Int.toNat_of_nonneg (by omega : 0 ≤ w)]
        | succ j => exact ih _ _ _ _ _ hr j hj

/-- Every physical lane gets its own five descriptors, including the selected
overflow policy. No equality of widths, signedness or patterns is assumed. -/
theorem resolved_lane_descriptors (r : RawConfig) (c : Config) (hs : resolve r = .ok c)
    (j : Fin c.lanes.length) :
    ∃ n, normalizeConfig r = .ok n ∧
      resolveInput j.val (n.inputWidths.values[j.val]?.getD 0)
        (n.inputPoints.values[j.val]?.getD 0) (n.inputKinds.values[j.val]?.getD 0) =
          .ok (laneInputFormat c.lanes[j]) ∧
      n.outputWidths.values[j.val]? = some (Int.ofNat c.lanes[j].outputWidth) ∧
      n.overflows.values[j.val]? = some (configOverflowCode c.lanes[j].overflow) := by
  cases hn : r.nBitsIn.isEmpty with
  | true =>
    rw [empty_configuration _ hn] at hs
    cases hs
    exact Fin.elim0 j
  | false =>
    obtain ⟨n, inputs, hv, hi, hl, _⟩ := resolved_passes r c hs hn
    have hm := (resolveLanes_success _ _ _ _ _ _ _ _ _ (Nat.zero_le _) hl).1
    have hj : c.lanes[j.val]? = some c.lanes[j] := List.getElem?_eq_getElem j.isLt
    have hb : inputs[j.val]? = some (laneInputFormat c.lanes[j]) := by
      rw [← hm, List.getElem?_map, hj]; rfl
    refine ⟨n, hv, ?_, output_at _ _ _ _ _ _ _ _ _ hl _ _ hj⟩
    simpa using input_at _ _ _ _ _ _ _ hi _ _ hb

/-- Count the original linear entries, before reshaping, repeating or pairing. -/
def sourceCount (r : RawConfig) : Nat :=
  max (max r.nBitsIn.values.length r.binPtIn.values.length) r.typeIn.values.length

def sourcePeriod (r : RawConfig) : Nat :=
  max r.nBitsOut.values.length r.overflows.values.length

def sourcePhysical (r : RawConfig) : Nat :=
  if r.complex then sourceCount r * 2 else sourceCount r

theorem vector_length (a : IntArray) (hv : vectorShape a = true) :
    a.matlabLength = a.values.length := by
  simp [vectorShape, IntArray.rectangular] at hv
  rw [hv.1]
  rcases hv.2 with hr | hc
  · simp [IntArray.matlabLength, IntArray.isEmpty, hr]; split <;> omega
  · simp [IntArray.matlabLength, IntArray.isEmpty, hc]; split <;> omega

theorem source_lengths (r : RawConfig) (hv : vectors r = true) :
    inputLengths r = [r.nBitsIn.values.length, r.binPtIn.values.length, r.typeIn.values.length] ∧
    outputLengths r = [r.nBitsOut.values.length, r.overflows.values.length] ∧
    maximumLength (inputLengths r) = sourceCount r ∧
    maximumLength (outputLengths r) = sourcePeriod r := by
  simp [vectors] at hv
  obtain ⟨hw, hp, ht, ho, hm⟩ := hv
  simp [inputLengths, outputLengths, vector_length _ hw, vector_length _ hp, vector_length _ ht,
    vector_length _ ho, vector_length _ hm, maximumLength, sourceCount, sourcePeriod]

/-- The length guards in source order. Even when several fail, the first
diagnostic is determined by the five original arrays, before any cache hit. -/
theorem source_validation_order (r : RawConfig) (hv : vectors r = true)
    (hw : r.nBitsIn.values.all (fun w => 0 < w) = true)
    (ht : r.typeIn.values.all modeCode = true) (hm : r.overflows.values.all modeCode = true) :
    let fits := fun n k : Nat => n == k || n == 1
    preflight r =
      if !([r.nBitsIn.values.length, r.binPtIn.values.length, r.typeIn.values.length].all
          (fun n => fits n (sourceCount r))) then .error .inputListConflict
      else if !([r.nBitsOut.values.length, r.overflows.values.length].all
          (fun n => fits n (sourcePeriod r))) then .error .outputListConflict
      else if sourcePeriod r == 0 || sourceCount r % sourcePeriod r != 0 then
        .error (.outputDivisor (sourceCount r) (sourcePeriod r))
      else .ok () := by
  obtain ⟨hi, ho, hc, hd⟩ := source_lengths r hv
  simp only [preflight, hv, hw, ht, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    compatibleLengths, hc, hd]
  rw [hi, ho]

theorem source_divisors (r : RawConfig) (h : preflight r = .ok ()) :
    ∀ a ∈ [r.nBitsIn, r.binPtIn, r.typeIn, r.nBitsOut, r.overflows],
      vectorShape a = true ∧ a.values.length ∣ sourceCount r := by
  obtain ⟨hv, _, _, _, hi, ho, _, hd⟩ := (preflight_success_iff r).mp h
  obtain ⟨il, ol, hc, hp⟩ := source_lengths r hv
  simp only [compatibleLengths, hc, hp] at hi ho
  simp only [il, ol, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hi ho
  rw [hc, hp] at hd
  have divides {n k : Nat} (e : n = k ∨ n = 1) : n ∣ k := by
    rcases e with rfl | rfl <;> simp
  intro a ha
  refine ⟨List.all_eq_true.mp hv a ha, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact divides (hi _ (by simp))
  · exact divides (hi _ (by simp))
  · exact divides (hi _ (by simp))
  · exact Nat.dvd_trans (divides (ho _ (by simp))) (Nat.dvd_of_mod_eq_zero hd)
  · exact Nat.dvd_trans (divides (ho _ (by simp))) (Nat.dvd_of_mod_eq_zero hd)

theorem repeated_entries (xs : List Int) (k : Nat) :
    (List.replicate k xs).flatten.length = k * xs.length ∧
    ∀ i < k * xs.length, (List.replicate k xs).flatten[i]? = xs[i % xs.length]? := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih.1, Nat.succ_mul]
    refine ⟨Nat.add_comm _ _, ?_⟩
    intro i hi
    by_cases h : i < xs.length
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
    · have he := Nat.le_of_not_gt h
      rw [List.getElem?_append_right he, ih.2 _ (by omega), ← Nat.mod_eq_sub_mod he]

/-- A real lane selects one linear entry. A complex pair shares its entry.
The modulo is by this parameter's own period, including scalar broadcasts. -/
def sourceEntry (r : RawConfig) (a : IntArray) (i : Nat) : Option Int :=
  a.values[(if r.complex then i / 2 else i) % a.values.length]?

def Populated (r : RawConfig) (a b : IntArray) : Prop :=
  b.values.length = sourcePhysical r ∧ ∀ i < sourcePhysical r,
    ∃ x, b.values[i]? = some x ∧ sourceEntry r a i = some x

theorem expanded_entries (r : RawConfig) (a : IntArray) (hv : vectorShape a = true)
    (hd : a.values.length ∣ sourceCount r) :
    Populated r a (expandPattern r.complex (sourceCount r) a) := by
  let xs := repeatedValues (sourceCount r) a
  have hr : xs.length = sourceCount r ∧
      ∀ i < sourceCount r, xs[i]? = a.values[i % a.values.length]? := by
    dsimp only [xs, repeatedValues]
    rw [vector_length _ hv]
    have h := repeated_entries a.values (sourceCount r / a.values.length)
    rw [Nat.div_mul_cancel hd] at h
    exact h
  have len (ys : List Int) : (ys.flatMap fun x => [x,x]).length = ys.length * 2 := by
    induction ys with
    | nil => rfl
    | cons x ys ih => simp [ih]; omega
  have full : (expandPattern r.complex (sourceCount r) a).values.length = sourcePhysical r := by
    cases hc : r.complex <;>
      simp [expandPattern, IntArray.row, verticalDuplicate, hc, sourcePhysical, len,
        (show (repeatedValues (sourceCount r) a).length = sourceCount r from hr.1)]
  refine ⟨full, ?_⟩
  intro i hi
  have hi' : i < (expandPattern r.complex (sourceCount r) a).values.length := by rwa [full]
  refine ⟨_, List.getElem?_eq_getElem hi', ?_⟩
  rw [← List.getElem?_eq_getElem hi']
  cases hc : r.complex with
  | false =>
    simp only [sourcePhysical, hc, Bool.false_eq_true, ↓reduceIte] at hi
    simp only [sourceEntry, expandPattern, hc, Bool.false_eq_true, ↓reduceIte, IntArray.row]
    exact (hr.2 _ hi).symm
  | true =>
    simp only [sourcePhysical, hc, ↓reduceIte] at hi
    simp only [sourceEntry, expandPattern, hc, ↓reduceIte, IntArray.row, verticalDuplicate]
    rw [← hr.2 (i / 2) (by omega)]
    obtain ⟨he, ho⟩ := adjacent_pair xs (i / 2)
    rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with h | h
    · rw [← h] at he; exact he.symm
    · rw [← h] at ho; exact ho.symm

theorem normalized_source_entries (r : RawConfig) (n : Normalized)
    (h : normalizeConfig r = .ok n) :
    n.count = sourceCount r ∧ Populated r r.nBitsIn n.inputWidths ∧
    Populated r r.binPtIn n.inputPoints ∧ Populated r r.typeIn n.inputKinds ∧
    Populated r r.nBitsOut n.outputWidths ∧ Populated r r.overflows n.overflows := by
  have hp := (normalized_descriptors _ _ h).1
  have hc := (source_lengths _ ((preflight_success_iff r).mp hp).1).2.2.1
  have entries (a : IntArray) (ha : a ∈ [r.nBitsIn, r.binPtIn, r.typeIn, r.nBitsOut, r.overflows]) :=
    expanded_entries r a (source_divisors r hp a ha).1 (source_divisors r hp a ha).2
  simp only [normalizeConfig, hp, Except.ok.injEq] at h
  subst n
  simp only [normalizedRows, hc]
  exact ⟨trivial, entries _ (by simp), entries _ (by simp), entries _ (by simp),
    entries _ (by simp), entries _ (by simp)⟩

/-- A successful nonempty resolution has the full raw count, and all five
source entries exist at every lane. No headD or getD default is used. -/
theorem resolved_source_lanes (r : RawConfig) (c : Config) (hn : r.nBitsIn.isEmpty = false)
    (h : resolve r = .ok c) :
    c.logicalCount = sourceCount r ∧ c.lanes.length = sourcePhysical r ∧
    ∀ j : Fin c.lanes.length, ∃ w p t,
      sourceEntry r r.nBitsIn j.val = some w ∧ sourceEntry r r.binPtIn j.val = some p ∧
      sourceEntry r r.typeIn j.val = some t ∧
      resolveInput j.val w p t = .ok (laneInputFormat c.lanes[j]) ∧
      sourceEntry r r.nBitsOut j.val = some (Int.ofNat c.lanes[j].outputWidth) ∧
      sourceEntry r r.overflows j.val = some (configOverflowCode c.lanes[j].overflow) := by
  obtain ⟨n, _, hv, _, _, hcount⟩ := resolved_passes r c h hn
  have hc := hcount.trans (normalized_source_entries _ _ hv).1
  have hs := resolve_success _ _ h
  have hl := hs.1
  rw [hc, hs.2.2.2.1] at hl
  refine ⟨hc, hl, ?_⟩
  intro j
  have hj : j.val < sourcePhysical r := Nat.lt_of_lt_of_eq j.isLt hl
  obtain ⟨m, hm, hi, ho, hf⟩ := resolved_lane_descriptors r c h j
  obtain ⟨_, hw, hp, ht, hu, hg⟩ := normalized_source_entries _ _ hm
  obtain ⟨w, ew, sw⟩ := hw.2 _ hj
  obtain ⟨p, ep, sp⟩ := hp.2 _ hj
  obtain ⟨t, et, st⟩ := ht.2 _ hj
  obtain ⟨_, eu, su⟩ := hu.2 _ hj
  obtain ⟨_, eg, sg⟩ := hg.2 _ hj
  rw [ew, ep, et] at hi
  exact ⟨w, p, t, sw, sp, st, hi, su.trans (eu.symm.trans ho), sg.trans (eg.symm.trans hf)⟩

theorem heterogeneous_type_column :
    resolve { initializerFallback with
      nBitsIn := .scalar 8, typeIn := .column [0,1],
      complex := true } =
      .ok ⟨[⟨8,16,0,.unsigned,.saturate⟩, ⟨8,16,0,.unsigned,.saturate⟩,
            ⟨8,16,0,.signed,.saturate⟩, ⟨8,16,0,.signed,.saturate⟩],
        2, true, true, true, true⟩ := rfl

theorem lane_controls_independent (r e r' e' : Bool) (available index : Nat)
    (prior : Option Overflow) (fs : List InputFormat) (ws os : List Int) :
    resolveLanes r e available index prior fs ws os =
    resolveLanes r' e' available index prior fs ws os := by
  induction fs generalizing index prior ws os with
  | nil => rfl
  | cons f fs ih =>
    cases ws <;> cases os <;> simp [resolveLanes, enable_port_present_of, ih]

theorem all_control_variants (r : RawConfig) (c : Config) (hs : resolve r = .ok c)
    (reset enable : Bool) :
    resolve { r with reset, enable } = .ok { c with reset, enable } := by
  cases hn : r.nBitsIn.isEmpty with
  | true =>
    rw [empty_configuration _ hn] at hs
    cases hs
    exact empty_configuration _ hn
  | false =>
    obtain ⟨n, inputs, hv, hi, hl, hc⟩ := resolved_passes _ _ hs hn
    have hn' : normalizeConfig { r with reset, enable } = .ok n := hv
    have shape := resolve_success _ _ hs
    have hl' := (lane_controls_independent reset enable r.reset r.enable _ _ _ _ _ _).trans hl
    simp [resolve, hn, hn', hi, hl', hc, shape.2.2.2.1, shape.2.2.2.2.1,
      bind, pure, Except.bind, Except.pure]

theorem public_wires_connected (c : Config) (hn : c.lanes.isEmpty = false) :
    Edge.mk (.input .din) 1 .dataSplit 1 ∈ drawingEdges c ∧
    Edge.mk .join 1 (.output .dout) 1 ∈ drawingEdges c ∧
    (c.reset = true → Edge.mk (.input .rst) 1 .resetSplit 1 ∈ drawingEdges c) ∧
    (c.enable = true → Edge.mk (.input .en) 1 .enableSplit 1 ∈ drawingEdges c) ∧
    (c.misc = true → Edge.mk (.input .misci) 1 .miscDelay 1 ∈ drawingEdges c ∧
      Edge.mk .miscDelay 1 (.output .misco) 1 ∈ drawingEdges c) := by
  simp [drawingEdges, hn]
  all_goals intros; simp_all

theorem accumulated_width_guard :
    resolve { initializerFallback with nBitsIn := .row [9007199254740991, 1] } =
      .ok ⟨[⟨9007199254740991, 16, 0, .signed, .saturate⟩, ⟨1, 16, 0, .signed, .saturate⟩],
        2, true, true, false, true⟩ ∧
    resolve { initializerFallback with nBitsIn := .row [9007199254740992, 1] } =
      .error (.sliceRange 1) := by constructor <;> rfl

/- Evaluated numeric/logical mask arguments in MaskInitialization order. The
five arrays in raw retain class-independent integer values and original shape.
A class tag for each edit is part of equality even when the value is unchanged.
Non-integral and non-finite evaluations are outside this integer profile. -/
inductive MaskClass where
  | double | single | logical
  | int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64
  deriving DecidableEq, Repr

structure MaskClasses where
  widths : MaskClass
  points : MaskClass
  kinds : MaskClass
  outputs : MaskClass
  modes : MaskClass
  deriving DecidableEq, Repr

structure TypedMask where
  raw : RawConfig
  classes : MaskClasses
  deriving DecidableEq, Repr

/-- Round integer magnitudes at the binary64 spacing with ties to even. Only
64-bit integer edits can require rounding at the double conversion. -/
def doubleInteger (x : Int) : Int :=
  if x.natAbs ≤ sliceLimit then x else
    let stepSize := 2 ^ (x.natAbs.log2 - 52)
    let q := x.natAbs / stepSize
    let twice := 2 * (x.natAbs % stepSize)
    let up := twice > stepSize ∨ (twice = stepSize ∧ q % 2 = 1)
    let rounded := (if up then q+1 else q) * stepSize
    if x < 0 then -Int.ofNat rounded else Int.ofNat rounded

def asDouble (kind : MaskClass) (a : IntArray) : IntArray :=
  match kind with
  | .int64 | .uint64 => { a with values := a.values.map doubleInteger }
  | _ => a

/-- type_in is cast only after membership validation. All three legal codes
are exact doubles. Output widths and overflow codes retain their values. -/
def drawingConfig (m : TypedMask) : RawConfig :=
  { m.raw with nBitsIn := asDouble m.classes.widths m.raw.nBitsIn,
               binPtIn := asDouble m.classes.points m.raw.binPtIn }

theorem double_exact (x : Int) (hx : x.natAbs ≤ 2^53) : doubleInteger x = x :=
  ite_eq_left (show x.natAbs ≤ sliceLimit from hx)

theorem double_ties :
    doubleInteger 9007199254740993 = 9007199254740992 ∧
    doubleInteger (-9007199254740995) = -9007199254740996 := by decide

theorem asDouble_exact (t : MaskClass) (a : IntArray)
    (h : ∀ x ∈ a.values, x.natAbs ≤ 2^53) : asDouble t a = a := by
  have hm : a.values.map doubleInteger = a.values :=
    by simpa using (List.map_congr_left (l := a.values) (f := doubleInteger) (g := id) (fun x hx => double_exact x (h x hx)))
  cases t <;> simp [asDouble, hm]

theorem typed_mask_exact (m : TypedMask)
    (hw : ∀ x ∈ m.raw.nBitsIn.values, x.natAbs ≤ 2^53)
    (hp : ∀ x ∈ m.raw.binPtIn.values, x.natAbs ≤ 2^53) :
    drawingConfig m = m.raw := by
  simp [drawingConfig, asDouble_exact _ _ hw, asDouble_exact _ _ hp]

/-- For this fixed set of mask names the ordered nested cell snapshot is a
product. The defaults, including revision, are part of the key. The data
expander's inactive outputNum can be retained by a reused child. -/
inductive DrawingKey where
  | parent (revision : Nat) (defaults : RawConfig) (mask : TypedMask)
  | expand (blockVersion drawVersion : Nat) (equalSize : Bool)
      (numClass : MaskClass) (outputNum widths points kinds : IntArray)
      (showFormat workspace : Bool) (variablePrefix : String) (toModel : Bool)
  | create (defaultCount count : Nat)
  deriving DecidableEq, Repr

def parentKey (m : TypedMask) : DrawingKey := .parent 3 initializerFallback m

def dataKey (n : Normalized) (num : MaskClass × IntArray) : DrawingKey :=
  .expand 1 3 false num.1 num.2 n.inputWidths n.inputPoints n.inputKinds true false "" true

def controlKey (n : Nat) : DrawingKey :=
  .expand 1 3 true .double (.scalar n) (.scalar 1) (.scalar 0) (.scalar 2) true false "" true

def createKey (n : Nat) : DrawingKey := .create 2 n

abbrev Hash27 := DrawingKey → Fin (2^27)

/-- A missing marker covers absence, invalidation, library saves and legacy
records. Parameters are the named, back-populated values, independently of
the ordered snapshot. Missing or extra parameter fields fail exact replay.
drawing tags the resident wiring and may be stale after an interrupted edit. -/
structure Cache where
  version : Option Nat
  marker : Option (Fin (2^27))
  snapshot : Option DrawingKey
  parameters : Option DrawingKey
  drawing : Option DrawingKey
  deriving DecidableEq, Repr

def sameState (hash : Hash27) (s : Cache) (key : DrawingKey) : Bool :=
  s.version == some 3 && s.marker == some (hash key) && s.snapshot == some key

def exactState (hash : Hash27) (s : Cache) (key : DrawingKey) : Bool :=
  sameState hash s key && s.parameters == some key

def invalidate (s : Cache) : Cache := { s with marker := none }

def saved (hash : Hash27) (library : Bool) (key : DrawingKey) : Cache :=
  if library then ⟨none, none, none, some key, some key⟩
  else ⟨some 3, some (hash key), some key, some key, some key⟩

theorem same_state_iff (hash : Hash27) (s : Cache) (k : DrawingKey) :
    sameState hash s k = true ↔ s.version = some 3 ∧
      s.marker = some (hash k) ∧ s.snapshot = some k := by
  simp [sameState, and_assoc]

theorem exact_state_iff (hash : Hash27) (s : Cache) (k : DrawingKey) :
    exactState hash s k = true ↔ s.version = some 3 ∧
      s.marker = some (hash k) ∧ s.snapshot = some k ∧ s.parameters = some k := by
  simp [exactState, same_state_iff, and_assoc]

theorem collision_cannot_hit (hash : Hash27) (s : Cache) (k : DrawingKey)
    (h : s.snapshot ≠ some k) :
    sameState hash s k = false ∧ exactState hash s k = false := by
  simp [sameState, exactState, h]

theorem typed_mask_hit_iff (hash : Hash27) (old new : TypedMask) :
    sameState hash (saved hash false (parentKey old)) (parentKey new) = true ↔
      old.raw = new.raw ∧ old.classes = new.classes := by
  rw [same_state_iff]
  constructor
  · intro h
    have e : old = new := by simpa [saved, parentKey] using h.2.2
    rw [e]; exact ⟨rfl, rfl⟩
  · rintro ⟨hr, hc⟩
    have e : old = new := by cases old; cases new; congr
    rw [e]
    exact ⟨rfl, rfl, rfl⟩

theorem invalidation_preserves_parameters (hash : Hash27) (s : Cache) (k : DrawingKey) :
    (invalidate s).parameters = s.parameters ∧ sameState hash (invalidate s) k = false ∧
      exactState hash (invalidate s) k = false := by
  simp [invalidate, exactState, sameState]

theorem save_and_recheck (hash : Hash27) (library : Bool) (k : DrawingKey) :
    sameState hash (saved hash library k) k = !library ∧
    exactState hash (saved hash library k) k = !library ∧
    (saved hash library k).parameters = some k := by
  cases library <;> simp [saved, exactState, sameState]

inductive Child where
  | data | reset | enable | join
  deriving DecidableEq, Repr

structure Drawings where
  parent : Cache
  child : Child → Option Cache
  inactiveNum : MaskClass × IntArray

/-- bus_create uses same_state. All three bus_expand instances use
same_state_exact after child validation. -/
def childHit (hash : Hash27) (id : Child) (s : Cache) (k : DrawingKey) : Bool :=
  if id == .join then sameState hash s k else exactState hash s k

def refreshChild (hash : Hash27) (library : Bool) (id : Child) (old : Option Cache)
    (k : DrawingKey) : Cache :=
  match old with
  | none => saved hash library k
  | some s => if childHit hash id s k then s else saved hash library k

theorem child_lifecycle (hash : Hash27) (lib : Bool) (id : Child) (s : Cache) (k : DrawingKey) :
    refreshChild hash lib id none k = saved hash lib k ∧
    (childHit hash id s k = true → refreshChild hash lib id (some s) k = s) ∧
    (childHit hash id s k = false →
      refreshChild hash lib id (some s) k = saved hash lib k) ∧
    (s.snapshot ≠ some k → refreshChild hash lib id (some s) k = saved hash lib k) := by
  refine ⟨rfl, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [refreshChild, h]
  · simp [refreshChild, h]
  · have hc := collision_cannot_hit hash s k h
    simp [refreshChild, childHit, hc.1, hc.2]

def retainedNum (d : Drawings) : MaskClass × IntArray :=
  if d.child .data |>.isSome then d.inactiveNum else (.double, .scalar 2)

/-- Successful visits before the vendor loop. A disabled child is only
removed at final clean_blocks, so retain it here. -/
def visitExpanders (hash : Hash27) (lib : Bool) (r : RawConfig) (n : Normalized)
    (d : Drawings) : Child → Option Cache
  | .data => some (refreshChild hash lib .data (d.child .data) (dataKey n (retainedNum d)))
  | .reset => if r.reset then
      some (refreshChild hash lib .reset (d.child .reset) (controlKey n.count)) else d.child .reset
  | .enable => if r.enable then
      some (refreshChild hash lib .enable (d.child .enable) (controlKey n.count)) else d.child .enable
  | .join => d.child .join

def finishChildren (hash : Hash27) (lib : Bool) (r : RawConfig) (n : Normalized)
    (d : Drawings) : Child → Option Cache
  | .data => visitExpanders hash lib r n d .data
  | .reset => if r.reset then visitExpanders hash lib r n d .reset else none
  | .enable => if r.enable then visitExpanders hash lib r n d .enable else none
  | .join => some (refreshChild hash lib .join (d.child .join)
      (createKey (if r.complex then n.count*2 else n.count)))

inductive Outcome where
  | rejected (error : ConfigError)
  | reused
  | interrupted (error : ConfigError)
  | drawn (config : Config)
  deriving DecidableEq, Repr

/-- Mask type and evaluation (including the empty-edit recheck) have
succeeded. A parent hit does not invoke or repair *any* child. A miss
expires the parent before drawing. A vendor width failure occurs after
expansion and before bussify. A child validation error precedes its edits. -/
def runInitializer (hash : Hash27) (lib : Bool) (m : TypedMask) (d : Drawings) :
    Outcome × Drawings :=
  let r := drawingConfig m
  let k := parentKey m
  let check := if r.nBitsIn.isEmpty then Except.ok () else preflight r
  match check with
  | .error e => (.rejected e, d)
  | .ok () =>
    if sameState hash d.parent k then (.reused, d)
    else if r.nBitsIn.isEmpty then
      (.drawn (emptyConfig r), ⟨saved hash lib k, fun _ => none, (.double, .scalar 2)⟩)
    else
      let n := normalizedRows r
      match resolve r with
      | .ok c => (.drawn c, ⟨saved hash lib k, finishChildren hash lib r n d, retainedNum d⟩)
      | .error e =>
        let children := match e with
          | .vendorWidth _ _ => visitExpanders hash lib r n d
          | _ => d.child
        (.interrupted e, ⟨invalidate d.parent, children, retainedNum d⟩)

theorem validation_before_cache (hash : Hash27) (lib : Bool) (m : TypedMask) (d : Drawings)
    (e : ConfigError) (hn : (drawingConfig m).nBitsIn.isEmpty = false)
    (h : preflight (drawingConfig m) = .error e) :
    runInitializer hash lib m d = (.rejected e, d) := by
  simp [runInitializer, hn, h]

/-- Even a matching saved parent cannot hide an invalid output period. -/
theorem invalid_period_before_cache (hash : Hash27) (lib : Bool) (m : TypedMask)
    (d : Drawings) (r : RawConfig) (hr : drawingConfig m = r)
    (hn : r.nBitsIn.isEmpty = false) (hv : vectors r = true)
    (hw : r.nBitsIn.values.all (fun w => 0 < w) = true)
    (ht : r.typeIn.values.all modeCode = true) (hm : r.overflows.values.all modeCode = true)
    (hi : ∀ a ∈ [r.nBitsIn, r.binPtIn, r.typeIn],
      a.values.length = sourceCount r ∨ a.values.length = 1)
    (ho : ∀ a ∈ [r.nBitsOut, r.overflows],
      a.values.length = sourcePeriod r ∨ a.values.length = 1)
    (hd : sourcePeriod r = 0 ∨ sourceCount r % sourcePeriod r ≠ 0) :
    runInitializer hash lib m d = (.rejected (.outputDivisor (sourceCount r) (sourcePeriod r)), d) := by
  apply validation_before_cache _ _ _ _ _ (hr.symm ▸ hn)
  rw [hr, source_validation_order r hv hw ht hm]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hi ho
  have inOK : [r.nBitsIn.values.length, r.binPtIn.values.length, r.typeIn.values.length].all
      (fun n => n == sourceCount r || n == 1) = true := by simpa using hi
  have outOK : [r.nBitsOut.values.length, r.overflows.values.length].all
      (fun n => n == sourcePeriod r || n == 1) = true := by simpa using ho
  simp [inOK, outOK, hd]

theorem parent_hit_iff (hash : Hash27) (lib : Bool) (m : TypedMask) (d : Drawings) :
    (runInitializer hash lib m d).1 = .reused ↔
      ((drawingConfig m).nBitsIn.isEmpty = true ∨ preflight (drawingConfig m) = .ok ()) ∧
      d.parent.version = some 3 ∧ d.parent.marker = some (hash (parentKey m)) ∧
      d.parent.snapshot = some (parentKey m) := by
  rw [← same_state_iff]
  cases hn : (drawingConfig m).nBitsIn.isEmpty <;>
    cases hv : preflight (drawingConfig m) <;> cases hh : sameState hash d.parent (parentKey m) <;>
    simp [runInitializer, hn, hv, hh] <;> split <;> simp

theorem parent_hit_retains_children (hash : Hash27) (lib : Bool) (m : TypedMask)
    (d : Drawings) (h : (runInitializer hash lib m d).1 = .reused) :
    runInitializer hash lib m d = (.reused, d) := by
  obtain ⟨hv, hh⟩ := (parent_hit_iff _ _ _ _).mp h
  have hit := (same_state_iff _ _ _).mpr hh
  rcases hv with he | he <;> simp [runInitializer, he, hit]

theorem empty_redraw (hash : Hash27) (lib : Bool) (m : TypedMask) (d : Drawings)
    (hn : (drawingConfig m).nBitsIn.isEmpty = true)
    (hm : sameState hash d.parent (parentKey m) = false) :
    runInitializer hash lib m d =
      (.drawn (emptyConfig (drawingConfig m)),
        ⟨saved hash lib (parentKey m), fun _ => none, (.double, .scalar 2)⟩) := by
  simp [runInitializer, hn, hm]

theorem redraw_children (hash : Hash27) (lib : Bool) (m : TypedMask) (d : Drawings)
    (c : Config) (hn : (drawingConfig m).nBitsIn.isEmpty = false)
    (hm : sameState hash d.parent (parentKey m) = false)
    (hs : resolve (drawingConfig m) = .ok c) :
    let r := drawingConfig m
    let n := normalizedRows r
    let next := (runInitializer hash lib m d).2
    (runInitializer hash lib m d).1 = .drawn c ∧ next.parent = saved hash lib (parentKey m) ∧
    next.child .data = some (refreshChild hash lib .data (d.child .data) (dataKey n (retainedNum d))) ∧
    next.child .reset = (if r.reset then
      some (refreshChild hash lib .reset (d.child .reset) (controlKey n.count)) else none) ∧
    next.child .enable = (if r.enable then
      some (refreshChild hash lib .enable (d.child .enable) (controlKey n.count)) else none) ∧
    next.child .join = some (refreshChild hash lib .join (d.child .join) (createKey c.lanes.length)) := by
  obtain ⟨n, _, hv, _, _, hc⟩ := resolved_passes _ _ hs hn
  have h := (normalized_descriptors _ _ hv).1
  have shape := resolve_success _ _ hs
  have eqn : n = normalizedRows (drawingConfig m) := by simpa [normalizeConfig, h, eq_comm] using hv
  have count := shape.1
  rw [hc, eqn, shape.2.2.2.1] at count
  simp [runInitializer, hn, h, hm, hs, finishChildren, visitExpanders, count]
  constructor <;> split <;> simp_all

theorem interrupted_redraw (hash : Hash27) (lib : Bool) (m : TypedMask) (d : Drawings)
    (e : ConfigError) (hn : (drawingConfig m).nBitsIn.isEmpty = false)
    (hv : preflight (drawingConfig m) = .ok ())
    (hm : sameState hash d.parent (parentKey m) = false)
    (h : resolve (drawingConfig m) = .error e) (key : DrawingKey) :
    let result := runInitializer hash lib m d
    result.1 = .interrupted e ∧ result.2.parent.parameters = d.parent.parameters ∧
      sameState hash result.2.parent key = false ∧ result.2.child .join = d.child .join := by
  simp [runInitializer, hn, hv, hm, h]
  cases e <;> simp [invalidate, sameState, visitExpanders]


theorem child_hit_policy (hash : Hash27) (id : Child) (s : Cache) (k : DrawingKey) :
    childHit hash id s k = true ↔
      s.version = some 3 ∧ s.marker = some (hash k) ∧ s.snapshot = some k ∧
      (id = .join ∨ s.parameters = some k) := by
  cases id <;> simp [childHit, same_state_iff, exact_state_iff]

theorem class_change_misses (hash : Hash27) (old new : TypedMask)
    (hc : old.classes ≠ new.classes) :
    sameState hash (saved hash false (parentKey old)) (parentKey new) = false := by
  exact Bool.eq_false_iff.mpr (fun h => hc ((typed_mask_hit_iff _ _ _).mp h).2)

theorem data_key_exact (n : Normalized) (num : MaskClass × IntArray) :
    dataKey n num = .expand 1 3 false num.1 num.2 n.inputWidths n.inputPoints
      n.inputKinds true false "" true := rfl

theorem control_key_exact (n : Nat) :
    controlKey n = .expand 1 3 true .double (.scalar n) (.scalar 1) (.scalar 0)
      (.scalar 2) true false "" true := rfl

theorem parent_key_exact (m : TypedMask) :
    parentKey m = .parent 3 initializerFallback m := rfl

theorem create_key_exact (n : Nat) : createKey n = .create 2 n := rfl

/-- A resident data expander preserves even the class of its inactive
outputNum. Only creation supplies the library's double scalar 2. -/
theorem retained_num_exact (d : Drawings) :
    retainedNum d = match d.child .data with
      | some _ => d.inactiveNum
      | none => (.double, .scalar 2) := by
  cases h : d.child .data <;> simp [retainedNum, h]

theorem redraw_child_parameters (hash : Hash27) (lib : Bool) (m : TypedMask) (d : Drawings)
    (c : Config) (hn : (drawingConfig m).nBitsIn.isEmpty = false)
    (hm : sameState hash d.parent (parentKey m) = false)
    (hs : resolve (drawingConfig m) = .ok c) :
    let next := (runInitializer hash lib m d).2
    let num := match d.child .data with
      | some _ => d.inactiveNum
      | none => (MaskClass.double, IntArray.scalar 2)
    next.inactiveNum = num ∧
    next.child .data = some (refreshChild hash lib .data (d.child .data)
      (dataKey (normalizedRows (drawingConfig m)) num)) ∧
    next.child .join = some (refreshChild hash lib .join (d.child .join)
      (.create 2 c.lanes.length)) := by
  obtain ⟨_, _, hv, _⟩ := resolved_passes _ _ hs hn
  have hp := (normalized_descriptors _ _ hv).1
  obtain ⟨_, _, hd, _, _, hj⟩ := redraw_children hash lib m d c hn hm hs
  rw [retained_num_exact] at hd
  rw [create_key_exact] at hj
  refine ⟨?_, hd, hj⟩
  simp only [runInitializer, hn, hm, hp, hs, Bool.false_eq_true, ↓reduceIte, retained_num_exact]

/-- Failure in the child checks precedes all child edits. This includes
Slice budget, binary point and Boolean-format errors at any index. -/
theorem child_validation_failure (hash : Hash27) (lib : Bool) (m : TypedMask) (d : Drawings)
    (e : ConfigError) (hn : (drawingConfig m).nBitsIn.isEmpty = false)
    (hv : preflight (drawingConfig m) = .ok ())
    (hm : sameState hash d.parent (parentKey m) = false)
    (h : resolve (drawingConfig m) = .error e)
    (he : ∀ i w, e ≠ .vendorWidth i w) :
    runInitializer hash lib m d = (.interrupted e, ⟨invalidate d.parent, d.child,
      match d.child .data with
      | some _ => d.inactiveNum
      | none => (.double, .scalar 2)⟩) := by
  cases e <;> simp [runInitializer, hn, hv, hm, h, retained_num_exact]
  exact (he _ _ rfl).elim

/-- The vendor loop follows every enabled expander visit, but precedes
the join and cleanup of disabled controls. State all four outcomes directly. -/
theorem vendor_width_failure (hash : Hash27) (lib : Bool) (m : TypedMask) (d : Drawings)
    (i : Nat) (w : Int) (hn : (drawingConfig m).nBitsIn.isEmpty = false)
    (hv : preflight (drawingConfig m) = .ok ())
    (hm : sameState hash d.parent (parentKey m) = false)
    (h : resolve (drawingConfig m) = .error (.vendorWidth i w)) :
    let r := drawingConfig m
    let n := normalizedRows r
    let num := match d.child .data with
      | some _ => d.inactiveNum
      | none => (MaskClass.double, IntArray.scalar 2)
    let next := (runInitializer hash lib m d).2
    next.parent = invalidate d.parent ∧ next.inactiveNum = num ∧
    next.child .data = some (refreshChild hash lib .data (d.child .data) (dataKey n num)) ∧
    next.child .reset = (if r.reset then
      some (refreshChild hash lib .reset (d.child .reset) (controlKey n.count)) else d.child .reset) ∧
    next.child .enable = (if r.enable then
      some (refreshChild hash lib .enable (d.child .enable) (controlKey n.count)) else d.child .enable) ∧
    next.child .join = d.child .join := by
  simp [runInitializer, hn, hv, hm, h, visitExpanders, retained_num_exact]

end Casper.BusAccumulator
