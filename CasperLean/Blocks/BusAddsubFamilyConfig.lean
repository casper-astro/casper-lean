import Std

/-! Resolved initializer transcription for `casper_library_bus/bus_addsub`.
The exact source pin and source-side boundaries are in bus_addsub-source.json.
All integers remain integers until the corresponding child-format check. -/
namespace Casper.BusAddsubFamily

inductive Orientation | row | column deriving DecidableEq, Repr

/-- Canonical integer vectors after typed shape validation. -/
structure Parameter where
  values : List Int
  orientation : Orientation := .row
  deriving DecidableEq, Repr

def scalar (n : Int) : Parameter := ⟨[n], .row⟩
def row (ns : List Int) : Parameter := ⟨ns, .row⟩

structure Params where
  opmode : Parameter := scalar 0
  nBitsA : Parameter := scalar 0
  binPtA : Parameter := scalar 3
  typeA : Parameter := scalar 1
  nBitsB : Parameter := scalar 4
  binPtB : Parameter := scalar 3
  typeB : Parameter := scalar 1
  nBitsOut : Parameter := scalar 8
  binPtOut : Parameter := scalar 3
  typeOut : Parameter := scalar 1
  quantization : Parameter := scalar 0
  overflow : Parameter := scalar 1
  complex : Bool := true
  misc : Bool := true
  async : Bool := false
  floatingPoint : Bool := false
  /-- Radio selector 2 means custom. All other numeric selectors use single. -/
  floatType : Int := 1
  exponentWidth : Int := 6
  fractionWidth : Int := 19
  implementation : String := "fabric core"
  latency : Int := 1
  pipelineEnabled : Bool := false
  pipelineLatency : Int := 0
  deriving DecidableEq, Repr

def libraryDefaults : Params := {}
/-- The initializer supplies 8 for A. The library instance supplies 0. -/
def initializerFallback : Params := { nBitsA := scalar 8 }

inductive InitError
  | invalidMode (name : String) (lane : Nat)
  | shape
  | customWidth (name : String)
  | totalWidth (side : String) (index : Nat)
  | conflictingLengths | excessOutputs
  | replication (parameter : String)
  | complexReshape (parameter : String)
  | negativePipeline
  | childWidth (side : String) (index : Nat)
  | childBinaryPoint (side : String) (index : Nat)
  | childType (side : String) (index : Nat)
  | childBoolean (side : String) (index : Nat)
  | quantizationIndex (index : Nat)
  | undefinedSwitch (name : String)
  | implementation
  | negativeAddSubLatency
  | outputWidth (index : Nat)
  | outputBinaryPoint (index : Nat)
  | missingChildPort (side : String) (index : Nat)
  | floatingFormat (index : Nat)
  deriving DecidableEq, Repr

structure Field where
  width : Nat
  binaryPoint : Int
  /-- Source 0 unsigned, 1 signed, 2 Boolean. Discard (9) has no output. -/
  arithmeticType : Int
  deriving DecidableEq, Repr

structure Lane where
  aSource : Nat
  bSource : Nat
  a : Field
  b : Field
  out : Field
  subtract : Bool
  nearestAway : Bool
  /-- 0 wrap, 1 saturate, 2 flag as error. -/
  overflowMode : Nat
  deriving DecidableEq, Repr

structure Config where
  aFields : List Field
  bFields : List Field
  lanes : List Lane
  latency : Nat
  pipeline : Nat
  misc : Bool
  async : Bool
  floatingPoint : Bool
  fractionWidth : Nat
  implementation : String
  complex : Bool
  pipelineEnabled : Bool := false
  deriving DecidableEq, Repr

inductive Outcome
  | empty
  | failed (error : InitError)
  | generated (config : Config)
  deriving DecidableEq, Repr

def placeholder (p : Params) : Bool :=
  !p.floatingPoint && (p.nBitsA.values.all (· == 0) || p.nBitsB.values.all (· == 0))

def floatSetup (p : Params) : Params :=
  if !p.floatingPoint then { p with fractionWidth := 24 }
  else
    let e := if p.floatType = 2 then p.exponentWidth else 8
    let f := if p.floatType = 2 then p.fractionWidth else 24
    { p with
      exponentWidth := e, fractionWidth := f,
      nBitsA := row (List.replicate p.nBitsA.values.length (e + f)),
      nBitsB := row (List.replicate p.nBitsB.values.length (e + f)),
      nBitsOut := row (List.replicate (max p.nBitsA.values.length p.nBitsB.values.length) (e + f)),
      binPtA := scalar 0, binPtB := scalar 0, binPtOut := scalar 0,
      typeA := scalar 0, typeB := scalar 0, typeOut := scalar 0,
      quantization := scalar 0, overflow := scalar 0 }

def aLengths (p : Params) : List Nat :=
  [p.nBitsA.values.length, p.binPtA.values.length, p.typeA.values.length]
def bLengths (p : Params) : List Nat :=
  [p.nBitsB.values.length, p.binPtB.values.length, p.typeB.values.length]
def outLengths (p : Params) : List Nat :=
  [p.nBitsOut.values.length, p.binPtOut.values.length, p.typeOut.values.length,
   p.opmode.values.length, p.quantization.values.length, p.overflow.values.length]
def maximum (xs : List Nat) : Nat := xs.foldl max 0
def componentCount (p : Params) : Nat := max (maximum (aLengths p)) (maximum (bLengths p))

/-- The source unique-length check accepts one common size, optionally mixed
with scalar size one. In particular {0,1} is rejected, while all-zero lengths
proceed to the separate repetition-factor error. This equivalent formulation
is executable by kernel reduction without opaque library deduplication. -/
def lengthConflict (p : Params) : Bool :=
  let sizes := aLengths p ++ bLengths p ++ outLengths p
  !(sizes.all fun n => n == 1 || n == maximum sizes)

def CompatibleLengths (p : Params) : Prop :=
  ∀ n ∈ aLengths p ++ bLengths p ++ outLengths p,
    n = 1 ∨ n = maximum (aLengths p ++ bLengths p ++ outLengths p)

theorem length_compatibility (p : Params) :
    lengthConflict p = false ↔ CompatibleLengths p := by
  simp [lengthConflict, CompatibleLengths, or_imp, forall_and]

structure Expanded where
  values : List Int
  rows : Nat
  deriving DecidableEq, Repr

def duplicateRow (xs : List Int) : List Int := xs.flatMap fun x => [x, x]

/-- The preceding reshape makes every descriptor a row before repmat. -/
def expandParameter (name : String) (v : Parameter) (count denominator : Nat)
    (complex : Bool) : Except InitError Expanded := do
  if denominator = 0 ∨ count % denominator ≠ 0 then throw (.replication name)
  let repetitions := count / denominator
  let xs := (List.replicate repetitions v.values).flatten
  if complex then
    if xs.length ≠ count then throw (.complexReshape name)
    pure ⟨duplicateRow xs, 1⟩
  else pure ⟨xs, 1⟩

structure Normalized where
  aWidths : Expanded
  aPoints : Expanded
  aTypes : Expanded
  bWidths : Expanded
  bPoints : Expanded
  bTypes : Expanded
  outWidths : Expanded
  outPoints : Expanded
  outTypes : Expanded
  operations : Expanded
  quantizations : Expanded
  overflows : Expanded
  aCount : Nat
  bCount : Nat
  count : Nat
  deriving DecidableEq, Repr

def normalize (p : Params) : Except InitError Normalized := do
  let ca := maximum (aLengths p)
  let cb := maximum (bLengths p)
  let c := max ca cb
  let ex (name : String) (v : Parameter) (n : Nat) :=
    expandParameter name v n v.values.length p.complex
  let aw ← ex "n_bits_a" p.nBitsA ca
  let ap ← ex "bin_pt_a" p.binPtA ca
  let aty ← ex "type_a" p.typeA ca
  let bw ← ex "n_bits_b" p.nBitsB cb
  let bp ← ex "bin_pt_b" p.binPtB cb
  let bt ← ex "type_b" p.typeB cb
  let ow ← ex "n_bits_out" p.nBitsOut c
  let op ← ex "bin_pt_out" p.binPtOut c
  let ot ← ex "type_out" p.typeOut c
  let ov ← ex "overflow" p.overflow c
  let modes ← ex "opmode" p.opmode c
  let q ← ex "quantization" p.quantization c
  pure ⟨aw, ap, aty, bw, bp, bt, ow, op, ot, modes, q, ov,
    if p.complex then 2 * ca else ca, if p.complex then 2 * cb else cb,
    if p.complex then 2 * c else c⟩

def childFieldsAux (side : String) : Nat → List Int → List Int → List Int →
    Except InitError (List Field)
  | _, [], _, _ => .ok []
  | i, w :: ws, ps, ts => do
    let bp := ps.headD 0
    let ty := ts.headD 0
    if w ≤ 0 then throw (.childWidth side i)
    if w < bp then throw (.childBinaryPoint side i)
    if ty ≠ 0 ∧ ty ≠ 1 ∧ ty ≠ 2 ∧ ty ≠ 9 then throw (.childType side i)
    if ty = 2 ∧ (w ≠ 1 ∨ bp ≠ 0) then throw (.childBoolean side i)
    let rest ← childFieldsAux side (i + 1) ws ps.tail ts.tail
    if ty = 9 then pure rest else pure (⟨w.toNat, bp, ty⟩ :: rest)

/-- Single-pass lane validator matching bus_expand_init.m:94-119:
width, running uint64 offset, binary point, arithmetic type, and Boolean format. -/
def checkOffsets (side : String) : Nat → Nat → List Int → List Int → List Int → Option InitError
  | _, _, [], _, _ => none
  | i, total, w :: ws, ps, ts =>
    let bp := ps.headD 0
    let ty := ts.headD 0
    if w ≤ 0 then some (.childWidth side i)
    else if total + w.toNat > 2^53 then some (.totalWidth side i)
    else if w < bp then some (.childBinaryPoint side i)
    else if ty ≠ 0 ∧ ty ≠ 1 ∧ ty ≠ 2 ∧ ty ≠ 9 then some (.childType side i)
    else if ty = 2 ∧ (w ≠ 1 ∨ bp ≠ 0) then some (.childBoolean side i)
    else checkOffsets side (i+1) (total + w.toNat) ws ps.tail ts.tail

def childFields (side : String) (w bp ty : Expanded) : Except InitError (List Field) :=
  match checkOffsets side 0 0 w.values bp.values ty.values with
  | some e => .error e
  | none => childFieldsAux side 0 w.values bp.values ty.values

structure SwitchState where
  signed : Option Bool := none
  nearestAway : Option Bool := none
  overflow : Option Nat := none
  subtract : Option Bool := none
  deriving DecidableEq, Repr

/-- Validation rules out falling through a switch. Fail closed on direct calls too. -/
def selectSwitches (_previous : SwitchState) (ty q ov op : Int) : SwitchState :=
  ⟨if ty = 0 then some false else if ty = 1 then some true else none,
   if q = 0 then some false else if q = 1 then some true else none,
   if ov = 0 then some 0 else if ov = 1 then some 1 else if ov = 2 then some 2 else none,
   if op = 0 then some false else if op = 1 then some true else none⟩

def makeLanes (p : Params) (n : Normalized) (a b : List Field) :
    Nat → Nat → SwitchState → Except InitError (List Lane)
  | 0, _, _ => .ok []
  | remaining + 1, i, previous => do
    let some q := n.quantizations.values[i]? | throw (.quantizationIndex i)
    let sw := selectSwitches previous (n.outTypes.values.getD i 0) q
      (n.overflows.values.getD i 0) (n.operations.values.getD i 0)
    -- `symbol` is evaluated in the clog string before arith_type/quant/of.
    let some sub := sw.subtract | throw (.undefinedSwitch "symbol")
    let some signed := sw.signed | throw (.undefinedSwitch "arith_type")
    let some nearest := sw.nearestAway | throw (.undefinedSwitch "quant")
    let some overflow := sw.overflow | throw (.undefinedSwitch "of")
    if p.implementation ≠ "behavioral HDL" ∧ p.implementation ≠ "fabric core" ∧
        p.implementation ≠ "DSP48 core" then throw .implementation
    if p.latency < 0 then throw .negativeAddSubLatency
    let w := n.outWidths.values.getD i 0
    let bp := n.outPoints.values.getD i 0
    if !p.floatingPoint && w ≤ 0 then throw (.outputWidth i)
    if !p.floatingPoint && w < bp then throw (.outputBinaryPoint i)
    let ai := i % n.aCount
    let bi := i % n.bCount
    let some av := a[ai]? | throw (.missingChildPort "a" ai)
    let some bv := b[bi]? | throw (.missingChildPort "b" bi)
    if p.floatingPoint && (p.fractionWidth < 2 || av.width != bv.width ||
        av.width < p.fractionWidth.toNat + 2) then throw (.floatingFormat i)
    let out : Field := if p.floatingPoint then ⟨av.width, 0, 0⟩
      else ⟨w.toNat, bp, if signed then 1 else 0⟩
    let tail ← makeLanes p n a b remaining (i + 1) sw
    pure (⟨ai, bi, av, bv, out, sub, nearest, overflow⟩ :: tail)

def generate (p : Params) (n : Normalized) : Except InitError Config := do
  if p.pipelineEnabled && p.pipelineLatency < 0 then throw .negativePipeline
  let a ← childFields "a" n.aWidths n.aPoints n.aTypes
  let b ← childFields "b" n.bWidths n.bPoints n.bTypes
  let lanes ← makeLanes p n a b n.count 0 {}
  pure ⟨a, b, lanes, p.latency.toNat,
    if p.pipelineEnabled then p.pipelineLatency.toNat else 0,
    p.misc, p.async, p.floatingPoint, p.fractionWidth.toNat, p.implementation, p.complex,
    p.pipelineEnabled⟩

/-- MATLAB reports the first invalid lane using one-based indexing. -/
def modeError (name : String) (limit : Int) (v : Parameter) : Option InitError :=
  (v.values.findIdx? (fun x => decide (x < 0 ∨ x > limit))).map fun i => .invalidMode name (i+1)

def selectorError (p : Params) : Option InitError :=
  modeError "type_a" 2 p.typeA <|> modeError "type_b" 2 p.typeB <|>
  modeError "type_out" 1 p.typeOut <|> modeError "opmode" 1 p.opmode <|>
  modeError "overflow" 2 p.overflow <|> modeError "quantization" 1 p.quantization

def setupError (p : Params) : Option InitError :=
  if p.pipelineEnabled && p.pipelineLatency < 0 then some .negativePipeline
  else if p.floatingPoint && p.floatType == 2 then
    if p.exponentWidth ≤ 0 then some (.customWidth "exp_width")
    else if p.fractionWidth ≤ 0 then some (.customWidth "frac_width")
    else none
  else none

/-- Everything through the two same_state sites. Child checks belong to draw.
MATLAB `isvector` accepts 1×0 and 0×1 empty vectors, so selector validation runs
before `lengthConflict` rejects `{0, k}`. -/
def prepare (raw : Params) : Except InitError (Option Normalized) :=
  let p := floatSetup raw
  match setupError raw with
  | some e => .error e
  | none =>
    if placeholder p then .ok none
    else if p.latency < 0 then .error .negativeAddSubLatency
    else match selectorError p with
    | some e => .error e
    | none =>
      if lengthConflict p then .error .conflictingLengths
      else if maximum (outLengths p) > componentCount p then .error .excessOutputs
      else (normalize p).map some

def draw (p : Params) : Option Normalized → Outcome
  | none => .empty
  | some n => match generate (floatSetup p) n with
    | .error e => .failed e
    | .ok c => .generated c

def resolveConfig (raw : Params) : Outcome :=
  match prepare raw with
  | .error e => .failed e
  | .ok n => draw raw n

theorem configuration_partition (p : Params) :
    resolveConfig p = .empty ∨ (∃ e, resolveConfig p = .failed e) ∨
      (∃ c, resolveConfig p = .generated c) := by
  cases resolveConfig p <;> simp

theorem zero_priority (p : Params) (hs : setupError p = none)
    (h : placeholder (floatSetup p) = true) : resolveConfig p = .empty := by
  simp [resolveConfig, prepare, hs, h, draw]

theorem selector_rejection (raw : Params) (e : InitError)
    (hs : setupError raw = none) (hz : placeholder (floatSetup raw) = false)
    (hl : 0 ≤ (floatSetup raw).latency)
    (he : selectorError (floatSetup raw) = some e) : resolveConfig raw = .failed e := by
  simp only [resolveConfig, prepare, hs, hz, he, Int.not_lt.mpr hl, Bool.false_eq_true,
    ↓reduceIte]

theorem library_default_empty : resolveConfig libraryDefaults = .empty := by rfl

theorem pipeline_before_placeholder :
    resolveConfig { pipelineEnabled := true, pipelineLatency := -1 } = .failed .negativePipeline := rfl

theorem row_complex_order :
    expandParameter "x" (row [1, 2]) 2 2 true = .ok ⟨[1, 1, 2, 2], 1⟩ := rfl

theorem column_interleaving (xs : List Int) (n d : Nat) (name : String) (complex : Bool) :
    expandParameter name ⟨xs, .column⟩ n d complex =
      expandParameter name (row xs) n d complex := rfl

theorem all_empty_replication_failure :
    expandParameter "n_bits_a" (row []) 0 0 false =
      .error (.replication "n_bits_a") := rfl

/-! Exact production equations for the resolved model. -/
theorem libraryDefaults_exact :
    libraryDefaults = (⟨scalar 0, scalar 0, scalar 3, scalar 1, scalar 4, scalar 3, scalar 1,
      scalar 8, scalar 3, scalar 1, scalar 0, scalar 1, true, true, false, false,
      1, 6, 19, "fabric core", 1, false, 0⟩ : Params) := rfl

theorem initializerFallback_exact :
    initializerFallback = (
      { nBitsA := scalar 8 }) := rfl

theorem placeholder_exact (p : Params) :
    placeholder p = (
      !p.floatingPoint && (p.nBitsA.values.all (· == 0) || p.nBitsB.values.all (· == 0))) := rfl

theorem floatSetup_exact (p : Params) :
    floatSetup p = (
      if !p.floatingPoint then { p with fractionWidth := 24 }
      else
        let e := if p.floatType = 2 then p.exponentWidth else 8
        let f := if p.floatType = 2 then p.fractionWidth else 24
        { p with
          exponentWidth := e, fractionWidth := f,
          nBitsA := row (List.replicate p.nBitsA.values.length (e + f)),
          nBitsB := row (List.replicate p.nBitsB.values.length (e + f)),
          nBitsOut := row (List.replicate (max p.nBitsA.values.length p.nBitsB.values.length) (e + f)),
          binPtA := scalar 0, binPtB := scalar 0, binPtOut := scalar 0,
          typeA := scalar 0, typeB := scalar 0, typeOut := scalar 0,
          quantization := scalar 0, overflow := scalar 0 }) := rfl

theorem aLengths_exact (p : Params) :
    aLengths p = (
      [p.nBitsA.values.length, p.binPtA.values.length, p.typeA.values.length]) := rfl

theorem bLengths_exact (p : Params) :
    bLengths p = (
      [p.nBitsB.values.length, p.binPtB.values.length, p.typeB.values.length]) := rfl

theorem outLengths_exact (p : Params) :
    outLengths p = (
      [p.nBitsOut.values.length, p.binPtOut.values.length, p.typeOut.values.length,
       p.opmode.values.length, p.quantization.values.length, p.overflow.values.length]) := rfl

theorem lengthConflict_exact (p : Params) :
    lengthConflict p = (
      let sizes := aLengths p ++ bLengths p ++ outLengths p
      !(sizes.all fun n => n == 1 || n == maximum sizes)) := rfl

theorem duplicateRow_exact (xs : List Int) :
    duplicateRow xs = (
      xs.flatMap fun x => [x, x]) := rfl

theorem expandParameter_exact (name : String) (v : Parameter) (count denominator : Nat)
    (complex : Bool) :
    expandParameter name v count denominator complex = (
      do
      if denominator = 0 ∨ count % denominator ≠ 0 then throw (.replication name)
      let repetitions := count / denominator
      let xs := (List.replicate repetitions v.values).flatten
      if complex then
        if xs.length ≠ count then throw (.complexReshape name)
        pure ⟨duplicateRow xs, 1⟩
      else pure ⟨xs, 1⟩) := rfl

theorem normalize_exact (p : Params) :
    normalize p = (
      do
      let ca := maximum (aLengths p)
      let cb := maximum (bLengths p)
      let c := max ca cb
      let ex (name : String) (v : Parameter) (n : Nat) :=
        expandParameter name v n v.values.length p.complex
      let aw ← ex "n_bits_a" p.nBitsA ca
      let ap ← ex "bin_pt_a" p.binPtA ca
      let aty ← ex "type_a" p.typeA ca
      let bw ← ex "n_bits_b" p.nBitsB cb
      let bp ← ex "bin_pt_b" p.binPtB cb
      let bt ← ex "type_b" p.typeB cb
      let ow ← ex "n_bits_out" p.nBitsOut c
      let op ← ex "bin_pt_out" p.binPtOut c
      let ot ← ex "type_out" p.typeOut c
      let ov ← ex "overflow" p.overflow c
      let modes ← ex "opmode" p.opmode c
      let q ← ex "quantization" p.quantization c
      pure ⟨aw, ap, aty, bw, bp, bt, ow, op, ot, modes, q, ov,
        if p.complex then 2 * ca else ca, if p.complex then 2 * cb else cb,
        if p.complex then 2 * c else c⟩) := rfl

theorem selectSwitches_exact (_previous : SwitchState) (ty q ov op : Int) :
    selectSwitches _previous ty q ov op = (
      ⟨if ty = 0 then some false else if ty = 1 then some true else none,
       if q = 0 then some false else if q = 1 then some true else none,
       if ov = 0 then some 0 else if ov = 1 then some 1 else if ov = 2 then some 2 else none,
       if op = 0 then some false else if op = 1 then some true else none⟩) := rfl

theorem modeError_exact (name : String) (limit : Int) (v : Parameter) :
    modeError name limit v = (
      (v.values.findIdx? (fun x => decide (x < 0 ∨ x > limit))).map fun i => .invalidMode name (i+1)) := rfl

theorem selectorError_exact (p : Params) :
    selectorError p = (
      modeError "type_a" 2 p.typeA <|> modeError "type_b" 2 p.typeB <|>
      modeError "type_out" 1 p.typeOut <|> modeError "opmode" 1 p.opmode <|>
      modeError "overflow" 2 p.overflow <|> modeError "quantization" 1 p.quantization) := rfl

theorem setupError_exact (p : Params) :
    setupError p = (
      if p.pipelineEnabled && p.pipelineLatency < 0 then some .negativePipeline
      else if p.floatingPoint && p.floatType == 2 then
        if p.exponentWidth ≤ 0 then some (.customWidth "exp_width")
        else if p.fractionWidth ≤ 0 then some (.customWidth "frac_width")
        else none
      else none) := rfl

theorem prepare_exact (raw : Params) :
    prepare raw = (
      let p := floatSetup raw
      match setupError raw with
      | some e => .error e
      | none =>
        if placeholder p then .ok none
        else if p.latency < 0 then .error .negativeAddSubLatency
        else match selectorError p with
        | some e => .error e
        | none =>
          if lengthConflict p then .error .conflictingLengths
          else if maximum (outLengths p) > componentCount p then .error .excessOutputs
          else (normalize p).map some) := rfl

theorem resolveConfig_exact (raw : Params) :
    resolveConfig raw = (
      match prepare raw with
      | .error e => .failed e
      | .ok n => draw raw n) := rfl


theorem scalar_exact (n : Int) :
    scalar n = (
      ⟨[n], .row⟩) := rfl

theorem row_exact (ns : List Int) :
    row ns = (
      ⟨ns, .row⟩) := rfl

theorem componentCount_exact (p : Params) :
    componentCount p = (
      max (maximum (aLengths p)) (maximum (bLengths p))) := rfl

theorem childFields_exact (side : String) (w bp ty : Expanded) :
    childFields side w bp ty = (
      match checkOffsets side 0 0 w.values bp.values ty.values with
      | some e => .error e
      | none => childFieldsAux side 0 w.values bp.values ty.values) := rfl

theorem generate_exact (p : Params) (n : Normalized) :
    generate p n = (
      do
      if p.pipelineEnabled && p.pipelineLatency < 0 then throw .negativePipeline
      let a ← childFields "a" n.aWidths n.aPoints n.aTypes
      let b ← childFields "b" n.bWidths n.bPoints n.bTypes
      let lanes ← makeLanes p n a b n.count 0 {}
      pure ⟨a, b, lanes, p.latency.toNat,
        if p.pipelineEnabled then p.pipelineLatency.toNat else 0,
        p.misc, p.async, p.floatingPoint, p.fractionWidth.toNat, p.implementation, p.complex,
        p.pipelineEnabled⟩) := rfl

theorem childFieldsAux_base (side : String) (i : Nat) (ps ts : List Int)  :
    childFieldsAux side i [] ps ts = (
      .ok []) := by rw [childFieldsAux]

theorem childFieldsAux_step (side : String) (i : Nat) (ps ts : List Int) (w : Int) (ws : List Int) :
    childFieldsAux side i (w :: ws) ps ts = (
      do
      let bp := ps.headD 0
      let ty := ts.headD 0
      if w ≤ 0 then throw (.childWidth side i)
      if w < bp then throw (.childBinaryPoint side i)
      if ty ≠ 0 ∧ ty ≠ 1 ∧ ty ≠ 2 ∧ ty ≠ 9 then throw (.childType side i)
      if ty = 2 ∧ (w ≠ 1 ∨ bp ≠ 0) then throw (.childBoolean side i)
      let rest ← childFieldsAux side (i + 1) ws ps.tail ts.tail
      if ty = 9 then pure rest else pure (⟨w.toNat, bp, ty⟩ :: rest)) := by rw [childFieldsAux]

theorem checkOffsets_base (side : String) (i total : Nat) (ps ts : List Int)  :
    checkOffsets side i total [] ps ts = (
      none) := by rw [checkOffsets]

theorem checkOffsets_step (side : String) (i total : Nat) (ps ts : List Int) (w : Int) (ws : List Int) :
    checkOffsets side i total (w :: ws) ps ts = (
      let bp := ps.headD 0
      let ty := ts.headD 0
      if w ≤ 0 then some (.childWidth side i)
      else if total + w.toNat > 2^53 then some (.totalWidth side i)
      else if w < bp then some (.childBinaryPoint side i)
      else if ty ≠ 0 ∧ ty ≠ 1 ∧ ty ≠ 2 ∧ ty ≠ 9 then some (.childType side i)
      else if ty = 2 ∧ (w ≠ 1 ∨ bp ≠ 0) then some (.childBoolean side i)
      else checkOffsets side (i+1) (total + w.toNat) ws ps.tail ts.tail) := by rw [checkOffsets]

theorem makeLanes_base (p : Params) (n : Normalized) (a b : List Field) (i : Nat) (previous : SwitchState)  :
    makeLanes p n a b 0 i previous = (
      .ok []) := by rw [makeLanes]

theorem makeLanes_step (p : Params) (n : Normalized) (a b : List Field) (i : Nat) (previous : SwitchState) (remaining : Nat) :
    makeLanes p n a b (remaining+1) i previous = (
      do
      let some q := n.quantizations.values[i]? | throw (.quantizationIndex i)
      let sw := selectSwitches previous (n.outTypes.values.getD i 0) q
        (n.overflows.values.getD i 0) (n.operations.values.getD i 0)
      -- `symbol` is evaluated in the clog string before arith_type/quant/of.
      let some sub := sw.subtract | throw (.undefinedSwitch "symbol")
      let some signed := sw.signed | throw (.undefinedSwitch "arith_type")
      let some nearest := sw.nearestAway | throw (.undefinedSwitch "quant")
      let some overflow := sw.overflow | throw (.undefinedSwitch "of")
      if p.implementation ≠ "behavioral HDL" ∧ p.implementation ≠ "fabric core" ∧
          p.implementation ≠ "DSP48 core" then throw .implementation
      if p.latency < 0 then throw .negativeAddSubLatency
      let w := n.outWidths.values.getD i 0
      let bp := n.outPoints.values.getD i 0
      if !p.floatingPoint && w ≤ 0 then throw (.outputWidth i)
      if !p.floatingPoint && w < bp then throw (.outputBinaryPoint i)
      let ai := i % n.aCount
      let bi := i % n.bCount
      let some av := a[ai]? | throw (.missingChildPort "a" ai)
      let some bv := b[bi]? | throw (.missingChildPort "b" bi)
      if p.floatingPoint && (p.fractionWidth < 2 || av.width != bv.width ||
          av.width < p.fractionWidth.toNat + 2) then throw (.floatingFormat i)
      let out : Field := if p.floatingPoint then ⟨av.width, 0, 0⟩
        else ⟨w.toNat, bp, if signed then 1 else 0⟩
      let tail ← makeLanes p n a b remaining (i + 1) sw
      pure (⟨ai, bi, av, bv, out, sub, nearest, overflow⟩ :: tail)) := by rw [makeLanes]

end Casper.BusAddsubFamily
