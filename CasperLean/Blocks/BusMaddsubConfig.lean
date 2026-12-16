import CasperLean.Blocks.BusMultFamilySemantics

/-! The exact `casper_library_bus/bus_maddsub` resolved initializer.  MATLAB
arrays retain dimensions, column-major cells, and signed integer parameters.
Fresh construction, expression evaluation and vendor primitive admissibility
are distinguished from the executable circuit returned by `resolve`. -/
namespace Casper.BusMaddsub

abbrev Matrix := Casper.BusMultFamily.Matrix
abbrev Triplet := Casper.BusMultFamily.Triplet
abbrev Field := Casper.BusMultFamily.Field
abbrev Quant := Casper.CmultFamily.Quant
abbrev Overflow := Casper.CmultFamily.Overflow
abbrev Issue := Casper.BusMultFamily.Issue

@[simp] theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl
@[simp] theorem except_bind_error {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = .error e := rfl
@[simp] theorem except_map_ok {ε α β : Type} (a : α) (f : α → β) :
    f <$> (Except.ok a : Except ε α) = .ok (f a) := rfl
@[simp] theorem except_map_error {ε α β : Type} (e : ε) (f : α → β) :
    f <$> (Except.error e : Except ε α) = .error e := rfl
@[simp] theorem except_pure {ε α : Type} (a : α) :
    (pure a : Except ε α) = .ok a := rfl
@[simp] theorem except_throw {ε α : Type} (e : ε) :
    (throw e : Except ε α) = .error e := rfl

structure Params where
  nBitsA : Matrix
  binPtA : Matrix
  typeA : Matrix
  cmplxA : Bool
  nBitsB : Matrix
  binPtB : Matrix
  typeB : Matrix
  multLatency : Int
  multiplierImplementation : String
  replicateAB : Bool
  operation : String
  nBitsC : Matrix
  binPtC : Matrix
  typeC : Matrix
  addImplementation : String
  addLatency : Int
  asyncAdd : Bool
  alignC : Bool
  replicateC : Bool
  nBitsOut : Matrix
  binPtOut : Matrix
  typeOut : Matrix
  quantization : Matrix
  overflow : Matrix
  maxFanout : Int
  fanoutDen : Nat := 1
  deriving DecidableEq, Repr

def fallbackDefaults : Params :=
  { nBitsA := .row [8, 8, 8, 8], binPtA := .scalar 3, typeA := .scalar 1,
    cmplxA := false, nBitsB := .scalar 4, binPtB := .scalar 3, typeB := .scalar 1,
    multLatency := 3, multiplierImplementation := "behavioral HDL", replicateAB := true,
    operation := "Addition", nBitsC := .row [4, 4, 4, 4], binPtC := .scalar 3,
    typeC := .scalar 1, addImplementation := "fabric core", addLatency := 1,
    asyncAdd := true, alignC := false, replicateC := false,
    nBitsOut := .scalar 12, binPtOut := .scalar 7, typeOut := .scalar 1,
    quantization := .scalar 0, overflow := .scalar 0, maxFanout := 2 }

def maskDefaults : Params :=
  { fallbackDefaults with
    nBitsA := .scalar 0, binPtA := .scalar 7, cmplxA := true,
    nBitsB := .row [18, 18], binPtB := .scalar 17, typeC := .scalar 0,
    addImplementation := "behavioral HDL", nBitsOut := .scalar 26,
    binPtOut := .scalar 24 }

/-- The mask callback uses the legacy `replication_ab/c` aliases. The fixed
initializer accepts them, while an explicitly supplied canonical `replicate_*`
argument takes precedence. -/
structure MaskInvocation where
  values : Params
  replicationAB : Bool
  replicationC : Bool

def replicationArgument (canonical : Option Bool) (legacy : Bool) : Bool :=
  canonical.getD legacy

def MaskInvocation.withCanonical (m : MaskInvocation) (ab c : Option Bool) : Params :=
  { m.values with
    replicateAB := replicationArgument ab m.replicationAB,
    replicateC := replicationArgument c m.replicationC }

def MaskInvocation.arguments (m : MaskInvocation) : Params :=
  m.withCanonical none none

theorem mask_replication_controls (p : Params) (ab c : Bool) :
    (MaskInvocation.arguments ⟨p, ab, c⟩).replicateAB = ab ∧
    (MaskInvocation.arguments ⟨p, ab, c⟩).replicateC = c := ⟨rfl, rfl⟩

theorem canonical_replication_precedence (m : MaskInvocation) (ab c : Bool) :
    (m.withCanonical (some ab) (some c)).replicateAB = ab ∧
    (m.withCanonical (some ab) (some c)).replicateC = c := ⟨rfl, rfl⟩

theorem legacy_replication_fallback (legacy : Bool) :
    replicationArgument none legacy = legacy := rfl

def Params.multiplierDelay (p : Params) : Int :=
  p.multLatency - (if p.replicateAB then 1 else 0)

def Params.validArrays (p : Params) : Bool :=
  p.fanoutDen != 0 && [p.nBitsA, p.binPtA, p.typeA, p.nBitsB, p.binPtB, p.typeB,
   p.nBitsC, p.binPtC, p.typeC, p.nBitsOut, p.binPtOut, p.typeOut,
   p.quantization, p.overflow].all Casper.BusMultFamily.Matrix.valid

/-- The zero sentinel is tested independently in each flattened width array,
before vector shape, selectors, latency, fanout or cache checks. -/
def zeroGuard (a b c : Matrix) : Except Issue Bool :=
  .ok ((a.cells ++ b.cells ++ c.cells).contains 0)

def Params.descriptors (p : Params) : List Matrix :=
  [p.nBitsA, p.binPtA, p.typeA, p.nBitsB, p.binPtB, p.typeB,
   p.nBitsC, p.binPtC, p.typeC, p.nBitsOut, p.binPtOut, p.typeOut,
   p.overflow, p.quantization]

/-- Resolved numeric descriptors retain exact integer cells. `fanoutDen`
represents a rational input; the source admits it only when the quotient is a
positive integer. Nonfinite and nonnumeric raw MATLAB values are outside this
resolved typed boundary. -/
def validateParameters (p : Params) : Except Issue Unit := do
  if !p.descriptors.all (fun m => m.isVector && !m.cells.isEmpty) then
    throw .nonVectorDescriptor
  Casper.BusMultFamily.checkSelector p.typeA "type_a" [0, 1, 2]
  Casper.BusMultFamily.checkSelector p.typeB "type_b" [0, 1, 2]
  Casper.BusMultFamily.checkSelector p.typeC "type_c" [0, 1, 2]
  Casper.BusMultFamily.checkSelector p.typeOut "type_out" [0, 1]
  Casper.BusMultFamily.checkSelector p.overflow "overflow" [0, 1, 2]
  Casper.BusMultFamily.checkSelector p.quantization "quantization" [0, 1]
  if p.multLatency < 0 then throw (.primitiveBoundary "negative multiplier latency")
  if p.addLatency < 0 then throw (.primitiveBoundary "negative adder latency")
  if p.multiplierDelay < 0 then
    throw (.primitiveBoundary "negative instantiated multiplier latency")
  if p.maxFanout < (p.fanoutDen : Int) ∨ p.maxFanout % (p.fanoutDen : Int) ≠ 0 then
    throw .maxFanout
  pure ()

def Params.cReplicationDelay (p : Params) : Nat :=
  if p.alignC then min (if p.replicateC then 1 else 0) p.multLatency.toNat
  else if p.replicateC then 1 else 0

def Params.cAlignmentDelay (p : Params) : Nat :=
  if p.alignC then p.multLatency.toNat - p.cReplicationDelay else 0

structure Lane where
  index : Nat
  portA : Nat
  portB : Nat
  portC : Nat
  fieldA : Field
  fieldB : Field
  fieldC : Field
  widthOut : Nat
  pointOut : Int
  signedOut : Bool
  quant : Quant
  overflow : Overflow
  deriving DecidableEq, Repr

structure Expanded where
  a : Triplet
  b : Triplet
  c : Triplet
  out : Triplet
  quant : Matrix
  overflow : Matrix
  count : Nat
  countA : Nat
  countB : Nat
  countC : Nat
  duplicationA : Nat
  duplicationB : Nat
  duplicationC : Nat
  enableCopies : Nat
  deriving DecidableEq, Repr

structure Resolved where
  parameters : Params
  lanes : List Lane
  fieldsA : List Field
  fieldsB : List Field
  fieldsC : List Field
  replicationA : Nat
  replicationB : Nat
  replicationC : Nat
  abDelay : Nat
  multDelay : Nat
  cDelay : Nat
  enDelay : Nat
  addDelay : Nat
  asyncAdd : Bool
  subtract : Bool
  enableCopies : Nat
  deriving DecidableEq, Repr

def Resolved.multiplierDelay (r : Resolved) : Nat := r.abDelay + r.multDelay
def Resolved.validDelay (r : Resolved) : Nat := r.enDelay + r.addDelay
def Resolved.inputPorts (r : Resolved) : List String :=
  if r.asyncAdd then ["a", "b", "c", "en"] else ["a", "b", "c"]
def Resolved.outputName (r : Resolved) : String :=
  if r.subtract then "a*b-c" else "a*b+c"
def Resolved.outputPorts (r : Resolved) : List String :=
  if r.asyncAdd then [r.outputName, "dvalid"] else [r.outputName]

def expandParameters (p : Params) : Except Issue Expanded := do
  let la := (p.nBitsA.toRow.length, p.binPtA.toRow.length, p.typeA.toRow.length)
  let lb := (p.nBitsB.toRow.length, p.binPtB.toRow.length, p.typeB.toRow.length)
  let lc := (p.nBitsC.toRow.length, p.binPtC.toRow.length, p.typeC.toRow.length)
  let lo := (p.nBitsOut.toRow.length, p.binPtOut.toRow.length, p.typeOut.toRow.length)
  let ca ← Casper.BusMultFamily.componentCount [la.1, la.2.1, la.2.2] "a"
  let cb ← Casper.BusMultFamily.componentCount [lb.1, lb.2.1, lb.2.2] "b"
  let cc ← Casper.BusMultFamily.componentCount [lc.1, lc.2.1, lc.2.2] "c"
  let _ ← Casper.BusMultFamily.componentCount
    [lo.1, lo.2.1, lo.2.2, p.quantization.toRow.length, p.overflow.toRow.length] "output"
  let n := max (max ca cb) cc
  let a ← Casper.BusMultFamily.completeTriplet
    ⟨p.nBitsA.toRow, p.binPtA.toRow, p.typeA.toRow⟩ la ca "a"
  let b ← Casper.BusMultFamily.completeTriplet
    ⟨p.nBitsB.toRow, p.binPtB.toRow, p.typeB.toRow⟩ lb cb "b"
  let c ← Casper.BusMultFamily.completeTriplet
    ⟨p.nBitsC.toRow, p.binPtC.toRow, p.typeC.toRow⟩ lc cc "c"
  let o ← Casper.BusMultFamily.completeTriplet
    ⟨p.nBitsOut.toRow, p.binPtOut.toRow, p.typeOut.toRow⟩ lo n "output"
  let v ← Casper.BusMultFamily.replicateTo p.overflow.toRow p.overflow.toRow.length n "overflow"
  let q ← Casper.BusMultFamily.replicateTo p.quantization.toRow p.quantization.toRow.length n "quantization"
  if p.fanoutDen = 0 ∨ ca * p.maxFanout.toNat = 0 ∨ cb * p.maxFanout.toNat = 0 ∨
      cc * p.maxFanout.toNat = 0 then throw .emptyFanoutDenominator
  let da := if p.replicateAB then Casper.BusMultFamily.ceilDiv (n * p.fanoutDen) (ca * p.maxFanout.toNat) else 1
  let db := if p.replicateAB then Casper.BusMultFamily.ceilDiv (n * p.fanoutDen) (cb * p.maxFanout.toNat) else 1
  let dc := if p.replicateC then Casper.BusMultFamily.ceilDiv (n * p.fanoutDen) (cc * p.maxFanout.toNat) else 1
  pure ⟨a.repeatHoriz da, b.repeatHoriz db, c.repeatHoriz dc, o, q, v,
    n, ca * da, cb * db, cc * dc, da, db, dc,
    Casper.BusMultFamily.ceilDiv (n * p.fanoutDen) p.maxFanout.toNat⟩

theorem bind_all_success {α β : Type} (x : Except Issue α) (f : α → Except Issue β)
    (property : β → Prop) (next : ∀ a b, f a = .ok b → property b) :
    ∀ b, x.bind f = .ok b → property b := by
  intro b h
  cases x with
  | error issue => cases h
  | ok a => exact next a b h

theorem ceil_div_positive (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    0 < Casper.BusMultFamily.ceilDiv n d := by
  unfold Casper.BusMultFamily.ceilDiv
  exact Nat.div_pos (by omega) hd

/-- Positivity is discharged for every successful descriptor expansion,
including matrix-shaped inputs; no replication nonvacuity is assumed. -/
theorem expanded_positive (p : Params) :
    ∀ e, expandParameters p = .ok e →
      0 < e.count ∧ 0 < e.duplicationA ∧ 0 < e.duplicationB ∧ 0 < e.duplicationC := by
  unfold expandParameters
  apply bind_all_success
  intro ca
  apply bind_all_success
  intro cb
  apply bind_all_success
  intro cc
  apply bind_all_success
  intro outputCount
  apply bind_all_success
  intro a
  apply bind_all_success
  intro b
  apply bind_all_success
  intro c
  apply bind_all_success
  intro out
  apply bind_all_success
  intro overflow
  apply bind_all_success
  intro quantization
  intro e success
  by_cases bad : p.fanoutDen = 0 ∨ ca * p.maxFanout.toNat = 0 ∨ cb * p.maxFanout.toNat = 0 ∨
      cc * p.maxFanout.toNat = 0
  · simp [bad] at success
  · simp [bad] at success
    cases success
    have da : 0 < ca * p.maxFanout.toNat := by omega
    have db : 0 < cb * p.maxFanout.toNat := by omega
    have dc : 0 < cc * p.maxFanout.toNat := by omega
    have caPositive : 0 < ca := by
      cases ca with
      | zero => simp at da
      | succ ca => omega
    have countPositive : 0 < max ca (max cb cc) := by omega
    have denominatorPositive : 0 < p.fanoutDen := by omega
    have scaledPositive : 0 < max ca (max cb cc) * p.fanoutDen :=
      Nat.mul_pos countPositive denominatorPositive
    exact ⟨countPositive,
      by cases h : p.replicateAB <;> simp [h, ceil_div_positive _ _ scaledPositive da],
      by cases h : p.replicateAB <;> simp [h, ceil_div_positive _ _ scaledPositive db],
      by cases h : p.replicateC <;> simp [h, ceil_div_positive _ _ scaledPositive dc]⟩

theorem expanded_replications_positive (p : Params) (e : Expanded)
    (success : expandParameters p = .ok e) :
    0 < e.duplicationA ∧ 0 < e.duplicationB ∧ 0 < e.duplicationC :=
  (expanded_positive p e success).2

def quantToken (token : Int) : Option Quant :=
  if token = 0 then some .truncate else if token = 1 then some .roundAway else none

/-- Prevalidation rejects invalid selectors; the lane decoder also refuses them
independently, so no previous lane policy is inherited. -/
def laneTokens (e : Expanded) (i : Nat) (_previousQuant : Option Quant)
    (_previousOverflow : Option Overflow) : Except Issue (Bool × Quant × Overflow) := do
  if e.out.types.cells.length ≤ i ∨ e.quant.cells.length ≤ i ∨
      e.overflow.cells.length ≤ i then throw (.outputIndex i)
  let ot := e.out.types.linear i
  if ot != 0 && ot != 1 then throw (.outputType i)
  let q ← Casper.BusMultFamily.optionResult
    (quantToken (e.quant.linear i)) (.invalidSelector "quantization" i)
  let v ← Casper.BusMultFamily.optionResult
    (Casper.BusMultFamily.overflowToken (e.overflow.linear i))
    (.invalidSelector "overflow" i)
  if e.out.widths.cells.length ≤ i ∨ e.out.points.cells.length ≤ i then
    throw (.outputIndex i)
  pure (ot == 1, q, v)

def portA (e : Expanded) (i : Nat) : Nat := i % e.countA
def portB (p : Params) (e : Expanded) (i : Nat) : Nat :=
  (if p.cmplxA then i / 2 else i) % e.countB
def portC (e : Expanded) (i : Nat) : Nat := i % e.countC

structure MultLane where
  index : Nat
  portA : Nat
  portB : Nat
  fieldA : Field
  fieldB : Field
  deriving DecidableEq, Repr

structure MultPass where
  lanes : List MultLane
  lastQuant : Option Quant
  lastOverflow : Option Overflow
  deriving DecidableEq, Repr

def buildMultLane (p : Params) (e : Expanded) (a b : List Field) (i : Nat)
    (previousQuant : Option Quant) (previousOverflow : Option Overflow) :
    Except Issue (MultLane × Quant × Overflow) := do
  let (_, q, v) ← laneTokens e i previousQuant previousOverflow
  if !(p.multiplierImplementation == "behavioral HDL" ||
      p.multiplierImplementation == "embedded multiplier core" ||
      p.multiplierImplementation == "standard core") then
    throw (.primitiveBoundary "unassigned multiplier implementation")
  if p.multiplierDelay < 0 then
    throw (.primitiveBoundary "negative instantiated multiplier latency")
  let ai := portA e i
  let bi := portB p e i
  let af ← Casper.BusMultFamily.optionResult a[ai]? (.missingInputPort "a" ai)
  let bf ← Casper.BusMultFamily.optionResult b[bi]? (.missingInputPort "b" bi)
  pure (⟨i, ai, bi, af, bf⟩, q, v)

/-- The source loops retain local tokens, but `laneTokens` assigns each lane
from its checked descriptor independently of those previous locals. -/
def buildMultList (p : Params) (e : Expanded) (a b : List Field) :
    List Nat → Option Quant → Option Overflow → Except Issue MultPass
  | [], q, v => .ok ⟨[], q, v⟩
  | i :: indices, q, v => do
      let (lane, nextQ, nextV) ← buildMultLane p e a b i q v
      let rest ← buildMultList p e a b indices (some nextQ) (some nextV)
      pure { rest with lanes := lane :: rest.lanes }

def buildAddLane (p : Params) (e : Expanded) (c : List Field) (m : MultLane)
    (previousQuant : Option Quant) (previousOverflow : Option Overflow) :
    Except Issue (Lane × Quant × Overflow) := do
  let (signedOut, q, v) ← laneTokens e m.index previousQuant previousOverflow
  if !(p.addImplementation == "behavioral HDL" ||
      p.addImplementation == "fabric core" || p.addImplementation == "DSP48 core") then
    throw (.primitiveBoundary "unassigned adder implementation")
  if !(p.operation == "Addition" || p.operation == "Subtraction") then
    throw (.primitiveBoundary "unknown AddSub operation")
  if p.addLatency < 0 then throw (.primitiveBoundary "negative instantiated adder latency")
  let ow := e.out.widths.linear m.index
  let op := e.out.points.linear m.index
  if ow ≤ 0 ∨ ow < op then throw (.primitiveBoundary "fixed output format")
  let ci := portC e m.index
  let cf ← Casper.BusMultFamily.optionResult c[ci]? (.missingInputPort "c" ci)
  pure (⟨m.index, m.portA, m.portB, ci, m.fieldA, m.fieldB, cf,
    ow.toNat, op, signedOut, q, v⟩, q, v)

def buildAddList (p : Params) (e : Expanded) (c : List Field) :
    List MultLane → Option Quant → Option Overflow → Except Issue (List Lane)
  | [], _, _ => .ok []
  | m :: ms, q, v => do
      let (lane, nextQ, nextV) ← buildAddLane p e c m q v
      let rest ← buildAddList p e c ms (some nextQ) (some nextV)
      pure (lane :: rest)

def makeResolved (p : Params) (e : Expanded) (a b c : List Field)
    (lanes : List Lane) : Resolved :=
  { parameters := p, lanes := lanes, fieldsA := a, fieldsB := b, fieldsC := c,
    replicationA := if p.replicateAB then e.duplicationA else 1,
    replicationB := if p.replicateAB then e.duplicationB else 1,
    replicationC := if p.replicateC then e.duplicationC else 1,
    abDelay := if p.replicateAB then 1 else 0,
    multDelay := p.multiplierDelay.toNat,
    cDelay := p.cAlignmentDelay + p.cReplicationDelay,
    enDelay := p.multLatency.toNat, addDelay := p.addLatency.toNat,
    asyncAdd := p.asyncAdd, subtract := p.operation == "Subtraction",
    enableCopies := e.enableCopies }

def resolve (p : Params) : Except Issue (Option Resolved) := do
  if !p.validArrays then throw .malformedResolvedArray
  let clear ← zeroGuard p.nBitsA p.nBitsB p.nBitsC
  if clear then return none
  validateParameters p
  let e ← expandParameters p
  let af ← Casper.BusMultFamily.expandFields e.a "a"
  let bf ← Casper.BusMultFamily.expandFields e.b "b"
  let first ← buildMultList p e af bf (List.range e.count) none none
  let cf ← Casper.BusMultFamily.expandFields e.c "c"
  let lanes ← buildAddList p e cf first.lanes first.lastQuant first.lastOverflow
  pure (some (makeResolved p e af bf cf lanes))

/-! Typed generated graph. Ports are one-based here, matching add_line; Lane
records retain zero-based list indices. Numeric/clock primitive meanings are
given by the separate executable semantics module. -/
inductive NodeKind where
  | input (port : Nat)
  | output (port : Nat)
  | replicate (copies delay : Nat)
  | expand (fields : List Field)
  | expandEnable (copies : Nat)
  | multiply (latency : Nat) (behavioral embedded : Bool)
  | addSub (latency : Nat) (enabled subtract : Bool) (width : Nat) (point : Int)
      (signedOut : Bool) (quant : Quant) (overflow : Overflow) (behavioral dsp48 : Bool)
  | delay (latency : Nat)
  | sliceBool
  | mux
  | holdRegister
  | pack (inputs : Nat)
  deriving DecidableEq, Repr

structure Node where
  name : String
  kind : NodeKind
  deriving DecidableEq, Repr

structure Wire where
  source : String
  sourcePort : Nat
  target : String
  targetPort : Nat
  deriving DecidableEq, Repr

structure Graph where
  nodes : List Node
  wires : List Wire
  inputs : List String
  outputs : List String
  deriving DecidableEq, Repr

def multName (i : Nat) : String := "mult" ++ toString (i + 1)
def addName (i : Nat) : String := "addsub" ++ toString (i + 1)
def packName (r : Resolved) : String := r.outputName ++ "_bussify"

def laneNodes (r : Resolved) (l : Lane) : List Node :=
  [⟨multName l.index, .multiply r.multDelay
      (r.parameters.multiplierImplementation == "behavioral HDL")
      (r.parameters.multiplierImplementation == "embedded multiplier core")⟩,
   ⟨addName l.index, .addSub r.addDelay false r.subtract l.widthOut l.pointOut
      l.signedOut l.quant l.overflow
      (r.parameters.addImplementation == "behavioral HDL")
      (r.parameters.addImplementation == "DSP48 core")⟩]

def laneWires (r : Resolved) (l : Lane) : List Wire :=
  [⟨"a_debus", l.portA + 1, multName l.index, 1⟩,
   ⟨"b_debus", l.portB + 1, multName l.index, 2⟩,
   ⟨multName l.index, 1, addName l.index, 1⟩,
   ⟨"c_debus", l.portC + 1, addName l.index, 2⟩,
   ⟨addName l.index, 1, packName r, l.index + 1⟩]

def holdNodes (name : String) : List Node :=
  [⟨name ++ "_sample", .mux⟩, ⟨name ++ "_hold", .holdRegister⟩]

def holdWires (name source valid : String) : List Wire :=
  [⟨source, 1, name ++ "_hold", 1⟩,
   ⟨valid, 1, name ++ "_hold", 2⟩,
   ⟨valid, 1, name ++ "_sample", 1⟩,
   ⟨name ++ "_hold", 1, name ++ "_sample", 2⟩,
   ⟨source, 1, name ++ "_sample", 3⟩]

def abInput (r : Resolved) (name : String) : String :=
  if r.asyncAdd then name ++ "_sample" else name

def cAligned (r : Resolved) : String :=
  if 0 < r.parameters.cAlignmentDelay then "c_align" else "c"

def cReplicated (r : Resolved) : String :=
  if r.parameters.replicateC then "repc" else cAligned r

def productValid (r : Resolved) : String :=
  if 0 < r.enDelay then "product_valid" else "en_bool"

def resultValid (r : Resolved) : String :=
  if 0 < r.validDelay then "result_valid" else "en"

def fixedNodes (r : Resolved) : List Node :=
  [⟨"a", .input 1⟩, ⟨"b", .input 2⟩, ⟨"c", .input 3⟩,
   ⟨"a_debus", .expand r.fieldsA⟩, ⟨"b_debus", .expand r.fieldsB⟩,
   ⟨"c_debus", .expand r.fieldsC⟩, ⟨packName r, .pack r.lanes.length⟩,
   ⟨r.outputName, .output 1⟩] ++
  (if r.parameters.replicateAB then
    [⟨"repa", .replicate r.replicationA 1⟩, ⟨"repb", .replicate r.replicationB 1⟩]
   else []) ++
  (if 0 < r.parameters.cAlignmentDelay then
    [⟨"c_align", .delay r.parameters.cAlignmentDelay⟩] else []) ++
  (if r.parameters.replicateC then
    [⟨"repc", .replicate r.replicationC r.parameters.cReplicationDelay⟩] else []) ++
  (if r.asyncAdd then
    [⟨"en", .input 4⟩, ⟨"en_bool", .sliceBool⟩, ⟨"dvalid", .output 2⟩] ++
    holdNodes "a" ++ holdNodes "b" ++ holdNodes "c" ++
    (if 0 < r.enDelay then [⟨"product_valid", .delay r.enDelay⟩] else []) ++
    (if 0 < r.validDelay then [⟨"result_valid", .delay r.validDelay⟩] else [])
   else [])

def fixedWires (r : Resolved) : List Wire :=
  (if r.parameters.replicateAB then
    [⟨abInput r "a", 1, "repa", 1⟩, ⟨"repa", 1, "a_debus", 1⟩,
     ⟨abInput r "b", 1, "repb", 1⟩, ⟨"repb", 1, "b_debus", 1⟩]
   else [⟨abInput r "a", 1, "a_debus", 1⟩, ⟨abInput r "b", 1, "b_debus", 1⟩]) ++
  (if 0 < r.parameters.cAlignmentDelay then [⟨"c", 1, "c_align", 1⟩] else []) ++
  (if r.parameters.replicateC then [⟨cAligned r, 1, "repc", 1⟩] else []) ++
  [⟨if r.asyncAdd then "c_sample" else cReplicated r, 1, "c_debus", 1⟩,
   ⟨packName r, 1, r.outputName, 1⟩] ++
  (if r.asyncAdd then
    [⟨"en", 1, "en_bool", 1⟩] ++
    holdWires "a" "a" "en_bool" ++ holdWires "b" "b" "en_bool" ++
    holdWires "c" (cReplicated r) (productValid r) ++
    (if 0 < r.enDelay then [⟨"en_bool", 1, "product_valid", 1⟩] else []) ++
    (if 0 < r.validDelay then [⟨"en", 1, "result_valid", 1⟩] else []) ++
    [⟨resultValid r, 1, "dvalid", 1⟩]
   else [])

def generate (r : Resolved) : Graph :=
  ⟨fixedNodes r ++ r.lanes.flatMap (laneNodes r),
   fixedWires r ++ r.lanes.flatMap (laneWires r), r.inputPorts, r.outputPorts⟩

theorem complex_real_coefficient_pairing (p : Params) (e : Expanded) (i : Nat)
    (h : p.cmplxA = true) :
    portB p e (2 * i) = i % e.countB ∧
    portB p e (2 * i + 1) = i % e.countB := by
  simp [portB, h, Nat.mul_comm, Nat.add_div]

theorem real_coefficient_order (p : Params) (e : Expanded) (i : Nat)
    (h : p.cmplxA = false) : portB p e i = i % e.countB := by simp [portB, h]

theorem replication_off_is_identity (p : Params) (e : Expanded)
    (a b c : List Field) (ls : List Lane) (hab : p.replicateAB = false)
    (hc : p.replicateC = false) :
    (makeResolved p e a b c ls).replicationA = 1 ∧
    (makeResolved p e a b c ls).replicationB = 1 ∧
    (makeResolved p e a b c ls).replicationC = 1 := by simp [makeResolved, hab, hc]

theorem c_path_delay (p : Params) (e : Expanded) (a b c : List Field) (ls : List Lane) :
    (makeResolved p e a b c ls).cDelay = p.cAlignmentDelay + p.cReplicationDelay := rfl

theorem c_alignment_delay_exact (p : Params) (h : p.alignC = true) :
    p.cAlignmentDelay + p.cReplicationDelay = p.multLatency.toNat := by
  have bounded : p.cReplicationDelay ≤ p.multLatency.toNat := by
    simp only [Params.cReplicationDelay, h, ite_true]
    exact Nat.min_le_right _ _
  simp only [Params.cAlignmentDelay, h, ite_true]
  omega

theorem expanded_parameters_ignore_align_c (p : Params) (align : Bool) :
    expandParameters { p with alignC := align } = expandParameters p := rfl

theorem buildMultList_length (p : Params) (e : Expanded) (a b : List Field)
    (indices : List Nat) (q : Option Quant) (v : Option Overflow) (result : MultPass)
    (h : buildMultList p e a b indices q v = .ok result) :
    result.lanes.length = indices.length := by
  induction indices generalizing q v result with
  | nil =>
      simp [buildMultList] at h
      cases h
      rfl
  | cons i indices ih =>
      cases hm : buildMultLane p e a b i q v with
      | error issue => simp [buildMultList, hm] at h
      | ok value =>
          cases value with
          | mk lane tokens =>
              cases tokens with
              | mk nextQ nextV =>
                  cases hr : buildMultList p e a b indices (some nextQ) (some nextV) with
                  | error issue => simp [buildMultList, hm, hr] at h
                  | ok rest =>
                      simp [buildMultList, hm, hr] at h
                      cases h
                      simpa using congrArg Nat.succ (ih _ _ rest hr)

theorem buildAddList_length (p : Params) (e : Expanded) (c : List Field)
    (ms : List MultLane) (q : Option Quant) (v : Option Overflow) (result : List Lane)
    (h : buildAddList p e c ms q v = .ok result) : result.length = ms.length := by
  induction ms generalizing q v result with
  | nil =>
      simp [buildAddList] at h
      cases h
      rfl
  | cons m ms ih =>
      cases hm : buildAddLane p e c m q v with
      | error issue => simp [buildAddList, hm] at h
      | ok value =>
          cases value with
          | mk lane tokens =>
              cases tokens with
              | mk nextQ nextV =>
                  cases hr : buildAddList p e c ms (some nextQ) (some nextV) with
                  | error issue => simp [buildAddList, hm, hr] at h
                  | ok rest =>
                      simp [buildAddList, hm, hr] at h
                      cases h
                      simpa using congrArg Nat.succ (ih _ _ rest hr)

theorem buildMultLane_structure (p : Params) (e : Expanded) (a b : List Field)
    (i : Nat) (q : Option Quant) (v : Option Overflow)
    (result : MultLane × Quant × Overflow)
    (success : buildMultLane p e a b i q v = .ok result) :
    result.1.index = i ∧ result.1.portA = portA e i ∧ result.1.portB = portB p e i ∧
    a[result.1.portA]? = some result.1.fieldA ∧ b[result.1.portB]? = some result.1.fieldB ∧
    0 ≤ p.multiplierDelay := by
  cases ht : laneTokens e i q v with
  | error issue => simp [buildMultLane, ht] at success
  | ok tokens =>
      cases tokens with
      | mk signed tail =>
          cases tail with
          | mk nextQ nextV =>
              by_cases hi : (!(p.multiplierImplementation == "behavioral HDL" ||
                  p.multiplierImplementation == "embedded multiplier core" ||
                  p.multiplierImplementation == "standard core")) = true
              · simp [buildMultLane, ht, hi] at success
              · by_cases hd : p.multiplierDelay < 0
                · simp [buildMultLane, ht, hi, hd] at success
                · cases ha : a[portA e i]? with
                  | none =>
                      simp [buildMultLane, ht, hi, hd, Casper.BusMultFamily.optionResult, ha] at success
                  | some af =>
                      cases hb : b[portB p e i]? with
                      | none =>
                          simp [buildMultLane, ht, hi, hd,
                            Casper.BusMultFamily.optionResult, ha, hb] at success
                      | some bf =>
                          simp [buildMultLane, ht, hi, hd,
                            Casper.BusMultFamily.optionResult, ha, hb] at success
                          cases success
                          exact ⟨rfl, rfl, rfl, ha, hb, by omega⟩

theorem buildAddLane_structure (p : Params) (e : Expanded) (c : List Field)
    (m : MultLane) (q : Option Quant) (v : Option Overflow)
    (result : Lane × Quant × Overflow)
    (success : buildAddLane p e c m q v = .ok result) :
    result.1.index = m.index ∧ result.1.portA = m.portA ∧ result.1.portB = m.portB ∧
    result.1.fieldA = m.fieldA ∧ result.1.fieldB = m.fieldB ∧
    c[result.1.portC]? = some result.1.fieldC ∧ 0 < result.1.widthOut ∧ 0 ≤ p.addLatency := by
  cases ht : laneTokens e m.index q v with
  | error issue => simp [buildAddLane, ht] at success
  | ok tokens =>
      cases tokens with
      | mk signed tail =>
          cases tail with
          | mk nextQ nextV =>
              by_cases hi : (!(p.addImplementation == "behavioral HDL" ||
                  p.addImplementation == "fabric core" || p.addImplementation == "DSP48 core")) = true
              · simp [buildAddLane, ht, hi] at success
              · by_cases hop : (!(p.operation == "Addition" || p.operation == "Subtraction")) = true
                · simp [buildAddLane, ht, hi, hop] at success
                · by_cases hd : p.addLatency < 0
                  · simp [buildAddLane, ht, hi, hop, hd] at success
                  · by_cases hw : e.out.widths.linear m.index ≤ 0 ∨
                        e.out.widths.linear m.index < e.out.points.linear m.index
                    · simp [buildAddLane, ht, hi, hop, hd, hw] at success
                    · cases hc : Casper.BusMultFamily.optionResult c[portC e m.index]?
                          (Casper.BusMultFamily.Issue.missingInputPort "c" (portC e m.index)) with
                      | error issue => simp [buildAddLane, ht, hi, hop, hd, hw, hc] at success
                      | ok field =>
                          simp [buildAddLane, ht, hi, hop, hd, hw, hc] at success
                          cases success
                          have positive : 0 < e.out.widths.linear m.index := by omega
                          have routed : c[portC e m.index]? = some field := by
                            cases raw : c[portC e m.index]? with
                            | none => simp [Casper.BusMultFamily.optionResult, raw] at hc
                            | some value =>
                                simp [Casper.BusMultFamily.optionResult, raw] at hc
                                cases hc
                                rfl
                          exact ⟨rfl, rfl, rfl, rfl, rfl, routed,
                            by change 0 < (e.out.widths.linear m.index).toNat; omega, by omega⟩

theorem buildAddLane_positive_width (p : Params) (e : Expanded) (c : List Field)
    (m : MultLane) (q : Option Quant) (v : Option Overflow)
    (result : Lane × Quant × Overflow)
    (success : buildAddLane p e c m q v = .ok result) : 0 < result.1.widthOut :=
  (buildAddLane_structure p e c m q v result success).2.2.2.2.2.2.1

def MultRouted (a b : List Field) (m : MultLane) : Prop :=
  a[m.portA]? = some m.fieldA ∧ b[m.portB]? = some m.fieldB

def Routed (a b c : List Field) (l : Lane) : Prop :=
  a[l.portA]? = some l.fieldA ∧ b[l.portB]? = some l.fieldB ∧ c[l.portC]? = some l.fieldC

theorem buildMultList_structure (p : Params) (e : Expanded) (a b : List Field)
    (indices : List Nat) (q : Option Quant) (v : Option Overflow) (result : MultPass)
    (h : buildMultList p e a b indices q v = .ok result) :
    result.lanes.map MultLane.index = indices ∧
    (∀ lane ∈ result.lanes, MultRouted a b lane) ∧
    (indices ≠ [] → 0 ≤ p.multiplierDelay) := by
  induction indices generalizing q v result with
  | nil =>
      simp [buildMultList] at h
      cases h
      simp
  | cons i indices ih =>
      cases hm : buildMultLane p e a b i q v with
      | error issue => simp [buildMultList, hm] at h
      | ok value =>
          cases value with
          | mk lane tokens =>
              cases tokens with
              | mk nextQ nextV =>
                  cases hr : buildMultList p e a b indices (some nextQ) (some nextV) with
                  | error issue => simp [buildMultList, hm, hr] at h
                  | ok rest =>
                      simp [buildMultList, hm, hr] at h
                      cases h
                      obtain ⟨hi, _, _, ha, hb, hd⟩ := buildMultLane_structure p e a b i q v _ hm
                      have tail := ih _ _ rest hr
                      refine ⟨?_, ?_, fun _ => hd⟩
                      · change lane.index :: rest.lanes.map MultLane.index = i :: indices
                        rw [hi, tail.1]
                      · intro item member
                        simp only [List.mem_cons] at member
                        cases member with
                        | inl same => subst item; exact ⟨ha, hb⟩
                        | inr member => exact tail.2.1 item member

theorem buildAddList_structure (p : Params) (e : Expanded) (a b c : List Field)
    (ms : List MultLane) (q : Option Quant) (v : Option Overflow) (result : List Lane)
    (h : buildAddList p e c ms q v = .ok result) :
    (∀ lane ∈ ms, MultRouted a b lane) →
    result.map Lane.index = ms.map MultLane.index ∧
    (∀ lane ∈ result, Routed a b c lane) ∧ (ms ≠ [] → 0 ≤ p.addLatency) := by
  induction ms generalizing q v result with
  | nil =>
      simp [buildAddList] at h
      cases h
      simp
  | cons m ms ih =>
      intro incoming
      cases hm : buildAddLane p e c m q v with
      | error issue => simp [buildAddList, hm] at h
      | ok value =>
          cases value with
          | mk lane tokens =>
              cases tokens with
              | mk nextQ nextV =>
                  cases hr : buildAddList p e c ms (some nextQ) (some nextV) with
                  | error issue => simp [buildAddList, hm, hr] at h
                  | ok rest =>
                      simp [buildAddList, hm, hr] at h
                      cases h
                      obtain ⟨hi, hpa, hpb, hfa, hfb, hc, _, hd⟩ :=
                        buildAddLane_structure p e c m q v _ hm
                      have tail := ih _ _ rest hr (fun item member => incoming item (by simp [member]))
                      have headInput := incoming m (by simp)
                      have headRouted : Routed a b c lane := by
                        refine ⟨?_, ?_, hc⟩
                        · rw [hpa, hfa]
                          exact headInput.1
                        · rw [hpb, hfb]
                          exact headInput.2
                      refine ⟨?_, ?_, fun _ => hd⟩
                      · change lane.index :: rest.map Lane.index = m.index :: ms.map MultLane.index
                        rw [hi, tail.1]
                      · intro item member
                        simp only [List.mem_cons] at member
                        cases member with
                        | inl same => subst item; exact headRouted
                        | inr member => exact tail.2.1 item member

theorem buildAddList_positive_widths (p : Params) (e : Expanded) (c : List Field)
    (ms : List MultLane) (q : Option Quant) (v : Option Overflow) (result : List Lane)
    (h : buildAddList p e c ms q v = .ok result) :
    ∀ lane ∈ result, 0 < lane.widthOut := by
  induction ms generalizing q v result with
  | nil =>
      simp [buildAddList] at h
      cases h
      simp
  | cons m ms ih =>
      cases hm : buildAddLane p e c m q v with
      | error issue => simp [buildAddList, hm] at h
      | ok value =>
          cases value with
          | mk lane tokens =>
              cases tokens with
              | mk nextQ nextV =>
                  cases hr : buildAddList p e c ms (some nextQ) (some nextV) with
                  | error issue => simp [buildAddList, hm, hr] at h
                  | ok rest =>
                      simp [buildAddList, hm, hr] at h
                      cases h
                      intro item member
                      simp only [List.mem_cons] at member
                      cases member with
                      | inl same =>
                          subst item
                          exact buildAddLane_positive_width p e c m q v _ hm
                      | inr tail => exact ih _ _ rest hr item tail

theorem successful_composition_lane_count (p : Params) (e : Expanded)
    (a b c : List Field) (first : MultPass) (lanes : List Lane)
    (hm : buildMultList p e a b (List.range e.count) none none = .ok first)
    (ha : buildAddList p e c first.lanes first.lastQuant first.lastOverflow = .ok lanes) :
    lanes.length = e.count := by
  have firstLength := buildMultList_length p e a b (List.range e.count) none none first hm
  have secondLength := buildAddList_length p e c first.lanes first.lastQuant first.lastOverflow lanes ha
  simp only [List.length_range] at firstLength
  omega

/-- Every successful circuit comes from validated descriptors and actual child
passes; lane counts, physical routing, and nonnegative latencies are derived. -/
theorem resolve_source_structure (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    ∃ e a b c lanes,
      r = makeResolved p e a b c lanes ∧ lanes.length = e.count ∧
      validateParameters p = .ok () ∧ expandParameters p = .ok e ∧
      (∀ lane ∈ lanes, 0 < lane.widthOut) ∧
      lanes.map Lane.index = List.range e.count ∧
      (∀ lane ∈ lanes, Routed a b c lane) ∧
      0 ≤ p.multiplierDelay ∧ 0 ≤ p.addLatency := by
  cases hv : p.validArrays with
  | false => simp [resolve, hv] at success
  | true =>
    cases hg : zeroGuard p.nBitsA p.nBitsB p.nBitsC with
    | error issue => simp [resolve, hv, hg] at success
    | ok clear =>
      cases clear with
      | true => simp [resolve, hv, hg] at success
      | false =>
        cases hval : validateParameters p with
        | error issue => simp [resolve, hv, hg, hval] at success
        | ok unit =>
          cases unit
          cases he : expandParameters p with
          | error issue => simp [resolve, hv, hg, hval, he] at success
          | ok e =>
            cases ha : Casper.BusMultFamily.expandFields e.a "a" with
            | error issue => simp [resolve, hv, hg, hval, he, ha] at success
            | ok a =>
              cases hb : Casper.BusMultFamily.expandFields e.b "b" with
              | error issue => simp [resolve, hv, hg, hval, he, ha, hb] at success
              | ok b =>
                cases hm : buildMultList p e a b (List.range e.count) none none with
                | error issue => simp [resolve, hv, hg, hval, he, ha, hb, hm] at success
                | ok first =>
                  cases hc : Casper.BusMultFamily.expandFields e.c "c" with
                  | error issue => simp [resolve, hv, hg, hval, he, ha, hb, hm, hc] at success
                  | ok c =>
                    cases hl : buildAddList p e c first.lanes
                        first.lastQuant first.lastOverflow with
                    | error issue => simp [resolve, hv, hg, hval, he, ha, hb, hm, hc, hl] at success
                    | ok lanes =>
                      simp [resolve, hv, hg, hval, he, ha, hb, hm, hc, hl] at success
                      have countPositive := (expanded_positive p e he).1
                      have rangeNonempty : List.range e.count ≠ [] := by
                        intro empty
                        have length := congrArg List.length empty
                        simp only [List.length_range, List.length_nil] at length
                        omega
                      have multInfo := buildMultList_structure p e a b
                        (List.range e.count) none none first hm
                      have addInfo := buildAddList_structure p e a b c first.lanes
                        first.lastQuant first.lastOverflow lanes hl multInfo.2.1
                      have firstNonempty : first.lanes ≠ [] := by
                        intro empty
                        have order := multInfo.1
                        rw [empty] at order
                        exact rangeNonempty order.symm
                      exact ⟨e, a, b, c, lanes, success.symm,
                        successful_composition_lane_count p e a b c first lanes hm hl,
                        rfl, rfl,
                        buildAddList_positive_widths p e c first.lanes
                          first.lastQuant first.lastOverflow lanes hl,
                        addInfo.1.trans multInfo.1, addInfo.2.1,
                        multInfo.2.2 rangeNonempty, addInfo.2.2 firstNonempty⟩

theorem successful_resolve_formats (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) : ∀ lane ∈ r.lanes, 0 < lane.widthOut := by
  obtain ⟨e, a, b, c, lanes, hr, _, _, _, formats, _⟩ := resolve_source_structure p r success
  rw [hr]
  exact formats

theorem successful_resolve_fields (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) : ∀ lane ∈ r.lanes,
    r.fieldsA[lane.portA]? = some lane.fieldA ∧
    r.fieldsB[lane.portB]? = some lane.fieldB ∧
    r.fieldsC[lane.portC]? = some lane.fieldC := by
  obtain ⟨e, a, b, c, lanes, hr, _, _, _, _, _, routing, _⟩ :=
    resolve_source_structure p r success
  rw [hr]
  exact routing

theorem successful_resolve_lane_order (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    r.lanes.map Lane.index = List.range r.lanes.length := by
  obtain ⟨e, a, b, c, lanes, hr, length, _, _, _, order, _⟩ :=
    resolve_source_structure p r success
  rw [hr]
  change lanes.map Lane.index = List.range lanes.length
  rw [length]
  exact order

theorem successful_resolve_nonempty (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) : 0 < r.lanes.length := by
  obtain ⟨e, a, b, c, lanes, hr, length, _, he, _⟩ := resolve_source_structure p r success
  have positive := (expanded_positive p e he).1
  rw [hr]
  change 0 < lanes.length
  omega

theorem successful_resolve_replications (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    0 < r.replicationA ∧ 0 < r.replicationB ∧ 0 < r.replicationC := by
  obtain ⟨e, a, b, c, lanes, hr, _, _, he, _⟩ := resolve_source_structure p r success
  have positive := expanded_replications_positive p e he
  rw [hr]
  cases hab : p.replicateAB <;> cases hc : p.replicateC <;>
    simp [makeResolved, hab, hc, positive.1, positive.2.1, positive.2.2]

theorem successful_resolve_parameters (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) : r.parameters = p := by
  obtain ⟨e, a, b, c, lanes, hr, _, _, _⟩ := resolve_source_structure p r success
  rw [hr]
  rfl

/-- Zero multiplier latency is legal; the valid path bypasses its delay. -/
theorem successful_async_valid_latency (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) (_enabled : r.asyncAdd = true) :
    r.validDelay = p.multLatency.toNat + p.addLatency.toNat := by
  obtain ⟨e, a, b, c, lanes, hr, _⟩ := resolve_source_structure p r success
  rw [hr]
  rfl

theorem total_mult_latency (p : Params) (e : Expanded) (a b c : List Field)
    (ls : List Lane) (h : 0 ≤ p.multiplierDelay) :
    (makeResolved p e a b c ls).multiplierDelay = p.multLatency.toNat := by
  cases hr : p.replicateAB <;>
    simp [makeResolved, Resolved.multiplierDelay, Params.multiplierDelay, hr] at h ⊢ <;>
    omega

theorem successful_resolve_delays (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    r.multiplierDelay = p.multLatency.toNat ∧
    r.cDelay = p.cAlignmentDelay + p.cReplicationDelay ∧
    r.enDelay = p.multLatency.toNat ∧ r.addDelay = p.addLatency.toNat ∧
    0 ≤ p.multiplierDelay ∧ 0 ≤ p.addLatency := by
  obtain ⟨e, a, b, c, lanes, hr, _, _, _, _, _, _, hm, ha⟩ :=
    resolve_source_structure p r success
  rw [hr]
  exact ⟨total_mult_latency p e a b c lanes hm, rfl, rfl, rfl, hm, ha⟩

theorem clear_before_fanout (p : Params) (valid : p.validArrays = true)
    (clear : zeroGuard p.nBitsA p.nBitsB p.nBitsC = .ok true) :
    resolve p = .ok none := by simp [resolve, valid, clear]

theorem reject_invalid_parameters (p : Params) (valid : p.validArrays = true)
    (clear : zeroGuard p.nBitsA p.nBitsB p.nBitsC = .ok false)
    (issue : Issue) (bad : validateParameters p = .error issue) :
    resolve p = .error issue := by
  simp [resolve, valid, clear, bad]


theorem validated_selector_checks (p : Params)
    (success : validateParameters p = .ok ()) :
    Casper.BusMultFamily.checkSelector p.typeA "type_a" [0, 1, 2] = .ok () ∧
    Casper.BusMultFamily.checkSelector p.typeB "type_b" [0, 1, 2] = .ok () ∧
    Casper.BusMultFamily.checkSelector p.typeC "type_c" [0, 1, 2] = .ok () ∧
    Casper.BusMultFamily.checkSelector p.typeOut "type_out" [0, 1] = .ok () ∧
    Casper.BusMultFamily.checkSelector p.overflow "overflow" [0, 1, 2] = .ok () ∧
    Casper.BusMultFamily.checkSelector p.quantization "quantization" [0, 1] = .ok () := by
  by_cases shape : (!p.descriptors.all (fun m => m.isVector && !m.cells.isEmpty)) = true
  · simp [validateParameters, shape] at success
  · simp only [validateParameters, shape, ite_false] at success
    cases ha : Casper.BusMultFamily.checkSelector p.typeA "type_a" [0, 1, 2] with
    | error issue => simp [ha] at success
    | ok value =>
      cases value
      cases hb : Casper.BusMultFamily.checkSelector p.typeB "type_b" [0, 1, 2] with
      | error issue => simp [ha, hb] at success
      | ok value =>
        cases value
        cases hc : Casper.BusMultFamily.checkSelector p.typeC "type_c" [0, 1, 2] with
        | error issue => simp [ha, hb, hc] at success
        | ok value =>
          cases value
          cases ho : Casper.BusMultFamily.checkSelector p.typeOut "type_out" [0, 1] with
          | error issue => simp [ha, hb, hc, ho] at success
          | ok value =>
            cases value
            cases hv : Casper.BusMultFamily.checkSelector p.overflow "overflow" [0, 1, 2] with
            | error issue => simp [ha, hb, hc, ho, hv] at success
            | ok value =>
              cases value
              cases hq : Casper.BusMultFamily.checkSelector p.quantization "quantization" [0, 1] with
              | error issue => simp [ha, hb, hc, ho, hv, hq] at success
              | ok value =>
                cases value
                simp [ha, hb, hc, ho, hv, hq]

theorem checked_selector_codes (m : Matrix) (field : String) (codes : List Int)
    (success : Casper.BusMultFamily.checkSelector m field codes = .ok ()) :
    ∀ token ∈ m.cells, token ∈ codes := by
  cases found : m.cells.findIdx? (fun v => !codes.contains v) with
  | none =>
    intro token member
    have present := List.findIdx?_eq_none_iff.mp found token member
    simpa using present
  | some index => simp only [Casper.BusMultFamily.checkSelector, found] at success
                  cases success

/-- Every successful input descriptor is consumed by a real bus_expand port;
reserved discard type 9 never reaches the child or a parent lane wire. -/
theorem successful_input_types (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    (∀ token ∈ p.typeA.cells, token ∈ ([0, 1, 2] : List Int)) ∧
    (∀ token ∈ p.typeB.cells, token ∈ ([0, 1, 2] : List Int)) ∧
    (∀ token ∈ p.typeC.cells, token ∈ ([0, 1, 2] : List Int)) := by
  obtain ⟨_, _, _, _, _, _, _, validated, _⟩ := resolve_source_structure p r success
  have checks := validated_selector_checks p validated
  exact ⟨checked_selector_codes _ _ _ checks.1,
    checked_selector_codes _ _ _ checks.2.1,
    checked_selector_codes _ _ _ checks.2.2.1⟩

theorem successful_mode_codes (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    (∀ token ∈ p.typeOut.cells, token ∈ ([0, 1] : List Int)) ∧
    (∀ token ∈ p.overflow.cells, token ∈ ([0, 1, 2] : List Int)) ∧
    (∀ token ∈ p.quantization.cells, token ∈ ([0, 1] : List Int)) := by
  obtain ⟨_, _, _, _, _, _, _, validated, _⟩ := resolve_source_structure p r success
  have checks := validated_selector_checks p validated
  exact ⟨checked_selector_codes _ _ _ checks.2.2.2.1,
    checked_selector_codes _ _ _ checks.2.2.2.2.1,
    checked_selector_codes _ _ _ checks.2.2.2.2.2⟩

/-- Disabled physical replication leaves every completed descriptor bus at a
single copy. Routing continues to cycle over these actual physical fields. -/
theorem expanded_disabled_replication (p : Params) :
    ∀ e, expandParameters p = .ok e →
      (p.replicateAB = false → e.duplicationA = 1 ∧ e.duplicationB = 1) ∧
      (p.replicateC = false → e.duplicationC = 1) := by
  unfold expandParameters
  apply bind_all_success
  intro ca
  apply bind_all_success
  intro cb
  apply bind_all_success
  intro cc
  apply bind_all_success
  intro outputCount
  apply bind_all_success
  intro a
  apply bind_all_success
  intro b
  apply bind_all_success
  intro c
  apply bind_all_success
  intro out
  apply bind_all_success
  intro overflow
  apply bind_all_success
  intro quantization
  intro e success
  by_cases bad : p.fanoutDen = 0 ∨ ca * p.maxFanout.toNat = 0 ∨
      cb * p.maxFanout.toNat = 0 ∨ cc * p.maxFanout.toNat = 0
  · simp [bad] at success
  · simp [bad] at success
    cases success
    constructor
    · intro hab; simp [hab]
    · intro hc; simp [hc]

theorem successful_enable_product_alignment (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) : r.enDelay = r.multiplierDelay := by
  have hd := successful_resolve_delays p r success
  exact hd.2.2.1.trans hd.1.symm

theorem successful_c_alignment (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) (aligned : p.alignC = true) :
    r.cDelay = r.multiplierDelay := by
  have hd := successful_resolve_delays p r success
  rw [hd.1, hd.2.1]
  exact c_alignment_delay_exact p aligned

/-- Decoder outcomes are independent of prior loop locals at every lane. -/
theorem lane_modes_independent (e : Expanded) (i : Nat)
    (q q' : Option Quant) (v v' : Option Overflow) :
    laneTokens e i q v = laneTokens e i q' v' := rfl

theorem invalid_quantization_cannot_inherit (e : Expanded) (i : Nat)
    (q : Option Quant) (v : Option Overflow)
    (bad : quantToken (e.quant.linear i) = none) :
    ∀ value, laneTokens e i q v ≠ .ok value := by
  intro value success
  simp only [laneTokens] at success
  split at success
  · cases success
  · split at success
    · cases success
    · simp [bad, Casper.BusMultFamily.optionResult] at success

theorem invalid_overflow_cannot_inherit (e : Expanded) (i : Nat)
    (q : Option Quant) (v : Option Overflow)
    (bad : Casper.BusMultFamily.overflowToken (e.overflow.linear i) = none) :
    ∀ value, laneTokens e i q v ≠ .ok value := by
  intro value success
  simp only [laneTokens] at success
  split at success
  · cases success
  · split at success
    · cases success
    · cases hq : quantToken (e.quant.linear i) <;>
        simp [bad, hq, Casper.BusMultFamily.optionResult] at success

/-- Exact recursive typed-snapshot comparison is delegated to the already
resealed shared helper. A matching 27-bit hash alone never authorizes reuse. -/
def sameState (hash : Casper.BusMultFamily.Mask.Hash)
    (saved : Casper.BusMultFamily.Mask.Cache) (args : Casper.BusMultFamily.Mask.Pairs) : Bool :=
  Casper.BusMultFamily.Mask.sameState hash saved args

theorem same_state_collision_safe (hash : Casper.BusMultFamily.Mask.Hash)
    (saved : Casper.BusMultFamily.Mask.Cache) (args : Casper.BusMultFamily.Mask.Pairs)
    (hit : sameState hash saved args = true) :
    Casper.BusMultFamily.Mask.isequal saved.version (Casper.BusMultFamily.Mask.num 3) = true ∧
    saved.state = some (hash (Casper.BusMultFamily.Mask.asCell
      (Casper.BusMultFamily.Mask.serialize args))) ∧
    Casper.BusMultFamily.Mask.key true saved.snapshot =
      Casper.BusMultFamily.Mask.key true (Casper.BusMultFamily.Mask.asCell
        (Casper.BusMultFamily.Mask.serialize args)) :=
  Casper.BusMultFamily.Mask.collision_safe hash saved args hit

theorem hash_collision_does_not_reuse (hash : Casper.BusMultFamily.Mask.Hash)
    (saved : Casper.BusMultFamily.Mask.Cache) (args : Casper.BusMultFamily.Mask.Pairs)
    (different : Casper.BusMultFamily.Mask.key true saved.snapshot ≠
      Casper.BusMultFamily.Mask.key true (Casper.BusMultFamily.Mask.asCell
        (Casper.BusMultFamily.Mask.serialize args))) : sameState hash saved args = false := by
  cases h : sameState hash saved args with
  | false => rfl
  | true => exact False.elim (different (same_state_collision_safe hash saved args h).2.2)

/-- CASPER-244 over every legal zero-multiplier configuration, including
arbitrary adder latency and either C replication/alignment choice. -/
theorem zero_multiplier_valid_path (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) (zero : p.multLatency = 0) :
    r.enDelay = 0 ∧ r.validDelay = r.addDelay ∧ productValid r = "en_bool" := by
  have latency := (successful_resolve_delays p r success).2.2.1
  have h : r.enDelay = 0 := by simpa [zero] using latency
  simp [h, Resolved.validDelay, productValid]

/-- One descriptor copy preserves both vector shape and physical fields. -/
theorem single_descriptor_copy (t : Triplet) : t.repeatHoriz 1 = t := by
  cases t with
  | mk widths points types =>
    cases widths
    cases points
    cases types
    simp [Casper.BusMultFamily.Triplet.repeatHoriz, Casper.BusMultFamily.Matrix.repeatHoriz]

theorem library_default_empty : resolve maskDefaults = .ok none := by decide

def singletonParams : Params :=
  { fallbackDefaults with
    nBitsA := .scalar 8, binPtA := .scalar 0, nBitsB := .scalar 8, binPtB := .scalar 0,
    nBitsC := .scalar 8, binPtC := .scalar 0, nBitsOut := .scalar 16, binPtOut := .scalar 0,
    replicateAB := false, replicateC := false, asyncAdd := false, multLatency := 0,
    addLatency := 0, maxFanout := 1 }

def singletonResolved : Resolved :=
  { parameters := singletonParams,
    lanes := [⟨0, 0, 0, 0, ⟨0, 8, 0, 1⟩, ⟨0, 8, 0, 1⟩, ⟨0, 8, 0, 1⟩,
      16, 0, true, .truncate, .wrap⟩],
    fieldsA := [⟨0, 8, 0, 1⟩], fieldsB := [⟨0, 8, 0, 1⟩], fieldsC := [⟨0, 8, 0, 1⟩],
    replicationA := 1, replicationB := 1, replicationC := 1, abDelay := 0, multDelay := 0,
    cDelay := 0, enDelay := 0, addDelay := 0, asyncAdd := false, subtract := false,
    enableCopies := 1 }

theorem singleton_productive_configuration : resolve singletonParams = .ok (some singletonResolved) := by
  decide

theorem zero_guard_precedes_bad_fanout_witness :
    resolve { maskDefaults with maxFanout := -7 } = .ok none := by decide

theorem negative_fanout_witness :
    resolve { singletonParams with maxFanout := -1 } = .error .maxFanout := by decide

theorem negative_width_witness :
    resolve { singletonParams with nBitsA := .scalar (-1) } =
      .error (.expandWidth "a" 0) := by decide

theorem negative_multiplier_stage_witness :
    resolve { singletonParams with replicateAB := true } =
      .error (.primitiveBoundary "negative instantiated multiplier latency") := by decide

theorem column_zero_sentinel_clears :
    resolve { singletonParams with nBitsA := .column [0, 8] } = .ok none := by decide

theorem unknown_first_quantization_witness :
    resolve { singletonParams with quantization := .scalar 2 } =
      .error (.invalidSelector "quantization" 0) := by decide

theorem boolean_child_configuration_witness :
    (resolve { singletonParams with nBitsA := .scalar 1, typeA := .scalar 2 }).isOk = true := by
  decide

theorem discarded_input_rejected_before_child :
    resolve { singletonParams with typeA := .scalar 9 } =
      .error (.invalidSelector "type_a" 0) := by decide

theorem output_divisor_mismatch_witness :
    resolve { fallbackDefaults with nBitsOut := .row [12, 12, 12] } =
      .error (.nonintegralReplication "output.width") := by decide

theorem empty_array_is_not_zero_sentinel :
    resolve { singletonParams with nBitsA := .row [], binPtA := .row [], typeA := .row [] } =
      .error .nonVectorDescriptor := by decide

theorem a_conflict_precedes_b_conflict_witness :
    resolve { singletonParams with
      nBitsA := .row [8, 8], binPtA := .row [0, 0, 0],
      nBitsB := .row [8, 8], binPtB := .row [0, 0, 0] } =
      .error (.conflictingComponents "a") := by decide

def laneTokenSummary (p : Params) : Except Issue (List (Quant × Overflow)) := do
  let result ← resolve p
  pure (match result with
    | none => []
    | some r => r.lanes.map fun l => (l.quant, l.overflow))

def carryWitnessParams : Params :=
  { singletonParams with
    nBitsA := .row [8, 8], nBitsB := .row [8, 8],
    nBitsC := .row [8, 8], quantization := .row [1, 99], overflow := .row [1, 99],
    maxFanout := 2 }

theorem later_invalid_tokens_rejected :
    laneTokenSummary carryWitnessParams = .error (.invalidSelector "overflow" 1) := by decide

def routeSummary (p : Params) : Except Issue (List (Nat × Nat × Nat) × Nat × Nat × Nat) := do
  let result ← resolve p
  pure (match result with
    | none => ([], 0, 0, 0)
    | some r => (r.lanes.map fun l => (l.portA, l.portB, l.portC),
        r.replicationA, r.replicationB, r.replicationC))

def complexWitnessParams : Params :=
  { singletonParams with
    cmplxA := true, nBitsA := .row [8, 8, 8, 8],
    nBitsB := .row [8, 8], nBitsC := .row [8, 8, 8, 8], maxFanout := 2 }

theorem complex_pairing_source_witness :
    routeSummary complexWitnessParams =
      .ok ([(0, 0, 0), (1, 0, 1), (2, 1, 2), (3, 1, 3)], 1, 1, 1) := by decide

def offReplicationWitnessParams : Params :=
  { singletonParams with
    nBitsB := .row [8, 8, 8, 8],
    nBitsC := .row [8, 8, 8, 8], maxFanout := 1 }

theorem off_replication_reuses_physical_slice :
    routeSummary offReplicationWitnessParams =
      .ok ([(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3)], 1, 1, 1) := by decide

def fractionalFanoutParams : Params :=
  { offReplicationWitnessParams with maxFanout := 3, fanoutDen := 2 }

def fanoutSummary (p : Params) : Except Issue (Nat × Nat × List Nat) := do
  let result ← resolve p
  pure (match result with
    | none => (0, 0, [])
    | some r => (r.fieldsA.length, r.enableCopies,
        r.lanes.map fun l => (l.index * p.fanoutDen) / p.maxFanout.toNat))

theorem fractional_fanout_rejected :
    resolve fractionalFanoutParams = .error .maxFanout := by decide

theorem malformed_fanout_denominator_witness :
    resolve { maskDefaults with fanoutDen := 0 } = .error .malformedResolvedArray := by decide

/-- An unbounded productive configuration class, with every word width
positive by construction. No desired output behavior occurs in its hypotheses. -/
def positiveWidthParams (w : Nat) : Params :=
  { singletonParams with
    nBitsA := .scalar (w + 1), nBitsB := .scalar (w + 1),
    nBitsC := .scalar (w + 1), nBitsOut := .scalar (w + 1) }

def positiveWidthResolved (w : Nat) : Resolved :=
  { singletonResolved with
    parameters := positiveWidthParams w,
    lanes := [⟨0, 0, 0, 0, ⟨0, w + 1, 0, 1⟩, ⟨0, w + 1, 0, 1⟩,
      ⟨0, w + 1, 0, 1⟩, w + 1, 0, true, .truncate, .wrap⟩],
    fieldsA := [⟨0, w + 1, 0, 1⟩], fieldsB := [⟨0, w + 1, 0, 1⟩],
    fieldsC := [⟨0, w + 1, 0, 1⟩] }

theorem positive_width_configuration (w : Nat) (bounded : w + 1 ≤ Casper.BusMultFamily.flintmax) :
    resolve (positiveWidthParams w) = .ok (some (positiveWidthResolved w)) := by
  have positive : (0 : Int) < (w : Int) + 1 := by omega
  have nonzero : (w : Int) + 1 ≠ 0 := by omega
  have nonzero' : (0 : Int) ≠ (w : Int) + 1 := Ne.symm nonzero
  have nonnegative : ¬ ((w : Int) + 1 < 0) := by omega
  have notNonpositive : ¬ ((w : Int) + 1 ≤ 0) := by omega
  have three : ([1, 1, 1] : List Nat).eraseDups = [1] := by decide
  have five : ([1, 1, 1, 1, 1] : List Nat).eraseDups = [1] := by decide
  simp [resolve, positiveWidthParams, positiveWidthResolved, singletonParams, singletonResolved,
    fallbackDefaults, Params.validArrays, zeroGuard, expandParameters,
    validateParameters, Params.descriptors, Casper.BusMultFamily.checkSelector,
    Casper.BusMultFamily.Matrix.isVector, Casper.BusMultFamily.Matrix.toRow,
    Params.cAlignmentDelay, Params.cReplicationDelay,
    Casper.BusMultFamily.Matrix.scalar, Casper.BusMultFamily.Matrix.row,
    Casper.BusMultFamily.Matrix.valid, Casper.BusMultFamily.Matrix.length,
    Casper.BusMultFamily.Matrix.repeatHoriz, Casper.BusMultFamily.Matrix.linear,
    Casper.BusMultFamily.componentCount, Casper.BusMultFamily.completeTriplet,
    Casper.BusMultFamily.replicateTo, Casper.BusMultFamily.Triplet.repeatHoriz,
    Casper.BusMultFamily.ceilDiv, Casper.BusMultFamily.expandFields,
    Casper.BusMultFamily.expandFieldList, Casper.BusMultFamily.optionResult,
    buildMultList, buildMultLane, buildAddList, buildAddLane, laneTokens,
    quantToken, Casper.BusMultFamily.overflowToken, portA, portB, portC,
    Params.multiplierDelay, makeResolved, positive, nonzero, nonzero', nonnegative,
    notNonpositive, three, five, bounded, show ¬ Casper.BusMultFamily.flintmax < w + 1 by omega]

theorem resolve_partition (p : Params) :
    (∃ issue, resolve p = .error issue) ∨ resolve p = .ok none ∨
      ∃ circuit, resolve p = .ok (some circuit) := by
  cases h : resolve p with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok r => cases r with
    | none => exact Or.inr (Or.inl rfl)
    | some r => exact Or.inr (Or.inr ⟨r, rfl⟩)

end Casper.BusMaddsub
