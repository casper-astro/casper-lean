import CasperLean.Blocks.SincosModel

/-!
Resolved transcription of the pinned sincos initializer requests.

The source plan retains signed integer parameters and performs no numeric
validation. The separate executable adapter checks the domain of the Lean
pipeline. Its rejection reasons are not asserted to be MATLAB/vendor errors.
The zero branch precedes function selection and numeric domain checks.
-/

namespace Casper.Blocks.SincosFamily

structure RawParameters where
  maskType : String := "sincos"
  func : String := "sine and cosine"
  negSin : String := "off"
  negCos : String := "off"
  symmetric : String := "on"
  handleSync : String := "off"
  depthBits : Int := 0
  bitWidth : Int := 16
  latency : Int := 2
  deriving DecidableEq, Repr

/-- `strcmp(value,'on')`: all other raw strings take the disabled branch. -/
def sourceFlag (value : String) : Bool := value == "on"

def flagString (value : Bool) : String := if value then "on" else "off"

def parseMode (value : String) : Option Mode :=
  if value = "sine" then some .sine
  else if value = "cosine" then some .cosine
  else if value = "sine and cosine" then some .both
  else none

structure RequestedExpression where
  waveform : Waveform
  negative : Bool
  depthBits : Int
  deriving DecidableEq, Repr

/-- Symbolic ROM request. The integer fields have not been coerced to Nat. -/
structure RequestedROM where
  name : String
  inputPort : Nat
  outputPort : Nat
  outputName : String
  expr : RequestedExpression
  width : Int
  binaryPoint : Int
  latency : Int
  deriving DecidableEq, Repr

inductive RequestedPath where
  | rom (cell : RequestedROM)
  | sync (inputPort outputPort : Nat) (latency : Int)
  deriving DecidableEq, Repr

def RequestedPath.port : RequestedPath → Nat
  | .rom r => r.outputPort
  | .sync _ outputPort _ => outputPort

structure RequestedDrawing where
  inputPorts : List Nat
  paths : List RequestedPath
  deriving DecidableEq, Repr

def sourceBase (p : RawParameters) : Nat := if sourceFlag p.handleSync then 1 else 0

def sourceOutputName (p : RawParameters) : Waveform → String
  | .sine => if sourceFlag p.negSin then "-sine" else "sine"
  | .cosine => if sourceFlag p.negCos then "-cos" else "cos"

def sourceExpression (p : RawParameters) (w : Waveform) : RequestedExpression :=
  ⟨w, (match w with | .sine => sourceFlag p.negSin | .cosine => sourceFlag p.negCos),
    p.depthBits⟩

def sourceInitVector (p : RawParameters) (w : Waveform) : String :=
  (if (sourceExpression p w).negative then "-" else "") ++
    (match w with | .sine => "sin" | .cosine => "cos") ++
    "(2*pi*(0:2^double(depth_bits)-1)/2^double(depth_bits))"

/-- Exact parameter expression strings supplied to each vendor ROM. -/
def sourceROMParameters (p : RawParameters) (w : Waveform) : List (String × String) :=
  [("depth", "2^double(depth_bits)"), ("initVector", sourceInitVector p w),
   ("latency", "double(bram_latency)"), ("n_bits", "double(bit_width)"),
   ("bin_pt", if sourceFlag p.symmetric then "double(bit_width)-2" else "double(bit_width)-1")]

def makeRequestedROM (p : RawParameters) (name : String) (w : Waveform) : RequestedROM :=
  { name := name
    inputPort := sourceBase p + 1
    outputPort := sourceBase p + 1 +
      (if w = .cosine ∧ p.func = "sine and cosine" then 1 else 0)
    outputName := sourceOutputName p w
    expr := sourceExpression p w
    width := p.bitWidth
    binaryPoint := coefficientBinPoint p.bitWidth (sourceFlag p.symmetric)
    latency := p.latency }

/-- The nonempty drawing request has no numeric validity premise. -/
def sourceDrawing (p : RawParameters) (mode : Mode) : RequestedDrawing :=
  let p := { p with func := modeName mode }
  { inputPorts := (if sourceFlag p.handleSync then [1] else []) ++ [sourceBase p + 1]
    paths := (if sourceFlag p.handleSync then [.sync 1 1 p.latency] else []) ++
      match mode with
      | .sine => [.rom (makeRequestedROM p "rom0" .sine)]
      | .cosine => [.rom (makeRequestedROM p "rom0" .cosine)]
      | .both => [.rom (makeRequestedROM p "rom0" .sine),
                  .rom (makeRequestedROM p "rom1" .cosine)] }

inductive SourcePlan where
  | maskMismatch
  | empty
  /-- An unrecognized function leaves cos_name undefined in the nonempty
  source. This classification does not claim it precedes vendor failures. -/
  | unresolvedDestination
  | drawing (request : RequestedDrawing)
  deriving DecidableEq, Repr

def sourcePlan (p : RawParameters) : SourcePlan :=
  if p.maskType ≠ "sincos" then .maskMismatch
  else if p.depthBits = 0 then .empty
  else match parseMode p.func with
    | none => .unresolvedDestination
    | some mode => .drawing (sourceDrawing p mode)

inductive AdapterError where
  | maskMismatch
  | unsupportedFunction
  | negativeDepth
  | nonpositiveWidth
  | negativeLatency
  deriving DecidableEq, Repr

inductive CheckedResult where
  | empty
  | ready (config : Config)
  | unsupported (reason : AdapterError)
  deriving DecidableEq, Repr

/-- This conversion is used only after the adapter's domain checks. -/
def resolvedConfig (p : RawParameters) (mode : Mode) : Config :=
  { mode := mode
    negSin := sourceFlag p.negSin
    negCos := sourceFlag p.negCos
    symmetric := sourceFlag p.symmetric
    handleSync := sourceFlag p.handleSync
    depthBits := p.depthBits.toNat
    bitWidth := p.bitWidth.toNat
    latency := p.latency.toNat }

/-- Checked execution domain. Numeric rejection belongs to this Lean adapter,
not to the source initializer, which forwards nonzero numeric expressions. -/
def checked (p : RawParameters) : CheckedResult :=
  if p.maskType ≠ "sincos" then .unsupported .maskMismatch
  else if p.depthBits = 0 then .empty
  else match parseMode p.func with
    | none => .unsupported .unsupportedFunction
    | some mode =>
      if p.depthBits < 0 then .unsupported .negativeDepth
      else if p.bitWidth ≤ 0 then .unsupported .nonpositiveWidth
      else if p.latency < 0 then .unsupported .negativeLatency
      else .ready (resolvedConfig p mode)

def rawOfConfig (c : Config) : RawParameters :=
  { maskType := "sincos", func := modeName c.mode
    negSin := flagString c.negSin, negCos := flagString c.negCos
    symmetric := flagString c.symmetric, handleSync := flagString c.handleSync
    depthBits := c.depthBits, bitWidth := c.bitWidth, latency := c.latency }

/-- Forget resolved ROM contents while preserving every source-requested
data-path parameter, name and port. -/
def ROM.request (r : ROM) : RequestedROM :=
  { name := r.name, inputPort := r.inputPort, outputPort := r.outputPort
    outputName := r.outputName
    expr := ⟨r.expr.waveform, r.expr.negative, r.expr.depthBits⟩
    width := r.width, binaryPoint := r.binaryPoint, latency := r.latency }

def Path.request : Path → RequestedPath
  | .rom r => .rom r.request
  | .sync inputPort outputPort latency => .sync inputPort outputPort latency

def Drawing.request (d : Drawing) : RequestedDrawing :=
  ⟨d.inputPorts, d.paths.map Path.request⟩

@[simp] theorem sourceFlag_flagString (b : Bool) : sourceFlag (flagString b) = b := by
  cases b <;> rfl

theorem sourceFlag_exact (s : String) : sourceFlag s = true ↔ s = "on" := by
  simp [sourceFlag]

@[simp] theorem parseMode_modeName (m : Mode) : parseMode (modeName m) = some m := by
  cases m <;> rfl

theorem sourcePlan_mask_priority (p : RawParameters) (h : p.maskType ≠ "sincos") :
    sourcePlan p = .maskMismatch := by
  simp [sourcePlan, h]

theorem checked_mask_priority (p : RawParameters) (h : p.maskType ≠ "sincos") :
    checked p = .unsupported .maskMismatch := by
  simp [checked, h]

theorem sourcePlan_zero_priority (p : RawParameters) (hm : p.maskType = "sincos")
    (hd : p.depthBits = 0) : sourcePlan p = .empty := by
  simp [sourcePlan, hm, hd]

theorem checked_zero_priority (p : RawParameters) (hm : p.maskType = "sincos")
    (hd : p.depthBits = 0) : checked p = .empty := by
  simp [checked, hm, hd]

/-- Width/latency may be negative and func may be invalid: zero still clears. -/
theorem zero_ignores_invalid_parameters (f : String) (width latency : Int) :
    sourcePlan { func := f, depthBits := 0, bitWidth := width, latency := latency } = .empty ∧
    checked { func := f, depthBits := 0, bitWidth := width, latency := latency } = .empty := by
  simp [sourcePlan, checked]

theorem sourcePlan_unknown_function (p : RawParameters) (hm : p.maskType = "sincos")
    (hd : p.depthBits ≠ 0) (hf : parseMode p.func = none) :
    sourcePlan p = .unresolvedDestination := by
  simp [sourcePlan, hm, hd, hf]

theorem checked_unknown_function (p : RawParameters) (hm : p.maskType = "sincos")
    (hd : p.depthBits ≠ 0) (hf : parseMode p.func = none) :
    checked p = .unsupported .unsupportedFunction := by
  simp [checked, hm, hd, hf]

/-- No width or latency condition occurs in source nonempty forwarding. -/
theorem sourcePlan_forwards_integers (p : RawParameters) (m : Mode)
    (hm : p.maskType = "sincos") (hd : p.depthBits ≠ 0)
    (hf : parseMode p.func = some m) :
    sourcePlan p = .drawing (sourceDrawing p m) := by
  simp [sourcePlan, hm, hd, hf]

theorem sourceROM_retains_parameters (p : RawParameters) (name : String) (w : Waveform) :
    (makeRequestedROM p name w).expr.depthBits = p.depthBits ∧
    (makeRequestedROM p name w).width = p.bitWidth ∧
    (makeRequestedROM p name w).latency = p.latency ∧
    (makeRequestedROM p name w).binaryPoint =
      coefficientBinPoint p.bitWidth (sourceFlag p.symmetric) := by
  simp [makeRequestedROM, sourceExpression]

theorem checked_negative_depth (p : RawParameters) (m : Mode)
    (hm : p.maskType = "sincos") (hf : parseMode p.func = some m)
    (hd : p.depthBits < 0) : checked p = .unsupported .negativeDepth := by
  have hz : p.depthBits ≠ 0 := by omega
  simp [checked, hm, hf, hz, hd]

theorem checked_nonpositive_width (p : RawParameters) (m : Mode)
    (hm : p.maskType = "sincos") (hf : parseMode p.func = some m)
    (hd : 0 < p.depthBits) (hw : p.bitWidth ≤ 0) :
    checked p = .unsupported .nonpositiveWidth := by
  have hz : p.depthBits ≠ 0 := by omega
  have hn : ¬p.depthBits < 0 := by omega
  simp [checked, hm, hf, hz, hn, hw]

theorem checked_negative_latency (p : RawParameters) (m : Mode)
    (hm : p.maskType = "sincos") (hf : parseMode p.func = some m)
    (hd : 0 < p.depthBits) (hw : 0 < p.bitWidth) (hl : p.latency < 0) :
    checked p = .unsupported .negativeLatency := by
  have hz : p.depthBits ≠ 0 := by omega
  have hn : ¬p.depthBits < 0 := by omega
  have hp : ¬p.bitWidth ≤ 0 := by omega
  simp [checked, hm, hf, hz, hn, hp, hl]

theorem checked_ready (p : RawParameters) (m : Mode)
    (hm : p.maskType = "sincos") (hf : parseMode p.func = some m)
    (hd : 0 < p.depthBits) (hw : 0 < p.bitWidth) (hl : 0 ≤ p.latency) :
    checked p = .ready (resolvedConfig p m) := by
  have hz : p.depthBits ≠ 0 := by omega
  have hn : ¬p.depthBits < 0 := by omega
  have hp : ¬p.bitWidth ≤ 0 := by omega
  have hln : ¬p.latency < 0 := by omega
  simp [checked, hm, hf, hz, hn, hp, hln]

theorem sourcePlan_empty_iff (p : RawParameters) :
    sourcePlan p = .empty ↔ p.maskType = "sincos" ∧ p.depthBits = 0 := by
  by_cases hm : p.maskType = "sincos"
  · by_cases hd : p.depthBits = 0
    · simp [sourcePlan, hm, hd]
    · cases hf : parseMode p.func <;> simp [sourcePlan, hm, hd, hf]
  · simp [sourcePlan, hm]

theorem checked_empty_iff (p : RawParameters) :
    checked p = .empty ↔ p.maskType = "sincos" ∧ p.depthBits = 0 := by
  by_cases hm : p.maskType = "sincos"
  · by_cases hd : p.depthBits = 0
    · simp [checked, hm, hd]
    · cases hf : parseMode p.func with
      | none => simp [checked, hm, hd, hf]
      | some m =>
        simp only [checked, hm, ne_eq, not_true_eq_false, ite_false, hd, hf]
        split_ifs <;> simp_all
  · simp [checked, hm]

/-- A ready result entails every model-domain condition and the exact normalized
configuration. This discharges, rather than assumes, checked-input validity. -/
theorem checked_ready_characterization (p : RawParameters) (c : Config) :
    checked p = .ready c ↔
      p.maskType = "sincos" ∧ 0 < p.depthBits ∧ 0 < p.bitWidth ∧ 0 ≤ p.latency ∧
      ∃ m, parseMode p.func = some m ∧ resolvedConfig p m = c := by
  by_cases hm : p.maskType = "sincos"
  · by_cases hd : p.depthBits = 0
    · simp [checked, hm, hd]
    · cases hf : parseMode p.func with
      | none => simp [checked, hm, hd, hf]
      | some m =>
        by_cases hdn : p.depthBits < 0
        · have hdp : ¬0 < p.depthBits := by omega
          simp [checked, hm, hd, hf, hdn, hdp]
        · have hdp : 0 < p.depthBits := by omega
          by_cases hwp : p.bitWidth ≤ 0
          · have hw : ¬0 < p.bitWidth := by omega
            simp [checked, hm, hd, hf, hdn, hwp, hw]
          · have hw : 0 < p.bitWidth := by omega
            by_cases hln : p.latency < 0
            · have hl : ¬0 ≤ p.latency := by omega
              simp [checked, hm, hd, hf, hdn, hwp, hln, hl]
            · have hl : 0 ≤ p.latency := by omega
              simp [checked, hm, hd, hf, hdn, hwp, hln, hdp, hw, hl]
  · simp [checked, hm]

@[simp] theorem resolvedConfig_rawOfConfig (c : Config) :
    resolvedConfig (rawOfConfig c) c.mode = c := by
  cases c
  simp [resolvedConfig, rawOfConfig]

/-- Parameterized legal witnesses cover every mode and all four Boolean choices,
including the smallest positive depth/width and zero latency. -/
theorem checked_rawOfConfig (c : Config) (hd : 0 < c.depthBits) (hw : 0 < c.bitWidth) :
    checked (rawOfConfig c) = .ready c := by
  have hd' : 0 < (rawOfConfig c).depthBits := by
    dsimp [rawOfConfig]
    omega
  have hw' : 0 < (rawOfConfig c).bitWidth := by
    dsimp [rawOfConfig]
    omega
  have hl' : 0 ≤ (rawOfConfig c).latency := by
    dsimp [rawOfConfig]
    omega
  have hf : parseMode (rawOfConfig c).func = some c.mode := by
    simp [rawOfConfig]
  simpa using checked_ready (rawOfConfig c) c.mode rfl hf hd' hw' hl'

theorem sourcePlan_rawOfConfig (c : Config) (hd : 0 < c.depthBits) :
    sourcePlan (rawOfConfig c) = .drawing (sourceDrawing (rawOfConfig c) c.mode) := by
  apply sourcePlan_forwards_integers
  · rfl
  · dsimp [rawOfConfig]
    omega
  · simp [rawOfConfig]

@[simp] theorem makeROM_request (c : Config) (images : Images c) (name : String) (w : Waveform) :
    (makeROM c images name w).request = makeRequestedROM (rawOfConfig c) name w := by
  cases hm : c.mode <;> cases w <;>
    simp [hm, modeName, makeROM, ROM.request, makeRequestedROM, rawOfConfig, sourceBase,
      thetaPort, inputBase, dataPort, outputName, sourceOutputName, expression,
      sourceExpression, binaryPoint]

/-- The generated executable circuit retains the exact source-requested
metadata and requested port numbers. Contents are separately resolved data. -/
theorem generate_request (c : Config) (images : Images c) (hd : 0 < c.depthBits) :
    (generate c images).request = sourceDrawing (rawOfConfig c) c.mode := by
  have hz : c.depthBits ≠ 0 := by omega
  cases hm : c.mode <;> cases hs : c.handleSync <;>
    simp [generate, hz, Drawing.request, Path.request, sourceDrawing,
      makeROM_request, rawOfConfig, sourceBase, thetaPort, inputBase, hm, hs]

theorem sourcePlan_generate_bridge (c : Config) (images : Images c) (hd : 0 < c.depthBits) :
    sourcePlan (rawOfConfig c) = .drawing (generate c images).request := by
  rw [sourcePlan_rawOfConfig c hd, generate_request c images hd]

theorem source_makeROM_shape (c : Config) (images : Images c) (name : String) (w : Waveform) :
    (makeROM c images name w).contents.length = 2 ^ c.depthBits ∧
    (makeROM c images name w).request = makeRequestedROM (rawOfConfig c) name w := by
  constructor
  · simp [makeROM]
  · exact makeROM_request c images name w

theorem cosine_contiguous_without_sync (p : RawParameters) (hs : p.handleSync ≠ "on") :
    (sourceDrawing p .cosine).paths.map RequestedPath.port = [1] := by
  simp [sourceDrawing, sourceFlag, RequestedPath.port, makeRequestedROM, sourceBase, hs, modeName]

theorem cosine_contiguous_with_sync (p : RawParameters) (hs : p.handleSync = "on") :
    (sourceDrawing p .cosine).paths.map RequestedPath.port = [1, 2] := by
  simp [sourceDrawing, sourceFlag, RequestedPath.port, makeRequestedROM, sourceBase, hs, modeName]

theorem source_default_empty : sourcePlan {} = .empty := by decide

theorem checked_default_empty : checked {} = .empty := by decide

/-- Positive-depth regression control. Only `depthBits` is overridden, so every
other field, including the pinned mask default `bram_latency = 2`, is inherited
from the `RawParameters` defaults and reaches both requested ROM latencies. -/
theorem checked_positive_depth_inherits_defaults :
    checked { depthBits := 4 } =
      .ready { mode := .both, negSin := false, negCos := false, symmetric := true,
               handleSync := false, depthBits := 4, bitWidth := 16, latency := 2 } ∧
    (sourceDrawing { depthBits := 4 } .both).paths.map
        (fun (q : RequestedPath) => match q with
          | .rom r => r.latency
          | .sync _ _ l => l) = [2, 2] := by
  constructor <;> decide

theorem source_negative_integer_forwarding_witness :
    sourcePlan { depthBits := -1, bitWidth := -3, latency := -2 } =
      .drawing (sourceDrawing { depthBits := -1, bitWidth := -3, latency := -2 } .both) ∧
    checked { depthBits := -1, bitWidth := -3, latency := -2 } =
      .unsupported .negativeDepth := by decide

theorem source_zero_invalid_function_witness :
    sourcePlan { func := "invalid", depthBits := 0, bitWidth := -1, latency := -1 } = .empty ∧
    checked { func := "invalid", depthBits := 0, bitWidth := -1, latency := -1 } = .empty := by decide

theorem source_width_one_symmetric_witness :
    checked { func := "cosine", symmetric := "on", depthBits := 1, bitWidth := 1, latency := 0 } =
      .ready { mode := .cosine, symmetric := true, depthBits := 1, bitWidth := 1, latency := 0 } ∧
    (makeRequestedROM
      { func := "cosine", symmetric := "on", depthBits := 1, bitWidth := 1, latency := 0 }
      "rom0" .cosine).binaryPoint = -1 := by decide


/-- Ordered editor operations retain every explicitly supplied parameter.
The final position vector has its own field since it is numeric. -/
structure Child where
  name : String
  reference : String
  settings : List (String × String)
  position : List Nat
  deriving DecidableEq

inductive Edit where
  | reuse (block : Child)
  | wire (src dst : String)
  deriving DecidableEq

def syncEdits : RequestedPath → List Edit
  | .rom _ => []
  | .sync i o _ =>
    [.reuse ⟨"sync_in", "built-in/inport", [("Port", toString i)], [80,70,110,90]⟩,
     .reuse ⟨"delay", "xbsIndex_r4/Delay", [("latency", "double(bram_latency)")], [190,70,230,90]⟩,
     .wire "sync_in/1" "delay/1",
     .reuse ⟨"sync_out", "built-in/outport", [("Port", toString o)], [500,70,530,90]⟩,
     .wire "delay/1" "sync_out/1"]

def outEdits : RequestedPath → List Edit
  | .sync .. => []
  | .rom r =>
    [.reuse ⟨r.outputName, "built-in/outport", [("Port", toString r.outputPort)],
      if r.expr.waveform = .sine then [500,130,530,150] else [500,190,530,210]⟩]

def romEdits (p : RawParameters) : RequestedPath → List Edit
  | .sync .. => []
  | .rom r =>
    [.reuse ⟨r.name, "xbsIndex_r4/ROM", sourceROMParameters p r.expr.waveform,
      if r.name = "rom0" then [180,120,240,160] else [180,180,240,220]⟩,
     .wire "theta/1" (r.name ++ "/1"), .wire (r.name ++ "/1") (r.outputName ++ "/1")]

def drawingEdits (p : RawParameters) (d : RequestedDrawing) : List Edit :=
  d.paths.flatMap syncEdits ++
    (d.inputPorts.getLast?.toList.map fun i =>
      .reuse ⟨"theta", "built-in/inport", [("Port", toString i)], [80,130,110,150]⟩) ++
    d.paths.flatMap outEdits ++ d.paths.flatMap (romEdits p)

def generatedNodes (es : List Edit) : List Child :=
  es.filterMap fun e => match e with | .reuse b => some b | _ => none

def generatedWires (es : List Edit) : List (String × String) :=
  es.filterMap fun e => match e with | .wire a b => some (a,b) | _ => none

/-- Independent table indexed only by selectors. It does not read the paths,
parameter renderer, port functions or generated graph. -/
def expectedEdits (p : RawParameters) (m : Mode) : List Edit :=
  let sync := p.handleSync = "on"
  let first := if sync then "2" else "1"
  let second := if sync then "3" else "2"
  let s := if p.negSin = "on" then "-sine" else "sine"
  let c := if p.negCos = "on" then "-cos" else "cos"
  let sv := (if p.negSin = "on" then "-" else "") ++
    "sin(2*pi*(0:2^double(depth_bits)-1)/2^double(depth_bits))"
  let cv := (if p.negCos = "on" then "-" else "") ++
    "cos(2*pi*(0:2^double(depth_bits)-1)/2^double(depth_bits))"
  let params := fun v =>
    [("depth", "2^double(depth_bits)"), ("initVector", v), ("latency", "double(bram_latency)"),
     ("n_bits", "double(bit_width)"),
     ("bin_pt", if p.symmetric = "on" then "double(bit_width)-2" else "double(bit_width)-1")]
  let pre : List Edit := if sync then
    [.reuse ⟨"sync_in", "built-in/inport", [("Port","1")], [80,70,110,90]⟩,
     .reuse ⟨"delay", "xbsIndex_r4/Delay", [("latency","double(bram_latency)")], [190,70,230,90]⟩,
     .wire "sync_in/1" "delay/1",
     .reuse ⟨"sync_out", "built-in/outport", [("Port","1")], [500,70,530,90]⟩,
     .wire "delay/1" "sync_out/1"] else []
  let so := Edit.reuse ⟨s, "built-in/outport", [("Port",first)], [500,130,530,150]⟩
  let co := fun port => Edit.reuse ⟨c, "built-in/outport", [("Port",port)], [500,190,530,210]⟩
  let rom := fun v => Edit.reuse ⟨"rom0", "xbsIndex_r4/ROM", params v, [180,120,240,160]⟩
  pre ++ [.reuse ⟨"theta", "built-in/inport", [("Port",first)], [80,130,110,150]⟩] ++
    match m with
    | .sine => [so, rom sv, .wire "theta/1" "rom0/1", .wire "rom0/1" (s ++ "/1")]
    | .cosine => [co first, rom cv, .wire "theta/1" "rom0/1", .wire "rom0/1" (c ++ "/1")]
    | .both => [so, co second, rom sv, .wire "theta/1" "rom0/1", .wire "rom0/1" (s ++ "/1"),
        .reuse ⟨"rom1", "xbsIndex_r4/ROM", params cv, [180,180,240,220]⟩,
        .wire "theta/1" "rom1/1", .wire "rom1/1" (c ++ "/1")]

theorem rom_parameter_contract (p : RawParameters) (w : Waveform) :
    sourceROMParameters p w =
      [("depth", "2^double(depth_bits)"),
       ("initVector", (if (if w = .sine then p.negSin else p.negCos) = "on" then "-" else "") ++
        (if w = .sine then "sin" else "cos") ++ "(2*pi*(0:2^double(depth_bits)-1)/2^double(depth_bits))"),
       ("latency", "double(bram_latency)"), ("n_bits", "double(bit_width)"),
       ("bin_pt", if p.symmetric = "on" then "double(bit_width)-2" else "double(bit_width)-1")] := by
  cases w <;> simp [sourceROMParameters, sourceInitVector, sourceExpression, sourceFlag]

theorem source_graph_exact (p : RawParameters) (m : Mode) :
    drawingEdits p (sourceDrawing p m) = expectedEdits p m := by
  cases m <;> by_cases h : p.handleSync = "on" <;>
    simp [drawingEdits, sourceDrawing, sourceBase, sourceFlag, h, makeRequestedROM,
      modeName, sourceExpression, sourceOutputName, romEdits, outEdits, syncEdits,
      rom_parameter_contract, expectedEdits, String.append_assoc,
      show Nat.repr 1 = "1" by decide, show Nat.repr 2 = "2" by decide,
      show Nat.repr 3 = "3" by decide]

theorem node_inventory (es : List Edit) :
    generatedNodes es = es.filterMap (fun e => match e with
      | .wire .. => none | .reuse b => some b) := by
  unfold generatedNodes
  congr 1
  funext e; cases e <;> rfl

theorem wire_inventory (es : List Edit) :
    generatedWires es = es.filterMap (fun e => match e with
      | .reuse _ => none | .wire a b => some (a,b)) := by
  unfold generatedWires
  congr 1
  funext e; cases e <;> rfl

theorem generated_graph_exact (c : Config) (images : Images c) :
    drawingEdits (rawOfConfig c) (generate c images).request =
      if c.depthBits = 0 then [] else expectedEdits (rawOfConfig c) c.mode := by
  split
  · rename_i h; rw [generate_zero c images h]; rfl
  · rename_i h
    rw [generate_request c images (Nat.pos_of_ne_zero h), source_graph_exact]

theorem generated_inventory (c : Config) (images : Images c) (hd : 0 < c.depthBits) :
    let es := drawingEdits (rawOfConfig c) (generate c images).request
    let spec := expectedEdits (rawOfConfig c) c.mode
    generatedNodes es = spec.filterMap (fun e => match e with
      | .wire .. => none | .reuse b => some b) ∧
    generatedWires es = spec.filterMap (fun e => match e with
      | .reuse _ => none | .wire a b => some (a,b)) := by
  dsimp only
  simp only [generated_graph_exact, Nat.ne_of_gt hd, ite_false]
  exact ⟨node_inventory _, wire_inventory _⟩

/- Evaluated MATLAB values. Dimensions are MATLAB sizes (at least two
axes, trailing singleton axes suppressed). Elements are in column-major
order, with values already rounded to their source class. -/
inductive MClass where
  | double | single | logical | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  | char | cell
  deriving DecidableEq

inductive Component where
  | finite (q : Rat)
  | nan | posInf | negInf
  deriving DecidableEq

structure Scalar where
  re : Component
  im : Component := .finite 0
  deriving DecidableEq

def componentEq (nanEqual : Bool) (a b : Component) : Bool :=
  decide (a = b) && (nanEqual || decide (a ≠ .nan))

def scalarEq (nanEqual : Bool) (a b : Scalar) : Bool :=
  componentEq nanEqual a.re b.re && componentEq nanEqual a.im b.im

def utf16 (s : String) : List UInt16 :=
  s.toList.flatMap fun ch =>
    let n := ch.toNat
    if n < 65536 then [n.toUInt16] else
      [(55296 + (n - 65536) / 1024).toUInt16, (56320 + (n - 65536) % 1024).toUInt16]

inductive MValue where
  | array (cls : MClass) (dims : List Nat) (values : List Scalar)
  | cell (dims : List Nat) (values : List MValue)

def MValue.tag : MValue → MClass
  | .array cls _ _ => cls
  | .cell .. => .cell

def MValue.shape : MValue → List Nat
  | .array _ d _ | .cell d _ => d

def charUnits (units : List UInt16) : MValue :=
  .array .char (if units.isEmpty then [0, 0] else [1, units.length])
    (units.map fun u => ⟨.finite u.toNat, .finite 0⟩)

def chars (s : String) : MValue := charUnits (utf16 s)

def number (cls : MClass) (q : Rat) : MValue :=
  .array cls [1, 1] [⟨.finite q, .finite 0⟩]

def nanValue : MValue := .array .double [1, 1] [⟨.nan, .finite 0⟩]

def cellRow (xs : List MValue) : MValue :=
  .cell (if xs.isEmpty then [0, 0] else [1, xs.length]) xs

mutual
  def compareValue (typed nanEqual : Bool) : MValue → MValue → Bool
    | .array ca da a, .array cb db b =>
        (!typed || ca == cb) && da == db && a.length == b.length &&
          (a.zipWith (scalarEq nanEqual) b).all id
    | .cell da a, .cell db b => da == db && compareCells typed nanEqual a b
    | _, _ => false
  def compareCells (typed nanEqual : Bool) : List MValue → List MValue → Bool
    | [], [] => true
    | a :: as, b :: bs => compareValue typed nanEqual a b && compareCells typed nanEqual as bs
    | _, _ => false
end

def isequal := compareValue false false
def isequaln := compareValue false true
def sameValues := compareValue true true

theorem typed_array_contract (a b : MClass) (da db : List Nat) (xs ys : List Scalar) :
    sameValues (.array a da xs) (.array b db ys) =
      (a == b && da == db && xs.length == ys.length &&
        (xs.zipWith (scalarEq true) ys).all id) := by
  simp [sameValues, compareValue]

theorem typed_cell_contract (da db : List Nat) (x y : MValue) (xs ys : List MValue) :
    sameValues (.cell da (x :: xs)) (.cell db (y :: ys)) =
      (da == db && (sameValues x y && compareCells true true xs ys)) := by
  rw [sameValues, compareValue, compareCells]

theorem numeric_singleton_contract (a b : MClass) (q : Rat) :
    isequal (number a q) (number b q) = true ∧
    isequaln (number a q) (number b q) = true ∧
    sameValues (number a q) (number b q) = (a == b) := by
  simp [isequal, isequaln, sameValues, number, compareValue, scalarEq, componentEq,
    List.zipWith]

theorem empty_shapes (a b : MClass) (da db : List Nat) :
    isequaln (.array a da []) (.array b db []) = (da == db) ∧
    isequal (.array a da []) (.array b db []) = (da == db) ∧
    sameValues (.array a da []) (.array b db []) = (a == b && da == db) := by
  simp [isequal, isequaln, sameValues, compareValue]

theorem utf16_and_nan :
    utf16 "a𝄞" = [97, 55348, 56606] ∧
    isequal (chars "𝄞") (.array .uint16 [1,2]
      [⟨.finite 55348, .finite 0⟩, ⟨.finite 56606, .finite 0⟩]) = true ∧
    isequal nanValue nanValue = false ∧ isequaln nanValue nanValue = true ∧
    sameValues (cellRow [nanValue]) (cellRow [nanValue]) = true ∧
    sameValues (cellRow [cellRow [chars "A"]]) (cellRow [cellRow [number .uint8 65]]) = false ∧
    isequaln (number .double 1) (.array .single [1,1] [⟨.finite 1, .finite 2⟩]) = false := by
  decide

/-- A name match requires a character vector. Values, even identical strings,
do not participate. A trailing unpaired name is outside the pair domain. -/
def firstValue (name : String) : List MValue → Option MValue
  | key :: value :: rest =>
    if sameValues key (chars name) then some value else firstValue name rest
  | _ => none

/- Fallback is read from the very same alternating list. Only the first
defaults cell is expanded. An ill-typed fallback models a failed expansion. -/
mutual
  def getVar (name : String) (args : List MValue) : Option MValue :=
    match firstValue name args with
    | some v => some v
    | none => fallbackVar name args
  def fallbackVar (name : String) : List MValue → Option MValue
    | key :: value :: rest =>
      if sameValues key (chars "defaults") then
        match value with
        | .cell _ contents => getVar name contents
        | _ => none
      else fallbackVar name rest
    | _ => some nanValue
end

theorem first_key_wins (v w : MValue) (xs : List MValue) :
    getVar "func" (chars "other" :: chars "func" :: chars "func" :: v ::
      chars "func" :: w :: xs) = some v := by rw [getVar]; rfl

theorem recursive_defaults (name : String) (xs ys : List MValue)
    (h : firstValue name (chars "defaults" :: cellRow xs :: ys) = none) :
    getVar name (chars "defaults" :: cellRow xs :: ys) = getVar name xs := by
  rw [getVar, h]; simp only [fallbackVar, cellRow]; rfl

theorem nested_default_example (v w : MValue) :
    getVar "func" [chars "other", chars "defaults", chars "defaults",
      cellRow [chars "defaults", cellRow [chars "func", v]],
      chars "defaults", cellRow [chars "func", w]] = some v ∧
    getVar "func" [chars "defaults", cellRow [chars "func", v], chars "func", w] = some w ∧
    getVar "func" [chars "defaults", cellRow []] = some nanValue := by
  have hd : sameValues (chars "defaults") (chars "defaults") = true := by decide
  have hf : sameValues (chars "defaults") (chars "func") = false := by decide
  have hh : sameValues (chars "other") (chars "func") = false := by decide
  have he : sameValues (chars "func") (chars "func") = true := by decide
  simp only [getVar, firstValue, fallbackVar, cellRow, hd, hf, hh, he, Bool.false_eq_true, ite_false, ite_true, and_self]
  rw [fallbackVar]; simp only [getVar, firstValue, fallbackVar, hd, hf, he, Bool.false_eq_true, ite_false, ite_true, and_true]
  all_goals simp [chars, charUnits]
  decide

abbrev Fields := List (MValue × MValue)

/-- setfield overwrites on duplicate names. Lookup order in get_var is different. -/
def fieldsOf : List MValue → Fields
  | key :: value :: rest =>
    let later := fieldsOf rest
    if later.any (fun f => sameValues key f.1) then later else (key, value) :: later
  | _ => []

def fieldsMatch (eq : MValue → MValue → Bool) (a b : Fields) : Bool :=
  a.length == b.length && a.all fun f =>
    b.any fun g => sameValues f.1 g.1 && eq f.2 g.2

def emptyArray : MValue := .array .double [0, 0] []

structure UserData where
  scalarStruct : Bool := true
  state : Option MValue := none
  parameters : Option Fields := none
  version : Option MValue := none
  snapshot : Option MValue := none

def invalidate (u : UserData) : UserData :=
  if u.scalarStruct && u.parameters.isSome &&
      u.state.any (fun s => !(s.shape.contains 0)) then
    { u with state := some emptyArray }
  else u

theorem invalidate_exact (u : UserData) :
    invalidate u = if u.scalarStruct ∧ u.parameters.isSome = true ∧
      u.state.any (fun s => !(s.shape.contains 0)) = true then
        { u with state := some (.array .double [0,0] []) } else u := by
  simp [invalidate, emptyArray, and_assoc]

/-- A deterministic legacy hash is a parameter. No injectivity is assumed. -/
abbrev HashCell := MValue → UInt32

def hashValue (hash : HashCell) (key : MValue) : MValue :=
  number .uint32 (hash key).toNat

def sameState (hash : HashCell) (u : UserData) (args : List MValue) : Bool :=
  let key := cellRow args
  u.scalarStruct && u.version.any (fun v => isequal v (number .double 3)) &&
    u.state.any (fun s => !(s.shape.contains 0) && isequal s (hashValue hash key)) &&
    u.snapshot.any (fun old => sameValues old key)

theorem version_three_hit (hash : HashCell) (u : UserData) (args : List MValue) :
    sameState hash u args = true ↔ u.scalarStruct = true ∧
    u.version.any (fun v => isequal v (number .double 3)) = true ∧
    u.state.any (fun s => !(s.shape.contains 0) && isequal s
      (number .uint32 (hash (cellRow args)).toNat)) = true ∧
    u.snapshot.any (fun old => sameValues old (cellRow args)) = true := by
  simp [sameState, hashValue, and_assoc]

theorem invalidated_miss (hash : HashCell) (u : UserData) (args : List MValue)
    (h : u.parameters.isSome) : sameState hash (invalidate u) args = false := by
  cases u with
  | mk scalar state params version snapshot =>
    cases scalar <;> cases state with
    | none => simp [invalidate, sameState]
    | some s =>
      cases he : s.shape.contains 0 <;>
        simp_all [invalidate, sameState, emptyArray, MValue.shape]

def optEq (cmp : α → α → Bool) : Option α → Option α → Bool
  | some a, some b => cmp a b
  | none, none => true
  | _, _ => false

def structEqN (a b : UserData) : Bool :=
  a.scalarStruct && b.scalarStruct && optEq isequaln a.state b.state &&
    optEq (fieldsMatch isequaln) a.parameters b.parameters &&
    optEq isequaln a.version b.version && optEq isequaln a.snapshot b.snapshot

def savedData (hash : HashCell) (library : Bool) (key : MValue) (args : List MValue) : UserData :=
  if library then { state := some emptyArray, parameters := some (fieldsOf args) }
  else { state := some (hashValue hash key), parameters := some (fieldsOf args),
         version := some (number .double 3), snapshot := some key }

inductive SaveResult where
  | odd | skip | evaluationError
  | write (data : UserData) (persistent : Bool)

/-- Empty evaluated parameters with nonempty mask text must resolve to an
empty value. The supplied predicate represents the result of that check. -/
def emptyChecks (ok : MValue → Bool) : List MValue → Bool
  | key :: v :: xs => (!(v.shape.contains 0) || ok key) && emptyChecks ok xs
  | _ => true

def saveState (hash : HashCell) (library persistent : Bool) (previous : UserData)
    (ok : MValue → Bool) (input : List MValue) : SaveResult :=
  let (separate, key, parts, args) := match input with
    | .cell d xs :: rest => (true, MValue.cell d xs, xs, rest)
    | _ => (false, cellRow input, input, input)
  let next := savedData hash library key args
  if args.length % 2 ≠ 0 then .odd
  else if separate && persistent && structEqN previous next then
    if !emptyChecks ok parts then .evaluationError
    else if sameState hash previous parts &&
        optEq (fieldsMatch (fun x y => x.tag == y.tag)) previous.parameters next.parameters
      then .skip else .write next true
  else .write next true

theorem separate_key_contract (hash : HashCell) (lib persist : Bool) (old : UserData)
    (ok : MValue → Bool) (d : List Nat) (xs args : List MValue) :
    saveState hash lib persist old ok (.cell d xs :: args) =
      let next := savedData hash lib (.cell d xs) args
      if args.length % 2 ≠ 0 then .odd
      else if persist && structEqN old next then
        if !emptyChecks ok xs then .evaluationError
        else if sameState hash old xs &&
            optEq (fieldsMatch (fun x y => x.tag == y.tag)) old.parameters next.parameters
          then .skip else .write next true
      else .write next true := by simp [saveState]

theorem saved_snapshot (hash : HashCell) (key : MValue) (args : List MValue) :
    savedData hash false key args =
      { state := some (number .uint32 (hash key).toNat), parameters := some (fieldsOf args),
        version := some (number .double 3), snapshot := some key } ∧
    savedData hash true key args =
      { state := some emptyArray, parameters := some (fieldsOf args) } := ⟨rfl, rfl⟩

theorem collision_and_class_change :
    let old := savedData (fun _ => 7) false (cellRow [chars "k", number .uint8 1])
      [chars "a", number .double 1]
    sameState (fun _ => 7) old [chars "k", number .double 1] = false ∧
    saveState (fun _ => 7) false true old (fun _ => true)
      [cellRow [chars "k", number .uint8 1], chars "a", number .double 1] = .skip ∧
    saveState (fun _ => 7) false true old (fun _ => true)
      [cellRow [chars "k", number .uint8 1], chars "a", number .single 1] =
        .write (savedData (fun _ => 7) false (cellRow [chars "k", number .uint8 1])
          [chars "a", number .single 1]) true := by
  exact ⟨rfl, rfl, rfl⟩

/-- Resolved callback values retain the three evaluated scalar classes.
Default mask expressions evaluate as doubles. -/
structure InputClasses where
  depth : MClass := .double
  width : MClass := .double
  latency : MClass := .double

def callbackArgs (p : RawParameters) (k : InputClasses) : List MValue :=
  [chars "func", chars p.func, chars "neg_sin", chars p.negSin,
   chars "neg_cos", chars p.negCos, chars "symmetric", chars p.symmetric,
   chars "handle_sync", chars p.handleSync, chars "depth_bits", number k.depth p.depthBits,
   chars "bit_width", number k.width p.bitWidth, chars "bram_latency", number k.latency p.latency]

def stateArgs (p : RawParameters) (k : InputClasses) : List MValue :=
  chars "defaults" :: cellRow [] :: callbackArgs p k

def lookupOrder : List String :=
  ["func", "neg_sin", "neg_cos", "bit_width", "symmetric", "bram_latency", "depth_bits", "handle_sync"]

theorem callback_serialization (p : RawParameters) (k : InputClasses) :
    stateArgs p k =
      [chars "defaults", .cell [0,0] [], chars "func", chars p.func, chars "neg_sin", chars p.negSin,
       chars "neg_cos", chars p.negCos, chars "symmetric", chars p.symmetric,
       chars "handle_sync", chars p.handleSync, chars "depth_bits", number k.depth p.depthBits,
       chars "bit_width", number k.width p.bitWidth, chars "bram_latency", number k.latency p.latency] := rfl

theorem mask_defaults :
    ({} : RawParameters) = ⟨"sincos", "sine and cosine", "off", "off", "on", "off", 0, 16, 2⟩ ∧
    ({} : Config) = ⟨.both, false, false, true, false, 0, 16, 2⟩ ∧
    ({} : InputClasses) = ⟨.double, .double, .double⟩ := ⟨rfl, rfl, rfl⟩

theorem callback_lookup (p : RawParameters) (k : InputClasses) :
    lookupOrder.map (fun name => getVar name (stateArgs p k)) =
      [some (chars p.func), some (chars p.negSin), some (chars p.negCos),
       some (number k.width p.bitWidth), some (chars p.symmetric), some (number k.latency p.latency),
       some (number k.depth p.depthBits), some (chars p.handleSync)] := by
  simp only [lookupOrder, List.map_cons, List.map_nil, getVar]
  rfl

theorem ordinary_save (hash : HashCell) (lib persist : Bool) (old : UserData)
    (ok : MValue → Bool) (p : RawParameters) (k : InputClasses) :
    saveState hash lib persist old ok (stateArgs p k) =
      .write (savedData hash lib (cellRow (stateArgs p k)) (stateArgs p k)) true := by
  simp [saveState, stateArgs, callbackArgs, chars, charUnits]

/-- Each hit is a resolved find_system candidate. Source has already been
selected from the link status, ancestor/reference or built-in block type. -/
structure Hit where
  parent : String
  name : String
  isBlock : Bool
  handle : Nat
  source : String

inductive Action where
  | add (path : String) (b : Child)
  | update (handle : Nat) (b : Child)
  | replace (handle : Nat) (path : String) (b : Child)
  | multiple
  deriving DecidableEq

def directHits (parent : String) (b : Child) (hits : List Hit) : List Hit :=
  hits.filter fun h => h.isBlock && h.name == b.name && h.parent == parent

def reuse (parent : String) (force : Bool) (hits : List Hit) (b : Child) : Action :=
  let path := parent ++ "/" ++ String.ofList (b.name.toList.flatMap fun ch => if ch = '/' then ['/', '/'] else [ch])
  match directHits parent b hits with
  | [] => .add path b
  | h :: rest =>
    if rest.any (fun other => other.handle != h.handle) then .multiple
    else if (String.ofList (h.source.toList.map fun ch => if ch.toNat = 10 then ' ' else ch)).toList.map Char.toLower == b.reference.toList.map Char.toLower || force then
      .update h.handle b
    else .replace h.handle path b

theorem reuse_contract (parent : String) (force : Bool) (hits : List Hit) (b : Child) :
    reuse parent force hits b =
      let path := parent ++ "/" ++ String.ofList (b.name.toList.flatMap fun ch => if ch = '/' then ['/', '/'] else [ch])
      match hits.filter (fun h => h.isBlock && h.name == b.name && h.parent == parent) with
      | [] => .add path b
      | h :: rest =>
        if rest.any (fun x => x.handle != h.handle) then .multiple
        else if (String.ofList (h.source.toList.map fun ch => if ch.toNat = 10 then ' ' else ch)).toList.map Char.toLower == b.reference.toList.map Char.toLower || force then
          .update h.handle b
        else .replace h.handle path b := by
  unfold reuse directHits
  split <;> rfl

theorem reuse_cases :
    let b : Child := ⟨"a/b", "built-in/inport", [("Port","1")], [80,70,110,90]⟩
    let h : Hit := ⟨"top", "a/b", true, 99, "built-in/Inport"⟩
    let wrong := { h with source := "other" }
    reuse "top" false [{ h with parent := "" }, { h with isBlock := false }] b =
        .add "top/a//b" b ∧
    reuse "top" false [h,h] b = .update 99 b ∧
    reuse "top" false [wrong] b = .replace 99 "top/a//b" b ∧
    reuse "top" true [wrong] b = .update 99 b ∧
    reuse "top" true [h, {h with handle := 100}] b = .multiple := by decide

inductive Event where
  | checkMask | mismatch | munge (library : Bool) (args : List MValue)
  | lookup (name : String) (value : Option MValue)
  | expire (data : UserData) | deleteLines | clean | annotate (text : String)
  | applyEdit (edit : Edit) | save (result : SaveResult) | unresolved

def redraw (p : RawParameters) (k : InputClasses) (hash : HashCell) (lib persist : Bool)
    (old : UserData) : List Event :=
  let expired := invalidate old
  let args := stateArgs p k
  let save := Event.save (saveState hash lib persist expired (fun _ => true) args)
  match sourcePlan p with
  | .maskMismatch => [.checkMask, .mismatch]
  | plan =>
    [.checkMask, .munge lib (callbackArgs p k)] ++
    lookupOrder.map (fun n => .lookup n (getVar n args)) ++ [.expire expired, .deleteLines] ++
    match plan with
    | .empty => [.clean, save]
    | .drawing d => (drawingEdits p d).map Event.applyEdit ++ [.clean, .annotate "", save]
    | _ => [.unresolved]

theorem redraw_contract (p : RawParameters) (k : InputClasses) (hash : HashCell)
    (lib persist : Bool) (old : UserData) :
    let args := stateArgs p k
    let start : List Event := [.checkMask, .munge lib (callbackArgs p k)] ++
      ["func", "neg_sin", "neg_cos", "bit_width", "symmetric", "bram_latency", "depth_bits",
        "handle_sync"].map (fun n => .lookup n (getVar n args)) ++ [.expire (invalidate old), .deleteLines]
    let save := Event.save (.write (savedData hash lib (cellRow args) args) true)
    redraw p k hash lib persist old =
      if p.maskType ≠ "sincos" then [.checkMask, .mismatch]
      else if p.depthBits = 0 then start ++ [.clean, save]
      else match parseMode p.func with
        | none => start ++ [.unresolved]
        | some m => start ++ ((expectedEdits p m).map Event.applyEdit ++ [.clean, .annotate "", save]) := by
  dsimp only
  by_cases hm : p.maskType = "sincos"
  · by_cases hd : p.depthBits = 0
    · simp [redraw, sourcePlan, hm, hd, ordinary_save, lookupOrder]
    · cases hf : parseMode p.func <;>
        simp [redraw, sourcePlan, hm, hd, hf, ordinary_save, lookupOrder, source_graph_exact]
  · simp [redraw, sourcePlan, hm]

/-- Unlike the typed snapshot test, the two MATLAB predicates on numeric,
logical and character arrays do not compare class tags. -/
theorem array_equality_contract (a b : MClass) (da db : List Nat) (xs ys : List Scalar) :
    isequal (.array a da xs) (.array b db ys) =
      (da == db && xs.length == ys.length && (xs.zipWith (scalarEq false) ys).all id) ∧
    isequaln (.array a da xs) (.array b db ys) =
      (da == db && xs.length == ys.length && (xs.zipWith (scalarEq true) ys).all id) := by
  simp [isequal, isequaln, compareValue]

theorem complex_singleton (a b : MClass) (q i : Rat) :
    isequal (number a q) (.array b [1,1] [⟨.finite q, .finite i⟩]) = decide (0 = i) ∧
    isequaln (number a q) (.array b [1,1] [⟨.finite q, .finite i⟩]) = decide (0 = i) := by
  simp [isequal, isequaln, number, compareValue, scalarEq, componentEq, List.zipWith]

theorem empty_cell_shapes (da db : List Nat) :
    sameValues (.cell da []) (.cell db []) = (da == db) ∧
    isequaln (.cell da []) (.cell db []) = (da == db) ∧
    isequal (.cell da []) (.cell db []) = (da == db) := by
  simp [sameValues, isequaln, isequal, compareValue, compareCells]

theorem typed_snapshot_required (hash : HashCell) (u : UserData) (args : List MValue)
    (miss : u.snapshot.any (fun old => sameValues old (cellRow args)) = false) :
    sameState hash u args = false := by simp [sameState, miss]

theorem version_class_and_shape :
    let u : UserData := { state := some (number .uint32 7), version := some (charUnits [3]),
                          snapshot := some (cellRow [chars "name", nanValue]) }
    let args := [chars "name", nanValue]
    sameState (fun _ => 7) u args = true ∧
    sameState (fun _ => 7) {u with version := some (number .int16 3)} args = true ∧
    sameState (fun _ => 7) {u with version := some (number .double 2)} args = false ∧
    sameState (fun _ => 8) u args = false ∧
    sameState (fun _ => 7) {u with snapshot := some (.cell [2,1] args)} args = false ∧
    sameState (fun _ => 7) {u with version := none} args = false := by decide

/-- Repeated setfield calls retain exactly the final value, including its class.
The intervening field also survives. -/
theorem duplicate_parameter_last_wins (first last other : MValue) :
    fieldsOf [chars "bit_width", first, chars "func", other, chars "bit_width", last] =
      [(chars "func", other), (chars "bit_width", last)] ∧
    fieldsOf [chars "bit_width", first, chars "bit_width", last] =
      [(chars "bit_width", last)] := ⟨rfl, rfl⟩

/-- For a single field with the same name, whole-struct equality still tests
the field's value, including nested cells. -/
theorem parameter_values_compared (x y : MValue) :
    structEqN { parameters := some [(chars "a", x)] }
      { parameters := some [(chars "a", y)] } = isequaln x y := by
  have h : sameValues (chars "a") (chars "a") = true := by decide
  simp [structEqN, optEq, fieldsMatch, h]

/-- Holding the drawing key, hash and class fixed isolates a value-only edit. -/
theorem changed_parameter_requires_write :
    let key := cellRow [chars "depth_bits", number .double 4]
    let args := fun n => [chars "bit_width", number .double n]
    let old := savedData (fun _ => 7) false key (args 10)
    let next := savedData (fun _ => 7) false key (args 11)
    let save := fun n => saveState (fun _ => 7) false true old (fun _ => true) (key :: args n)
    structEqN old next = false ∧ save 10 = .skip ∧ save 11 = .write next true :=
  ⟨rfl, rfl, rfl⟩

/-- Even an exact persistent hit must validate the empty evaluated key field
before it can skip the write. -/
theorem empty_parameter_requires_validation :
    let key := cellRow [chars "depth_bits", emptyArray]
    let args := [chars "bit_width", number .double 16]
    let old := savedData (fun _ => 7) false key args
    let save := fun ok => saveState (fun _ => 7) false true old ok (key :: args)
    save (fun _ => false) = .evaluationError ∧ save (fun _ => true) = .skip :=
  ⟨rfl, rfl⟩

theorem opposite_infinities_distinct (nanEqual : Bool) :
    let neg := MValue.array .double [1,1] [⟨.negInf, .finite 0⟩]
    let pos := MValue.array .double [1,1] [⟨.posInf, .finite 0⟩]
    componentEq nanEqual .negInf .posInf = false ∧
    componentEq nanEqual .posInf .negInf = false ∧
    isequal neg pos = false ∧ isequaln neg pos = false ∧ sameValues neg pos = false := by
  cases nanEqual <;> decide

end Casper.Blocks.SincosFamily
