import CasperLean.Blocks.CmultFamilyArithmetic
import Lean.Elab.Tactic.Omega

/-!
Resolved scalar configuration and source construction inventory for the exact
catalog entry `casper_library_multipliers/cmult`, mlib_devel
`6989d899ee09873333fdad1b6c182869bcfa027f`.

`sourceFront` follows the initializer's own ordered tests. `adapt` is a separate
checked adapter to the executable primitive model; an adapter boundary must not
be reported as an error that the MATLAB initializer itself checks. Raw MATLAB
expression evaluation, string-to-radio resolution, and vendor elaboration are
separate correspondence boundaries. In particular, all raw numeric parameters
are signed integers, including widths and latencies.
-/

namespace Casper.CmultFamily

structure Params where
  nBitsA : Int
  binPtA : Int
  nBitsB : Int
  binPtB : Int
  nBitsAb : Int
  binPtAb : Int
  quantization : Quant
  overflow : Overflow
  conjugated : Bool
  async : Bool
  pipelinedEnable : Bool
  floatingPoint : Bool
  floatType : Int
  expWidth : Int
  fracWidth : Int
  inLatency : Int
  multLatency : Int
  addLatency : Int
  convLatency : Int
  pipelineCmultEn : Bool
  pipelineLatency : Int
  multiplierImplementation : String
  deriving DecidableEq, Repr

/-- Exact raw fallback tokens; notably `float_type` is a string here, whereas
the initializer's switch uses resolved numeric selectors 1 and 2. -/
def fallbackTokens : List (String × String) :=
  [("n_bits_a", "18"), ("bin_pt_a", "17"),
   ("n_bits_b", "18"), ("bin_pt_b", "17"),
   ("n_bits_ab", "37"), ("bin_pt_ab", "14"),
   ("quantization", "Truncate"), ("overflow", "Wrap"),
   ("floating_point", "0"), ("float_type", "single"),
   ("exp_width", "8"), ("frac_width", "24"),
   ("mult_latency", "3"), ("add_latency", "1"),
   ("conv_latency", "1"), ("in_latency", "0"),
   ("pipeline_cmult_en", "off"), ("pipeline_latency", "2"),
   ("conjugated", "off"), ("async", "off"),
   ("pipelined_enable", "on"),
   ("multiplier_implementation", "behavioral HDL"),
   ("reg_retiming", "on"), ("draw_version", "4")]

/-- Raw values of every actual mask parameter at SID 139. -/
def maskTokens : List (String × String) :=
  [("n_bits_a", "0"), ("bin_pt_a", "17"),
   ("n_bits_b", "18"), ("bin_pt_b", "17"),
   ("n_bits_ab", "37"), ("bin_pt_ab", "14"),
   ("quantization", "Truncate"), ("overflow", "Wrap"),
   ("conjugated", "off"), ("async", "off"),
   ("pipelined_enable", "on"), ("floating_point", "off"),
   ("float_type", "single"), ("exp_width", "8"), ("frac_width", "24"),
   ("in_latency", "0"), ("mult_latency", "3"), ("add_latency", "1"),
   ("conv_latency", "1"), ("pipeline_cmult_en", "off"),
   ("pipeline_latency", "0"),
   ("multiplier_implementation", "behavioral HDL")]

/-- Normalized scalar representative of the fallback settings. Selector 1
represents a separately resolved `single` selection, not a proof that the raw
fallback string matches numeric case 1 in MATLAB. Floating is off here. -/
def fallbackDefaults : Params :=
  { nBitsA := 18, binPtA := 17, nBitsB := 18, binPtB := 17,
    nBitsAb := 37, binPtAb := 14, quantization := .truncate, overflow := .wrap,
    conjugated := false, async := false, pipelinedEnable := true,
    floatingPoint := false, floatType := 1, expWidth := 8, fracWidth := 24,
    inLatency := 0, multLatency := 3, addLatency := 1, convLatency := 1,
    pipelineCmultEn := false, pipelineLatency := 2,
    multiplierImplementation := "behavioral HDL" }

def maskDefaults : Params :=
  { fallbackDefaults with nBitsA := 0, pipelineLatency := 0 }

/-! ### Checked link from raw tokens to the normalized defaults

`parseTokens` is a small, explicit reader for the literal token lists above.
Numeric tokens are optionally negative decimal integers; switch tokens are
`on`/`off` (the fallback's `floating_point` is the numeric `0`/`1`); the
radio selector `float_type` resolves `single`/`custom` to 1/2; popup tokens
use the exact mask option text. Keys absent from `Params` (the fallback's
`reg_retiming`) are ignored. This proves the transcription of `maskDefaults`
and `fallbackDefaults` from the token lists, not MATLAB evaluation. -/

/-- Characters of a token, read with raw byte positions. At most `fuel`
characters are read; a longer token is rejected. -/
def tokenChars (s : String) : Nat → String.Pos.Raw → Option (List Char)
  | 0, pos => if String.Pos.Raw.atEnd s pos then some [] else none
  | fuel + 1, pos =>
      if String.Pos.Raw.atEnd s pos then some []
      else (tokenChars s fuel (String.Pos.Raw.next s pos)).map
        (fun rest => String.Pos.Raw.get s pos :: rest)

def decimalValue : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
      if c.isDigit then decimalValue cs (10 * acc + (c.toNat - '0'.toNat)) else none

def parseIntToken (s : String) : Option Int :=
  match tokenChars s 32 0 with
  | some ('-' :: d :: ds) => (decimalValue (d :: ds) 0).map (fun n => -(n : Int))
  | some (d :: ds) => (decimalValue (d :: ds) 0).map (fun n => (n : Int))
  | _ => none

def parseSwitchToken (s : String) : Option Bool :=
  if s = "on" then some true else if s = "off" then some false else none

def parseFlagToken (s : String) : Option Bool :=
  if s = "on" ∨ s = "1" then some true
  else if s = "off" ∨ s = "0" then some false else none

def parseFloatTypeToken (s : String) : Option Int :=
  if s = "single" then some 1 else if s = "custom" then some 2 else none

def parseQuantToken (s : String) : Option Quant :=
  if s = "Truncate" then some .truncate
  else if s = "Round  (unbiased: +/- Inf)" then some .roundAway
  else if s = "Round  (unbiased: Even Values)" then some .roundEven
  else none

def parseOverflowToken (s : String) : Option Overflow :=
  if s = "Wrap" then some .wrap
  else if s = "Saturate" then some .saturate
  else if s = "Flag as error" then some .flagError
  else none

def parseTokens (tokens : List (String × String)) : Option Params := do
  let intAt := fun (key : String) => (tokens.lookup key).bind parseIntToken
  let switchAt := fun (key : String) => (tokens.lookup key).bind parseSwitchToken
  let nBitsA ← intAt "n_bits_a"
  let binPtA ← intAt "bin_pt_a"
  let nBitsB ← intAt "n_bits_b"
  let binPtB ← intAt "bin_pt_b"
  let nBitsAb ← intAt "n_bits_ab"
  let binPtAb ← intAt "bin_pt_ab"
  let quantization ← (tokens.lookup "quantization").bind parseQuantToken
  let overflow ← (tokens.lookup "overflow").bind parseOverflowToken
  let conjugated ← switchAt "conjugated"
  let async ← switchAt "async"
  let pipelinedEnable ← switchAt "pipelined_enable"
  let floatingPoint ← (tokens.lookup "floating_point").bind parseFlagToken
  let floatType ← (tokens.lookup "float_type").bind parseFloatTypeToken
  let expWidth ← intAt "exp_width"
  let fracWidth ← intAt "frac_width"
  let inLatency ← intAt "in_latency"
  let multLatency ← intAt "mult_latency"
  let addLatency ← intAt "add_latency"
  let convLatency ← intAt "conv_latency"
  let pipelineCmultEn ← switchAt "pipeline_cmult_en"
  let pipelineLatency ← intAt "pipeline_latency"
  let multiplierImplementation ← tokens.lookup "multiplier_implementation"
  pure ({ nBitsA, binPtA, nBitsB, binPtB, nBitsAb, binPtAb, quantization, overflow,
          conjugated, async, pipelinedEnable, floatingPoint, floatType, expWidth,
          fracWidth, inLatency, multLatency, addLatency, convLatency,
          pipelineCmultEn, pipelineLatency, multiplierImplementation } : Params)

theorem maskTokens_parse : parseTokens maskTokens = some maskDefaults := by decide

theorem fallbackTokens_parse : parseTokens fallbackTokens = some fallbackDefaults := by decide

inductive FrontResult where
  | empty
  | invalid (name : String)
  | construct
  deriving DecidableEq, Repr

def validations (p : Params) : List (String × Bool) :=
  (if p.floatingPoint then
    if p.floatType = 2 then
      [("exp_width", decide (p.expWidth ≤ 0)), ("frac_width", decide (p.fracWidth ≤ 0))]
    else []
  else
    [("n_bits_a", decide (p.nBitsA ≤ 0)), ("n_bits_b", decide (p.nBitsB ≤ 0)),
     ("n_bits_ab", decide (p.nBitsAb ≤ 0)),
     ("bin_pt_a", decide (p.binPtA < 0 ∨ p.nBitsA < p.binPtA)),
     ("bin_pt_b", decide (p.binPtB < 0 ∨ p.nBitsB < p.binPtB)),
     ("bin_pt_ab", decide (p.binPtAb < 0 ∨ p.nBitsAb < p.binPtAb))]) ++
  [("mult_latency", decide (p.multLatency < 0)),
   ("add_latency", decide (p.addLatency < 0)),
   ("in_latency", (!p.async || p.pipelinedEnable) && decide (p.inLatency < 0)),
   ("pipeline_latency", p.pipelineCmultEn &&
      p.multiplierImplementation == "embedded multiplier core" && decide (p.pipelineLatency < 0)),
   ("conv_latency", !p.floatingPoint && decide (p.convLatency < 0))]

def sourceFront (p : Params) : FrontResult :=
  if !p.floatingPoint && (p.nBitsA == 0 || p.nBitsB == 0) then .empty
  else match (validations p).find? Prod.snd with
    | some (name, _) => .invalid name
    | none => .construct

def template (p : Params) : Prop :=
  p.floatingPoint = false ∧ (p.nBitsA = 0 ∨ p.nBitsB = 0)

def FrontSpec (p : Params) (r : FrontResult) : Prop :=
  match r with
  | .empty => template p
  | .invalid name => ¬template p ∧ ∃ before after, validations p =
      before ++ (name, true) :: after ∧ ∀ x ∈ before, x.2 = false
  | .construct => ¬template p ∧ ∀ x ∈ validations p, x.2 = false

theorem sourceFront_empty (p : Params) (h : p.floatingPoint = false)
    (hz : p.nBitsA = 0 ∨ p.nBitsB = 0) : sourceFront p = .empty := by
  simp [sourceFront, h, hz]

theorem sourceFront_contract (p : Params) :
    FrontSpec p (sourceFront p) ∧ (sourceFront p = .empty ↔ template p) := by
  unfold sourceFront
  split
  · simp_all [FrontSpec, template]
  · rename_i h
    have hn : ¬template p := by simpa [template] using h
    cases he : (validations p).find? Prod.snd with
    | none => simpa [FrontSpec, hn] using List.find?_eq_none.mp he
    | some pair =>
      obtain ⟨name,b⟩ := pair
      have hb : b = true := List.find?_some he
      subst b
      simpa [FrontSpec, hn] using (List.find?_eq_some_iff_append.mp he).2

namespace Params

def knownImplementation (p : Params) : Prop :=
  p.multiplierImplementation = "behavioral HDL" ∨
  p.multiplierImplementation = "standard core" ∨
  p.multiplierImplementation = "embedded multiplier core"

instance (p : Params) : Decidable p.knownImplementation := by
  unfold knownImplementation
  infer_instance

def hasEmbeddedPipelines (p : Params) : Bool :=
  (p.multiplierImplementation == "embedded multiplier core") && p.pipelineCmultEn

def hasDvalid (p : Params) : Bool := p.async && p.pipelinedEnable

def hasConvert (p : Params) : Bool := !p.floatingPoint

def commonCE (p : Params) : Bool := p.async && !p.pipelinedEnable

def inputDelay (p : Params) : Nat :=
  if !p.async || p.pipelinedEnable then p.inLatency.toNat else 0

def extraDelay (p : Params) : Nat :=
  if p.hasEmbeddedPipelines then p.pipelineLatency.toNat else 0

def mulDelay (p : Params) : Nat := p.multLatency.toNat
def addDelay (p : Params) : Nat := p.addLatency.toNat
def convertDelay (p : Params) : Nat :=
  if p.floatingPoint then 0 else p.convLatency.toNat

def dataClockDelay (p : Params) : Nat :=
  p.inputDelay + p.mulDelay + p.extraDelay + p.addDelay + p.convertDelay

def dvalidClockDelay (p : Params) : Nat :=
  p.inputDelay + p.mulDelay + p.extraDelay + p.addDelay + p.convertDelay

def floatFormat (p : Params) : FloatFormat :=
  if p.floatType = 2 then { expWidth := p.expWidth.toNat, significandWidth := p.fracWidth.toNat }
  else { expWidth := 8, significandWidth := 24 }

def floatingWidth (p : Params) : Int :=
  if p.floatType = 2 then p.expWidth + p.fracWidth else 32

def effectiveWidthA (p : Params) : Int := if p.floatingPoint then p.floatingWidth else p.nBitsA
def effectiveWidthB (p : Params) : Int := if p.floatingPoint then p.floatingWidth else p.nBitsB
def effectiveWidthAb (p : Params) : Int := if p.floatingPoint then p.floatingWidth else p.nBitsAb

def widthA (p : Params) : Nat := p.effectiveWidthA.toNat
def widthB (p : Params) : Nat := p.effectiveWidthB.toNat
def outWidth (p : Params) : Nat := p.effectiveWidthAb.toNat

def pointA (p : Params) : Int :=
  if p.floatingPoint then 0 else p.binPtA

def pointB (p : Params) : Int :=
  if p.floatingPoint then 0 else p.binPtB

def outPoint (p : Params) : Int := if p.floatingPoint then 0 else p.binPtAb

def mulEnableDelay (p : Params) : Option Nat := if p.commonCE then some 0 else none
def addEnableDelay (p : Params) : Option Nat := if p.commonCE then some 0 else none
def convertEnableDelay (p : Params) : Option Nat :=
  if p.commonCE && !p.floatingPoint then some 0 else none

def denParameter (p : Params) : String :=
  if p.hasDvalid && p.convertDelay > 0 then "latency" else ""

end Params

/-- Source-child failures and formal primitive-domain restrictions are named
separately from `sourceFront`; this list is not MATLAB exception priority. -/
inductive AdapterIssue where
  | unknownImplementation
  | busExpandAWidth
  | busExpandBWidth
  | convertOutputWidth
  | multiplierLatency
  | adderLatency
  | converterLatency
  | vendorEnabledMultiplierZero
  | vendorEnabledAdderZero
  | vendorEnabledConverterZero
  | pipelineChildNegativeLatency
  | customFloatModelFormat
  deriving DecidableEq, Repr

def adapterIssues (p : Params) : List AdapterIssue :=
  (if p.knownImplementation then [] else [.unknownImplementation]) ++
  (if p.effectiveWidthA ≤ 0 then [.busExpandAWidth] else []) ++
  (if p.effectiveWidthB ≤ 0 then [.busExpandBWidth] else []) ++
  (if !p.floatingPoint && decide (p.nBitsAb ≤ 0) then [.convertOutputWidth] else []) ++
  (if p.multLatency < 0 then [.multiplierLatency] else []) ++
  (if p.addLatency < 0 then [.adderLatency] else []) ++
  (if !p.floatingPoint && decide (p.convLatency < 0) then [.converterLatency] else []) ++
  -- The historical pinned repository adapter records the vendor's positive
  -- latency requirement for enabled primitives. These are not cmult_init tests.
  (if p.commonCE && (p.multLatency == 0) then [.vendorEnabledMultiplierZero] else []) ++
  (if p.commonCE && (p.addLatency == 0) then [.vendorEnabledAdderZero] else []) ++
  (if p.commonCE && !p.floatingPoint && (p.convLatency == 0)
   then [.vendorEnabledConverterZero] else []) ++
  (if p.hasEmbeddedPipelines && decide (p.pipelineLatency < 0)
   then [.pipelineChildNegativeLatency] else []) ++
  (if p.floatingPoint && (p.floatType == 2) &&
        decide (p.expWidth < 2 ∨ p.fracWidth < 2)
   then [.customFloatModelFormat] else [])

inductive AdapterResult where
  | empty
  | sourceAbort (reason : FrontResult)
  | boundary (issues : List AdapterIssue)
  | operational
  deriving DecidableEq, Repr

def adapt (p : Params) : AdapterResult :=
  match sourceFront p with
  | .empty => .empty
  | .invalid name => .sourceAbort (.invalid name)
  | .construct =>
      match adapterIssues p with
      | [] => .operational
      | issues => .boundary issues

theorem adapt_operational_iff (p : Params) : adapt p = .operational ↔
    sourceFront p = .construct ∧ adapterIssues p = [] := by
  unfold adapt
  cases h : sourceFront p <;> simp
  cases h : adapterIssues p <;> simp

inductive AddMode where
  | addition
  | subtraction
  deriving DecidableEq, Repr

structure ProductSource where
  name : String
  aImaginary : Bool
  bImaginary : Bool
  aExpandPort : Nat
  bExpandPort : Nat
  deriving DecidableEq, Repr

/-- Source order is preserved: addsub_im receives imre before reim. -/
def productSources : List ProductSource :=
  [{ name := "rere", aImaginary := false, bImaginary := false,
     aExpandPort := 1, bExpandPort := 1 },
   { name := "imim", aImaginary := true, bImaginary := true,
     aExpandPort := 2, bExpandPort := 2 },
   { name := "imre", aImaginary := true, bImaginary := false,
     aExpandPort := 4, bExpandPort := 3 },
   { name := "reim", aImaginary := false, bImaginary := true,
     aExpandPort := 3, bExpandPort := 4 }]

structure Inventory where
  inputPorts : List String
  outputPorts : List String
  packedInputWidths : Nat × Nat
  packedOutputWidth : Nat
  dataReplication : Nat
  expansionOutputs : Nat
  products : List ProductSource
  realAddMode : AddMode
  imaginaryAddMode : AddMode
  realAddInputs : String × String
  imaginaryAddInputs : String × String
  converterCount : Nat
  floatInputReinterpretCount : Nat
  floatOutputReinterpretCount : Nat
  embeddedPipelineCount : Nat
  multiplierEnable : Bool
  adderEnable : Bool
  converterEnable : Bool
  inputLatency : Nat
  multiplierLatency : Nat
  pipelineLatency : Nat
  adderLatency : Nat
  converterLatency : Nat
  mulControlDelay : Option Nat
  addControlDelay : Option Nat
  convertControlDelay : Option Nat
  dvalidDelay : Option Nat
  denParameter : String
  enableReplication0 : Nat
  enableReplication1 : Nat
  enableReplication2 : Nat
  enableExpansion2 : Nat
  outputRealHigh : Bool
  outputUnsigned : Bool
  outputBinaryPoint : Int
  hasReset : Bool
  hasBackpressure : Bool
  deriving DecidableEq, Repr

/-- A typed inventory for the nonempty generated construction. Abort cases may
leave a partially mutated MATLAB system; they are not assigned this plan. -/
def inventory (p : Params) : Inventory :=
  { inputPorts := ["a", "b"] ++ if p.async then ["en"] else [],
    outputPorts := ["ab"] ++ if p.hasDvalid then ["dvalid"] else [],
    packedInputWidths := (2 * p.widthA, 2 * p.widthB),
    packedOutputWidth := 2 * p.outWidth,
    dataReplication := 2, expansionOutputs := 4, products := productSources,
    realAddMode := if p.conjugated then .addition else .subtraction,
    imaginaryAddMode := if p.conjugated then .subtraction else .addition,
    realAddInputs := ("rere", "imim"), imaginaryAddInputs := ("imre", "reim"),
    converterCount := if p.floatingPoint then 0 else 2,
    floatInputReinterpretCount := if p.floatingPoint then 8 else 0,
    floatOutputReinterpretCount := if p.floatingPoint then 2 else 0,
    embeddedPipelineCount := if p.extraDelay > 0 then 4 else 0,
    multiplierEnable := p.commonCE, adderEnable := p.commonCE,
    converterEnable := p.commonCE && !p.floatingPoint,
    inputLatency := p.inputDelay, multiplierLatency := p.mulDelay,
    pipelineLatency := p.extraDelay, adderLatency := p.addDelay,
    converterLatency := p.convertDelay,
    mulControlDelay := p.mulEnableDelay, addControlDelay := p.addEnableDelay,
    convertControlDelay := p.convertEnableDelay,
    dvalidDelay := if p.hasDvalid then some p.dvalidClockDelay else none,
    denParameter := p.denParameter,
    enableReplication0 := 0, enableReplication1 := 0,
    enableReplication2 := 0, enableExpansion2 := 0,
    outputRealHigh := true, outputUnsigned := true, outputBinaryPoint := 0,
    hasReset := false, hasBackpressure := false }

def generatedInventory (p : Params) : Option Inventory :=
  if sourceFront p = .construct then some (inventory p) else none

theorem inventory_dvalid_iff (p : Params) :
    "dvalid" ∈ (inventory p).outputPorts ↔ p.async = true ∧ p.pipelinedEnable = true := by
  cases ha : p.async <;> cases hp : p.pipelinedEnable <;>
    simp [inventory, Params.hasDvalid, ha, hp]

theorem inventory_en_iff (p : Params) :
    "en" ∈ (inventory p).inputPorts ↔ p.async = true := by
  cases ha : p.async <;> simp [inventory, ha]

theorem inventory_pipeline_iff (p : Params) :
    (inventory p).embeddedPipelineCount = 4 ↔
      p.multiplierImplementation = "embedded multiplier core" ∧ p.pipelineCmultEn = true ∧
        0 < p.pipelineLatency := by
  simp [inventory, Params.extraDelay, Params.hasEmbeddedPipelines]

theorem inventory_floating_no_converts (p : Params) (h : p.floatingPoint = true) :
    (inventory p).converterCount = 0 ∧ (inventory p).floatInputReinterpretCount = 8 ∧
    (inventory p).floatOutputReinterpretCount = 2 ∧ p.convertDelay = 0 := by
  simp [inventory, Params.convertDelay, h]

theorem inventory_fixed_converts (p : Params) (h : p.floatingPoint = false) :
    (inventory p).converterCount = 2 ∧ (inventory p).floatInputReinterpretCount = 0 ∧
    (inventory p).floatOutputReinterpretCount = 0 := by
  simp [inventory, h]

theorem inventory_conjugated (p : Params) (h : p.conjugated = true) :
    (inventory p).realAddMode = .addition ∧
    (inventory p).imaginaryAddMode = .subtraction ∧
    (inventory p).imaginaryAddInputs = ("imre", "reim") := by
  simp [inventory, h]

theorem inventory_normal (p : Params) (h : p.conjugated = false) :
    (inventory p).realAddMode = .subtraction ∧
    (inventory p).imaginaryAddMode = .addition := by
  simp [inventory, h]

theorem inventory_public_metadata (p : Params) :
    (inventory p).products.length = 4 ∧
    (inventory p).realAddInputs = ("rere", "imim") ∧
    (inventory p).imaginaryAddInputs = ("imre", "reim") ∧
    (inventory p).outputRealHigh = true ∧
    (inventory p).outputUnsigned = true ∧
    (inventory p).outputBinaryPoint = 0 ∧
    (inventory p).hasReset = false ∧ (inventory p).hasBackpressure = false := by
  simp [inventory, productSources]

theorem inventory_common_enable_direct (p : Params)
    (ha : p.async = true) (hp : p.pipelinedEnable = false)
    (hf : p.floatingPoint = false) :
    (inventory p).enableReplication2 = 0 ∧
    (inventory p).enableExpansion2 = 0 ∧ p.inputDelay = 0 ∧
    (inventory p).mulControlDelay = some 0 ∧
    (inventory p).addControlDelay = some 0 ∧
    (inventory p).convertControlDelay = some 0 ∧
    (inventory p).dvalidDelay = none := by
  simp [inventory, Params.inputDelay, Params.mulEnableDelay, Params.addEnableDelay,
    Params.convertEnableDelay, Params.commonCE, Params.hasDvalid, ha, hp, hf]

theorem inventory_float_den_spelling (p : Params) (hf : p.floatingPoint = true) :
    (inventory p).denParameter = "" ∧ p.convertDelay = 0 := by
  simp [inventory, Params.denParameter, Params.convertDelay, hf]

theorem fixed_dvalid_latency (p : Params) (hf : p.floatingPoint = false) :
    p.dvalidClockDelay = p.inputDelay + p.mulDelay + p.extraDelay + p.addDelay +
      p.convLatency.toNat := by simp [Params.dvalidClockDelay, Params.convertDelay, hf]

theorem valid_alignment (p : Params) : p.dvalidClockDelay = p.dataClockDelay := rfl

theorem inputDelay_nonpositive (p : Params) (h : p.inLatency ≤ 0) : p.inputDelay = 0 := by
  unfold Params.inputDelay
  split
  · omega
  · rfl

theorem mask_default_is_empty : sourceFront maskDefaults = .empty := by decide
theorem mask_default_adapter_empty : adapt maskDefaults = .empty := by decide
theorem fallback_default_operational : adapt fallbackDefaults = .operational := by decide
theorem defaults_distinct : maskDefaults.nBitsA = 0 ∧ fallbackDefaults.nBitsA = 18 ∧
    maskDefaults.pipelineLatency = 0 ∧ fallbackDefaults.pipelineLatency = 2 := by decide

theorem empty_dominates_bad_output :
    sourceFront { maskDefaults with nBitsAb := -5, binPtAb := 100, multLatency := -1 } = .empty := by decide

theorem width_point_equality_accepted :
    sourceFront { fallbackDefaults with binPtA := 18, binPtB := 18, binPtAb := 37 } = .construct := by decide

theorem invalid_edits_rejected :
    adapt { fallbackDefaults with nBitsA := -1, binPtA := -2 } = .sourceAbort (.invalid "n_bits_a") ∧
    adapt { fallbackDefaults with inLatency := -3 } = .sourceAbort (.invalid "in_latency") ∧
    adapt { fallbackDefaults with binPtA := -1 } = .sourceAbort (.invalid "bin_pt_a") := by decide

theorem unused_pipeline_negative_accepted :
    adapt { fallbackDefaults with pipelineCmultEn := true, pipelineLatency := -1 } = .operational := by decide

theorem instantiated_pipeline_negative_boundary :
    .pipelineChildNegativeLatency ∈ adapterIssues
      { fallbackDefaults with
        multiplierImplementation := "embedded multiplier core"
        pipelineCmultEn := true
        pipelineLatency := -1 } := by decide

theorem unknown_implementation_boundary :
    .unknownImplementation ∈ adapterIssues
      { fallbackDefaults with multiplierImplementation := "unknown" } := by decide

theorem single_ignores_custom_and_converter_parameters :
    adapt { fallbackDefaults with
      floatingPoint := true
      floatType := 1
      expWidth := -3
      fracWidth := -4
      convLatency := -2
      nBitsAb := -1 } = .operational := by
  decide

theorem custom_float_productive_witness :
    adapt { fallbackDefaults with floatingPoint := true, floatType := 2, expWidth := 5, fracWidth := 11 } = .operational := by decide

theorem other_float_selector_single :
    adapt { fallbackDefaults with floatingPoint := true, floatType := 7 } = .operational := by decide

inductive ImplementationChoice where
  | behavioral
  | standard
  | embedded
  deriving DecidableEq, Repr

def ImplementationChoice.sourceToken : ImplementationChoice → String
  | .behavioral => "behavioral HDL"
  | .standard => "standard core"
  | .embedded => "embedded multiplier core"

/-- A productive-domain witness for every positive component-width triple,
every nonnegative synchronous / positive enabled primitive latency, every fixed numerical mode, every control
mode, and every implementation choice. Event production is established by the
execution theorems; this theorem establishes configuration nonvacuity. -/
def fixedWitness (a b out input mult add conv pipe : Nat)
    (q : Quant) (o : Overflow) (conjugated async pipelined pipeline : Bool)
    (impl : ImplementationChoice) : Params :=
  { nBitsA := (a + 1 : Nat), binPtA := 0,
    nBitsB := (b + 1 : Nat), binPtB := 0,
    nBitsAb := (out + 1 : Nat), binPtAb := 0,
    quantization := q, overflow := o, conjugated := conjugated,
    async := async, pipelinedEnable := pipelined,
    floatingPoint := false, floatType := 1, expWidth := 8, fracWidth := 24,
    inLatency := input, multLatency := (mult + if async && !pipelined then 1 else 0 : Nat),
    addLatency := (add + if async && !pipelined then 1 else 0 : Nat),
    convLatency := (conv + if async && !pipelined then 1 else 0 : Nat),
    pipelineCmultEn := pipeline, pipelineLatency := pipe,
    multiplierImplementation := impl.sourceToken }

@[local simp] theorem depth_nonneg (n : Nat) : ¬ (n : Int) < 0 := by omega
@[local simp] theorem depth_succ (n : Nat) : ¬ (n : Int) + 1 < 0 := by omega
@[local simp] theorem width_pos (n : Nat) : ¬ (n : Int) + 1 ≤ 0 := by omega
@[local simp] theorem width_ne (n : Nat) : (n : Int) + 1 ≠ 0 := by omega
@[local simp] theorem format_pos (n : Nat) : ¬ (n : Int) + 2 ≤ 0 := by omega

set_option maxHeartbeats 1500000 in
theorem fixedWitness_operational (a b out input mult add conv pipe : Nat)
    (q : Quant) (o : Overflow) (conjugated async pipelined pipeline : Bool)
    (impl : ImplementationChoice) :
    adapt (fixedWitness a b out input mult add conv pipe q o
      conjugated async pipelined pipeline impl) = .operational := by
  apply (adapt_operational_iff _).2
  cases async <;> cases pipelined <;> cases impl <;>
    simp [adapterIssues, sourceFront, validations, Params.commonCE,
      fixedWitness, ImplementationChoice.sourceToken,
      Params.knownImplementation, Params.effectiveWidthA, Params.effectiveWidthB,
      List.find?] <;> try omega

theorem zero_enabled_latency_is_vendor_boundary :
    .vendorEnabledMultiplierZero ∈ adapterIssues
      { fallbackDefaults with async := true, pipelinedEnable := false, multLatency := 0 } ∧
    .vendorEnabledAdderZero ∈ adapterIssues
      { fallbackDefaults with async := true, pipelinedEnable := false, addLatency := 0 } ∧
    .vendorEnabledConverterZero ∈ adapterIssues
      { fallbackDefaults with async := true, pipelinedEnable := false, convLatency := 0 } := by decide

def floatingSingleWitness (input mult add pipe : Nat)
    (q : Quant) (o : Overflow) (conjugated async pipelined pipeline : Bool)
    (impl : ImplementationChoice) : Params :=
  { fixedWitness 0 0 0 input mult add 0 pipe q o
      conjugated async pipelined pipeline impl with
    floatingPoint := true, floatType := 1 }

set_option maxHeartbeats 1500000 in
theorem floatingSingleWitness_operational (input mult add pipe : Nat)
    (q : Quant) (o : Overflow) (conjugated async pipelined pipeline : Bool)
    (impl : ImplementationChoice) :
    adapt (floatingSingleWitness input mult add pipe q o
      conjugated async pipelined pipeline impl) = .operational := by
  apply (adapt_operational_iff _).2
  cases async <;> cases pipelined <;> cases impl <;>
    simp [adapterIssues, sourceFront, validations, Params.commonCE,
      floatingSingleWitness, fixedWitness, ImplementationChoice.sourceToken,
      Params.knownImplementation, Params.effectiveWidthA, Params.effectiveWidthB,
      Params.floatingWidth, List.find?] <;> try omega

def floatingCustomWitness (e f input mult add pipe : Nat)
    (q : Quant) (o : Overflow) (conjugated async pipelined pipeline : Bool)
    (impl : ImplementationChoice) : Params :=
  { floatingSingleWitness input mult add pipe q o
      conjugated async pipelined pipeline impl with
    floatType := 2, expWidth := (e + 2 : Nat), fracWidth := (f + 2 : Nat) }

set_option maxHeartbeats 1500000 in
theorem floatingCustomWitness_operational (e f input mult add pipe : Nat)
    (q : Quant) (o : Overflow) (conjugated async pipelined pipeline : Bool)
    (impl : ImplementationChoice) :
    adapt (floatingCustomWitness e f input mult add pipe q o
      conjugated async pipelined pipeline impl) = .operational := by
  apply (adapt_operational_iff _).2
  cases async <;> cases pipelined <;> cases impl <;>
    simp [adapterIssues, sourceFront, validations, Params.commonCE,
      floatingCustomWitness, floatingSingleWitness, fixedWitness, ImplementationChoice.sourceToken,
      Params.knownImplementation, Params.effectiveWidthA, Params.effectiveWidthB,
      Params.floatingWidth, List.find?] <;> try omega

theorem fallback_floating_async :
    adapt { fallbackDefaults with floatingPoint := true, async := true } = .operational := by decide

theorem floatingSingleWitness_format (input mult add pipe : Nat)
    (q : Quant) (o : Overflow) (conjugated async pipelined pipeline : Bool)
    (impl : ImplementationChoice) :
    let p := floatingSingleWitness input mult add pipe q o
      conjugated async pipelined pipeline impl
    p.floatFormat = { expWidth := 8, significandWidth := 24 } ∧
    p.widthA = 32 ∧ p.widthB = 32 ∧ p.outWidth = 32 ∧ p.convertDelay = 0 := by
  simp [floatingSingleWitness, fixedWitness, Params.floatFormat,
    Params.widthA, Params.widthB, Params.outWidth,
    Params.effectiveWidthA, Params.effectiveWidthB, Params.effectiveWidthAb,
    Params.floatingWidth, Params.convertDelay]

theorem floatingCustomWitness_format (e f input mult add pipe : Nat)
    (q : Quant) (o : Overflow) (conjugated async pipelined pipeline : Bool)
    (impl : ImplementationChoice) :
    let p := floatingCustomWitness e f input mult add pipe q o
      conjugated async pipelined pipeline impl
    p.floatFormat = { expWidth := e + 2, significandWidth := f + 2 } ∧
    p.floatFormat.ModelValid ∧ p.convertDelay = 0 := by
  simp [floatingCustomWitness, floatingSingleWitness, fixedWitness,
    Params.floatFormat, FloatFormat.ModelValid, Params.convertDelay] <;> omega

end Casper.CmultFamily
