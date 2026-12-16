import CasperLean.Blocks.ComplexConvertArithmetic

/-!
# Resolved configuration and source structure of `complex_convert`

The mode switches precede cache lookup. Numerical admission is a separate
restriction on the mathematical domain, independent of vendor validation.
-/

namespace Casper.ComplexConvert

/-- The full resolved mathematical family. Binary points are integer exponents. -/
structure Configuration where
  nIn : Nat
  nOut : Nat
  latency : Nat
  bpIn : Int
  bpOut : Int
  quantization : Quant
  overflow : Overflow
  deriving DecidableEq, Repr

/-- Only positive component widths are admitted to the executable family. -/
def Valid (c : Configuration) : Prop := 0 < c.nIn ∧ 0 < c.nOut

instance instDecidableValid (c : Configuration) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

/-- A documented vendor-format subdomain, separate from the mathematical extension.
This predicate is not a claim that a vendor tool was executed successfully. -/
def VendorDomain (c : Configuration) : Prop :=
  Valid c ∧ c.nIn ≤ 4096 ∧ c.nOut ≤ 4096 ∧
    0 ≤ c.bpIn ∧ c.bpIn ≤ (c.nIn : Int) ∧
    0 ≤ c.bpOut ∧ c.bpOut ≤ (c.nOut : Int)

instance instDecidableVendorDomain (c : Configuration) : Decidable (VendorDomain c) := by
  unfold VendorDomain
  infer_instance

theorem vendor_domain_exact (c : Configuration) :
    VendorDomain c ↔ (0 < c.nIn ∧ 0 < c.nOut) ∧ c.nIn ≤ 4096 ∧ c.nOut ≤ 4096 ∧
      0 ≤ c.bpIn ∧ c.bpIn ≤ (c.nIn : Int) ∧
      0 ≤ c.bpOut ∧ c.bpOut ≤ (c.nOut : Int) := Iff.rfl

def Quant.sourceName : Quant → String
  | .truncate => "Truncate"
  | .roundAway => "Round  (unbiased: +/- Inf)"
  | .roundEven => "Round  (unbiased: Even Values)"

def Overflow.sourceName : Overflow → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .flagError => "Error"

def Overflow.childName : Overflow → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .flagError => "Flag as error"

def Quant.annotationName : Quant → String
  | .truncate => "truncate"
  | .roundAway => "round inf"
  | .roundEven => "round even"

def Overflow.annotationName : Overflow → String
  | .wrap => "wrap"
  | .saturate => "saturate"
  | .flagError => "error"

/-- Resolved scalar inputs before admission; negative/error cases are retained. -/
structure RawConfiguration where
  nIn : Int
  nOut : Int
  latency : Int
  bpIn : Int
  bpOut : Int
  quantization : String
  overflow : String
  deriving DecidableEq, Repr

inductive ModelError where
  | unknownQuantization (name : String)
  | unknownOverflow (name : String)
  | nonpositiveInputWidth
  | nonpositiveOutputWidth
  | negativeLatency
  deriving DecidableEq, Repr

def parseQuantization (s : String) : Except ModelError Quant :=
  if s = "Truncate" then .ok .truncate
  else if s = "Round  (unbiased: +/- Inf)" then .ok .roundAway
  else if s = "Round  (unbiased: Even Values)" then .ok .roundEven
  else .error (.unknownQuantization s)

def parseOverflow (s : String) : Except ModelError Overflow :=
  if s = "Wrap" then .ok .wrap
  else if s = "Saturate" then .ok .saturate
  else if s = "Error" then .ok .flagError
  else .error (.unknownOverflow s)

/-- This order is the model's admission policy, not MATLAB's failure order. -/
def RawConfiguration.resolve (r : RawConfiguration) : Except ModelError Configuration :=
  match parseQuantization r.quantization with
  | .error e => .error e
  | .ok q =>
    match parseOverflow r.overflow with
    | .error e => .error e
    | .ok o =>
      if r.nIn ≤ 0 then
        .error .nonpositiveInputWidth
      else if r.nOut ≤ 0 then
        .error .nonpositiveOutputWidth
      else if r.latency < 0 then
        .error .negativeLatency
      else
        .ok ⟨r.nIn.toNat, r.nOut.toNat, r.latency.toNat, r.bpIn, r.bpOut, q, o⟩

def Configuration.toRaw (c : Configuration) : RawConfiguration :=
  { nIn := c.nIn, nOut := c.nOut, latency := c.latency,
    bpIn := c.bpIn, bpOut := c.bpOut,
    quantization := c.quantization.sourceName, overflow := c.overflow.sourceName }

@[simp] theorem parseQuantization_sourceName (q : Quant) :
    parseQuantization q.sourceName = .ok q := by
  cases q <;> rfl

@[simp] theorem parseOverflow_sourceName (o : Overflow) :
    parseOverflow o.sourceName = .ok o := by
  cases o <;> rfl

theorem parseQuantization_exhaustive (q : Quant) :
    q = .truncate ∨ q = .roundAway ∨ q = .roundEven := by
  cases q <;> simp

theorem parseOverflow_exhaustive (o : Overflow) : o = .wrap ∨ o = .saturate ∨ o = .flagError := by
  cases o <;> simp

theorem configuration_partition (c : Configuration) :
    (c.quantization = .truncate ∨ c.quantization = .roundAway ∨
      c.quantization = .roundEven) ∧
    (c.overflow = .wrap ∨ c.overflow = .saturate ∨ c.overflow = .flagError) ∧
    (c.latency = 0 ∨ 0 < c.latency) ∧
    (c.bpOut < c.bpIn ∨ c.bpOut = c.bpIn ∨ c.bpIn < c.bpOut) := by
  refine ⟨parseQuantization_exhaustive _, parseOverflow_exhaustive _, ?_, ?_⟩
  · omega
  · omega

theorem valid_width_partition (c : Configuration) (h : Valid c) :
    (c.nIn = 1 ∨ 1 < c.nIn) ∧ (c.nOut = 1 ∨ 1 < c.nOut) := by
  unfold Valid at h
  omega

theorem resolve_roundtrip (c : Configuration) (h : Valid c) :
    c.toRaw.resolve = .ok c := by
  rcases c with ⟨nIn, nOut, latency, bpIn, bpOut, q, o⟩
  change 0 < nIn ∧ 0 < nOut at h
  rcases h with ⟨hi, ho⟩
  have hni : nIn ≠ 0 := by omega
  have hno : nOut ≠ 0 := by omega
  have hnl : ¬ (latency : Int) < 0 := by omega
  simp [RawConfiguration.resolve, Configuration.toRaw, hni, hno, hnl]

/-- Every mathematical configuration has a successful raw-admission witness. -/
theorem resolved_configuration_witness (c : Configuration) (h : Valid c) :
    ∃ r : RawConfiguration, r.resolve = .ok c :=
  ⟨c.toRaw, resolve_roundtrip c h⟩

theorem resolve_valid (r : RawConfiguration) (c : Configuration)
    (h : r.resolve = .ok c) : Valid c := by
  cases hq : parseQuantization r.quantization with
  | error e => simp [RawConfiguration.resolve, hq] at h
  | ok q =>
    cases ho : parseOverflow r.overflow with
    | error e => simp [RawConfiguration.resolve, hq, ho] at h
    | ok o =>
      by_cases hi : r.nIn ≤ 0
      · simp [RawConfiguration.resolve, hq, ho, hi] at h
      · by_cases hout : r.nOut ≤ 0
        · simp [RawConfiguration.resolve, hq, ho, hi, hout] at h
        · by_cases hl : r.latency < 0
          · simp [RawConfiguration.resolve, hq, ho, hi, hout, hl] at h
          · have hc : (⟨r.nIn.toNat, r.nOut.toNat, r.latency.toNat,
                r.bpIn, r.bpOut, q, o⟩ : Configuration) = c := by
              simpa [RawConfiguration.resolve, hq, ho, hi, hout, hl] using h
            subst c
            change 0 < r.nIn.toNat ∧ 0 < r.nOut.toNat
            constructor <;> omega

theorem resolve_unknown_quantization (r : RawConfiguration)
    (h0 : r.quantization ≠ "Truncate")
    (h1 : r.quantization ≠ "Round  (unbiased: +/- Inf)")
    (h2 : r.quantization ≠ "Round  (unbiased: Even Values)") :
    r.resolve = .error (.unknownQuantization r.quantization) := by
  simp [RawConfiguration.resolve, parseQuantization, h0, h1, h2]

theorem resolve_unknown_overflow (r : RawConfiguration) (q : Quant)
    (hq : parseQuantization r.quantization = .ok q)
    (h0 : r.overflow ≠ "Wrap") (h1 : r.overflow ≠ "Saturate")
    (h2 : r.overflow ≠ "Error") :
    r.resolve = .error (.unknownOverflow r.overflow) := by
  simp [RawConfiguration.resolve, hq, parseOverflow, h0, h1, h2]

theorem resolve_nonpositive_input (r : RawConfiguration) (q : Quant) (o : Overflow)
    (hq : parseQuantization r.quantization = .ok q)
    (ho : parseOverflow r.overflow = .ok o) (hi : r.nIn ≤ 0) :
    r.resolve = .error .nonpositiveInputWidth := by
  simp [RawConfiguration.resolve, hq, ho, hi]

theorem resolve_nonpositive_output (r : RawConfiguration) (q : Quant) (o : Overflow)
    (hq : parseQuantization r.quantization = .ok q)
    (ho : parseOverflow r.overflow = .ok o)
    (hi : 0 < r.nIn) (hout : r.nOut ≤ 0) :
    r.resolve = .error .nonpositiveOutputWidth := by
  have hni : ¬ r.nIn ≤ 0 := by omega
  simp [RawConfiguration.resolve, hq, ho, hni, hout]

theorem resolve_negative_latency (r : RawConfiguration) (q : Quant) (o : Overflow)
    (hq : parseQuantization r.quantization = .ok q)
    (ho : parseOverflow r.overflow = .ok o)
    (hi : 0 < r.nIn) (hout : 0 < r.nOut) (hl : r.latency < 0) :
    r.resolve = .error .negativeLatency := by
  have hni : ¬ r.nIn ≤ 0 := by omega
  have hno : ¬ r.nOut ≤ 0 := by omega
  simp [RawConfiguration.resolve, hq, ho, hni, hno, hl]

theorem resolve_positive (r : RawConfiguration) (q : Quant) (o : Overflow)
    (hq : parseQuantization r.quantization = .ok q)
    (ho : parseOverflow r.overflow = .ok o)
    (hi : 0 < r.nIn) (hout : 0 < r.nOut) (hl : 0 ≤ r.latency) :
    r.resolve = .ok ⟨r.nIn.toNat, r.nOut.toNat, r.latency.toNat,
      r.bpIn, r.bpOut, q, o⟩ := by
  have hni : ¬ r.nIn ≤ 0 := by omega
  have hno : ¬ r.nOut ≤ 0 := by omega
  have hnl : ¬ r.latency < 0 := by omega
  simp [RawConfiguration.resolve, hq, ho, hni, hno, hnl]

theorem resolve_error_overflow (r : RawConfiguration) (q : Quant)
    (hq : parseQuantization r.quantization = .ok q)
    (ho : r.overflow = "Error") (hi : 0 < r.nIn) (hout : 0 < r.nOut) (hl : 0 ≤ r.latency) :
    r.resolve = .ok ⟨r.nIn.toNat, r.nOut.toNat, r.latency.toNat,
      r.bpIn, r.bpOut, q, .flagError⟩ :=
  resolve_positive r q .flagError hq (by rw [ho]; rfl) hi hout hl

/-- The SLX mask has defaults; the initializer's fallback table does not. -/
def maskDefault : Configuration :=
  { nIn := 8, nOut := 8, latency := 3, bpIn := 7, bpOut := 7,
    quantization := .truncate, overflow := .wrap }

def rawMaskDefault : RawConfiguration :=
  { nIn := 8, nOut := 8, latency := 3, bpIn := 7, bpOut := 7,
    quantization := "Truncate", overflow := "Wrap" }

def initializerDefaults : List (String × String) := []

/-- Mask-to-initializer names; the mask's `csp_latency` is passed as `latency`. -/
def maskParameterMapping : List (String × String) :=
  [("n_bits_in", "n_bits_in"), ("bin_pt_in", "bin_pt_in"),
   ("n_bits_out", "n_bits_out"), ("bin_pt_out", "bin_pt_out"),
   ("quantization", "quantization"), ("overflow", "overflow"),
   ("csp_latency", "latency")]

def maskQuantizationChoices : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: Even Values)"]

def maskOverflowChoices : List String := ["Wrap", "Saturate", "Error"]

theorem mask_parameter_mapping_complete : maskParameterMapping.length = 7 ∧
    ("csp_latency", "latency") ∈ maskParameterMapping := by decide

theorem mask_error_choice_supported :
    "Error" ∈ maskOverflowChoices ∧
    parseOverflow "Error" = .ok .flagError := by
  constructor
  · decide
  · rfl

theorem mask_default_valid : Valid maskDefault := by decide

theorem mask_default_vendor_domain : VendorDomain maskDefault := by decide

theorem raw_mask_default_roundtrip : rawMaskDefault.resolve = .ok maskDefault := rfl

theorem initializer_defaults_empty : initializerDefaults = [] := rfl

theorem boundary_input_zero :
    ({ rawMaskDefault with nIn := 0 }).resolve = .error .nonpositiveInputWidth := rfl

theorem boundary_input_negative :
    ({ rawMaskDefault with nIn := -1 }).resolve = .error .nonpositiveInputWidth := rfl

theorem boundary_output_zero :
    ({ rawMaskDefault with nOut := 0 }).resolve = .error .nonpositiveOutputWidth := rfl

theorem boundary_latency_negative :
    ({ rawMaskDefault with latency := -1 }).resolve = .error .negativeLatency := rfl

theorem boundary_one_bit_zero_latency :
    ({ rawMaskDefault with nIn := 1, nOut := 1, latency := 0 }).resolve =
      .ok { maskDefault with nIn := 1, nOut := 1, latency := 0 } := rfl

theorem extended_integer_binary_points :
    ({ rawMaskDefault with bpIn := -3, bpOut := 12 }).resolve =
      .ok { maskDefault with bpIn := -3, bpOut := 12 } := rfl

theorem extended_binary_points_not_vendor_domain :
    ¬ VendorDomain { maskDefault with bpIn := -3, bpOut := 12 } := by decide

theorem source_mask_exact :
    maskDefault = ⟨8,8,3,7,7,.truncate,.wrap⟩ ∧
    rawMaskDefault = ⟨8,8,3,7,7,"Truncate","Wrap"⟩ ∧
    maskParameterMapping = [("n_bits_in","n_bits_in"), ("bin_pt_in","bin_pt_in"),
      ("n_bits_out","n_bits_out"), ("bin_pt_out","bin_pt_out"),
      ("quantization","quantization"), ("overflow","overflow"), ("csp_latency","latency")] ∧
    maskQuantizationChoices = ["Truncate","Round  (unbiased: +/- Inf)",
      "Round  (unbiased: Even Values)"] ∧ maskOverflowChoices = ["Wrap","Saturate","Error"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem source_supported_modes (q : Quant) (o : Overflow) :
    (q.sourceName, q.annotationName) = (match q with
      | .truncate => ("Truncate","truncate")
      | .roundAway => ("Round  (unbiased: +/- Inf)","round inf")
      | .roundEven => ("Round  (unbiased: Even Values)","round even")) ∧
    (o.sourceName, o.childName, o.annotationName) = (match o with
      | .wrap => ("Wrap","Wrap","wrap")
      | .saturate => ("Saturate","Saturate","saturate")
      | .flagError => ("Error","Flag as error","error")) := by
  cases q <;> cases o <;> exact ⟨rfl,rfl⟩

def sourceSetterOrder : List String :=
  ["convert_re", "convert_im", "c_to_ri.n_bits", "c_to_ri.bin_pt"]

theorem source_setter_order : sourceSetterOrder =
    ["convert_re", "convert_im", "c_to_ri.n_bits", "c_to_ri.bin_pt"] := rfl

/-! ## Pinned six-node parent graph -/

inductive NodeId where
  | input | split | convertRe | convertIm | join | output
  deriving DecidableEq, Repr

structure NodeDescriptor where
  id : NodeId
  name : String
  sid : String
  blockType : String
  sourceBlock : Option String
  inputs : Nat
  outputs : Nat
  deriving DecidableEq, Repr

def nodeDescriptor : NodeId → NodeDescriptor
  | .input => ⟨.input, "in", "28:1", "Inport", none, 0, 1⟩
  | .split => ⟨.split, "c_to_ri", "28:9", "Reference", some "$bdroot/c_to_ri", 1, 2⟩
  | .convertRe => ⟨.convertRe, "convert_re", "28:4", "Reference",
      some "xbsIndex_r4/Convert", 1, 1⟩
  | .convertIm => ⟨.convertIm, "convert_im", "28:3", "Reference",
      some "xbsIndex_r4/Convert", 1, 1⟩
  | .join => ⟨.join, "ri_to_c", "28:10", "Reference", some "$bdroot/ri_to_c", 2, 1⟩
  | .output => ⟨.output, "out", "28:6", "Outport", none, 1, 0⟩

def nodes : List NodeDescriptor :=
  [.input, .split, .convertRe, .convertIm, .join, .output].map nodeDescriptor

structure Port where
  node : NodeId
  port : Nat
  deriving DecidableEq, Repr

structure Edge where
  source : Port
  destination : Port
  deriving DecidableEq, Repr

/-- Serialized line order from `system_28.xml`, preserving real/high ordering. -/
def edges : List Edge :=
  [⟨⟨.convertIm, 1⟩, ⟨.join, 2⟩⟩,
   ⟨⟨.split, 2⟩, ⟨.convertIm, 1⟩⟩,
   ⟨⟨.input, 1⟩, ⟨.split, 1⟩⟩,
   ⟨⟨.join, 1⟩, ⟨.output, 1⟩⟩,
   ⟨⟨.convertRe, 1⟩, ⟨.join, 1⟩⟩,
   ⟨⟨.split, 1⟩, ⟨.convertRe, 1⟩⟩]

def incoming (p : Port) : List Port :=
  edges.filterMap (fun e => if e.destination = p then some e.source else none)

theorem source_graph_shape : nodes.length = 6 ∧ edges.length = 6 ∧
    (nodes.map (·.id)).Nodup := by decide

theorem source_graph_all_drivers :
    incoming ⟨.split, 1⟩ = [⟨.input, 1⟩] ∧
    incoming ⟨.convertRe, 1⟩ = [⟨.split, 1⟩] ∧
    incoming ⟨.convertIm, 1⟩ = [⟨.split, 2⟩] ∧
    incoming ⟨.join, 1⟩ = [⟨.convertRe, 1⟩] ∧
    incoming ⟨.join, 2⟩ = [⟨.convertIm, 1⟩] ∧
    incoming ⟨.output, 1⟩ = [⟨.join, 1⟩] := by decide

structure ConverterParameters where
  primitive : String
  dataType : String
  arithmeticType : String
  nBits : Nat
  binaryPoint : Int
  quantization : String
  overflow : String
  latency : Nat
  enabledPort : Bool
  pipeline : Bool
  doubleOverride : Bool
  advancedControl : Bool
  deriving DecidableEq, Repr

def converterParameters (c : Configuration) : ConverterParameters :=
  { primitive := "xbsIndex_r4/Convert", dataType := "Fixed-point",
    arithmeticType := "Signed  (2's comp)", nBits := c.nOut,
    binaryPoint := c.bpOut, quantization := c.quantization.sourceName,
    overflow := c.overflow.childName, latency := c.latency,
    enabledPort := false, pipeline := true, doubleOverride := false,
    advancedControl := false }

def converterAt (c : Configuration) : NodeId → Option ConverterParameters
  | .convertRe | .convertIm => some (converterParameters c)
  | _ => none

theorem source_converters_identical (c : Configuration) :
    converterAt c .convertRe = some (converterParameters c) ∧
    converterAt c .convertIm = some (converterParameters c) := ⟨rfl, rfl⟩

theorem source_converter_parameters (c : Configuration) :
    (converterParameters c).primitive = "xbsIndex_r4/Convert" ∧
    (converterParameters c).dataType = "Fixed-point" ∧
    (converterParameters c).arithmeticType = "Signed  (2's comp)" ∧
    (converterParameters c).nBits = c.nOut ∧
    (converterParameters c).binaryPoint = c.bpOut ∧
    (converterParameters c).quantization = c.quantization.sourceName ∧
    (converterParameters c).overflow = c.overflow.childName ∧
    (converterParameters c).latency = c.latency ∧
    (converterParameters c).enabledPort = false ∧
    (converterParameters c).pipeline = true ∧
    (converterParameters c).doubleOverride = false ∧
    (converterParameters c).advancedControl = false := by
  simp [converterParameters]

structure SplitParameters where
  componentBits : Nat
  binaryPoint : Int
  signedComponents : Bool
  realUsesMostSignificantBits : Bool
  imaginaryUsesLeastSignificantBits : Bool
  booleanSlices : Bool
  deriving DecidableEq, Repr

def splitParameters (c : Configuration) : SplitParameters :=
  ⟨c.nIn, c.bpIn, true, true, true, false⟩

theorem source_split_parameters (c : Configuration) :
    splitParameters c = ⟨c.nIn, c.bpIn, true, true, true, false⟩ := rfl

structure JoinParameters where
  inputs : Nat
  realIsHigh : Bool
  unsignedOutput : Bool
  outputBinaryPoint : Int
  deriving DecidableEq, Repr

def joinParameters : JoinParameters := ⟨2, true, true, 0⟩

theorem source_join_parameters : joinParameters = ⟨2, true, true, 0⟩ := rfl

def publicInputNames : List String := ["in"]
def publicOutputNames : List String := ["out"]
def publicControlNames : List String := []
def publicSidebandNames : List String := []

theorem source_public_interface :
    publicInputNames = ["in"] ∧ publicOutputNames = ["out"] ∧
    publicControlNames = [] ∧ publicSidebandNames = [] := by decide


/-! ## Expanded source graph

The child lists follow XML block order, with explicit boundary port numbers.
Instance parameter expressions for the split refer to the two parent setters. -/

structure Child where
  sid : String
  name : String
  primitive : String
  inputs : Nat
  outputs : Nat
  parameters : List (String × String)

def reinterpretParams (signed : Bool) : List (String × String) :=
  [("force_arith_type","on"), ("arith_type",if signed then "Signed  (2's comp)" else "Unsigned"),
   ("force_bin_pt","on"), ("bin_pt",if signed then "bin_pt" else "0"),
   ("has_advanced_control","0")]

def sliceParams (high : Bool) : List (String × String) :=
  [("nbits","n_bits"), ("boolean_output","off"),
   ("mode",if high then "Upper Bit Location + Width" else "Lower Bit Location + Width"),
   ("bit1","0"), ("base1","MSB of Input"), ("bit0","0"), ("base0","LSB of Input"),
   ("has_advanced_control","0")]

def children : NodeId → List Child
  | .split =>
    [⟨"4:1","c","Inport",0,1,[("Port","1")]⟩,
     ⟨"4:2","force_im","xbsIndex_r4/Reinterpret",1,1,reinterpretParams true⟩,
     ⟨"4:3","force_re","xbsIndex_r4/Reinterpret",1,1,reinterpretParams true⟩,
     ⟨"4:4","slice_im","xbsIndex_r4/Slice",1,1,sliceParams false⟩,
     ⟨"4:5","slice_re","xbsIndex_r4/Slice",1,1,sliceParams true⟩,
     ⟨"4:6","re","Outport",1,0,[("Port","1")]⟩,
     ⟨"4:7","im","Outport",1,0,[("Port","2")]⟩]
  | .join =>
    [⟨"157:1","re","Inport",0,1,[("Port","1")]⟩,
     ⟨"157:2","im","Inport",0,1,[("Port","2")]⟩,
     ⟨"157:3","concat","xbsIndex_r4/Concat",2,1,[("num_inputs","2"),("has_advanced_control","0")]⟩,
     ⟨"157:4","force_im","xbsIndex_r4/Reinterpret",1,1,reinterpretParams false⟩,
     ⟨"157:5","force_re","xbsIndex_r4/Reinterpret",1,1,reinterpretParams false⟩,
     ⟨"157:6","c","Outport",1,0,[("Port","1")]⟩]
  | _ => []

def childWires : NodeId → List (String × String)
  | .split =>
    [("4:1#out:1","4:4#in:1"), ("4:1#out:1","4:5#in:1"),
     ("4:2#out:1","4:7#in:1"), ("4:3#out:1","4:6#in:1"),
     ("4:4#out:1","4:2#in:1"), ("4:5#out:1","4:3#in:1")]
  | .join =>
    [("157:2#out:1","157:4#in:1"), ("157:3#out:1","157:6#in:1"),
     ("157:1#out:1","157:5#in:1"), ("157:4#out:1","157:3#in:2"),
     ("157:5#out:1","157:3#in:1")]
  | _ => []

inductive InstanceTree where
  | block (sid : String) (sub : List InstanceTree)

def hierarchy : InstanceTree := .block "28" (nodes.map fun b =>
  .block b.sid ((children b.id).map fun child => .block child.sid []))

def inventory : InstanceTree → List String
  | .block sid sub => sid :: sub.flatMap inventory

theorem inventory_unfold (sid : String) (x : InstanceTree) (xs : List InstanceTree) :
    inventory (.block sid []) = [sid] ∧
    inventory (.block sid (x :: xs)) = sid :: (inventory x ++ xs.flatMap inventory) := by
  simp [inventory]

theorem recursive_inventory :
    hierarchy = .block "28" (nodes.map fun b =>
      .block b.sid ((children b.id).map fun child => .block child.sid [])) ∧
    inventory hierarchy = ["28","28:1","28:9","4:1","4:2","4:3","4:4","4:5","4:6","4:7",
      "28:4","28:3","28:10","157:1","157:2","157:3","157:4","157:5","157:6","28:6"] := by
  exact ⟨rfl, by simp [hierarchy, nodes, nodeDescriptor, children, inventory]⟩

theorem primitive_parameters :
    reinterpretParams true = [("force_arith_type","on"),("arith_type","Signed  (2's comp)"),
      ("force_bin_pt","on"),("bin_pt","bin_pt"),("has_advanced_control","0")] ∧
    reinterpretParams false = [("force_arith_type","on"),("arith_type","Unsigned"),
      ("force_bin_pt","on"),("bin_pt","0"),("has_advanced_control","0")] ∧
    sliceParams true = [("nbits","n_bits"),("boolean_output","off"),
      ("mode","Upper Bit Location + Width"),("bit1","0"),("base1","MSB of Input"),
      ("bit0","0"),("base0","LSB of Input"),("has_advanced_control","0")] ∧
    sliceParams false = [("nbits","n_bits"),("boolean_output","off"),
      ("mode","Lower Bit Location + Width"),("bit1","0"),("base1","MSB of Input"),
      ("bit0","0"),("base0","LSB of Input"),("has_advanced_control","0")] := ⟨rfl,rfl,rfl,rfl⟩

theorem source_parent_exact :
    nodes = [⟨.input,"in","28:1","Inport",none,0,1⟩,
      ⟨.split,"c_to_ri","28:9","Reference",some "$bdroot/c_to_ri",1,2⟩,
      ⟨.convertRe,"convert_re","28:4","Reference",some "xbsIndex_r4/Convert",1,1⟩,
      ⟨.convertIm,"convert_im","28:3","Reference",some "xbsIndex_r4/Convert",1,1⟩,
      ⟨.join,"ri_to_c","28:10","Reference",some "$bdroot/ri_to_c",2,1⟩,
      ⟨.output,"out","28:6","Outport",none,1,0⟩] ∧
    edges = [⟨⟨.convertIm,1⟩,⟨.join,2⟩⟩,⟨⟨.split,2⟩,⟨.convertIm,1⟩⟩,
      ⟨⟨.input,1⟩,⟨.split,1⟩⟩,⟨⟨.join,1⟩,⟨.output,1⟩⟩,
      ⟨⟨.convertRe,1⟩,⟨.join,1⟩⟩,⟨⟨.split,1⟩,⟨.convertRe,1⟩⟩] := ⟨rfl,rfl⟩

theorem converter_at_exact (c : Configuration) (id : NodeId) :
    converterAt c id = match id with
    | .convertRe | .convertIm => some ⟨"xbsIndex_r4/Convert","Fixed-point","Signed  (2's comp)",
        c.nOut,c.bpOut,c.quantization.sourceName,c.overflow.childName,c.latency,false,true,false,false⟩
    | _ => none := by cases id <;> rfl

theorem child_nodes_exact (id : NodeId) :
    children id = match id with
  | .split =>
    [⟨"4:1","c","Inport",0,1,[("Port","1")]⟩,
     ⟨"4:2","force_im","xbsIndex_r4/Reinterpret",1,1,reinterpretParams true⟩,
     ⟨"4:3","force_re","xbsIndex_r4/Reinterpret",1,1,reinterpretParams true⟩,
     ⟨"4:4","slice_im","xbsIndex_r4/Slice",1,1,sliceParams false⟩,
     ⟨"4:5","slice_re","xbsIndex_r4/Slice",1,1,sliceParams true⟩,
     ⟨"4:6","re","Outport",1,0,[("Port","1")]⟩,
     ⟨"4:7","im","Outport",1,0,[("Port","2")]⟩]
  | .join =>
    [⟨"157:1","re","Inport",0,1,[("Port","1")]⟩,
     ⟨"157:2","im","Inport",0,1,[("Port","2")]⟩,
     ⟨"157:3","concat","xbsIndex_r4/Concat",2,1,[("num_inputs","2"),("has_advanced_control","0")]⟩,
     ⟨"157:4","force_im","xbsIndex_r4/Reinterpret",1,1,reinterpretParams false⟩,
     ⟨"157:5","force_re","xbsIndex_r4/Reinterpret",1,1,reinterpretParams false⟩,
     ⟨"157:6","c","Outport",1,0,[("Port","1")]⟩]
  | _ => [] := by cases id <;> rfl

theorem child_wiring_exact (id : NodeId) :
    childWires id = match id with
  | .split =>
    [("4:1#out:1","4:4#in:1"), ("4:1#out:1","4:5#in:1"),
     ("4:2#out:1","4:7#in:1"), ("4:3#out:1","4:6#in:1"),
     ("4:4#out:1","4:2#in:1"), ("4:5#out:1","4:3#in:1")]
  | .join =>
    [("157:2#out:1","157:4#in:1"), ("157:3#out:1","157:6#in:1"),
     ("157:1#out:1","157:5#in:1"), ("157:4#out:1","157:3#in:2"),
     ("157:5#out:1","157:3#in:1")]
  | _ => [] := by cases id <;> rfl

end Casper.ComplexConvert
