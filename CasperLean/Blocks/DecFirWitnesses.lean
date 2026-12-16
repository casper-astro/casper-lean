import CasperLean.Blocks.DecFirContract

namespace Casper.DecFir

def smallWord (bits : Nat) : Word := ⟨⟨8, true, 0⟩, bits⟩

def distinctComponents : Inputs := fun _ side _ =>
  some (smallWord (if side = .real then 1 else 2))

theorem zero_latency_numeric_witness :
    (syncWitnessConfig 0).Valid ∧
      (dataExecute (syncWitnessConfig 0) {} distinctComponents 0).map
        (fun token => token.value.bits) = some 258 := by
  constructor
  · exact sync_witness_valid 0
  · rw [data_execute_correct]
    simp [dataSpecification, Config.pipelineDepth, Config.preSyncLatency,
      Config.outerLatency, syncWitnessConfig, frameResult, componentFrame,
      sumFrame, columnFrame, ceilLog2]
    decide

def laneWitnessConfig : Config :=
  { syncWitnessConfig 0 with lanes := 2, coeffs := [⟨1, 1⟩, ⟨0, 1⟩] }

def unequalLanes : Inputs := fun lane side _ =>
  some (smallWord (if side = .imag then 0 else if lane = 0 then 7 else 3))

/-- Reversing the coefficient slice is observable: coefficient 1 multiplies
lane 1, so this output is 3 rather than 7. -/
theorem lane_order_numeric_witness :
    laneWitnessConfig.Valid ∧
      (dataExecute laneWitnessConfig {} unequalLanes 0).map
        (fun token => token.value.bits) = some 768 := by
  constructor
  · simp [Config.Valid, laneWitnessConfig, syncWitnessConfig, Config.originalColumns,
      selectFold]
  · rw [data_execute_correct]
    simp [dataSpecification, Config.pipelineDepth, Config.preSyncLatency,
      Config.outerLatency, laneWitnessConfig, syncWitnessConfig, frameResult,
      componentFrame, sumFrame, columnFrame, ceilLog2]
    decide

def foldedNumericConfig : Config :=
  { syncWitnessConfig 0 with folded := true, coeffs := [⟨1, 1⟩, ⟨1, 1⟩] }

def increasingReal : Inputs := fun _ side t =>
  some (smallWord (if side = .real then t + 1 else 0))

/-- The folded return uses the previous frame, even with zero arithmetic
latency. An incorrectly undelayed backward path would produce 4 here. -/
theorem folded_age_numeric_witness :
    foldedNumericConfig.Valid ∧
      dataExecute foldedNumericConfig {} increasingReal 0 = none ∧
      (dataExecute foldedNumericConfig {} increasingReal 1).map
        (fun token => token.value.bits) = some 768 := by
  constructor
  · simp [Config.Valid, foldedNumericConfig, syncWitnessConfig, Config.originalColumns,
      selectFold, exactSymmetric]
  · simp only [data_execute_correct]
    simp [dataSpecification, Config.pipelineDepth, Config.preSyncLatency,
      Config.outerLatency, foldedNumericConfig, syncWitnessConfig, frameResult,
      componentFrame, sumFrame, columnFrame, ceilLog2]
    decide

def columnWitnessConfig : Config :=
  { syncWitnessConfig 0 with columns := 2, coeffs := [⟨1, 1⟩, ⟨0, 1⟩] }

/-- Two ordinary columns with the non-symmetric slice [1, 0] on a ramp. Column
zero's coefficient multiplies the newest sample, so frame 1 carries 2 (packed
512); the opposite column-age order would carry 1 (packed 256). Frame 0 lacks
column one's older sample. -/
theorem column_order_numeric_witness :
    columnWitnessConfig.Valid ∧
      dataExecute columnWitnessConfig {} increasingReal 0 = none ∧
      (dataExecute columnWitnessConfig {} increasingReal 1).map
        (fun token => token.value.bits) = some 512 := by
  constructor
  · unfold Config.Valid
    decide
  · simp only [data_execute_correct]
    simp [dataSpecification, Config.pipelineDepth, Config.preSyncLatency,
      Config.outerLatency, columnWitnessConfig, syncWitnessConfig, frameResult,
      componentFrame, sumFrame, columnFrame, ceilLog2]
    decide

def isolatedComponents : Inputs := fun _ side t =>
  if t = 0 then some (smallWord (if side = .real then 1 else 2)) else none

/-- An old token drains through the pipeline when the current input is
absent; optional absence is not a current-clock valid gate. -/
theorem pipeline_drain_witness :
    dataExecute (syncWitnessConfig 2) {} isolatedComponents 0 = none ∧
    dataExecute (syncWitnessConfig 2) {} isolatedComponents 1 = none ∧
    (dataExecute (syncWitnessConfig 2) {} isolatedComponents 2).map
      (fun token => token.value.bits) = some 258 ∧
    dataExecute (syncWitnessConfig 2) {} isolatedComponents 3 = none := by
  simp only [data_execute_correct]
  simp [dataSpecification, Config.pipelineDepth, Config.preSyncLatency,
    Config.outerLatency, syncWitnessConfig, frameResult, componentFrame,
    sumFrame, columnFrame, ceilLog2]
  decide

theorem rounding_modes_witness :
    Casper.FirDblTap.decode (convertValue
      { syncWitnessConfig 0 with quantization := .truncate } {}
      ⟨⟨8, true, 1⟩, 5⟩) = 2 ∧
    Casper.FirDblTap.decode (convertValue
      { syncWitnessConfig 0 with quantization := .tiesAway } {}
      ⟨⟨8, true, 1⟩, 5⟩) = 3 ∧
    Casper.FirDblTap.decode (convertValue
      { syncWitnessConfig 0 with quantization := .tiesEven } {}
      ⟨⟨8, true, 1⟩, 5⟩) = 2 ∧
    Casper.FirDblTap.decode (convertValue
      { syncWitnessConfig 0 with quantization := .tiesAway } {}
      ⟨⟨8, true, 1⟩, 251⟩) = -3 ∧
    Casper.FirDblTap.decode (convertValue
      { syncWitnessConfig 0 with quantization := .tiesEven } {}
      ⟨⟨8, true, 1⟩, 251⟩) = -2 := by
  decide

theorem overflow_modes_witness :
    Casper.FirDblTap.decode (convertValue { syncWitnessConfig 0 with outWidth := 4 }
      { outputOverflow := .wrap } (smallWord 10)) = -6 ∧
    Casper.FirDblTap.decode (convertValue { syncWitnessConfig 0 with outWidth := 4 }
      { outputOverflow := .saturate } (smallWord 10)) = 7 := by
  decide

theorem negative_coefficient_witness :
    Casper.FirDblTap.decode (coefficientWord
      { syncWitnessConfig 0 with coeffs := [⟨-1, 2⟩], coeffBP := 4 } {} 0 0) = -8 := by
  decide

def shiftWitnessConfig : Config :=
  { syncWitnessConfig 0 with outWidth := 4, lshift := 1 }

def shiftWitnessWord : Word := ⟨⟨4, true, 0⟩, 5⟩

/-- Full-precision Shift wraps within its input format, as `Netlist.shift`.
The four-bit signed code 5 shifted left once becomes -6, which a saturating
four-bit Convert passes unchanged. A width-growing exact shift would instead
present 10 and saturate to 7. -/
theorem shift_wraps_before_saturation_witness :
    Casper.FirDblTap.decode
        (finalValue shiftWitnessConfig { outputOverflow := .saturate } shiftWitnessWord) = -6 ∧
      Casper.FirDblTap.decode
        (convertValue shiftWitnessConfig { outputOverflow := .saturate }
          (Casper.FirDblTap.encode ⟨4 + 1 + 1, true, 0⟩ .wrap
            (Casper.FirDblTap.decode shiftWitnessWord * Casper.FirDblTap.pow2 1))) = 7 := by
  decide


/-- Saved SLX and generated mask disclosures. The archived pulse counter is
listed to distinguish it from the instantiated sync_pipeline. -/
def treeMaskValues : List String :=
  ["2","1","Fabric","on","off","off","single","0","0"]

def treeCallbackKeys : List String :=
  ["n_inputs","csp_latency","adder_imp","dvalid_en","floating_point","float_type",
   "exp_width","frac_width","first_stage_hdl"]

def libraryArgs : Arguments :=
  callback { readFields [] with lanes := .number "double" 0 }

def savedSubsystems : List (String × Nat × String × String) :=
  [("adder_tree",414,"[3, 2]","latency 1"),("ri_to_c",157,"[2, 1]",""),
   ("sync_delay",237,"[1, 1]","DelayLen=4")]

theorem mask_disclosure :
    sourceRevision = "ae0a1f9e9c6024a59410d6ca41f0443e9f646898" ∧
    sourceCatalogEntry = "casper_library_downconverter/dec_fir" ∧
    sourceMaskCoefficientLiteral = "0.10000000000000000555111512312578" ∧
    libraryArgs = [("n_inputs",.number "double" 0),("coeff",.vector "double" none
      [⟨3602879701896397,36028797018963968⟩]),("n_bits",.number "double" 8),
      ("n_bits_bp",.number "double" 7),("quantization",.text "Round  (unbiased: +/- Inf)"),
      ("add_latency",.number "double" 1),("mult_latency",.number "double" 2),
      ("conv_latency",.number "double" 2),("coeff_bit_width",.number "double" 25),
      ("coeff_bin_pt",.number "double" 24),("absorb_adders",.text "on"),
      ("adder_imp",.text "DSP48"),("lshift",.number "double" 1)] ∧
    sourceAdderTreeMaskKeys = ["n_inputs","csp_latency","adder_imp","first_stage_hdl",
      "floating_point","dvalid_en","float_type","frac_width","exp_width"] ∧
    treeMaskValues = ["2","1","Fabric","on","off","off","single","0","0"] ∧
    treeCallbackKeys = ["n_inputs","csp_latency","adder_imp","dvalid_en","floating_point",
      "float_type","exp_width","frac_width","first_stage_hdl"] ∧
    savedSubsystems = [("adder_tree",414,"[3, 2]","latency 1"),("ri_to_c",157,"[2, 1]",""),
      ("sync_delay",237,"[1, 1]","DelayLen=4")] := by decide

theorem full_mask_defaults :
    maskDefaults = ⟨0,[⟨3602879701896397,36028797018963968⟩],"double",true,none,8,some 7,
      25,24,1,2,2,some 1,.tiesAway,true,.dsp48⟩ ∧
    fallbackDefaults = ⟨1,[⟨3602879701896397,36028797018963968⟩],"double",true,none,8,some 7,
      25,24,1,2,2,some 1,.tiesAway,true,.dsp48⟩ := by decide

theorem array_guards (r : RawConfig) :
    (r.shapeCoherent ↔ match r.coeffShape with
      | none => True | some (m,n) => r.coeffs.length = m*n) ∧
    r.isVector = (match r.coeffShape with
      | none => true | some (m,n) => (m == 1 || n == 1)) ∧
    (r.hasWide = true ↔ ∃ x ∈ r.coeffs, wideFactor r.coeffKind x = true) := by
  cases h : r.coeffShape <;> simp [RawConfig.shapeCoherent,RawConfig.isVector,
    RawConfig.hasWide,h,List.any_eq_true]

theorem exact_value_key (x : DecimalCoeff) :
    x.value = (x.num / (x.num.natAbs.gcd x.den : Int), x.den / x.num.natAbs.gcd x.den) := rfl

theorem error_partition (r : RawConfig) :
    resolve r = match validate r with
      | some e => .adapterError e
      | none => if r.nInputs = 0 then .empty else
        match drawError r with
        | none => .active (sourceConfig r)
        | some e => .adapterError e := by
  cases h : validate r <;> cases d : drawError r <;> simp [resolve,h,d]

theorem graph_policy {G : Type} (old empty : G) (draw : Config → G) (c : Config) (e : AdapterError) :
    applyInitializer old empty draw (.draw (.active c)) = some (draw c) ∧
    applyInitializer old empty draw (.draw .empty) = some empty ∧
    applyInitializer old empty draw .maskMismatch = some old ∧
    applyInitializer old empty draw .evaluationFailure = some old ∧
    applyInitializer old empty draw (.rejected e) = some old ∧
    applyInitializer old empty draw .rewireFailure = none ∧
    applyInitializer old empty draw (.draw (.adapterError e)) = none ∧
    resolvedSourcePorts (.active c) = some (sourceInputPorts c,sourceOutputPorts) ∧
    resolvedSourcePorts (.adapterError e) = none := by
  simp [applyInitializer,resolvedSourcePorts]

def annotation : Resolution → Option String
  | .empty => some ""
  | .active c => some (toString c.coeffs.length ++ " taps\n" ++ toString c.outWidth ++ "_" ++
      toString c.outBP ++ " r/i")
  | .adapterError _ => none

theorem annotations (c : Config) (e : AdapterError) :
    annotation .empty = some "" ∧ annotation (.adapterError e) = none ∧
    annotation (.active c) = some (toString c.coeffs.length ++ " taps\n" ++ toString c.outWidth ++
      "_" ++ toString c.outBP ++ " r/i") := ⟨rfl,rfl,rfl⟩

/-- The reuse lookup receives distinct handles of matching direct children.
Source identity is the case-insensitive normalized library or built-in name. -/
inductive Action | create | retain | replace | forced | ambiguous
  deriving DecidableEq, Repr

def reuse (count : Nat) (matchesSource force : Bool) : Action :=
  if count = 0 then .create else if 1 < count then .ambiguous else
  if matchesSource then .retain else if force then .forced else .replace

def reuseTree (present current matchesSource force : Bool) : Action :=
  if present && !current then .replace else reuse (if present then 1 else 0) matchesSource force

theorem child_reuse (n : Nat) (p current same force : Bool) :
    reuse n same force =
      (if n = 0 then .create else if 1 < n then .ambiguous else
       if same then .retain else if force then .forced else .replace) ∧
    reuseTree p current same force =
      (if !p then .create else if !current then .replace else if same then .retain else
       if force then .forced else .replace) := by
  refine ⟨rfl,?_⟩
  cases p <;> cases current <;> rfl

def columnDefaults : Arguments :=
  [("n_inputs",.number "double" 1),("coeff",.vector "double" none
    [⟨3602879701896397,36028797018963968⟩]),("add_latency",.number "double" 2),
    ("mult_latency",.number "double" 3),("coeff_bit_width",.number "double" 25),
    ("coeff_bin_pt",.number "double" 24),("first_stage_hdl",.text "off"),("adder_imp",.text "Fabric")]

def columnKind (c : Config) : String :=
  if c.coeffKind = "int64" ∨ c.coeffKind = "uint64" then c.coeffKind else "double"

def implText : AdderImpl → String
  | .behavioral => "Behavioral"
  | .fabric => "Fabric"
  | .dsp48 => "DSP48"

def columnArgs (c : Config) (i : Nat) : Arguments :=
  [("n_inputs",.number "double" c.lanes),
   ("coeff",.vector (columnKind c) none ((sourceColumnCoefficients c i).map
     (fun x => readLiteral (serialize c.coeffKind x)))),
   ("mult_latency",.number "double" c.multLatency),("add_latency",.number "double" c.addLatency),
   ("coeff_bit_width",.number "double" c.coeffWidth),("coeff_bin_pt",.number "double" c.coeffBP),
   ("first_stage_hdl",.text (if c.absorbAdders then "on" else "off")),
   ("adder_imp",.text (implText c.adderImpl))]

def columnKey (c : Config) (i : Nat) : Key :=
  [("defaults",.defaults columnDefaults),("fir_draw_version",.arg (.number "double" 4))] ++
    (columnArgs c i).map (fun x => (x.1,.arg x.2)) ++
    [("coeff_text",.expression (if c.lanes = 0 then [] else
      (sourceColumnCoefficients c i).map (fun x =>
        serialize (columnKind c) (readLiteral (serialize c.coeffKind x)))))]

theorem column_defaults_contract :
    columnDefaults = [("n_inputs",.number "double" 1),("coeff",.vector "double" none
      [⟨3602879701896397,36028797018963968⟩]),("add_latency",.number "double" 2),
      ("mult_latency",.number "double" 3),("coeff_bit_width",.number "double" 25),
      ("coeff_bin_pt",.number "double" 24),("first_stage_hdl",.text "off"),("adder_imp",.text "Fabric")] ∧
    implText .behavioral = "Behavioral" ∧ implText .fabric = "Fabric" ∧ implText .dsp48 = "DSP48" := by
  decide

theorem column_arguments (c : Config) (i : Nat) :
    let xs := (sourceColumnCoefficients c i).map (fun x => readLiteral (serialize c.coeffKind x))
    let k := if c.coeffKind = "int64" ∨ c.coeffKind = "uint64" then c.coeffKind else "double"
    columnKey c i = [("defaults",.defaults columnDefaults),("fir_draw_version",.arg (.number "double" 4)),
      ("n_inputs",.arg (.number "double" c.lanes)),("coeff",.arg (.vector k none xs)),
      ("mult_latency",.arg (.number "double" c.multLatency)),("add_latency",.arg (.number "double" c.addLatency)),
      ("coeff_bit_width",.arg (.number "double" c.coeffWidth)),("coeff_bin_pt",.arg (.number "double" c.coeffBP)),
      ("first_stage_hdl",.arg (.text (if c.absorbAdders then "on" else "off"))),
      ("adder_imp",.arg (.text (implText c.adderImpl))),
      ("coeff_text",.expression (if c.lanes = 0 then [] else xs.map (serialize k)))] := by
  simp only [List.map_map, Function.comp_def]
  rfl

def columnHit (hash : HashFn) (s : Saved) (c : Config) (i : Nat) : Bool :=
  let key := columnKey c i
  s.version == some 3 && s.state == some (hash key) && s.snapshot == some key &&
    s.parameters.bind (fun ps => ps.reverse.lookup "coeff_text") ==
      key.reverse.lookup "coeff_text"

inductive ChildResult | untouched | invalid | preserved | rebuilt | failed
  deriving DecidableEq, Repr

def columnDecision (redraw : Bool) (action : Action) (hash : HashFn) (s : Saved)
    (c : Config) (i : Nat) : ChildResult :=
  if !redraw then .untouched
  else if action = .ambiguous then .failed
  else if c.lanes ≠ 0 ∧ c.coeffWidth = 0 then .invalid
  else if (action = .retain ∨ action = .forced) ∧ columnHit hash s c i then .preserved
  else .rebuilt

theorem independent_child_cache (redraw : Bool) (action : Action) (hash : HashFn) (s : Saved)
    (c : Config) (i : Nat) :
    let k := columnKey c i
    columnDecision redraw action hash s c i =
      if !redraw then .untouched else if action = .ambiguous then .failed
      else if c.lanes ≠ 0 ∧ c.coeffWidth = 0 then .invalid
      else if (action = .retain ∨ action = .forced) ∧ s.version = some 3 ∧ s.state = some (hash k) ∧
        s.snapshot = some k ∧ s.parameters.bind (fun ps => ps.reverse.lookup "coeff_text") =
          k.reverse.lookup "coeff_text" then .preserved else .rebuilt := by
  simp [columnDecision,columnHit,and_assoc]

def treeArgs (c : Config) (inner : Bool) : Arguments :=
  let n := if inner then c.lanes else c.columns
  let first := if inner then c.absorbAdders else c.outerFirstStageHdl
  let imp := ("adder_imp",Argument.text (implText c.adderImpl))
  let hdl := ("first_stage_hdl",Argument.text (if first then "on" else "off"))
  [("n_inputs",.number "double" n),("csp_latency",.number "double" c.addLatency)] ++
    (if inner then [hdl,imp] else [imp,hdl])

theorem tree_requests (c : Config) :
    treeArgs c true = [("n_inputs",.number "double" c.lanes),("csp_latency",.number "double" c.addLatency),
      ("first_stage_hdl",.text (if c.absorbAdders then "on" else "off")),("adder_imp",.text (implText c.adderImpl))] ∧
    treeArgs c false = [("n_inputs",.number "double" c.columns),("csp_latency",.number "double" c.addLatency),
      ("adder_imp",.text (implText c.adderImpl)),
      ("first_stage_hdl",.text (if c.lanes = 1 ∧ c.absorbAdders then "on" else "off"))] := by
  by_cases h : c.lanes = 1 <;> simp [treeArgs,Config.outerFirstStageHdl,h]

theorem wide_values_and_guards :
    validate { fallbackDefaults with coeffKind := "int64", coeffs := [⟨9007199254740993,1⟩], coeffWidth := 4097 } = some .wideWidth ∧
    validate { fallbackDefaults with coeffKind := "uint64", coeffs := [⟨18446744073709551615,1⟩], pointValid := false } = some .invalidPoint ∧
    validate { fallbackDefaults with coeffKind := "int64", coeffs := [⟨9007199254740992,1⟩], coeffWidth := 4097 } = none ∧
    Casper.FirDblTap.decode (coefficientWord {syncWitnessConfig 0 with coeffWidth := 65, coeffKind := "uint64",coeffs := [⟨18446744073709551615,1⟩]} {} 0 0) = 18446744073709551615 := by
  decide


/-- Tap arguments after the column mask has evaluated the reversed slice.
    Decimal factors in the child workspace are double. Integer word pairs
    restore the class of the original 64-bit vector. -/
def tapScalar (c : Config) (i j : Nat) : Casper.FirDblTap.Scalar :=
  let x := resolvedFactor c i j
  if c.coeffKind = "int64" then .int64 x.num
  else if c.coeffKind = "uint64" then .uint64 x.num
  else .floating "double" x

def doubleTapMask (c : Config) (i j : Nat) : Casper.FirDblTap.TapMask :=
  ⟨tapScalar c i j, ⟨"double",some c.addLatency,""⟩, ⟨"double",some c.multLatency,""⟩,
   ⟨"double",some c.coeffWidth,""⟩, ⟨"double",some c.coeffBP,""⟩⟩

def scalarTapArgs (c : Config) (i j : Nat) : Casper.FirDblTap.Arguments :=
  [("factor",.factor (tapScalar c i j)),("csp_latency",.field ⟨"double",some c.multLatency,""⟩),
   ("coeff_bit_width",.field ⟨"double",some c.coeffWidth,""⟩),
   ("coeff_bin_pt",.field ⟨"double",some c.coeffBP,""⟩)]

def tapArgs (c : Config) (i j : Nat) : Casper.FirDblTap.Arguments :=
  if c.folded then Casper.FirDblTap.maskArgs (doubleTapMask c i j) else scalarTapArgs c i j

theorem tap_arguments (c : Config) (i j : Nat) :
    let x := resolvedFactor c i j
    let v : Casper.FirDblTap.Scalar := if c.coeffKind = "int64" then .int64 x.num
      else if c.coeffKind = "uint64" then .uint64 x.num else .floating "double" x
    tapArgs c i j = [("factor",.factor v)] ++
      (if c.folded then [("add_latency",.field ⟨"double",some c.addLatency,""⟩),
        ("mult_latency",.field ⟨"double",some c.multLatency,""⟩)] else
        [("csp_latency",.field ⟨"double",some c.multLatency,""⟩)]) ++
      [("coeff_bit_width",.field ⟨"double",some c.coeffWidth,""⟩),
       ("coeff_bin_pt",.field ⟨"double",some c.coeffBP,""⟩)] := by
  unfold tapArgs
  cases c.folded <;> rfl

theorem tap_feed_selection (c : Config) (i j : Nat) :
    let x := (c.coeffs[i*c.lanes+(c.lanes-1-j)]?).getD ⟨0,1⟩
    Casper.FirDblTap.selectFeed (tapScalar c i j) =
      (if wideFactor c.coeffKind x then .split ((x.num / 2^32) % 2^33) (x.num % 2^32)
       else if c.coeffKind = "int64" ∨ c.coeffKind = "uint64" then .asDouble else .direct) := by
  have hn : (resolvedFactor c i j).num = (selectedCoefficient c i j).num := by
    simp only [resolvedFactor, tapLiteral, (literal_contract _ _).2]
    split <;> rfl
  by_cases hs : c.coeffKind = "int64"
  · simp only [tapScalar, hs, ite_true, hn, wideFactor, Casper.FirDblTap.selectFeed,
      Casper.FirDblTap.integerFeed, true_or]
    rfl
  · by_cases hu : c.coeffKind = "uint64"
    · simp only [tapScalar, hu, ite_true, hn, wideFactor,
        Casper.FirDblTap.selectFeed, Casper.FirDblTap.integerFeed, or_true]
      rfl
    · simp [tapScalar, hs, hu, wideFactor, Casper.FirDblTap.selectFeed]

theorem active_taps_nonempty (r : RawConfig) (c : Config) (h : resolve r = .active c) (i j : Nat) :
    0 < c.coeffWidth ∧
    Casper.FirDblTap.prepare (tapArgs c i j) ≠ .clear := by
  have pos := (resolve_active_valid r c h).2.2.2.1
  refine ⟨pos, ?_⟩
  have ne : (c.coeffWidth : Int) ≠ 0 := by omega
  unfold tapArgs
  split
  · rw [Casper.FirDblTap.preparation_contract]
    simp only [doubleTapMask, Option.some.injEq, ne, ite_false]
    split <;> simp
    split <;> simp
  · simp only [scalarTapArgs, Casper.FirDblTap.prepare, Casper.FirDblTap.readLocals,
      Casper.FirDblTap.localReads, List.map_cons, List.map_nil]
    change (if some (c.coeffWidth : Int) = some 0 then Casper.FirDblTap.Preparation.clear else
      Casper.FirDblTap.validateFeed (Casper.FirDblTap.selectFeed (tapScalar c i j))
        (some c.coeffWidth) (some c.coeffBP)) ≠ _
    simp only [Option.some.injEq,ne,ite_false]
    unfold Casper.FirDblTap.validateFeed
    split <;> simp
    split <;> simp

/-- Fixed-point tree stage counts, singleton bypass and odd-tail delays. -/
def stageSources (n : Nat) : List (Nat × Option Nat) :=
  (List.range ((n+1)/2)).map fun j => (2*j, if j < n/2 then some (2*j+1) else none)

theorem stage_pairing (n : Nat) :
    stageSources n = (List.range ((n+1)/2)).map (fun j =>
      (2*j, if 2*j+1 < n then some (2*j+1) else none)) := by
  unfold stageSources
  apply List.map_congr_left
  intro j _
  split <;> split <;> first | rfl | omega

def treeSync (n latency : Nat) : Option Nat :=
  let depth := ceilLog2 n * latency
  if depth = 0 then none else some depth

theorem tree_sync_path (n latency : Nat) :
    treeSync n latency = if n ≤ 1 ∨ latency = 0 then none else some (ceilLog2 n * latency) := by
  have h : ceilLog2 n = 0 ↔ n ≤ 1 := by simpa using ceilLog2_le_iff n 0
  simp [treeSync,Nat.mul_eq_zero,h]

def getTreeLatency (args : Arguments) : Argument :=
  ((args.lookup "csp_latency").or (args.lookup "latency")).getD (.number "double" 1)

theorem tree_latency_precedence (a : Arguments) :
    getTreeLatency a = match a.lookup "csp_latency" with
    | some n => n
    | none => (a.lookup "latency").getD (.number "double" 1) := by
  cases h : a.lookup "csp_latency" <;> simp [getTreeLatency,h]

theorem active_width_and_count (r : RawConfig) (c : Config) (h : resolve r = .active c) :
    0 < r.coeffWidth ∧ 0 < r.nInputs ∧ r.coeffs ≠ [] ∧ r.coeffs.length % r.nInputs.toNat = 0 ∧
      c.coeffs = r.coeffs := by
  have g := active_implies_resolvable r c h
  refine ⟨g.2.1,g.1,?_,g.2.2.2.2.2.2.2.2.1,?_⟩
  · simpa using g.2.2.2.2.2.2.2.1
  · rw [resolved_config_unique r c h]
    rfl

/-- Two lanes, two columns before folding. Distinct lanes and times expose
both reversals. Input rows (7,3) and (4,9) give 2*(4+3) + (9+7) = 30. -/
def foldedTwo : Config :=
  {syncWitnessConfig 0 with folded := true, lanes := 2, coeffs := [⟨1,1⟩,⟨2,1⟩,⟨2,1⟩,⟨1,1⟩]}

def twoRows : Inputs := fun j side t =>
  some (smallWord (if side = .imag then 0 else if t = 0 then
    (if j = 0 then 7 else 3) else if j = 0 then 4 else 9))

theorem folded_two_lane_value :
    foldedTwo.Valid ∧ dataExecute foldedTwo {} twoRows 0 = none ∧
    (dataExecute foldedTwo {} twoRows 1).map (fun o => o.value.bits) = some 7680 := by
  constructor
  · unfold Config.Valid
    decide
  · simp only [data_execute_correct]
    simp [dataSpecification, Config.pipelineDepth, Config.preSyncLatency, Config.outerLatency,
      foldedTwo, syncWitnessConfig, frameResult, componentFrame, sumFrame, columnFrame, ceilLog2]
    decide


/-- A constructive valid folded shape for every positive pair of dimensions. -/
theorem folded_all_shapes (n k : Nat) (hn : 0 < n) (hk : 0 < k) :
    ∃ c : Config, c.Valid ∧ c.folded = true ∧ c.lanes = n ∧ c.columns = k := by
  let xs := List.replicate (n * (2*k)) oneCoefficient
  have hp : 0 < n * (2*k) := Nat.mul_pos hn (by omega)
  have hq : (n * (2*k)) / n = 2*k := Nat.mul_div_cancel_left _ hn
  have he : (n * (2*k)) % 2 = 0 := by
    rw [← Nat.mul_assoc, Nat.mul_right_comm]
    simp
  have hfold : selectFold n xs = true := by
    simp [xs,selectFold,exactSymmetric,Nat.ne_of_gt hn,Nat.ne_of_gt hp,hq,he,List.reverse_replicate]
  refine ⟨{ordinaryWitness n k with folded := true, coeffs := xs}, ?_,rfl,rfl,rfl⟩
  refine ⟨hn,hk,by simp [ordinaryWitness],by simp [ordinaryWitness],?_,?_,hfold.symm⟩
  · exact List.length_replicate
  · intro a ha
    have eq := (List.mem_replicate.mp ha).2
    subst a
    decide

def treeDefaults : Arguments :=
  [("n_inputs",.number "double" 3),("csp_latency",.number "double" 1),
   ("first_stage_hdl",.text "off"),("adder_imp",.text "Fabric"),("dvalid_en",.text "off"),
   ("floating_point",.text "off"),("float_type",.text "single"),
   ("exp_width",.number "double" 8),("frac_width",.number "double" 24)]

def treeKey (a : Arguments) : Key :=
  [("defaults",.defaults treeDefaults),("adder_tree_draw_version",.arg (.number "double" 5)),
   ("draw_version",.arg (.number "double" 3))] ++ a.map (fun p => (p.1,.arg p.2))

theorem tree_state_order (a : Arguments) :
    treeKey a = [("defaults",.defaults [
      ("n_inputs",.number "double" 3),("csp_latency",.number "double" 1),
      ("first_stage_hdl",.text "off"),("adder_imp",.text "Fabric"),("dvalid_en",.text "off"),
      ("floating_point",.text "off"),("float_type",.text "single"),
      ("exp_width",.number "double" 8),("frac_width",.number "double" 24)]),
      ("adder_tree_draw_version",.arg (.number "double" 5)),
      ("draw_version",.arg (.number "double" 3))] ++ a.map (fun (name,x) => (name,.arg x)) := rfl

def treeHit (hash : HashFn) (s : Saved) (args : Arguments) : Bool :=
  s.version == some 3 && s.state == some (hash (treeKey args)) &&
    s.snapshot == some (treeKey args)

theorem tree_cache_iff (hash : HashFn) (s : Saved) (args : Arguments) :
    treeHit hash s args = true ↔ s.version = some 3 ∧ s.state = some (hash (treeKey args)) ∧
      s.snapshot = some (treeKey args) := by simp [treeHit,and_assoc]

/-- The parsed redraw keeps original mask data in the key, even though
the local vector used for the expression has been reshaped. -/
theorem vector_orientation_misses (hash : HashFn) (r : RawConfig) (n : Nat) (hn : 1 < n)
    (xs : List DecimalCoeff) (rest : Arguments) :
    let row := ("coeff",Argument.vector r.coeffKind (some (1,n)) xs) :: rest
    let col := ("coeff",Argument.vector r.coeffKind (some (n,1)) xs) :: rest
    cacheHit hash (saveState hash false (stateArgs row r)) col r = false := by
  apply collision_rejected
  simp [Nat.ne_of_gt hn]

theorem inactive_callback (ok lib failed : Bool) (hash : HashFn) (s : Saved) :
    runCallback true ok true true lib failed libraryArgs hash s =
      if !ok then (.evaluationFailure,s)
      else if cacheHit hash s libraryArgs maskDefaults then (.keepExisting,s)
      else if failed then (.rewireFailure,invalidate s)
      else (.draw .empty, saveState hash lib (stateArgs libraryArgs maskDefaults)) := by
  rw [callback_lifecycle _ _ _ _ _ _ _ _ maskDefaults (by rfl)]
  rfl

/-- All four value constructors, including invalid evaluated fields and
unknown strings. Classes on numbers are retained in the incoming snapshot. -/
theorem field_decoders (x : Argument) :
    numberOf x = (match x with | .number _ n => some n | _ => none) ∧
    parseSwitch x = (match x with
      | .text "on" => some true | .text "off" => some false | _ => none) ∧
    parseImpl x = (match x with
      | .text "Behavioral" => some .behavioral | .text "Fabric" => some .fabric
      | .text "DSP48" => some .dsp48 | _ => none) ∧
    parseQuant x = (match x with
      | .text "Truncate" => some .truncate
      | .text "Round  (unbiased: +/- Inf)" => some .tiesAway
      | .text "Round  (unbiased: Even Values)" => some .tiesEven
      | _ => none) := by
  cases x <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Change one field at a time in a valid active call. A bad coefficient
point is deferred to the width-dependent guard. The legacy paths skip both
optional lookups, and a disabled instance keeps its original argument list. -/
theorem malformed_fields (id : String) :
    let f := readFields []
    let bad := Argument.invalid id
    parseFields {f with lanes := bad} true true = none ∧
    parseFields {f with coefficients := bad} true true = none ∧
    parseFields {f with bits := bad} true true = none ∧
    parseFields {f with point := bad} true true = none ∧
    parseFields {f with quant := bad} true true = none ∧
    parseFields {f with add := bad} true true = none ∧
    parseFields {f with mult := bad} true true = none ∧
    parseFields {f with conv := bad} true true = none ∧
    parseFields {f with width := bad} true true = none ∧
    parseFields {f with bp := bad} true true =
      some {fallbackDefaults with pointValid := false, coeffBP := 0} ∧
    parseFields {f with absorb := bad} true true = none ∧
    parseFields {f with impl := bad} true true = none ∧
    parseFields {f with shift := bad} true true = none ∧
    parseFields {f with shift := bad, point := bad} false false =
      some {fallbackDefaults with lshift := none, outBP := none} := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mask_first (a : Arguments) (ok hs hp lib failed : Bool) (hash : HashFn) (s : Saved) :
    runCallback false ok hs hp lib failed a hash s = (.maskMismatch,s) := rfl

/-- The parent's last two writes have the opposite order from the column
callback. A fresh column evaluates the latter to form the key. -/
def columnWrites (c : Config) (i : Nat) : Arguments :=
  let a := columnArgs c i
  a.take 6 ++ (a.drop 6).reverse

theorem column_write_order (c : Config) (i : Nat) :
    (columnWrites c i).map Prod.fst = ["n_inputs","coeff","mult_latency","add_latency",
      "coeff_bit_width","coeff_bin_pt","adder_imp","first_stage_hdl"] ∧
    (columnArgs c i).map Prod.fst = ["n_inputs","coeff","mult_latency","add_latency",
      "coeff_bit_width","coeff_bin_pt","first_stage_hdl","adder_imp"] ∧
    (columnWrites c i).lookup "adder_imp" = some (.text (implText c.adderImpl)) ∧
    (columnWrites c i).lookup "first_stage_hdl" =
      some (.text (if c.absorbAdders then "on" else "off")) := ⟨rfl,rfl,rfl,rfl⟩

/-- SID 414 contributes five evaluated fields that the parent does not set.
Use their actual evaluated classes in the callback and in the hash input. -/
def treeCallback (c : Config) (inner : Bool) (dv fp ft exp frac : Argument) : Arguments :=
  let a := treeArgs c inner
  let read := fun k => (a.lookup k).getD (.invalid k)
  [("n_inputs",read "n_inputs"),("csp_latency",read "csp_latency"),
   ("adder_imp",read "adder_imp"),("dvalid_en",dv),("floating_point",fp),
   ("float_type",ft),("exp_width",exp),("frac_width",frac),
   ("first_stage_hdl",read "first_stage_hdl")]

theorem tree_callback_snapshot (c : Config) (inner : Bool) (dv fp ft exp frac : Argument) :
    let k := treeCallback c inner dv fp ft exp frac
    k.map Prod.fst = treeCallbackKeys ∧
    treeKey k = [("defaults",.defaults treeDefaults),
      ("adder_tree_draw_version",.arg (.number "double" 5)),("draw_version",.arg (.number "double" 3)),
      ("n_inputs",.arg (.number "double" (if inner then c.lanes else c.columns))),
      ("csp_latency",.arg (.number "double" c.addLatency)),
      ("adder_imp",.arg (.text (implText c.adderImpl))),("dvalid_en",.arg dv),
      ("floating_point",.arg fp),("float_type",.arg ft),("exp_width",.arg exp),("frac_width",.arg frac),
      ("first_stage_hdl",.arg (.text (if (inner = true ∨ c.lanes = 1) ∧ c.absorbAdders
        then "on" else "off")))] := by
  cases inner <;> by_cases h : c.lanes = 1 <;>
    simp [treeCallback,treeArgs,treeKey,treeCallbackKeys,Config.outerFirstStageHdl,h,List.lookup_cons]

/-- For the saved mask, each tuple is name, evaluation, enabled state and
presence of a parameter callback. Unspecified flags inherit both 'on' values. -/
def treeParameterFlags : List (String × Bool × Bool × Bool) :=
  sourceAdderTreeMaskKeys.map fun k =>
    (k, !["adder_imp","first_stage_hdl"].contains k,
     !["float_type","exp_width","frac_width"].contains k,
     ["floating_point","float_type"].contains k)

def savedDelay (length : Nat) : Nat × Bool :=
  (max 2 (ceilLog2 (length+1)), length != 0)

theorem saved_mask_controls (n : Nat) :
    treeParameterFlags = [("n_inputs",true,true,false),("csp_latency",true,true,false),
      ("adder_imp",false,true,false),("first_stage_hdl",false,true,false),
      ("floating_point",true,true,true),("dvalid_en",true,true,false),
      ("float_type",true,false,true),("frac_width",true,false,false),("exp_width",true,false,false)] ∧
    savedDelay 4 = (3,true) ∧ savedDelay 0 = (2,false) ∧
    savedDelay (n+1) = (max 2 (ceilLog2 (n+2)),true) := by
  have small : ceilLog2 1 ≤ 0 := (ceilLog2_le_iff 1 0).2 (by decide)
  have high : ceilLog2 5 ≤ 3 := (ceilLog2_le_iff 5 3).2 (by decide)
  have low : ¬ceilLog2 5 ≤ 2 := mt (ceilLog2_le_iff 5 2).1 (by decide)
  have zero : ceilLog2 1 = 0 := by omega
  have three : ceilLog2 5 = 3 := by omega
  refine ⟨by decide,?_,?_,?_⟩ <;> simp [savedDelay,three,zero]

end Casper.DecFir
