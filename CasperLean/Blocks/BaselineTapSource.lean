import Init

/-!
Pinned structural evidence for `casper_library_correlator/baseline_tap`.
The records below describe the public subsystem after resolving its initializer
parameters. XML extraction and MATLAB execution remain external correspondence
steps; the source checker binds these records to exact immutable snapshots.
-/

namespace CasperLean.BaselineTap

/-- All nine source mask fields retain signed resolved integer values. -/
structure RawConfig where
  nAnts : Int
  antSep : Int
  nBits : Int
  accLen : Int
  addLatency : Int
  multLatency : Int
  bramLatency : Int
  multType : Int
  useBramDelay : Int
  deriving DecidableEq

inductive MultiplierImplementation where
  | behavioral
  | embedded
  | standard
  deriving DecidableEq

/-- Exact dispatch from initializer lines 59--65, including every other value. -/
def multiplierImplementation (multType : Int) : MultiplierImplementation :=
  if multType = 2 then .standard
  else if multType = 1 then .embedded
  else .behavioral

/-- Numeric MATLAB truthiness on the represented scalar integer domain. -/
def usesBram (flag : Int) : Bool := decide (flag ≠ 0)

/-- Values on the pinned public library mask (SID 2). -/
def libraryDefaults : RawConfig :=
  ⟨4, 1, 4, 32, 1, 2, 2, 2, 1⟩

/-- The fixed initializer starts both parameter vectors from these defaults. -/
def initializerDefaults : RawConfig :=
  ⟨4, 1, 4, 32, 1, 2, 2, 1, 1⟩

/-- ant_sep is now read from the defaults-populated resolved parameter vector. -/
def antSepLookupHasFallback : Bool := true

/-- The fields explicitly passed to the accepted dual_pol_cmac child. -/
structure ChildParameters where
  accLen : Int
  nBitsIn : Int
  binPtIn : Int
  multLatency : Int
  addLatency : Int
  implementation : MultiplierImplementation
  deriving DecidableEq

def instantiatedChildParameters (r : RawConfig) : ChildParameters :=
  ⟨r.accLen, r.nBits, r.nBits - 1, r.multLatency, r.addLatency,
    multiplierImplementation r.multType⟩

/-- Stale saved child values; initialization replaces these with the fields above. -/
def storedChildParameters : ChildParameters :=
  ⟨128, 4, 3, 1, 1, .embedded⟩

def replacementDelaySource (flag : Int) : String :=
  if usesBram flag then "casper_library_delays/delay_bram"
  else "casper_library_delays/delay_slr"

/-- Modern replacement masks receive resolved numeric strings and explicit sync mode.
The retained legacy BRAM mask receives the same numeric pair without an async field. -/
def replacementDelayBindings (r : RawConfig) : List (String × String) :=
  if usesBram r.useBramDelay then
    [("DelayLen", toString r.accLen), ("bram_latency", toString r.bramLatency), ("async", "off")]
  else [("DelayLen", toString r.accLen), ("async", "off")]

def legacyBramDelayBindings (r : RawConfig) : List (String × String) :=
  [("DelayLen", toString r.accLen), ("bram_latency", toString r.bramLatency)]

/-- Both replacement library masks select synchronous operation explicitly. -/
def replacementDelayAsyncDefaults : List (String × String) :=
  [("delay_bram", "off"), ("delay_slr", "off")]

structure SourcePort where
  number : Nat
  name : String
  sid : String
  deriving DecidableEq

structure SourceNode where
  sid : String
  kind : String
  name : String
  source : String
  parameters : List (String × String)
  deriving DecidableEq

structure SourceWire where
  source : String
  destination : String
  deriving DecidableEq

def inputPorts : List SourcePort :=
  [⟨1, "a_del", "2:1"⟩, ⟨2, "a_ndel", "2:2"⟩,
   ⟨3, "a_end", "2:3"⟩, ⟨4, "acc_in", "2:4"⟩,
   ⟨5, "valid_in", "2:5"⟩, ⟨6, "rst", "2:6"⟩,
   ⟨7, "sync1", "2:7"⟩]

def outputPorts : List SourcePort :=
  [⟨1, "a_del_out", "2:19"⟩, ⟨2, "a_ndel_out", "2:20"⟩,
   ⟨3, "a_end_out", "2:21"⟩, ⟨4, "acc_out", "2:22"⟩,
   ⟨5, "valid_out", "2:23"⟩, ⟨6, "rst_out", "2:24"⟩,
   ⟨7, "sync_out", "2:25"⟩]

/-- The 25 immediate blocks in the public subsystem, in stored source order. -/
def sourceNodes : List SourceNode :=
  [⟨"2:1", "Inport", "a_del", "", []⟩,
   ⟨"2:2", "Inport", "a_ndel", "", []⟩,
   ⟨"2:3", "Inport", "a_end", "", []⟩,
   ⟨"2:4", "Inport", "acc_in", "", []⟩,
   ⟨"2:5", "Inport", "valid_in", "", []⟩,
   ⟨"2:6", "Inport", "rst", "", []⟩,
   ⟨"2:7", "Inport", "sync1", "", []⟩,
   ⟨"2:8", "Reference", "Constant", "xbsIndex_r4/Constant", [("const", "ant_sep * acc_len"), ("arith_type", "Unsigned"), ("n_bits", "ant_bits + bit_growth"), ("bin_pt", "0"), ("explicit_period", "on"), ("period", "1")]⟩,
   ⟨"2:9", "Reference", "Convert", "xbsIndex_r4/Convert", [("arith_type", "Unsigned"), ("n_bits", "1"), ("bin_pt", "0"), ("quantization", "Truncate"), ("overflow", "Wrap"), ("latency", "0"), ("en", "off")]⟩,
   ⟨"2:10", "Reference", "Counter", "xbsIndex_r4/Counter", [("cnt_type", "Count Limited"), ("cnt_to", "n_ants * acc_len - 1"), ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"), ("n_bits", "ant_bits + bit_growth"), ("bin_pt", "0"), ("load_pin", "off"), ("rst", "on"), ("en", "off")]⟩,
   ⟨"2:11", "Reference", "Delay1", "xbsIndex_r4/Delay", [("rst", "off"), ("en", "off"), ("latency", "1"), ("reg_retiming", "on")]⟩,
   ⟨"2:12", "Reference", "Delay3", "xbsIndex_r4/Delay", [("rst", "off"), ("en", "off"), ("latency", "1"), ("reg_retiming", "on")]⟩,
   ⟨"2:13", "Reference", "Delay7", "xbsIndex_r4/Delay", [("rst", "off"), ("en", "off"), ("latency", "1"), ("reg_retiming", "on")]⟩,
   ⟨"2:14", "Reference", "Delay8", "xbsIndex_r4/Delay", [("rst", "off"), ("en", "off"), ("latency", "1"), ("reg_retiming", "on")]⟩,
   ⟨"2:15", "Reference", "Mux", "xbsIndex_r4/Mux", [("inputs", "2"), ("en", "off"), ("latency", "1"), ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"), ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap")]⟩,
   ⟨"2:16", "Reference", "Relational", "xbsIndex_r4/Relational", [("mode", "a<b"), ("op_type", "Bool"), ("en", "off"), ("latency", "0")]⟩,
   ⟨"2:17", "SubSystem", "delay", "casper_library_delays/delay_bram", [("DelayLen", "acc_len"), ("bram_latency", "bram_latency"), ("use_dsp48", "off"), ("async", "off")]⟩,
   ⟨"2:30", "Reference", "dual_pol_cmac", "$bdroot/dual_pol_cmac", [("acc_len", "128"), ("n_bits_in", "4"), ("bin_pt_in", "3"), ("mult_latency", "1"), ("add_latency", "1"), ("multiplier_implementation", "embedded multiplier core")]⟩,
   ⟨"2:19", "Outport", "a_del_out", "", []⟩,
   ⟨"2:20", "Outport", "a_ndel_out", "", []⟩,
   ⟨"2:21", "Outport", "a_end_out", "", []⟩,
   ⟨"2:22", "Outport", "acc_out", "", []⟩,
   ⟨"2:23", "Outport", "valid_out", "", []⟩,
   ⟨"2:24", "Outport", "rst_out", "", []⟩,
   ⟨"2:25", "Outport", "sync_out", "", []⟩]

/-- Branch fanout is flattened to the 24 exact source-to-destination edges. -/
def sourceWires : List SourceWire :=
  [⟨"2:7#out:1", "2:25#in:1"⟩,
   ⟨"2:11#out:1", "2:30#in:4"⟩,
   ⟨"2:11#out:1", "2:24#in:1"⟩,
   ⟨"2:14#out:1", "2:21#in:1"⟩,
   ⟨"2:13#out:1", "2:20#in:1"⟩,
   ⟨"2:12#out:1", "2:30#in:1"⟩,
   ⟨"2:12#out:1", "2:19#in:1"⟩,
   ⟨"2:3#out:1", "2:14#in:1"⟩,
   ⟨"2:3#out:1", "2:15#in:3"⟩,
   ⟨"2:2#out:1", "2:13#in:1"⟩,
   ⟨"2:2#out:1", "2:15#in:2"⟩,
   ⟨"2:5#out:1", "2:30#in:5"⟩,
   ⟨"2:30#out:2", "2:23#in:1"⟩,
   ⟨"2:4#out:1", "2:30#in:3"⟩,
   ⟨"2:30#out:1", "2:22#in:1"⟩,
   ⟨"2:1#out:1", "2:17#in:1"⟩,
   ⟨"2:6#out:1", "2:10#in:1"⟩,
   ⟨"2:6#out:1", "2:11#in:1"⟩,
   ⟨"2:9#out:1", "2:15#in:1"⟩,
   ⟨"2:16#out:1", "2:9#in:1"⟩,
   ⟨"2:8#out:1", "2:16#in:2"⟩,
   ⟨"2:10#out:1", "2:16#in:1"⟩,
   ⟨"2:15#out:1", "2:30#in:2"⟩,
   ⟨"2:17#out:1", "2:12#in:1"⟩]

/-- The saved BRAM implementation contributes five additional nested blocks. -/
def storedDelayNodes : List String :=
  ["din", "constant", "counter", "ram", "dout"]

def storedDelayWires : List SourceWire :=
  [⟨"2:17:3#out:1", "2:17:4#in:1"⟩,
   ⟨"2:17:1#out:1", "2:17:4#in:2"⟩,
   ⟨"2:17:2#out:1", "2:17:4#in:3"⟩,
   ⟨"2:17:4#out:1", "2:17:5#in:1"⟩]

/-- Executable branch selection preserves the source's two exact comparisons. -/
theorem multiplier_standard : multiplierImplementation 2 = .standard := by decide

theorem multiplier_embedded : multiplierImplementation 1 = .embedded := by decide

theorem multiplier_other (t : Int) (h2 : t ≠ 2) (h1 : t ≠ 1) :
    multiplierImplementation t = .behavioral := by
  simp [multiplierImplementation, h2, h1]

theorem multiplier_partition (t : Int) :
    multiplierImplementation t = .standard ∨
    multiplierImplementation t = .embedded ∨
    multiplierImplementation t = .behavioral := by
  by_cases h2 : t = 2
  · simp [multiplierImplementation, h2]
  · by_cases h1 : t = 1
    · simp [multiplierImplementation, h1]
    · simp [multiplierImplementation, h2, h1]

theorem bram_truthiness (flag : Int) : usesBram flag = true ↔ flag ≠ 0 := by
  simp [usesBram]

theorem bram_zero : usesBram 0 = false := by decide

theorem bram_negative : usesBram (-1) = true := by decide

theorem defaults_differ_only_in_multiplier :
    { libraryDefaults with multType := 1 } = initializerDefaults := by decide

theorem mask_defaults_standard :
    multiplierImplementation libraryDefaults.multType = .standard := by decide

theorem child_parameters_exact (r : RawConfig) :
    (instantiatedChildParameters r).accLen = r.accLen ∧
    (instantiatedChildParameters r).nBitsIn = r.nBits ∧
    (instantiatedChildParameters r).binPtIn = r.nBits - 1 ∧
    (instantiatedChildParameters r).multLatency = r.multLatency ∧
    (instantiatedChildParameters r).addLatency = r.addLatency ∧
    (instantiatedChildParameters r).implementation = multiplierImplementation r.multType := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stored_child_is_reconfigured :
    instantiatedChildParameters libraryDefaults ≠ storedChildParameters := by decide

theorem bram_delay_binding :
    replacementDelayBindings libraryDefaults =
      [("DelayLen", "32"), ("bram_latency", "2"), ("async", "off")] := by decide

theorem slr_delay_binding :
    replacementDelayBindings {libraryDefaults with useBramDelay := 0} =
      [("DelayLen", "32"), ("async", "off")] := by decide

theorem replacement_delays_are_synchronous :
    replacementDelayAsyncDefaults = [("delay_bram", "off"), ("delay_slr", "off")] := rfl

theorem public_interface_exact :
    inputPorts.map SourcePort.name =
      ["a_del", "a_ndel", "a_end", "acc_in", "valid_in", "rst", "sync1"] ∧
    outputPorts.map SourcePort.name =
      ["a_del_out", "a_ndel_out", "a_end_out", "acc_out", "valid_out", "rst_out", "sync_out"] := by
  decide

theorem source_graph_size :
    sourceNodes.length = 25 ∧ sourceWires.length = 24 ∧
    sourceNodes.length + storedDelayNodes.length = 30 ∧ storedDelayWires.length = 4 := by
  decide

theorem sync_is_direct :
    ⟨"2:7#out:1", "2:25#in:1"⟩ ∈ sourceWires := by decide

theorem reset_has_two_distinct_paths :
    ⟨"2:6#out:1", "2:10#in:1"⟩ ∈ sourceWires ∧
    ⟨"2:6#out:1", "2:11#in:1"⟩ ∈ sourceWires ∧
    ⟨"2:11#out:1", "2:30#in:4"⟩ ∈ sourceWires ∧
    ⟨"2:11#out:1", "2:24#in:1"⟩ ∈ sourceWires := by decide

theorem mux_input_order_exact :
    ⟨"2:2#out:1", "2:15#in:2"⟩ ∈ sourceWires ∧
    ⟨"2:3#out:1", "2:15#in:3"⟩ ∈ sourceWires ∧
    ⟨"2:15#out:1", "2:30#in:2"⟩ ∈ sourceWires := by decide

theorem accumulation_inputs_are_direct :
    ⟨"2:4#out:1", "2:30#in:3"⟩ ∈ sourceWires ∧
    ⟨"2:5#out:1", "2:30#in:5"⟩ ∈ sourceWires := by decide


/-- The represented mask domain keeps numeric classes until state_args is saved.
Non-scalar, non-real, non-finite and non-integral resolver results are invalid. -/
inductive NumericClass where
  | double | single | logical | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq

structure MaskScalar where
  value : Int
  numericClass : NumericClass := .double
  deriving DecidableEq

inductive EvaluatedMask where
  | scalar (value : MaskScalar)
  | invalid
  deriving DecidableEq

inductive MaskArgument where
  | scalar (value : MaskScalar)
  | expression (text : String)
  | invalid
  deriving DecidableEq

inductive MaskField where
  | nAnts | antSep | nBits | accLen | addLatency | multLatency | bramLatency | multType | useBramDelay
  deriving DecidableEq

def maskFieldName : MaskField → String
  | .nAnts => "n_ants" | .antSep => "ant_sep" | .nBits => "n_bits"
  | .accLen => "acc_len" | .addLatency => "add_latency" | .multLatency => "mult_latency"
  | .bramLatency => "bram_latency" | .multType => "mult_type" | .useBramDelay => "use_bram_delay"

def rawField (r : RawConfig) : MaskField → Int
  | .nAnts => r.nAnts | .antSep => r.antSep | .nBits => r.nBits
  | .accLen => r.accLen | .addLatency => r.addLatency | .multLatency => r.multLatency
  | .bramLatency => r.bramLatency | .multType => r.multType | .useBramDelay => r.useBramDelay

def inheritedField : MaskField → Bool
  | .nAnts | .nBits | .accLen | .addLatency | .multLatency | .bramLatency => true
  | _ => false

def defaultScalar (field : MaskField) : MaskScalar :=
  ⟨rawField initializerDefaults field, .double⟩

/-- The actual Simulink block context is supplied by the external frontend.
There is no initializer-function workspace evaluator in this interface. -/
structure MaskEnvironment where
  atRoot : Bool
  legacyMask : Bool
  maskExpression : String → Option String
  maskWorkspace : String → Option EvaluatedMask
  blockResolve : String → Option EvaluatedMask
  roundedLargeInteger : MaskScalar → Int

/-- Integer-to-double conversion is exact throughout the contiguous integer
range. Outside it the external MATLAB conversion supplies the rounded integer;
the model never claims that an arbitrary int64/uint64 value is preserved. -/
def normalizeScalar (env : MaskEnvironment) (value : MaskScalar) : Int :=
  if -(2 ^ 53 : Int) ≤ value.value ∧ value.value ≤ (2 ^ 53 : Int) then value.value
  else env.roundedLargeInteger value

theorem normalize_scalar_exact (env : MaskEnvironment) (value : MaskScalar)
    (exactRange : -(2 ^ 53 : Int) ≤ value.value ∧ value.value ≤ (2 ^ 53 : Int)) :
    normalizeScalar env value = value.value := by
  unfold normalizeScalar
  exact if_pos exactRange

inductive MaskError where
  | unresolvedExpression | invalidScalar
  deriving DecidableEq

def validateMaskValue : Option EvaluatedMask → Except MaskError MaskScalar
  | none => .error .unresolvedExpression
  | some .invalid => .error .invalidScalar
  | some (.scalar value) => .ok value

/-- First occurrence wins; use_ded_mult is only a fallback alias for mult_type. -/
def argumentForField (args : List (String × MaskArgument)) (field : MaskField) :
    Option (String × MaskArgument) :=
  match args.find? (fun arg => arg.1 == maskFieldName field) with
  | some arg => some arg
  | none => if field = .multType then args.find? (fun arg => arg.1 == "use_ded_mult") else none

/-- Root masks may reuse an already evaluated matching dialog value. All other
expressions are resolved in the block's Simulink scope, once. -/
def resolveExplicit (env : MaskEnvironment) (name : String) :
    MaskArgument → Except MaskError MaskScalar
  | .scalar value => .ok value
  | .invalid => .error .invalidScalar
  | .expression text =>
      if env.atRoot && env.maskExpression name == some text then
        match env.maskWorkspace name with
        | some value => validateMaskValue (some value)
        | none => validateMaskValue (env.blockResolve text)
      else validateMaskValue (env.blockResolve text)

def resolveMaskField (env : MaskEnvironment) (args : List (String × MaskArgument))
    (field : MaskField) : Except MaskError MaskScalar :=
  match argumentForField args field with
  | some (name, value) => resolveExplicit env name value
  | none =>
      if env.legacyMask && inheritedField field then
        match env.blockResolve (maskFieldName field) with
        | some value => validateMaskValue (some value)
        | none => .ok (defaultScalar field)
      else .ok (defaultScalar field)

/-- Defaults-populated params after validateattributes and double(value).
typed_params retains the original MaskScalar; params uses normalized integers. -/
def resolveMask (env : MaskEnvironment) (args : List (String × MaskArgument)) :
    Except MaskError RawConfig := do
  let a ← resolveMaskField env args .nAnts
  let s ← resolveMaskField env args .antSep
  let b ← resolveMaskField env args .nBits
  let l ← resolveMaskField env args .accLen
  let d ← resolveMaskField env args .addLatency
  let m ← resolveMaskField env args .multLatency
  let r ← resolveMaskField env args .bramLatency
  let k ← resolveMaskField env args .multType
  let u ← resolveMaskField env args .useBramDelay
  pure ⟨normalizeScalar env a, normalizeScalar env s, normalizeScalar env b,
    normalizeScalar env l, normalizeScalar env d, normalizeScalar env m,
    normalizeScalar env r, normalizeScalar env k, normalizeScalar env u⟩

/-- CASPER-222: resolved numeric overrides are used directly, retaining class. -/
theorem explicit_numeric_preserved (env : MaskEnvironment) (name : String) (value : MaskScalar) :
    resolveExplicit env name (.scalar value) = .ok value := rfl

/-- CASPER-222: arbitrary dialog expressions use the block-context resolver. -/
theorem expression_uses_block_context (env : MaskEnvironment) (name text : String)
    (nested : env.atRoot = false) :
    resolveExplicit env name (.expression text) = validateMaskValue (env.blockResolve text) := by
  simp [resolveExplicit, nested]

/-- Matching evaluated root-mask variables take precedence over re-evaluation. -/
theorem root_mask_value_preserved (env : MaskEnvironment) (name text : String)
    (value : EvaluatedMask) (root : env.atRoot = true)
    (matching : env.maskExpression name = some text)
    (present : env.maskWorkspace name = some value) :
    resolveExplicit env name (.expression text) = validateMaskValue (some value) := by
  simp [resolveExplicit, root, matching, present]

/-- Failed expression resolution is an error; it is never silently a default. -/
theorem unresolved_override_rejected (env : MaskEnvironment) (name text : String)
    (nested : env.atRoot = false) (missing : env.blockResolve text = none) :
    resolveExplicit env name (.expression text) = .error .unresolvedExpression := by
  rw [expression_uses_block_context env name text nested, missing]
  rfl

/-- CASPER-410: every omitted ant_sep uses the declared default, including legacy
masks and arbitrary inherited scope contents. -/
theorem ant_sep_default_resolution (env : MaskEnvironment) (args : List (String × MaskArgument))
    (absent : argumentForField args .antSep = none) :
    resolveMaskField env args .antSep = .ok ⟨1, .double⟩ := by
  simp [resolveMaskField, absent, inheritedField, defaultScalar, rawField, initializerDefaults]

/-- CASPER-410: an explicit separation is retained for every scalar value/class. -/
theorem ant_sep_override_resolution (env : MaskEnvironment) (args : List (String × MaskArgument))
    (value : MaskScalar) (present : argumentForField args .antSep = some ("ant_sep", .scalar value)) :
    resolveMaskField env args .antSep = .ok value := by
  simp [resolveMaskField, present, resolveExplicit]

/-- The old multiplier-default witness is replaced with the complete fallback
resolution contract, including the repaired separation lookup. -/
theorem fallback_defaults_resolved (env : MaskEnvironment) (modern : env.legacyMask = false) :
    resolveMask env [] = .ok initializerDefaults ∧
    antSepLookupHasFallback = true ∧
    (initializerDefaults.antSep = 1 ∧
      multiplierImplementation initializerDefaults.multType = .embedded) := by
  simp [resolveMask, resolveMaskField, argumentForField, modern, defaultScalar,
    rawField, initializerDefaults, antSepLookupHasFallback, multiplierImplementation,
    normalizeScalar]
  rfl

/-- Resolved delay strings and synchronous mode are correct for both selectors. -/
theorem replacement_delay_numeric_bindings (r : RawConfig) :
    replacementDelayBindings r =
      if usesBram r.useBramDelay then
        [("DelayLen", toString r.accLen), ("bram_latency", toString r.bramLatency), ("async", "off")]
      else [("DelayLen", toString r.accLen), ("async", "off")] := rfl


/-- Every public field is taken from the selected explicit override before any
legacy inheritance or default; resolution uses the actual argument name. -/
theorem explicit_field_resolution (env : MaskEnvironment) (args : List (String × MaskArgument))
    (field : MaskField) (name : String) (value : MaskArgument)
    (present : argumentForField args field = some (name, value)) :
    resolveMaskField env args field = resolveExplicit env name value := by
  simp [resolveMaskField, present]

def numericArguments (r : RawConfig) (classes : MaskField → NumericClass) :
    List (String × MaskArgument) :=
  [("n_ants", .scalar ⟨r.nAnts, classes .nAnts⟩),
   ("ant_sep", .scalar ⟨r.antSep, classes .antSep⟩),
   ("n_bits", .scalar ⟨r.nBits, classes .nBits⟩),
   ("acc_len", .scalar ⟨r.accLen, classes .accLen⟩),
   ("add_latency", .scalar ⟨r.addLatency, classes .addLatency⟩),
   ("mult_latency", .scalar ⟨r.multLatency, classes .multLatency⟩),
   ("bram_latency", .scalar ⟨r.bramLatency, classes .bramLatency⟩),
   ("mult_type", .scalar ⟨r.multType, classes .multType⟩),
   ("use_bram_delay", .scalar ⟨r.useBramDelay, classes .useBramDelay⟩)]

/-- The normalized values passed by the fixed source after double(value). -/
def normalizedConfig (env : MaskEnvironment) (r : RawConfig)
    (classes : MaskField → NumericClass) : RawConfig :=
  ⟨normalizeScalar env ⟨r.nAnts, classes .nAnts⟩,
   normalizeScalar env ⟨r.antSep, classes .antSep⟩,
   normalizeScalar env ⟨r.nBits, classes .nBits⟩,
   normalizeScalar env ⟨r.accLen, classes .accLen⟩,
   normalizeScalar env ⟨r.addLatency, classes .addLatency⟩,
   normalizeScalar env ⟨r.multLatency, classes .multLatency⟩,
   normalizeScalar env ⟨r.bramLatency, classes .bramLatency⟩,
   normalizeScalar env ⟨r.multType, classes .multType⟩,
   normalizeScalar env ⟨r.useBramDelay, classes .useBramDelay⟩⟩

/-- CASPER-222 for every represented scalar configuration and class combination:
numeric overrides go directly through numeric normalization, never expression evaluation. -/
theorem numeric_mask_normalization (env : MaskEnvironment) (r : RawConfig)
    (classes : MaskField → NumericClass) :
    resolveMask env (numericArguments r classes) = .ok (normalizedConfig env r classes) := by
  cases r
  simp [resolveMask, resolveMaskField, argumentForField, numericArguments,
    maskFieldName, resolveExplicit]
  rfl

/-- Exact-value roundtrip has the source's integer-to-double range premise. -/
theorem numeric_mask_roundtrip (env : MaskEnvironment) (r : RawConfig)
    (classes : MaskField → NumericClass)
    (exactRange : ∀ field, -(2 ^ 53 : Int) ≤ rawField r field ∧
      rawField r field ≤ (2 ^ 53 : Int)) :
    resolveMask env (numericArguments r classes) = .ok r := by
  rw [numeric_mask_normalization]
  have hn := normalize_scalar_exact env ⟨r.nAnts, classes .nAnts⟩ (exactRange .nAnts)
  have hs := normalize_scalar_exact env ⟨r.antSep, classes .antSep⟩ (exactRange .antSep)
  have hb := normalize_scalar_exact env ⟨r.nBits, classes .nBits⟩ (exactRange .nBits)
  have hl := normalize_scalar_exact env ⟨r.accLen, classes .accLen⟩ (exactRange .accLen)
  have hd := normalize_scalar_exact env ⟨r.addLatency, classes .addLatency⟩ (exactRange .addLatency)
  have hm := normalize_scalar_exact env ⟨r.multLatency, classes .multLatency⟩ (exactRange .multLatency)
  have hr := normalize_scalar_exact env ⟨r.bramLatency, classes .bramLatency⟩ (exactRange .bramLatency)
  have hk := normalize_scalar_exact env ⟨r.multType, classes .multType⟩ (exactRange .multType)
  have hu := normalize_scalar_exact env ⟨r.useBramDelay, classes .useBramDelay⟩ (exactRange .useBramDelay)
  simp only [normalizedConfig, hn, hs, hb, hl, hd, hm, hr, hk, hu]

end CasperLean.BaselineTap

