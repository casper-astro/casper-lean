import CasperLean.Blocks.ButterflyDirectFamilyModel

/-!
Nonempty construction and useful-operation witnesses for the exact
`butterfly_direct` family. Every finite construction witness runs the concrete
source resolver, including its child resolvers. The execution witnesses run
the represented circuit on physical input words; they have no assumed output
contract. Symbolic positive-size request and stage-two child witnesses are
kept separate from the finite full-parent construction witnesses.

The examples include the selected floating widths, rotated singleton inputs,
the round-even and Error child policies, a one-clock control pulse through
both adder banks, and a rounding carry reaching the public overflow port.
-/
namespace Casper.ButterflyDirectFamily

inductive WitnessRoute where
  | passThrough | coeffZero | stageTwo | general
  deriving DecidableEq, Repr

def witnessRoute (route : WitnessRoute) (p : Parameters) : Parameters :=
  match route with
  | .passThrough => { p with coeffs := [0], biplex := true }
  | .coeffZero => { p with coeffs := [0], biplex := false }
  | .stageTwo => { p with coeffs := [0, 1], stepPeriod := p.fftSize - 2 }
  | .general => { p with coeffs := [2] }

def witnessBase : Parameters :=
  { nInputs := 1, fftSize := 4, coeffs := [0], inputBitWidth := 3,
    binPtIn := 0, coeffBitWidth := 3, bitgrowth := true }

def fixedResolutionWitness (route : WitnessRoute) (async : Bool) : Parameters :=
  witnessRoute route { witnessBase with async := async }

theorem fixed_routes_are_nonempty (route : WitnessRoute) (async : Bool) :
    0 < (fixedResolutionWitness route async).nInputs ∧
      0 < (fixedResolutionWitness route async).inputBitWidth := by
  cases route <;> cases async <;> decide

theorem fixed_routes_resolve (route : WitnessRoute) (async : Bool) :
    ∃ c, resolve (fixedResolutionWitness route async) = .ready c := by
  cases route <;> cases async <;> exact ⟨_, rfl⟩

theorem two_lane_routes_resolve (route : WitnessRoute) (async : Bool) :
    ∃ c, resolve { fixedResolutionWitness route async with nInputs := 2 } = .ready c := by
  cases route <;> cases async <;> exact ⟨_, rfl⟩

/-- Single precision uses 8/24 despite the raw 3/4 fields; custom uses 3/4. -/
def floatingResolutionWitness (route : WitnessRoute) (custom async : Bool) : Parameters :=
  { fixedResolutionWitness route async with
    floating := true, inputBitWidth := if custom then 7 else 32,
    floatSelection := if custom then 2 else 1, expWidth := 3, fracWidth := 4 }

theorem floating_routes_resolve (route : WitnessRoute) (custom async : Bool) :
    ∃ c, resolve (floatingResolutionWitness route custom async) = .ready c ∧
      c.converter = none := by
  cases route <;> cases custom <;> cases async <;> exact ⟨_, rfl, rfl⟩

theorem floating_witness_widths (route : WitnessRoute) (async : Bool) :
    outputComponentWidth (floatingResolutionWitness route false async) = 32 ∧
      outputComponentWidth (floatingResolutionWitness route true async) = 7 ∧
      overflowPortWidth (floatingResolutionWitness route false async) = 1 ∧
      overflowPortWidth (floatingResolutionWitness route true async) = 1 := by
  cases route <;> cases async <;> decide

/-- A raw width of 18 in single precision now yields two 32-bit components
in both child adapters. The fixed-width parameter can remain 18. -/
theorem floating_twiddle_width_alignment :
    let stage := { floatingResolutionWitness .stageTwo false false with inputBitWidth := 18 }
    let general := { floatingResolutionWitness .general false false with inputBitWidth := 18 }
    (∃ c, resolve stage = .ready c ∧ publicBusWidth c = 64) ∧
    (∃ c, resolve general = .ready c ∧ publicBusWidth c = 64) ∧
    (∃ s, Casper.TwiddleStage2.resolve (stageTwoParameters stage) = .ready s ∧
      2 * s.lanes * (s.widthTail + 1) = 64) ∧
    (∃ g, Casper.TwiddleGeneralFamily.resolve (generalParameters general) = .ready g ∧
      g.source.dataWidth = 64 ∧ g.multiplier.fieldsB.map BusMultFamily.Field.width = [64]) := by
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

inductive WitnessScale where
  | grow | keep | half | dynamic
  deriving DecidableEq, Repr

def scalingWitness (mode : WitnessScale) (async : Bool) : Parameters :=
  let p := fixedResolutionWitness .passThrough async
  match mode with
  | .grow => p
  | .keep => { p with bitgrowth := false, hardcodeShifts := true, downshift := false }
  | .half => { p with bitgrowth := false, hardcodeShifts := true, downshift := true }
  | .dynamic => { p with bitgrowth := false, hardcodeShifts := false }

theorem scaling_modes_resolve (mode : WitnessScale) (async : Bool) :
    ∃ c, resolve (scalingWitness mode async) = .ready c := by
  cases mode <;> cases async <;> exact ⟨_, rfl⟩

theorem scaling_witness_partition (async : Bool) :
    scaleMode (scalingWitness .grow async) = .grow ∧
      scaleMode (scalingWitness .keep async) = .hardcodedKeep ∧
      scaleMode (scalingWitness .half async) = .hardcodedHalf ∧
      scaleMode (scalingWitness .dynamic async) = .dynamic := by
  cases async <;> decide

def roundingWitness (nearestAway saturate : Bool) : Parameters :=
  { scalingWitness .half true with
    quantization := if nearestAway then "Round  (unbiased: +/- Inf)" else "Truncate",
    overflow := if saturate then "Saturate" else "Wrap" }

theorem rounding_overflow_modes_resolve (nearestAway saturate : Bool) :
    ∃ c, resolve (roundingWitness nearestAway saturate) = .ready c := by
  cases nearestAway <;> cases saturate <;> exact ⟨_, rfl⟩

theorem round_even_child_popup_resolves :
    ∃ c cv, resolve { scalingWitness .half false with
      quantization := "Round  (unbiased: Even Values)" } = .ready c ∧
      c.converter = some cv ∧ cv.lanes.map (·.quantization) = List.replicate 4 .roundEven ∧
      cv.lanes.map (fun l => BusConvertFamily.convertOfSentQuantizationLabel l.quantization) =
        List.replicate 4 "Round  (unbiased: even values)" := by
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem mask_error_mode_resolves :
    ∃ c cv, resolve { scalingWitness .half false with overflow := "Error" } = .ready c ∧
      c.converter = some cv ∧ cv.lanes.map (·.overflow) = List.replicate 4 .error := by
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- The legacy spelling selects Error in both the general twiddle and
the parent output converter. -/
theorem internal_error_label_resolves :
    ∃ c g cv, resolve { fixedResolutionWitness .general true with
      overflow := "Flag as error" } = .ready c ∧
      c.twiddle = .general g ∧ g.overflowCode = 2 ∧
      c.converter = some cv ∧ cv.lanes.map (·.overflow) = List.replicate 4 .error := by
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem floating_pass_bypasses_fixed_converter_labels :
    ∃ c, resolve { floatingResolutionWitness .passThrough false true with
      overflow := "Error", quantization := "unmapped" } = .ready c ∧
      c.converter = none := by
  exact ⟨_, rfl, rfl⟩

def positiveSizeWitness (route : WitnessRoute) (lanes width : Nat) : Parameters :=
  witnessRoute route { witnessBase with
    nInputs := (lanes + 1 : Nat), inputBitWidth := (width + 2 : Nat) }

/-- No lane or width parameter is collapsed to the empty case. This theorem
concerns the source request, not a claim that every child accepts every size. -/
theorem positive_sizes_request_children (route : WitnessRoute) (lanes width : Nat) :
    0 < (positiveSizeWitness route lanes width).nInputs ∧
      0 < (positiveSizeWitness route lanes width).inputBitWidth ∧
      buildRequest (positiveSizeWitness route lanes width) =
        .needsChildren (requestedPlan (positiveSizeWitness route lanes width)) := by
  have hn : 0 < (positiveSizeWitness route lanes width).nInputs := by
    cases route <;> simp [positiveSizeWitness, witnessRoute, witnessBase] <;> omega
  have hw : 0 < (positiveSizeWitness route lanes width).inputBitWidth := by
    cases route <;> simp [positiveSizeWitness, witnessRoute, witnessBase] <;> omega
  refine ⟨hn, hw, nonempty_request _ (by omega) ?_ ?_⟩
  · cases route <;> change (4 : Int) ≠ 0 <;> decide
  · cases route <;> exact Or.inr rfl

/-- Child stream resolution only. Parent drawing admission also enforces the
child packing limits before constructing the runtime circuit. -/
theorem stage_two_positive_sizes (lanes width : Nat) :
    ∃ c, Casper.TwiddleStage2.resolve
        (stageTwoParameters (positiveSizeWitness .stageTwo lanes width)) = .ready c ∧
      c.raw = stageTwoParameters (positiveSizeWitness .stageTwo lanes width) := by
  apply Casper.TwiddleStage2.resolved_nonempty
  simp [Casper.TwiddleStage2.Resolved, Casper.TwiddleStage2.BinaryPointsResolved,
    Casper.TwiddleStage2.postRaw, Casper.TwiddleStage2.negateRaw,
    Casper.TwiddleStage2.componentWidth, Casper.TwiddleStage2.validFormat,
    Casper.TwiddleStage2.tailRaw, stageTwoParameters, positiveSizeWitness,
    witnessRoute, witnessBase, effectiveBinPt, effectiveAddLatency] <;> omega

theorem positive_coeff_one_requested (lanes width : Nat) :
    let p := { positiveSizeWitness .passThrough lanes width with coeffs := [1] }
    buildRequest p = .needsChildren (requestedPlan p) ∧
      (twiddleParameterNames (requestedPlan p).twiddle).Perm coeffOneMaskParameters := by
  dsimp only
  refine ⟨nonempty_request _ ?_ (by change (4 : Int) ≠ 0; decide) (Or.inr rfl),
    coeff_one_declared_mask _ rfl⟩
  simp [positiveSizeWitness, witnessRoute]
  omega

/-- These boundary tests isolate the packing checks. Passing these checks
leaves format and arithmetic validation to the concrete child resolvers. -/
theorem packing_limit_examples :
    DrawingLimits { witnessBase with nInputs := 512 } ∧
    resolve { witnessBase with nInputs := 513 } = .constructionFailure .packingBounds ∧
    DrawingLimits { scalingWitness .dynamic false with nInputs := 256 } ∧
    resolve { scalingWitness .dynamic false with nInputs := 257 } =
      .constructionFailure .packingBounds ∧
    DrawingLimits { witnessBase with coeffs := [1], inputBitWidth := 4503599627370496 } ∧
    resolve { witnessBase with coeffs := [1], inputBitWidth := 4503599627370497 } =
      .constructionFailure .packingBounds := by
  exact ⟨by decide, rfl, by decide, rfl, by decide, rfl⟩

theorem empty_still_precedes_coeff_one :
    resolve { witnessBase with nInputs := 0, coeffs := [1] } = .empty := by rfl

theorem asynchronous_interface_is_payload (route : WitnessRoute) :
    (inputPorts (fixedResolutionWitness route true)).length = 5 ∧
      (outputPorts (fixedResolutionWitness route true)).length = 5 ∧
      (inputPorts (fixedResolutionWitness route false)).length = 4 ∧
      (outputPorts (fixedResolutionWitness route false)).length = 4 ∧
      (adderParameters (fixedResolutionWitness route true) false).async = false ∧
      (adderParameters (fixedResolutionWitness route true) true).async = false := by
  cases route <;> decide

/-- The getter is executable. Its proof only establishes the resolver branch;
it supplies no arithmetic, event-delivery, or output-correctness hypothesis. -/
def resolvedWitnessConfig (p : Parameters) : Option Config :=
  match resolve p with
  | .ready c => some c
  | _ => none

def usefulPassConfig : Config :=
  (resolvedWitnessConfig (scalingWitness .grow true)).get (by decide)

def usefulZeroConfig : Config :=
  (resolvedWitnessConfig (fixedResolutionWitness .coeffZero true)).get (by decide)

def usefulOneConfig : Config :=
  (resolvedWitnessConfig { witnessBase with coeffs := [1], async := true }).get (by decide)

def usefulQuarterTurnConfig : Config :=
  (resolvedWitnessConfig { floatingResolutionWitness .general false true with
    coeffs := [1], inputBitWidth := 18 }).get (by decide)

def usefulHalfConfig : Config :=
  (resolvedWitnessConfig (scalingWitness .half true)).get (by decide)

def usefulDynamicConfig : Config :=
  (resolvedWitnessConfig (scalingWitness .dynamic true)).get (by decide)

def usefulStageConfig : Config :=
  (resolvedWitnessConfig (fixedResolutionWitness .stageTwo true)).get (by decide)

def usefulGeneralConfig : Config :=
  (resolvedWitnessConfig (fixedResolutionWitness .general true)).get (by decide)

def usefulCustomFloatConfig : Config :=
  (resolvedWitnessConfig (floatingResolutionWitness .passThrough true true)).get (by decide)

def usefulSingleFloatConfig : Config :=
  (resolvedWitnessConfig (floatingResolutionWitness .passThrough false true)).get (by decide)

theorem useful_configs_are_resolved :
    resolve (scalingWitness .grow true) = .ready usefulPassConfig ∧
      resolve (fixedResolutionWitness .coeffZero true) = .ready usefulZeroConfig ∧
      resolve (scalingWitness .half true) = .ready usefulHalfConfig ∧
      resolve (scalingWitness .dynamic true) = .ready usefulDynamicConfig := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem additional_useful_configs_are_resolved :
    resolve (fixedResolutionWitness .stageTwo true) = .ready usefulStageConfig ∧
      resolve (fixedResolutionWitness .general true) = .ready usefulGeneralConfig ∧
      resolve (floatingResolutionWitness .passThrough true true) =
        .ready usefulCustomFloatConfig ∧
      resolve (floatingResolutionWitness .passThrough false true) =
        .ready usefulSingleFloatConfig := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def onePlusOneInputs : Nat → Input :=
  fun _ => { ai := 1, bi := 1, sync := true, enable := true }

def disabledOnePlusOneInputs : Nat → Input :=
  fun _ => { ai := 1, bi := 1, sync := false, enable := false }

theorem pass_nonzero_execution :
    (execute usefulPassConfig () onePlusOneInputs 2).plus = some ⟨8, 2⟩ ∧
      (execute usefulPassConfig () onePlusOneInputs 2).minus = some ⟨8, 0⟩ ∧
      (execute usefulPassConfig () onePlusOneInputs 2).sync = some true ∧
      (execute usefulPassConfig () onePlusOneInputs 2).valid = some (some true) := by
  decide

theorem coefficient_zero_nonzero_execution :
    (execute usefulZeroConfig () onePlusOneInputs 7).plus = some ⟨8, 2⟩ ∧
      (execute usefulZeroConfig () onePlusOneInputs 7).minus = some ⟨8, 0⟩ ∧
      (execute usefulZeroConfig () onePlusOneInputs 7).valid = some (some true) := by
  decide

/-- The lower 3-bit input component rotates into the upper component.
A negative real rail saturates to +3 when negated, instead of wrapping. -/
theorem coefficient_one_nonzero_execution :
    (execute usefulOneConfig () onePlusOneInputs 7).plus = some ⟨8, 17⟩ ∧
      (execute usefulOneConfig () onePlusOneInputs 7).minus = some ⟨8, 241⟩ ∧
      (execute usefulOneConfig () onePlusOneInputs 7).valid = some (some true) ∧
      (execute usefulOneConfig () (fun _ => { ai := 0, bi := 32 }) 7).plus = some ⟨8, 3⟩ := by
  decide

/-- Floating coefficient one uses the general bitwise rotation. Input 1+0i
in single precision becomes +0−i irrespective of the raw 18-bit setting. -/
theorem floating_coefficient_one_rotation :
    (executeTwiddle usefulQuarterTurnConfig ()
      (fun _ => { bi := 0x3f80000000000000, sync := true }) 4).b = some 0xbf800000 ∧
    (executeTwiddle usefulQuarterTurnConfig ()
      (fun _ => { bi := 0x3f80000000000000, sync := true }) 4).sync = some true := by
  decide

/-- Coefficient-zero startup has no numerical word yet. Its converter has
no discarded integer bits, so the constant zero still drives the flag. -/
theorem constant_overflow_survives_absent_startup_data :
    (execute usefulZeroConfig () onePlusOneInputs 3).plus = none ∧
      (execute usefulZeroConfig () onePlusOneInputs 3).minus = none ∧
      (execute usefulZeroConfig () onePlusOneInputs 3).overflow = some ⟨1, 0⟩ := by
  decide

theorem stage_two_nonzero_execution :
    (execute usefulStageConfig () onePlusOneInputs 8).plus = some ⟨8, 2⟩ ∧
      (execute usefulStageConfig () onePlusOneInputs 8).minus = some ⟨8, 0⟩ ∧
      (execute usefulStageConfig () onePlusOneInputs 8).sync = some true ∧
      (execute usefulStageConfig () onePlusOneInputs 8).valid = some (some true) := by
  decide

/-- Explicit construction inputs at the accepted coefficient boundary. At
this fixture's three-bit width, the static word is 1/2 + 0i. This is not an
assertion about an external MATLAB trigonometric evaluation. Dynamic-table
and oscillator fields are unused by the selected singleton coefficient path. -/
def halfRealCoefficientData : CoeffGenFamily.ResolvedData :=
  { staticWords := fun c =>
      (⟨2 % CoeffGenFamily.modulus c.width,
        Nat.mod_lt _ (CoeffGenFamily.modulus_positive _)⟩,
       ⟨0, CoeffGenFamily.modulus_positive _⟩)
    tableValues := fun _ => ⟨0, 0, false⟩
    explicitWords := fun _ _ =>
      (⟨0, CoeffGenFamily.modulus_positive _⟩, ⟨0, CoeffGenFamily.modulus_positive _⟩)
    rotation := fun _ => ⟨0, 0⟩
    referenceValues := fun _ _ => ⟨0, ⟨0, 0⟩⟩ }

def onePlusHalfTimesTwoInputs : Nat → Input :=
  fun _ => { ai := 1, bi := 2, sync := true, enable := true }

theorem general_nonzero_execution :
    (execute usefulGeneralConfig halfRealCoefficientData onePlusHalfTimesTwoInputs 7).plus =
      some ⟨8, 2⟩ ∧
    (execute usefulGeneralConfig halfRealCoefficientData onePlusHalfTimesTwoInputs 7).minus =
      some ⟨8, 0⟩ ∧
    (execute usefulGeneralConfig halfRealCoefficientData onePlusHalfTimesTwoInputs 7).valid =
      some (some true) := by decide

/-- In exponent/precision 3/4, code 24 is one and code 32 is two. -/
def customFloatOneInputs : Nat → Input :=
  fun _ => { ai := 24, bi := 24, sync := true, enable := true }

/-- Stage the small exact scalar calculation before composing the circuit.
Kernel reduction checks the complete finite rounding search. -/
theorem custom_float_scalar_addition :
    BusAddsubFamily.floatEval ⟨3, 4⟩ false 24 24 = 32 := by decide +kernel

theorem custom_float_scalar_subtraction :
    BusAddsubFamily.floatEval ⟨3, 4⟩ true 24 24 = 0 := by decide

theorem custom_float_scalar_zeros (subtract : Bool) :
    BusAddsubFamily.floatEval ⟨3, 4⟩ subtract 0 0 = 0 := by
  cases subtract <;> decide

theorem custom_float_plus_bus :
    BusAddsubFamily.evalBus (plusCircuit usefulCustomFloatConfig) (some 24, some 24) =
      some 32 := by
  change some (BusAddsubFamily.Packing.pack [7, 7]
    [BusAddsubFamily.floatEval ⟨3, 4⟩ false 0 0,
     BusAddsubFamily.floatEval ⟨3, 4⟩ false 24 24]) = some 32
  rw [custom_float_scalar_zeros, custom_float_scalar_addition]
  decide

theorem custom_float_minus_bus :
    BusAddsubFamily.evalBus (minusCircuit usefulCustomFloatConfig) (some 24, some 24) =
      some 0 := by
  change some (BusAddsubFamily.Packing.pack [7, 7]
    [BusAddsubFamily.floatEval ⟨3, 4⟩ true 0 0,
     BusAddsubFamily.floatEval ⟨3, 4⟩ true 24 24]) = some 0
  rw [custom_float_scalar_zeros, custom_float_scalar_subtraction]
  decide

theorem custom_float_execution_plus (a b : Nat) :
    (execute usefulCustomFloatConfig ()
      (fun _ => { ai := a, bi := b, sync := true, enable := true }) 1).plus =
    splitPlus 14 (concatenate 14 14
      (BusAddsubFamily.evalBus (plusCircuit usefulCustomFloatConfig) (some a, some b))
      (BusAddsubFamily.evalBus (minusCircuit usefulCustomFloatConfig) (some a, some b))) := by
  rfl

theorem custom_float_execution_minus (a b : Nat) :
    (execute usefulCustomFloatConfig ()
      (fun _ => { ai := a, bi := b, sync := true, enable := true }) 1).minus =
    splitMinus 14 (concatenate 14 14
      (BusAddsubFamily.evalBus (plusCircuit usefulCustomFloatConfig) (some a, some b))
      (BusAddsubFamily.evalBus (minusCircuit usefulCustomFloatConfig) (some a, some b))) := by
  rfl

theorem custom_float_nonzero_execution :
    (execute usefulCustomFloatConfig () customFloatOneInputs 1).plus = some ⟨14, 32⟩ ∧
      (execute usefulCustomFloatConfig () customFloatOneInputs 1).minus = some ⟨14, 0⟩ ∧
      (execute usefulCustomFloatConfig () customFloatOneInputs 1).overflow = some ⟨1, 0⟩ ∧
      (execute usefulCustomFloatConfig () customFloatOneInputs 1).valid = some (some true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = splitPlus 14 (concatenate 14 14
        (BusAddsubFamily.evalBus (plusCircuit usefulCustomFloatConfig) (some 24, some 24))
        (BusAddsubFamily.evalBus (minusCircuit usefulCustomFloatConfig) (some 24, some 24))) :=
          custom_float_execution_plus 24 24
      _ = _ := by rw [custom_float_plus_bus, custom_float_minus_bus]; decide
  · calc
      _ = splitMinus 14 (concatenate 14 14
        (BusAddsubFamily.evalBus (plusCircuit usefulCustomFloatConfig) (some 24, some 24))
        (BusAddsubFamily.evalBus (minusCircuit usefulCustomFloatConfig) (some 24, some 24))) :=
          custom_float_execution_minus 24 24
      _ = _ := by rw [custom_float_plus_bus, custom_float_minus_bus]; decide
  · decide
  · decide

theorem floating_adder_total (c : BusAddsubFamily.Config) (hf : c.floatingPoint = true)
    (a b : Nat) :
    ∃ word, BusAddsubFamily.evalBus (BusAddsubFamily.compileCircuit c)
      (some a, some b) = some word := by
  apply BusAddsubFamily.evalBus_present
  intro node hn
  change node ∈ c.lanes.map (fun lane =>
    ⟨lane.aSource, lane.bSource, BusAddsubFamily.laneArithmetic c lane⟩) at hn
  rcases List.mem_map.mp hn with ⟨lane, _, rfl⟩
  simp [BusAddsubFamily.laneArithmetic, hf]

/-- Arbitrary standard-float input words produce both physical output buses.
The accepted total-arithmetic proof avoids enumerating single-precision
rounding candidates and includes every exceptional input encoding. -/
theorem standard_float_present_execution (a b : Nat) :
    (execute usefulSingleFloatConfig () (fun _ => { ai := a, bi := b }) 1).plus.isSome = true ∧
      (execute usefulSingleFloatConfig () (fun _ => { ai := a, bi := b }) 1).minus.isSome =
        true := by
  obtain ⟨plus, hp⟩ := floating_adder_total usefulSingleFloatConfig.plus rfl a b
  obtain ⟨minus, hm⟩ := floating_adder_total usefulSingleFloatConfig.minus rfl a b
  change BusAddsubFamily.evalBus (plusCircuit usefulSingleFloatConfig)
    (some a, some b) = some plus at hp
  change BusAddsubFamily.evalBus (minusCircuit usefulSingleFloatConfig)
    (some a, some b) = some minus at hm
  change
    (splitPlus 64 (concatenate 64 64
      (BusAddsubFamily.evalBus (plusCircuit usefulSingleFloatConfig) (some a, some b))
      (BusAddsubFamily.evalBus (minusCircuit usefulSingleFloatConfig) (some a, some b)))).isSome =
        true ∧
    (splitMinus 64 (concatenate 64 64
      (BusAddsubFamily.evalBus (plusCircuit usefulSingleFloatConfig) (some a, some b))
      (BusAddsubFamily.evalBus (minusCircuit usefulSingleFloatConfig) (some a, some b)))).isSome =
        true
  rw [hp, hm]
  simp [concatenate, splitPlus, splitMinus]

theorem disabled_enable_does_not_stall_arithmetic :
    (execute usefulPassConfig () disabledOnePlusOneInputs 2).plus = some ⟨8, 2⟩ ∧
      (execute usefulPassConfig () disabledOnePlusOneInputs 2).minus = some ⟨8, 0⟩ ∧
      (execute usefulPassConfig () disabledOnePlusOneInputs 2).valid = some (some false) := by
  decide

theorem hardcoded_half_nonzero_execution :
    (execute usefulHalfConfig () onePlusOneInputs 2).plus = some ⟨6, 1⟩ ∧
      (execute usefulHalfConfig () onePlusOneInputs 2).minus = some ⟨6, 0⟩ := by
  decide

def shiftedOnePlusOneInputs : Nat → Input :=
  fun _ => { ai := 1, bi := 1, sync := true, enable := true, shift := true }

theorem dynamic_scaling_selects_both_values :
    (execute usefulDynamicConfig () onePlusOneInputs 3).plus = some ⟨6, 2⟩ ∧
      (execute usefulDynamicConfig () shiftedOnePlusOneInputs 3).plus = some ⟨6, 1⟩ := by
  decide

theorem dynamic_shift_has_a_register :
    shiftSelect usefulDynamicConfig shiftedOnePlusOneInputs 0 = false ∧
      shiftSelect usefulDynamicConfig shiftedOnePlusOneInputs 1 = true := by
  decide

/-- With two extra adder banks, the selector must outlive its one-register
fanout tree. A single shifted input is followed by an unshifted input. -/
def dynamicPulseConfig : Config :=
  (resolvedWitnessConfig { scalingWitness .dynamic true with
    addPipeLatency := 1 }).get (by decide)

theorem dynamic_shift_pulse_delivery :
    let input := fun t => { onePlusOneInputs t with shift := decide (t = 0) }
    shiftSelect dynamicPulseConfig input 1 = false ∧
      shiftSelect dynamicPulseConfig input 3 = true ∧
      (execute dynamicPulseConfig () input 5).plus = some ⟨6, 1⟩ ∧
      (execute dynamicPulseConfig () input 6).plus = some ⟨6, 2⟩ := by
  decide

def pipelineWitnessParameters : Parameters :=
  { scalingWitness .grow true with addPipeLatency := 1 }

def pipelineWitnessConfig : Config :=
  (resolvedWitnessConfig pipelineWitnessParameters).get (by decide)

def pulseWitnessInputs (t : Nat) : Input :=
  if t = 0 then { ai := 1, bi := 1, sync := true, enable := true }
  else { ai := 0, bi := 0, sync := false, enable := false }

theorem pipeline_witness_resolves :
    resolve pipelineWitnessParameters = .ready pipelineWitnessConfig := by rfl

theorem pipeline_witness_aligned_latencies :
    dataTailCycles pipelineWitnessConfig = 4 ∧
      controlTailCycles pipelineWitnessConfig = 4 ∧
      tailFlagLatency pipelineWitnessParameters = some 5 := by decide

/-- The one-clock pulse follows the nonzero result through both banks. -/
theorem fixed_pipeline_aligned_execution :
    (execute pipelineWitnessConfig () pulseWitnessInputs 2).plus = some ⟨8, 0⟩ ∧
      (execute pipelineWitnessConfig () pulseWitnessInputs 2).sync = some false ∧
      (execute pipelineWitnessConfig () pulseWitnessInputs 2).valid = some (some false) ∧
      (execute pipelineWitnessConfig () pulseWitnessInputs 4).plus = some ⟨8, 2⟩ ∧
      (execute pipelineWitnessConfig () pulseWitnessInputs 4).sync = some true ∧
      (execute pipelineWitnessConfig () pulseWitnessInputs 4).valid = some (some true) ∧
      (execute pipelineWitnessConfig () pulseWitnessInputs 5).sync = some false ∧
      (execute pipelineWitnessConfig () pulseWitnessInputs 5).valid = some (some false) := by
  decide

theorem pipeline_witness_contributor_is_original_event :
    contributors pipelineWitnessConfig (executeTwiddle pipelineWitnessConfig () pulseWitnessInputs) 2 =
      none ∧
    contributors pipelineWitnessConfig (executeTwiddle pipelineWitnessConfig () pulseWitnessInputs) 4 =
      some ⟨0, some 0, some 0, some 0⟩ := by decide

/-- A symbolic positive payload at every source clock, with arbitrary finite
register depth. Event identity is independent of the arithmetic payload. -/
theorem positive_event_at_every_clock (latency k : Nat) :
    pipeline latency (tag (fun t : Nat => t + 1)) none (k + latency) =
      some ⟨k, k + 1⟩ ∧ 0 < k + 1 :=
  ⟨event_delivery latency (fun t : Nat => t + 1) k, by omega⟩

def roundingCarryParameters : Parameters :=
  { fixedResolutionWitness .general false with
    fftSize := 5, coeffs := [15],
    bitgrowth := false,
    hardcodeShifts := true, downshift := true, binPtIn := 1,
    quantization := "Round  (unbiased: +/- Inf)" }

def roundingCarryConverter : BusConvertFamily.Configuration :=
  { lanes := List.replicate 4 ⟨5, 3, 2, 1, .signed, true, .roundAway, .wrap⟩,
    latency := 1, misc := false, of := true, complex := true }

theorem rounding_carry_actual_child :
    ∃ c, resolve roundingCarryParameters = .ready c ∧
      c.converter = some roundingCarryConverter ∧
      conversionCycles c = 1 ∧ c.source.nInputs = 1 := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- A single carry in the last of four 5-bit input fields. -/
def roundingCarryWord : PackedWord := ⟨20, 7⟩

theorem rounding_carry_input_is_bounded :
    roundingCarryWord.bits < 2 ^ roundingCarryWord.width := by decide

theorem rounding_carry_converter_contract :
    ConversionContract roundingCarryConverter roundingCarryWord
      (numericConvert roundingCarryConverter roundingCarryWord) :=
  numericConvert_contract roundingCarryConverter (by decide) roundingCarryWord

theorem rounded_overflow_grouped :
    numericConvert roundingCarryConverter roundingCarryWord =
      ⟨some ⟨12, 4⟩, [false, false, false, true]⟩ ∧
      aggregateFlags 1 (numericConvert roundingCarryConverter roundingCarryWord).flags =
        [true] ∧
      Casper.ComplexConvert.signedDecode 3 4 = -4 ∧
      BusConvertFamily.conversion .roundAway .error 3 2 1 7 = none := by
  decide

theorem rounding_changes_overflow :
    BusConvertFamily.conversion .truncate .wrap 3 2 1 7 = some 3 ∧
      BusConvertFamily.conversion .roundAway .wrap 3 2 1 7 = some 4 ∧
      BusConvertFamily.conversion .roundAway .saturate 3 2 1 7 = some 3 ∧
      BusConvertFamily.signedOverflowFlag .truncate 5 3 2 1 7 = false ∧
      BusConvertFamily.signedOverflowFlag .roundAway 5 3 2 1 7 = true := by decide

def roundingCarryConfig : Config :=
  (resolvedWitnessConfig roundingCarryParameters).get (by decide)

/-- At the resolved Constant-word boundary supply −1+0i (three-bit code 4).
The output sum before scaling is 3 + (−1)·(−4) = 7 in integer codes. -/
def negativeOneCoefficientData : CoeffGenFamily.ResolvedData :=
  { halfRealCoefficientData with
    staticWords := fun c =>
      (⟨4 % CoeffGenFamily.modulus c.width,
        Nat.mod_lt _ (CoeffGenFamily.modulus_positive _)⟩,
       ⟨0, CoeffGenFamily.modulus_positive _⟩) }

def carryInputs (t : Nat) : Input :=
  if t = 0 then { ai := 3, bi := 4, sync := true } else { ai := 0, bi := 0 }

/-- After six clocks the sum enters the final converter. The rounded result
wraps at clock seven, followed by the registered lane flag at clock eight. -/
theorem rounded_overflow_reaches_public_port :
    let out := execute roundingCarryConfig negativeOneCoefficientData carryInputs
    (out 7).plus = some ⟨6, 4⟩ ∧ (out 7).sync = some true ∧
      (out 8).overflow = some ⟨1, 1⟩ ∧ (out 9).overflow = some ⟨1, 0⟩ := by
  decide

theorem overflow_grouping_retains_lane_identity :
    aggregateFlags 2 [false, false, false, false, true, false, false, false] =
      [true, false] ∧
      aggregateFlags 2 [false, false, false, false, false, false, true, false] =
        [false, true] := by decide

end Casper.ButterflyDirectFamily
