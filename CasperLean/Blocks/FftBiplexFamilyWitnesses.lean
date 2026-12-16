import CasperLean.Blocks.FftBiplexFamilyDelivery
import CasperLean.Blocks.BiplexCoreFamilyWitnesses

/-!
Resolved classes and numerical frame witnesses from public input histories.
The fixed two-stage frame and the three-stage custom
floating frame use the aligned event permutation.
-/

namespace Casper.Blocks.FftBiplexFamily

open Casper.HW Casper.BiplexCplxUnscrambler

/-- Embed an accepted core parameter class as a one-stream wrapper. -/
def fromCore (p : BiplexCoreFamily.Parameters) : Parameters :=
  { nStreams := 1, nInputs := p.nInputs, fftSize := p.fftSize,
    inputBitWidth := p.inputBitWidth, binPtIn := p.binPtIn,
    coeffBitWidth := p.coeffBitWidth, async := p.async,
    addLatency := p.addLatency, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    quantization := p.quantization, overflow := p.overflow,
    delaysBitLimit := p.delaysBitLimit, coeffsBitLimit := p.coeffsBitLimit,
    coeffSharing := p.coeffSharing, coeffDecimation := p.coeffDecimation,
    maxFanout := p.maxFanout, multSpec := p.multSpec,
    bitgrowth := p.bitgrowth, maxBits := p.maxBits,
    hardcodeShifts := p.hardcodeShifts, shiftSchedule := p.shiftSchedule,
    dsp48Adders := p.dsp48Adders,
    childDefaults := ⟨p.floating, p.floatSelection, p.expWidth, p.fracWidth,
      p.addPipeLatency, p.multPipeLatency⟩ }

def resolvedConfig (p : Parameters) : Option Config :=
  match resolve p with
  | .ready config => some config
  | _ => none

theorem resolved_config_exists (p : Parameters)
    (h : (resolvedConfig p).isSome = true) : ∃ c, resolve p = .ready c := by
  unfold resolvedConfig at h
  cases hr : resolve p <;> simp_all

/-- Replay the wrapper guards with an already established child result. -/
private theorem resolve_ready_of_core (c : Config)
    (built : BiplexCoreFamily.resolve (coreParameters c.source) = .ready c.core) :
    resolve c.source = .ready c := by
  have count : 0 < busCountInt c.source := Int.mul_pos c.inputs_pos c.streams_pos
  have prefixes : splitterPrefixesOK c.source ≠ false := by simp [c.splitter_prefixes]
  have ports : splitterPortsOK c.source ≠ false := by simp [c.splitter_ports]
  simp only [resolve, if_neg (Int.not_lt.mpr (Int.le_of_lt c.fft_pos)),
    dif_pos c.selectors_valid, if_neg (Int.not_le.mpr count), dif_neg (Int.not_le.mpr c.output_pos), dif_neg prefixes,
    dif_neg (Int.not_le.mpr c.streams_pos), dif_neg (Int.not_le.mpr c.inputs_pos),
    dif_neg ports, dif_pos c.input_pos]
  split <;> first
    | rename_i child eqn
      have same : child = c.core := BiplexCoreFamily.Resolution.ready.inj (eqn.symm.trans built)
      subst child
      rw [dif_pos c.child_fits]
    | grind

/-- A core configuration already contains its successful ordered plan. -/
private theorem core_ready_of_plan (c : BiplexCoreFamily.Config) :
    BiplexCoreFamily.resolve c.source = .ready c := by
  rcases c with ⟨p, hn, hs, valid, stages, plan⟩
  change BiplexCoreFamily.resolve p = .ready _
  rw [BiplexCoreFamily.resolve, dite_eq_right hn, dite_eq_right (Int.not_lt.mpr hs)]
  unfold BiplexCoreFamily.resolveNonempty
  split
  · rename_i i reason bad
    rw [valid] at bad
    contradiction
  split
  · rename_i i r he
    rw [plan] at he
    contradiction
  · rename_i i r he
    rw [plan] at he
    contradiction
  · rename_i children he
    rw [plan] at he
    cases he
    rfl

private theorem transport_plan {p q : BiplexCoreFamily.Parameters}
    (step : ∀ i child, BiplexCoreFamily.ReadyAt p i child → BiplexCoreFamily.ReadyAt q i child)
    {indices stages} (plan : BiplexCoreFamily.Planned p indices stages) :
    BiplexCoreFamily.Planned q indices stages := by
  induction plan with
  | nil => exact .nil
  | cons first _ ih => exact .cons (step _ _ first) ih

private theorem forwarded_stage_parameters (size : BiplexCoreFamily.SizeClass)
    (number : BiplexCoreFamily.NumericClass) (shift : BiplexCoreFamily.ShiftClass) (async : Bool)
    (i : Nat) (bram down : Bool) :
    let p := BiplexCoreFamily.witnessParameters size number shift async
    BiplexCoreFamily.stageParameters (coreParameters (fromCore p)) i bram down =
      BiplexCoreFamily.stageParameters p i bram down := by
  cases size <;> rfl

/-- Forwarding pads the three-stage multiplier vector. The second normalization
inside the core gives exactly the original per-stage parameters in both sizes. -/
private def forwardedCore (size : BiplexCoreFamily.SizeClass) (number : BiplexCoreFamily.NumericClass)
    (shift : BiplexCoreFamily.ShiftClass) (async : Bool) (child : BiplexCoreFamily.Config)
    (built : BiplexCoreFamily.resolve (BiplexCoreFamily.witnessParameters size number shift async) =
      .ready child) : BiplexCoreFamily.Config where
  source := coreParameters (fromCore (BiplexCoreFamily.witnessParameters size number shift async))
  nonempty := by
    change ¬ ((1 : Int) = 0 ∨ BiplexCoreFamily.sizeValue size = 0)
    cases size <;> decide
  sizeLowerBound := by
    change 2 ≤ BiplexCoreFamily.sizeValue size
    cases size <;> decide
  validated := by cases size <;> cases number <;> cases shift <;> rfl
  stages := child.stages
  planReady := by
    let p := BiplexCoreFamily.witnessParameters size number shift async
    have source : child.source = p := BiplexCoreFamily.resolve_source _ _ built
    have original := child.planning
    rw [source] at original
    apply BiplexCoreFamily.resolveStages_ready_of_spec
    refine transport_plan (p := p) ?_ original
    intro i stage ready
    obtain ⟨bram, down, hd, hs, hc⟩ := ready
    have params := forwarded_stage_parameters size number shift async i bram down
    exact ⟨bram, down, hd, hs, (congrArg FftStageNFamily.resolve params).trans hc⟩

/-- Only the lane count, word width and async flag of the root source occur
in execution. The forwarded plan already shares the same stage list. -/
private theorem execute_forwarded (size : BiplexCoreFamily.SizeClass) (number : BiplexCoreFamily.NumericClass)
    (shift : BiplexCoreFamily.ShiftClass) (async : Bool) (child : BiplexCoreFamily.Config)
    (built : BiplexCoreFamily.resolve (BiplexCoreFamily.witnessParameters size number shift async) =
      .ready child) (env : BiplexCoreFamily.Environment child.stages) (input : Nat → BiplexCoreFamily.Input) :
    BiplexCoreFamily.execute (forwardedCore size number shift async child built) env input =
      BiplexCoreFamily.execute child env input := by
  have src := BiplexCoreFamily.resolve_source _ _ built
  simp only [BiplexCoreFamily.execute, BiplexCoreFamily.seedTrace, BiplexCoreFamily.seedValues, src] <;> rfl

/-- Both small accepted size classes, fixed/single/custom inherited arithmetic,
all four shift classes, async on/off, both storage results and both effective
synchronous Constant values are retained by the wrapper construction. -/
theorem small_configuration_classes_resolve
    (size : BiplexCoreFamily.SizeClass) (number : BiplexCoreFamily.NumericClass)
    (shift : BiplexCoreFamily.ShiftClass) (async storage constant : Bool) :
    ∃ c, resolve
      { fromCore (BiplexCoreFamily.witnessParameters size number shift async) with
        storageBram := storage, syncEnableDefault := constant } = .ready c := by
  obtain ⟨child, built⟩ := BiplexCoreFamily.all_small_configuration_classes_resolve size number shift async
  let p := { fromCore (BiplexCoreFamily.witnessParameters size number shift async) with
    storageBram := storage, syncEnableDefault := constant }
  let core := forwardedCore size number shift async child built
  have inputPos : 0 < p.inputBitWidth := by
    cases number <;> simp [p, fromCore, BiplexCoreFamily.witnessParameters]
  have fftPos : 0 < p.fftSize := by
    cases size <;> simp [p, fromCore, BiplexCoreFamily.witnessParameters, BiplexCoreFamily.sizeValue]
  have outPos : 0 < outputBits p := by
    unfold outputBits
    split
    · have hmax : p.maxBits = 40 := rfl
      omega
    · exact inputPos
  let c : Config :=
    ⟨p, core, rfl, by change (0 : Int) < 1; decide, by change (0 : Int) < 1; decide,
      fftPos, inputPos, by change (0 : Int) ≤ 1; decide, outPos,
      by change (1 : Int) ≤ 2147483647 ∧ BiplexCoreFamily.sizeValue size ≤ 9007199254740992; cases size <;> decide, by cases size <;> rfl, rfl, rfl⟩
  exact ⟨c, resolve_ready_of_core c (core_ready_of_plan core)⟩

/-- Synchronous custom floating point, growth enabled, one pair, distributed map. -/
def customGrowthParameters : Parameters :=
  fromCore (BiplexCoreFamily.witnessParameters .three .custom .growth false)

theorem custom_growth_resolves : ∃ c, resolve customGrowthParameters = .ready c :=
  small_configuration_classes_resolve .three .custom .growth false false true

private theorem custom_growth_stage_width {stage : FftStageNFamily.Config}
    (ready : BiplexCoreFamily.ReadyAt (coreParameters customGrowthParameters) 2 stage) :
    Casper.ButterflyDirectFamily.publicBusWidth stage.butterfly = 14 := by
  obtain ⟨bram, down, _, _, hr⟩ := ready
  have src := FftStageNFamily.resolve_source _ _ hr
  have bf := Casper.ButterflyDirectFamily.resolve_source _ _ stage.bfReady
  unfold Casper.ButterflyDirectFamily.publicBusWidth
  rw [bf, src] <;> rfl

private theorem custom_growth_last_width {stages}
    (plan : BiplexCoreFamily.Planned (coreParameters customGrowthParameters) [0, 1, 2] stages) :
    BiplexCoreFamily.lastDataWidth stages = 14 := by
  cases plan with
  | cons _ tail =>
    cases tail with
    | cons _ tail =>
      cases tail with
      | cons ready tail =>
        cases tail
        exact custom_growth_stage_width ready

theorem custom_growth_width_mismatch (c : Config) (built : resolve customGrowthParameters = .ready c) :
    outputWidth c.source = 20 ∧ (coreType c).w = 14 ∧ ¬ WidthCompatible c := by
  have src := resolve_source _ _ built
  have core := c.core_source.trans (congrArg coreParameters src)
  have plan := c.core.planning
  rw [core] at plan
  have width : (coreType c).w = 14 := custom_growth_last_width plan
  have out : outputWidth c.source = 20 := by rw [src] <;> rfl
  have lanes : busCount c.source = 1 := by rw [src] <;> rfl
  exact ⟨out, width, by simp only [WidthCompatible, width, lanes, out] <;> decide⟩

theorem custom_growth_split_absent (c : Config) (built : resolve customGrowthParameters = .ready c)
    (bits : Nat) : splitWord (outputWidth c.source) 0 ⟨coreType c, bits⟩ = none := by
  obtain ⟨out, width, _⟩ := custom_growth_width_mismatch c built
  simp [splitWord, width, out]

theorem custom_growth_ports_absent (c : Config) (built : resolve customGrowthParameters = .ready c)
    (env : Environment c) (input : Nat → Input) (T t : Nat) (ht : t ≤ T) :
    observe (execute c env input T) 1 t = none ∧ observe (execute c env input T) 2 t = none := by
  obtain ⟨out, width, _⟩ := custom_growth_width_mismatch c built
  have lanes : busCount c.source = 1 := by rw [resolve_source _ _ built] <;> rfl
  exact ⟨undersized_core_lane_absent c env input T t 0 ht
      (by rw [lanes] <;> decide) (by rw [width, out] <;> decide),
    undersized_core_lane_absent c env input T t 1 ht
      (by rw [lanes] <;> decide) (by rw [width, out] <;> decide)⟩

def usefulParameters : Parameters :=
  fromCore (BiplexCoreFamily.witnessParameters .two .fixed .growth true)

theorem useful_core_parameters :
    coreParameters usefulParameters =
      BiplexCoreFamily.witnessParameters .two .fixed .growth true := by rfl

def usefulConfig : Config :=
  { source := usefulParameters
    core := BiplexCoreFamily.usefulConfig
    core_source := (BiplexCoreFamily.resolve_source _ _ BiplexCoreFamily.useful_config_is_resolved).trans
      useful_core_parameters.symm
    streams_pos := by decide
    inputs_pos := by decide
    fft_pos := by decide
    input_pos := by decide
    bram_nonneg := by decide
    output_pos := by decide
    child_fits := by decide
    selectors_valid := rfl
    splitter_prefixes := rfl
    splitter_ports := rfl }

theorem useful_config_is_resolved : resolve usefulParameters = .ready usefulConfig :=
  resolve_ready_of_core usefulConfig ((congrArg BiplexCoreFamily.resolve useful_core_parameters).trans
    BiplexCoreFamily.useful_config_is_resolved)

def usefulInput (t : Nat) : Input :=
  { data := fun position => if position = 0 then 8 else 16
    sync := decide (t = 0)
    shift := 0
    enable := true }

def usefulEnvironment : Environment usefulConfig :=
  BiplexCoreFamily.zeroCoefficientEnvironment BiplexCoreFamily.usefulConfig.stages

theorem useful_input_packing :
    coreInput usefulParameters usefulInput = BiplexCoreFamily.usefulInput := by
  funext t
  rfl

/-- Concrete nonzero complex words enter the core through the wrapper ports;
the checked core contributes both named words, sync, valid and overflow at clock 14. -/
theorem useful_core_execution_exact :
    (BiplexCoreFamily.execute usefulConfig.core usefulEnvironment
      (coreInput usefulConfig.source usefulInput)).values 14 =
      { plus := some ⟨10, 97⟩, minus := some ⟨10, 127⟩,
        overflow := some ⟨1, 0⟩, sync := some true, valid := some (some true) } := by
  change (BiplexCoreFamily.execute BiplexCoreFamily.usefulConfig
    (BiplexCoreFamily.zeroCoefficientEnvironment BiplexCoreFamily.usefulConfig.stages)
    (coreInput usefulParameters usefulInput)).values 14 = _
  exact (congrArg (fun history => (BiplexCoreFamily.execute BiplexCoreFamily.usefulConfig
    usefulEnvironment history).values 14) useful_input_packing).trans BiplexCoreFamily.useful_execution_exact

theorem useful_packed_inputs_nonzero :
    (coreInput usefulParameters usefulInput 0).pol1 = 8 ∧
    (coreInput usefulParameters usefulInput 0).pol2 = 16 := ⟨rfl, rfl⟩

private theorem overflow_sample (c : Config) (env : Environment c) (input : Nat → Input)
    (T : Nat) (ht : 14 ≤ T) (count : busCount c.source = 1)
    (row : (BiplexCoreFamily.execute c.core env (coreInput c.source input)).values 14 =
      { plus := some ⟨10, 97⟩, minus := some ⟨10, 127⟩,
        overflow := some ⟨1, 0⟩, sync := some true, valid := some (some true) }) :
    observe (execute c env input T) 3 14 = some ⟨{ w := 1 }, 0⟩ := by
  have h := overflow_direct c env input T 14 ht
  rw [count, coreOverflow, row] at h
  exact h

private theorem valid_sample (c : Config) (env : Environment c) (input : Nat → Input)
    (T : Nat) (ha : c.source.async = true) (count : busCount c.source = 1)
    (ht : 14 + Casper.BiplexCplxUnscrambler.Storage.validDelay
      (unscramblerParameters c.source) c.source.storageBram true + 2 ≤ T)
    (row : (BiplexCoreFamily.execute c.core env (coreInput c.source input)).values 14 =
      { plus := some ⟨10, 97⟩, minus := some ⟨10, 127⟩,
        overflow := some ⟨1, 0⟩, sync := some true, valid := some (some true) }) :
    observe (execute c env input T) 4 (14 + Casper.BiplexCplxUnscrambler.Storage.validDelay
      (unscramblerParameters c.source) c.source.storageBram true + 2) = some (syncTV true) := by
  have h := public_valid_delivery c env input ha 14 T ht
  rw [count, coreEnable, row] at h
  exact h

/-- The source's overflow bypass exposes the same concrete flag immediately;
no unscrambler latency is added to this sideband. -/
theorem useful_public_overflow (T : Nat) (ht : 14 ≤ T) :
    observe (execute usefulConfig usefulEnvironment usefulInput T) 3 14 =
      some ⟨{ w := 1 }, 0⟩ := by
  exact overflow_sample usefulConfig usefulEnvironment usefulInput T ht rfl useful_core_execution_exact

def usefulValidClock : Nat :=
  14 + Casper.BiplexCplxUnscrambler.Storage.validDelay
    (unscramblerParameters usefulParameters) usefulParameters.storageBram true + 2

theorem useful_valid_clock_exact : usefulValidClock = 19 := by rfl

/-- Public validity production from the explicit root history, discharged
through the arithmetic core and the actual unscrambler latency theorem. -/
theorem useful_public_valid_production (T : Nat) (ht : usefulValidClock ≤ T) :
    observe (execute usefulConfig usefulEnvironment usefulInput T) 4 usefulValidClock =
      some (syncTV true) := by
  exact valid_sample usefulConfig usefulEnvironment usefulInput T rfl rfl ht useful_core_execution_exact

theorem useful_width_compatible : WidthCompatible usefulConfig := by
  change BiplexCoreFamily.lastDataWidth BiplexCoreFamily.usefulConfig.stages = 10
  have h := BiplexCoreFamily.public_data_shape BiplexCoreFamily.usefulConfig
    (BiplexCoreFamily.zeroCoefficientEnvironment BiplexCoreFamily.usefulConfig.stages)
    BiplexCoreFamily.usefulInput 14 ⟨10, 97⟩
  have hp : ((BiplexCoreFamily.execute BiplexCoreFamily.usefulConfig
      (BiplexCoreFamily.zeroCoefficientEnvironment BiplexCoreFamily.usefulConfig.stages)
      BiplexCoreFamily.usefulInput).values 14).plus = some ⟨10, 97⟩ :=
    congrArg (fun row : BiplexCoreFamily.StageOutput => row.plus) BiplexCoreFamily.useful_execution_exact
  exact (h.1 hp).1.symm

/-- Every finite horizon of this positive witness has both public data words;
their exact bit meaning remains the independent storage formula. -/
theorem useful_public_data_production (T t : Nat) (ht : t ≤ T) :
    ∃ left right,
      observe (execute usefulConfig usefulEnvironment usefulInput T) 1 t = some left ∧
      observe (execute usefulConfig usefulEnvironment usefulInput T) 2 t = some right := by
  have hl := public_data_field usefulConfig usefulEnvironment usefulInput
    useful_width_compatible T t 0 ht (by change 0 < 2; decide)
  have hr := public_data_field usefulConfig usefulEnvironment usefulInput
    useful_width_compatible T t 1 ht (by change 1 < 2; decide)
  exact ⟨_, _, hl, hr⟩

theorem distinct_port_event_identity :
    dataName manyPorts 1 10 false = "pol1_10_in" ∧
    dataName manyPorts 11 0 false = "pol11_0_in" ∧
    dataName manyPorts 1 10 true = "pol1_10_out" ∧
    dataName manyPorts 11 0 true = "pol11_0_out" ∧
    dataName initializerDefaults 0 1 false = "pol01_in" := by
  have a : collision manyPorts 1 10 := ⟨⟨11, by decide⟩, ⟨0, by decide⟩, by decide, by decide +kernel⟩
  have b : collision manyPorts 11 0 := ⟨⟨1, by decide⟩, ⟨10, by decide⟩, by decide, by decide +kernel⟩
  simp only [dataName, portLabel, if_pos a, if_pos b]
  exact ⟨rfl, rfl, rfl, rfl, by decide⟩

theorem inherited_pipeline_is_not_repaired :
    (coreParameters { initializerDefaults with
      childDefaults := { addPipeLatency := 7, multPipeLatency := 9 } }).addPipeLatency = 7 ∧
    (coreParameters { initializerDefaults with
      childDefaults := { addPipeLatency := 7, multPipeLatency := 9 } }).multPipeLatency = 9 := ⟨rfl, rfl⟩

theorem dsp48_direct_call_preserves_latency :
    (coreParameters { initializerDefaults with dsp48Adders := true, addLatency := 7 }).addLatency = 7 := by rfl

theorem invalid_multiplier_rejected :
    resolve { initializerDefaults with multSpec := [-1] } = .boundary (.invalidMultiplier 1) ∧
    resolve { initializerDefaults with multSpec := [0, 3], nStreams := 0 } =
      .boundary (.invalidMultiplier 2) ∧
    firstInvalid { initializerDefaults with multSpec := [0, 1, 99] } = none := ⟨rfl, rfl, rfl⟩

/-- An impulse at zero and continuous enable meet the source conditions on any prefix. -/
private theorem initial_root_service (p : Parameters) (input : Nat → Input)
    (hs : ∀ t, (input t).sync = syncImpulse 0 t) (he : ∀ t, (input t).enable = true)
    (hc : p.async = false → p.syncEnableDefault = true) (T : Nat) : RootService p input 0 T :=
  ⟨fun k _ => by simpa only [Nat.zero_add] using hs k,
   fun _ k _ => he _, hc⟩

/-- The left first sample of the aligned frame reads core clock 15.
Evaluate only the second stage, using the accepted first-stage cache. -/
def fixedFirstBits : Nat :=
  BiplexCoreFamily.wordBits ((BiplexCoreFamily.execute BiplexCoreFamily.usefulConfig
    (BiplexCoreFamily.zeroCoefficientEnvironment BiplexCoreFamily.usefulConfig.stages)
    BiplexCoreFamily.usefulInput).values 15).plus

private theorem fixed_cached_plus :
    BiplexCoreFamily.wordBits ((FftStageNFamily.execute
      BiplexCoreFamily.usefulSecondStage BiplexCoreFamily.usefulSecondPolicy
      BiplexCoreFamily.usefulSecondCoefficients BiplexCoreFamily.usefulCachedSecondInput 15).plus) = 128 := by
  decide +kernel

theorem fixed_first_bits_exact : fixedFirstBits = 128 := by
  have cached := congrArg (fun history => BiplexCoreFamily.wordBits ((FftStageNFamily.execute
    BiplexCoreFamily.usefulSecondStage BiplexCoreFamily.usefulSecondPolicy
    BiplexCoreFamily.usefulSecondCoefficients history 15).plus)) BiplexCoreFamily.useful_second_input_cached
  exact (congrArg (fun tr : BiplexCoreFamily.Trace => BiplexCoreFamily.wordBits (tr.values 15).plus)
    BiplexCoreFamily.useful_two_stage_execution).trans (cached.trans fixed_cached_plus)

theorem fixed_first_bits_nonzero : 0 < fixedFirstBits % 1024 := by
  simp [fixed_first_bits_exact]

def fixedFrameConfig (storage : Bool) : Config :=
  { usefulConfig with source := { usefulParameters with storageBram := storage } }

theorem fixed_frame_is_resolved (storage : Bool) :
    resolve (fixedFrameConfig storage).source = .ready (fixedFrameConfig storage) :=
  resolve_ready_of_core (fixedFrameConfig storage) ((congrArg BiplexCoreFamily.resolve useful_core_parameters).trans
    BiplexCoreFamily.useful_config_is_resolved)

/-- Both explicit and sinusoidal storage return a lookup configuration. -/
private theorem explicit_lookup (p : Casper.CoeffGenFamily.Parameters)
    (a : Casper.CoeffGenFamily.Analysis) (t : Nat) (m : Option Int)
    (plan : Option Casper.CoeffGenFamily.StoragePlan) (c : Casper.CoeffGenFamily.Config)
    (h : Casper.CoeffGenFamily.resolveExplicitLookup p a t m plan = .ready c) :
    ∃ k, c = .lookup k ∧ k.source = p := by
  unfold Casper.CoeffGenFamily.resolveExplicitLookup at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact ⟨_, rfl, rfl⟩

private theorem coeff_resolve_lookup_of_params (cp : Casper.CoeffGenFamily.Parameters)
    (cfg : Casper.CoeffGenFamily.Config)
    (hres : Casper.CoeffGenFamily.resolve cp = .ready cfg)
    (hlen : cp.coeffs.length ≠ 1) (hgen : cp.coeffGeneration = false) :
    ∃ k, cfg = .lookup k ∧ k.source = cp := by
  unfold Casper.CoeffGenFamily.resolve at hres
  rw [if_neg hlen] at hres
  split at hres
  · cases hres
  split at hres
  · cases hres
  split at hres
  · cases hres
  unfold Casper.CoeffGenFamily.resolveDynamic at hres
  split at hres
  · cases hres
  dsimp only at hres
  split at hres
  · exact explicit_lookup _ _ _ _ _ _ hres
  split at hres
  · cases hres
  simp only [hgen, Bool.and_false, Bool.false_eq_true, ite_false] at hres
  unfold Casper.CoeffGenFamily.resolveLookup at hres
  dsimp only at hres
  split at hres
  · cases hres
  split at hres
  · exact explicit_lookup _ _ _ _ _ _ hres
  split at hres <;> cases hres
  exact ⟨_, rfl, rfl⟩

private def lookupTicks (p : Casper.TwiddleGeneralFamily.Parameters) : Option Nat :=
  match Casper.TwiddleGeneralFamily.parseRounding p.quantization,
      Casper.TwiddleGeneralFamily.parseOverflow p.overflow with
  | some q, some o =>
    let cp := Casper.TwiddleGeneralFamily.coefficientParameters p q
    if cp.coeffs.length ≠ 1 ∧ cp.coeffGeneration = false then
      some (Casper.CoeffGenFamily.expectedLookupLatency cp +
        ((Casper.TwiddleGeneralFamily.fanLatency p).toNat + p.multLatency.toNat +
         p.addLatency.toNat + (Casper.TwiddleGeneralFamily.effectiveMultPipeLatency p).toNat) +
        Casper.TwiddleGeneralFamily.postPipelineLatency p)
    else none
  | _, _ => none

private theorem lookup_ticks_sound (c : Casper.TwiddleGeneralFamily.Config)
    (hf : c.source.floating = true) (ticks : Nat) (h : lookupTicks c.source = some ticks) :
    Casper.TwiddleGeneralFamily.totalDataLatency c (FftStageNFamily.zeroCoefficients (.general c)) =
      ticks := by
  have noConversion : c.converter = none := by
    cases hc : c.converter with
    | none => rfl
    | some cv =>
      have ready := c.converterReady
      rw [hc] at ready
      have fixed : c.source.floating = false := ready.1
      simp [hf] at fixed
  let cp := Casper.TwiddleGeneralFamily.coefficientParameters c.source c.rounding
  simp only [lookupTicks, c.roundingAssigned, c.overflowAssigned] at h
  split at h
  · rename_i hcond
    obtain ⟨hlen, hgen⟩ := hcond
    obtain ⟨k, hk, hsrc⟩ := coeff_resolve_lookup_of_params cp c.coefficient c.coefficientReady hlen hgen
    simpa only [Casper.TwiddleGeneralFamily.totalDataLatency, Casper.TwiddleGeneralFamily.coefficientLatency,
      Casper.TwiddleGeneralFamily.postMultiplierLatency, Casper.TwiddleGeneralFamily.conversionLatency,
      hk, noConversion, Nat.add_zero, Casper.TwiddleGeneralFamily.multiplier_data_latency_exact,
      Casper.CoeffGenFamily.lookup_latency_exact, hsrc] using Option.some.inj h
  · cases h

/-- The three twiddle branches reached by the witnesses. An unhandled branch
returns none, so it cannot certify a clock. -/
private def twiddleTicks (p : Casper.ButterflyDirectFamily.Parameters) : Option Nat :=
  match Casper.ButterflyDirectFamily.twiddleKind p with
  | .passThrough => some 0
  | .stageTwo =>
    let raw := Casper.ButterflyDirectFamily.stageTwoParameters p
    some (raw.bramLatency.toNat + (Casper.TwiddleStage2.postRaw raw).toNat)
  | .general =>
    let raw := Casper.ButterflyDirectFamily.generalParameters p
    if raw.floating then lookupTicks raw else none
  | _ => none

private theorem twiddle_ticks_sound (p : Casper.ButterflyDirectFamily.Parameters)
    (tw : Casper.ButterflyDirectFamily.TwiddleConfig) (ready : Casper.ButterflyDirectFamily.TwiddleReady p tw)
    (ticks : Nat) (h : twiddleTicks p = some ticks) :
    Casper.ButterflyDirectFamily.twiddleLatencyFor tw (FftStageNFamily.zeroCoefficients tw) = ticks := by
  cases tw with
  | passThrough =>
    have kind : Casper.ButterflyDirectFamily.twiddleKind p = .passThrough := ready
    exact Option.some.inj (by simpa only [twiddleTicks, kind,
      Casper.ButterflyDirectFamily.twiddleLatencyFor] using h)
  | coeffZero delay => simp [twiddleTicks, ready.1] at h
  | coeffOne delay => simp [twiddleTicks, ready.1] at h
  | quarterTurn q =>
    have hs := Casper.ButterflyDirectFamily.quarter_resolve_source _ q ready.2
    have hl := q.singleton
    rw [hs] at hl
    simp [twiddleTicks, ready.1, lookupTicks, Casper.TwiddleGeneralFamily.coefficientParameters,
      hl] at h
    split at h <;> simp_all
  | stageTwo c =>
    have src := Casper.ButterflyDirectFamily.stage_resolve_source _ _ ready.2
    apply Option.some.inj
    simpa only [twiddleTicks, ready.1, Casper.ButterflyDirectFamily.twiddleLatencyFor,
      Casper.TwiddleStage2.Config.total, Casper.TwiddleStage2.Config.bram,
      Casper.TwiddleStage2.Config.post, src] using h
  | general c =>
    have src := Casper.ButterflyDirectFamily.general_resolve_source _ _ ready.2
    by_cases hf : (Casper.ButterflyDirectFamily.generalParameters p).floating = true
    · apply lookup_ticks_sound c (by simpa only [src] using hf)
      simpa only [src, twiddleTicks, ready.1, if_pos hf] using h
    · simp [twiddleTicks, ready.1, hf] at h

private def controlTicks (p : FftStageNFamily.Parameters) : Nat :=
  2 * (FftStageNFamily.fanLatency p + FftStageNFamily.bramComp p) + FftStageNFamily.muxLatency p +
    FftStageNFamily.delayDepth p +
    (Casper.ButterflyDirectFamily.tailControlLatency (FftStageNFamily.butterflyParameters p)).toNat

private def stepTicks (p : BiplexCoreFamily.Parameters) (i : Nat) : Option Nat :=
  match BiplexCoreFamily.delayChoice p i, BiplexCoreFamily.shiftChoice p i with
  | bram, some down =>
    let s := BiplexCoreFamily.stageParameters p i bram down
    (twiddleTicks (FftStageNFamily.butterflyParameters s)).map (controlTicks s + ·)
  | _, _ => none

private theorem step_ticks_sound {p i stage} (ready : BiplexCoreFamily.ReadyAt p i stage)
    (root ticks : Nat) (h : stepTicks p i = some ticks) :
    stageMarker stage (FftStageNFamily.zeroCoefficients stage.butterfly.twiddle) root = root + ticks := by
  obtain ⟨bram, down, hd, hs, resolved⟩ := ready
  let s := BiplexCoreFamily.stageParameters p i bram down
  have src : stage.source = s := FftStageNFamily.resolve_source _ _ resolved
  have bf : stage.butterfly.source = FftStageNFamily.butterflyParameters s :=
    (Casper.ButterflyDirectFamily.resolve_source _ _ stage.bfReady).trans
      (congrArg FftStageNFamily.butterflyParameters src)
  have built : Casper.ButterflyDirectFamily.TwiddleReady (FftStageNFamily.butterflyParameters s)
      stage.butterfly.twiddle := by simpa only [bf] using stage.butterfly.twiddleReady
  simp only [stepTicks, hd, hs] at h
  change (twiddleTicks (FftStageNFamily.butterflyParameters s)).map (controlTicks s + ·) = some ticks at h
  cases ht : twiddleTicks (FftStageNFamily.butterflyParameters s) with
  | none => simp [ht] at h
  | some w =>
    have sum : controlTicks s + w = ticks := by simpa [ht] using h
    have tw := twiddle_ticks_sound _ _ built w ht
    rw [← sum]
    simp only [stageMarker, frontMarker, counterMarker, Casper.ButterflyDirectFamily.twiddleLatency,
      tw, Casper.ButterflyDirectFamily.controlTailCycles, bf, FftStageNFamily.syncMuxLatency,
      FftStageNFamily.Config.fan, FftStageNFamily.Config.bram, FftStageNFamily.Config.mux,
      FftStageNFamily.Config.depth, src, controlTicks]
    cases ha : s.async <;> simp [ha] <;> omega

private def planTicks (p : BiplexCoreFamily.Parameters) : List Nat → Option Nat
  | [] => some 0
  | i :: rest => do
    let a ← stepTicks p i
    let b ← planTicks p rest
    return a + b

/-- Prove timing on the accepted plan with abstract stages. Normalizing the
overflow widths changes policy fields only and contributes no marker delay. -/
private theorem planned_marker {p indices stages} (plan : BiplexCoreFamily.Planned p indices stages) :
    ∀ lanes root ticks : Nat, planTicks p indices = some ticks →
      cascadeMarker (BiplexCoreFamily.normalizeEnvironment lanes
        (BiplexCoreFamily.zeroCoefficientEnvironment stages)) root = root + ticks := by
  induction plan with
  | nil =>
    intro lanes root ticks h
    have hz : 0 = ticks := Option.some.inj h
    subst ticks
    rfl
  | @cons i indices stage stages ready _ ih =>
    intro lanes root ticks h
    cases head : stepTicks p i with
    | none => simp [planTicks, head] at h
    | some a =>
      cases tail : planTicks p indices with
      | none => simp [planTicks, head, tail] at h
      | some b =>
        have total : a + b = ticks := by simpa [planTicks, head, tail] using h
        change cascadeMarker (BiplexCoreFamily.normalizeEnvironment (BiplexCoreFamily.overflowWidthAfter lanes stage)
          (BiplexCoreFamily.zeroCoefficientEnvironment stages))
          (stageMarker stage (FftStageNFamily.zeroCoefficients stage.butterfly.twiddle) root) = _
        rw [ih _ _ b tail, step_ticks_sound ready root a head, Nat.add_assoc, total]

private theorem marker_from_plan (c : Config) (p : BiplexCoreFamily.Parameters)
    (src : c.core.source = p) (ticks : Nat) (h : planTicks p (List.range p.fftSize.toNat) = some ticks) :
    coreMarker c (BiplexCoreFamily.zeroCoefficientEnvironment c.core.stages) 0 = ticks := by
  have plan := c.core.planning
  rw [src] at plan
  exact (planned_marker plan c.core.source.nInputs.toNat 0 ticks h).trans (Nat.zero_add ticks)

theorem fixed_frame_clock (storage : Bool) :
    coreMarker (fixedFrameConfig storage) usefulEnvironment 0 = 14 ∧
    frameClock (fixedFrameConfig storage) usefulEnvironment 0 0 0 = (if storage then 26 else 24) := by
  let p := BiplexCoreFamily.witnessParameters .two .fixed .growth true
  have a : stepTicks p 0 = some 5 := rfl
  have b : stepTicks p 1 = some 9 := rfl
  have total : planTicks p [0, 1] = some 14 := by simp [planTicks, a, b]
  have marker := marker_from_plan (fixedFrameConfig storage) p
    (BiplexCoreFamily.resolve_source _ _ BiplexCoreFamily.useful_config_is_resolved) 14 total
  refine ⟨marker, ?_⟩
  change coreMarker (fixedFrameConfig storage) usefulEnvironment 0 = 14 at marker
  simp only [frameClock, marker]
  cases storage <;> rfl

private theorem split_first_word (width bits : Nat) (ty : Ty) (hw : ty.w = width)
    (bounded : bits < 2 ^ width) :
    splitWord width 0 ⟨ty, bits⟩ = some ⟨{ w := width }, bits⟩ := by
  simp [splitWord, hw, Nat.mod_eq_of_lt bounded]

theorem fixed_public_frame_nonzero (storage : Bool) (T : Nat)
    (ht : frameClock (fixedFrameConfig storage) usefulEnvironment 0 0 0 ≤ T) :
    observe (execute (fixedFrameConfig storage) usefulEnvironment usefulInput T) 1
      (frameClock (fixedFrameConfig storage) usefulEnvironment 0 0 0) =
      some ⟨{ w := 10 }, 128⟩ ∧ 0 < fixedFirstBits % 1024 := by
  let c := fixedFrameConfig storage
  have service : RootService c.source usefulInput 0 T :=
    initial_root_service _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) T
  have sample := serviced_public_event c usefulEnvironment usefulInput (unscrambler_positive c)
    1 rfl T 0 0 0 (by change 0 < 1; decide) ⟨false, false, 0⟩ service ht
  have hport : 2 * 0 + parityOffset (Event.lane (s := 1) ⟨false, false, 0⟩) + 1 = 1 := rfl
  have hout : outputWidth c.source = 10 := by cases storage <;> rfl
  have htime : eventTime (s := 1) ⟨false, false, 0⟩ = 0 := rfl
  have marker : coreMarker c usefulEnvironment 0 = 14 := (fixed_frame_clock storage).1
  have first (x y : Nat → Nat) : sourceEventValue (unscramblerParameters c.source) 14 0 x y
      (routeEvent (s := 1) ⟨false, false, 0⟩) = x 15 := by
    cases storage <;> rfl
  dsimp only at sample
  rw [hport, hout, htime, marker, first] at sample
  have bits : coreData (BiplexCoreFamily.execute c.core usefulEnvironment
      (coreInput c.source usefulInput)) false 15 = fixedFirstBits := by
    change coreData (BiplexCoreFamily.execute BiplexCoreFamily.usefulConfig usefulEnvironment
      (coreInput usefulParameters usefulInput)) false 15 = _
    exact congrArg (fun history => coreData (BiplexCoreFamily.execute
      BiplexCoreFamily.usefulConfig usefulEnvironment history) false 15) useful_input_packing
  have width : (coreType c).w = 10 := useful_width_compatible
  refine ⟨?_, fixed_first_bits_nonzero⟩
  rw [sample, bits, fixed_first_bits_exact]
  exact split_first_word 10 128 _ width (by decide)

def alignedParameters : Parameters :=
  fromCore (BiplexCoreFamily.witnessParameters .three .custom .hardcodedOff false)

/-- The wrapper passes the three-entry normalized selector to the core.
The resolved stages agree with the accepted custom floating witness. -/
def alignedCore : BiplexCoreFamily.Config :=
  forwardedCore .three .custom .hardcodedOff false BiplexCoreFamily.customThreeConfig
    (BiplexCoreFamily.classConfig_is_resolved .three .custom .hardcodedOff false)

def alignedConfig (storage : Bool) : Config where
  source := { alignedParameters with storageBram := storage }
  core := alignedCore
  core_source := rfl
  streams_pos := by change (0 : Int) < 1; decide
  inputs_pos := by change (0 : Int) < 1; decide
  fft_pos := by change (0 : Int) < 3; decide
  input_pos := by change (0 : Int) < 7; decide
  bram_nonneg := by change (0 : Int) ≤ 1; decide
  output_pos := by change (0 : Int) < 7; decide
  child_fits := by change (1 : Int) ≤ 2147483647 ∧ (3 : Int) ≤ 9007199254740992; decide
  selectors_valid := rfl
  splitter_prefixes := rfl
  splitter_ports := rfl

theorem aligned_config_is_resolved (storage : Bool) :
    resolve (alignedConfig storage).source = .ready (alignedConfig storage) :=
  resolve_ready_of_core _ (core_ready_of_plan alignedCore)

def alignedInput (t : Nat) : Input :=
  { data := fun position => if position = 0 then 24*2^7 else 32*2^7
    sync := syncImpulse 0 t }

def alignedEnvironment : BiplexCoreFamily.Environment alignedCore.stages :=
  BiplexCoreFamily.zeroCoefficientEnvironment alignedCore.stages

theorem aligned_input_packing :
    coreInput alignedParameters alignedInput = BiplexCoreFamily.customThreeInput := by
  funext t
  rfl

theorem aligned_frame_clock (storage : Bool) :
    coreMarker (alignedConfig storage) alignedEnvironment 0 = 28 ∧
    frameClock (alignedConfig storage) alignedEnvironment 0 0 0 = (if storage then 43 else 41) := by
  let p := coreParameters alignedParameters
  have a : stepTicks p 0 = some 6 := rfl
  have b : stepTicks p 1 = some 9 := rfl
  have d : stepTicks p 2 = some 13 := rfl
  have total : planTicks p [0, 1, 2] = some 28 := by simp [planTicks, a, b, d]
  have marker := marker_from_plan (alignedConfig storage) p rfl 28 total
  refine ⟨marker, ?_⟩
  change coreMarker (alignedConfig storage) alignedEnvironment 0 = 28 at marker
  simp only [frameClock, marker]
  cases storage <;> rfl

theorem aligned_width_compatible (storage : Bool) : WidthCompatible (alignedConfig storage) := by
  change BiplexCoreFamily.lastDataWidth BiplexCoreFamily.customThreeConfig.stages = 14
  have shape := BiplexCoreFamily.public_data_shape BiplexCoreFamily.customThreeConfig
    alignedEnvironment BiplexCoreFamily.customThreeInput 29 ⟨14, 5120⟩
  have present := congrArg (fun row : BiplexCoreFamily.StageOutput => row.plus)
    BiplexCoreFamily.custom_three_execution_exact
  exact (shape.1 present).1.symm

/-- The zero-index event of the aligned frame selects the finite four
from the accepted custom floating cascade, with the wrapper's unsigned type. -/
theorem aligned_public_frame_nonzero (storage : Bool) (T : Nat)
    (ht : frameClock (alignedConfig storage) alignedEnvironment 0 0 0 ≤ T) :
    observe (execute (alignedConfig storage) alignedEnvironment alignedInput T) 1
      (frameClock (alignedConfig storage) alignedEnvironment 0 0 0) =
      some ⟨{ w := 14 }, 5120⟩ := by
  let c := alignedConfig storage
  have service : RootService c.source alignedInput 0 T :=
    initial_root_service _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) T
  have sample := serviced_public_event c alignedEnvironment alignedInput (unscrambler_positive c)
    2 rfl T 0 0 0 (by change 0 < 1; decide) ⟨false, false, 0⟩ service ht
  have hport : 2 * 0 + parityOffset (Event.lane (s := 2) ⟨false, false, 0⟩) + 1 = 1 := rfl
  have hout : outputWidth c.source = 14 := by cases storage <;> rfl
  have htime : eventTime (s := 2) ⟨false, false, 0⟩ = 0 := rfl
  have marker : coreMarker c alignedEnvironment 0 = 28 := (aligned_frame_clock storage).1
  have first (x y : Nat → Nat) : sourceEventValue (unscramblerParameters c.source) 28 0 x y
      (routeEvent (s := 2) ⟨false, false, 0⟩) = x 29 := by
    cases storage <;> rfl
  dsimp only at sample
  rw [hport, hout, htime, marker, first] at sample
  have data : coreData (BiplexCoreFamily.execute c.core alignedEnvironment
      (coreInput c.source alignedInput)) false 29 = 5120 := by
    change BiplexCoreFamily.wordBits ((BiplexCoreFamily.execute alignedCore alignedEnvironment
      (coreInput alignedParameters alignedInput)).values 29).plus = _
    let read := fun tr : BiplexCoreFamily.Trace => BiplexCoreFamily.wordBits (tr.values 29).plus
    have packed := congrArg (fun history => BiplexCoreFamily.execute alignedCore alignedEnvironment history)
      aligned_input_packing
    have shared := execute_forwarded .three .custom .hardcodedOff false BiplexCoreFamily.customThreeConfig
      (BiplexCoreFamily.classConfig_is_resolved .three .custom .hardcodedOff false)
      alignedEnvironment BiplexCoreFamily.customThreeInput
    exact (congrArg read (packed.trans shared)).trans
      (congrArg (fun row : BiplexCoreFamily.StageOutput => BiplexCoreFamily.wordBits row.plus)
        BiplexCoreFamily.custom_three_execution_exact)
  have width : (coreType c).w = 14 := aligned_width_compatible storage
  rw [sample, data]
  exact split_first_word 14 5120 _ width (by decide)

/-- Every completed frame of the same nonzero two-stage history, including both aligned halves. -/
theorem fixed_public_frames (storage : Bool) (T frame : Nat)
    (ht : frameClock (fixedFrameConfig storage) usefulEnvironment 0 frame 3 ≤ T) :
    PublicFrame (fixedFrameConfig storage) usefulEnvironment usefulInput 1 T 0 frame :=
  serviced_public_frame (fixedFrameConfig storage) usefulEnvironment usefulInput useful_width_compatible 1 rfl T 0 frame
    (initial_root_service _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) T) ht

/-- Every completed eight-clock frame of the finite custom-float input history. -/
theorem aligned_public_frames (storage : Bool) (T frame : Nat)
    (ht : frameClock (alignedConfig storage) alignedEnvironment 0 frame 7 ≤ T) :
    PublicFrame (alignedConfig storage) alignedEnvironment alignedInput 2 T 0 frame :=
  serviced_public_frame _ _ _ (aligned_width_compatible storage) 2 rfl T 0 frame
    (initial_root_service _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) T) ht

end Casper.Blocks.FftBiplexFamily
