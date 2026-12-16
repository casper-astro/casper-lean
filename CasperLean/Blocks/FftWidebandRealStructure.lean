import CasperLean.Blocks.FftWidebandRealConfig

/-! Independent field-level source request contracts and source-numbered routes.
The contracts below do not call the planner or child parameter builders. The
execution and history proofs live in the separate family model modules. -/
namespace Casper.FftWidebandReal

def CoreRequestContract (p : Parameters) (c : Blocks.BiplexCoreFamily.Parameters) : Prop :=
  c.nInputs = groupCount p ∧ c.fftSize = p.fftSize - p.nInputs ∧
  c.inputBitWidth = effectiveInputWidth p ∧ c.binPtIn = wrapperBinaryPoint p ∧
  c.coeffBitWidth = p.coeffBitWidth ∧ c.floating = p.floating ∧
  c.floatSelection = selectedFloatType p ∧ c.expWidth = selectedExpWidth p ∧
  c.fracWidth = selectedFracWidth p ∧ c.async = p.async ∧
  c.addLatency = p.addLatency ∧ c.multLatency = p.multLatency ∧
  c.bramLatency = p.bramLatency ∧ c.convLatency = p.convLatency ∧
  c.addPipeLatency = p.addPipeLatency ∧ c.multPipeLatency = p.multPipeLatency ∧
  c.quantization = p.quantization ∧ c.overflow = p.overflow ∧
  c.delaysBitLimit = p.delaysBitLimit ∧ c.coeffsBitLimit = p.coeffsBitLimit ∧
  c.coeffSharing = p.coeffSharing ∧ c.coeffDecimation = p.coeffDecimation ∧
  c.maxFanout = p.maxFanout ∧ c.multSpec = (biplexMultipliers p).map coreMultiplierCode ∧
  c.bitgrowth = effectiveGrowth p ∧ c.maxBits = p.maxBits ∧
  c.hardcodeShifts = p.hardcodeShifts ∧ c.shiftSchedule = (biplexShifts p).map coreShiftCode ∧
  c.dsp48Adders = p.dsp48Adders

def RealRequestContract (p : Parameters) (r : BiRealUnscr4x.RawConfig) : Prop :=
  r.nInputs = groupCount p ∧ r.fftSize = p.fftSize - p.nInputs ∧
  r.nBits = biplexWidth p ∧ r.binPt = wrapperBinaryPoint p ∧
  r.floatingPoint = (if p.floating then 1 else 0) ∧
  r.floatType = selectedFloatType p ∧ r.expWidth = selectedExpWidth p ∧
  r.fracWidth = selectedFracWidth p ∧ r.addLatency = p.addLatency ∧
  r.convLatency = p.convLatency ∧ r.bramLatency = p.bramLatency ∧
  r.bramMap = onOff (realBramMap p) ∧ r.bramDelays = onOff (realBramDelays p) ∧
  r.dsp48Adders = onOff p.dsp48Adders ∧ r.async = onOff p.async ∧
  r.cached = false ∧ r.maskMatches = true

def DirectRequestContract (p : Parameters) (d : FftDirectFamily.Parameters) : Prop :=
  d.nStreams = p.nStreams ∧ d.fftSize = p.nInputs ∧
  d.inputBitWidth = biplexWidth p ∧ d.binPtIn = effectiveBinaryPoint p ∧
  d.coeffBitWidth = p.coeffBitWidth ∧ d.mapTail = true ∧
  d.largerFftSize = p.fftSize ∧ d.startStage = p.fftSize - p.nInputs + 1 ∧
  d.async = p.async ∧ d.addLatency = p.addLatency ∧ d.multLatency = p.multLatency ∧
  d.bramLatency = p.bramLatency ∧ d.convLatency = p.convLatency ∧
  d.addPipeLatency = p.addPipeLatency ∧ d.multPipeLatency = p.multPipeLatency ∧
  d.quantization = p.quantization ∧ d.overflow = p.overflow ∧
  d.coeffsBitLimit = p.coeffsBitLimit ∧ d.coeffSharing = p.coeffSharing ∧
  d.coeffDecimation = p.coeffDecimation ∧ d.coeffGeneration = p.coeffGeneration ∧
  d.floating = p.floating ∧ d.floatSelection = selectedFloatType p ∧
  d.expWidth = selectedExpWidth p ∧ d.fracWidth = selectedFracWidth p ∧
  d.calBits = p.calBits ∧ d.rotationBits = p.rotationBits ∧ d.maxFanout = p.maxFanout ∧
  d.multSpec = directMultipliers p ∧ d.bitgrowth = effectiveGrowth p ∧ d.maxBits = p.maxBits ∧
  d.hardcodeShifts = p.hardcodeShifts ∧ d.shiftSchedule = directShifts p ∧
  d.dsp48Adders = p.dsp48Adders

def UnscramblerRequestContract (p : Parameters) (u : FftUnscrambler.Parameters) : Prop :=
  u.fftSize = p.fftSize - 1 ∧ u.logLanes = p.nInputs - 1 ∧ u.streams = p.nStreams ∧
  u.bits = finalWidth p ∧ u.floatingPoint = (if p.floating then 1 else 0) ∧
  u.floatType = selectedFloatType p ∧ u.exponentWidth = selectedExpWidth p ∧
  u.fractionWidth = selectedFracWidth p ∧ u.bramLatency = p.bramLatency ∧
  u.coeffsBitLimit = p.coeffsBitLimit ∧ u.async = p.async

structure SourcePlanContract (p : Parameters) (plan : Plan) : Prop where
  source : plan.source = p
  core : CoreRequestContract p plan.core
  real : RealRequestContract p plan.real
  direct : DirectRequestContract p plan.direct
  optionalUnscrambler : ∀ u, plan.outputUnscrambler = some u → UnscramblerRequestContract p u
  unscramblerPresence : plan.outputUnscrambler.isSome = effectiveUnscramble p
  inputPipeline : plan.inputDelay = p.inputLatency
  interstagePipeline : plan.betweenDelay = p.biplexDirectLatency
  overflowPipeline : plan.overflowDelay = 1

theorem core_request_contract (p : Parameters) : CoreRequestContract p (coreParameters p) := by
  simp [CoreRequestContract, coreParameters, biplexStages]

theorem real_request_contract (p : Parameters) : RealRequestContract p (realParameters p) := by
  simp [RealRequestContract, realParameters, biplexStages]

theorem direct_request_contract (p : Parameters) : DirectRequestContract p (directParameters p) := by
  simp [DirectRequestContract, directParameters, biplexStages]

theorem unscrambler_request_contract (p : Parameters) :
    UnscramblerRequestContract p (unscramblerParameters p) := by
  simp [UnscramblerRequestContract, unscramblerParameters]

/-- Every field written to every direct accepted child is accounted for. -/
theorem source_planner_contract (p : Parameters) : SourcePlanContract p (requestedPlan p) := by
  constructor
  · rfl
  · exact core_request_contract p
  · exact real_request_contract p
  · exact direct_request_contract p
  · intro u h
    cases hu : effectiveUnscramble p <;> simp [requestedPlan, hu] at h
    subst u
    exact unscrambler_request_contract p
  · cases hu : effectiveUnscramble p <;> simp [requestedPlan, hu]
  · rfl
  · rfl
  · rfl

theorem ready_build_request (p : Parameters) (h : ReadyForChildren p) :
    buildRequest (activeContext p) p = .planned (requestedPlan p) := by
  rcases h with ⟨hs, hp, hk, mult, hu, hf, hm, hh, hi, hb, hw, hbw⟩
  have hl : 0 < p.fftSize := by unfold biplexStages at hk; omega
  simp [buildRequest, activeContext, checkGeometry, afterGeometry, Int.ne_of_gt hl,
    Int.not_le.mpr hl, Int.not_le.mpr hs, Int.not_lt.mpr hp, Int.not_lt.mpr hk,
    mult, hu, hf, hm, hh, Int.not_lt.mpr hi, Int.not_lt.mpr hb,
    Int.not_le.mpr hw, Int.not_le.mpr hbw]

/-- Integer-model plan and field correspondence under the frontend domain. -/
theorem proposedPlanCorrect (p : Parameters) (h : ReadyForChildren p) :
    buildRequest (activeContext p) p = .planned (requestedPlan p) ∧
      SourcePlanContract p (requestedPlan p) :=
  ⟨ready_build_request p h, source_planner_contract p⟩

private theorem failed_guard (guard : Prop) [Decidable guard]
    (reason : SetupFailure) (rest : RequestOutcome) (plan : Plan) :
    (if guard then RequestOutcome.failed reason else rest) = .planned plan ↔
      ¬guard ∧ rest = .planned plan := by
  by_cases h : guard <;> simp [h]

private theorem geometryBoundary_guard (guard : Prop) [Decidable guard]
    (reason : GeometryBoundary) (rest : RequestOutcome) (plan : Plan) :
    (if guard then RequestOutcome.geometryBoundary reason else rest) = .planned plan ↔
      ¬guard ∧ rest = .planned plan := by
  by_cases h : guard <;> simp [h]

private theorem preserved_guard (guard : Prop) [Decidable guard]
    (reason : PreservedReason) (rest : RequestOutcome) (plan : Plan) :
    (if guard then RequestOutcome.preserved reason else rest) = .planned plan ↔
      ¬guard ∧ rest = .planned plan := by
  by_cases h : guard <;> simp [h]

/-- Conversely, the active planner cannot produce a plan outside its declared
signed domain. This is a classification theorem, not a child-output premise. -/
theorem planned_parameters_ready (p : Parameters) (plan : Plan)
    (planned : buildActiveRequest p = .planned plan) : ReadyForChildren p := by
  simp only [buildActiveRequest, checkGeometry, afterGeometry, failed_guard, geometryBoundary_guard] at planned
  simp at planned
  obtain ⟨_, low, streams, stages, lanes, hu, hf, hm, hh, hi, hb, hw, width, _⟩ := planned
  exact ⟨streams, low, stages, lanes, hu, hf, hm, hh, hi, hb, hw, width⟩

theorem active_plan_exact_domain (p : Parameters) :
    buildActiveRequest p = .planned (requestedPlan p) ↔ ReadyForChildren p := by
  constructor
  · exact planned_parameters_ready p (requestedPlan p)
  · intro ready
    have generated := ready_build_request p ready
    have nonzero : p.fftSize ≠ 0 := by
      have parallel := ready_parallel_exponent_positive p ready
      have biplex := ready_biplex_exponent_lower_bound p ready
      unfold biplexStages at biplex
      omega
    simpa [buildRequest, buildActiveRequest, activeContext, nonzero] using generated

/-- Every exact-integer result has its ordered model guard characterization. A successful
result additionally identifies the active domain and the generated field-by-field plan. -/
theorem complete_configuration_contract (context : InitializationContext) (p : Parameters)
    (result : RequestOutcome) :
    buildRequest context p = result ↔ SourceOutcome context p result ∧
      ∀ plan, result = .planned plan →
        ReadyForChildren p ∧ plan = requestedPlan p ∧ SourcePlanContract p plan := by
  constructor
  · intro built
    refine ⟨(configurations_exhaustive context p result).mp built, ?_⟩
    intro plan success
    have h := built.trans success
    have active : buildActiveRequest p = .planned plan := by
      simp only [buildRequest, checkGeometry, failed_guard, preserved_guard] at h
      simp at h
      obtain ⟨_, _, _, _, hf, hi, hs, hb, hl, hu, _, _, rest⟩ := h
      simp [buildActiveRequest, checkGeometry, Int.not_le.mpr hf, Int.not_lt.mpr hi,
        Int.not_le.mpr hs, hb, hl, hu, rest]
    have ready := planned_parameters_ready p plan active
    have same := RequestOutcome.planned.inj (active.symm.trans ((active_plan_exact_domain p).mpr ready))
    exact ⟨ready, same, by rw [same]; exact source_planner_contract p⟩
  · intro specified
    exact (configurations_exhaustive context p result).mpr specified.1

structure Port where
  number : Nat
  name : String
  deriving DecidableEq

def inputDataPortNumber (p : Parameters) (stream lane : Nat) : Nat :=
  stream * lanesPerStream p + lane + 3

def outputDataPortNumber (p : Parameters) (stream lane : Nat) : Nat :=
  stream * outputsPerStream p + lane + 2

def dataInputPorts (p : Parameters) : List Port :=
  (List.range (streamCount p)).flatMap fun s =>
    (List.range (lanesPerStream p)).map fun n =>
      ⟨inputDataPortNumber p s n, inputName p s n⟩

def dataOutputPorts (p : Parameters) : List Port :=
  (List.range (streamCount p)).flatMap fun s =>
    (List.range (outputsPerStream p)).map fun n =>
      ⟨outputDataPortNumber p s n, outputName p s n⟩

def inputPorts (p : Parameters) : List Port :=
  [⟨1, "sync"⟩, ⟨2, "shift"⟩] ++ dataInputPorts p ++
    if p.async then [⟨inputLaneCount p + 3, "en"⟩] else []

def outputPorts (p : Parameters) : List Port :=
  [⟨1, "sync_out"⟩] ++ dataOutputPorts p ++ [⟨outputLaneCount p + 2, "of"⟩] ++
    if p.async then [⟨outputLaneCount p + 3, "dvalid"⟩] else []

structure Endpoint where
  node : String
  port : Nat
  deriving DecidableEq

structure Wire where
  source : Endpoint
  target : Endpoint
  deriving DecidableEq

def wire (source : String) (sourcePort : Nat) (target : String) (targetPort : Nat) : Wire :=
  ⟨⟨source, sourcePort⟩, ⟨target, targetPort⟩⟩

def flatLane (p : Parameters) (stream lane : Nat) : Nat := stream * lanesPerStream p + lane

def inputDelayName (p : Parameters) (stream lane : Nat) : String :=
  "in_del_4x_pol" ++ toString (flatLane p stream lane)

def betweenDelayName (p : Parameters) (stream lane : Nat) : String :=
  "del_4x_pol" ++ toString (flatLane p stream lane)

def outputDelayName (p : Parameters) (stream lane : Nat) : String :=
  "del_direct" ++ toString (flatLane p stream lane + 1)

def inputLaneWires (p : Parameters) (stream lane : Nat) : List Wire :=
  [wire (inputName p stream lane) 1 (inputDelayName p stream lane) 1,
   wire (inputDelayName p stream lane) 1 "fft_biplex_real_4x" (flatLane p stream lane + 3),
   wire "fft_biplex_real_4x" (flatLane p stream lane + 2) (betweenDelayName p stream lane) 1,
   wire (betweenDelayName p stream lane) 1 "fft_direct" (flatLane p stream lane + 3)]

def retainedLaneWires (p : Parameters) (stream lane : Nat) : List Wire :=
  if effectiveUnscramble p then
    [wire "fft_direct" (flatLane p stream lane + 2) (outputDelayName p stream lane) 1,
     wire (outputDelayName p stream lane) 1 "fft_unscrambler"
       (stream * outputsPerStream p + lane + 2),
     wire "fft_unscrambler" (stream * outputsPerStream p + lane + 2)
       (outputName p stream lane) 1]
  else [wire "fft_direct" (flatLane p stream lane + 2) (outputName p stream lane) 1]

def discardedLaneWire (p : Parameters) (stream lane : Nat) : Wire :=
  wire "fft_direct" (flatLane p stream lane + outputsPerStream p + 2)
    ("t" ++ toString (stream * outputsPerStream p + lane)) 1

def syncWires (p : Parameters) : List Wire :=
  [wire "sync" 1 "in_del_sync_4x" 1,
   wire "in_del_sync_4x" 1 "fft_biplex_real_4x" 1,
   wire "fft_biplex_real_4x" 1 "del_sync_4x" 1,
   wire "del_sync_4x" 1 "fft_direct" 1] ++
  if effectiveUnscramble p then
    [wire "fft_direct" 1 "fft_direct_sync_delay" 1,
     wire "fft_direct_sync_delay" 1 "fft_unscrambler" 1,
     wire "fft_unscrambler" 1 "sync_out" 1]
  else [wire "fft_direct" 1 "sync_out" 1]

def shiftWires : List Wire :=
  [wire "shift" 1 "in_del_shift_4x" 1,
   wire "in_del_shift_4x" 1 "fft_biplex_real_4x" 2,
   wire "in_del_shift_4x" 1 "slice" 1, wire "slice" 1 "fft_direct" 2]

/-- Zero-based interval of group flags overlapping this stream. -/
def firstGroup (p : Parameters) (s : Nat) := s * lanesPerStream p / 4
def endGroup (p : Parameters) (s : Nat) := ((s + 1) * lanesPerStream p + 3) / 4
def groupSpan (p : Parameters) (s : Nat) := endGroup p s - firstGroup p s
def reductionName (s : Nat) := "biplex_of_stream" ++ toString s

def streamFlagWires (p : Parameters) (s : Nat) : List Wire :=
  if groupSpan p s = 1 then
    [wire "biplex_of_expand" (firstGroup p s + 1) "biplex_of_pack" (s + 1)]
  else
    (List.range (groupSpan p s)).map (fun k =>
      wire "biplex_of_expand" (firstGroup p s + k + 1) (reductionName s) (k + 1)) ++
    [wire (reductionName s) 1 "biplex_of_pack" (s + 1)]

def overflowWires (p : Parameters) : List Wire :=
  (if lanesPerStream p = 4 then
    [wire "fft_biplex_real_4x" (inputLaneCount p + 2) "of_or" 2]
   else
    [wire "fft_biplex_real_4x" (inputLaneCount p + 2) "biplex_of_expand" 1] ++
    (List.range (streamCount p)).flatMap (streamFlagWires p) ++
    [wire "biplex_of_pack" 1 "of_or" 2]) ++
  [wire "fft_direct" (inputLaneCount p + 2) "of_or" 1,
   wire "of_or" 1 "of" 1]

def asyncWires (p : Parameters) : List Wire :=
  if p.async then
    [wire "en" 1 "in_del_en_4x" 1,
     wire "in_del_en_4x" 1 "fft_biplex_real_4x" (inputLaneCount p + 3),
     wire "fft_biplex_real_4x" (inputLaneCount p + 3) "out_del_en_4x" 1,
     wire "out_del_en_4x" 1 "fft_direct" (inputLaneCount p + 3)] ++
    if effectiveUnscramble p then
      [wire "fft_direct" (inputLaneCount p + 3) "fft_direct_dvalid_delay" 1,
       wire "fft_direct_dvalid_delay" 1 "fft_unscrambler" (outputLaneCount p + 2),
       wire "fft_unscrambler" (outputLaneCount p + 2) "dvalid" 1]
    else [wire "fft_direct" (inputLaneCount p + 3) "dvalid" 1]
  else []

def generatedWires (p : Parameters) : List Wire :=
  syncWires p ++ shiftWires ++ overflowWires p ++ asyncWires p ++
    (List.range (streamCount p)).flatMap (fun s =>
      (List.range (lanesPerStream p)).flatMap (inputLaneWires p s)) ++
    (List.range (streamCount p)).flatMap (fun s =>
      (List.range (outputsPerStream p)).flatMap (retainedLaneWires p s)) ++
    (List.range (streamCount p)).flatMap (fun s =>
      (List.range (outputsPerStream p)).map (discardedLaneWire p s))

/-- The concurrent fft_biplex_real_4x is expanded privately from pinned source:
real samples 4g,4g+1 pack to even; 4g+2,4g+3 pack to odd, group g. -/
def packingWires (group : Nat) : List Wire :=
  [wire ("pol" ++ toString (4 * group) ++ "_in") 1
      ("ri_to_c" ++ toString (2 * group)) 1,
   wire ("pol" ++ toString (4 * group + 1) ++ "_in") 1
      ("ri_to_c" ++ toString (2 * group)) 2,
   wire ("ri_to_c" ++ toString (2 * group)) 1 "even_bussify" (group + 1),
   wire ("pol" ++ toString (4 * group + 2) ++ "_in") 1
      ("ri_to_c" ++ toString (2 * group + 1)) 1,
   wire ("pol" ++ toString (4 * group + 3) ++ "_in") 1
      ("ri_to_c" ++ toString (2 * group + 1)) 2,
   wire ("ri_to_c" ++ toString (2 * group + 1)) 1 "odd_bussify" (group + 1)]

def fourWayOutputWire (lane : Nat) : Wire :=
  wire ("pol" ++ toString (lane % 4) ++ "_debus") (lane / 4 + 1)
    ("pol" ++ toString lane ++ "_out") 1

def privateChildWires (p : Parameters) : List Wire :=
  [wire "sync" 1 "biplex_core" 1, wire "shift" 1 "biplex_core" 2,
   wire "even_bussify" 1 "biplex_core" 3, wire "odd_bussify" 1 "biplex_core" 4,
   wire "biplex_core" 1 "bi_real_unscr_4x" 1,
   wire "biplex_core" 2 "bi_real_unscr_4x" 2,
   wire "biplex_core" 3 "bi_real_unscr_4x" 3,
   wire "biplex_core" 4 "of" 1, wire "bi_real_unscr_4x" 1 "sync_out" 1] ++
  (List.range 4).map (fun r => wire "bi_real_unscr_4x" (r + 2)
    ("pol" ++ toString r ++ "_debus") 1) ++
  (if p.async then [wire "en" 1 "biplex_core" 5,
    wire "biplex_core" 5 "bi_real_unscr_4x" 4,
    wire "bi_real_unscr_4x" 6 "dvalid" 1] else []) ++
  (List.range (groupCount p)).flatMap packingWires ++
  (List.range (inputLaneCount p)).map fourWayOutputWire

/-- Inventory of generated children in stable category order. Each discarded
direct lane is terminated, even when the retained lanes use the bypass. -/
def generatedNodes (p : Parameters) : List String :=
  ["sync", "shift", "sync_out", "of", "in_del_sync_4x", "in_del_shift_4x",
   "fft_biplex_real_4x", "del_sync_4x", "fft_direct", "slice", "of_or"] ++
  (if effectiveUnscramble p then ["fft_direct_sync_delay", "fft_unscrambler"] else []) ++
  (if p.async then ["en", "dvalid", "in_del_en_4x", "out_del_en_4x"] ++
    (if effectiveUnscramble p then ["fft_direct_dvalid_delay"] else []) else []) ++
  (if lanesPerStream p = 4 then [] else
    ["biplex_of_expand", "biplex_of_pack"] ++
    (List.range (streamCount p)).flatMap (fun s =>
      if groupSpan p s = 1 then [] else [reductionName s])) ++
  (List.range (streamCount p)).flatMap (fun s =>
    (List.range (lanesPerStream p)).flatMap (fun n =>
      [inputName p s n, inputDelayName p s n, betweenDelayName p s n]) ++
    (List.range (outputsPerStream p)).flatMap (fun n =>
      [outputName p s n, "t" ++ toString (s * outputsPerStream p + n)] ++
      (if effectiveUnscramble p then [outputDelayName p s n] else [])))

def privateChildNodes (p : Parameters) : List String :=
  ["sync", "shift", "sync_out", "of", "even_bussify", "odd_bussify", "biplex_core",
   "bi_real_unscr_4x", "pol0_debus", "pol1_debus", "pol2_debus", "pol3_debus"] ++
  (if p.async then ["en", "dvalid"] else []) ++
  (List.range (groupCount p)).flatMap (fun g =>
    ["ri_to_c" ++ toString (2 * g), "ri_to_c" ++ toString (2 * g + 1)]) ++
  (List.range (inputLaneCount p)).flatMap (fun n =>
    ["pol" ++ toString n ++ "_in", "pol" ++ toString n ++ "_out"])

structure PrimitiveRequests where
  sliceMode : String
  sliceStart : Int
  sliceWidth : Int
  overflowOperation : String
  overflowInputs : Nat
  overflowLatency : Nat
  /-- Unset fields remain absent rather than a claimed pinned vendor default. -/
  overflowArithmetic : Option String
  deriving DecidableEq

def primitiveRequests (p : Parameters) : PrimitiveRequests :=
  ⟨"Lower Bit Location + Width", biplexStages p, p.nInputs, "OR", 2, 1, none⟩

theorem primitive_request_contract (p : Parameters) :
    (primitiveRequests p).sliceMode = "Lower Bit Location + Width" ∧
    (primitiveRequests p).sliceStart = p.fftSize - p.nInputs ∧
    (primitiveRequests p).sliceWidth = p.nInputs ∧
    (primitiveRequests p).overflowOperation = "OR" ∧
    (primitiveRequests p).overflowInputs = 2 ∧
    (primitiveRequests p).overflowLatency = 1 ∧
    (primitiveRequests p).overflowArithmetic = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runtime_shift_pipeline :
    wire "shift" 1 "in_del_shift_4x" 1 ∈ shiftWires ∧
    wire "in_del_shift_4x" 1 "fft_biplex_real_4x" 2 ∈ shiftWires ∧
    wire "in_del_shift_4x" 1 "slice" 1 ∈ shiftWires ∧
    wire "slice" 1 "fft_direct" 2 ∈ shiftWires := by simp [shiftWires]

theorem input_lane_route (p : Parameters) (stream lane : Nat) :
    wire (inputDelayName p stream lane) 1 "fft_biplex_real_4x"
      (flatLane p stream lane + 3) ∈ inputLaneWires p stream lane ∧
    wire (betweenDelayName p stream lane) 1 "fft_direct"
      (flatLane p stream lane + 3) ∈ inputLaneWires p stream lane := by
  simp [inputLaneWires]

theorem output_mode_partition (p : Parameters) (stream lane : Nat) :
    (effectiveUnscramble p = true ∧ (retainedLaneWires p stream lane).length = 3) ∨
    (effectiveUnscramble p = false ∧ (retainedLaneWires p stream lane).length = 1) := by
  cases h : effectiveUnscramble p <;> simp [retainedLaneWires, h]

theorem asynchronous_mode_partition (p : Parameters) :
    (p.async = false ∧ asyncWires p = []) ∨
    (p.async = true ∧ ((asyncWires p).length = 5 ∨ (asyncWires p).length = 7)) := by
  cases ha : p.async <;> cases hu : effectiveUnscramble p <;> simp [asyncWires, ha, hu]

theorem overflow_grouping_routes (p : Parameters) :
    (lanesPerStream p = 4 → wire "fft_biplex_real_4x" (inputLaneCount p + 2) "of_or" 2 ∈ overflowWires p) ∧
    (lanesPerStream p ≠ 4 →
      wire "fft_biplex_real_4x" (inputLaneCount p + 2) "biplex_of_expand" 1 ∈ overflowWires p ∧
      wire "biplex_of_pack" 1 "of_or" 2 ∈ overflowWires p) ∧
    wire "fft_direct" (inputLaneCount p + 2) "of_or" 1 ∈ overflowWires p ∧
    wire "of_or" 1 "of" 1 ∈ overflowWires p := by
  by_cases h : lanesPerStream p = 4 <;> simp [overflowWires, h]

theorem lane_group_roundtrip (lane : Nat) : 4 * (lane / 4) + lane % 4 = lane := by omega

theorem group_lane_injective (first second lane lane' : Nat) (h : lane < 4)
    (h' : lane' < 4) : 4 * first + lane = 4 * second + lane' ↔
      first = second ∧ lane = lane' := by omega

theorem four_way_output_route (group lane : Nat) (bound : lane < 4) :
    fourWayOutputWire (4 * group + lane) =
      wire ("pol" ++ toString lane ++ "_debus") (group + 1)
        ("pol" ++ toString (4 * group + lane) ++ "_out") 1 := by
  have hmod : (4 * group + lane) % 4 = lane := by omega
  have hdiv : (4 * group + lane) / 4 = group := by omega
  simp [fourWayOutputWire, hmod, hdiv]

theorem port_number_injective (width stream stream' lane lane' offset : Nat)
    (positive : 0 < width) (h : lane < width) (h' : lane' < width) :
    stream * width + lane + offset = stream' * width + lane' + offset ↔
      stream = stream' ∧ lane = lane' := by
  constructor
  · intro he
    have eqBase : stream * width + lane = stream' * width + lane' := by omega
    have divEq := congrArg (fun x => x / width) eqBase
    have modEq := congrArg (fun x => x % width) eqBase
    simp [Nat.add_div, Nat.add_mod, Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt h', Nat.div_eq_of_lt h, Nat.div_eq_of_lt h',
      Nat.mul_div_left, positive, Nat.not_le_of_gt h, Nat.not_le_of_gt h'] at divEq modEq
    exact ⟨divEq, modEq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The source always constructs a direct tail, including p=1; it never requests
another open-PR fft wrapper as a correctness dependency. -/
theorem direct_tail_geometry (p : Parameters) :
    (directParameters p).mapTail = true ∧
    (directParameters p).fftSize = p.nInputs ∧
    (directParameters p).largerFftSize = p.fftSize ∧
    (directParameters p).startStage = p.fftSize - p.nInputs + 1 :=
  ⟨rfl, rfl, rfl, rfl⟩


def encodeMultiplierChoice : FftDirectFamily.MultiplierChoice → Blocks.BiplexCoreFamily.Multiplier
  | .core => ⟨false, false⟩
  | .embedded => ⟨false, true⟩
  | .hdl => ⟨true, false⟩

theorem rational_multiplier_encoding_exact (codes : List Rat)
    (valid : FftDirectFamily.firstInvalidMultiplier codes = none) :
    FftDirectFamily.multiplierChoices codes = some (codes.map FftDirectFamily.multiplierChoice) ∧
    Blocks.BiplexCoreFamily.multiplierChoices (codes.map coreMultiplierCode) =
      (codes.map FftDirectFamily.multiplierChoice).map encodeMultiplierChoice := by
  refine ⟨by simp [FftDirectFamily.multiplierChoices, valid], ?_⟩
  simp only [Blocks.BiplexCoreFamily.multiplierChoices, List.map_map]
  apply List.map_congr_left
  intro x _
  by_cases h0 : x = 0
  · subst x; decide
  by_cases h1 : x = 1
  · subst x; decide
  by_cases h2 : x = 2
  · subst x; decide
  simp [Function.comp, coreMultiplierCode, FftDirectFamily.multiplierChoice, h0, h1, h2,
    Blocks.BiplexCoreFamily.multiplierValue, Blocks.BiplexCoreFamily.defaultMultiplier,
    encodeMultiplierChoice]

theorem normalize_multiplier_codes_length (count : Nat) (codes : List Rat) :
    (FftDirectFamily.normalizeMultiplierCodes count codes).length = count := by
  cases codes with
  | nil => simp [FftDirectFamily.normalizeMultiplierCodes]
  | cons code rest =>
    cases rest with
    | nil => simp [FftDirectFamily.normalizeMultiplierCodes]
    | cons next tail =>
      simp only [FftDirectFamily.normalizeMultiplierCodes, List.length_take,
        List.length_append, List.length_replicate, List.length_cons]
      omega

theorem normalized_multiplier_count (p : Parameters) :
    (normalizedMultipliers p).length = stageCount p :=
  normalize_multiplier_codes_length (stageCount p) p.multSpec

theorem source_stage_partition (p : Parameters) (h : ReadyForChildren p) :
    (biplexStages p).toNat + logLanes p = stageCount p := by
  have hp := ready_parallel_exponent_positive p h
  have hk := ready_biplex_exponent_lower_bound p h
  unfold biplexStages at hk ⊢
  unfold logLanes stageCount
  omega

theorem split_multiplier_counts (p : Parameters) (h : ReadyForChildren p) :
    (biplexMultipliers p).length = (biplexStages p).toNat ∧
    (directMultipliers p).length = logLanes p := by
  have sizes := source_stage_partition p h
  have lower : (biplexStages p).toNat ≤ stageCount p := by omega
  constructor
  · simp [biplexMultipliers, List.length_take, normalized_multiplier_count,
      Nat.min_eq_left lower]
  · simp [directMultipliers, List.length_take, List.length_drop,
      normalized_multiplier_count, show stageCount p - (biplexStages p).toNat = logLanes p by omega]

theorem parent_alias_free_names (p : Parameters)
    (streamA streamB laneA laneB : Nat)
    (hsa : streamA < streamCount p) (hsb : streamB < streamCount p)
    (hla : laneA < lanesPerStream p) (hlb : laneB < lanesPerStream p)
    (heq : inputName p streamA laneA = inputName p streamB laneB) :
    streamA = streamB ∧ laneA = laneB :=
  FftDirectFamily.alias_free_input_names (directParameters p) (all_names_unique p).1
    streamA streamB laneA laneB hsa hsb hla hlb heq

theorem output_alias_free_names (p : Parameters)
    (streamA streamB laneA laneB : Nat)
    (hsa : streamA < streamCount p) (hsb : streamB < streamCount p)
    (hla : laneA < outputsPerStream p) (hlb : laneB < outputsPerStream p)
    (heq : outputName p streamA laneA = outputName p streamB laneB) :
    streamA = streamB ∧ laneA = laneB := by
  have hw : FftDirectFamily.laneCount (outputPortParameters p) = outputsPerStream p := by
    simp [FftDirectFamily.laneCount, FftDirectFamily.stageCount, outputPortParameters,
      outputsPerStream, logLanes]
  exact FftDirectFamily.alias_free_output_names (outputPortParameters p) (all_names_unique p).2
    streamA streamB laneA laneB hsa hsb (by rwa [hw]) (by rwa [hw]) heq

theorem separated_port_example :
    let p := { initializerDefaults with nStreams := 12, nInputs := 4 }
    inputName p 1 10 = "in1_10" ∧ inputName p 11 0 = "in11_0" ∧
    outputName p 11 0 = "out110" := by decide +kernel

/-- The signed source modulo check accounts for every real input, including
the p=1/even-stream layout; the wrapper never drops a residual lane. -/
theorem input_lane_group_count (p : Parameters) (h : ReadyForChildren p) :
    inputLaneCount p = 4 * groupCount p := by
  have hs : (p.nStreams.toNat : Int) = p.nStreams :=
    Int.toNat_of_nonneg (by have := ready_streams_positive p h; omega)
  have hp : ¬ p.nInputs < 0 := by
    have := ready_parallel_exponent_positive p h
    omega
  have modulo := h.2.2.2.1
  simp [LaneMultiple, powerNumerator, powerDenominator,
    FftUnscrambler.powerNumerator, FftUnscrambler.powerDenominator, hp] at modulo
  have castModulo : ((inputLaneCount p % 4 : Nat) : Int) = 0 := by
    simpa [inputLaneCount, streamCount, lanesPerStream, logLanes,
      Int.natCast_emod, Int.natCast_mul, hs] using modulo
  have naturalModulo : inputLaneCount p % 4 = 0 := by omega
  have division := Nat.mod_add_div (inputLaneCount p) 4
  unfold groupCount
  omega

/-- Every generated direct input is connected to an actually generated 4x
bus-expand group, not merely to a total function outside the source drawing. -/
theorem input_group_index_bound (p : Parameters) (h : ReadyForChildren p)
    (stream lane : Nat) (hs : stream < streamCount p)
    (hl : lane < lanesPerStream p) :
    (stream * lanesPerStream p + lane) / 4 < groupCount p := by
  have nextStream : (stream + 1) * lanesPerStream p ≤
      streamCount p * lanesPerStream p :=
    Nat.mul_le_mul_right (lanesPerStream p) (by omega)
  have flatBound : stream * lanesPerStream p + lane < inputLaneCount p := by
    unfold inputLaneCount
    rw [Nat.add_mul] at nextStream
    simp only [Nat.one_mul] at nextStream
    omega
  have groups := input_lane_group_count p h
  omega

end Casper.FftWidebandReal
