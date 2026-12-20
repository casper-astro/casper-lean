import CasperLean.Blocks.FftStageNFamilyConfig

/-!
Resolved integral-mask generator for `casper_library_ffts/biplex_core`, SID13,
at `6989d899ee09873333fdad1b6c182869bcfa027f` (xzackli/mlib_devel).

Source order includes format checks before cache reuse, retained multiplier
validation before line deletion, and numeric BRAM thresholds. The pure
resolver models a cache miss. The drawing plan also records hits and
independent child state. Evaluation of arbitrary MATLAB expressions and
physical realization of the child primitives remain external boundaries.

-/

namespace Casper.Blocks.BiplexCoreFamily

structure Parameters where
  nInputs : Int := 1
  fftSize : Int := 3
  inputBitWidth : Int := 18
  binPtIn : Int := 17
  coeffBitWidth : Int := 18
  floating : Bool := false
  floatSelection : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  async : Bool := false
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 1
  addPipeLatency : Int := 0
  multPipeLatency : Int := 0
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Saturate"
  delaysBitLimit : Int := 8
  coeffsBitLimit : Int := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  maxFanout : Int := 4
  multSpec : List Int := [2, 2]
  bitgrowth : Bool := true
  maxBits : Int := 20
  hardcodeShifts : Bool := false
  shiftSchedule : List Int := [1, 1, 1]
  dsp48Adders : Bool := false
  deriving DecidableEq

/-- Numeric resolved-mask adapter; literal string fallback values are not
claimed equal to evaluated checkbox/radio-button values. -/
def initializerDefaults : Parameters := {}

def libraryDefaults : Parameters :=
  { nInputs := 0, binPtIn := -1, floatSelection := 2 }

def publicMaskParameters : List String :=
  ["n_inputs", "FFTSize", "input_bit_width", "bin_pt_in", "coeff_bit_width",
   "floating_point", "float_type", "exp_width", "frac_width", "async",
   "add_latency", "mult_latency", "bram_latency", "conv_latency",
   "add_pipe_latency", "mult_pipe_latency", "quantization", "overflow",
   "delays_bit_limit", "coeffs_bit_limit", "coeff_sharing", "coeff_decimation",
   "max_fanout", "mult_spec", "bitgrowth", "max_bits", "hardcode_shifts",
   "shift_schedule", "dsp48_adders"]

def maskQuantizationOptions : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: Even Values)"]

def maskOverflowOptions : List String := ["Wrap", "Saturate", "Error"]

def effectiveBinPt (p : Parameters) : Int :=
  if p.floating then 0 else if p.binPtIn = -1 then p.inputBitWidth - 1 else p.binPtIn

def exponentWidth (p : Parameters) : Int := if p.floatSelection = 2 then p.expWidth else 8

def fractionWidth (p : Parameters) : Int := if p.floatSelection = 2 then p.fracWidth else 24

def inputWidth (p : Parameters) : Int :=
  if p.floating then exponentWidth p + fractionWidth p else p.inputBitWidth

/-- Internal stage indices are zero based; source names and FFTStage are one based. -/
def stageNumber (index : Nat) : Int := (index : Int) + 1

def stageGap (p : Parameters) (index : Nat) : Int :=
  p.fftSize - stageNumber index

def stageWidth (p : Parameters) (index : Nat) : Int :=
  if p.floating then inputWidth p
  else if p.bitgrowth then min p.maxBits (p.inputBitWidth + (index : Int)) else p.inputBitWidth

def stageGrowth (p : Parameters) (index : Nat) : Bool :=
  !p.floating && p.bitgrowth && decide (stageWidth p index + 1 ≤ p.maxBits)

structure Multiplier where
  useHdl : Bool
  useEmbedded : Bool
  deriving DecidableEq

def defaultMultiplier : Multiplier := ⟨true, false⟩

def multiplierValue (value : Int) : Multiplier :=
  if value = 0 then ⟨false, false⟩
  else if value = 1 then ⟨false, true⟩
  else defaultMultiplier

/-- The helper truncates before inspecting values and broadcasts a singleton. -/
def normalizeMultiplierSpec (count : Nat) (spec : List Int) : List Int :=
  match spec with
  | [value] => List.replicate count value
  | values => values.take count ++ List.replicate (count - values.length) 2

/-- Construct one row only after the normalized codes have been validated. -/
def multiplierChoices (values : List Int) : List Multiplier := values.map multiplierValue

def multiplierStopIndex : List Int → Option Nat
  | [] => none
  | value :: rest =>
      if value < 0 ∨ 2 < value then some 0
      else (multiplierStopIndex rest).map Nat.succ

def multipliers (p : Parameters) : List Multiplier :=
  multiplierChoices (normalizeMultiplierSpec p.fftSize.toNat p.multSpec)

def multiplierAt (p : Parameters) (index : Nat) : Multiplier :=
  (multipliers p).getD index defaultMultiplier

/-- The numeric test uses a strictly shorter latency than the stage depth.
Only in-range indices are passed by resolveStages. -/
def delayChoice (p : Parameters) (index : Nat) : Bool :=
  decide (1 ≤ p.bramLatency ∧ p.delaysBitLimit < stageGap p index ∧
    p.bramLatency < (2 ^ (stageGap p index).toNat : Nat))

/-- A disabled hardcode option does not inspect the schedule. -/
def shiftChoice (p : Parameters) (index : Nat) : Option Bool :=
  if p.hardcodeShifts then
    (p.shiftSchedule[index]?).map (fun value => decide (value = 1))
  else some false

/-- All operational arguments supplied at biplex_core_init.m:211--242. -/
def stageParameters (p : Parameters) (index : Nat) (bram downshift : Bool) :
    Casper.Blocks.FftStageNFamily.Parameters :=
  { nInputs := p.nInputs, fftSize := p.fftSize, fftStage := stageNumber index,
    inputBitWidth := stageWidth p index, binPtIn := effectiveBinPt p,
    coeffBitWidth := p.coeffBitWidth, floating := p.floating,
    floatSelection := if p.floatSelection = 2 then 2 else 1,
    expWidth := exponentWidth p, fracWidth := fractionWidth p,
    bitgrowth := stageGrowth p index, downshift := downshift, async := p.async,
    addLatency := p.addLatency, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    addPipeLatency := p.addPipeLatency, multPipeLatency := p.multPipeLatency,
    quantization := p.quantization, overflow := p.overflow,
    delaysBram := bram, coeffsBitLimit := p.coeffsBitLimit,
    coeffSharing := p.coeffSharing, coeffDecimation := p.coeffDecimation,
    maxFanout := p.maxFanout, useHdl := (multiplierAt p index).useHdl,
    useEmbedded := (multiplierAt p index).useEmbedded,
    hardcodeShifts := p.hardcodeShifts, dsp48Adders := p.dsp48Adders }

inductive SourceFailure
  | invalidExponent
  | invalidFraction
  | maxBitsBelowInput
  | invalidMultiplier
  | shiftScheduleIndex (index length : Nat)
  deriving DecidableEq

/-- Format and cap failures precede same_state for nonempty masks. -/
def formatFailure (p : Parameters) : Option SourceFailure :=
  if p.floating then
    if exponentWidth p ≤ 0 then some .invalidExponent
    else if fractionWidth p ≤ 0 then some .invalidFraction else none
  else if p.bitgrowth && decide (p.maxBits < p.inputBitWidth) then
    some .maxBitsBelowInput
  else none

/-- A zero stage number denotes failure before the loop. Invalid retained
multiplier values report the first offending one-based index. -/
def validationFailure (p : Parameters) : Option (Nat × SourceFailure) :=
  match formatFailure p with
  | some failure => some (0, failure)
  | none =>
    (multiplierStopIndex (normalizeMultiplierSpec p.fftSize.toNat p.multSpec)).map
      fun index => (index + 1, .invalidMultiplier)

inductive OneResolution
  | sourceFailure (reason : SourceFailure)
  | childResult (result : Casper.Blocks.FftStageNFamily.Resolution)
  | ready (config : Casper.Blocks.FftStageNFamily.Config)

/-- Stage order is source order: BRAM expression, schedule access, then child
construction. Child model boundaries are retained as child outcomes, not
relabeled as explicit root MATLAB validations. -/
def resolveOne (p : Parameters) (index : Nat) : OneResolution :=
  let bram := delayChoice p index
  match shiftChoice p index with
  | none => .sourceFailure (.shiftScheduleIndex (index + 1) p.shiftSchedule.length)
  | some downshift =>
      match Casper.Blocks.FftStageNFamily.resolve (stageParameters p index bram downshift) with
      | .ready child => .ready child
      | other => .childResult other

inductive StageResolution
  | sourceFailure (stage : Nat) (reason : SourceFailure)
  | childResult (stage : Nat) (result : Casper.Blocks.FftStageNFamily.Resolution)
  | ready (configs : List Casper.Blocks.FftStageNFamily.Config)

def resolveStages (p : Parameters) : List Nat → StageResolution
  | [] => .ready []
  | index :: rest =>
      match resolveOne p index with
      | .sourceFailure reason => .sourceFailure (index + 1) reason
      | .childResult result => .childResult (index + 1) result
      | .ready child =>
          match resolveStages p rest with
          | .sourceFailure stage reason => .sourceFailure stage reason
          | .childResult stage result => .childResult stage result
          | .ready children => .ready (child :: children)

/-- Independent per-stage resolution relation: it does not call either planner. -/
def ReadyAt (p : Parameters) (index : Nat)
    (child : Casper.Blocks.FftStageNFamily.Config) : Prop :=
  ∃ bram downshift,
    delayChoice p index = bram ∧ shiftChoice p index = some downshift ∧
    Casper.Blocks.FftStageNFamily.resolve (stageParameters p index bram downshift) = .ready child

/-- Ordered independent list contract, including child multiplicity and index. -/
inductive Planned (p : Parameters) :
    List Nat → List Casper.Blocks.FftStageNFamily.Config → Prop
  | nil : Planned p [] []
  | cons {index indices child children} :
      ReadyAt p index child → Planned p indices children →
      Planned p (index :: indices) (child :: children)

structure Config where
  source : Parameters
  nonempty : ¬ (source.nInputs = 0 ∨ source.fftSize = 0)
  sizeLowerBound : 2 ≤ source.fftSize
  validated : validationFailure source = none
  stages : List Casper.Blocks.FftStageNFamily.Config
  planReady : resolveStages source (List.range source.fftSize.toNat) = .ready stages

inductive Resolution
  | empty
  | fftTooSmall (size : Int)
  | sourceFailure (stage : Nat) (reason : SourceFailure)
  | childResult (stage : Nat) (result : Casper.Blocks.FftStageNFamily.Resolution)
  | ready (config : Config)

def resolveNonempty (p : Parameters) (hn : ¬ (p.nInputs = 0 ∨ p.fftSize = 0))
    (hs : 2 ≤ p.fftSize) : Resolution :=
  match hv : validationFailure p with
  | some (stage, reason) => .sourceFailure stage reason
  | none =>
    match hp : resolveStages p (List.range p.fftSize.toNat) with
    | .sourceFailure stage reason => .sourceFailure stage reason
    | .childResult stage result => .childResult stage result
    | .ready children =>
        .ready
          { source := p
            nonempty := hn
            sizeLowerBound := hs
            validated := hv
            stages := children
            planReady := hp }

def resolve (p : Parameters) : Resolution :=
  if hz : p.nInputs = 0 ∨ p.fftSize = 0 then .empty
  else if hs : p.fftSize < 2 then .fftTooSmall p.fftSize
  else resolveNonempty p hz (by omega)

theorem resolveOne_ready_spec (p : Parameters) (index : Nat)
    (child : Casper.Blocks.FftStageNFamily.Config)
    (h : resolveOne p index = .ready child) : ReadyAt p index child := by
  cases hs : shiftChoice p index with
  | none => simp [resolveOne, hs] at h
  | some downshift =>
    cases hc : Casper.Blocks.FftStageNFamily.resolve
        (stageParameters p index (delayChoice p index) downshift) with
    | ready result =>
        have he : result = child := by simpa [resolveOne, hs, hc] using h
        subst child
        exact ⟨_, downshift, rfl, hs, hc⟩
    | _ => simp [resolveOne, hs, hc] at h

theorem resolveOne_ready_iff (p : Parameters) (index : Nat)
    (child : Casper.Blocks.FftStageNFamily.Config) :
    resolveOne p index = .ready child ↔ ReadyAt p index child := by
  constructor
  · exact resolveOne_ready_spec p index child
  · rintro ⟨bram, downshift, hd, hs, hc⟩
    simp [resolveOne, hd, hs, hc]

theorem resolveStages_ready_spec (p : Parameters) (indices : List Nat)
    (children : List Casper.Blocks.FftStageNFamily.Config)
    (h : resolveStages p indices = .ready children) : Planned p indices children := by
  induction indices generalizing children with
  | nil =>
      have he : children = [] := by simpa [resolveStages] using h.symm
      subst children
      exact .nil
  | cons index rest ih =>
      cases ho : resolveOne p index with
      | sourceFailure reason => simp [resolveStages, ho] at h
      | childResult result => simp [resolveStages, ho] at h
      | ready child =>
          cases hr : resolveStages p rest with
          | sourceFailure stage reason => simp [resolveStages, ho, hr] at h
          | childResult stage result => simp [resolveStages, ho, hr] at h
          | ready tail =>
              have he : child :: tail = children := by
                simpa [resolveStages, ho, hr] using h
              subst children
              exact .cons (resolveOne_ready_spec p index child ho) (ih tail hr)

theorem resolveStages_ready_of_spec (p : Parameters) {indices children}
    (h : Planned p indices children) : resolveStages p indices = .ready children := by
  induction h with
  | nil => rfl
  | cons hfirst hrest ih =>
      simp [resolveStages, (resolveOne_ready_iff _ _ _).mpr hfirst, ih]

theorem planner_iff_independent_contract (p : Parameters) (indices children) :
    resolveStages p indices = .ready children ↔ Planned p indices children :=
  ⟨resolveStages_ready_spec p indices children, resolveStages_ready_of_spec p⟩

theorem Planned.length_eq {p : Parameters} {indices children}
    (h : Planned p indices children) : children.length = indices.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Planned.member {p : Parameters} {indices children}
    (h : Planned p indices children) :
    ∀ child ∈ children, ∃ index, index ∈ indices ∧ ReadyAt p index child := by
  induction h with
  | nil => intro child hc; simp at hc
  | cons hfirst hrest ih =>
      intro child hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨_, by simp, hfirst⟩
      · obtain ⟨index, hi, hr⟩ := ih child hc
        exact ⟨index, by simp [hi], hr⟩

theorem ReadyAt.source_mapping {p : Parameters} {index : Nat}
    {child : Casper.Blocks.FftStageNFamily.Config} (h : ReadyAt p index child) :
    child.source.nInputs = p.nInputs ∧ child.source.async = p.async ∧
    child.source.fftSize = p.fftSize ∧ child.source.fftStage = stageNumber index ∧
    child.source.inputBitWidth = stageWidth p index ∧
    child.source.binPtIn = effectiveBinPt p := by
  obtain ⟨bram, downshift, _, _, hr⟩ := h
  rw [Casper.Blocks.FftStageNFamily.resolve_source _ child hr]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Config.planning (c : Config) :
    Planned c.source (List.range c.source.fftSize.toNat) c.stages :=
  resolveStages_ready_spec _ _ _ c.planReady

theorem Config.stage_count (c : Config) : c.stages.length = c.source.fftSize.toNat := by
  simpa using c.planning.length_eq

theorem Config.stage_source (c : Config) (stage : Casper.Blocks.FftStageNFamily.Config)
    (h : stage ∈ c.stages) :
    ∃ index, index < c.source.fftSize.toNat ∧ ReadyAt c.source index stage := by
  obtain ⟨index, hi, hr⟩ := c.planning.member stage h
  exact ⟨index, List.mem_range.mp hi, hr⟩

theorem Config.stage_async (c : Config) (stage : Casper.Blocks.FftStageNFamily.Config)
    (h : stage ∈ c.stages) : stage.source.async = c.source.async := by
  obtain ⟨_, _, hr⟩ := c.stage_source stage h
  exact hr.source_mapping.2.1

theorem Config.stage_lanes (c : Config) (stage : Casper.Blocks.FftStageNFamily.Config)
    (h : stage ∈ c.stages) : stage.lanes = c.source.nInputs.toNat := by
  obtain ⟨_, _, hr⟩ := c.stage_source stage h
  simp only [Casper.Blocks.FftStageNFamily.Config.lanes, hr.source_mapping.1]

theorem Config.stage_binary_point (c : Config) (stage : Casper.Blocks.FftStageNFamily.Config)
    (h : stage ∈ c.stages) : stage.source.binPtIn = effectiveBinPt c.source := by
  obtain ⟨_, _, hr⟩ := c.stage_source stage h
  exact hr.source_mapping.2.2.2.2.2

theorem Config.stage_width (c : Config) (stage : Casper.Blocks.FftStageNFamily.Config)
    (h : stage ∈ c.stages) :
    ∃ index, index < c.source.fftSize.toNat ∧
      stage.source.fftStage = stageNumber index ∧
      stage.source.inputBitWidth = stageWidth c.source index := by
  obtain ⟨index, hi, hr⟩ := c.stage_source stage h
  exact ⟨index, hi, hr.source_mapping.2.2.2.1, hr.source_mapping.2.2.2.2.1⟩

theorem Config.at_least_two_stages (c : Config) : 2 ≤ c.stages.length := by
  rw [c.stage_count]
  have h := c.sizeLowerBound
  omega

theorem resolveNonempty_source (p : Parameters) (hn hs) (c : Config)
    (h : resolveNonempty p hn hs = .ready c) : c.source = p := by
  unfold resolveNonempty at h
  split at h
  · contradiction
  · split at h <;> cases h <;> rfl

theorem resolve_source (p : Parameters) (c : Config) (h : resolve p = .ready c) :
    c.source = p := by
  unfold resolve at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact resolveNonempty_source _ _ _ _ h

theorem configurations_exhaustive (p : Parameters) :
    resolve p = .empty ∨
    (∃ size, resolve p = .fftTooSmall size) ∨
    (∃ stage reason, resolve p = .sourceFailure stage reason) ∨
    (∃ stage result, resolve p = .childResult stage result) ∨
    ∃ c, resolve p = .ready c := by
  cases h : resolve p with
  | empty => exact .inl rfl
  | fftTooSmall size => exact .inr (.inl ⟨size, rfl⟩)
  | sourceFailure stage reason => exact .inr (.inr (.inl ⟨stage, reason, rfl⟩))
  | childResult stage result => exact .inr (.inr (.inr (.inl ⟨stage, result, rfl⟩)))
  | ready c => exact .inr (.inr (.inr (.inr ⟨c, rfl⟩)))

structure Port where
  number : Nat
  name : String
  deriving DecidableEq

def inputPorts (p : Parameters) : List Port :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else [⟨1, "sync"⟩, ⟨2, "shift"⟩, ⟨3, "pol1"⟩, ⟨4, "pol2"⟩] ++
    if p.async then [⟨5, "en"⟩] else []

def outputPorts (p : Parameters) : List Port :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else [⟨1, "sync_out"⟩, ⟨2, "out1"⟩, ⟨3, "out2"⟩, ⟨4, "of"⟩] ++
    if p.async then [⟨5, "dvalid"⟩] else []

def stageName (index : Nat) : String := "fft_stage_" ++ toString (index + 1)

def stagePort (index port : Nat) : String := stageName index ++ "/" ++ toString port

def firstStageWires (p : Parameters) : List (String × String) :=
  [("pol1/1", stagePort 0 1), ("pol2/1", stagePort 0 2),
   ("Constant/1", stagePort 0 3), ("sync/1", stagePort 0 4),
   ("shift/1", stagePort 0 5)] ++
    if p.async then [("en/1", stagePort 0 6)] else []

def betweenStageWires (p : Parameters) (index : Nat) : List (String × String) :=
  [(stagePort index 1, stagePort (index + 1) 1),
   (stagePort index 2, stagePort (index + 1) 2),
   (stagePort index 3, stagePort (index + 1) 3),
   (stagePort index 4, stagePort (index + 1) 4),
   ("shift/1", stagePort (index + 1) 5)] ++
    if p.async then [(stagePort index 5, stagePort (index + 1) 6)] else []

def lastStageWires (p : Parameters) : List (String × String) :=
  [(stagePort (p.fftSize.toNat - 1) 1, "out1/1"),
   (stagePort (p.fftSize.toNat - 1) 2, "out2/1"),
   (stagePort (p.fftSize.toNat - 1) 3, "of/1"),
   (stagePort (p.fftSize.toNat - 1) 4, "sync_out/1")] ++
    if p.async then [(stagePort (p.fftSize.toNat - 1) 5, "dvalid/1")] else []

def sourceWires (p : Parameters) : List (String × String) :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else firstStageWires p ++
    (List.range (p.fftSize.toNat - 1)).flatMap (betweenStageWires p) ++ lastStageWires p

def sourceNodes (p : Parameters) : List String :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else ["sync", "shift", "pol1", "pol2", "Constant", "out1", "out2", "of", "sync_out"] ++
    (List.range p.fftSize.toNat).map stageName ++
    if p.async then ["en", "dvalid"] else []

theorem public_mask_inventory_complete : publicMaskParameters.length = 29 := by decide

theorem library_default_is_empty : resolve libraryDefaults = .empty := by rfl

theorem resolve_empty_priority (p : Parameters) (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    resolve p = .empty := by simp [resolve, h]

theorem nonempty_small_size_rejected (p : Parameters)
    (hn : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) (hs : p.fftSize < 2) :
    resolve p = .fftTooSmall p.fftSize := by simp [resolve, hn, hs]

theorem zero_lanes_precedes_negative_size :
    resolve { initializerDefaults with nInputs := 0, fftSize := -3 } = .empty := by rfl

theorem zero_size_precedes_negative_lanes :
    resolve { initializerDefaults with nInputs := -3, fftSize := 0 } = .empty := by rfl

theorem one_stage_is_rejected :
    resolve { initializerDefaults with fftSize := 1 } = .fftTooSmall 1 := by rfl

theorem negative_size_is_rejected :
    resolve { initializerDefaults with fftSize := -1 } = .fftTooSmall (-1) := by rfl

theorem initializer_library_default_differences :
    initializerDefaults.nInputs = 1 ∧ libraryDefaults.nInputs = 0 ∧
    initializerDefaults.binPtIn = 17 ∧ libraryDefaults.binPtIn = -1 ∧
    initializerDefaults.floatSelection = 1 ∧ libraryDefaults.floatSelection = 2 := by decide

theorem source_binary_point_repair (p : Parameters) (hf : p.floating = false) :
    effectiveBinPt { p with binPtIn := -1 } = p.inputBitWidth - 1 := by
  simp [effectiveBinPt, hf]

theorem non_growth_width_constant (p : Parameters) (index : Nat) (hf : p.floating = false) :
    stageWidth { p with bitgrowth := false } index = p.inputBitWidth ∧
    stageGrowth { p with bitgrowth := false } index = false := by
  simp [stageWidth, stageGrowth, hf]

theorem growth_width_and_stop (p : Parameters) (index : Nat) (hf : p.floating = false) :
    stageWidth { p with bitgrowth := true } index =
      min p.maxBits (p.inputBitWidth + (index : Int)) ∧
    stageGrowth { p with bitgrowth := true } index =
      decide (min p.maxBits (p.inputBitWidth + (index : Int)) + 1 ≤ p.maxBits) := by
  simp [stageWidth, stageGrowth, hf]

theorem growth_cap_witness :
    stageWidth initializerDefaults 0 = 18 ∧ stageGrowth initializerDefaults 0 = true ∧
    stageWidth initializerDefaults 1 = 19 ∧ stageGrowth initializerDefaults 1 = true ∧
    stageWidth initializerDefaults 2 = 20 ∧ stageGrowth initializerDefaults 2 = false := by decide

theorem normalizeMultiplierSpec_length (count : Nat) (spec : List Int) :
    (normalizeMultiplierSpec count spec).length = count := by
  cases spec with
  | nil => simp [normalizeMultiplierSpec]
  | cons value rest =>
      cases rest with
      | nil => simp [normalizeMultiplierSpec]
      | cons next tail =>
          simp only [normalizeMultiplierSpec, List.length_append, List.length_take,
            List.length_replicate, List.length_cons]
          omega

theorem multiplierChoices_length (spec : List Int) :
    (multiplierChoices spec).length = spec.length := by
  simp [multiplierChoices]

theorem multipliers_have_exact_stage_count (p : Parameters) :
    (multipliers p).length = p.fftSize.toNat := by
  simp [multipliers, multiplierChoices_length, normalizeMultiplierSpec_length]

theorem multiplier_validation_iff (spec : List Int) :
    multiplierStopIndex spec = none ↔ ∀ value ∈ spec, value = 0 ∨ value = 1 ∨ value = 2 := by
  induction spec with
  | nil => simp [multiplierStopIndex]
  | cons value rest ih =>
      by_cases h : value < 0 ∨ 2 < value
      · simp [multiplierStopIndex, h]
        omega
      · have hv : value = 0 ∨ value = 1 ∨ value = 2 := by omega
        simp [multiplierStopIndex, h, hv, ih]

theorem first_invalid_multiplier (spec : List Int) (index : Nat)
    (h : multiplierStopIndex spec = some index) :
    (∃ v, spec[index]? = some v ∧ (v < 0 ∨ 2 < v)) ∧
      ∀ v ∈ spec.take index, v = 0 ∨ v = 1 ∨ v = 2 := by
  induction spec generalizing index with
  | nil => simp [multiplierStopIndex] at h
  | cons value rest ih =>
    by_cases bad : value < 0 ∨ 2 < value
    · simp [multiplierStopIndex, bad] at h
      subst index
      exact ⟨⟨value, rfl, bad⟩, by simp⟩
    · simp [multiplierStopIndex, bad] at h
      obtain ⟨i, hi, rfl⟩ := h
      have hv : value = 0 ∨ value = 1 ∨ value = 2 := by omega
      simpa [hv] using ih i hi

theorem Config.input_validation (c : Config) :
    formatFailure c.source = none ∧
    ∀ v ∈ normalizeMultiplierSpec c.source.fftSize.toNat c.source.multSpec,
      v = 0 ∨ v = 1 ∨ v = 2 := by
  have h := c.validated
  unfold validationFailure at h
  split at h
  · contradiction
  · exact ⟨by assumption, (multiplier_validation_iff _).mp (by simpa using h)⟩

theorem resolve_validation_failure (p : Parameters) (index : Nat) (reason : SourceFailure)
    (hn : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) (hs : 2 ≤ p.fftSize)
    (hv : validationFailure p = some (index, reason)) :
    resolve p = .sourceFailure index reason := by
  rw [resolve, dite_eq_right hn, dite_eq_right (Int.not_lt.mpr hs)]
  unfold resolveNonempty
  split
  · rename_i i r eqn
    rw [hv] at eqn
    cases eqn
    rfl
  · rename_i eqn
    rw [hv] at eqn
    contradiction

theorem multiplier_rejected_before_drawing (p : Parameters) (index : Nat)
    (hn : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) (hs : 2 ≤ p.fftSize)
    (hf : formatFailure p = none)
    (hi : multiplierStopIndex (normalizeMultiplierSpec p.fftSize.toNat p.multSpec) = some index) :
    resolve p = .sourceFailure (index + 1) .invalidMultiplier := by
  apply resolve_validation_failure p _ _ hn hs
  simp [validationFailure, hf, hi]

/-- For membership testing, all evaluated values outside the integral
domain can be represented by their rejection class. This adapter only
runs on a cache miss. It never supplies a selector key or a saved string. -/
inductive Selector
  | integral (value : Int)
  | fractional
  | nonfinite
  deriving DecidableEq

def Selector.code : Selector → Int
  | .integral value => value
  | .fractional | .nonfinite => -1

def normalizedSelectors (count : Nat) (values : List Selector) : List Selector :=
  match values with
  | [value] => List.replicate count value
  | spec => spec.take count ++ List.replicate (count - spec.length) (.integral 2)

theorem normalized_selectors_commute (count : Nat) (values : List Selector) :
    (normalizedSelectors count values).map Selector.code =
      normalizeMultiplierSpec count (values.map Selector.code) := by
  cases values with
  | nil => simp [normalizedSelectors, normalizeMultiplierSpec, Selector.code]
  | cons first rest =>
    cases rest with
    | nil => simp [normalizedSelectors, normalizeMultiplierSpec]
    | cons second tail =>
      simp [normalizedSelectors, normalizeMultiplierSpec, Selector.code, List.map_take]

theorem normalized_membership (count : Nat) (values : List Selector) :
    multiplierStopIndex (normalizeMultiplierSpec count (values.map Selector.code)) = none ↔
      ∀ v ∈ normalizedSelectors count values,
        v = .integral 0 ∨ v = .integral 1 ∨ v = .integral 2 := by
  rw [← normalized_selectors_commute, multiplier_validation_iff]
  simp only [List.forall_mem_map]
  apply forall_congr'
  intro value
  cases value <;> simp [Selector.code]

theorem retained_selector_rejection (p : Parameters) (values : List Selector)
    (hn : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) (hs : 2 ≤ p.fftSize)
    (hf : formatFailure p = none) (hm : p.multSpec = values.map Selector.code)
    (bad : ∃ v ∈ normalizedSelectors p.fftSize.toNat values,
      v ≠ .integral 0 ∧ v ≠ .integral 1 ∧ v ≠ .integral 2) :
    ∃ i, resolve p = .sourceFailure (i + 1) .invalidMultiplier := by
  cases hi : multiplierStopIndex (normalizeMultiplierSpec p.fftSize.toNat p.multSpec) with
  | some i => exact ⟨i, multiplier_rejected_before_drawing p i hn hs hf hi⟩
  | none =>
    rw [hm, normalized_membership] at hi
    obtain ⟨v, hv, h0, h1, h2⟩ := bad
    rcases hi v hv with h | h | h
    · exact (h0 h).elim
    · exact (h1 h).elim
    · exact (h2 h).elim

theorem fractional_and_nonfinite_examples :
    multiplierStopIndex (normalizeMultiplierSpec 3 ([.integral 0, .fractional].map Selector.code)) =
      some 1 ∧
    multiplierStopIndex (normalizeMultiplierSpec 3 ([.nonfinite].map Selector.code)) = some 0 ∧
    multiplierStopIndex (normalizeMultiplierSpec 2
      ([.integral 1, .integral 2, .fractional, .nonfinite].map Selector.code)) = none := by decide

theorem multiplier_normalization_examples :
    resolve { initializerDefaults with multSpec := [0, -1, 1] } =
      .sourceFailure 2 .invalidMultiplier ∧
    multiplierStopIndex [0, -1, 1] = some 1 ∧
    normalizeMultiplierSpec 2 [0, 1, -1] = [0, 1] ∧
    normalizeMultiplierSpec 3 [] = [2, 2, 2] ∧
    normalizeMultiplierSpec 3 [1] = [1, 1, 1] := by exact ⟨rfl, by decide⟩

theorem multiplier_row_layout (p : Parameters) :
    (multipliers p).length = p.fftSize.toNat ∧
    ∀ i v, (normalizeMultiplierSpec p.fftSize.toNat p.multSpec)[i]? = some v →
      multiplierAt p i = multiplierValue v := by
  refine ⟨multipliers_have_exact_stage_count p, ?_⟩
  intro i v hv
  simp [multiplierAt, multipliers, multiplierChoices, List.getD, List.getElem?_map, hv]

theorem floating_stage_width (p : Parameters) (index : Nat) (hf : p.floating = true) :
    stageWidth p index = (if p.floatSelection = 2 then p.expWidth + p.fracWidth else 32) ∧
    stageGrowth p index = false ∧ effectiveBinPt p = 0 := by
  by_cases hs : p.floatSelection = 2 <;>
    simp [stageWidth, stageGrowth, effectiveBinPt, inputWidth, exponentWidth, fractionWidth, hf, hs]

theorem fixed_cap_rejected (p : Parameters)
    (hn : ¬ (p.nInputs = 0 ∨ p.fftSize = 0)) (hs : 2 ≤ p.fftSize)
    (hf : p.floating = false) (hg : p.bitgrowth = true)
    (hw : p.maxBits < p.inputBitWidth) :
    resolve p = .sourceFailure 0 .maxBitsBelowInput := by
  apply resolve_validation_failure p _ _ hn hs
  simp [validationFailure, formatFailure, hf, hg, hw]

theorem Config.first_width (c : Config) :
    stageWidth c.source 0 = inputWidth c.source := by
  have h := c.input_validation.1
  cases hf : c.source.floating <;> cases hg : c.source.bitgrowth <;>
    simp [stageWidth, inputWidth, hf, hg, formatFailure] at h ⊢
  omega

theorem growth_step (p : Parameters) (i : Nat) :
    stageWidth p i + (if stageGrowth p i then 1 else 0) = stageWidth p (i+1) := by
  cases hf : p.floating <;> cases hg : p.bitgrowth <;>
    simp [stageGrowth, stageWidth, hf, hg]
  split <;> omega

theorem disabled_hardcode_does_not_access_schedule (p : Parameters) (index : Nat) :
    shiftChoice { p with hardcodeShifts := false, shiftSchedule := [] } index = some false := by
  simp [shiftChoice]

theorem schedule_values_are_exact_one :
    shiftChoice { initializerDefaults with hardcodeShifts := true, shiftSchedule := [-1, 0, 1, 2] } 0 = some false ∧
    shiftChoice { initializerDefaults with hardcodeShifts := true, shiftSchedule := [-1, 0, 1, 2] } 2 = some true ∧
    shiftChoice { initializerDefaults with hardcodeShifts := true, shiftSchedule := [-1, 0, 1, 2] } 3 = some false ∧
    shiftChoice { initializerDefaults with hardcodeShifts := true } 2 = some true ∧
    shiftChoice { initializerDefaults with hardcodeShifts := true } 3 = none := by decide

theorem numeric_bram_exact (p : Parameters) (index : Nat) :
    delayChoice p index = true ↔
      1 ≤ p.bramLatency ∧ stageGap p index > p.delaysBitLimit ∧
      p.bramLatency < (2 ^ (stageGap p index).toNat : Nat) := by simp [delayChoice]

theorem delay_short_circuit (p : Parameters) (index : Nat)
    (h : stageGap p index ≤ p.delaysBitLimit) : delayChoice p index = false := by
  simp [delayChoice, Int.not_lt.mpr h]

theorem bram_depth_strict (p : Parameters) (index : Nat)
    (h : (2 ^ (stageGap p index).toNat : Nat) ≤ p.bramLatency) :
    delayChoice p index = false := by
  simp only [delayChoice, decide_eq_false_iff_not]
  exact fun hd => (Int.not_lt.mpr h) hd.2.2

theorem bram_positive_read_latency (p : Parameters) (index : Nat)
    (h : p.bramLatency < 1) : delayChoice p index = false := by
  simp [delayChoice, Int.not_le.mpr h]

theorem numeric_bram_examples :
    delayChoice { initializerDefaults with fftSize := 3, delaysBitLimit := 0, bramLatency := 2 } 0 = true ∧
    delayChoice { initializerDefaults with fftSize := 3, delaysBitLimit := 0, bramLatency := 2 } 1 = false ∧
    delayChoice { initializerDefaults with fftSize := 3, delaysBitLimit := 0, bramLatency := 10 } 0 = false ∧
    delayChoice { initializerDefaults with fftSize := 5, delaysBitLimit := 0, bramLatency := 10 } 0 = true ∧
    delayChoice { initializerDefaults with fftSize := 5, delaysBitLimit := 0, bramLatency := 0 } 0 = false := by decide

theorem multidigit_schedule_access :
    resolveOne { initializerDefaults with
      fftSize := 3, delaysBitLimit := 0, bramLatency := 10,
      hardcodeShifts := true, shiftSchedule := [] } 0 =
      .sourceFailure (.shiftScheduleIndex 1 0) := by rfl

theorem schedule_failure_precedes_child_boundary :
    resolveOne { initializerDefaults with nInputs := -1, hardcodeShifts := true, shiftSchedule := [] } 0 =
      .sourceFailure (.shiftScheduleIndex 1 0) := by rfl

inductive SizeClass
  | two | three
  deriving DecidableEq

inductive NumericClass
  | fixed | single | custom
  deriving DecidableEq

inductive ShiftClass
  | growth | hardcodedOff | hardcodedOn | dynamic
  deriving DecidableEq

def sizeValue : SizeClass → Int
  | .two => 2
  | .three => 3

def witnessParameters (size : SizeClass) (number : NumericClass)
    (shift : ShiftClass) (async : Bool) : Parameters :=
  { nInputs := 1, fftSize := sizeValue size,
    inputBitWidth := match number with | .fixed => 3 | .single => 32 | .custom => 7,
    binPtIn := 0, coeffBitWidth := 3,
    floating := decide (number ≠ .fixed), floatSelection := if number = .custom then 2 else 1,
    expWidth := 3, fracWidth := 4, async := async,
    bramLatency := 1, quantization := "Truncate", overflow := "Wrap",
    bitgrowth := decide (shift = .growth), maxBits := 40,
    hardcodeShifts := decide (shift = .hardcodedOff ∨ shift = .hardcodedOn),
    shiftSchedule := List.replicate (sizeValue size).toNat
      (if shift = .hardcodedOn then 1 else 0) }

def resolvedWitnessConfig (p : Parameters) : Option Config :=
  match resolve p with
  | .ready c => some c
  | _ => none

theorem resolvedWitnessConfig_exists (p : Parameters)
    (h : (resolvedWitnessConfig p).isSome = true) : ∃ c, resolve p = .ready c := by
  unfold resolvedWitnessConfig at h
  cases hr : resolve p <;> simp_all

theorem initializer_defaults_resolve : ∃ c, resolve initializerDefaults = .ready c := by
  apply resolvedWitnessConfig_exists
  decide +kernel

theorem all_small_configuration_classes_resolve (size : SizeClass) (number : NumericClass)
    (shift : ShiftClass) (async : Bool) :
    ∃ c, resolve (witnessParameters size number shift async) = .ready c := by
  apply resolvedWitnessConfig_exists
  cases size <;> cases number <;> cases shift <;> cases async <;> decide +kernel

/-- The seven-stage example exercises both BRAM and distributed paths. -/
def bramWitnessParameters (async : Bool) : Parameters :=
  { witnessParameters .three .fixed .hardcodedOff async with
    fftSize := 7, delaysBitLimit := 0, bramLatency := 2,
    shiftSchedule := List.replicate 7 0 }

theorem bram_witness_selects_first_memory (async : Bool) :
    delayChoice (bramWitnessParameters async) 0 = true := by
  cases async <;> decide

theorem bram_configuration_class_resolves (async : Bool) :
    ∃ c, resolve (bramWitnessParameters async) = .ready c := by
  apply resolvedWitnessConfig_exists
  cases async <;> decide +kernel

def positiveSizeParameters (stages lanes width : Nat) (async : Bool) : Parameters :=
  { witnessParameters .two .fixed .dynamic async with
    nInputs := (lanes : Int), fftSize := (stages : Int),
    inputBitWidth := (width : Int), delaysBitLimit := (stages : Int) }

/-- Positive lane/width/stage geometry in the exact drawing domain, before invoking
the actual accepted arithmetic child resolver. This does not assume any child
output behavior or claim arbitrary malformed arithmetic fields are valid. -/
theorem positive_size_stage_domain (stages lanes width index : Nat) (async : Bool)
    (_hs : 2 ≤ stages) (hl : 0 < lanes) (hw : 0 < width) (hi : index < stages) :
    let p := positiveSizeParameters stages lanes width async
    Casper.Blocks.FftStageNFamily.ExactDrawing (stageParameters p index false false) →
    delayChoice p index = false ∧ shiftChoice p index = some false ∧
    Casper.Blocks.FftStageNFamily.Geometry (stageParameters p index false false) ∧
    Casper.Blocks.FftStageNFamily.MemoryLegal (stageParameters p index false false) := by
  intro p he
  constructor
  · apply delay_short_circuit
    simp only [stageGap, stageNumber, p, positiveSizeParameters]
    omega
  · constructor
    · simp [shiftChoice, p, positiveSizeParameters, witnessParameters]
    · constructor
      · refine ⟨?_, ?_, ?_, ?_, by change (0 : Int) ≤ 4; decide, ?_, he⟩
        · simpa [stageParameters, p, positiveSizeParameters] using hl
        · simpa [FftStageNFamily.effectiveWidth, stageParameters, p, positiveSizeParameters,
            witnessParameters, stageWidth] using hw
        · simp [stageParameters, stageNumber]; omega
        · simp [stageParameters, p, positiveSizeParameters, stageNumber]
          omega
        · simp [FftStageNFamily.validFormat, stageParameters, p, positiveSizeParameters, witnessParameters]
      · simp [Casper.Blocks.FftStageNFamily.MemoryLegal,
          Casper.Blocks.FftStageNFamily.effectiveBram, stageParameters]

/-- A useful concrete two-stage asynchronous instance; execution witnesses are
proved in the companion contract module from concrete accepted child semantics. -/
def usefulConfig : Config :=
  (resolvedWitnessConfig (witnessParameters .two .fixed .growth true)).get (by decide)

theorem useful_config_is_resolved :
    resolve (witnessParameters .two .fixed .growth true) = .ready usefulConfig := by rfl

theorem useful_config_has_two_stages : usefulConfig.stages.length = 2 := by
  rw [usefulConfig.stage_count,
    resolve_source _ usefulConfig useful_config_is_resolved]
  rfl

end Casper.Blocks.BiplexCoreFamily
