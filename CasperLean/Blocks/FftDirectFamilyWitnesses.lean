import CasperLean.Blocks.FftDirectFamilyHistory

/-!
Productive resolved networks and source-distinguishing cases. These witnesses
execute the concrete child resolver and interpreter; they assume no output law.
The explicit zero completions are fixture choices, not a global startup rule.
-/
namespace Casper.FftDirectFamily

inductive WitnessMode
  | keep | half | dynamic | grow | customFloat | singleFloat | saturate | roundedHalf
  deriving DecidableEq

def witnessParameters (mode : WitnessMode) (asynchronous twoStreams : Bool) : Parameters :=
  { nStreams := if twoStreams then 2 else 1
    fftSize := 1, mapTail := false
    inputBitWidth := 3, binPtIn := 0, coeffBitWidth := 3
    quantization := if mode == .roundedHalf then "Round  (unbiased: +/- Inf)" else "Truncate"
    overflow := if mode == .saturate then "Saturate" else "Wrap"
    async := asynchronous
    bitgrowth := mode == .grow
    hardcodeShifts := mode != .dynamic
    shiftSchedule := [if mode == .half || mode == .roundedHalf then 1 else 0]
    floating := mode == .customFloat || mode == .singleFloat
    floatSelection := if mode == .customFloat then 2 else 1
    expWidth := if mode == .customFloat then 3 else 8
    fracWidth := if mode == .customFloat then 4 else 24 }

def resolvedChild? (parameters : ButterflyDirectFamily.Parameters) :
    Option ButterflyDirectFamily.Config :=
  match ButterflyDirectFamily.resolve parameters with
  | .ready config => some config
  | _ => none

theorem resolved_child_get (parameters : ButterflyDirectFamily.Parameters)
    (present : (resolvedChild? parameters).isSome = true) :
    ButterflyDirectFamily.resolve parameters =
      .ready ((resolvedChild? parameters).get present) := by
  revert present
  unfold resolvedChild?
  cases outcome : ButterflyDirectFamily.resolve parameters <;>
    simp

theorem witness_requests_ready (mode : WitnessMode) (asynchronous twoStreams : Bool) :
    ReadyForChildren (witnessParameters mode asynchronous twoStreams) := by
  unfold ReadyForChildren
  cases mode <;> cases asynchronous <;> cases twoStreams <;> decide

theorem witness_children_resolve (mode : WitnessMode) (asynchronous twoStreams : Bool) :
    ∃ config, ButterflyDirectFamily.resolve
      (stageParameters (witnessParameters mode asynchronous twoStreams) 0 0) = .ready config := by
  cases mode <;> cases asynchronous <;> cases twoStreams <;> exact ⟨_, rfl⟩

def witnessChild (mode : WitnessMode) (asynchronous twoStreams : Bool) :
    ButterflyDirectFamily.Config :=
  (resolvedChild? (stageParameters (witnessParameters mode asynchronous twoStreams) 0 0)).get
    (by cases mode <;> cases asynchronous <;> cases twoStreams <;> decide)

def witnessNetwork (mode : WitnessMode) (asynchronous twoStreams : Bool) : Network :=
  { source := witnessParameters mode asynchronous twoStreams
    sourceReady := witness_requests_ready mode asynchronous twoStreams
    aliasFree := all_ports_injective _
    child := fun _ _ => witnessChild mode asynchronous twoStreams
    childReady := by
      intro stage group hs hg
      have hstage : stage = 0 := by simpa [stageCount, witnessParameters] using hs
      subst stage
      have hgroup : group = 0 := by simpa using hg
      subst group
      cases mode <;> cases asynchronous <;> cases twoStreams <;> rfl }

def zeroCoefficientData : CoeffGenFamily.ResolvedData :=
  { staticWords := fun config =>
      (⟨0, CoeffGenFamily.modulus_positive _⟩,
       ⟨0, CoeffGenFamily.modulus_positive _⟩)
    explicitWords := fun _ _ => (⟨0, CoeffGenFamily.modulus_positive _⟩, ⟨0, CoeffGenFamily.modulus_positive _⟩)
    tableValues := fun _ => ⟨0, 0, false⟩
    rotation := fun _ => ⟨0, 0⟩
    referenceValues := fun _ _ => ⟨0, ⟨0, 0⟩⟩ }

def coefficientWitness (twiddle : ButterflyDirectFamily.TwiddleConfig) :
    ButterflyDirectFamily.TwiddleEnvironment twiddle :=
  match twiddle with
  | .passThrough => ()
  | .coeffZero _ => ()
  | .coeffOne _ => ()
  | .quarterTurn _ => ()
  | .stageTwo _ => ()
  | .general _ => zeroCoefficientData

def witnessEnvironment (network : Network) : Environment network :=
  { coefficients := fun stage group => coefficientWitness (network.child stage group).twiddle
    dataCompletion := fun _ _ _ _ => 0
    controlCompletion := fun _ _ _ _ => false }

def constantInputs (bits : Nat) (enabled : Bool := true) : Nat → Input :=
  fun _ => { data := fun _ _ => bits, sync := true, enable := enabled }

def fixedWitness : Network := witnessNetwork .keep true false
def growingWitness : Network := witnessNetwork .grow true false
def dynamicWitness : Network := witnessNetwork .dynamic true false
def customFloatWitness : Network := witnessNetwork .customFloat true false
def singleFloatWitness : Network := witnessNetwork .singleFloat true false
def twoStreamWitness : Network := witnessNetwork .keep true true
def saturatedWitness : Network := witnessNetwork .saturate true false
def halfWitness : Network := witnessNetwork .half true false
def roundedHalfWitness : Network := witnessNetwork .roundedHalf true false

theorem witness_downstream_total (mode : WitnessMode) (asynchronous twoStreams : Bool) :
    TotalDownstream (witnessChild mode asynchronous twoStreams) := by
  cases mode <;> cases asynchronous <;> cases twoStreams <;> decide

theorem witness_network_total (mode : WitnessMode) (asynchronous twoStreams : Bool) :
    TotalNetwork (witnessNetwork mode asynchronous twoStreams) := by
  cases mode <;> cases asynchronous <;> cases twoStreams <;> decide

/-- Every clock of every legal input history produces an actual numerical word
in each exhibited fixed or floating arithmetic class. -/
theorem witness_every_frame_delivered (mode : WitnessMode) (asynchronous twoStreams : Bool)
    (env : Environment (witnessNetwork mode asynchronous twoStreams))
    (input : Nat → Input) (stream bin event : Nat)
    (hs : stream < streamCount (witnessParameters mode asynchronous twoStreams))
    (hb : bin < laneCount (witnessParameters mode asynchronous twoStreams)) :
    ∃ word,
      (execute (witnessNetwork mode asynchronous twoStreams) env input
        (event + finalPathLatency (witnessNetwork mode asynchronous twoStreams) env bin)).data
        stream bin = some word ∧
      finalFrameOrigin (witnessNetwork mode asynchronous twoStreams) env input bin
        (event + finalPathLatency (witnessNetwork mode asynchronous twoStreams) env bin) =
        some event :=
  one_stage_numeric_delivery (witnessNetwork mode asynchronous twoStreams) env input
    rfl rfl (witness_downstream_total mode asynchronous twoStreams) stream bin event hs hb

theorem fixed_nonzero_execution :
    (execute fixedWitness (witnessEnvironment fixedWitness) (constantInputs 1) 7).data 0 0 =
      some ⟨6, 2⟩ ∧
    (execute fixedWitness (witnessEnvironment fixedWitness) (constantInputs 1) 7).data 0 1 =
      some ⟨6, 0⟩ ∧
    (execute fixedWitness (witnessEnvironment fixedWitness) (constantInputs 1) 7).sync =
      some true ∧
    (execute fixedWitness (witnessEnvironment fixedWitness) (constantInputs 1) 7).valid =
      some (some true) := by decide

theorem disabled_enable_preserves_clocked_arithmetic :
    (execute fixedWitness (witnessEnvironment fixedWitness) (constantInputs 1 false) 7).data 0 0 =
      some ⟨6, 2⟩ ∧
    (execute fixedWitness (witnessEnvironment fixedWitness) (constantInputs 1 false) 7).valid =
      some (some false) := by decide

theorem wrap_and_saturation_are_distinct :
    (execute fixedWitness (witnessEnvironment fixedWitness) (constantInputs 3) 20).data 0 0 =
      some ⟨6, 6⟩ ∧
    (execute saturatedWitness (witnessEnvironment saturatedWitness) (constantInputs 3) 20).data 0 0 =
      some ⟨6, 3⟩ := by decide

def asymmetricInputs : Nat → Input :=
  fun _ => { data := fun _ lane => if lane == 0 then 1 else 0, sync := true, enable := true }

theorem truncation_and_rounding_are_distinct :
    (execute halfWitness (witnessEnvironment halfWitness) asymmetricInputs 20).data 0 0 =
      some ⟨6, 0⟩ ∧
    (execute roundedHalfWitness (witnessEnvironment roundedHalfWitness) asymmetricInputs 20).data 0 0 =
      some ⟨6, 1⟩ := by decide

theorem growing_source_slice_preserves_low_bits :
    (stageTrace growingWitness (witnessEnvironment growingWitness) (constantInputs 1) 0 0 7).plus =
      some ⟨8, 2⟩ ∧
    (execute growingWitness (witnessEnvironment growingWitness) (constantInputs 1) 7).data 0 0 =
      some ⟨8, 2⟩ := by decide

def shiftedConstantInputs : Nat → Input :=
  fun _ => { data := fun _ _ => 1, sync := true, enable := true, shift := 1 }

theorem dynamic_shift_changes_result :
    (execute dynamicWitness (witnessEnvironment dynamicWitness) (constantInputs 1) 8).data 0 0 =
      some ⟨6, 2⟩ ∧
    (execute dynamicWitness (witnessEnvironment dynamicWitness) shiftedConstantInputs 8).data 0 0 =
      some ⟨6, 1⟩ := by decide

def distinctStreams : Nat → Input :=
  fun _ => { data := fun stream _ => stream + 1, sync := true, enable := true }

theorem distinct_streams_remain_distinct :
    (execute twoStreamWitness (witnessEnvironment twoStreamWitness) distinctStreams 7).data 0 0 =
      some ⟨6, 2⟩ ∧
    (execute twoStreamWitness (witnessEnvironment twoStreamWitness) distinctStreams 7).data 1 0 =
      some ⟨6, 4⟩ := by decide

theorem custom_float_nonzero_execution :
    (execute customFloatWitness (witnessEnvironment customFloatWitness) (constantInputs 24) 20).data 0 0 =
      some ⟨14, 32⟩ ∧
    (execute customFloatWitness (witnessEnvironment customFloatWitness) (constantInputs 24) 20).data 0 1 =
      some ⟨14, 0⟩ := by decide +kernel

theorem single_float_productive_execution :
    (execute singleFloatWitness (witnessEnvironment singleFloatWitness) (constantInputs 0) 20).data 0 0 =
      some ⟨64, 0⟩ ∧
    (execute singleFloatWitness (witnessEnvironment singleFloatWitness) (constantInputs 0) 20).valid =
      some (some true) := by decide

def ordinaryWitnessParameters : Parameters :=
  { fftSize := 2, mapTail := false, largerFftSize := 4, startStage := 3,
    nStreams := 1, inputBitWidth := 3, binPtIn := 0, coeffBitWidth := 3,
    quantization := "Truncate", overflow := "Wrap", shiftSchedule := [0, 0], async := true }

def ordinaryWitnessChild (stage group : Nat) : ButterflyDirectFamily.Config :=
  if stage = 0 then
    (resolvedChild? (stageParameters ordinaryWitnessParameters 0 0)).get (by decide +kernel)
  else if group = 0 then
    (resolvedChild? (stageParameters ordinaryWitnessParameters 1 0)).get (by decide +kernel)
  else (resolvedChild? (stageParameters ordinaryWitnessParameters 1 1)).get (by decide +kernel)

def ordinaryWitness : Network :=
  { source := ordinaryWitnessParameters
    sourceReady := by unfold ReadyForChildren; decide
    aliasFree := all_ports_injective _
    child := ordinaryWitnessChild
    childReady := by
      intro stage group hs hg
      have hs' : stage < 2 := hs
      have hstage : stage = 0 ∨ stage = 1 := by omega
      rcases hstage with hstage | hstage
      · subst stage
        have hgroup : group = 0 := by simpa using hg
        subst group
        exact resolved_child_get _ (by decide +kernel)
      · subst stage
        have hgroup : group = 0 ∨ group = 1 := by
          have hg' : group < 2 := hg
          omega
        rcases hgroup with hgroup | hgroup <;> subst group <;>
          exact resolved_child_get _ (by decide +kernel) }

theorem two_stage_ordinary_has_three_resolved_children :
    ButterflyDirectFamily.resolve (stageParameters ordinaryWitnessParameters 0 0) =
      .ready (ordinaryWitness.child 0 0) ∧
    ButterflyDirectFamily.resolve (stageParameters ordinaryWitnessParameters 1 0) =
      .ready (ordinaryWitness.child 1 0) ∧
    ButterflyDirectFamily.resolve (stageParameters ordinaryWitnessParameters 1 1) =
      .ready (ordinaryWitness.child 1 1) := by
  exact ⟨resolved_child_get _ (by decide +kernel), resolved_child_get _ (by decide +kernel), resolved_child_get _ (by decide +kernel)⟩

theorem ordinary_network_total : TotalNetwork ordinaryWitness := by decide +kernel

def tailWitnessParameters : Parameters :=
  { fftSize := 2, mapTail := true, largerFftSize := 4, startStage := 3,
    nStreams := 1, inputBitWidth := 3, binPtIn := 0, coeffBitWidth := 3,
    quantization := "Truncate", overflow := "Wrap", shiftSchedule := [0, 0], async := true }

def tailWitnessChild (stage group : Nat) : ButterflyDirectFamily.Config :=
  if stage = 0 then
    (resolvedChild? (stageParameters tailWitnessParameters 0 0)).get (by decide +kernel)
  else if group = 0 then
    (resolvedChild? (stageParameters tailWitnessParameters 1 0)).get (by decide +kernel)
  else (resolvedChild? (stageParameters tailWitnessParameters 1 1)).get (by decide +kernel)

def tailWitness : Network :=
  { source := tailWitnessParameters
    sourceReady := by unfold ReadyForChildren; decide
    aliasFree := all_ports_injective _
    child := tailWitnessChild
    childReady := by
      intro stage group hs hg
      have hs' : stage < 2 := hs
      have hstage : stage = 0 ∨ stage = 1 := by omega
      rcases hstage with hstage | hstage
      · subst stage
        have hgroup : group = 0 := by simpa using hg
        subst group
        exact resolved_child_get _ _
      · subst stage
        have hgroup : group = 0 ∨ group = 1 := by
          have hg' : group < 2 := hg
          omega
        rcases hgroup with hgroup | hgroup <;> subst group <;>
          exact resolved_child_get _ _ }

theorem two_stage_tail_has_three_resolved_children :
    ButterflyDirectFamily.resolve (stageParameters tailWitnessParameters 0 0) =
      .ready (tailWitness.child 0 0) ∧
    ButterflyDirectFamily.resolve (stageParameters tailWitnessParameters 1 0) =
      .ready (tailWitness.child 1 0) ∧
    ButterflyDirectFamily.resolve (stageParameters tailWitnessParameters 1 1) =
      .ready (tailWitness.child 1 1) := by
  exact ⟨resolved_child_get _ _, resolved_child_get _ _, resolved_child_get _ _⟩

theorem tail_network_total : TotalNetwork tailWitness := by decide +kernel

/-- A resolved mapped tail is numerically productive on every input history,
with arbitrary resolved coefficients and original-frame identities. -/
theorem tail_every_frame_delivered (env : Environment tailWitness) (input : Nat → Input)
    (stream bin event : Nat) (hs : stream < streamCount tailWitness.source)
    (hb : bin < laneCount tailWitness.source) :
    ∃ word,
      (execute tailWitness env input
        (event + finalPathLatency tailWitness env bin)).data stream bin = some word ∧
      finalFrameOrigin tailWitness env input bin
        (event + finalPathLatency tailWitness env bin) = some event :=
  network_numeric_delivery tailWitness tail_network_total env input stream bin event hs hb

theorem two_stage_tail_productive_execution :
    (execute tailWitness (witnessEnvironment tailWitness) (constantInputs 0) 40).data 0 0 =
      some ⟨6, 0⟩ ∧
    (execute tailWitness (witnessEnvironment tailWitness) (constantInputs 0) 40).valid =
      some (some true) := by decide +kernel

/-- Isolated, nonconstant control events make a wrong sideband delay observable.
Data continues changing even on clocks with a deasserted enable. -/
def pulsedInputs : Nat → Input := fun clock =>
  { data := fun stream lane => clock + 2 * stream + lane
    sync := clock == 2
    enable := clock == 3
    shift := if clock == 5 then 1 else 0 }

theorem pulse_sync_transport (event : Nat) :
    (execute fixedWitness (witnessEnvironment fixedWitness) pulsedInputs
      (event + finalControlLatency fixedWitness (witnessEnvironment fixedWitness))).sync =
      some (event == 2) :=
  final_sync_delivery fixedWitness (witnessEnvironment fixedWitness) pulsedInputs event

theorem pulse_enable_transport (event : Nat) :
    (execute fixedWitness (witnessEnvironment fixedWitness) pulsedInputs
      (event + finalControlLatency fixedWitness (witnessEnvironment fixedWitness))).valid =
      some (some (event == 3)) := by
  exact final_valid_delivery fixedWitness (witnessEnvironment fixedWitness) pulsedInputs event

theorem pulses_are_distinct_events :
    (pulsedInputs 2).sync = true ∧ (pulsedInputs 2).enable = false ∧
    (pulsedInputs 3).sync = false ∧ (pulsedInputs 3).enable = true ∧
    (pulsedInputs 4).shift = 0 ∧ (pulsedInputs 5).shift = 1 := by decide

end Casper.FftDirectFamily
