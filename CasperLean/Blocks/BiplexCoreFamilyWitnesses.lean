import CasperLean.Blocks.BiplexCoreFamilyContract

/-!
Configuration coverage and productive numeric executions. The static mode and
BRAM admission checks inspect only resolved widths, primitive kinds, field
slices and overflow selectors. Those checks do not evaluate numeric arithmetic.

The resulting progress witnesses prove actual words on both public buses. The
model explicitly substitutes zeros at absent internal wires, so these theorems
do not identify those words with admitted root events. Root ancestry, valid
timing and concrete nonzero values are established by the separate staged
and service-tree witnesses below.
-/
namespace Casper.Blocks.BiplexCoreFamily

def primitiveArithmeticCheck : Casper.BusAddsubFamily.ArithmeticConfig → Bool
  | .fixed format => decide (format.overflow ≠ .flag)
  | .floating _ _ => true

theorem primitiveArithmeticCheck_sound (arithmetic : Casper.BusAddsubFamily.ArithmeticConfig)
    (h : primitiveArithmeticCheck arithmetic = true) :
    match arithmetic with
    | .fixed format => format.overflow ≠ .flag
    | .floating _ _ => True := by
  cases arithmetic with
  | fixed format => exact of_decide_eq_true h
  | floating _ _ => trivial

def noFlagArithmeticCheck (circuit : Casper.BusAddsubFamily.Circuit) : Bool :=
  circuit.lanes.all (fun lane => primitiveArithmeticCheck lane.arithmetic)

theorem noFlagArithmeticCheck_sound (circuit : Casper.BusAddsubFamily.Circuit)
    (h : noFlagArithmeticCheck circuit = true) :
    Casper.BusAddsubFamily.NoFlagArithmetic circuit := by
  intro lane member
  have checked := List.all_eq_true.mp h lane member
  cases mode : lane.arithmetic with
  | fixed format =>
      exact of_decide_eq_true (by simpa [primitiveArithmeticCheck, mode] using checked)
  | floating format subtract => trivial

def noErrorConversionCheck : Option Casper.BusConvertFamily.Configuration → Bool
  | none => true
  | some converter => converter.lanes.all (fun lane => decide (lane.overflow ≠ .error))

theorem noErrorConversionCheck_sound (converter : Option Casper.BusConvertFamily.Configuration)
    (h : noErrorConversionCheck converter = true) : NoErrorConversion converter := by
  cases converter with
  | none => trivial
  | some converter =>
      intro lane member
      exact of_decide_eq_true (List.all_eq_true.mp h lane member)

def arithmeticAdmissibleCheck (c : Casper.ButterflyDirectFamily.Config) : Bool :=
  noFlagArithmeticCheck (Casper.ButterflyDirectFamily.plusCircuit c) &&
    (noFlagArithmeticCheck (Casper.ButterflyDirectFamily.minusCircuit c) &&
      (noErrorConversionCheck c.norm0 &&
        (noErrorConversionCheck c.norm1 && noErrorConversionCheck c.converter)))

theorem arithmeticAdmissibleCheck_sound (c : Casper.ButterflyDirectFamily.Config)
    (h : arithmeticAdmissibleCheck c = true) : ArithmeticAdmissible c := by
  have split := Bool.and_eq_true_iff.mp h
  have tail1 := Bool.and_eq_true_iff.mp split.2
  have tail2 := Bool.and_eq_true_iff.mp tail1.2
  have tail3 := Bool.and_eq_true_iff.mp tail2.2
  exact ⟨noFlagArithmeticCheck_sound _ split.1,
    noFlagArithmeticCheck_sound _ tail1.1,
    noErrorConversionCheck_sound _ tail2.1,
    noErrorConversionCheck_sound _ tail3.1,
    noErrorConversionCheck_sound _ tail3.2⟩

def multiplierLaneAdmissibleCheck (format : Casper.BusMultFamily.LaneFormat) : Bool :=
  match format.mode with
  | .fixedScalar | .fixedComplex => decide (0 < format.widthOut ∧ format.overflow ≠ .flagError)
  | .floatingScalar | .floatingComplex => true

theorem multiplierLaneAdmissibleCheck_sound (format : Casper.BusMultFamily.LaneFormat)
    (h : multiplierLaneAdmissibleCheck format = true) : MultiplierLaneAdmissible format := by
  cases mode : format.mode with
  | fixedScalar =>
      have arithmetic : 0 < format.widthOut ∧ format.overflow ≠ .flagError :=
        of_decide_eq_true (by simpa [multiplierLaneAdmissibleCheck, mode] using h)
      simpa [MultiplierLaneAdmissible, mode] using arithmetic
  | fixedComplex =>
      have arithmetic : 0 < format.widthOut ∧ format.overflow ≠ .flagError :=
        of_decide_eq_true (by simpa [multiplierLaneAdmissibleCheck, mode] using h)
      simpa [MultiplierLaneAdmissible, mode] using arithmetic
  | floatingScalar => simp [MultiplierLaneAdmissible, mode]
  | floatingComplex => simp [MultiplierLaneAdmissible, mode]

def generalArithmeticAdmissibleCheck (c : Casper.TwiddleGeneralFamily.Config) : Bool :=
  (c.multiplier.lanes.all fun lane =>
    decide (lane.fieldA.offset + lane.fieldA.width ≤
        c.multiplier.replicationA * (2 * coefficientComponentWidth c.coefficient) ∧
      lane.fieldB.offset + lane.fieldB.width ≤ c.multiplier.replicationB * c.source.dataWidth) &&
    multiplierLaneAdmissibleCheck lane.format) &&
  noErrorConversionCheck c.converter

theorem generalArithmeticAdmissibleCheck_sound (c : Casper.TwiddleGeneralFamily.Config)
    (h : generalArithmeticAdmissibleCheck c = true) : GeneralArithmeticAdmissible c := by
  have split := Bool.and_eq_true_iff.mp h
  refine ⟨?_, noErrorConversionCheck_sound _ split.2⟩
  intro lane member
  have laneCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp split.1 lane member)
  have bounds := of_decide_eq_true laneCheck.1
  exact ⟨bounds.1, bounds.2, multiplierLaneAdmissibleCheck_sound _ laneCheck.2⟩

def twiddleAdmissibleCheck : Casper.ButterflyDirectFamily.TwiddleConfig → Bool
  | .general c => generalArithmeticAdmissibleCheck c
  | _ => true

theorem twiddleAdmissibleCheck_sound (twiddle : Casper.ButterflyDirectFamily.TwiddleConfig)
    (h : twiddleAdmissibleCheck twiddle = true) : TwiddleAdmissible twiddle := by
  cases twiddle with
  | passThrough => trivial
  | coeffZero _ => trivial
  | coeffOne _ => trivial
  | quarterTurn _ => trivial
  | stageTwo _ => trivial
  | general c => exact generalArithmeticAdmissibleCheck_sound c h

def stageAdmissibleCheck (stage : StageConfig) : Bool :=
  arithmeticAdmissibleCheck stage.butterfly && twiddleAdmissibleCheck stage.butterfly.twiddle

theorem stageAdmissibleCheck_sound (stage : StageConfig)
    (h : stageAdmissibleCheck stage = true) :
    ArithmeticAdmissible stage.butterfly ∧ TwiddleAdmissible stage.butterfly.twiddle := by
  have split := Bool.and_eq_true_iff.mp h
  exact ⟨arithmeticAdmissibleCheck_sound _ split.1,
    twiddleAdmissibleCheck_sound _ split.2⟩

def allStagesAdmissibleCheck (stages : List StageConfig) : Bool :=
  stages.all stageAdmissibleCheck

theorem allStagesAdmissibleCheck_sound (stages : List StageConfig)
    (h : allStagesAdmissibleCheck stages = true) :
    ∀ stage ∈ stages,
      ArithmeticAdmissible stage.butterfly ∧ TwiddleAdmissible stage.butterfly.twiddle := by
  intro stage member
  exact stageAdmissibleCheck_sound stage (List.all_eq_true.mp h stage member)

theorem endpointAdmissible_of_all_stages (stages : List StageConfig) :
    stages ≠ [] →
    (∀ stage ∈ stages,
      ArithmeticAdmissible stage.butterfly ∧ TwiddleAdmissible stage.butterfly.twiddle) →
    EndpointAdmissible stages := by
  induction stages with
  | nil => intro nonempty _; exact False.elim (nonempty rfl)
  | cons stage rest ih =>
      intro _ total
      cases rest with
      | nil => exact total stage (by simp)
      | cons next remaining =>
          apply ih (by simp)
          intro member hmember
          exact total member (List.mem_cons_of_mem stage hmember)

theorem checkedConfig_endpoint_admissible (c : Config)
    (h : allStagesAdmissibleCheck c.stages = true) : EndpointAdmissible c.stages := by
  apply endpointAdmissible_of_all_stages c.stages
  · intro empty
    have length := c.at_least_two_stages
    simp [empty] at length
  · exact allStagesAdmissibleCheck_sound c.stages h

theorem resolvedWitnessConfig_get_is_resolved (p : Parameters)
    (h : (resolvedWitnessConfig p).isSome = true) :
    resolve p = .ready ((resolvedWitnessConfig p).get h) := by
  obtain ⟨c, ready⟩ := resolvedWitnessConfig_exists p h
  simp [resolvedWitnessConfig, ready]

def classConfig (size : SizeClass) (number : NumericClass)
    (shift : ShiftClass) (async : Bool) : Config :=
  (resolvedWitnessConfig (witnessParameters size number shift async)).get (by
    obtain ⟨c, ready⟩ := all_small_configuration_classes_resolve size number shift async
    simp [resolvedWitnessConfig, ready])

theorem classConfig_is_resolved (size : SizeClass) (number : NumericClass)
    (shift : ShiftClass) (async : Bool) :
    resolve (witnessParameters size number shift async) = .ready (classConfig size number shift async) :=
  resolvedWitnessConfig_get_is_resolved _ _

theorem classConfig_source (size : SizeClass) (number : NumericClass)
    (shift : ShiftClass) (async : Bool) :
    (classConfig size number shift async).source = witnessParameters size number shift async :=
  resolve_source _ _ (classConfig_is_resolved size number shift async)

def bramConfig (async : Bool) : Config :=
  (resolvedWitnessConfig (bramWitnessParameters async)).get (by
    obtain ⟨c, ready⟩ := bram_configuration_class_resolves async
    simp [resolvedWitnessConfig, ready])

theorem bramConfig_is_resolved (async : Bool) :
    resolve (bramWitnessParameters async) = .ready (bramConfig async) :=
  resolvedWitnessConfig_get_is_resolved _ _

theorem bramConfig_source (async : Bool) :
    (bramConfig async).source = bramWitnessParameters async :=
  resolve_source _ _ (bramConfig_is_resolved async)

/-- Every configured stage passes; this reduces metadata only, including the
coefficient component-width/slice checks of the three-stage general twiddle. -/
theorem all_small_configuration_stage_checks (size : SizeClass) (number : NumericClass)
    (shift : ShiftClass) (async : Bool) :
    allStagesAdmissibleCheck (classConfig size number shift async).stages = true := by
  cases size <;> cases number <;> cases shift <;> cases async <;> decide +kernel

theorem all_small_configuration_stage_numeric_admissibility (size : SizeClass)
    (number : NumericClass) (shift : ShiftClass) (async : Bool) :
    ∀ stage ∈ (classConfig size number shift async).stages,
      ArithmeticAdmissible stage.butterfly ∧ TwiddleAdmissible stage.butterfly.twiddle :=
  allStagesAdmissibleCheck_sound _ (all_small_configuration_stage_checks size number shift async)

theorem all_small_configuration_numeric_admissibility (size : SizeClass)
    (number : NumericClass) (shift : ShiftClass) (async : Bool) :
    EndpointAdmissible (classConfig size number shift async).stages :=
  checkedConfig_endpoint_admissible _ (all_small_configuration_stage_checks size number shift async)

/-- Both public numeric buses contain words after the final arithmetic latency,
for every input history and arbitrary resolved primitive/coefficient data.
This includes both float formats without evaluating float arithmetic here. -/
theorem all_small_configuration_numeric_progress (size : SizeClass) (number : NumericClass)
    (shift : ShiftClass) (async : Bool)
    (environment : Environment (classConfig size number shift async).stages)
    (input : Nat → Input) (event : Nat) :
    let c := classConfig size number shift async
    let normalized := normalizeEnvironment c.source.nInputs.toNat environment
    ((execute c environment input).values
      (event + finalArithmeticLatency normalized)).plus.isSome = true ∧
    ((execute c environment input).values
      (event + finalArithmeticLatency normalized)).minus.isSome = true :=
  public_numeric_progress _ environment
    (all_small_configuration_numeric_admissibility size number shift async) input event

/-- Seven stages include the literal root source predicate's depth64 BRAM
branch; all stages, including every general twiddle, pass static checks. -/
theorem bram_configuration_stage_checks (async : Bool) :
    allStagesAdmissibleCheck (bramConfig async).stages = true := by
  cases async <;> decide +kernel

theorem bram_configuration_stage_numeric_admissibility (async : Bool) :
    ∀ stage ∈ (bramConfig async).stages,
      ArithmeticAdmissible stage.butterfly ∧ TwiddleAdmissible stage.butterfly.twiddle :=
  allStagesAdmissibleCheck_sound _ (bram_configuration_stage_checks async)

theorem bram_configuration_numeric_admissibility (async : Bool) :
    EndpointAdmissible (bramConfig async).stages :=
  checkedConfig_endpoint_admissible _ (bram_configuration_stage_checks async)

theorem bram_configuration_numeric_progress (async : Bool)
    (environment : Environment (bramConfig async).stages) (input : Nat → Input) (event : Nat) :
    let c := bramConfig async
    let normalized := normalizeEnvironment c.source.nInputs.toNat environment
    ((execute c environment input).values
      (event + finalArithmeticLatency normalized)).plus.isSome = true ∧
    ((execute c environment input).values
      (event + finalArithmeticLatency normalized)).minus.isSome = true :=
  public_numeric_progress _ environment (bram_configuration_numeric_admissibility async) input event

/-- Finite observations are compatible for every prefix of the same unbounded
execution. This does not assert equality for different future input histories. -/
theorem run_prefix_consistency (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (short long : Nat) (bound : short ≤ long) :
    (run c environment input long).take short = run c environment input short := by
  simp only [run, Casper.BusMultFamily.take_map, List.take_range, Nat.min_eq_left bound]



theorem two_entries_from_length {α : Type} (entries : List α)
    (length : entries.length = 2) :
    entries = [entries[0]'(by omega), entries[1]'(by omega)] := by
  cases entries with
  | nil => simp at length
  | cons first remaining =>
      cases remaining with
      | nil => simp at length
      | cons second remaining =>
          cases remaining with
          | nil => rfl
          | cons third remaining =>
              simp only [List.length_cons] at length
              omega

def usefulFirstStage : StageConfig :=
  usefulConfig.stages[0]'(by rw [useful_config_has_two_stages]; decide)

def usefulSecondStage : StageConfig :=
  usefulConfig.stages[1]'(by rw [useful_config_has_two_stages]; decide)

theorem useful_stage_list : usefulConfig.stages = [usefulFirstStage, usefulSecondStage] := by
  simpa only [usefulFirstStage, usefulSecondStage] using
    two_entries_from_length usefulConfig.stages useful_config_has_two_stages

def usefulRootTrace : Trace := seedTrace usefulConfig.source usefulInput

def usefulFirstPolicy : StagePolicy :=
  { FftStageNFamily.conventionalPolicy usefulFirstStage with
    overflowInputWidth := usefulConfig.source.nInputs.toNat }

def usefulSecondPolicy : StagePolicy :=
  { FftStageNFamily.conventionalPolicy usefulSecondStage with
    overflowInputWidth := overflowWidthAfter usefulConfig.source.nInputs.toNat usefulFirstStage }

def usefulFirstCoefficients : StageCoefficients usefulFirstStage :=
  FftStageNFamily.zeroCoefficients usefulFirstStage.butterfly.twiddle

def usefulSecondCoefficients : StageCoefficients usefulSecondStage :=
  FftStageNFamily.zeroCoefficients usefulSecondStage.butterfly.twiddle

def usefulFirstInput : Nat → FftStageNFamily.Input :=
  connect usefulConfig.source.async (fun t => (usefulInput t).shift) usefulRootTrace.values

def usefulFirstTrace : Trace :=
  executeStage usefulFirstStage usefulFirstPolicy usefulFirstCoefficients
    usefulConfig.source.async (fun t => (usefulInput t).shift) usefulRootTrace

def usefulSecondInput : Nat → FftStageNFamily.Input :=
  connect usefulConfig.source.async (fun t => (usefulInput t).shift) usefulFirstTrace.values

theorem useful_two_stage_execution :
    execute usefulConfig (zeroCoefficientEnvironment usefulConfig.stages) usefulInput =
      executeStage usefulSecondStage usefulSecondPolicy usefulSecondCoefficients
        usefulConfig.source.async (fun t => (usefulInput t).shift) usefulFirstTrace := by
  unfold execute
  rw [useful_stage_list]
  rfl

/-- A short literal prefix, with all actual data and control ports. -/
def usefulFirstTable (t : Nat) : StageOutput :=
  { plus := some ⟨8, [0, 0, 0, 0, 0, 48, 32, 32, 64, 64, 32, 32, 64, 64, 32, 32].getD t 0⟩
    minus := some ⟨8, if t = 5 then 240 else 0⟩
    overflow := some ⟨1, 0⟩
    sync := some (decide (t = 5))
    valid := some (some (decide (3 ≤ t))) }

/-- Every row is checked against the accepted first-stage interpreter. -/
theorem useful_first_table_correct :
    ∀ t : Fin 16, usefulFirstTable t.val = usefulFirstTrace.values t.val := by
  decide +kernel

def usefulFirstCache (t : Nat) : StageOutput :=
  if t < 16 then usefulFirstTable t else usefulFirstTrace.values t

theorem useful_first_cache_eq : usefulFirstCache = usefulFirstTrace.values := by
  funext t
  by_cases h : t < 16
  · simpa [usefulFirstCache, h] using useful_first_table_correct ⟨t, h⟩
  · simp [usefulFirstCache, h]

def usefulCachedSecondInput : Nat → FftStageNFamily.Input :=
  connect usefulConfig.source.async (fun t => (usefulInput t).shift) usefulFirstCache

theorem useful_second_input_cached : usefulSecondInput = usefulCachedSecondInput := by
  unfold usefulSecondInput usefulCachedSecondInput
  rw [useful_first_cache_eq]

/-- The first original pair reaches frontend clock3 and leaves stage1 at5.
The second commutator reunites those plus/minus words at frontend clock7;
its five-clock twiddle and two-clock arithmetic tail deliver at14. -/
theorem useful_cached_execution :
    FftStageNFamily.execute usefulSecondStage usefulSecondPolicy usefulSecondCoefficients
      usefulCachedSecondInput 14 =
      { plus := some ⟨10, 97⟩
        minus := some ⟨10, 127⟩
        overflow := some ⟨1, 0⟩
        sync := some true
        valid := some (some true) } := by
  decide +kernel

theorem useful_execution_exact :
    (execute usefulConfig (zeroCoefficientEnvironment usefulConfig.stages) usefulInput).values 14 =
      { plus := some ⟨10, 97⟩
        minus := some ⟨10, 127⟩
        overflow := some ⟨1, 0⟩
        sync := some true
        valid := some (some true) } := by
  rw [useful_two_stage_execution]
  change FftStageNFamily.execute usefulSecondStage usefulSecondPolicy usefulSecondCoefficients
    usefulSecondInput 14 = _
  rw [useful_second_input_cached]
  exact useful_cached_execution

theorem useful_nonzero_execution :
    (((execute usefulConfig (zeroCoefficientEnvironment usefulConfig.stages)
      usefulInput).values 14).plus.map (fun word => decide (word.bits ≠ 0))).getD false = true := by
  rw [useful_execution_exact]
  decide

theorem useful_first_front_origins :
    ((FftStageNFamily.frontSpecification usefulFirstStage usefulFirstPolicy usefulFirstInput).a 3).origin =
      some ⟨0, false⟩ ∧
    ((FftStageNFamily.frontSpecification usefulFirstStage usefulFirstPolicy usefulFirstInput).b 3).origin =
      some ⟨0, true⟩ := by
  decide +kernel

theorem useful_second_front_origins :
    ((FftStageNFamily.frontSpecification usefulSecondStage usefulSecondPolicy usefulSecondInput).a 7).origin =
      some ⟨5, false⟩ ∧
    ((FftStageNFamily.frontSpecification usefulSecondStage usefulSecondPolicy usefulSecondInput).b 7).origin =
      some ⟨5, true⟩ := by
  simp only [useful_second_input_cached]
  decide +kernel

theorem useful_first_lineage (second : Bool) :
    usefulFirstTrace.lineage 5 second =
      .arithmetic 1 second 3 (.input 0 false) (.input 0 true) (.input 0 true) := by
  change stageLineage usefulFirstStage usefulFirstPolicy usefulFirstCoefficients
    usefulFirstInput usefulRootTrace 5 second = _
  have hd := stage_lineage_delivery usefulFirstStage usefulFirstPolicy usefulFirstCoefficients
    usefulFirstInput usefulRootTrace 3 second
  rw [useful_first_front_origins.1, useful_first_front_origins.2] at hd
  change stageLineage usefulFirstStage usefulFirstPolicy usefulFirstCoefficients
      usefulFirstInput usefulRootTrace 5 second =
    .arithmetic 1 second 3
      (resolveOrigin usefulRootTrace (some ⟨0, false⟩))
      (resolveOrigin usefulRootTrace (some ⟨0, true⟩))
      (resolveOrigin usefulRootTrace (some ⟨0, true⟩)) at hd
  simpa [resolveOrigin, selectedWord, usefulRootTrace, seedTrace, seedValues] using hd

theorem useful_first_origin_resolution (second : Bool) :
    resolveOrigin usefulFirstTrace (some ⟨5, second⟩) =
      .arithmetic 1 second 3 (.input 0 false) (.input 0 true) (.input 0 true) := by
  have hp : (selectedWord (usefulFirstTrace.values 5) second).isSome = true := by
    rw [← useful_first_table_correct ⟨5, by decide⟩]
    cases second <;> rfl
  simpa only [resolveOrigin, hp, ite_true] using useful_first_lineage second

/-- Both final buses carry arithmetic ancestry rooted in the two actual clock0
polarization inputs. No startup or absent-wire node occurs in this witness. -/
theorem useful_original_input_ancestry (second : Bool) :
    (execute usefulConfig (zeroCoefficientEnvironment usefulConfig.stages) usefulInput).lineage 14 second =
      .arithmetic 2 second 12
        (.arithmetic 1 false 3 (.input 0 false) (.input 0 true) (.input 0 true))
        (.arithmetic 1 true 3 (.input 0 false) (.input 0 true) (.input 0 true))
        (.arithmetic 1 true 3 (.input 0 false) (.input 0 true) (.input 0 true)) := by
  rw [useful_two_stage_execution]
  change stageLineage usefulSecondStage usefulSecondPolicy usefulSecondCoefficients
    usefulSecondInput usefulFirstTrace 14 second = _
  have hd := stage_lineage_delivery usefulSecondStage usefulSecondPolicy usefulSecondCoefficients
    usefulSecondInput usefulFirstTrace 7 second
  rw [useful_second_front_origins.1, useful_second_front_origins.2] at hd
  change stageLineage usefulSecondStage usefulSecondPolicy usefulSecondCoefficients
      usefulSecondInput usefulFirstTrace 14 second =
    .arithmetic 2 second 12
      (resolveOrigin usefulFirstTrace (some ⟨5, false⟩))
      (resolveOrigin usefulFirstTrace (some ⟨5, true⟩))
      (resolveOrigin usefulFirstTrace (some ⟨5, true⟩)) at hd
  simpa only [useful_first_origin_resolution] using hd




def Rooted : Lineage → Prop
  | .input _ _ => True
  | .startup => False
  | .absentWire _ _ => False
  | .arithmetic _ _ _ a bReal bImag => Rooted a ∧ Rooted bReal ∧ Rooted bImag

/-- The synchronous root has no enable port; the asynchronous root admits an
input sample exactly when the explicit source enable is true. -/
def RootAdmission (p : Parameters) (input : Nat → Input) (clock : Nat) : Prop :=
  p.async = false ∨ (input clock).enable = true

def AdmittedRooted (p : Parameters) (input : Nat → Input) : Lineage → Prop
  | .input clock _ => RootAdmission p input clock
  | .startup => False
  | .absentWire _ _ => False
  | .arithmetic _ _ _ a bReal bImag =>
      AdmittedRooted p input a ∧ AdmittedRooted p input bReal ∧ AdmittedRooted p input bImag

theorem admittedRooted_rooted (p : Parameters) (input : Nat → Input) (lineage : Lineage) :
    AdmittedRooted p input lineage → Rooted lineage := by
  induction lineage with
  | input _ _ => intro _; trivial
  | startup => intro impossible; exact impossible
  | absentWire _ _ => intro impossible; exact impossible
  | arithmetic _ _ _ a bReal bImag aRoot bRealRoot bImagRoot =>
      intro admitted
      exact ⟨aRoot admitted.1, bRealRoot admitted.2.1, bImagRoot admitted.2.2⟩

/-- A finite input-side service certificate for one actual cascade output.

The snoc step recursively supplies certificates for the two selected upstream
samples, then checks the actual final stage's enable/address/phase service.
Arithmetic and twiddle premises inspect only the resolved configuration. The
recursive certificates do not contain word-presence or output-lineage facts;
those are consequences of the production theorem below. -/
inductive ControlServiceTree (p : Parameters) (input : Nat → Input) :
    {stages : List StageConfig} → Environment stages → Nat → Bool → Prop
  | root (clock : Nat) (second : Bool) (admission : RootAdmission p input clock) :
      ControlServiceTree p input .nil clock second
  | step {priorStages : List StageConfig} (before : Environment priorStages)
      (stage : StageConfig) (policy : StagePolicy) (coefficients : StageCoefficients stage)
      (event : Nat) (a b : FftStageNFamily.Origin) (second : Bool)
      (arithmetic : ArithmeticAdmissible stage.butterfly)
      (twiddle : TwiddleAdmissible stage.butterfly.twiddle)
      (serviceA : FrontAService stage policy
        (connect p.async (fun t => (input t).shift)
          (cascade before p.async (fun t => (input t).shift) (seedTrace p input)).values)
        a event)
      (serviceB : FrontBService stage policy
        (connect p.async (fun t => (input t).shift)
          (cascade before p.async (fun t => (input t).shift) (seedTrace p input)).values)
        b event)
      (aTree : ControlServiceTree p input before a.clock a.secondInput)
      (bTree : ControlServiceTree p input before b.clock b.secondInput) :
      ControlServiceTree p input
        (appendEnvironment before (.cons policy coefficients .nil))
        (event + FftStageNFamily.arithmeticLatency stage coefficients) second

/-- Local input-side service plus static primitive legality yields an actual
numeric word whose complete ancestry consists of admitted original root
samples. No startup token or absent-wire zero substitution can be a leaf. -/
theorem control_service_tree_production (p : Parameters) (input : Nat → Input)
    {stages : List StageConfig} (environment : Environment stages) (clock : Nat) (second : Bool)
    (service : ControlServiceTree p input environment clock second) :
    (selectedWord
      ((cascade environment p.async (fun t => (input t).shift) (seedTrace p input)).values clock)
      second).isSome = true ∧
    AdmittedRooted p input
      ((cascade environment p.async (fun t => (input t).shift) (seedTrace p input)).lineage clock second) := by
  induction service with
  | root clock second admission =>
      constructor
      · cases second <;> rfl
      · exact admission
  | @step priorStages before stage policy coefficients event a b second
      arithmetic twiddle serviceA serviceB aTree bTree aProduced bProduced =>
      have delivered := cascade_final_complete_delivery before stage policy coefficients
        p.async (fun t => (input t).shift) (seedTrace p input) event a b
        arithmetic twiddle serviceA serviceB second
      constructor
      · cases second with
        | false => exact delivered.1.1
        | true => exact delivered.1.2
      · rw [delivered.2]
        have aRoot : AdmittedRooted p input
            (resolveOrigin
              (cascade before p.async (fun t => (input t).shift) (seedTrace p input)) (some a)) := by
          simpa [resolveOrigin, aProduced.1] using aProduced.2
        have bRoot : AdmittedRooted p input
            (resolveOrigin
              (cascade before p.async (fun t => (input t).shift) (seedTrace p input)) (some b)) := by
          simpa [resolveOrigin, bProduced.1] using bProduced.2
        exact ⟨aRoot, bRoot, bRoot⟩

/-- Root packaging uses the exact overflow-normalized runtime environment of
`execute`. There is no alternate machine hidden behind this progress law. -/
theorem public_admitted_rooted_production (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (clock : Nat) (second : Bool)
    (service : ControlServiceTree c.source input
      (normalizeEnvironment c.source.nInputs.toNat environment) clock second) :
    (selectedWord ((execute c environment input).values clock) second).isSome = true ∧
    AdmittedRooted c.source input ((execute c environment input).lineage clock second) :=
  control_service_tree_production c.source input
    (normalizeEnvironment c.source.nInputs.toNat environment) clock second service

theorem public_rooted_production (c : Config) (environment : Environment c.stages)
    (input : Nat → Input) (clock : Nat) (second : Bool)
    (service : ControlServiceTree c.source input
      (normalizeEnvironment c.source.nInputs.toNat environment) clock second) :
    (selectedWord ((execute c environment input).values clock) second).isSome = true ∧
    Rooted ((execute c environment input).lineage clock second) := by
  have produced := public_admitted_rooted_production c environment input clock second service
  exact ⟨produced.1, admittedRooted_rooted c.source input _ produced.2⟩

/-- When the supplied finite control history services the recursive tree,
there exists an actual rooted public result. This premise describes only
input admission and local scheduling; the conclusion supplies data presence. -/
theorem public_eventual_admitted_rooted_production (c : Config)
    (environment : Environment c.stages) (input : Nat → Input) (second : Bool)
    (service : ∃ clock, ControlServiceTree c.source input
      (normalizeEnvironment c.source.nInputs.toNat environment) clock second) :
    ∃ clock, (selectedWord ((execute c environment input).values clock) second).isSome = true ∧
      AdmittedRooted c.source input ((execute c environment input).lineage clock second) := by
  obtain ⟨clock, delivered⟩ := service
  exact ⟨clock, public_admitted_rooted_production c environment input clock second delivered⟩


theorem useful_first_control_services :
    FrontAService usefulFirstStage usefulFirstPolicy usefulFirstInput ⟨0, false⟩ 3 ∧
    FrontBService usefulFirstStage usefulFirstPolicy usefulFirstInput ⟨0, true⟩ 3 := by
  constructor
  · refine ⟨1, ⟨0, ?_, ?_, ?_⟩, ?_⟩
    · rfl
    · decide +kernel
    · rfl
    · change FftStageNFamily.QueueService
        (FftStageNFamily.backEnableSpec usefulFirstStage usefulFirstInput) 2 1 3
      unfold FftStageNFamily.QueueService
      decide +kernel
  · refine ⟨3, ?_, ⟨2, ?_, ?_, ?_⟩⟩
    · rfl
    · rfl
    · decide +kernel
    · change FftStageNFamily.QueueService
        (FftStageNFamily.frontEnableSpec usefulFirstStage usefulFirstInput) 2 0 2
      unfold FftStageNFamily.QueueService
      decide +kernel

theorem useful_second_control_services :
    FrontAService usefulSecondStage usefulSecondPolicy usefulSecondInput ⟨5, false⟩ 7 ∧
    FrontBService usefulSecondStage usefulSecondPolicy usefulSecondInput ⟨5, true⟩ 7 := by
  rw [useful_second_input_cached]
  constructor
  · refine ⟨6, ⟨5, ?_, ?_, ?_⟩, ?_⟩
    · rfl
    · decide +kernel
    · rfl
    · change FftStageNFamily.QueueService
        (FftStageNFamily.backEnableSpec usefulSecondStage usefulCachedSecondInput) 1 6 7
      unfold FftStageNFamily.QueueService
      decide +kernel
  · refine ⟨7, ?_, ⟨6, ?_, ?_, ?_⟩⟩
    · rfl
    · rfl
    · decide +kernel
    · change FftStageNFamily.QueueService
        (FftStageNFamily.frontEnableSpec usefulSecondStage usefulCachedSecondInput) 1 5 6
      unfold FftStageNFamily.QueueService
      decide +kernel

theorem useful_first_arithmetic_admissible :
    ArithmeticAdmissible usefulFirstStage.butterfly ∧
      TwiddleAdmissible usefulFirstStage.butterfly.twiddle :=
  stageAdmissibleCheck_sound usefulFirstStage (by decide +kernel)

theorem useful_second_arithmetic_admissible :
    ArithmeticAdmissible usefulSecondStage.butterfly ∧
      TwiddleAdmissible usefulSecondStage.butterfly.twiddle :=
  stageAdmissibleCheck_sound usefulSecondStage (by decide +kernel)

theorem useful_first_control_tree (second : Bool) :
    ControlServiceTree usefulConfig.source usefulInput
      (.cons usefulFirstPolicy usefulFirstCoefficients .nil) 5 second := by
  exact ControlServiceTree.step .nil usefulFirstStage usefulFirstPolicy usefulFirstCoefficients
    3 ⟨0, false⟩ ⟨0, true⟩ second
    useful_first_arithmetic_admissible.1 useful_first_arithmetic_admissible.2
    useful_first_control_services.1 useful_first_control_services.2
    (.root 0 false (Or.inr rfl)) (.root 0 true (Or.inr rfl))

/-- The global progress precondition is satisfied by actual source controls,
not by assuming that either stage delivers the requested numeric values. -/
theorem useful_control_service_tree (second : Bool) :
    ControlServiceTree usefulConfig.source usefulInput
      (normalizeEnvironment usefulConfig.source.nInputs.toNat
        (zeroCoefficientEnvironment usefulConfig.stages)) 14 second := by
  change ControlServiceTree usefulConfig.source usefulInput
    (appendEnvironment (.cons usefulFirstPolicy usefulFirstCoefficients .nil)
      (.cons usefulSecondPolicy usefulSecondCoefficients .nil)) 14 second
  exact ControlServiceTree.step (.cons usefulFirstPolicy usefulFirstCoefficients .nil)
    usefulSecondStage usefulSecondPolicy usefulSecondCoefficients 7 ⟨5, false⟩ ⟨5, true⟩ second
    useful_second_arithmetic_admissible.1 useful_second_arithmetic_admissible.2
    useful_second_control_services.1 useful_second_control_services.2
    (useful_first_control_tree false) (useful_first_control_tree true)

theorem useful_root_inputs_are_nonzero_admitted :
    (usefulInput 0).pol1 = 8 ∧ (usefulInput 0).pol2 = 16 ∧
    0 < (usefulInput 0).pol1 ∧ 0 < (usefulInput 0).pol2 ∧
    RootAdmission usefulConfig.source usefulInput 0 := by
  exact ⟨rfl, rfl, by decide, by decide, Or.inr rfl⟩

/-- Both public words are actually produced from admitted non-startup root
samples; the exact nonzero arithmetic and true sync/valid are established by
useful_execution_exact at this same clock. -/
theorem useful_admitted_rooted_production (second : Bool) :
    (selectedWord
      ((execute usefulConfig (zeroCoefficientEnvironment usefulConfig.stages) usefulInput).values 14)
      second).isSome = true ∧
    AdmittedRooted usefulConfig.source usefulInput
      ((execute usefulConfig (zeroCoefficientEnvironment usefulConfig.stages) usefulInput).lineage 14 second) :=
  public_admitted_rooted_production usefulConfig (zeroCoefficientEnvironment usefulConfig.stages)
    usefulInput 14 second (useful_control_service_tree second)



def customThreeConfig : Config := classConfig .three .custom .hardcodedOff false

theorem custom_three_stage_count : customThreeConfig.stages.length = 3 := by
  rw [customThreeConfig.stage_count]
  rw [show customThreeConfig.source = witnessParameters .three .custom .hardcodedOff false from
    classConfig_source .three .custom .hardcodedOff false]
  rfl

theorem three_entries_from_length {α : Type} (entries : List α)
    (length : entries.length = 3) :
    entries = [entries[0]'(by omega), entries[1]'(by omega), entries[2]'(by omega)] := by
  cases entries with
  | nil => simp at length
  | cons first remaining =>
      cases remaining with
      | nil => simp at length
      | cons second remaining =>
          cases remaining with
          | nil => simp at length
          | cons third remaining =>
              cases remaining with
              | nil => rfl
              | cons fourth remaining =>
                  simp only [List.length_cons] at length
                  omega

def customThreeFirstStage : StageConfig :=
  customThreeConfig.stages[0]'(by rw [custom_three_stage_count]; decide)

def customThreeSecondStage : StageConfig :=
  customThreeConfig.stages[1]'(by rw [custom_three_stage_count]; decide)

def customThreeThirdStage : StageConfig :=
  customThreeConfig.stages[2]'(by rw [custom_three_stage_count]; decide)

theorem custom_three_stage_list :
    customThreeConfig.stages = [customThreeFirstStage, customThreeSecondStage, customThreeThirdStage] := by
  simpa only [customThreeFirstStage, customThreeSecondStage, customThreeThirdStage] using
    three_entries_from_length customThreeConfig.stages custom_three_stage_count

def customThreeInput : Nat → Input :=
  fun t => {
    pol1 := 24 * 2 ^ 7
    pol2 := 32 * 2 ^ 7
    sync := decide (t = 0)
    enable := true }

/-- The input real fields represent finite one and two; the final real field
below represents finite four. These are not NaN/infinity or nonzero zero codes. -/
theorem custom_three_codes_are_finite :
    Casper.BusAddsubFamily.floatDecode ⟨3, 4⟩ 24 = .finite 32 ∧
    Casper.BusAddsubFamily.floatDecode ⟨3, 4⟩ 32 = .finite 64 ∧
    Casper.BusAddsubFamily.floatDecode ⟨3, 4⟩ 40 = .finite 128 := by
  decide +kernel

def customThreeRoot : Trace := seedTrace customThreeConfig.source customThreeInput

def customThreeFirstPolicy : StagePolicy :=
  { FftStageNFamily.conventionalPolicy customThreeFirstStage with
    overflowInputWidth := customThreeConfig.source.nInputs.toNat }

def customThreeSecondPolicy : StagePolicy :=
  { FftStageNFamily.conventionalPolicy customThreeSecondStage with
    overflowInputWidth := overflowWidthAfter customThreeConfig.source.nInputs.toNat customThreeFirstStage }

def customThreeThirdPolicy : StagePolicy :=
  { FftStageNFamily.conventionalPolicy customThreeThirdStage with
    overflowInputWidth := overflowWidthAfter
      (overflowWidthAfter customThreeConfig.source.nInputs.toNat customThreeFirstStage)
      customThreeSecondStage }

def customThreeFirstCoefficients : StageCoefficients customThreeFirstStage :=
  FftStageNFamily.zeroCoefficients customThreeFirstStage.butterfly.twiddle

def customThreeSecondCoefficients : StageCoefficients customThreeSecondStage :=
  FftStageNFamily.zeroCoefficients customThreeSecondStage.butterfly.twiddle

def customThreeThirdCoefficients : StageCoefficients customThreeThirdStage :=
  FftStageNFamily.zeroCoefficients customThreeThirdStage.butterfly.twiddle

def customThreeFirstInput : Nat → FftStageNFamily.Input :=
  connect customThreeConfig.source.async (fun t => (customThreeInput t).shift) customThreeRoot.values

def customThreeFirstTrace : Trace :=
  executeStage customThreeFirstStage customThreeFirstPolicy customThreeFirstCoefficients
    customThreeConfig.source.async (fun t => (customThreeInput t).shift) customThreeRoot

def customThreeSecondInput : Nat → FftStageNFamily.Input :=
  connect customThreeConfig.source.async (fun t => (customThreeInput t).shift) customThreeFirstTrace.values

def customThreeSecondTrace : Trace :=
  executeStage customThreeSecondStage customThreeSecondPolicy customThreeSecondCoefficients
    customThreeConfig.source.async (fun t => (customThreeInput t).shift) customThreeFirstTrace

def customThreeThirdInput : Nat → FftStageNFamily.Input :=
  connect customThreeConfig.source.async (fun t => (customThreeInput t).shift) customThreeSecondTrace.values

theorem custom_three_stage_execution :
    execute customThreeConfig (zeroCoefficientEnvironment customThreeConfig.stages) customThreeInput =
      executeStage customThreeThirdStage customThreeThirdPolicy customThreeThirdCoefficients
        customThreeConfig.source.async (fun t => (customThreeInput t).shift) customThreeSecondTrace := by
  unfold execute
  rw [custom_three_stage_list]
  rfl

/-- First-stage outputs. The branch formula is used only for clocks below32
by the proven cache; the actual interpreter supplies the entire later tail. -/
def customThreeFirstTable (t : Nat) : StageOutput :=
  { plus := some ⟨14,
      if t < 6 then 0 else if t = 6 then 4608
      else if (t - 7) / 4 % 2 = 0 then 4096 else 5120⟩
    minus := some ⟨14, if t = 6 then 11264 else 0⟩
    overflow := some ⟨1, 0⟩
    sync := some (decide (t = 6))
    valid := none }

theorem custom_three_first_table_correct :
    ∀ t : Fin 32, customThreeFirstTable t.val = customThreeFirstTrace.values t.val := by
  decide +kernel

def customThreeFirstCache (t : Nat) : StageOutput :=
  if t < 32 then customThreeFirstTable t else customThreeFirstTrace.values t

theorem custom_three_first_cache_eq : customThreeFirstCache = customThreeFirstTrace.values := by
  funext t
  by_cases h : t < 32
  · simpa [customThreeFirstCache, h] using custom_three_first_table_correct ⟨t, h⟩
  · simp [customThreeFirstCache, h]

def customThreeCachedSecondInput : Nat → FftStageNFamily.Input :=
  connect customThreeConfig.source.async (fun t => (customThreeInput t).shift) customThreeFirstCache

theorem custom_three_second_input_cached : customThreeSecondInput = customThreeCachedSecondInput := by
  unfold customThreeSecondInput customThreeCachedSecondInput
  rw [custom_three_first_cache_eq]

/-- The second twiddle has absent model fill at clocks1--5. That absence is
retained in both numerical ports and sync; the synchronous dvalid port is absent. -/
def customThreeSecondTable (t : Nat) : StageOutput :=
  let present := t = 0 ∨ 6 ≤ t
  let plusBits :=
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4608, 0, 24,
      5120, 5120, 0, 0, 6144, 6144, 0, 0, 5120, 5120, 0, 0, 6144, 6144, 0, 0].getD t 0
  { plus := if present then some ⟨14, plusBits⟩ else none
    minus := if present then some ⟨14, if t = 13 then 12800 else if t = 15 then 88 else 0⟩ else none
    overflow := some ⟨1, 0⟩
    sync := if present then some (decide (t = 15)) else none
    valid := none }

/-- This reduction evaluates only one stage; the preceding values are literal
rows whose global equivalence to the true first-stage history is proved above. -/
theorem custom_three_second_cached_table_correct :
    ∀ t : Fin 32, customThreeSecondTable t.val =
      FftStageNFamily.execute customThreeSecondStage customThreeSecondPolicy customThreeSecondCoefficients
        customThreeCachedSecondInput t.val := by
  decide +kernel

theorem custom_three_second_table_correct :
    ∀ t : Fin 32, customThreeSecondTable t.val = customThreeSecondTrace.values t.val := by
  intro t
  change customThreeSecondTable t.val =
    FftStageNFamily.execute customThreeSecondStage customThreeSecondPolicy customThreeSecondCoefficients
      customThreeSecondInput t.val
  rw [custom_three_second_input_cached]
  exact custom_three_second_cached_table_correct t

def customThreeSecondCache (t : Nat) : StageOutput :=
  if t < 32 then customThreeSecondTable t else customThreeSecondTrace.values t

theorem custom_three_second_cache_eq : customThreeSecondCache = customThreeSecondTrace.values := by
  funext t
  by_cases h : t < 32
  · simpa [customThreeSecondCache, h] using custom_three_second_table_correct ⟨t, h⟩
  · simp [customThreeSecondCache, h]

def customThreeCachedThirdInput : Nat → FftStageNFamily.Input :=
  connect customThreeConfig.source.async (fun t => (customThreeInput t).shift) customThreeSecondCache

theorem custom_three_third_input_cached : customThreeThirdInput = customThreeCachedThirdInput := by
  unfold customThreeThirdInput customThreeCachedThirdInput
  rw [custom_three_second_cache_eq]

/-- The final frontend receives the already-produced finite four on its a
path at clock18. The general zero-coefficient environment produces zero on b.
The ten-clock general twiddle and one-clock float adder deliver at clock29. -/
theorem custom_three_cached_execution :
    FftStageNFamily.execute customThreeThirdStage customThreeThirdPolicy customThreeThirdCoefficients
      customThreeCachedThirdInput 29 =
      { plus := some ⟨14, 5120⟩
        minus := some ⟨14, 5120⟩
        overflow := some ⟨1, 0⟩
        sync := some false
        valid := none } := by
  decide +kernel

theorem custom_three_execution_exact :
    (execute customThreeConfig (zeroCoefficientEnvironment customThreeConfig.stages)
      customThreeInput).values 29 =
      { plus := some ⟨14, 5120⟩
        minus := some ⟨14, 5120⟩
        overflow := some ⟨1, 0⟩
        sync := some false
        valid := none } := by
  rw [custom_three_stage_execution]
  change FftStageNFamily.execute customThreeThirdStage customThreeThirdPolicy customThreeThirdCoefficients
    customThreeThirdInput 29 = _
  rw [custom_three_third_input_cached]
  exact custom_three_cached_execution

theorem custom_three_nonzero_execution :
    (((execute customThreeConfig (zeroCoefficientEnvironment customThreeConfig.stages)
      customThreeInput).values 29).plus.map (fun word => decide (word.bits ≠ 0))).getD false = true ∧
    (((execute customThreeConfig (zeroCoefficientEnvironment customThreeConfig.stages)
      customThreeInput).values 29).minus.map (fun word => decide (word.bits ≠ 0))).getD false = true := by
  rw [custom_three_execution_exact]
  decide


end Casper.Blocks.BiplexCoreFamily
