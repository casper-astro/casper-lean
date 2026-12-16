import CasperLean.Blocks.ExceptionConstraintMask
import CasperLean.Core.Ports

/-!
Independent contracts and proofs for the resolved exception-constraint family.
The trace specification indexes the preceding input directly; it neither calls
the circuit interpreter nor assumes a transition contract. The constraint
specification states the ordered public strings directly, independently of the
directive planner and emitter. Integral-float and signed-integer observations share the positive Tcl range;
other numeric types are explicitly rejected at the command stage.
-/

namespace Casper.Blocks.ExceptionConstraint

universe u v

def selectorSpecification (cfg : Config) : String :=
  let _ := cfg
  "$exception_through"

def terminatedTextSpecification (text : String) : String :=
  if text.endsWith "\n" = true then text else text ++ "\n"

def ConstraintContract (cfg : Config) (result : Except String (List String)) : Prop :=
  if cfg.constraintType = falsePathText then
    result = .ok [terminatedTextSpecification "set_false_path -through $exception_through"]
  else if cfg.constraintType = multicycleText then
    match cfg.cycles with
    | .integer n | .integralFloat n =>
        if 1 ≤ n ∧ n ≤ 2147483647 then result = .ok [
          terminatedTextSpecification ("set_multicycle_path -setup -through $exception_through " ++ toString n),
          terminatedTextSpecification ("set_multicycle_path -hold -through $exception_through " ++ toString (n - 1))]
        else result = .error invalidCycleMessage
    | .rendered _ _ | .subtractionError _ => result = .error invalidCycleMessage
  else result = .ok []

/-- Independent one-clock contract with an explicit resolved startup value. -/
def traceSpecification {α : Type u} (initial : Option α)
    (input : Nat → Option α) (t : Nat) : Option α :=
  if t = 0 then initial else input (t - 1)

theorem selector_refines (cfg : Config) :
    netSelector cfg.fullpath cfg.name = selectorSpecification cfg := by
  simp [netSelector, selectorSpecification]

theorem raw_constraint_contract (text : String) :
    (text.endsWith "\n" = true → rawConstraint text = text) ∧
    (text.endsWith "\n" = false → rawConstraint text = text ++ "\n") := by
  constructor <;> intro h <;> simp [rawConstraint, h]

theorem raw_constraint_refines (text : String) :
    rawConstraint text = terminatedTextSpecification text := by
  simp [rawConstraint, terminatedTextSpecification]

theorem constraints_refine (cfg : Config) :
    ConstraintContract cfg (genConstraints cfg) := by
  by_cases hf : cfg.constraintType = falsePathText
  · simp [ConstraintContract, genConstraints, planConstraints, constraintKind, hf,
      emitDirective, netSelector, raw_constraint_refines]
  · by_cases hm : cfg.constraintType = multicycleText
    · have different : multicycleText ≠ falsePathText := by decide
      cases hc : cfg.cycles with
      | integer n =>
          by_cases valid : 1 ≤ n ∧ n ≤ 2147483647 <;>
            simp [ConstraintContract, genConstraints, planConstraints, constraintKind,
              hm, different, hc, cycleStrings, valid, emitDirective, netSelector, raw_constraint_refines]
      | integralFloat n =>
          by_cases valid : 1 ≤ n ∧ n ≤ 2147483647 <;>
            simp [ConstraintContract, genConstraints, planConstraints, constraintKind,
              hm, different, hc, cycleStrings, valid, emitDirective, netSelector, raw_constraint_refines]
      | rendered setup hold =>
          simp [ConstraintContract, genConstraints, planConstraints, constraintKind,
            hm, different, hc, cycleStrings]
      | subtractionError message =>
          simp [ConstraintContract, genConstraints, planConstraints, constraintKind,
            hm, different, hc, cycleStrings]
    · simp [ConstraintContract, genConstraints, planConstraints, constraintKind, hf, hm]

theorem false_path_ignores_cycles (path name : String) (cycles : CycleValue) :
    genConstraints ⟨path, name, falsePathText, cycles⟩ =
      .ok [rawConstraint "set_false_path -through $exception_through"] := by
  simp [genConstraints, planConstraints, constraintKind, emitDirective, netSelector]

theorem multicycle_integer_commands (path name : String) (n : Int)
    (valid : 1 ≤ n ∧ n ≤ 2147483647) :
    genConstraints ⟨path, name, multicycleText, .integer n⟩ = .ok [
      rawConstraint ("set_multicycle_path -setup -through $exception_through " ++ toString n),
      rawConstraint ("set_multicycle_path -hold -through $exception_through " ++ toString (n - 1))] := by
  simp [genConstraints, planConstraints, constraintKind, multicycleText, falsePathText,
    cycleStrings, emitDirective, netSelector, valid]

theorem multicycle_integral_float_commands (path name : String) (n : Int) :
    genConstraints ⟨path, name, multicycleText, .integralFloat n⟩ =
      genConstraints ⟨path, name, multicycleText, .integer n⟩ := by
  simp [genConstraints, planConstraints, constraintKind, cycleStrings]

theorem multicycle_arithmetic (n : Int) : n - (n - 1) = 1 := by
  omega

theorem multicycle_resolved_commands (path name setupText holdText : String) :
    genConstraints ⟨path, name, multicycleText, .rendered setupText holdText⟩ =
      .error invalidCycleMessage := by
  simp [genConstraints, planConstraints, constraintKind, multicycleText, falsePathText, cycleStrings]

theorem multicycle_subtraction_error (path name message : String) :
    genConstraints ⟨path, name, multicycleText, .subtractionError message⟩ =
      .error invalidCycleMessage := by
  simp [genConstraints, planConstraints, constraintKind, multicycleText, falsePathText, cycleStrings]

theorem unknown_type_empty (cfg : Config)
    (hf : cfg.constraintType ≠ falsePathText) (hm : cfg.constraintType ≠ multicycleText) :
    genConstraints cfg = .ok [] := by
  simp [genConstraints, planConstraints, constraintKind, hf, hm]

theorem cycles_editor_contract (text : String) :
    cyclesEditorEnabled text = false ↔ text = falsePathText := by
  simp [cyclesEditorEnabled]

theorem callback_ignores_cycle_value (text : String) (a b : CycleValue) :
    cyclesEditorEnabled (Config.constraintType ⟨"", "", text, a⟩) =
      cyclesEditorEnabled (Config.constraintType ⟨"", "", text, b⟩) := rfl

theorem step_wiring {α : Type u} (delayName : String) (state input : Option α) :
    (step (generateCircuit delayName) state input).state = input ∧
    (step (generateCircuit delayName) state input).output = state := by
  simp [step, generateCircuit, sampleWire, sourceOf, sampleNode]

theorem state_zero {α : Type u} (delayName : String) (initial : Option α)
    (input : Nat → Option α) :
    stateAt (generateCircuit delayName) initial input 0 = initial := rfl

theorem state_succ {α : Type u} (delayName : String) (initial : Option α)
    (input : Nat → Option α) (t : Nat) :
    stateAt (generateCircuit delayName) initial input (t + 1) = input t := by
  exact (step_wiring delayName _ _).1

theorem run_zero {α : Type u} (delayName : String) (initial : Option α)
    (input : Nat → Option α) :
    run (generateCircuit delayName) initial input 0 = initial := by
  exact (step_wiring delayName _ _).2

theorem run_succ {α : Type u} (delayName : String) (initial : Option α)
    (input : Nat → Option α) (t : Nat) :
    run (generateCircuit delayName) initial input (t + 1) = input t := by
  rw [run, (step_wiring delayName _ _).2, state_succ]

theorem run_refines {α : Type u} (delayName : String) (initial : Option α)
    (input : Nat → Option α) (t : Nat) :
    run (generateCircuit delayName) initial input t = traceSpecification initial input t := by
  cases t with
  | zero => simp [run_zero, traceSpecification]
  | succ t => simp [run_succ, traceSpecification]

theorem prefix_length {α : Type u} (circuit : Circuit) (initial : Option α)
    (input : Nat → Option α) (n : Nat) :
    (runPrefix circuit initial input n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runPrefix, ih]

theorem prefix_refines {α : Type u} (delayName : String) (initial : Option α)
    (input : Nat → Option α) (n : Nat) :
    runPrefix (generateCircuit delayName) initial input n =
      (List.range n).map (traceSpecification initial input) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runPrefix, ih, List.range_succ, run_refines]

/-- Every longer finite observation extends exactly the earlier observation. -/
theorem prefix_extension {α : Type u} (circuit : Circuit) (initial : Option α)
    (input : Nat → Option α) (n k : Nat) :
    runPrefix circuit initial input (n + k) = runPrefix circuit initial input n ++
      (List.range k).map (fun j => run circuit initial input (n + j)) := by
  induction k with
  | zero => simp
  | succ k ih => simp [runPrefix, ih, List.range_succ, List.append_assoc]

theorem payload_and_metadata_preserved {α : Type u} {β : Type v}
    (delayName : String) (initial : Option α) (input : Nat → Option α)
    (observe : α → β) (t : Nat) :
    (run (generateCircuit delayName) initial input (t + 1)).map observe =
      (input t).map observe := by
  rw [run_succ]

theorem productive_delivery {α : Type u} (delayName : String) (initial : Option α)
    (input : Nat → Option α) (t : Nat) (value : α) (present : input t = some value) :
    run (generateCircuit delayName) initial input (t + 1) = some value := by
  rw [run_succ, present]

theorem absence_exact {α : Type u} (delayName : String) (initial : Option α)
    (input : Nat → Option α) (t : Nat) :
    run (generateCircuit delayName) initial input (t + 1) = none ↔ input t = none := by
  rw [run_succ]

theorem tagged_delivery {α : Type u} (delayName : String) (input : Nat → Option α)
    (t : Nat) :
    run (generateCircuit delayName) none (tagInput input) (t + 1) =
      (input t).map (fun value => (⟨t, value⟩ : Event α)) := by
  exact run_succ delayName none (tagInput input) t

/-- Exact origin and clock, even when distinct input events have equal payloads. -/
theorem event_origin {α : Type u} (delayName : String) (input : Nat → Option α)
    (t : Nat) (event : Event α) :
    run (generateCircuit delayName) none (tagInput input) t = some event ↔
      t = event.index + 1 ∧ input event.index = some event.payload := by
  constructor
  · intro delivered
    cases t with
    | zero => simp [run_zero] at delivered
    | succ n =>
        rw [run_succ] at delivered
        cases hi : input n with
        | none => simp [tagInput, hi] at delivered
        | some value =>
            have he : (⟨n, value⟩ : Event α) = event := by
              simpa [tagInput, hi] using delivered
            cases he
            exact ⟨rfl, hi⟩
  · rintro ⟨ht, hi⟩
    rw [ht, run_succ]
    cases event
    simp [tagInput, hi]

theorem no_event_duplication {α : Type u} (delayName : String) (input : Nat → Option α)
    (event : Event α) (i j : Nat)
    (hi : run (generateCircuit delayName) none (tagInput input) i = some event)
    (hj : run (generateCircuit delayName) none (tagInput input) j = some event) : i = j := by
  have oi := (event_origin delayName input i event).mp hi
  have oj := (event_origin delayName input j event).mp hj
  omega

theorem event_order {α : Type u} (delayName : String) (input : Nat → Option α)
    (first second : Event α) (i j : Nat)
    (hi : run (generateCircuit delayName) none (tagInput input) i = some first)
    (hj : run (generateCircuit delayName) none (tagInput input) j = some second) :
    i < j ↔ first.index < second.index := by
  have oi := (event_origin delayName input i first).mp hi
  have oj := (event_origin delayName input j second).mp hj
  omega

theorem configuration_independence {α : Type u} (a b : Config) (initial : Option α)
    (input : Nat → Option α) (t : Nat) :
    run (generateCircuit (maskTargetName a.fullpath)) initial input t =
      run (generateCircuit (maskTargetName b.fullpath)) initial input t := by
  rw [run_refines, run_refines]

/-- Main complete contract: all types/count outcomes, all payloads, all histories,
all startup states, and all resolved mask-discovery child lists. -/
theorem complete_contract {α : Type u} (cfg : Config) (initial : Option α)
    (input : Nat → Option α) (children : List DelayChild) :
    (∀ t, run (generateCircuit (maskTargetName cfg.fullpath)) initial input t =
      traceSpecification initial input t) ∧
    (∀ t, stateAt (generateCircuit (maskTargetName cfg.fullpath)) initial input (t + 1) =
      input t) ∧
    ConstraintContract cfg (genConstraints cfg) ∧
    MaskContract cfg.fullpath children (renameChildren cfg.fullpath children) ∧
    (cyclesEditorEnabled cfg.constraintType = false ↔ cfg.constraintType = falsePathText) := by
  exact ⟨run_refines _ _ _, state_succ _ _ _, constraints_refine cfg,
    rename_children_contract _ _, cycles_editor_contract _⟩

theorem all_integer_modes_productive (path name : String) (n : Int) (kind : String) :
    ∃ cfg : Config, cfg.fullpath = path ∧ cfg.name = name ∧ cfg.cycles = .integer n ∧
      cfg.constraintType = kind ∧
      (∀ t, run (generateCircuit (maskTargetName cfg.fullpath)) none
        (fun k => some k) (t + 1) = some t) ∧
      ConstraintContract cfg (genConstraints cfg) := by
  refine ⟨⟨path, name, kind, .integer n⟩, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro t
    exact run_succ _ _ _ _
  · exact constraints_refine _

theorem startup_and_drain_witness (delayName : String) (a b : Nat) :
    (let input : Nat → Option Nat := fun t =>
      if t = 0 then some a else if t = 1 then some b else none
    run (generateCircuit delayName) none input 0 = none ∧
    run (generateCircuit delayName) none input 1 = some a ∧
    run (generateCircuit delayName) none input 2 = some b ∧
    run (generateCircuit delayName) none input 3 = none) := by
  simp [run_zero, run_succ]

theorem equal_payload_distinct_events (delayName : String) (value : Nat) :
    run (generateCircuit delayName) none (tagInput (fun _ => some value)) 1 =
      some (⟨0, value⟩ : Event Nat) ∧
    run (generateCircuit delayName) none (tagInput (fun _ => some value)) 2 =
      some (⟨1, value⟩ : Event Nat) ∧
    (⟨0, value⟩ : Event Nat) ≠ ⟨1, value⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact run_succ _ _ _ _
  · exact run_succ _ _ _ _
  · intro h
    have bad : (0 : Nat) = 1 := congrArg Event.index h
    omega

theorem nonpositive_counts_rejected (path name : String) (n : Int) (nonpositive : n ≤ 0) :
    genConstraints ⟨path, name, multicycleText, .integer n⟩ = .error invalidCycleMessage := by
  have invalid : ¬ (1 ≤ n ∧ n ≤ 2147483647) := by omega
  simp [genConstraints, planConstraints, constraintKind, multicycleText, falsePathText, cycleStrings, invalid]

theorem excessive_counts_rejected (path name : String) (n : Int) (excessive : 2147483647 < n) :
    genConstraints ⟨path, name, multicycleText, .integer n⟩ = .error invalidCycleMessage := by
  have invalid : ¬ (1 ≤ n ∧ n ≤ 2147483647) := by omega
  simp [genConstraints, planConstraints, constraintKind, multicycleText, falsePathText, cycleStrings, invalid]

theorem multicycle_boundary_arithmetic :
    (0 : Int) - 1 = -1 ∧ (1 : Int) - 1 = 0 ∧ (-2 : Int) - 1 = -3 := by
  omega

theorem numeric_subtraction_failure_is_not_a_false_path_failure (path name message : String) :
    genConstraints ⟨path, name, multicycleText, .subtractionError message⟩ = .error invalidCycleMessage ∧
    genConstraints ⟨path, name, falsePathText, .subtractionError message⟩ =
      .ok [rawConstraint "set_false_path -through $exception_through"] := by
  exact ⟨multicycle_subtraction_error _ _ _, false_path_ignores_cycles _ _ _⟩

/-- Retained generic substring relation; the repaired endpoint selector no longer uses it. -/
def LiteralSubstring (needle candidate : String) : Prop :=
  ∃ before after : String, candidate = before ++ needle ++ after

theorem unknown_type_witness (path name message : String) :
    genConstraints ⟨path, name, "other", .subtractionError message⟩ = .ok [] ∧
    cyclesEditorEnabled "other" = true := by
  simp [genConstraints, planConstraints, constraintKind, falsePathText, multicycleText,
    cyclesEditorEnabled]

theorem resolved_fractional_witness (path name : String) :
    genConstraints ⟨path, name, multicycleText, .rendered "1.5" "0.5"⟩ =
      .error invalidCycleMessage := by
  exact multicycle_resolved_commands path name "1.5" "0.5"

/-! Exporter and backend boundary stages. The datatype observation is the
resolved Simulink/`fixdt` result; arithmetic, acceptance, naming collisions,
Castro metadata, and delivery selection are executable here. -/

inductive CompiledDelayType where
  | boolean | single | double
  | fixed (wordLength : Int)
  | xfloat (exponent significand : Int)
  | numericType (wordLength : Except String Int)

def compiledBitWidth : CompiledDelayType → Except String Int
  | .boolean => .ok 1
  | .single => .ok 32
  | .double => .ok 64
  | .fixed wordLength => .ok wordLength
  | .xfloat exponent significand => .ok (exponent + significand)
  | .numericType wordLength => wordLength

structure CompiledDelayObservation where
  delayCount : Nat
  datatype : CompiledDelayType
  vectorWidth : Int

def exportDelayWidth (constraintType : String) (observation : CompiledDelayObservation) :
    Except String Int :=
  if constraintType ≠ falsePathText ∧ constraintType ≠ multicycleText then .ok 0
  else if observation.delayCount ≠ 1 then .error "Expected one Delay block"
  else match compiledBitWidth observation.datatype with
    | .error message => .error message
    | .ok bits =>
        let width := bits * observation.vectorWidth
        if 0 < width then .ok width else .error "Invalid Delay output width"

/-- A product contract with a resolved external datatype observation. It does
not assume acceptance or any output of exportDelayWidth. -/
def ExportedWidthContract (constraintType : String) (observation : CompiledDelayObservation)
    (result : Except String Int) : Prop :=
  if constraintType ≠ falsePathText ∧ constraintType ≠ multicycleText then result = .ok 0
  else if observation.delayCount ≠ 1 then result = .error "Expected one Delay block"
  else match compiledBitWidth observation.datatype with
    | .error message => result = .error message
    | .ok bits => (0 < bits * observation.vectorWidth ∧ result = .ok (bits * observation.vectorWidth)) ∨
        (bits * observation.vectorWidth ≤ 0 ∧ result = .error "Invalid Delay output width")

theorem exported_width_refines (kind : String) (observation : CompiledDelayObservation) :
    ExportedWidthContract kind observation (exportDelayWidth kind observation) := by
  by_cases inactive : kind ≠ falsePathText ∧ kind ≠ multicycleText
  · simp [ExportedWidthContract, exportDelayWidth, inactive]
  · by_cases count : observation.delayCount ≠ 1
    · simp [ExportedWidthContract, exportDelayWidth, inactive, count]
    · cases bits : compiledBitWidth observation.datatype with
      | error message => simp [ExportedWidthContract, exportDelayWidth, inactive, count, bits]
      | ok wordLength =>
          by_cases positive : 0 < wordLength * observation.vectorWidth
          · simp [ExportedWidthContract, exportDelayWidth, inactive, count, bits, positive]
          · have nonpositive : wordLength * observation.vectorWidth ≤ 0 := by omega
            simp [ExportedWidthContract, exportDelayWidth, inactive, count, bits, positive, nonpositive]

theorem exported_width_active_positive (kind : String) (observation : CompiledDelayObservation)
    (width : Int) (active : kind = falsePathText ∨ kind = multicycleText)
    (accepted : exportDelayWidth kind observation = .ok width) : 0 < width := by
  have inactive : ¬ (kind ≠ falsePathText ∧ kind ≠ multicycleText) := by
    rcases active with h | h <;> simp [h]
  simp only [exportDelayWidth, inactive, ↓reduceIte] at accepted
  split at accepted
  · simp at accepted
  · cases bits : compiledBitWidth observation.datatype with
    | error message => simp [bits] at accepted
    | ok wordLength =>
        simp only [bits] at accepted
        split at accepted
        · cases accepted
          assumption
        · simp at accepted

theorem xfloat_significand_width (exponent significand lanes : Int) :
    compiledBitWidth (.xfloat exponent significand) = .ok (exponent + significand) ∧
    (0 < (exponent + significand) * lanes →
      exportDelayWidth falsePathText ⟨1, .xfloat exponent significand, lanes⟩ =
        .ok ((exponent + significand) * lanes)) := by
  constructor
  · rfl
  · intro positive
    simp [exportDelayWidth, compiledBitWidth, positive]

theorem inactive_export_skips_compile (kind : String) (observation : CompiledDelayObservation)
    (unknown : kind ≠ falsePathText ∧ kind ≠ multicycleText) :
    exportDelayWidth kind observation = .ok 0 := by
  simp [exportDelayWidth, unknown]

abbrev RegisteredDelays := List (String × String)

def registerExceptionName (seen : RegisteredDelays) (path : String) (active : Bool) :
    Except String RegisteredDelays :=
  if active then
    let key := (maskTargetName path).toLower
    if key ∈ seen.map Prod.fst then .error "Timing exceptions generate the same Delay name"
    else .ok (seen ++ [(key, path)])
  else .ok seen

def NameRegistrationContract (seen : RegisteredDelays) (path : String) (active : Bool)
    (result : Except String RegisteredDelays) : Prop :=
  (active = false ∧ result = .ok seen) ∨
  (active = true ∧ (maskTargetName path).toLower ∈ seen.map Prod.fst ∧
    result = .error "Timing exceptions generate the same Delay name") ∨
  (active = true ∧ (maskTargetName path).toLower ∉ seen.map Prod.fst ∧
    result = .ok (seen ++ [((maskTargetName path).toLower, path)]))

theorem name_registration_refines (seen : RegisteredDelays) (path : String) (active : Bool) :
    NameRegistrationContract seen path active (registerExceptionName seen path active) := by
  cases active with
  | false => simp [NameRegistrationContract, registerExceptionName]
  | true =>
      by_cases collision : (maskTargetName path).toLower ∈ seen.map Prod.fst <;>
        simp [NameRegistrationContract, registerExceptionName, collision]

theorem duplicate_delay_name_rejected (seen : RegisteredDelays) (path : String)
    (collision : (maskTargetName path).toLower ∈ seen.map Prod.fst) :
    registerExceptionName seen path true = .error "Timing exceptions generate the same Delay name" := by
  simp [registerExceptionName, collision]

theorem fresh_delay_name_preserves_order (seen : RegisteredDelays) (path : String)
    (fresh : (maskTargetName path).toLower ∉ seen.map Prod.fst) :
    registerExceptionName seen path true = .ok (seen ++ [((maskTargetName path).toLower, path)]) := by
  simp [registerExceptionName, fresh]

structure ExceptionRecord where
  raw : String
  unmanaged : Bool
  userModule : Option String
  resolverVersion : Option Nat
  deriving DecidableEq

def exceptionRecord (resolver moduleName : String) (commands : List String) : ExceptionRecord :=
  ⟨rawConstraint (resolver ++ String.join commands), true, some moduleName, some 2⟩

def openingBrace : String := String.singleton (Char.ofNat 123)
def closingBrace : String := String.singleton (Char.ofNat 125)

def textOccurs (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | c :: rest => needle.isPrefixOf (c :: rest) || textOccurs needle rest

/-- Python regex fullmatch is a resolved library observation only for old
managed records. The unmanaged version and literal-marker guards are local. -/
def staleExceptionRecord (record : ExceptionRecord) (legacyFullMatch : Bool) : Bool :=
  if record.unmanaged then
    if record.userModule.isSome then record.resolverVersion != some 2
    else textOccurs (("switch [llength $exception_cells] " ++ openingBrace).toList) record.raw.toList
  else legacyFullMatch

def castroCopyException (record : ExceptionRecord) : ExceptionRecord :=
  ⟨record.raw, record.unmanaged,
    if record.unmanaged then record.userModule else none,
    if record.unmanaged then record.resolverVersion else none⟩

theorem fresh_record_is_current (resolver moduleName : String) (commands : List String)
    (legacyMatch : Bool) :
    staleExceptionRecord (exceptionRecord resolver moduleName commands) legacyMatch = false ∧
    castroCopyException (exceptionRecord resolver moduleName commands) =
      exceptionRecord resolver moduleName commands := by
  simp [staleExceptionRecord, exceptionRecord, castroCopyException]

theorem old_version_rejected (raw moduleName : String) (version : Option Nat)
    (old : version ≠ some 2) (legacyMatch : Bool) :
    staleExceptionRecord ⟨raw, true, some moduleName, version⟩ legacyMatch = true := by
  simp [staleExceptionRecord, old]

inductive ExceptionDeliveryMode where
  | project | partition | nonproject
  deriving DecidableEq

structure ExceptionDelivery where
  filename : String
  text : String
  stage : String
  command : String
  deriving DecidableEq

def quoteTclChar (c : Char) : String :=
  if c = '\\' ∨ c = '$' ∨ c = '[' ∨ c = ']' ∨ c = Char.ofNat 34 then "\\" ++ String.singleton c
  else String.singleton c

def quoteTclWord (text : String) : String :=
  "\"" ++ String.join (text.toList.map quoteTclChar) ++ "\""

def exceptionDelivery (mode : ExceptionDeliveryMode) (filename text : String) : ExceptionDelivery :=
  let files := "[list " ++ quoteTclWord filename ++ "]"
  match mode with
  | .nonproject => ⟨filename, text, "post_synth", "read_xdc -unmanaged " ++ files⟩
  | .project => ⟨filename, text, "pre_synth",
      ("set_property -dict " ++ openingBrace ++ "USED_IN_SYNTHESIS false" ++ closingBrace ++ " [import_files -force -fileset constrs_1 ") ++ files ++ "]"⟩
  | .partition => ⟨filename,
      ("if " ++ openingBrace ++ "[string trim [current_instance .] /] eq \"\"" ++ closingBrace ++ " " ++ openingBrace ++ "error " ++ openingBrace ++ "Timing exceptions require the user_top partition scope" ++ closingBrace ++ closingBrace ++ "\n") ++ text,
      "pre_synth", ("set_property -dict " ++ openingBrace ++ "USED_IN_SYNTHESIS false SCOPED_TO_REF user_top" ++ closingBrace ++ " [import_files -force -of_objects [get_reconfig_modules user_top-toolflow] ") ++ files ++ "]"⟩

/-- Names and payload are retained; explicit backend stages match toolflow.py. -/
theorem backend_delivery_contract (filename text : String) :
    (exceptionDelivery .nonproject filename text).stage = "post_synth" ∧
    (exceptionDelivery .nonproject filename text).text = text ∧
    (exceptionDelivery .project filename text).text = text ∧
    (exceptionDelivery .partition filename text).text =
      ("if " ++ openingBrace ++ "[string trim [current_instance .] /] eq \"\"" ++ closingBrace ++ " " ++ openingBrace ++ "error " ++ openingBrace ++ "Timing exceptions require the user_top partition scope" ++ closingBrace ++ closingBrace ++ "\n") ++ text ∧
    (∀ mode, (exceptionDelivery mode filename text).filename = filename) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro mode
  cases mode <;> rfl

theorem literal_backend_filename :
    quoteTclWord "build with spaces/a$b[0].tcl" = "\"build with spaces/a\\$b\\[0\\].tcl\"" := by
  decide

/-- Generation failures are classified by the first source stage that fails. -/
def PreparationFailure (cfg : Config) (ctx : GenerationContext) (message : String) : Prop :=
  genConstraints cfg = .error message ∨
  ∃ commands, genConstraints cfg = .ok commands ∧ commands ≠ [] ∧
    ((exactPositiveWidth ctx.delayWidth = none ∧ message = "invalid Delay output width") ∨
     (∃ width, exactPositiveWidth ctx.delayWidth = some width ∧
        selectUserModule cfg.fullpath ctx.userModules = none ∧ message = "expected one user module"))

def PreparationContract (cfg : Config) (ctx : GenerationContext)
    (result : Except String (Option PreparedException)) : Prop :=
  match result with
  | .error message => PreparationFailure cfg ctx message
  | .ok none => genConstraints cfg = .ok []
  | .ok (some prepared) => PreparedContract cfg ctx prepared

theorem preparation_refines (cfg : Config) (ctx : GenerationContext) :
    PreparationContract cfg ctx (prepareException cfg ctx) := by
  cases hc : genConstraints cfg with
  | error message =>
      simp [prepareException, hc, PreparationContract, PreparationFailure]
  | ok commands =>
      cases commands with
      | nil => simp [prepareException, hc, PreparationContract]
      | cons command commands =>
          cases hw : exactPositiveWidth ctx.delayWidth with
          | none =>
              simp only [prepareException, hc, hw, PreparationContract]
              exact Or.inr ⟨command :: commands, hc, by simp, Or.inl ⟨hw, rfl⟩⟩
          | some width =>
              cases hm : selectUserModule cfg.fullpath ctx.userModules with
              | none =>
                  simp only [prepareException, hc, hw, hm, PreparationContract]
                  exact Or.inr ⟨command :: commands, hc, by simp,
                    Or.inr ⟨width, hw, hm, rfl⟩⟩
              | some moduleName =>
                  simp only [prepareException, hc, hw, hm, PreparationContract]
                  exact ⟨rfl, rfl, hw, exact_positive_width _ _ hw, hm,
                    rfl, rfl, hc, by simp, rfl, rfl⟩

/-- Full public stage result: generation failure, inactive mode, resolver failure,
or a validated plan and its ordered commands. -/
inductive PipelineResult where
  | generationError (message : String)
  | inactive
  | resolverError (prepared : PreparedException) (error : ResolverError)
  | success (prepared : PreparedException) (plan : ResolverPlan)
  deriving DecidableEq

def executeExceptionPipeline (cfg : Config) (ctx : GenerationContext)
    (currentInstance : String) (observation : ResolverObservation) : PipelineResult :=
  match prepareException cfg ctx with
  | .error message => .generationError message
  | .ok none => .inactive
  | .ok (some prepared) =>
      match resolveException prepared currentInstance observation with
      | .error error => .resolverError prepared error
      | .ok plan => .success prepared plan

def PipelineContract (cfg : Config) (ctx : GenerationContext)
    (currentInstance : String) (observation : ResolverObservation) (result : PipelineResult) : Prop :=
  match result with
  | .generationError message => PreparationFailure cfg ctx message
  | .inactive => genConstraints cfg = .ok []
  | .resolverError prepared error => PreparedContract cfg ctx prepared ∧
      ResolverContract prepared currentInstance observation (.error error)
  | .success prepared plan => PreparedContract cfg ctx prepared ∧
      ResolverSuccess prepared (matchingCells prepared currentInstance observation)
        (matchingNets prepared currentInstance observation) plan

theorem pipeline_refines (cfg : Config) (ctx : GenerationContext)
    (currentInstance : String) (observation : ResolverObservation) :
    PipelineContract cfg ctx currentInstance observation
      (executeExceptionPipeline cfg ctx currentInstance observation) := by
  have prepared := preparation_refines cfg ctx
  cases hg : prepareException cfg ctx with
  | error message => simpa [executeExceptionPipeline, hg, PreparationContract, PipelineContract] using prepared
  | ok value =>
      cases value with
      | none => simpa [executeExceptionPipeline, hg, PreparationContract, PipelineContract] using prepared
      | some config =>
          have pg : PreparedContract cfg ctx config := by
            simpa [hg, PreparationContract] using prepared
          have resolved := resolver_refines config currentInstance observation
          cases hr : resolveException config currentInstance observation with
          | error error =>
              simpa [executeExceptionPipeline, hg, hr, PipelineContract] using
                And.intro pg (show ResolverContract config currentInstance observation (.error error) from by simpa [hr] using resolved)
          | ok plan =>
              have pr : ResolverSuccess config (matchingCells config currentInstance observation)
                  (matchingNets config currentInstance observation) plan := by
                simpa [hr, ResolverContract] using resolved
              simpa [executeExceptionPipeline, hg, hr, PipelineContract] using And.intro pg pr

theorem complete_pipeline_contract {α : Type u} (cfg : Config) (ctx : GenerationContext)
    (currentInstance : String) (observation : ResolverObservation) (initial : Option α)
    (input : Nat → Option α) (children : List DelayChild) :
    (∀ t, run (generateCircuit (maskTargetName cfg.fullpath)) initial input t =
      traceSpecification initial input t) ∧
    ConstraintContract cfg (genConstraints cfg) ∧
    MaskContract cfg.fullpath children (renameChildren cfg.fullpath children) ∧
    PipelineContract cfg ctx currentInstance observation
      (executeExceptionPipeline cfg ctx currentInstance observation) := by
  exact ⟨run_refines _ _ _, constraints_refine cfg,
    rename_children_contract _ _, pipeline_refines cfg ctx currentInstance observation⟩

end Casper.Blocks.ExceptionConstraint

namespace Casper.Blocks.ExceptionConstraint
namespace Simulink
open Casper.Simulink

def platform : Casper.Simulink.PlatformBlock where
  family := "exception_constraint"
  kind := "constraint"
  notes := "Generate timing exceptions and rename the constrained delay."

theorem contract {α : Type u} (cfg : Config) (initial : Option α)
    (input : Nat → Option α) (children : List DelayChild) :
    (∀ t, run (generateCircuit (maskTargetName cfg.fullpath)) initial input t =
      traceSpecification initial input t) ∧
    (∀ t, stateAt (generateCircuit (maskTargetName cfg.fullpath)) initial input (t + 1) =
      input t) ∧
    ConstraintContract cfg (genConstraints cfg) ∧
    MaskContract cfg.fullpath children (renameChildren cfg.fullpath children) ∧
    (cyclesEditorEnabled cfg.constraintType = false ↔ cfg.constraintType = falsePathText) :=
  complete_contract cfg initial input children

/-- The constrained signal also has a one-register data path. Its empty
initial state gives a silent first cycle for both data and sync. -/
def inputs (ty : Casper.HW.Ty) : Ports := single ty
def outputs (ty : Casper.HW.Ty) : Ports := single ty

def block (cfg : Config) (ty : Casper.HW.Ty) : SimulinkBlock (inputs ty) (outputs ty) :=
  ⟨fun x t => (run (generateCircuit (maskTargetName cfg.fullpath)) none
    (fun k => some (x k)) t).getD ⟨fun _ => 0, false⟩⟩

theorem spec (cfg : Config) (ty : Casper.HW.Ty) :
    Spec (block cfg ty) (fun x => shift 1 ⟨fun _ => 0, false⟩ x) := by
  intro x
  funext t
  have h := (complete_contract cfg none (fun k => some (x k)) []).1 t
  unfold block
  dsimp only
  rw [h]
  cases t <;> rfl

theorem sync (cfg : Config) (ty : Casper.HW.Ty) : SyncContract (block cfg ty) 1 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec cfg ty x]
  funext t
  cases t <;> rfl

end Simulink
end Casper.Blocks.ExceptionConstraint
