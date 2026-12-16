import CasperLean.Blocks.RcsResolve
import CasperLean.Blocks.RcsStructure
import CasperLean.Core.Ports

/-! Complete resolved circuit, register-state, and arbitrary-prefix contract.

The processor cast latency is a resolved vendor parameter for each named
register.  The initializer does not assign it.  The separately observed,
unconnected simulation port has the source-fixed latency one.  `none` describes
unfilled model registers, not a physical voltage, reset, or bus-valid signal.
-/

namespace Casper.Rcs

structure Sample where
  channel : Channel
  clock : Nat
  word : Nat
  deriving DecidableEq

def inputSample (c : RegisterValues) (channel : Channel) (clock : Nat) : Sample :=
  ⟨channel, clock, circuitWord c channel⟩

/-- Recursive execution of a chain of unit registers, including zero delay. -/
def pipeline (input : Nat → Sample) : Nat → Nat → Option Sample
  | 0, clock => some (input clock)
  | _ + 1, 0 => none
  | latency + 1, clock + 1 => pipeline input latency clock

theorem pipeline_complete (input : Nat → Sample) (latency clock : Nat) :
    pipeline input latency clock =
      if latency ≤ clock then some (input (clock - latency)) else none := by
  induction latency generalizing clock with
  | zero => simp [pipeline]
  | succ latency ih =>
      cases clock with
      | zero => simp [pipeline]
      | succ clock => simpa [pipeline] using ih clock

/-- The optional-input version lets the fixed child Assert expose type failure. -/
def optionalPipeline (input : Nat → Option Sample) : Nat → Nat → Option Sample
  | 0, clock => input clock
  | _ + 1, 0 => none
  | latency + 1, clock + 1 => optionalPipeline input latency clock

def assertUnsigned32 (sample : Sample) : Option Sample :=
  if sample.word < 4294967296 then some sample else none

def reinterpretUnsigned32 (sample : Sample) : Sample :=
  { sample with word := sample.word % 4294967296 }

def childReinterpret (input : Nat → Sample) (clock : Nat) : Option Sample :=
  (assertUnsigned32 (input clock)).map reinterpretUnsigned32

def childIoDelay (input : Nat → Sample) (clock : Nat) : Option Sample :=
  optionalPipeline (childReinterpret input) 0 clock

def childCastInput (input : Nat → Sample) (clock : Nat) : Option Sample :=
  (childIoDelay input clock).map reinterpretUnsigned32

/-- Assert → Reinterpret → io_delay0 → unsigned32 cast → processor Gateway. -/
def softwareRegisterProcessor (input : Nat → Sample) (castLatency clock : Nat) :
    Option Sample := optionalPipeline (childCastInput input) castLatency clock

/-- The independent simulation branch starts at the original child Inport. -/
def softwareRegisterSimulation (input : Nat → Sample) (clock : Nat) : Option Sample :=
  optionalPipeline (fun time => some (input time)) 1 clock

theorem fixed_child_values (input : Nat → Sample)
    (legal : ∀ clock, (input clock).word < 4294967296) :
    childCastInput input = fun clock => some (input clock) := by
  funext clock
  simp [childCastInput, childIoDelay, optionalPipeline, childReinterpret,
    assertUnsigned32, reinterpretUnsigned32, legal clock, Nat.mod_eq_of_lt (legal clock)]

theorem optionalPipeline_some (input : Nat → Sample) (latency clock : Nat) :
    optionalPipeline (fun time => some (input time)) latency clock =
      pipeline input latency clock := by
  induction latency generalizing clock with
  | zero => rfl
  | succ latency ih =>
      cases clock with
      | zero => rfl
      | succ clock => exact ih clock

theorem fixed_child_composition (input : Nat → Sample)
    (legal : ∀ clock, (input clock).word < 4294967296) (latency clock : Nat) :
    softwareRegisterProcessor input latency clock = pipeline input latency clock ∧
    softwareRegisterSimulation input clock = pipeline input 1 clock := by
  constructor
  · simp only [softwareRegisterProcessor, fixed_child_values input legal]
    exact optionalPipeline_some input latency clock
  · exact optionalPipeline_some input 1 clock

abbrev DelayState (latency : Nat) := Fin latency → Option Sample

def registerState (input : Nat → Sample) (latency clock : Nat) : DelayState latency :=
  fun tap => pipeline input (tap.val + 1) clock

def shiftState (sample : Sample) {latency : Nat} (state : DelayState latency) :
    DelayState latency :=
  fun tap => if h : tap.val = 0 then some sample
    else state ⟨tap.val - 1, by omega⟩

theorem register_initialization (input : Nat → Sample) (latency : Nat) :
    registerState input latency 0 = fun _ => none := by
  funext tap
  rfl

theorem register_transition (input : Nat → Sample) (latency clock : Nat) :
    registerState input latency (clock + 1) =
      shiftState (input clock) (registerState input latency clock) := by
  funext tap
  cases h : tap.val with
  | zero => simp [registerState, shiftState, h, pipeline]
  | succ previous => simp [registerState, shiftState, h, pipeline]

theorem register_state_complete (input : Nat → Sample) (latency clock : Nat)
    (tap : Fin latency) :
    registerState input latency clock tap =
      if tap.val + 1 ≤ clock then some (input (clock - (tap.val + 1))) else none := by
  exact pipeline_complete input (tap.val + 1) clock

abbrev ProcessorLatency := Channel → Nat

structure Observation where
  processor : Channel → Option Sample
  simulation : Channel → Option Sample
  publicOutputs : List Nat

def observe (c : RegisterValues) (latency : ProcessorLatency) (clock : Nat) : Observation :=
  { processor := fun channel => pipeline (inputSample c channel) (latency channel) clock
    simulation := fun channel => pipeline (inputSample c channel) 1 clock
    publicOutputs := [] }

/-- An arbitrary finite prefix, indexed so its size and every clock identity are explicit. -/
def run (c : RegisterValues) (latency : ProcessorLatency) (horizon : Nat) :
    Fin horizon → Observation := fun clock => observe c latency clock.val

def sourceObservation (c : RegisterValues) (latency : ProcessorLatency)
    (clock : Nat) : Observation :=
  { processor := fun channel => softwareRegisterProcessor (inputSample c channel)
      (latency channel) clock
    simulation := fun channel => softwareRegisterSimulation (inputSample c channel) clock
    publicOutputs := [] }

def sourceRun (c : RegisterValues) (latency : ProcessorLatency) (horizon : Nat) :
    Fin horizon → Observation := fun clock => sourceObservation c latency clock.val

/-- Independent word specification: no graph interpreter or register evaluator. -/
def specifiedWord (c : RegisterValues) : Channel → Nat
  | .app => sectionSpec c.app
  | .lib => sectionSpec c.lib
  | .user => c.user.toNat

def specifiedSample (c : RegisterValues) (channel : Channel) (clock : Nat) : Sample :=
  ⟨channel, clock, specifiedWord c channel⟩

def specifiedObservation (c : RegisterValues) (latency : ProcessorLatency)
    (clock : Nat) : Observation :=
  { processor := fun channel =>
      if latency channel ≤ clock then
        some (specifiedSample c channel (clock - latency channel)) else none
    simulation := fun channel =>
      if 1 ≤ clock then some (specifiedSample c channel (clock - 1)) else none
    publicOutputs := [] }

def specifiedRun (c : RegisterValues) (latency : ProcessorLatency) (horizon : Nat) :
    Fin horizon → Observation := fun clock => specifiedObservation c latency clock.val

theorem circuit_word_specification (c : RegisterValues) (channel : Channel) :
    circuitWord c channel = specifiedWord c channel := by
  rw [graph_word_complete]
  cases channel <;> simp [specifiedWord, evalSection_eq_spec]

theorem sample_specification (c : RegisterValues) (channel : Channel) (clock : Nat) :
    inputSample c channel clock = specifiedSample c channel clock := by
  simp [inputSample, specifiedSample, circuit_word_specification]

theorem observe_complete (c : RegisterValues) (latency : ProcessorLatency) (clock : Nat) :
    observe c latency clock = specifiedObservation c latency clock := by
  simp only [observe, specifiedObservation, pipeline_complete, sample_specification]

theorem run_complete (c : RegisterValues) (latency : ProcessorLatency) (horizon : Nat) :
    run c latency horizon = specifiedRun c latency horizon := by
  funext clock
  exact observe_complete c latency clock.val

theorem run_prefix_consistency (c : RegisterValues) (latency : ProcessorLatency)
    (short extra : Nat) (clock : Fin short) :
    run c latency (short + extra) ⟨clock.val, by omega⟩ = run c latency short clock := rfl

theorem processor_output_exact (c : RegisterValues) (latency : ProcessorLatency)
    (clock : Nat) (channel : Channel) :
    (observe c latency clock).processor channel =
      if latency channel ≤ clock then
        some (specifiedSample c channel (clock - latency channel)) else none := by
  rw [observe_complete]
  rfl

theorem processor_fill (c : RegisterValues) (latency : ProcessorLatency)
    (clock : Nat) (channel : Channel) (h : clock < latency channel) :
    (observe c latency clock).processor channel = none := by
  rw [processor_output_exact]
  simp [Nat.not_le_of_gt h]

theorem unbounded_delivery (c : RegisterValues) (latency : ProcessorLatency)
    (channel : Channel) (event : Nat) :
    (observe c latency (event + latency channel)).processor channel =
      some (specifiedSample c channel event) := by
  rw [processor_output_exact]
  simp

theorem simulation_exact (c : RegisterValues) (latency : ProcessorLatency)
    (channel : Channel) (clock : Nat) :
    (observe c latency 0).simulation channel = none ∧
    (observe c latency (clock + 1)).simulation channel =
      some (specifiedSample c channel clock) := by
  simp [observe, pipeline, sample_specification]

theorem zero_processor_latency (c : RegisterValues) (clock : Nat) (channel : Channel) :
    (observe c (fun _ => 0) clock).processor channel =
      some (specifiedSample c channel clock) := by
  simp [observe, pipeline, sample_specification]

theorem register_word_width (c : RegisterValues) (h : RegisterLegal c)
    (channel : Channel) : specifiedWord c channel < 4294967296 := by
  cases channel with
  | app => exact sectionSpec_lt c.app h.1
  | lib => exact sectionSpec_lt c.lib h.2.1
  | user => exact (user_bounds_exact c h).2

theorem source_observation_refines (c : RegisterValues) (legal : RegisterLegal c)
    (latency : ProcessorLatency) (clock : Nat) :
    sourceObservation c latency clock = observe c latency clock := by
  have widths (channel : Channel) (time : Nat) :
      (inputSample c channel time).word < 4294967296 := by
    simp only [inputSample, circuit_word_specification]
    exact register_word_width c legal channel
  have processors :
      (fun channel => softwareRegisterProcessor (inputSample c channel) (latency channel) clock) =
      (fun channel => pipeline (inputSample c channel) (latency channel) clock) := by
    funext channel
    exact (fixed_child_composition _ (widths channel) _ _).1
  have simulations :
      (fun channel => softwareRegisterSimulation (inputSample c channel) clock) =
      (fun channel => pipeline (inputSample c channel) 1 clock) := by
    funext channel
    exact (fixed_child_composition _ (widths channel) (latency channel) clock).2
  simp only [sourceObservation, observe, processors, simulations]

theorem source_run_complete (c : RegisterValues) (legal : RegisterLegal c)
    (latency : ProcessorLatency) (horizon : Nat) :
    sourceRun c latency horizon = specifiedRun c latency horizon := by
  funext clock
  rw [sourceRun, source_observation_refines c legal, observe_complete]
  rfl

theorem channel_identity (c : RegisterValues) (a b : Channel) (i j : Nat)
    (h : specifiedSample c a i = specifiedSample c b j) : a = b ∧ i = j := by
  exact ⟨congrArg Sample.channel h, congrArg Sample.clock h⟩

theorem delivery_unique (c : RegisterValues) (latency : ProcessorLatency)
    (channel : Channel) (event clock : Nat)
    (h : (observe c latency clock).processor channel =
      some (specifiedSample c channel event)) : clock = event + latency channel := by
  rw [processor_output_exact] at h
  split at h
  · rename_i available
    have he := (channel_identity c channel channel (clock - latency channel) event
      (Option.some.inj h)).2
    omega
  · cases h

theorem delivery_order (latency : ProcessorLatency) (channel : Channel) (i j : Nat) :
    i < j ↔ i + latency channel < j + latency channel := by omega

theorem equal_values_preserve_channel_identity (c : RegisterValues) (clock : Nat) :
    specifiedSample c .app clock ≠ specifiedSample c .lib clock := by
  intro h
  have impossible := (channel_identity c .app .lib clock clock h).1
  cases impossible

theorem no_public_stream_or_controls (c : RegisterValues) (latency : ProcessorLatency)
    (clock : Nat) :
    (observe c latency clock).publicOutputs = [] ∧
    publicInputNames = [] ∧ publicOutputNames = [] ∧ publicControlNames = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

inductive CompileError where
  | resolution (failure : ResolveFailure)
  | constantDomain
  deriving DecidableEq

/-- Model-domain validation is explicit and does not claim MATLAB rejects a value. -/
def compile (env : RawEnvironment) : Except CompileError RegisterValues :=
  match resolve env with
  | .error failure => .error (.resolution failure)
  | .ok values => if validateConstants values then .ok values else .error .constantDomain

theorem compile_success_iff (env : RawEnvironment) (values : RegisterValues) :
    compile env = .ok values ↔ resolve env = .ok values ∧ RegisterLegal values := by
  cases hr : resolve env with
  | error failure => simp [compile, hr]
  | ok found =>
      by_cases hv : RegisterLegal found
      · have hb : validateConstants found = true := (constants_validation_complete found).2 hv
        simp [compile, hr, hb]
        intro he
        cases he
        exact hv
      · have hb : validateConstants found = false := by
          simp [validateConstants, hv]
        simp [compile, hr, hb]
        intro he
        cases he
        exact hv

def execute (env : RawEnvironment) (latency : ProcessorLatency) (horizon : Nat) :
    Except CompileError (Fin horizon → Observation) :=
  match compile env with
  | .error failure => .error failure
  | .ok values => .ok (sourceRun values latency horizon)

theorem generated_run_complete (env : RawEnvironment) (values : RegisterValues)
    (resolved : resolve env = .ok values) (legal : RegisterLegal values)
    (latency : ProcessorLatency) (horizon : Nat) :
    execute env latency horizon = .ok (specifiedRun values latency horizon) := by
  have hc := (compile_success_iff env values).2 ⟨resolved, legal⟩
  simp [execute, hc, source_run_complete values legal]

theorem config_domain_complete (env : RawEnvironment) :
    (∃ failure, resolve env = .error failure ∧ compile env = .error (.resolution failure)) ∨
    (∃ values, resolve env = .ok values ∧ ¬RegisterLegal values ∧
      compile env = .error .constantDomain) ∨
    (∃ values, resolve env = .ok values ∧ RegisterLegal values ∧ compile env = .ok values) := by
  cases hr : resolve env with
  | error failure => exact Or.inl ⟨failure, rfl, by simp [compile, hr]⟩
  | ok values =>
      by_cases hl : RegisterLegal values
      · exact Or.inr (Or.inr ⟨values, rfl, hl, (compile_success_iff env values).2 ⟨hr, hl⟩⟩)
      · exact Or.inr (Or.inl ⟨values, rfl, hl, by simp [compile, hr, validateConstants, hl]⟩)

theorem complete_contract (c : RegisterValues) (legal : RegisterLegal c)
    (latency : ProcessorLatency) (horizon : Nat) :
    sourceRun c latency horizon = specifiedRun c latency horizon ∧
    SectionContract c.app (circuitWord c .app) ∧
    SectionContract c.lib (circuitWord c .lib) ∧
    circuitWord c .user = c.user.toNat ∧
    (∀ channel, circuitWord c channel < 4294967296) ∧
    (generatedGraph c).length = 22 ∧ graphWires (generatedGraph c) = sourceWires := by
  refine ⟨source_run_complete c legal latency horizon, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [graph_word_complete]
    exact section_word_complete c.app legal.1
  · rw [graph_word_complete]
    exact section_word_complete c.lib legal.2.1
  · exact graph_word_complete c .user
  · intro channel
    rw [circuit_word_specification]
    exact register_word_width c legal channel


/-- All outcomes of the source resolver and the represented signal graph.
This specification uses the independent resolution relation and arithmetic
register specification. Model Constant-domain rejection is distinct from source
failure, and successful finite traces include each register's full connectivity. -/
def ExecutionContract (env : RawEnvironment) (latency : ProcessorLatency) (horizon : Nat)
    (result : Except CompileError (Fin horizon → Observation)) : Prop :=
  (∃ failure, ResolutionContract env (.error failure) ∧
    result = .error (.resolution failure)) ∨
  (∃ values, ResolutionContract env (.ok values) ∧ ¬RegisterLegal values ∧
    result = .error .constantDomain) ∨
  (∃ values, ResolutionContract env (.ok values) ∧ RegisterLegal values ∧
    result = .ok (specifiedRun values latency horizon) ∧
    SectionContract values.app (circuitWord values .app) ∧
    SectionContract values.lib (circuitWord values .lib) ∧
    circuitWord values .user = values.user.toNat ∧
    (∀ channel, circuitWord values channel < 4294967296) ∧
    (generatedGraph values).length = 22 ∧ graphWires (generatedGraph values) = sourceWires)

/-- No successful-resolution or desired-output premise: every environment is
classified, and every legal successful case produces the exact arbitrary prefix. -/
theorem execution_complete (env : RawEnvironment) (latency : ProcessorLatency) (horizon : Nat) :
    ExecutionContract env latency horizon (execute env latency horizon) := by
  have rawContract := resolution_refines env
  cases hr : resolve env with
  | error failure =>
      rw [hr] at rawContract
      exact Or.inl ⟨failure, rawContract, by simp [execute, compile, hr]⟩
  | ok values =>
      rw [hr] at rawContract
      by_cases legal : RegisterLegal values
      · have circuit := complete_contract values legal latency horizon
        exact Or.inr (Or.inr ⟨values, rawContract, legal,
          generated_run_complete env values hr legal latency horizon,
          circuit.2.1, circuit.2.2.1, circuit.2.2.2.1, circuit.2.2.2.2.1,
          circuit.2.2.2.2.2.1, circuit.2.2.2.2.2.2⟩)
      · exact Or.inr (Or.inl ⟨values, rawContract, legal,
          by simp [execute, compile, hr, validateConstants, legal]⟩)

end Casper.Rcs

namespace Casper.Rcs.Simulink

def platform : Casper.Simulink.PlatformBlock :=
  ⟨"rcs", "revision metadata", "Application, library and user revision registers."⟩

theorem contract (c : RegisterValues) (legal : RegisterLegal c)
    (latency : ProcessorLatency) (horizon : Nat) :
    sourceRun c latency horizon = specifiedRun c latency horizon ∧
    SectionContract c.app (circuitWord c .app) ∧
    SectionContract c.lib (circuitWord c .lib) ∧
    circuitWord c .user = c.user.toNat ∧
    (∀ channel, circuitWord c channel < 4294967296) ∧
    (generatedGraph c).length = 22 ∧ graphWires (generatedGraph c) = sourceWires :=
  complete_contract c legal latency horizon

end Casper.Rcs.Simulink
