import CasperLean.Blocks.BusMaddsubContract

/-! Legal productive representatives for each meaningful resolved class.
The generic useful-operation theorem applies after the constructive adapter
witnesses below. They supplement the unbounded positive-width family and the
independent boundary, arithmetic and control counterexamples. -/
namespace Casper.BusMaddsub

def circuitPresent (p : Params) : Bool :=
  match resolve p with
  | .ok (some _) => true
  | _ => false

theorem circuitPresent_resolves (p : Params) (present : circuitPresent p = true) :
    ∃ r, resolve p = .ok (some r) := by
  cases h : resolve p with
  | error issue => simp [circuitPresent, h] at present
  | ok result =>
      cases result with
      | none => simp [circuitPresent, h] at present
      | some r => exact ⟨r, rfl⟩

def ProductiveClass (p : Params) : Prop :=
  ∃ r : Resolved, ∃ input : Inputs, ∃ t packet,
    resolve p = .ok (some r) ∧ executeData r input t = some packet ∧
    packet.value = .ok ⟨(r.lanes.map Lane.widthOut).sum, 0⟩

theorem productive_class_of_present (p : Params) (present : circuitPresent p = true) :
    ProductiveClass p := by
  obtain ⟨r, resolved⟩ := circuitPresent_resolves p present
  obtain ⟨input, t, packet, output, value⟩ :=
    every_resolved_configuration_productive p r resolved
  exact ⟨r, input, t, packet, resolved, output, value⟩

def controlClassParams (replicateAB replicateC asyncAdd complexA subtract : Bool) : Params :=
  { singletonParams with
    replicateAB := replicateAB, replicateC := replicateC,
    asyncAdd := asyncAdd, cmplxA := complexA,
    operation := if subtract then "Subtraction" else "Addition",
    multLatency := 2, addLatency := 1 }

/-- All 32 combinations of both replication choices, asynchronous/synchronous
addition, complex/real A routing, and addition/subtraction resolve to a
nonempty circuit. The multiplier latency leaves every instantiated stage
nonnegative, including optional replica compensation; the adder is free-running. -/
theorem control_class_configuration (replicateAB replicateC asyncAdd complexA subtract : Bool) :
    circuitPresent (controlClassParams replicateAB replicateC asyncAdd complexA subtract) = true := by
  cases replicateAB <;> cases replicateC <;> cases asyncAdd <;> cases complexA <;>
    cases subtract <;> decide

theorem control_class_productive (replicateAB replicateC asyncAdd complexA subtract : Bool) :
    ProductiveClass (controlClassParams replicateAB replicateC asyncAdd complexA subtract) :=
  productive_class_of_present _
    (control_class_configuration replicateAB replicateC asyncAdd complexA subtract)

/-- Exactly the two quantizers selected by this source's token switch. The
shared arithmetic library also has round-to-even, which this source does not
select and therefore is not a source configuration choice. -/
inductive SourceQuant where
  | truncate
  | roundAway
  deriving DecidableEq, Repr

def quantCode (q : SourceQuant) : Int :=
  match q with
  | .truncate => 0
  | .roundAway => 1

def overflowCode (o : Overflow) : Int :=
  match o with
  | .wrap => 0
  | .saturate => 1
  | .flagError => 2

def numericClassParams (signedA signedB signedC signedOut : Bool)
    (quant : SourceQuant) (overflow : Overflow) : Params :=
  { singletonParams with
    typeA := .scalar (if signedA then 1 else 0),
    typeB := .scalar (if signedB then 1 else 0),
    typeC := .scalar (if signedC then 1 else 0),
    typeOut := .scalar (if signedOut then 1 else 0),
    quantization := .scalar (quantCode quant), overflow := .scalar (overflowCode overflow) }

/-- All input/output signedness combinations and all six quantizer/overflow
combinations have legal circuit representatives, including Flag as error.
The productive zero witness proves actual success in each such class. -/
theorem numeric_class_configuration (signedA signedB signedC signedOut : Bool)
    (quant : SourceQuant) (overflow : Overflow) :
    circuitPresent (numericClassParams signedA signedB signedC signedOut quant overflow) = true := by
  cases signedA <;> cases signedB <;> cases signedC <;> cases signedOut <;>
    cases quant <;> cases overflow <;> decide

theorem numeric_class_productive (signedA signedB signedC signedOut : Bool)
    (quant : SourceQuant) (overflow : Overflow) :
    ProductiveClass (numericClassParams signedA signedB signedC signedOut quant overflow) :=
  productive_class_of_present _
    (numeric_class_configuration signedA signedB signedC signedOut quant overflow)

inductive MultBackend where
  | behavioral
  | embedded
  | standard
  deriving DecidableEq, Repr

inductive AddBackend where
  | behavioral
  | fabric
  | dsp48
  deriving DecidableEq, Repr

def MultBackend.token : MultBackend → String
  | .behavioral => "behavioral HDL"
  | .embedded => "embedded multiplier core"
  | .standard => "standard core"

def AddBackend.token : AddBackend → String
  | .behavioral => "behavioral HDL"
  | .fabric => "fabric core"
  | .dsp48 => "DSP48 core"

def backendClassParams (mult : MultBackend) (add : AddBackend) : Params :=
  { controlClassParams true true true true true with
    multiplierImplementation := mult.token, addImplementation := add.token }

theorem backend_class_configuration (mult : MultBackend) (add : AddBackend) :
    circuitPresent (backendClassParams mult add) = true := by
  cases mult <;> cases add <;> decide

theorem backend_class_productive (mult : MultBackend) (add : AddBackend) :
    ProductiveClass (backendClassParams mult add) :=
  productive_class_of_present _ (backend_class_configuration mult add)

end Casper.BusMaddsub
