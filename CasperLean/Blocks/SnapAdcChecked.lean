import CasperLean.Core.Ports
import CasperLean.Blocks.SnapAdcSchedule

/-!
# Complete resolved Gateway overflow policy and simulation stopping

The third System Generator overflow policy, Flag as error, is a failure of
simulation rather than a third numerical fitting rule. Local checked graph
results retain that failure separately from missing inputs and successful
words. A simulation monitor stops subsequent clock frames after the first
faulting frame. All same-frame faulting lanes are recorded in ascending lane
order; that diagnostic ordering does not claim a vendor evaluation order or
which same-clock side effects occur before a vendor reports its error.
-/

namespace Casper.Blocks.SnapAdc

inductive OverflowPolicy where
  | wrap | saturate | flagError
  deriving DecidableEq, Repr, Inhabited

structure GatewayPolicy where
  quantization : QuantMode
  overflow : OverflowPolicy
  deriving DecidableEq, Repr, Inhabited

abbrev Policies := Lane → GatewayPolicy

/-- Flag as error uses this numerical candidate only after a successful range
check. Its saturated out-of-range candidate is never returned as success. -/
def OverflowPolicy.numeric : OverflowPolicy → OverflowMode
  | .wrap => .wrap
  | .saturate => .saturate
  | .flagError => .saturate

def policySetting (p : Parameters) (policies : Policies) (l : Lane) : GatewaySetting :=
  ⟨selectedWidth p.resolution, (policies l).quantization, (policies l).overflow.numeric⟩

def CodeInRange (w : Width) (z : Int) : Prop := w.lower ≤ z ∧ z ≤ w.upper

def OutsideCodeRange (w : Width) (z : Int) : Prop := z < w.lower ∨ w.upper < z

instance codeInRangeDecidable (w : Width) (z : Int) : Decidable (CodeInRange w z) :=
  inferInstanceAs (Decidable (w.lower ≤ z ∧ z ≤ w.upper))

instance outsideCodeRangeDecidable (w : Width) (z : Int) : Decidable (OutsideCodeRange w z) :=
  inferInstanceAs (Decidable (z < w.lower ∨ w.upper < z))

theorem outside_iff_not_in_range (w : Width) (z : Int) :
    OutsideCodeRange w z ↔ ¬ CodeInRange w z := by
  simp only [OutsideCodeRange, CodeInRange]
  omega

/-- Independent pre-overflow code; this never calls an executable quantizer. -/
def specificationRounded (g : GatewaySetting) (s : Sample) : Int :=
  roundSpec g.quantization (s.mantissa * powerTwo g.width.binPt)
    (powerTwo s.fractionalBits)

theorem quantizedCode_eq_specificationRounded (g : GatewaySetting) (s : Sample) :
    quantizedCode g s = specificationRounded g s :=
  quantizeDiv_eq_roundSpec _ _ _

structure OverflowFault where
  clock : Nat
  lane : Lane
  roundedCode : Int
  width : Width
  deriving DecidableEq, Repr

/-- A local gateway outcome preserves its input identity in both branches. -/
def checkedTransfer (policy : OverflowPolicy) (g : GatewaySetting)
    (s : Tagged Sample) : Except OverflowFault (Tagged Word) :=
  if policy = .flagError ∧ OutsideCodeRange g.width (quantizedCode g s.value) then
    .error ⟨s.clock, s.lane, quantizedCode g s.value, g.width⟩
  else .ok (gatewayTransfer g s)

inductive CheckedCell where
  | analog (sample : Tagged Sample)
  | digital (word : Tagged Word)
  | fault (error : OverflowFault)
  deriving DecidableEq

def transferCell : Except OverflowFault (Tagged Word) → CheckedCell
  | .error f => .fault f
  | .ok w => .digital w

def applyCheckedGateway (policy : OverflowPolicy) (g : GatewaySetting) :
    Option CheckedCell → Option CheckedCell
  | some (.analog s) => some (transferCell (checkedTransfer policy g s))
  | some (.fault f) => some (.fault f)
  | _ => none

/-- The same three-node interpreter, now with an explicit fatal-error cell. -/
def evalCheckedNode (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) : Nat → Node → Option CheckedCell
  | 0, _ => none
  | _ + 1, .input l => (i t l).map (fun s => .analog ⟨t, l, s⟩)
  | n + 1, .gateway l =>
      (sourceDriver (.gateway l)).bind (fun d =>
        applyCheckedGateway (policies l).overflow (policySetting p policies l)
          (evalCheckedNode p policies i t n d))
  | n + 1, .output l =>
      (sourceDriver (.output l)).bind (fun d => evalCheckedNode p policies i t n d)

def asCheckedDigital : Option CheckedCell → Option (Except OverflowFault (Tagged Word))
  | some (.digital w) => some (.ok w)
  | some (.fault f) => some (.error f)
  | _ => none

def checkedOutputAt (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) : Option (Except OverflowFault (Tagged Word)) :=
  asCheckedDigital (evalCheckedNode p policies i t 3 (.output l))

/-- Independent public result: absent input, exact overflow fault, or converted
sample. It uses only the source lane identity and the arithmetic specification. -/
def checkedSpecification (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) : Option (Except OverflowFault (Tagged Word)) :=
  match i t l with
  | none => none
  | some s =>
      if (policies l).overflow = .flagError ∧
          OutsideCodeRange (selectedWidth p.resolution)
            (specificationRounded (policySetting p policies l) s) then
        some (.error ⟨t, l, specificationRounded (policySetting p policies l) s,
          selectedWidth p.resolution⟩)
      else some (.ok ⟨t, l, specificationWord (policySetting p policies l) s⟩)

theorem checkedOutputAt_direct (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) :
    checkedOutputAt p policies i t l = (i t l).map
      (fun s => checkedTransfer (policies l).overflow (policySetting p policies l) ⟨t, l, s⟩) := by
  cases h : i t l with
  | none => simp [checkedOutputAt, evalCheckedNode, sourceDriver, applyCheckedGateway,
      asCheckedDigital, h]
  | some s =>
      simp only [checkedOutputAt, evalCheckedNode, sourceDriver, Option.bind_some,
        h, Option.map_some, applyCheckedGateway]
      unfold checkedTransfer
      split <;> rfl

/-- Complete per-event graph contract, including the Flag as error policy.
There are no environmental or child-correctness premises. A local error is an
observable failure, never missing data or an out-of-range saturated success. -/
theorem complete_simulation_contract (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) :
    checkedOutputAt p policies i t l = checkedSpecification p policies i t l := by
  rw [checkedOutputAt_direct]
  cases h : i t l with
  | none => simp [checkedSpecification, h]
  | some s =>
      simp only [h, Option.map_some, checkedTransfer, checkedSpecification,
        quantizedCode_eq_specificationRounded, gatewayTransfer,
        gateway_refines_specification]
      have hw : (policySetting p policies l).width = selectedWidth p.resolution := rfl
      simp only [hw]
      by_cases hb : (policies l).overflow = .flagError ∧
        OutsideCodeRange (selectedWidth p.resolution)
          (specificationRounded (policySetting p policies l) s) <;> simp [hb]

theorem checked_absent_exact (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) : checkedOutputAt p policies i t l = none ↔ i t l = none := by
  rw [checkedOutputAt_direct]
  cases i t l <;> simp

theorem checked_presence_exact (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) :
    (checkedOutputAt p policies i t l).isSome = (i t l).isSome := by
  rw [checkedOutputAt_direct]
  cases i t l <;> rfl

theorem checked_error_iff (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) (f : OverflowFault) :
    checkedOutputAt p policies i t l = some (.error f) ↔
      ∃ s, i t l = some s ∧ (policies l).overflow = .flagError ∧
        OutsideCodeRange (selectedWidth p.resolution)
          (specificationRounded (policySetting p policies l) s) ∧
        f = ⟨t, l, specificationRounded (policySetting p policies l) s,
          selectedWidth p.resolution⟩ := by
  rw [complete_simulation_contract]
  cases hi : i t l with
  | none => simp [checkedSpecification, hi]
  | some s =>
      by_cases hp : (policies l).overflow = .flagError
      · by_cases hz : OutsideCodeRange (selectedWidth p.resolution)
          (specificationRounded (policySetting p policies l) s) <;>
          simp [checkedSpecification, hi, hp, hz, eq_comm]
      · simp [checkedSpecification, hi, hp]

theorem checked_fault_origin (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) (f : OverflowFault)
    (h : checkedOutputAt p policies i t l = some (.error f)) :
    f.clock = t ∧ f.lane = l ∧ f.width = selectedWidth p.resolution := by
  obtain ⟨s, _, _, _, hf⟩ := (checked_error_iff p policies i t l f).mp h
  rw [hf]
  exact ⟨rfl, rfl, rfl⟩

/-- The input-side condition for successful service is either a numerical
policy or a representable rounded code under Flag as error. -/
theorem checked_successful_delivery (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) (s : Sample) (hi : i t l = some s)
    (hs : (policies l).overflow ≠ .flagError ∨
      CodeInRange (selectedWidth p.resolution)
        (specificationRounded (policySetting p policies l) s)) :
    checkedOutputAt p policies i t l =
      some (.ok ⟨t, l, specificationWord (policySetting p policies l) s⟩) := by
  rw [complete_simulation_contract]
  rcases hs with hp | hr
  · simp [checkedSpecification, hi, hp]
  · have hn : ¬ OutsideCodeRange (selectedWidth p.resolution)
        (specificationRounded (policySetting p policies l) s) := by
      exact fun h => (outside_iff_not_in_range _ _).mp h hr
    simp [checkedSpecification, hi, hn]

theorem checked_success_origin (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) (w : Tagged Word)
    (h : checkedOutputAt p policies i t l = some (.ok w)) :
    w.clock = t ∧ w.lane = l ∧
      ∃ s, i t l = some s ∧ w.value = specificationWord (policySetting p policies l) s := by
  rw [complete_simulation_contract] at h
  cases hi : i t l with
  | none => simp [checkedSpecification, hi] at h
  | some s =>
      by_cases hb : (policies l).overflow = .flagError ∧
        OutsideCodeRange (selectedWidth p.resolution)
          (specificationRounded (policySetting p policies l) s)
      · simp [checkedSpecification, hi, hb] at h
      · have hw : (⟨t, l, specificationWord (policySetting p policies l) s⟩ : Tagged Word) = w := by
          simpa [checkedSpecification, hi, hb] using h
        subst w
        exact ⟨rfl, rfl, s, rfl, rfl⟩

theorem checked_lane_isolation (p : Parameters) (policies : Policies)
    (i j : InputHistory) (t : Nat) (l : Lane) (h : i t l = j t l) :
    checkedOutputAt p policies i t l = checkedOutputAt p policies j t l := by
  rw [checkedOutputAt_direct, checkedOutputAt_direct, h]

def liftGatewayModes (m : GatewayModes) : Policies := fun l =>
  ⟨(m l).quantization, match (m l).overflow with
    | .wrap => .wrap
    | .saturate => .saturate⟩

theorem policySetting_lift (p : Parameters) (m : GatewayModes) (l : Lane) :
    policySetting p (liftGatewayModes m) l = setting p m l := by
  cases h : (m l).overflow <;> simp [policySetting, setting, liftGatewayModes, h,
    OverflowPolicy.numeric]

theorem lifted_policy_not_error (m : GatewayModes) (l : Lane) :
    (liftGatewayModes m l).overflow ≠ .flagError := by
  cases h : (m l).overflow <;> simp [liftGatewayModes, h]

/-- The two numerical-policy model is exactly the successful restriction of
this checked model, with identical words, lanes, clocks and optional values. -/
theorem checked_reduces_to_numeric (p : Parameters) (m : GatewayModes) (i : InputHistory)
    (t : Nat) (l : Lane) :
    checkedOutputAt p (liftGatewayModes m) i t l =
      (outputAt p m i t l).map Except.ok := by
  rw [checkedOutputAt_direct, outputAt_direct]
  cases hi : i t l <;>
    simp [checkedTransfer, lifted_policy_not_error, policySetting_lift,
      gatewayTransfer]

theorem specificationRounded_grid (g : GatewaySetting) (z : Int) :
    specificationRounded g ⟨z, g.width.binPt⟩ = z := by
  rw [← quantizedCode_eq_specificationRounded]
  exact quantizedCode_grid g z

def nonzeroInput (p : Parameters) : InputHistory :=
  constantInput ⟨1, (selectedWidth p.resolution).binPt⟩

/-- Productive nonzero operation for both widths, all six popup combinations,
and every per-lane choice among all nine quantization/overflow policies. -/
theorem checked_nonzero_productive (p : Parameters) (policies : Policies)
    (t : Nat) (l : Lane) :
    checkedOutputAt p policies (nonzeroInput p) t l =
      some (.ok ⟨t, l, specificationWord (policySetting p policies l)
        ⟨1, (selectedWidth p.resolution).binPt⟩⟩) ∧
    (specificationWord (policySetting p policies l)
      ⟨1, (selectedWidth p.resolution).binPt⟩).signedCode = 1 := by
  constructor
  · apply checked_successful_delivery p policies _ t l _ rfl
    right
    have hg := specificationRounded_grid (policySetting p policies l) 1
    change specificationRounded (policySetting p policies l)
      ⟨1, (selectedWidth p.resolution).binPt⟩ = 1 at hg
    rw [hg]
    cases selectedWidth p.resolution <;> decide
  · change gatewaySpecCode (policySetting p policies l)
      ⟨1, (selectedWidth p.resolution).binPt⟩ = 1
    rw [← convertCode_eq_spec]
    exact convert_nonzero (policySetting p policies l)

/-- Detect a fault without identifying it with absence or successful data. -/
def isFault : Option (Except OverflowFault (Tagged Word)) → Bool
  | some (.error _) => true
  | _ => false

theorem isFault_iff (r : Option (Except OverflowFault (Tagged Word))) :
    isFault r = true ↔ ∃ f, r = some (.error f) := by
  cases r with
  | none => simp [isFault]
  | some r => cases r <;> simp [isFault]

/-- Complete same-frame fault-lane diagnostic, ordered only for reproducible
presentation. Vendor error-report ordering is an external boundary. -/
def faultLanes (p : Parameters) (policies : Policies) (i : InputHistory) (t : Nat) : List Lane :=
  (List.finRange 12).filter (fun l => isFault (checkedOutputAt p policies i t l))

def frameFault (p : Parameters) (policies : Policies) (i : InputHistory) (t : Nat) : Bool :=
  (List.finRange 12).any (fun l => isFault (checkedOutputAt p policies i t l))

theorem faultLanes_membership (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) :
    l ∈ faultLanes p policies i t ↔
      ∃ f, checkedOutputAt p policies i t l = some (.error f) := by
  simp [faultLanes, isFault_iff]

theorem frameFault_iff (p : Parameters) (policies : Policies) (i : InputHistory) (t : Nat) :
    frameFault p policies i t = true ↔
      ∃ l f, checkedOutputAt p policies i t l = some (.error f) := by
  simp [frameFault, List.any_eq_true, isFault_iff]

/-- Independent input-side cause of a fatal frame: a present sample in at
least one Flag as error lane rounds outside its selected signed range.
Neither the graph interpreter nor its outputs occur in this predicate. -/
def InputFaultAt (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) : Prop :=
  ∃ l s, i t l = some s ∧ (policies l).overflow = .flagError ∧
    OutsideCodeRange (selectedWidth p.resolution)
      (specificationRounded (policySetting p policies l) s)

/-- Every strictly preceding event-index frame is free of the independently
specified input-side overflow cause. This does not assume a produced output. -/
def InputsSafeBefore (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) : Prop :=
  ∀ k, k < t → ¬ InputFaultAt p policies i k

theorem frameFault_input_iff (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) :
    frameFault p policies i t = true ↔ InputFaultAt p policies i t := by
  rw [frameFault_iff]
  constructor
  · rintro ⟨l, f, hf⟩
    obtain ⟨s, hi, hp, hz, _⟩ := (checked_error_iff p policies i t l f).mp hf
    exact ⟨l, s, hi, hp, hz⟩
  · rintro ⟨l, s, hi, hp, hz⟩
    refine ⟨l, ⟨t, l, specificationRounded (policySetting p policies l) s,
      selectedWidth p.resolution⟩, ?_⟩
    exact (checked_error_iff p policies i t l _).mpr ⟨s, hi, hp, hz, rfl⟩

inductive SimulationState where
  | running
  | failed (firstClock : Nat)
  deriving DecidableEq, Repr

/-- State before clock t. A fault at t makes every strictly later frame stop. -/
def simulationState (p : Parameters) (policies : Policies) (i : InputHistory) :
    Nat → SimulationState
  | 0 => .running
  | t + 1 =>
      match simulationState p policies i t with
      | .failed k => .failed k
      | .running => if frameFault p policies i t then .failed t else .running

/-- Evaluated local results only while simulation is running. On the first
faulting frame, these are the complete same-frame local results, not a claim
about the vendor's partial side-effect scheduling within that frame. -/
def stoppedOutputAt (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) : Option (Except OverflowFault (Tagged Word)) :=
  match simulationState p policies i t with
  | .running => checkedOutputAt p policies i t l
  | .failed _ => none

/-- First fatal diagnostic remains explicit in the monitored execution. -/
def stoppingDiagnostic (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) : Option (List Lane) :=
  match simulationState p policies i t with
  | .failed _ => none
  | .running => if frameFault p policies i t then some (faultLanes p policies i t) else none

theorem simulation_running_iff (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) :
    simulationState p policies i t = .running ↔
      ∀ k, k < t → frameFault p policies i k = false := by
  induction t with
  | zero => simp [simulationState]
  | succ t ih =>
      cases hs : simulationState p policies i t with
      | running =>
          have hp := ih.mp hs
          cases hf : frameFault p policies i t with
          | false =>
              constructor
              · intro _ k hk
                by_cases hkt : k = t
                · simpa [hkt] using hf
                · exact hp k (by omega)
              · intro _
                simp [simulationState, hs, hf]
          | true =>
              constructor
              · intro h
                simp [simulationState, hs, hf] at h
              · intro h
                have h' := h t (by omega)
                simp [hf] at h'
      | failed k =>
          constructor
          · intro h
            simp [simulationState, hs] at h
          · intro h
            have hp : simulationState p policies i t = .running :=
              ih.mpr (fun j hj => h j (by omega))
            simp [hs] at hp

theorem first_fault_stops (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (hp : ∀ k, k < t → frameFault p policies i k = false)
    (hf : frameFault p policies i t = true) :
    simulationState p policies i t = .running ∧
    simulationState p policies i (t + 1) = .failed t ∧
    stoppingDiagnostic p policies i t = some (faultLanes p policies i t) := by
  have hs := (simulation_running_iff p policies i t).mpr hp
  refine ⟨hs, ?_, ?_⟩ <;> simp [simulationState, stoppingDiagnostic, hs, hf]

theorem failed_state_absorbing (p : Parameters) (policies : Policies) (i : InputHistory)
    (t first : Nat) (h : simulationState p policies i t = .failed first) (n : Nat) :
    simulationState p policies i (t + n) = .failed first := by
  induction n with
  | zero => simpa using h
  | succ n ih => simp [simulationState, ih]

theorem failed_state_origin (p : Parameters) (policies : Policies) (i : InputHistory)
    (t first : Nat) (h : simulationState p policies i t = .failed first) :
    first < t ∧ frameFault p policies i first = true ∧
      ∀ k, k < first → frameFault p policies i k = false := by
  induction t with
  | zero => simp [simulationState] at h
  | succ t ih =>
      cases hs : simulationState p policies i t with
      | failed k =>
          have he : k = first := by simpa [simulationState, hs] using h
          subst k
          obtain ⟨hlt, hf, hp⟩ := ih hs
          exact ⟨by omega, hf, hp⟩
      | running =>
          cases hf : frameFault p policies i t with
          | false => simp [simulationState, hs, hf] at h
          | true =>
              have he : t = first := by simpa [simulationState, hs, hf] using h
              subst first
              exact ⟨by omega, hf, (simulation_running_iff p policies i t).mp hs⟩

/-- No local data or error evaluation is delivered after simulation has failed. -/
theorem no_delivery_after_failure (p : Parameters) (policies : Policies) (i : InputHistory)
    (t first n : Nat) (l : Lane)
    (h : simulationState p policies i t = .failed first) :
    stoppedOutputAt p policies i (t + n) l = none := by
  simp [stoppedOutputAt, failed_state_absorbing p policies i t first h n]

theorem no_delivery_after_first_fault (p : Parameters) (policies : Policies)
    (i : InputHistory) (t n : Nat) (l : Lane)
    (hp : ∀ k, k < t → frameFault p policies i k = false)
    (hf : frameFault p policies i t = true) :
    stoppedOutputAt p policies i (t + 1 + n) l = none :=
  no_delivery_after_failure p policies i (t + 1) t n l
    (first_fault_stops p policies i t hp hf).2.1

/-- Running is characterized entirely by the independently specified input
history, rather than by a premise about successful output production. -/
theorem simulation_running_input_iff (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) :
    simulationState p policies i t = .running ↔ InputsSafeBefore p policies i t := by
  rw [simulation_running_iff]
  constructor
  · intro h k hk hf
    have hb := (frameFault_input_iff p policies i k).mpr hf
    rw [h k hk] at hb
    cases hb
  · intro h k hk
    cases hb : frameFault p policies i k with
    | false => rfl
    | true => exact False.elim (h k hk ((frameFault_input_iff p policies i k).mp hb))

/-- The latched stop index is exactly the first input-caused fatal frame,
with no bounded-horizon or output-side correctness premise. -/
theorem simulation_failed_input_iff (p : Parameters) (policies : Policies)
    (i : InputHistory) (t first : Nat) :
    simulationState p policies i t = .failed first ↔
      first < t ∧ InputFaultAt p policies i first ∧
        InputsSafeBefore p policies i first := by
  constructor
  · intro h
    obtain ⟨hlt, hf, hp⟩ := failed_state_origin p policies i t first h
    have hs := (simulation_running_iff p policies i first).mpr hp
    exact ⟨hlt, (frameFault_input_iff p policies i first).mp hf,
      (simulation_running_input_iff p policies i first).mp hs⟩
  · rintro ⟨hlt, hf, hp⟩
    have hs := (simulation_running_input_iff p policies i first).mpr hp
    have hb := (simulation_running_iff p policies i first).mp hs
    have hn := (first_fault_stops p policies i first hb
      ((frameFault_input_iff p policies i first).mpr hf)).2.1
    have ha := failed_state_absorbing p policies i (first + 1) first hn (t - (first + 1))
    have he : first + 1 + (t - (first + 1)) = t := by omega
    simpa only [he] using ha

theorem stopped_output_when_inputs_safe (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) (h : InputsSafeBefore p policies i t) :
    stoppedOutputAt p policies i t l = checkedSpecification p policies i t l := by
  have hs := (simulation_running_input_iff p policies i t).mpr h
  simp only [stoppedOutputAt, hs]
  exact complete_simulation_contract p policies i t l

theorem stopped_output_when_inputs_unsafe (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) (h : ¬ InputsSafeBefore p policies i t) :
    stoppedOutputAt p policies i t l = none := by
  cases hs : simulationState p policies i t with
  | running => exact False.elim (h ((simulation_running_input_iff p policies i t).mp hs))
  | failed first => simp [stoppedOutputAt, hs]

/-- Complete execution contract: local graph behavior, global running/first
failure state, and suppression after failure all follow from independent
input-side predicates. Every configuration, policy, history, frame, and lane
is quantified without an assumption about output behavior. -/
theorem complete_execution_contract (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) :
    checkedOutputAt p policies i t l = checkedSpecification p policies i t l ∧
    (simulationState p policies i t = .running ↔ InputsSafeBefore p policies i t) ∧
    (∀ first, simulationState p policies i t = .failed first ↔
      first < t ∧ InputFaultAt p policies i first ∧ InputsSafeBefore p policies i first) ∧
    (InputsSafeBefore p policies i t →
      stoppedOutputAt p policies i t l = checkedSpecification p policies i t l) ∧
    (¬ InputsSafeBefore p policies i t → stoppedOutputAt p policies i t l = none) :=
  ⟨complete_simulation_contract p policies i t l,
    simulation_running_input_iff p policies i t,
    fun first => simulation_failed_input_iff p policies i t first,
    stopped_output_when_inputs_safe p policies i t l,
    stopped_output_when_inputs_unsafe p policies i t l⟩

theorem checked_nonzero_never_faults (p : Parameters) (policies : Policies) (t : Nat) :
    frameFault p policies (nonzeroInput p) t = false := by
  cases hf : frameFault p policies (nonzeroInput p) t with
  | false => rfl
  | true =>
      obtain ⟨l, f, he⟩ := (frameFault_iff p policies (nonzeroInput p) t).mp hf
      rw [(checked_nonzero_productive p policies t l).1] at he
      cases he

/-- Arbitrarily long productive operation exists for every configuration and
all nine resolved Gateway policy choices, including Flag as error. -/
theorem unbounded_nonzero_operation (p : Parameters) (policies : Policies)
    (t : Nat) (l : Lane) :
    simulationState p policies (nonzeroInput p) t = .running ∧
    stoppedOutputAt p policies (nonzeroInput p) t l =
      some (.ok ⟨t, l, specificationWord (policySetting p policies l)
        ⟨1, (selectedWidth p.resolution).binPt⟩⟩) := by
  have hs : simulationState p policies (nonzeroInput p) t = .running :=
    (simulation_running_iff p policies (nonzeroInput p) t).mpr
      (fun k _ => checked_nonzero_never_faults p policies k)
  refine ⟨hs, ?_⟩
  simp only [stoppedOutputAt, hs]
  exact (checked_nonzero_productive p policies t l).1

/-- Retiming preserves explicit failures as well as successful words. -/
def retimeChecked {Time : Type} (schedule : SamplingSchedule Time) :
    Except OverflowFault (Tagged Word) →
      Except (Timed Time OverflowFault) (Timed Time Word)
  | .error f => .error ⟨schedule f.lane f.clock, f.clock, f.lane, f⟩
  | .ok w => .ok (retime schedule w)

def scheduledCheckedOutputAt {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) :
    Option (Except (Timed Time OverflowFault) (Timed Time Word)) :=
  (checkedOutputAt p policies (sampleTimeline input schedule) event lane).map
    (retimeChecked schedule)

def scheduledCheckedSpecification {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) :
    Option (Except (Timed Time OverflowFault) (Timed Time Word)) :=
  match input (schedule lane event) lane with
  | none => none
  | some s =>
      if (policies lane).overflow = .flagError ∧
          OutsideCodeRange (selectedWidth p.resolution)
            (specificationRounded (policySetting p policies lane) s) then
        some (.error ⟨schedule lane event, event, lane,
          ⟨event, lane, specificationRounded (policySetting p policies lane) s,
            selectedWidth p.resolution⟩⟩)
      else some (.ok ⟨schedule lane event, event, lane,
        specificationWord (policySetting p policies lane) s⟩)

/-- Every resolved per-lane schedule has exact sampling-event identity and
zero processing latency for successful words and error diagnostics alike. -/
theorem scheduled_complete_contract {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) :
    scheduledCheckedOutputAt p policies input schedule event lane =
      scheduledCheckedSpecification p policies input schedule event lane := by
  unfold scheduledCheckedOutputAt
  rw [complete_simulation_contract]
  cases h : input (schedule lane event) lane with
  | none => simp [checkedSpecification, sampleTimeline, h, scheduledCheckedSpecification]
  | some s =>
      simp only [checkedSpecification, sampleTimeline, h, scheduledCheckedSpecification]
      split <;> rfl

/-- Stopping here uses abstract event-index frame grouping across lanes.
For arbitrary per-lane schedules this is not a chronological global halt:
that interpretation requires shared increasing timestamps or an externally
resolved global event ordering. The local scheduled contract has no such
restriction and retains each lane's actual supplied timestamp. -/
def scheduledStoppedOutputAt {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) :
    Option (Except (Timed Time OverflowFault) (Timed Time Word)) :=
  (stoppedOutputAt p policies (sampleTimeline input schedule) event lane).map
    (retimeChecked schedule)

theorem scheduled_no_delivery_after_failure {Time : Type} (p : Parameters)
    (policies : Policies) (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event first offset : Nat) (lane : Lane)
    (h : simulationState p policies (sampleTimeline input schedule) event = .failed first) :
    scheduledStoppedOutputAt p policies input schedule (event + offset) lane = none := by
  unfold scheduledStoppedOutputAt
  rw [no_delivery_after_failure p policies (sampleTimeline input schedule) event first offset lane h]
  rfl

def flagPolicies : Policies := fun _ => ⟨.roundInf, .flagError⟩
def saturatePolicies : Policies := fun _ => ⟨.roundInf, .saturate⟩
def wrapPolicies : Policies := fun _ => ⟨.roundInf, .wrap⟩
def firstLane : Lane := ⟨0, by decide⟩

theorem positive_overflow_policy_witness :
    checkedOutputAt maskDefaults flagPolicies (constantInput ⟨1, 0⟩) 5 firstLane =
      some (.error ⟨5, firstLane, 128, .w8⟩) ∧
    checkedOutputAt maskDefaults saturatePolicies (constantInput ⟨1, 0⟩) 5 firstLane =
      some (.ok ⟨5, firstLane, ⟨127, 127, 8, 7⟩⟩) ∧
    checkedOutputAt maskDefaults wrapPolicies (constantInput ⟨1, 0⟩) 5 firstLane =
      some (.ok ⟨5, firstLane, ⟨-128, 128, 8, 7⟩⟩) := ⟨rfl, rfl, rfl⟩

theorem negative_overflow_policy_witness :
    checkedOutputAt maskDefaults flagPolicies (constantInput ⟨-2, 0⟩) 3 firstLane =
      some (.error ⟨3, firstLane, -256, .w8⟩) ∧
    checkedOutputAt maskDefaults saturatePolicies (constantInput ⟨-2, 0⟩) 3 firstLane =
      some (.ok ⟨3, firstLane, ⟨-128, 128, 8, 7⟩⟩) ∧
    checkedOutputAt maskDefaults wrapPolicies (constantInput ⟨-2, 0⟩) 3 firstLane =
      some (.ok ⟨3, firstLane, ⟨0, 0, 8, 7⟩⟩) := ⟨rfl, rfl, rfl⟩

theorem fatal_error_stops_witness :
    simulationState maskDefaults flagPolicies (constantInput ⟨1, 0⟩) 1 = .failed 0 ∧
    stoppedOutputAt maskDefaults flagPolicies (constantInput ⟨1, 0⟩) 1 firstLane = none ∧
    faultLanes maskDefaults flagPolicies (constantInput ⟨1, 0⟩) 0 = List.finRange 12 := by decide

/-! ## Complete checked execution of the repaired source graph -/

/-- The checked stage uses the Q1.11 candidate in the twelve-bit branch,
before overflow fitting; the other branch is the direct gateway component. -/
def fixedCheckedTransfer (p : Parameters) (policy : OverflowPolicy)
    (g : GatewaySetting) (s : Tagged Sample) : Except OverflowFault (Tagged Word) :=
  let z := if isTwelveResolution p then rawTwelveCode g.quantization s.value
    else quantizedCode g s.value
  let w := if isTwelveResolution p then Width.w16 else g.width
  if policy = .flagError ∧ OutsideCodeRange w z then
    .error ⟨s.clock, s.lane, z, w⟩
  else .ok ⟨s.clock, s.lane, fixedGatewayWord p g s.value⟩

def applyFixedCheckedGateway (p : Parameters) (policy : OverflowPolicy)
    (g : GatewaySetting) : Option CheckedCell → Option CheckedCell
  | some (.analog s) => some (transferCell (fixedCheckedTransfer p policy g s))
  | some (.fault f) => some (.fault f)
  | _ => none

def applyCheckedClip : Option CheckedCell → Option CheckedCell
  | some (.analog s) => some (.analog ⟨s.clock, s.lane, clipTwelve s.value⟩)
  | some (.fault f) => some (.fault f)
  | _ => none

def applyCheckedTwelveConvert : Option CheckedCell → Option CheckedCell
  | some (.digital w) => some (.digital ⟨w.clock, w.lane, convertTwelveWord w.value⟩)
  | some (.fault f) => some (.fault f)
  | _ => none

def evalFixedCheckedNode (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) : Nat → FixedNode → Option CheckedCell
  | 0, _ => none
  | _ + 1, .input l => (i t l).map (fun s => .analog ⟨t, l, s⟩)
  | n + 1, .simDouble l =>
      (fixedDriver p (.simDouble l)).bind (fun d => evalFixedCheckedNode p policies i t n d)
  | n + 1, .clip l =>
      (fixedDriver p (.clip l)).bind (fun d => applyCheckedClip (evalFixedCheckedNode p policies i t n d))
  | n + 1, .gateway l =>
      (fixedDriver p (.gateway l)).bind (fun d =>
        applyFixedCheckedGateway p (policies l).overflow (policySetting p policies l)
          (evalFixedCheckedNode p policies i t n d))
  | n + 1, .convert l =>
      (fixedDriver p (.convert l)).bind (fun d =>
        applyCheckedTwelveConvert (evalFixedCheckedNode p policies i t n d))
  | n + 1, .output l =>
      (fixedDriver p (.output l)).bind (fun d => evalFixedCheckedNode p policies i t n d)

def fixedCheckedOutputAt (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) : Option (Except OverflowFault (Tagged Word)) :=
  asCheckedDigital (evalFixedCheckedNode p policies i t 6 (.output l))

/-- An independent source specification. The twelve-bit branch cannot overflow
its sixteen-bit gateway after the mandatory clipping; other resolutions retain
the fully specified resolved error policy. -/
def fixedCheckedSpecification (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) : Option (Except OverflowFault (Tagged Word)) :=
  if p.resolution = .finite 12 then
    (i t l).map (fun s => .ok ⟨t, l, fixedSpecificationWord p (policySetting p policies l) s⟩)
  else checkedSpecification p policies i t l

theorem fixed_checked_clipped_safe (p : Parameters) (policy : OverflowPolicy)
    (g : GatewaySetting) (s : Sample) (t : Nat) (l : Lane)
    (h : isTwelveResolution p = true) :
    fixedCheckedTransfer p policy g ⟨t, l, clipTwelve s⟩ =
      .ok ⟨t, l, rawTwelveWord g (clipTwelve s)⟩ := by
  have hb := clipped_gateway_in_storage_range g.quantization s
  have hn : ¬ OutsideCodeRange .w16 (rawTwelveCode g.quantization (clipTwelve s)) := by
    unfold OutsideCodeRange
    omega
  simp [fixedCheckedTransfer, h, hn, fixedGatewayWord]

theorem fixed_checked_non_twelve_component (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) (hb : isTwelveResolution p = false) :
    fixedCheckedOutputAt p policies i t l = checkedOutputAt p policies i t l := by
  rw [checkedOutputAt_direct]
  cases hi : i t l with
  | none => simp [fixedCheckedOutputAt, evalFixedCheckedNode, fixedDriver, hb, hi,
      applyFixedCheckedGateway, asCheckedDigital]
  | some s =>
      by_cases he : (policies l).overflow = .flagError ∧
        OutsideCodeRange (policySetting p policies l).width
          (quantizedCode (policySetting p policies l) s) <;>
        simp [fixedCheckedOutputAt, evalFixedCheckedNode, fixedDriver, hb, hi,
          applyFixedCheckedGateway, fixedCheckedTransfer, fixedGatewayWord,
          checkedTransfer, gatewayTransfer, transferCell, asCheckedDigital, he]

theorem fixed_checked_twelve_direct (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) (hb : isTwelveResolution p = true) :
    fixedCheckedOutputAt p policies i t l = (i t l).map (fun s =>
      .ok ⟨t, l, ⟨twelveOutputCode (policies l).quantization s,
        encodeBits .w16 (twelveOutputCode (policies l).quantization s), 16, 15⟩⟩) := by
  cases hi : i t l <;>
    simp [fixedCheckedOutputAt, evalFixedCheckedNode, fixedDriver, hb, hi,
      applyFixedCheckedGateway, applyCheckedClip, applyCheckedTwelveConvert,
      fixed_checked_clipped_safe p _ _ _ t l hb, transferCell, asCheckedDigital,
      twelve_pipeline_word, policySetting]

/-- Every source node is interpreted, with an exact independent result for
absent events, successful events, and every Flag as error event. -/
theorem fixed_complete_simulation_contract (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) :
    fixedCheckedOutputAt p policies i t l = fixedCheckedSpecification p policies i t l := by
  by_cases hr : p.resolution = .finite 12
  · have hb : isTwelveResolution p = true := by simp [isTwelveResolution, hr]
    rw [fixed_checked_twelve_direct p policies i t l hb]
    simp [fixedCheckedSpecification, hr, fixedSpecificationWord,
      twelve_output_refines_spec, encodeBits, Width.modulus, Width.bits, powerTwo, policySetting]
  · have hb : isTwelveResolution p = false := by simp [isTwelveResolution, hr]
    rw [fixed_checked_non_twelve_component p policies i t l hb]
    simp [fixedCheckedSpecification, hr, complete_simulation_contract]

theorem fixed_checked_presence_exact (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) :
    (fixedCheckedOutputAt p policies i t l).isSome = (i t l).isSome := by
  rw [fixed_complete_simulation_contract]
  by_cases hr : p.resolution = .finite 12
  · simp [fixedCheckedSpecification, hr]
  · simpa [fixedCheckedSpecification, hr, ← complete_simulation_contract] using
      checked_presence_exact p policies i t l

theorem fixed_checked_error_iff (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) (f : OverflowFault) :
    fixedCheckedOutputAt p policies i t l = some (.error f) ↔
      p.resolution ≠ .finite 12 ∧ ∃ s, i t l = some s ∧
        (policies l).overflow = .flagError ∧
        OutsideCodeRange (selectedWidth p.resolution)
          (specificationRounded (policySetting p policies l) s) ∧
        f = ⟨t, l, specificationRounded (policySetting p policies l) s,
          selectedWidth p.resolution⟩ := by
  by_cases hr : p.resolution = .finite 12
  · rw [fixed_complete_simulation_contract]
    cases hi : i t l <;> simp [fixedCheckedSpecification, hr, hi]
  · have hb : isTwelveResolution p = false := by simp [isTwelveResolution, hr]
    rw [fixed_checked_non_twelve_component p policies i t l hb]
    simp [hr, checked_error_iff]

theorem fixed_twelve_never_errors (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) (hr : p.resolution = .finite 12) :
    ¬ ∃ f, fixedCheckedOutputAt p policies i t l = some (.error f) := by
  rintro ⟨f, hf⟩
  exact (fixed_checked_error_iff p policies i t l f).mp hf |>.1 hr

theorem fixed_checked_twelve_delivery (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) (z : Int) (hr : p.resolution = .finite 12)
    (hl : -2048 ≤ z) (hu : z ≤ 2047) (hi : i t l = some ⟨z, 11⟩) :
    fixedCheckedOutputAt p policies i t l =
      some (.ok ⟨t, l, ⟨16 * z, encodeBits .w16 (16 * z), 16, 15⟩⟩) := by
  have hb : isTwelveResolution p = true := by simp [isTwelveResolution, hr]
  rw [fixed_checked_twelve_direct p policies i t l hb]
  simp [hi, (fixed_twelve_grid_contract (policies l).quantization z hl hu).2]

def fixedFaultLanes (p : Parameters) (policies : Policies) (i : InputHistory) (t : Nat) : List Lane :=
  (List.finRange 12).filter (fun l => isFault (fixedCheckedOutputAt p policies i t l))

def fixedFrameFault (p : Parameters) (policies : Policies) (i : InputHistory) (t : Nat) : Bool :=
  (List.finRange 12).any (fun l => isFault (fixedCheckedOutputAt p policies i t l))

theorem fixed_faultLanes_membership (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) :
    l ∈ fixedFaultLanes p policies i t ↔
      ∃ f, fixedCheckedOutputAt p policies i t l = some (.error f) := by
  simp [fixedFaultLanes, isFault_iff]

theorem fixed_frameFault_iff (p : Parameters) (policies : Policies) (i : InputHistory) (t : Nat) :
    fixedFrameFault p policies i t = true ↔
      ∃ l f, fixedCheckedOutputAt p policies i t l = some (.error f) := by
  simp [fixedFrameFault, List.any_eq_true, isFault_iff]

/-- Independent input-side cause of a fatal frame: a present sample in at
least one Flag as error lane rounds outside its selected signed range.
Neither the graph interpreter nor its outputs occur in this predicate. -/
def FixedInputFaultAt (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) : Prop :=
  p.resolution ≠ .finite 12 ∧ ∃ l s, i t l = some s ∧ (policies l).overflow = .flagError ∧
    OutsideCodeRange (selectedWidth p.resolution)
      (specificationRounded (policySetting p policies l) s)

/-- Every strictly preceding event-index frame is free of the independently
specified input-side overflow cause. This does not assume a produced output. -/
def FixedInputsSafeBefore (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) : Prop :=
  ∀ k, k < t → ¬ FixedInputFaultAt p policies i k

theorem fixed_frameFault_input_iff (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) :
    fixedFrameFault p policies i t = true ↔ FixedInputFaultAt p policies i t := by
  rw [fixed_frameFault_iff]
  constructor
  · rintro ⟨l, f, hf⟩
    obtain ⟨hr, s, hi, hp, hz, _⟩ := (fixed_checked_error_iff p policies i t l f).mp hf
    exact ⟨hr, l, s, hi, hp, hz⟩
  · rintro ⟨hr, l, s, hi, hp, hz⟩
    refine ⟨l, ⟨t, l, specificationRounded (policySetting p policies l) s,
      selectedWidth p.resolution⟩, ?_⟩
    exact (fixed_checked_error_iff p policies i t l _).mpr ⟨hr, s, hi, hp, hz, rfl⟩

/-- State before clock t. A fault at t makes every strictly later frame stop. -/
def fixedSimulationState (p : Parameters) (policies : Policies) (i : InputHistory) :
    Nat → SimulationState
  | 0 => .running
  | t + 1 =>
      match fixedSimulationState p policies i t with
      | .failed k => .failed k
      | .running => if fixedFrameFault p policies i t then .failed t else .running

/-- Evaluated local results only while simulation is running. On the first
faulting frame, these are the complete same-frame local results, not a claim
about the vendor's partial side-effect scheduling within that frame. -/
def fixedStoppedOutputAt (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) : Option (Except OverflowFault (Tagged Word)) :=
  match fixedSimulationState p policies i t with
  | .running => fixedCheckedOutputAt p policies i t l
  | .failed _ => none

/-- First fatal diagnostic remains explicit in the monitored execution. -/
def fixedStoppingDiagnostic (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) : Option (List Lane) :=
  match fixedSimulationState p policies i t with
  | .failed _ => none
  | .running => if fixedFrameFault p policies i t then some (fixedFaultLanes p policies i t) else none

theorem fixed_simulation_running_iff (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) :
    fixedSimulationState p policies i t = .running ↔
      ∀ k, k < t → fixedFrameFault p policies i k = false := by
  induction t with
  | zero => simp [fixedSimulationState]
  | succ t ih =>
      cases hs : fixedSimulationState p policies i t with
      | running =>
          have hp := ih.mp hs
          cases hf : fixedFrameFault p policies i t with
          | false =>
              constructor
              · intro _ k hk
                by_cases hkt : k = t
                · simpa [hkt] using hf
                · exact hp k (by omega)
              · intro _
                simp [fixedSimulationState, hs, hf]
          | true =>
              constructor
              · intro h
                simp [fixedSimulationState, hs, hf] at h
              · intro h
                have h' := h t (by omega)
                simp [hf] at h'
      | failed k =>
          constructor
          · intro h
            simp [fixedSimulationState, hs] at h
          · intro h
            have hp : fixedSimulationState p policies i t = .running :=
              ih.mpr (fun j hj => h j (by omega))
            simp [hs] at hp

theorem fixed_first_fault_stops (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (hp : ∀ k, k < t → fixedFrameFault p policies i k = false)
    (hf : fixedFrameFault p policies i t = true) :
    fixedSimulationState p policies i t = .running ∧
    fixedSimulationState p policies i (t + 1) = .failed t ∧
    fixedStoppingDiagnostic p policies i t = some (fixedFaultLanes p policies i t) := by
  have hs := (fixed_simulation_running_iff p policies i t).mpr hp
  refine ⟨hs, ?_, ?_⟩ <;> simp [fixedSimulationState, fixedStoppingDiagnostic, hs, hf]

theorem fixed_failed_state_absorbing (p : Parameters) (policies : Policies) (i : InputHistory)
    (t first : Nat) (h : fixedSimulationState p policies i t = .failed first) (n : Nat) :
    fixedSimulationState p policies i (t + n) = .failed first := by
  induction n with
  | zero => simpa using h
  | succ n ih => simp [fixedSimulationState, ih]

theorem fixed_failed_state_origin (p : Parameters) (policies : Policies) (i : InputHistory)
    (t first : Nat) (h : fixedSimulationState p policies i t = .failed first) :
    first < t ∧ fixedFrameFault p policies i first = true ∧
      ∀ k, k < first → fixedFrameFault p policies i k = false := by
  induction t with
  | zero => simp [fixedSimulationState] at h
  | succ t ih =>
      cases hs : fixedSimulationState p policies i t with
      | failed k =>
          have he : k = first := by simpa [fixedSimulationState, hs] using h
          subst k
          obtain ⟨hlt, hf, hp⟩ := ih hs
          exact ⟨by omega, hf, hp⟩
      | running =>
          cases hf : fixedFrameFault p policies i t with
          | false => simp [fixedSimulationState, hs, hf] at h
          | true =>
              have he : t = first := by simpa [fixedSimulationState, hs, hf] using h
              subst first
              exact ⟨by omega, hf, (fixed_simulation_running_iff p policies i t).mp hs⟩

/-- No local data or error evaluation is delivered after simulation has failed. -/
theorem fixed_no_delivery_after_failure (p : Parameters) (policies : Policies) (i : InputHistory)
    (t first n : Nat) (l : Lane)
    (h : fixedSimulationState p policies i t = .failed first) :
    fixedStoppedOutputAt p policies i (t + n) l = none := by
  simp [fixedStoppedOutputAt, fixed_failed_state_absorbing p policies i t first h n]

theorem fixed_no_delivery_after_first_fault (p : Parameters) (policies : Policies)
    (i : InputHistory) (t n : Nat) (l : Lane)
    (hp : ∀ k, k < t → fixedFrameFault p policies i k = false)
    (hf : fixedFrameFault p policies i t = true) :
    fixedStoppedOutputAt p policies i (t + 1 + n) l = none :=
  fixed_no_delivery_after_failure p policies i (t + 1) t n l
    (fixed_first_fault_stops p policies i t hp hf).2.1

/-- Running is characterized entirely by the independently specified input
history, rather than by a premise about successful output production. -/
theorem fixed_simulation_running_input_iff (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) :
    fixedSimulationState p policies i t = .running ↔ FixedInputsSafeBefore p policies i t := by
  rw [fixed_simulation_running_iff]
  constructor
  · intro h k hk hf
    have hb := (fixed_frameFault_input_iff p policies i k).mpr hf
    rw [h k hk] at hb
    cases hb
  · intro h k hk
    cases hb : fixedFrameFault p policies i k with
    | false => rfl
    | true => exact False.elim (h k hk ((fixed_frameFault_input_iff p policies i k).mp hb))

/-- The latched stop index is exactly the first input-caused fatal frame,
with no bounded-horizon or output-side correctness premise. -/
theorem fixed_simulation_failed_input_iff (p : Parameters) (policies : Policies)
    (i : InputHistory) (t first : Nat) :
    fixedSimulationState p policies i t = .failed first ↔
      first < t ∧ FixedInputFaultAt p policies i first ∧
        FixedInputsSafeBefore p policies i first := by
  constructor
  · intro h
    obtain ⟨hlt, hf, hp⟩ := fixed_failed_state_origin p policies i t first h
    have hs := (fixed_simulation_running_iff p policies i first).mpr hp
    exact ⟨hlt, (fixed_frameFault_input_iff p policies i first).mp hf,
      (fixed_simulation_running_input_iff p policies i first).mp hs⟩
  · rintro ⟨hlt, hf, hp⟩
    have hs := (fixed_simulation_running_input_iff p policies i first).mpr hp
    have hb := (fixed_simulation_running_iff p policies i first).mp hs
    have hn := (fixed_first_fault_stops p policies i first hb
      ((fixed_frameFault_input_iff p policies i first).mpr hf)).2.1
    have ha := fixed_failed_state_absorbing p policies i (first + 1) first hn (t - (first + 1))
    have he : first + 1 + (t - (first + 1)) = t := by omega
    simpa only [he] using ha

theorem fixed_stopped_output_when_inputs_safe (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) (h : FixedInputsSafeBefore p policies i t) :
    fixedStoppedOutputAt p policies i t l = fixedCheckedSpecification p policies i t l := by
  have hs := (fixed_simulation_running_input_iff p policies i t).mpr h
  simp only [fixedStoppedOutputAt, hs]
  exact fixed_complete_simulation_contract p policies i t l

theorem fixed_stopped_output_when_inputs_unsafe (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) (h : ¬ FixedInputsSafeBefore p policies i t) :
    fixedStoppedOutputAt p policies i t l = none := by
  cases hs : fixedSimulationState p policies i t with
  | running => exact False.elim (h ((fixed_simulation_running_input_iff p policies i t).mp hs))
  | failed first => simp [fixedStoppedOutputAt, hs]

/-- Complete execution contract: local graph behavior, global running/first
failure state, and suppression after failure all follow from independent
input-side predicates. Every configuration, policy, history, frame, and lane
is quantified without an assumption about output behavior. -/
theorem fixed_complete_execution_contract (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (l : Lane) :
    fixedCheckedOutputAt p policies i t l = fixedCheckedSpecification p policies i t l ∧
    (fixedSimulationState p policies i t = .running ↔ FixedInputsSafeBefore p policies i t) ∧
    (∀ first, fixedSimulationState p policies i t = .failed first ↔
      first < t ∧ FixedInputFaultAt p policies i first ∧ FixedInputsSafeBefore p policies i first) ∧
    (FixedInputsSafeBefore p policies i t →
      fixedStoppedOutputAt p policies i t l = fixedCheckedSpecification p policies i t l) ∧
    (¬ FixedInputsSafeBefore p policies i t → fixedStoppedOutputAt p policies i t l = none) :=
  ⟨fixed_complete_simulation_contract p policies i t l,
    fixed_simulation_running_input_iff p policies i t,
    fun first => fixed_simulation_failed_input_iff p policies i t first,
    fixed_stopped_output_when_inputs_safe p policies i t l,
    fixed_stopped_output_when_inputs_unsafe p policies i t l⟩


/-- One physical positive LSB in twelve-bit mode, one output LSB otherwise. -/
def fixedNonzeroSample (p : Parameters) : Sample :=
  if isTwelveResolution p then ⟨1, 11⟩ else ⟨1, (selectedWidth p.resolution).binPt⟩

def fixedNonzeroInput (p : Parameters) : InputHistory := constantInput (fixedNonzeroSample p)

theorem fixed_checked_nonzero_productive (p : Parameters) (policies : Policies)
    (t : Nat) (l : Lane) :
    fixedCheckedOutputAt p policies (fixedNonzeroInput p) t l =
      some (.ok ⟨t, l, fixedSpecificationWord p (policySetting p policies l)
        (fixedNonzeroSample p)⟩) ∧
    (fixedSpecificationWord p (policySetting p policies l) (fixedNonzeroSample p)).signedCode =
      (if isTwelveResolution p then 16 else 1) := by
  by_cases hr : p.resolution = .finite 12
  · have hb : isTwelveResolution p = true := by simp [isTwelveResolution, hr]
    have hz : twelveOutputSpec (policies l).quantization ⟨1, 11⟩ = 16 := by
      rw [← twelve_output_refines_spec]
      exact (fixed_twelve_grid_contract _ 1 (by decide) (by decide)).2
    rw [fixed_complete_simulation_contract]
    simp [fixedCheckedSpecification, fixedNonzeroSample, fixedNonzeroInput,
      constantInput, fixedSpecificationWord, policySetting, hb, hr, hz]
  · have hb : isTwelveResolution p = false := by simp [isTwelveResolution, hr]
    rw [fixed_checked_non_twelve_component p policies _ t l hb]
    simpa [fixedNonzeroSample, fixedNonzeroInput, fixedSpecificationWord, hb, hr,
      nonzeroInput] using checked_nonzero_productive p policies t l

theorem fixed_nonzero_never_faults (p : Parameters) (policies : Policies) (t : Nat) :
    fixedFrameFault p policies (fixedNonzeroInput p) t = false := by
  cases hf : fixedFrameFault p policies (fixedNonzeroInput p) t with
  | false => rfl
  | true =>
      obtain ⟨l, f, he⟩ := (fixed_frameFault_iff p policies (fixedNonzeroInput p) t).mp hf
      rw [(fixed_checked_nonzero_productive p policies t l).1] at he
      cases he

theorem fixed_unbounded_nonzero_operation (p : Parameters) (policies : Policies)
    (t : Nat) (l : Lane) :
    fixedSimulationState p policies (fixedNonzeroInput p) t = .running ∧
    fixedStoppedOutputAt p policies (fixedNonzeroInput p) t l =
      some (.ok ⟨t, l, fixedSpecificationWord p (policySetting p policies l)
        (fixedNonzeroSample p)⟩) := by
  have hs : fixedSimulationState p policies (fixedNonzeroInput p) t = .running :=
    (fixed_simulation_running_iff p policies (fixedNonzeroInput p) t).mpr
      (fun k _ => fixed_nonzero_never_faults p policies k)
  refine ⟨hs, ?_⟩
  simp only [fixedStoppedOutputAt, hs]
  exact (fixed_checked_nonzero_productive p policies t l).1

/-- Mandatory clipping also keeps every arbitrary twelve-bit simulation history
running under every resolved policy, including Flag as error. -/
theorem fixed_twelve_all_histories_running (p : Parameters) (policies : Policies)
    (i : InputHistory) (t : Nat) (hr : p.resolution = .finite 12) :
    fixedSimulationState p policies i t = .running := by
  apply (fixed_simulation_running_input_iff p policies i t).mpr
  intro k _ h
  exact h.1 hr

def fixedScheduledCheckedOutputAt {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) :
    Option (Except (Timed Time OverflowFault) (Timed Time Word)) :=
  (fixedCheckedOutputAt p policies (sampleTimeline input schedule) event lane).map
    (retimeChecked schedule)

/-- Timestamped independent repaired arithmetic and failure specification. -/
def fixedScheduledCheckedSpecification {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) :
    Option (Except (Timed Time OverflowFault) (Timed Time Word)) :=
  if p.resolution = .finite 12 then
    match input (schedule lane event) lane with
    | none => none
    | some s => some (.ok ⟨schedule lane event, event, lane,
        fixedSpecificationWord p (policySetting p policies lane) s⟩)
  else scheduledCheckedSpecification p policies input schedule event lane

theorem fixed_scheduled_complete_contract {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) :
    fixedScheduledCheckedOutputAt p policies input schedule event lane =
      fixedScheduledCheckedSpecification p policies input schedule event lane := by
  unfold fixedScheduledCheckedOutputAt
  by_cases hr : p.resolution = .finite 12
  · rw [fixed_complete_simulation_contract]
    cases h : input (schedule lane event) lane <;>
      simp [fixedCheckedSpecification, fixedScheduledCheckedSpecification, sampleTimeline,
        retimeChecked, retime, hr, h]
  · have hb : isTwelveResolution p = false := by simp [isTwelveResolution, hr]
    rw [fixed_checked_non_twelve_component p policies _ event lane hb]
    simpa [fixedScheduledCheckedSpecification, hr, scheduledCheckedOutputAt] using
      scheduled_complete_contract p policies input schedule event lane

/-- The monitor groups lanes by supplied event index. A chronological global
halt additionally needs shared ordered timestamps, as for the component API. -/
def fixedScheduledStoppedOutputAt {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) :
    Option (Except (Timed Time OverflowFault) (Timed Time Word)) :=
  (fixedStoppedOutputAt p policies (sampleTimeline input schedule) event lane).map
    (retimeChecked schedule)

theorem fixed_scheduled_no_delivery_after_failure {Time : Type} (p : Parameters)
    (policies : Policies) (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event first offset : Nat) (lane : Lane)
    (h : fixedSimulationState p policies (sampleTimeline input schedule) event = .failed first) :
    fixedScheduledStoppedOutputAt p policies input schedule (event + offset) lane = none := by
  unfold fixedScheduledStoppedOutputAt
  rw [fixed_no_delivery_after_failure p policies (sampleTimeline input schedule)
    event first offset lane h]
  rfl

theorem fixed_checked_success_origin (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) (w : Tagged Word)
    (h : fixedCheckedOutputAt p policies i t l = some (.ok w)) :
    w.clock = t ∧ w.lane = l ∧
      ∃ s, i t l = some s ∧ w.value = fixedSpecificationWord p (policySetting p policies l) s := by
  by_cases hr : p.resolution = .finite 12
  · rw [fixed_complete_simulation_contract] at h
    cases hi : i t l with
    | none => simp [fixedCheckedSpecification, hr, hi] at h
    | some s =>
        have hw : (⟨t, l, fixedSpecificationWord p (policySetting p policies l) s⟩ : Tagged Word) = w := by
          simpa [fixedCheckedSpecification, hr, hi] using h
        subst w
        exact ⟨rfl, rfl, s, rfl, rfl⟩
  · have hb : isTwelveResolution p = false := by simp [isTwelveResolution, hr]
    rw [fixed_checked_non_twelve_component p policies i t l hb] at h
    simpa [fixedSpecificationWord, hr] using checked_success_origin p policies i t l w h

theorem fixed_checked_fault_origin (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (l : Lane) (f : OverflowFault)
    (h : fixedCheckedOutputAt p policies i t l = some (.error f)) :
    f.clock = t ∧ f.lane = l ∧ f.width = selectedWidth p.resolution ∧
      p.resolution ≠ .finite 12 := by
  obtain ⟨hr, s, _, _, _, hf⟩ := (fixed_checked_error_iff p policies i t l f).mp h
  rw [hf]
  exact ⟨rfl, rfl, rfl, hr⟩

theorem fixed_checked_lane_isolation (p : Parameters) (policies : Policies)
    (i j : InputHistory) (t : Nat) (l : Lane) (h : i t l = j t l) :
    fixedCheckedOutputAt p policies i t l = fixedCheckedOutputAt p policies j t l := by
  rw [fixed_complete_simulation_contract, fixed_complete_simulation_contract]
  by_cases hr : p.resolution = .finite 12 <;>
    simp [fixedCheckedSpecification, checkedSpecification, hr, h]

/-- Successful scheduled words retain the exact input timestamp, event index,
lane, and independently specified value in both graph branches. -/
theorem fixed_scheduled_success_origin {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) (w : Timed Time Word)
    (h : fixedScheduledCheckedOutputAt p policies input schedule event lane = some (.ok w)) :
    w.timestamp = schedule lane event ∧ w.eventIndex = event ∧ w.lane = lane ∧
      ∃ s, input (schedule lane event) lane = some s ∧
        w.value = fixedSpecificationWord p (policySetting p policies lane) s := by
  unfold fixedScheduledCheckedOutputAt at h
  cases hc : fixedCheckedOutputAt p policies (sampleTimeline input schedule) event lane with
  | none => simp [hc] at h
  | some r =>
      cases r with
      | error f => simp [hc, retimeChecked] at h
      | ok raw =>
          have hw : retime schedule raw = w := by simpa [hc, retimeChecked] using h
          obtain ⟨ht, hl, s, hi, hv⟩ :=
            fixed_checked_success_origin p policies _ event lane raw hc
          subst w
          exact ⟨by simp [retime, ht, hl], ht, hl, s, hi, hv⟩

/-- Error diagnostics carry the same exact source event identity and timestamp. -/
theorem fixed_scheduled_fault_origin {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) (f : Timed Time OverflowFault)
    (h : fixedScheduledCheckedOutputAt p policies input schedule event lane = some (.error f)) :
    f.timestamp = schedule lane event ∧ f.eventIndex = event ∧ f.lane = lane ∧
    f.value.clock = event ∧ f.value.lane = lane ∧ p.resolution ≠ .finite 12 := by
  unfold fixedScheduledCheckedOutputAt at h
  cases hc : fixedCheckedOutputAt p policies (sampleTimeline input schedule) event lane with
  | none => simp [hc] at h
  | some r =>
      cases r with
      | ok w => simp [hc, retimeChecked] at h
      | error raw =>
          have hf : (⟨schedule raw.lane raw.clock, raw.clock, raw.lane, raw⟩ : Timed Time OverflowFault) = f := by
            simpa [hc, retimeChecked] using h
          obtain ⟨ht, hl, _, hr⟩ := fixed_checked_fault_origin p policies _ event lane raw hc
          subst f
          exact ⟨by simp [ht, hl], ht, hl, ht, hl, hr⟩

theorem fixed_scheduled_no_duplicate_identity {Time : Type} (p : Parameters)
    (policies : Policies) (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (t u : Nat) (l k : Lane) (a b : Timed Time Word)
    (ha : fixedScheduledCheckedOutputAt p policies input schedule t l = some (.ok a))
    (hb : fixedScheduledCheckedOutputAt p policies input schedule u k = some (.ok b))
    (hid : (a.eventIndex, a.lane) = (b.eventIndex, b.lane)) : t = u ∧ l = k := by
  have ea := fixed_scheduled_success_origin p policies input schedule t l a ha
  have eb := fixed_scheduled_success_origin p policies input schedule u k b hb
  simpa [ea.2.1, ea.2.2.1, eb.2.1, eb.2.2.1] using hid

theorem fixed_scheduled_event_order {Time : Type} (p : Parameters)
    (policies : Policies) (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (t u : Nat) (l k : Lane) (a b : Timed Time Word)
    (ha : fixedScheduledCheckedOutputAt p policies input schedule t l = some (.ok a))
    (hb : fixedScheduledCheckedOutputAt p policies input schedule u k = some (.ok b))
    (htu : t < u) : a.eventIndex < b.eventIndex := by
  rw [(fixed_scheduled_success_origin p policies input schedule t l a ha).2.1,
    (fixed_scheduled_success_origin p policies input schedule u k b hb).2.1]
  exact htu

/-- Every validated uncached draw has the complete repaired graph and complete
checked execution contract. Preconditions concern only initializer inputs;
no produced value, graph membership, or correctness assumption is required. -/
theorem fixed_validated_contract (ctx : CacheContext) (p : Parameters)
    (valid : ValidResolution p.resolution) (miss : exactCacheHit p ctx = false)
    (policies : Policies) (i : InputHistory) (t : Nat) (l : Lane) :
    initializeExactGraph ctx true p = .drawn (selectedWidth p.resolution) ∧
    fixedNodes p = fixedNodesSpec p ∧ fixedWires p = fixedWiresSpec p ∧
    fixedCheckedOutputAt p policies i t l = fixedCheckedSpecification p policies i t l ∧
    (fixedSimulationState p policies i t = .running ↔ FixedInputsSafeBefore p policies i t) ∧
    (∀ first, fixedSimulationState p policies i t = .failed first ↔
      first < t ∧ FixedInputFaultAt p policies i first ∧ FixedInputsSafeBefore p policies i first) ∧
    (FixedInputsSafeBefore p policies i t →
      fixedStoppedOutputAt p policies i t l = fixedCheckedSpecification p policies i t l) ∧
    (¬ FixedInputsSafeBefore p policies i t → fixedStoppedOutputAt p policies i t l = none) :=
  ⟨exact_uncached_matching_redraw ctx p valid miss,
    (fixed_graph_contract p).1, (fixed_graph_contract p).2,
    fixed_complete_execution_contract p policies i t l⟩

end Casper.Blocks.SnapAdc

namespace Casper.Blocks.SnapAdc
namespace Simulink
open Casper.Simulink

def inputs (w bp : Nat) : Ports := bus Lane (signedTy w bp)

def outputs (p : Parameters) : Ports :=
  let width := selectedWidth p.resolution
  bus Lane (signedTy width.bits width.binPt)

def readPins {w bp : Nat} (x : Stream (inputs w bp)) : InputTimeline Nat :=
  fun t l => some ⟨((x t).data l).toInt, bp⟩

/-- The checked result retains the full diagnostic. Faults and absent
samples have zero data bits on the port projection. -/
def encode (p : Parameters) :
    Option (Except (Timed Nat OverflowFault) (Timed Nat Word)) →
      BitVec (selectedWidth p.resolution).bits
  | some (.ok o) => BitVec.ofNat _ o.value.rawBits
  | _ => 0

/-- Use the first sampled lane's timestamp for the shared clock marker.
A per-lane schedule need not give a common stream delay. -/
def marker (pulse : Nat → Bool) :
    Option (Except (Timed Nat OverflowFault) (Timed Nat Word)) → Bool
  | some (.ok o) => pulse o.timestamp
  | some (.error e) => pulse e.timestamp
  | none => false

def block (p : Parameters) (policies : Policies) (w bp : Nat) (schedule : SamplingSchedule Nat) :
    SimulinkBlock (inputs w bp) (outputs p) :=
  ⟨fun x t =>
    let o := fixedScheduledCheckedOutputAt p policies (readPins x) schedule t
    ⟨fun l => encode p (o l), marker (pulses x) (o 0)⟩⟩

theorem spec (p : Parameters) (policies : Policies) (w bp : Nat) (schedule : SamplingSchedule Nat)
    (x : Stream (inputs w bp)) (t : Nat) (l : Lane) :
    ((block p policies w bp schedule).run x t).data l =
      encode p (fixedScheduledCheckedSpecification p policies (readPins x) schedule t l) :=
  congrArg (encode p) (fixed_scheduled_complete_contract p policies (readPins x) schedule t l)

theorem sync (p : Parameters) (policies : Policies) (w bp : Nat) :
    SyncContract (block p policies w bp (fun _ t => t)) 0 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change marker (pulses x)
    (fixedScheduledCheckedOutputAt p policies (readPins x) (fun _ t => t) t 0) = (x t).sync
  rw [fixed_scheduled_complete_contract]
  simp only [fixedScheduledCheckedSpecification, scheduledCheckedSpecification, readPins]
  split
  · rfl
  · split <;> rfl

end Simulink
end Casper.Blocks.SnapAdc
