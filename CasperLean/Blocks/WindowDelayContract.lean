import CasperLean.Core.Ports
import CasperLean.Blocks.WindowDelayHistory

namespace Casper.WindowDelay

/-- Independent complete state specification: edge-input history, absolute
remaining deadlines, and latest delivered event. -/
def specificationState (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) : State :=
  { prevRise := previous riseInit input t,
    prevFall := previous fallInit input t,
    risingCount := residual lag (latest (risingEvents riseInit input) t) t,
    fallingCount := residual lag (latest (fallingEvents fallInit input) t) t,
    q := contractOutput lag (risingEvents riseInit input) (fallingEvents fallInit input) t }

/-- Full executable-to-independent-state contract, for every resolved delay,
every pair of initial predecessor bits, every Boolean history and every clock. -/
theorem run_complete (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) :
    run lag riseInit fallInit input t = specificationState lag riseInit fallInit input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, ih, stepCircuit_source]
    change
      ({ prevRise := input t, prevFall := input t,
         risingCount := counterStep lag (risingEvents riseInit input t)
           (residual lag (latest (risingEvents riseInit input) t) t),
         fallingCount := counterStep lag (fallingEvents fallInit input t)
           (residual lag (latest (fallingEvents fallInit input) t) t),
         q := registerNext
           (contractOutput lag (risingEvents riseInit input) (fallingEvents fallInit input) t)
           (timerOutput lag (residual lag (latest (risingEvents riseInit input) t) t)
             (risingEvents riseInit input t))
           (timerOutput lag (residual lag (latest (fallingEvents fallInit input) t) t)
             (fallingEvents fallInit input t))
           (timerOutput lag (residual lag (latest (risingEvents riseInit input) t) t)
             (risingEvents riseInit input t)) } : State) =
      { prevRise := input t, prevFall := input t,
        risingCount := residual lag (latest (risingEvents riseInit input) (t+1)) (t+1),
        fallingCount := residual lag (latest (fallingEvents fallInit input) (t+1)) (t+1),
        q := contractOutput lag (risingEvents riseInit input) (fallingEvents fallInit input) (t+1) }
    simp only [residual_step, residual_pulse, contractOutput_succ]

theorem output_history (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) :
    (run lag riseInit fallInit input t).q =
      contractOutput lag (risingEvents riseInit input) (fallingEvents fallInit input) t := by
  rw [run_complete]
  rfl

theorem run_counter_bounds (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) :
    (run lag riseInit fallInit input t).risingCount ≤ lag ∧
    (run lag riseInit fallInit input t).fallingCount ≤ lag := by
  rw [run_complete]
  change residual lag (latest (risingEvents riseInit input) t) t ≤ lag ∧
    residual lag (latest (fallingEvents fallInit input) t) t ≤ lag
  rw [← counter_history, ← counter_history]
  exact ⟨counter_bound _ _ _, counter_bound _ _ _⟩

theorem run_word_steps (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) :
    wordCounterStep (counterWidth lag) lag (risingEvents riseInit input t)
      (run lag riseInit fallInit input t).risingCount =
      counterStep lag (risingEvents riseInit input t)
        (run lag riseInit fallInit input t).risingCount ∧
    wordCounterStep (counterWidth lag) lag (fallingEvents fallInit input t)
      (run lag riseInit fallInit input t).fallingCount =
      counterStep lag (fallingEvents fallInit input t)
        (run lag riseInit fallInit input t).fallingCount := by
  have h := run_counter_bounds lag riseInit fallInit input t
  exact ⟨counter_word_refinement _ _ _ h.1, counter_word_refinement _ _ _ h.2⟩

/-- All five observations, including the four Gateway Out debug branches. -/
theorem observations_complete (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) :
    observe lag (run lag riseInit fallInit input t) (input t) =
      { out := contractOutput lag (risingEvents riseInit input) (fallingEvents fallInit input) t,
        gatewayInput := input t,
        gatewaySet := deadlinePulse lag (risingEvents riseInit input) t,
        gatewayReset := deadlinePulse lag (fallingEvents fallInit input) t,
        gatewayOutput := contractOutput lag (risingEvents riseInit input) (fallingEvents fallInit input) t } := by
  rw [run_complete]
  change
    ({ out := contractOutput lag (risingEvents riseInit input) (fallingEvents fallInit input) t,
       gatewayInput := input t,
       gatewaySet := timerOutput lag (residual lag (latest (risingEvents riseInit input) t) t)
         (risingEvents riseInit input t),
       gatewayReset := timerOutput lag (residual lag (latest (fallingEvents fallInit input) t) t)
         (fallingEvents fallInit input t),
       gatewayOutput := contractOutput lag (risingEvents riseInit input) (fallingEvents fallInit input) t } : Observation) = _
  simp only [residual_pulse]

theorem run_output_next (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) :
    (run lag riseInit fallInit input (t+1)).q =
      registerNext (run lag riseInit fallInit input t).q
        (deadlinePulse lag (risingEvents riseInit input) t)
        (deadlinePulse lag (fallingEvents fallInit input) t)
        (deadlinePulse lag (risingEvents riseInit input) t) := by
  rw [output_history, output_history]
  exact contractOutput_succ _ _ _ _

theorem run_prefix_consistency (lag : Nat) (riseInit fallInit : Bool)
    (input other : Nat → Bool) (t : Nat)
    (h : ∀ k, k < t → input k = other k) :
    run lag riseInit fallInit input t = run lag riseInit fallInit other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, run_succ, ih (fun k hk => h k (by omega)), h t (by omega)]

theorem output_startup (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool)
    (t : Nat) (h : t ≤ lag) : (run lag riseInit fallInit input t).q = false := by
  rw [output_history]
  exact contractOutput_startup _ _ _ _ h

/-- Equal delay branches and opposite current-input polarities make the
register's simultaneous reset/enable case unreachable, even with distinct seeds. -/
theorem controls_exclusive (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) :
    (deadlinePulse lag (risingEvents riseInit input) t &&
      deadlinePulse lag (fallingEvents fallInit input) t) = false := by
  cases hr : deadlinePulse lag (risingEvents riseInit input) t
  · rfl
  · cases hf : deadlinePulse lag (fallingEvents fallInit input) t
    · rfl
    · obtain ⟨i, hir, hit, higap⟩ := (deadline_event_iff _ _ _).mp hr
      obtain ⟨j, hjf, hjt, hjgap⟩ := (deadline_event_iff _ _ _).mp hf
      have hij : i = j := by omega
      subst j
      have hc : (risingEvents riseInit input i && fallingEvents fallInit input i) = false :=
        edges_exclusive _ _ _
      rw [hir, hjf] at hc
      cases hc

theorem observed_controls_exclusive (lag : Nat) (riseInit fallInit : Bool)
    (input : Nat → Bool) (t : Nat) :
    ((observe lag (run lag riseInit fallInit input t) (input t)).gatewaySet &&
      (observe lag (run lag riseInit fallInit input t) (input t)).gatewayReset) = false := by
  rw [observations_complete]
  exact controls_exclusive _ _ _ _ _

theorem register_priority_irrelevant (q set reset : Bool) (h : (set && reset) = false) :
    registerNext q set reset set =
      (if set then true else if reset then false else q) := by
  cases set <;> cases reset <;> simp_all [registerNext]

/-- An input-side quiet interval guarantees an actual visible high output at
origin+lag+1; there is no assumption about the desired output in the premise. -/
theorem rising_progress (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool)
    (origin : Nat) (he : risingEvents riseInit input origin = true)
    (hservice : ∀ j, origin < j → j < origin + lag → risingEvents riseInit input j = false) :
    (run lag riseInit fallInit input (origin + lag + 1)).q = true := by
  have hr := event_progress lag (risingEvents riseInit input) origin he hservice
  have hexc := controls_exclusive lag riseInit fallInit input (origin + lag)
  rw [hr] at hexc
  have hf : deadlinePulse lag (fallingEvents fallInit input) (origin + lag) = false := by
    simpa using hexc
  rw [run_output_next, hr, hf]
  rfl

theorem falling_progress (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool)
    (origin : Nat) (he : fallingEvents fallInit input origin = true)
    (hservice : ∀ j, origin < j → j < origin + lag → fallingEvents fallInit input j = false) :
    (run lag riseInit fallInit input (origin + lag + 1)).q = false := by
  have hf := event_progress lag (fallingEvents fallInit input) origin he hservice
  rw [run_output_next, hf]
  exact register_reset_priority _ _ _

theorem rising_not_consecutive (initial : Bool) (input : Nat → Bool) (t : Nat) :
    (risingEvents initial input t && risingEvents initial input (t+1)) = false := by
  cases hx : input t <;> cases hy : input (t+1) <;>
    simp [risingEvents, previous, rise, hx, hy]

theorem falling_not_consecutive (initial : Bool) (input : Nat → Bool) (t : Nat) :
    (fallingEvents initial input t && fallingEvents initial input (t+1)) = false := by
  cases hx : input t <;> cases hy : input (t+1) <;>
    simp [fallingEvents, previous, fall, hx, hy]

theorem nonconsecutive_wellSpaced (lag : Nat) (events : Nat → Bool)
    (hsmall : lag ≤ 2) (hgap : ∀ t, (events t && events (t+1)) = false) :
    WellSpaced lag events := by
  intro i j hi hj hij
  by_cases hgood : i + lag ≤ j
  · exact hgood
  · have heq : j = i + 1 := by omega
    subst j
    have hc := hgap i
    rw [hi, hj] at hc
    cases hc

theorem register_reconstruct (previous current : Bool) :
    registerNext previous (rise current previous) (fall current previous)
      (rise current previous) = current := by
  cases previous <;> cases current <;> rfl

/-- Lossless delay requires input-side same-polarity spacing. Counterexamples
show this is not an unconditional contract of larger source delays. -/
theorem ideal_delay (lag : Nat) (input : Nat → Bool)
    (hr : WellSpaced lag (risingEvents false input))
    (hf : WellSpaced lag (fallingEvents false input)) (k : Nat) :
    (run lag false false input (k + lag + 1)).q = input k := by
  induction k with
  | zero =>
    have hq := output_startup lag false false input lag (by omega)
    have hR := spaced_delivery lag (risingEvents false input) hr 0
    have hF := spaced_delivery lag (fallingEvents false input) hf 0
    simp only [Nat.zero_add] at hR hF ⊢
    rw [run_output_next, hq, hR, hF]
    exact register_reconstruct false (input 0)
  | succ k ih =>
    have hR := spaced_delivery lag (risingEvents false input) hr (k+1)
    have hF := spaced_delivery lag (fallingEvents false input) hf (k+1)
    rw [run_output_next, hR, hF]
    have ht : k + 1 + lag = k + lag + 1 := by omega
    rw [ht, ih]
    exact register_reconstruct _ _

theorem ideal_delay_small (lag : Nat) (input : Nat → Bool) (hsmall : lag ≤ 2) (k : Nat) :
    (run lag false false input (k + lag + 1)).q = input k := by
  apply ideal_delay
  · exact nonconsecutive_wellSpaced lag _ hsmall (rising_not_consecutive false input)
  · exact nonconsecutive_wellSpaced lag _ hsmall (falling_not_consecutive false input)

end Casper.WindowDelay

namespace Casper.WindowDelay
namespace Simulink
open Casper.Simulink

def inputs : Ports := syncOnly
def outputs : Ports := syncOnly

variable (lag : Nat)

def block (riseInit fallInit : Bool) : SimulinkBlock inputs outputs :=
  ⟨fun x t => ⟨(fun i => Empty.elim i), (run lag riseInit fallInit (pulses x) t).q⟩⟩

theorem spec (riseInit fallInit : Bool) : Spec (block lag riseInit fallInit) (fun x t =>
    ⟨(fun i => Empty.elim i), (specificationState lag riseInit fallInit (pulses x) t).q⟩) := by
  intro x
  funext t
  exact congrArg (fun s : State => PortFrame.mk (p := outputs) (fun i => Empty.elim i) s.q)
    (run_complete lag riseInit fallInit (pulses x) t)

/-- Longer timers require a spacing assumption on edges of the same polarity. -/
theorem sync (hsmall : lag ≤ 2) : SyncContract (block lag false false) (lag + 1) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change (run lag false false (pulses x) t).q = _
  unfold shift
  split
  · have h := ideal_delay_small lag (pulses x) hsmall (t - (lag + 1))
    rw [show t - (lag + 1) + lag + 1 = t by omega] at h
    exact h
  · exact output_startup lag false false (pulses x) t (by omega)

end Simulink
end Casper.WindowDelay
