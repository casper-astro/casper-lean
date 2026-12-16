import CasperLean.Core.Ports
import CasperLean.Blocks.Tt800UprngSpec

namespace Casper.Blocks.Tt800Uprng

theorem referenceState_initial (seed : Word) (input : Nat → Input) :
    referenceState seed input 0 = initialState seed := by
  simp [referenceState, initialState, lfsrSpec, enableSpec, extensionSpec,
    bootstrapSpec, historyBank_initial, delayValue, injectionSpec_initial, feedbackValue,
    outputSpec, temper, temperFirst, selectedTwist]

theorem referenceState_step (seed : Word) (input : Nat → Input) (t : Nat) :
    step (referenceState seed input t) (input t) = referenceState seed input (t + 1) := by
  have bootBank := shiftBank_history (n := 25) false (fun _ => true) 0 t
  have edgeBank := shiftBank_history (n := 24) false (risingSpec input) 0 t
  have wordBank := shiftBank_history (n := 15) (0 : Word) (injectionSpec seed input) 0 t
  have tapBank := shiftBank_history (n := 7) (0 : Word) (injectionSpec seed input) 15 t
  simp only [delayValue_zero] at bootBank edgeBank wordBank
  simp only [risingSpec] at edgeBank
  simp only [step, referenceState, rising, historyBank]
  rw [bootBank, edgeBank, wordBank, tapBank, bootstrapSpec_step]
  simp only [delayValue_succ, delayValue_zero, risingSpec, lfsrSpec,
    extensionSpec, enableSpec, injectionSpec_step, feedbackValue, boolRegister,
    temperFirst, temper, outputSpec]
  rfl

/-- Refinement covers every represented state field, not just an output trace. -/
theorem state_refinement (seed : Word) (input : Nat → Input) (t : Nat) :
    run seed input t = referenceState seed input t := by
  induction t with
  | zero => exact (referenceState_initial seed input).symm
  | succ t ih =>
      rw [state_transition, ih, referenceState_step]

theorem output_contract (seed : Word) (input : Nat → Input) (t : Nat) :
    (run seed input t).u = outputSpec seed input t := by
  rw [state_refinement]
  rfl

/-- Main complete-family contract: exact finite traces, every internal state at
every natural clock, and the public one-word-per-clock output shape. -/
theorem value_contract (seed : Word) (input : Nat → Input) (horizon : Nat) :
    execute seed input horizon = (List.range horizon).map (outputSpec seed input) ∧
    (∀ t : Nat, run seed input t = referenceState seed input t) ∧
    (execute seed input horizon).length = horizon := by
  constructor
  · simp only [execute, output_contract]
  constructor
  · exact state_refinement seed input
  · exact output_shape seed input horizon

theorem output_latency (seed : Word) (input : Nat → Input) (t : Nat) :
    (run seed input (t + 26)).u = temper (injectionSpec seed input t) := by
  rw [output_contract]
  simp [outputSpec]

theorem output_startup (seed : Word) (input : Nat → Input) (t : Nat)
    (h : t < 26) : (run seed input t).u = 0 := by
  rw [output_contract]
  change temper (delayValue 0 (injectionSpec seed input) 26 t) = 0
  rw [delayValue_startup 0 (injectionSpec seed input) 26 t h, temper_zero]

theorem first_injection_zero (seed : Word) (input : Nat → Input) :
    injectionSpec seed input 1 = 0 := by
  rw [injectionSpec_step]
  simp [enableSpec, feedbackValue, delayValue, selectedTwist]

theorem output_initial_28 (seed : Word) (input : Nat → Input) (t : Nat)
    (h : t < 28) : (run seed input t).u = 0 := by
  by_cases h26 : t < 26
  · exact output_startup seed input t h26
  · have ht : t = 26 ∨ t = 27 := by omega
    rcases ht with rfl | rfl
    · have h0 := output_latency seed input 0
      rw [injectionSpec_initial, temper_zero] at h0
      exact h0
    · have h1 := output_latency seed input 1
      rw [first_injection_zero, temper_zero] at h1
      exact h1

theorem feedback_recurrence (seed : Word) (input : Nat → Input) (n : Nat)
    (h : enableSpec input (n + 24) = false) :
    injectionSpec seed input (n + 25) =
      (injectionSpec seed input (n + 7) ^^^ (injectionSpec seed input n >>> 1)) ^^^
        selectedTwist (injectionSpec seed input n) := by
  have hs : n + 25 = (n + 24) + 1 := by omega
  have h17 : n + 24 - 17 = n + 7 := by omega
  have h24 : n + 24 - 24 = n := by omega
  have hle17 : 17 ≤ n + 24 := by omega
  have hle24 : 24 ≤ n + 24 := by omega
  rw [hs, injectionSpec_step]
  simp [h, feedbackValue, delayValue, hle17, hle24, h17, h24]

theorem runtime_load (seed : Word) (input : Nat → Input) (t : Nat)
    (h : (input t).ld = true) :
    (run seed input (t + 1)).lfsr = (input t).seed ∧
    (run seed input (t + 1)).seedEnable = true := by
  simp only [state_refinement, referenceState]
  exact ⟨lfsrSpec_load seed input t h, enabled_after_load input t h⟩

/-- Every asserted load clock, including each clock of a held-high load,
delivers its seed after exactly 28 clocks. Other loads may be arbitrary. -/
theorem reload_delivery (seed : Word) (input : Nat → Input) (t : Nat)
    (h : (input t).ld = true) :
    (run seed input (t + 28)).u = temper (input t).seed := by
  have ht : t + 28 = (t + 2) + 26 := by omega
  have ht' : t + 2 = (t + 1) + 1 := by omega
  rw [ht, output_latency, ht', injectionSpec_step]
  simp [enabled_after_load input t h, lfsrSpec_load seed input t h]

theorem extender_reset_priority (seed : Word) (input : Nat → Input) (t : Nat)
    (reset : delayValue false (risingSpec input) 24 t = true) :
    (run seed input (t + 1)).extension = false := by
  rw [state_refinement]
  simp [referenceState, extensionSpec, reset]

theorem extender_raise (seed : Word) (input : Nat → Input) (t : Nat)
    (reset : delayValue false (risingSpec input) 24 t = false)
    (edge : risingSpec input t = true) :
    (run seed input (t + 1)).extension = true := by
  rw [state_refinement]
  simp [referenceState, extensionSpec, reset, edge]

theorem extender_hold (seed : Word) (input : Nat → Input) (t : Nat)
    (reset : delayValue false (risingSpec input) 24 t = false)
    (edge : risingSpec input t = false) :
    (run seed input (t + 1)).extension = (run seed input t).extension := by
  simp [state_refinement, referenceState, extensionSpec, reset, edge]

theorem bootstrap_window (t : Nat) : bootstrapSpec t = true ↔ 0 < t ∧ t ≤ 25 := by
  simp [bootstrapSpec]

/-- An isolated rising load at `t0` keeps the extender high for exactly the
next 24 samples. `clear` states that no older edge's 24-clock delayed reset
arrives while the extension is held; `quiet` keeps `ld` low afterwards. -/
theorem isolated_extension_window (input : Nat → Input) (t0 : Nat)
    (edge : risingSpec input t0 = true)
    (quiet : ∀ k : Nat, 0 < k → k ≤ 25 → (input (t0 + k)).ld = false)
    (clear : ∀ k : Nat, k < 24 → delayValue false (risingSpec input) 24 (t0 + k) = false) :
    ∀ k : Nat, 0 < k → k ≤ 24 → extensionSpec input (t0 + k) = true := by
  intro k
  induction k with
  | zero => intro h _; omega
  | succ k ih =>
      intro _ hk
      have hc : delayValue false (risingSpec input) 24 (t0 + k) = false := clear k (by omega)
      have hr : risingSpec input (t0 + k) = decide (k = 0) := by
        by_cases hk0 : k = 0
        · subst hk0
          simpa using edge
        · have hq := quiet k (by omega) (by omega)
          simp [risingSpec, hq, hk0]
      rw [← Nat.add_assoc, extensionSpec, hc, hr]
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp [hk0, ih (by omega) (by omega)]

theorem isolated_extension_reset (input : Nat → Input) (t0 : Nat)
    (edge : risingSpec input t0 = true) : extensionSpec input (t0 + 25) = false := by
  have e : t0 + 25 = t0 + 24 + 1 := by omega
  rw [e, extensionSpec, delayValue_delivery, edge] <;> simp

/-- Isolated reload timing: after a rising load at `t0` outside the bootstrap
window, the registered selector is true for exactly the 25 samples
`t0+1 .. t0+25` and false at `t0+26`. -/
theorem isolated_load_window (input : Nat → Input) (t0 : Nat)
    (edge : risingSpec input t0 = true)
    (quiet : ∀ k : Nat, 0 < k → k ≤ 25 → (input (t0 + k)).ld = false)
    (clear : ∀ k : Nat, k < 24 → delayValue false (risingSpec input) 24 (t0 + k) = false)
    (afterStartup : 0 < t0) :
    (∀ k : Nat, 0 < k → k ≤ 25 → enableSpec input (t0 + k) = true) ∧
    enableSpec input (t0 + 26) = false := by
  have hld : (input t0).ld = true := by
    cases h : (input t0).ld with
    | false => simp [risingSpec, h] at edge
    | true => rfl
  constructor
  · intro k hk0 hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [← Nat.add_assoc, enableSpec]
    by_cases hj : j = 0
    · subst hj
      simp [hld]
    · have hext := isolated_extension_window input t0 edge quiet clear j (by omega) (by omega)
      simp [hext]
  · have e : t0 + 26 = t0 + 25 + 1 := by omega
    have hb : bootstrapSpec (t0 + 25) = false := by
      unfold bootstrapSpec
      exact decide_eq_false (by omega)
    rw [e, enableSpec, hb, quiet 25 (by omega) (by omega),
      isolated_extension_reset input t0 edge] <;> rfl

/-- During the isolated window, the 25 consecutive injections are LFSR words. -/
theorem isolated_load_reseed (seed : Word) (input : Nat → Input) (t0 : Nat)
    (edge : risingSpec input t0 = true)
    (quiet : ∀ k : Nat, 0 < k → k ≤ 25 → (input (t0 + k)).ld = false)
    (clear : ∀ k : Nat, k < 24 → delayValue false (risingSpec input) 24 (t0 + k) = false)
    (afterStartup : 0 < t0) :
    ∀ k : Nat, 0 < k → k ≤ 25 →
      injectionSpec seed input (t0 + k + 1) = lfsrSpec seed input (t0 + k) := by
  intro k hk0 hk
  rw [injectionSpec_step,
    (isolated_load_window input t0 edge quiet clear afterStartup).1 k hk0 hk, if_pos rfl]

/-- State and output at t need only the strict input prefix before t. -/
theorem prefix_consistent (seed : Word) (a b : Nat → Input) (t : Nat)
    (h : ∀ k : Nat, k < t → a k = b k) : run seed a t = run seed b t := by
  revert h
  induction t with
  | zero => intro h; rfl
  | succ t ih =>
      intro h
      have hp : ∀ k : Nat, k < t → a k = b k := by
        intro k hk
        exact h k (by omega)
      rw [state_transition, state_transition, ih hp, h t (by omega)]

theorem output_prefix_consistent (seed : Word) (a b : Nat → Input) (t : Nat)
    (h : ∀ k : Nat, k < t → a k = b k) :
    (run seed a t).u = (run seed b t).u := by rw [prefix_consistent seed a b t h]

theorem origin_delivery (n : Nat) : outputOrigin (n + 26) = some n := by
  simp [outputOrigin]

theorem origin_startup (n : Nat) (h : n < 26) : outputOrigin n = none := by
  simp [outputOrigin, Nat.not_le.mpr h]

theorem origin_no_duplication (a b : Nat)
    (h : outputOrigin (a + 26) = outputOrigin (b + 26)) : a = b := by
  simpa [origin_delivery] using h

theorem origin_order (a b : Nat) (h : a < b) : a + 26 < b + 26 := by omega

theorem load_event_order (a b : Nat) (h : a < b) : a + 28 < b + 28 := by omega

theorem load_event_no_duplication (a b : Nat) (h : a + 28 = b + 28) : a = b := by
  omega

/-- Free-running progress needs no service/fairness premise: every injection
event has one clock-identified output at the prescribed latency. -/
theorem productive (seed : Word) (input : Nat → Input) (n : Nat) :
    ∃ word : Word, (run seed input (n + 26)).u = temper word ∧
      outputOrigin (n + 26) = some n :=
  ⟨injectionSpec seed input n, output_latency seed input n, origin_delivery n⟩

def noLoad : Nat → Input := fun _ => ⟨0, false⟩

theorem bootstrap_first_injection (seed : Word) :
    injectionSpec seed noLoad 3 = fibonacci (fibonacci seed) := by
  simp [injectionSpec_step, enableSpec, bootstrapSpec, extensionSpec, lfsrSpec, noLoad]

theorem bootstrap_first_delivery (seed : Word) :
    (run seed noLoad 29).u = temper (fibonacci (fibonacci seed)) := by
  have h := output_latency seed noLoad 3
  simpa only [bootstrap_first_injection] using h

theorem zero_seed_lfsr (n : Nat) : lfsrSpec 0 noLoad n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [lfsrSpec]
      change fibonacci (lfsrSpec 0 noLoad n) = 0
      rw [ih, fibonacci_zero]

theorem zero_seed_injections (n : Nat) : injectionSpec 0 noLoad n = 0 := by
  refine Nat.strongRecOn n ?_
  intro n ih
  cases n with
  | zero => exact injectionSpec_initial 0 noLoad
  | succ t =>
      rw [injectionSpec_step]
      split
      next h => exact zero_seed_lfsr t
      next h =>
        have h17 : delayValue 0 (injectionSpec 0 noLoad) 17 t = 0 := by
          unfold delayValue
          split
          next h => exact ih (t - 17) (by omega)
          next h => rfl
        have h24 : delayValue 0 (injectionSpec 0 noLoad) 24 t = 0 := by
          unfold delayValue
          split
          next h => exact ih (t - 24) (by omega)
          next h => rfl
        simp only [feedbackValue, h17, h24]
        decide

theorem zero_seed_output (n : Nat) : (run 0 noLoad n).u = 0 := by
  rw [output_contract]
  have hz : delayValue 0 (injectionSpec 0 noLoad) 26 n = 0 := by
    unfold delayValue
    split
    next h => exact zero_seed_injections (n - 26)
    next h => rfl
  change temper (delayValue 0 (injectionSpec 0 noLoad) 26 n) = 0
  rw [hz, temper_zero]

def collisionInput (t : Nat) : Input :=
  ⟨defaultSeed, decide (t = 30 ∨ t = 54)⟩

/-- The delayed first edge resets the extender at the second edge. The
source does not restart a fresh 24-clock extension in this collision. -/
theorem overlapping_load_witness :
    (run defaultSeed collisionInput 55).extension = false ∧
    (run defaultSeed collisionInput 55).seedEnable = true ∧
    (run defaultSeed collisionInput 56).seedEnable = false ∧
    (run defaultSeed collisionInput 55).lfsr = defaultSeed := by
  simp only [state_refinement]
  decide

theorem default_temper_witness : temper defaultSeed = 0x81377278 := by decide

def loadAtZero (t : Nat) : Input := ⟨defaultSeed, decide (t = 0)⟩

theorem load_latency_witness :
    (run defaultSeed loadAtZero 27).u = 0 ∧
    (run defaultSeed loadAtZero 28).u = 0x81377278 := by
  constructor
  · exact output_initial_28 defaultSeed loadAtZero 27 (by decide)
  · have h := reload_delivery defaultSeed loadAtZero 0 (by decide)
    simpa [loadAtZero, default_temper_witness] using h

theorem default_bootstrap_witness : (run defaultSeed noLoad 29).u = 0x4E8C109E := by
  rw [bootstrap_first_delivery]
  decide

theorem two_stage_temper_witness :
    temper defaultSeed ≠ (temper defaultSeed ^^^ (temper defaultSeed >>> 16)) := by
  decide

theorem equal_payload_distinct_origins :
    (run 0 noLoad 26).u = (run 0 noLoad 27).u ∧
      outputOrigin 26 ≠ outputOrigin 27 := by
  constructor
  · exact (zero_seed_output 26).trans (zero_seed_output 27).symm
  · decide

theorem noLoad_extension (t : Nat) : extensionSpec noLoad t = false := by
  induction t with
  | zero => rfl
  | succ t ih => simp [extensionSpec, delayValue, risingSpec, noLoad, ih]

theorem noLoad_enable (t : Nat) :
    enableSpec noLoad t = decide (2 ≤ t ∧ t ≤ 26) := by
  cases t with
  | zero => decide
  | succ t =>
      have hp : (0 < t ∧ t ≤ 25) = (2 ≤ t + 1 ∧ t + 1 ≤ 26) := by
        apply propext
        omega
      simp [enableSpec, noLoad, noLoad_extension, bootstrapSpec, hp]

theorem noLoad_feedback (seed : Word) (n : Nat) (h : 3 ≤ n) :
    injectionSpec seed noLoad (n + 25) =
      (injectionSpec seed noLoad (n + 7) ^^^ (injectionSpec seed noLoad n >>> 1)) ^^^
        selectedTwist (injectionSpec seed noLoad n) := by
  apply feedback_recurrence
  rw [noLoad_enable]
  simp
  omega

/-! Operational identity instrumentation. Fresh clock tags are attached to the
registered injection event, including the initial event at clock zero. Tags
then traverse the same 15+7 storage stages and both parallel AND/Delay and XOR
tempering paths. `mergeOrigin` checks that the two inputs of each XOR belong to
one event; a tag mismatch produces no identity. This instrumentation does not
alter data values or infer identity from equal payloads. -/

def mergeOrigin (a b : Option Nat) : Option Nat := if a = b then a else none

structure OriginState where
  injected : Option Nat
  delay15 : Fin 15 → Option Nat
  delay7 : Fin 7 → Option Nat
  temperDelay : Option Nat
  temperAnd : Option Nat
  temperFirst : Option Nat
  temperSecondDelay : Option Nat
  temperSecondAnd : Option Nat
  u : Option Nat

def initialOriginState : OriginState where
  injected := some 0
  delay15 := fun _ => none
  delay7 := fun _ => none
  temperDelay := none
  temperAnd := none
  temperFirst := none
  temperSecondDelay := none
  temperSecondAnd := none
  u := none

def originStep (newClock : Nat) (s : OriginState) : OriginState where
  injected := some newClock
  delay15 := shiftBank s.injected s.delay15
  delay7 := shiftBank (s.delay15 ⟨14, by decide⟩) s.delay7
  temperDelay := s.delay7 ⟨6, by decide⟩
  temperAnd := s.delay7 ⟨6, by decide⟩
  temperFirst := mergeOrigin s.temperDelay s.temperAnd
  temperSecondDelay := s.temperFirst
  temperSecondAnd := s.temperFirst
  u := mergeOrigin s.temperSecondDelay s.temperSecondAnd

def originRun : Nat → OriginState
  | 0 => initialOriginState
  | t + 1 => originStep (t + 1) (originRun t)

def originReference (t : Nat) : OriginState where
  injected := some t
  delay15 := historyBank none some 0 t
  delay7 := historyBank none some 15 t
  temperDelay := delayValue none some 23 t
  temperAnd := delayValue none some 23 t
  temperFirst := delayValue none some 24 t
  temperSecondDelay := delayValue none some 25 t
  temperSecondAnd := delayValue none some 25 t
  u := delayValue none some 26 t

theorem mergeOrigin_same (tag : Option Nat) : mergeOrigin tag tag = tag := by
  simp [mergeOrigin]

theorem originReference_initial : originReference 0 = initialOriginState := by
  simp [originReference, initialOriginState, historyBank_initial, delayValue]

theorem originReference_step (t : Nat) :
    originStep (t + 1) (originReference t) = originReference (t + 1) := by
  have wordBank := shiftBank_history (n := 15) (none : Option Nat) some 0 t
  have tapBank := shiftBank_history (n := 7) (none : Option Nat) some 15 t
  simp only [delayValue_zero] at wordBank
  simp only [originStep, originReference, historyBank]
  rw [wordBank, tapBank]
  simp only [delayValue_succ, mergeOrigin_same]

theorem operational_origin_refinement (t : Nat) : originRun t = originReference t := by
  induction t with
  | zero => exact originReference_initial.symm
  | succ t ih =>
      simp only [originRun, ih, originReference_step]

theorem operational_origin_contract (t : Nat) : (originRun t).u = outputOrigin t := by
  rw [operational_origin_refinement]
  rfl

theorem operational_origin_delivery (n : Nat) : (originRun (n + 26)).u = some n := by
  rw [operational_origin_contract]
  exact origin_delivery n

theorem operational_origin_unique (a b n : Nat)
    (ha : (originRun a).u = some n) (hb : (originRun b).u = some n) : a = b := by
  rw [operational_origin_contract] at ha hb
  unfold outputOrigin at ha hb
  split at ha
  next h26a =>
    split at hb
    next h26b =>
      have ha' : a - 26 = n := Option.some.inj ha
      have hb' : b - 26 = n := Option.some.inj hb
      omega
    next h => contradiction
  next h => contradiction

theorem operational_origin_order (a b : Nat) (h : a < b) :
    (originRun (a + 26)).u = some a ∧
    (originRun (b + 26)).u = some b ∧ a + 26 < b + 26 :=
  ⟨operational_origin_delivery a, operational_origin_delivery b, by omega⟩

theorem reload_origin_delivery (seed : Word) (input : Nat → Input) (t : Nat)
    (h : (input t).ld = true) :
    (run seed input (t + 28)).u = temper (input t).seed ∧
    (originRun (t + 28)).u = some (t + 2) := by
  constructor
  · exact reload_delivery seed input t h
  · have ht : t + 28 = (t + 2) + 26 := by omega
    rw [ht, operational_origin_delivery]

theorem equal_payload_operational_origins :
    (run 0 noLoad 26).u = (run 0 noLoad 27).u ∧
    (originRun 26).u = some 0 ∧ (originRun 27).u = some 1 := by
  constructor
  · exact (zero_seed_output 26).trans (zero_seed_output 27).symm
  constructor
  · exact operational_origin_delivery 0
  · exact operational_origin_delivery 1

/-- Complete independent values/state contract with operational event identity.
All configuration words, total input histories, and finite horizons are covered;
there is no nonzero seed, idle-load, or child-correctness assumption. -/
theorem complete_contract (seed : Word) (input : Nat → Input) (horizon : Nat) :
    execute seed input horizon = (List.range horizon).map (outputSpec seed input) ∧
    (∀ t : Nat, run seed input t = referenceState seed input t) ∧
    (∀ t : Nat, (originRun t).u = outputOrigin t) ∧
    (execute seed input horizon).length = horizon := by
  exact ⟨(value_contract seed input horizon).1, state_refinement seed input,
    operational_origin_contract, output_shape seed input horizon⟩

end Casper.Blocks.Tt800Uprng

namespace Casper.Blocks.Tt800Uprng
namespace Simulink
open Casper.Simulink

def inputs : Ports := join (single (unsignedTy 32)) (single flagTy)
def outputs : Ports := single (unsignedTy 32)

def pins (x : Stream inputs) (t : Nat) : Input :=
  ⟨(x t).data (.inl ()), (x t).data (.inr ()) == 1⟩

/-- Align the sideband with the injection clock tracked by the origin machine. -/
def block (seed : Word) : SimulinkBlock inputs outputs :=
  ⟨fun x t => ⟨fun _ => (run seed (pins x) t).u,
    ((originRun t).u.map (pulses x)).getD false⟩⟩

theorem spec (seed : Word) (x : Stream inputs) (t : Nat) :
    ((block seed).run x t).data () = outputSpec seed (pins x) t := by
  change (run seed (pins x) t).u = _
  rw [(complete_contract seed (pins x) (t + 1)).2.1 t]
  rfl

theorem sync (seed : Word) : SyncContract (block seed) 26 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change (true && ((originRun t).u.map (pulses x)).getD false) = _
  rw [operational_origin_contract]
  unfold outputOrigin shift
  split <;> simp

end Simulink
end Casper.Blocks.Tt800Uprng
