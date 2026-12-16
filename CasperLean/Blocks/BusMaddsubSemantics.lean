import CasperLean.Blocks.BusMaddsubArithmetic
import CasperLean.Blocks.BusMaddsubHistory
import CasperLean.Core.Ports

/-! Execution of the repaired generated operand muxes, enabled hold registers,
free-running arithmetic pipelines, and admission-token delays. The independent
specification selects operand source clocks from the complete input history.
No equivalence to MATLAB or vendor primitive execution is assumed. -/
namespace Casper.BusMaddsub

structure Inputs where
  a : Stream Word
  b : Stream Word
  c : Stream Word
  enable : Nat → Bool

structure Packet where
  abOrigin : Nat
  cOrigin : Nat
  sampledAt : Nat
  value : Except EvalError Word
  deriving Repr

def abFrames (input : Inputs) : Stream (Casper.BusMultFamily.Packet (Word × Word)) :=
  fun t => do
    let a ← input.a t
    let b ← input.b t
    pure ⟨t, (a, b)⟩

def cFrames (input : Inputs) : Stream (Casper.BusMultFamily.Packet Word) :=
  fun t => (input.c t).map fun word => ⟨t, word⟩

/-- A and B use separate instances of the same hold helper with the same
admission bit. Grouping them preserves that common source-clock selection. -/
def heldABFrames (r : Resolved) (input : Inputs) :
    Stream (Casper.BusMultFamily.Packet (Word × Word)) :=
  if r.asyncAdd then holdInput input.enable (abFrames input) else abFrames input

def replicatedAB (r : Resolved) (input : Inputs) :
    Stream (Casper.BusMultFamily.Packet (Word × Word)) :=
  Casper.BusMultFamily.registers
    (Casper.BusMultFamily.mapStream (Casper.BusMultFamily.Packet.map (replicateAB r))
      (heldABFrames r input)) r.abDelay

def products (r : Resolved) (input : Inputs) :
    Stream (Casper.BusMultFamily.Packet (List (Except EvalError Int))) :=
  Casper.BusMultFamily.registers
    (Casper.BusMultFamily.mapStream (Casper.BusMultFamily.Packet.map (multiplyFrame r))
      (replicatedAB r input)) r.multDelay

/-- The product admission bit is delayed by the full multiplier latency.
A zero delay is a wire, including in the asynchronous configuration. -/
def gate (r : Resolved) (input : Inputs) (t : Nat) : Bool :=
  (Casper.BusMultFamily.registers (fun k => some (input.enable k)) r.enDelay t).getD false

def gateSpec (r : Resolved) (input : Inputs) (t : Nat) : Bool :=
  if r.enDelay ≤ t then input.enable (t - r.enDelay) else false

theorem gate_contract (r : Resolved) (input : Inputs) : gate r input = gateSpec r input := by
  funext t
  simp only [gate, gateSpec, Casper.BusMultFamily.registers_clock]
  split <;> rfl

/-- C alignment precedes C replication. Both are free-running delays, whose
sum is cDelay; the C hold mux follows them and uses product_valid. -/
def rawCPath (r : Resolved) (input : Inputs) :
    Stream (Casper.BusMultFamily.Packet Word) :=
  Casper.BusMultFamily.registers
    (Casper.BusMultFamily.mapStream (Casper.BusMultFamily.Packet.map (replicateC r))
      (cFrames input)) r.cDelay

def cPath (r : Resolved) (input : Inputs) : Stream (Casper.BusMultFamily.Packet Word) :=
  if r.asyncAdd then holdInput (gate r input) (rawCPath r input) else rawCPath r input

def addInput (r : Resolved) (input : Inputs) (t : Nat) : Option Packet := do
  let p ← products r input t
  let c ← cPath r input t
  pure ⟨p.origin, c.origin, t, packFrame r (addFrame r p.value c.value)⟩

/-- The repaired AddSub primitives have en=off: bubbles never stall these
registers. Repeated operands are produced by the input hold muxes instead. -/
def executeData (r : Resolved) (input : Inputs) (t : Nat) : Option Packet :=
  Casper.BusMultFamily.registers (addInput r input) r.addDelay t

/-- dvalid preserves the external enable through the complete clocked
multiplier-plus-adder latency; zero total latency is a direct connection. -/
def executeValid (r : Resolved) (input : Inputs) (t : Nat) : Option (Option Bool) :=
  if r.asyncAdd then
    some (Casper.BusMultFamily.registers (fun k => some (input.enable k))
      (r.enDelay + r.addDelay) t)
  else none

/-- The A/B input clock is selected before the multiplier pipeline. -/
def abSampleTime (r : Resolved) (input : Inputs) (t : Nat) : Option Nat :=
  if r.multiplierDelay ≤ t then
    if r.asyncAdd then heldTime input.enable (t - r.multiplierDelay)
    else some (t - r.multiplierDelay)
  else none

/-- The C hold selects an adder-input clock, then the alignment/replication
delays determine the original external C clock. -/
def cSampleTime (r : Resolved) (input : Inputs) (t : Nat) : Option Nat :=
  let selected := if r.asyncAdd then heldTime (gateSpec r input) t else some t
  selected.bind fun k => if r.cDelay ≤ k then some (k - r.cDelay) else none

theorem ab_sample_time_monotone (r : Resolved) (input : Inputs) (t u k : Nat)
    (ordered : t ≤ u) (selected : abSampleTime r input t = some k) :
    ∃ j, abSampleTime r input u = some j ∧ k ≤ j := by
  have ready : r.multiplierDelay ≤ t := by
    by_cases h : r.multiplierDelay ≤ t
    · exact h
    · simp [abSampleTime, h] at selected
  have ready' : r.multiplierDelay ≤ u := by omega
  cases ha : r.asyncAdd with
  | false =>
      simp only [abSampleTime, ready, ha, Bool.false_eq_true, ite_true,
        ite_false, Option.some.injEq] at selected
      exact ⟨u - r.multiplierDelay, by simp [abSampleTime, ready', ha], by omega⟩
  | true =>
      simp only [abSampleTime, ready, ha, ite_true] at selected
      rcases held_time_monotone input.enable (t - r.multiplierDelay)
        (u - r.multiplierDelay) k (by omega) selected with ⟨j, atU, bound⟩
      exact ⟨j, by simp [abSampleTime, ready', ha, atU], bound⟩

theorem c_sample_time_monotone (r : Resolved) (input : Inputs) (t u k : Nat)
    (ordered : t ≤ u) (selected : cSampleTime r input t = some k) :
    ∃ j, cSampleTime r input u = some j ∧ k ≤ j := by
  cases ha : r.asyncAdd with
  | false =>
      simp only [cSampleTime, ha, Bool.false_eq_true, ite_false, Option.bind_some] at selected
      have ready : r.cDelay ≤ t := by
        by_cases h : r.cDelay ≤ t
        · exact h
        · simp [h] at selected
      have ready' : r.cDelay ≤ u := by omega
      simp only [ready, ite_true, Option.some.injEq] at selected
      exact ⟨u - r.cDelay, by simp [cSampleTime, ha, ready'], by omega⟩
  | true =>
      simp only [cSampleTime, ha, ite_true] at selected
      cases hs : heldTime (gateSpec r input) t with
      | none => simp [hs] at selected
      | some s =>
          simp only [hs, Option.bind_some] at selected
          have ready : r.cDelay ≤ s := by
            by_cases h : r.cDelay ≤ s
            · exact h
            · simp [h] at selected
          simp only [ready, ite_true, Option.some.injEq] at selected
          rcases held_time_monotone (gateSpec r input) t u s ordered hs with
            ⟨v, atU, later⟩
          have ready' : r.cDelay ≤ v := by omega
          exact ⟨v - r.cDelay, by simp [cSampleTime, ha, atU, ready'], by omega⟩

/-- Alignment is preserved even on bubbles: the delayed C admission history
selects exactly the same external clock as the A/B hold before multiplication. -/
theorem aligned_operand_clocks (r : Resolved) (input : Inputs) (t : Nat)
    (alignedEnable : r.enDelay = r.multiplierDelay) (alignedC : r.cDelay = r.multiplierDelay) :
    cSampleTime r input t = abSampleTime r input t := by
  cases ha : r.asyncAdd with
  | false => simp [cSampleTime, abSampleTime, ha, alignedC]
  | true =>
      simp only [cSampleTime, abSampleTime, ha, ite_true]
      have gateEq : gateSpec r input =
          (fun s => if r.multiplierDelay ≤ s then input.enable (s - r.multiplierDelay)
            else false) := by
        funext s
        simp [gateSpec, alignedEnable]
      rw [gateEq, held_time_delay]
      by_cases ready : r.multiplierDelay ≤ t
      · simp only [ready, ite_true]
        cases hs : heldTime input.enable (t - r.multiplierDelay) <;>
          simp [hs, alignedC]
      · simp [ready]

def productsSpec (r : Resolved) (input : Inputs) (t : Nat) :
    Option (Casper.BusMultFamily.Packet (List (Except EvalError Int))) := do
  let k ← abSampleTime r input t
  let a ← input.a k
  let b ← input.b k
  pure ⟨k, multiplyFrame r (replicateAB r (a, b))⟩

theorem products_contract (r : Resolved) (input : Inputs) (t : Nat) :
    products r input t = productsSpec r input t := by
  simp only [products, replicatedAB, Casper.BusMultFamily.registers_map,
    Casper.BusMultFamily.registers_compose, Casper.BusMultFamily.mapStream_compose]
  simp only [Casper.BusMultFamily.mapStream, Casper.BusMultFamily.registers_clock,
    productsSpec, abSampleTime, Resolved.multiplierDelay]
  by_cases ready : r.abDelay + r.multDelay ≤ t
  · simp only [ready, ite_true]
    cases ha : r.asyncAdd with
    | false =>
        simp [heldABFrames, ha, abFrames, Casper.BusMultFamily.Packet.map,
          Option.map_bind, Function.comp_def]
    | true =>
        simp only [heldABFrames, ha, ite_true, hold_input_contract]
        cases hs : heldTime input.enable (t - (r.abDelay + r.multDelay)) with
        | none => simp [hs]
        | some k =>
            cases hA : input.a k <;> cases hB : input.b k <;>
              simp [hs, abFrames, hA, hB, Casper.BusMultFamily.Packet.map,
                Function.comp_def]
  · simp [ready]

def rawCSpec (r : Resolved) (input : Inputs) (t : Nat) :
    Option (Casper.BusMultFamily.Packet Word) :=
  if r.cDelay ≤ t then
    (input.c (t - r.cDelay)).map fun c => ⟨t - r.cDelay, replicateC r c⟩
  else none

theorem raw_c_path_contract (r : Resolved) (input : Inputs) (t : Nat) :
    rawCPath r input t = rawCSpec r input t := by
  simp only [rawCPath, Casper.BusMultFamily.registers_map, Casper.BusMultFamily.mapStream,
    Casper.BusMultFamily.registers_clock, rawCSpec]
  split <;> simp [cFrames, Casper.BusMultFamily.Packet.map, Option.map_map,
    Function.comp_def]

def cPathSpec (r : Resolved) (input : Inputs) (t : Nat) :
    Option (Casper.BusMultFamily.Packet Word) := do
  let k ← cSampleTime r input t
  let c ← input.c k
  pure ⟨k, replicateC r c⟩

theorem c_path_contract (r : Resolved) (input : Inputs) (t : Nat) :
    cPath r input t = cPathSpec r input t := by
  cases ha : r.asyncAdd with
  | false =>
      simp only [cPath, ha, Bool.false_eq_true, ite_false, raw_c_path_contract,
        cPathSpec, cSampleTime, Option.bind_some]
      unfold rawCSpec
      split
      · simp [Option.map_eq_bind, Function.comp_def]
      · rfl
  | true =>
      simp only [cPath, ha, ite_true, hold_input_contract, gate_contract,
        cPathSpec, cSampleTime]
      cases hs : heldTime (gateSpec r input) t with
      | none => simp [hs]
      | some k =>
          simp only [hs, Option.bind_some, raw_c_path_contract]
          unfold rawCSpec
          split
          · simp [Option.map_eq_bind, Function.comp_def]
          · rfl

/-- Independent source-clock and fixed-point specification of one free-running
adder input. Source clocks, rather than coincident payloads, identify operands. -/
def sampleSpec (r : Resolved) (input : Inputs) (t : Nat) : Option Packet := do
  let ka ← abSampleTime r input t
  let kc ← cSampleTime r input t
  let a ← input.a ka
  let b ← input.b ka
  let c ← input.c kc
  pure ⟨ka, kc, t, busSpec r a b c⟩

theorem sample_contract (r : Resolved) (input : Inputs) (t : Nat) :
    addInput r input t = sampleSpec r input t := by
  simp only [addInput, products_contract, c_path_contract, productsSpec, cPathSpec, sampleSpec]
  cases hA : abSampleTime r input t with
  | none => simp [hA]
  | some ka =>
      cases hC : cSampleTime r input t with
      | none => simp [hA, hC]
      | some kc =>
          cases ha : input.a ka <;> cases hb : input.b ka <;> cases hc : input.c kc <;>
            simp [hA, hC, ha, hb, hc, frame_composition]

/-- Every adder register advances on every clock, in both public modes. -/
def sampleTime (r : Resolved) (_input : Inputs) (t : Nat) : Option Nat :=
  if r.addDelay ≤ t then some (t - r.addDelay) else none

def dataSpec (r : Resolved) (input : Inputs) (t : Nat) : Option Packet :=
  (sampleTime r input t).bind (sampleSpec r input)

def validSpec (r : Resolved) (input : Inputs) (t : Nat) : Option (Option Bool) :=
  if r.asyncAdd then
    some (if r.validDelay ≤ t then some (input.enable (t - r.validDelay)) else none)
  else none

theorem executeData_contract (r : Resolved) (input : Inputs) (t : Nat) :
    executeData r input t = dataSpec r input t := by
  simp only [executeData, dataSpec, sampleTime, Casper.BusMultFamily.registers_clock]
  split <;> simp [sample_contract]

theorem executeValid_contract (r : Resolved) (input : Inputs) (t : Nat) :
    executeValid r input t = validSpec r input t := by
  simp only [executeValid, validSpec, Casper.BusMultFamily.registers_clock,
    Resolved.validDelay]
  rfl

structure Observation where
  data : Option Packet
  dvalid : Option (Option Bool)
  deriving Repr

def execute (r : Resolved) (input : Inputs) (t : Nat) : Observation :=
  ⟨executeData r input t, executeValid r input t⟩

/-- Universal public contract: arbitrary resolved circuit, optional input
histories, Boolean admission history, and unbounded observation clock.
No child correctness, output behavior, no-overflow, or refinement hypothesis. -/
theorem complete_contract (r : Resolved) (input : Inputs) (t : Nat) :
    execute r input t = ⟨dataSpec r input t, validSpec r input t⟩ := by
  simp only [execute, executeData_contract, executeValid_contract]

inductive FamilyObservation where
  | rejected (issue : Issue)
  | empty
  | running (observation : Observation)
  deriving Repr

def evaluateFamily (p : Params) (input : Inputs) (t : Nat) : FamilyObservation :=
  match resolve p with
  | .error issue => .rejected issue
  | .ok none => .empty
  | .ok (some r) => .running (execute r input t)

theorem family_contract (p : Params) (input : Inputs) (t : Nat) :
    evaluateFamily p input t =
      match resolve p with
      | .error issue => .rejected issue
      | .ok none => .empty
      | .ok (some r) => .running ⟨dataSpec r input t, validSpec r input t⟩ := by
  unfold evaluateFamily
  cases resolve p with
  | error e => rfl
  | ok value => cases value <;> simp only [complete_contract]

def run (r : Resolved) (input : Inputs) (count : Nat) : List Observation :=
  (List.range count).map (execute r input)

theorem run_contract (r : Resolved) (input : Inputs) (count : Nat) :
    run r input count = (List.range count).map fun t =>
      Observation.mk (dataSpec r input t) (validSpec r input t) := by
  unfold run
  apply List.map_congr_left
  intro t _
  exact complete_contract r input t

theorem run_shape (r : Resolved) (input : Inputs) (count : Nat) :
    (run r input count).length = count := by simp [run]

theorem prefix_consistency (r : Resolved) (input : Inputs) (n m : Nat) (h : n ≤ m) :
    (run r input m).take n = run r input n := by
  simp only [run, Casper.BusMultFamily.take_map, List.take_range, Nat.min_eq_left h]

/-- Restated for held operands: the source clocks are the actual selected
admissions, and can precede the current wall clock by more than the latency. -/
theorem sample_identity (r : Resolved) (input : Inputs) (t : Nat) (packet : Packet)
    (h : sampleSpec r input t = some packet) :
    packet.sampledAt = t ∧ abSampleTime r input t = some packet.abOrigin ∧
      cSampleTime r input t = some packet.cOrigin := by
  unfold sampleSpec at h
  cases hA : abSampleTime r input t with
  | none => simp [hA] at h
  | some ka =>
      cases hC : cSampleTime r input t with
      | none => simp [hA, hC] at h
      | some kc =>
          cases ha : input.a ka <;> cases hb : input.b ka <;> cases hc : input.c kc <;>
            simp [hA, hC, ha, hb, hc] at h
          cases h
          exact ⟨rfl, rfl, rfl⟩

theorem output_identity (r : Resolved) (input : Inputs) (t : Nat) (packet : Packet)
    (h : executeData r input t = some packet) :
    sampleTime r input t = some packet.sampledAt ∧
      abSampleTime r input packet.sampledAt = some packet.abOrigin ∧
      cSampleTime r input packet.sampledAt = some packet.cOrigin := by
  rw [executeData_contract] at h
  unfold dataSpec at h
  cases hs : sampleTime r input t with
  | none => simp [hs] at h
  | some s =>
      simp [hs] at h
      have hi := sample_identity r input s packet h
      rcases hi with ⟨hclock, hA, hC⟩
      exact ⟨congrArg some hclock.symm, hclock ▸ hA, hclock ▸ hC⟩

/-- CASPER-025: asynchronous bubbles cannot postpone a previously admitted
sample. The arithmetic path has a fixed wall-clock latency in both modes. -/
theorem arithmetic_pipeline_free_running (r : Resolved) (input : Inputs) (k : Nat) :
    executeData r input (k + r.addDelay) = sampleSpec r input k := by
  simp [executeData, Casper.BusMultFamily.registers_clock, sample_contract]

theorem synchronous_delivery (r : Resolved) (input : Inputs) (k : Nat)
    (_sync : r.asyncAdd = false) :
    executeData r input (k + r.addDelay) = sampleSpec r input k :=
  arithmetic_pipeline_free_running r input k

theorem valid_clock_identity (r : Resolved) (input : Inputs) (t : Nat)
    (async : r.asyncAdd = true) :
    executeValid r input (t + r.validDelay) = some (some (input.enable t)) := by
  rw [executeValid_contract]
  simp [validSpec, async]

/-- Every asserted dvalid names exactly an earlier admission, with the full
clocked latency. Startup produces no false admission token. -/
theorem valid_event_clock (r : Resolved) (input : Inputs) (t : Nat)
    (async : r.asyncAdd = true) :
    executeValid r input t = some (some true) ↔
      ∃ k, input.enable k = true ∧ t = k + r.validDelay := by
  rw [executeValid_contract]
  simp only [validSpec, async, ite_true, Option.some.injEq]
  constructor
  · intro h
    split at h
    · rename_i ready
      simp only [Option.some.injEq] at h
      exact ⟨t - r.validDelay, h, by omega⟩
    · cases h
  · rintro ⟨k, accepted, rfl⟩
    simp [accepted]

theorem ab_sample_time_on_admission (r : Resolved) (input : Inputs) (k : Nat)
    (accepted : input.enable k = true) :
    abSampleTime r input (k + r.multiplierDelay) = some k := by
  cases ha : r.asyncAdd <;>
    simp [abSampleTime, ha, held_time_current input.enable k accepted]

theorem c_sample_time_on_admission (r : Resolved) (input : Inputs) (k : Nat)
    (alignedEnable : r.enDelay = r.multiplierDelay)
    (accepted : input.enable k = true) (ready : r.cDelay ≤ k + r.multiplierDelay) :
    cSampleTime r input (k + r.multiplierDelay) =
      some (k + r.multiplierDelay - r.cDelay) := by
  have token : gateSpec r input (k + r.multiplierDelay) = true := by
    simp [gateSpec, alignedEnable, accepted]
  cases ha : r.asyncAdd <;>
    simp [cSampleTime, ha, ready,
      held_time_current (gateSpec r input) (k + r.multiplierDelay) token]

theorem admitted_sample (r : Resolved) (input : Inputs) (k : Nat)
    (alignedEnable : r.enDelay = r.multiplierDelay)
    (accepted : input.enable k = true) (readyC : r.cDelay ≤ k + r.multiplierDelay)
    (a b c : Word) (hasA : input.a k = some a) (hasB : input.b k = some b)
    (hasC : input.c (k + r.multiplierDelay - r.cDelay) = some c) :
    sampleSpec r input (k + r.multiplierDelay) =
      some ⟨k, k + r.multiplierDelay - r.cDelay, k + r.multiplierDelay,
        busSpec r a b c⟩ := by
  simp [sampleSpec, ab_sample_time_on_admission r input k accepted,
    c_sample_time_on_admission r input k alignedEnable accepted readyC, hasA, hasB, hasC]

/-- Arbitrary later stalls cannot separate the result and its admission token.
The only data premises supply the input operands actually sampled by this
configuration; C alignment is handled separately below. -/
theorem admitted_clocked_delivery (r : Resolved) (input : Inputs) (k : Nat)
    (async : r.asyncAdd = true) (alignedEnable : r.enDelay = r.multiplierDelay)
    (accepted : input.enable k = true) (readyC : r.cDelay ≤ k + r.multiplierDelay)
    (a b c : Word) (hasA : input.a k = some a) (hasB : input.b k = some b)
    (hasC : input.c (k + r.multiplierDelay - r.cDelay) = some c) :
    execute r input (k + r.multiplierDelay + r.addDelay) =
      ⟨some ⟨k, k + r.multiplierDelay - r.cDelay, k + r.multiplierDelay,
        busSpec r a b c⟩, some (some true)⟩ := by
  have data := admitted_sample r input k alignedEnable accepted readyC a b c hasA hasB hasC
  have valid := valid_clock_identity r input k async
  simp only [Resolved.validDelay, alignedEnable, accepted, ← Nat.add_assoc] at valid
  simp [execute, arithmetic_pipeline_free_running, data, valid]

/-- CASPER-085: with align_c enabled, every admitted output combines A, B and C
from the same external clock, for any widths, formats, latency and input history. -/
theorem aligned_admitted_delivery (r : Resolved) (input : Inputs) (k : Nat)
    (async : r.asyncAdd = true) (alignedEnable : r.enDelay = r.multiplierDelay)
    (alignedC : r.cDelay = r.multiplierDelay) (accepted : input.enable k = true)
    (a b c : Word) (hasA : input.a k = some a) (hasB : input.b k = some b)
    (hasC : input.c k = some c) :
    execute r input (k + r.multiplierDelay + r.addDelay) =
      ⟨some ⟨k, k, k + r.multiplierDelay, busSpec r a b c⟩, some (some true)⟩ := by
  simpa [alignedC] using admitted_clocked_delivery r input k async alignedEnable
    accepted (by omega) a b c hasA hasB (by simpa [alignedC] using hasC)

/-- Asserted validity cannot relabel a held sample: its source identity is the
admission clock named by the token, including when payloads are equal. -/
theorem valid_aligned_output_identity (r : Resolved) (input : Inputs) (t : Nat)
    (packet : Packet) (async : r.asyncAdd = true)
    (alignedEnable : r.enDelay = r.multiplierDelay) (alignedC : r.cDelay = r.multiplierDelay)
    (valid : executeValid r input t = some (some true))
    (present : executeData r input t = some packet) :
    packet.abOrigin = t - r.validDelay ∧ packet.cOrigin = t - r.validDelay := by
  rcases (valid_event_clock r input t async).mp valid with ⟨k, accepted, clock⟩
  have identity := output_identity r input t packet present
  have sampled : packet.sampledAt = k + r.multiplierDelay := by
    have h := identity.1
    simp only [sampleTime, clock, Resolved.validDelay, alignedEnable] at h
    have ready : r.addDelay ≤ k + (r.multiplierDelay + r.addDelay) := by omega
    simp only [ready, ite_true, Option.some.injEq] at h
    omega
  have ab := identity.2.1
  have cc := identity.2.2
  rw [sampled, ab_sample_time_on_admission r input k accepted] at ab
  rw [sampled, c_sample_time_on_admission r input k alignedEnable accepted
    (by omega)] at cc
  simp only [Option.some.injEq] at ab cc
  constructor <;> simp [clock, alignedC] at * <;> omega

/-- CASPER-244: zero total latency is a direct token wire. No subtraction by
one, negative delay, or special undefined initial register is involved. -/
theorem zero_latency_valid_bypass (r : Resolved) (input : Inputs) (t : Nat)
    (async : r.asyncAdd = true) (zero : r.validDelay = 0) :
    executeValid r input t = some (some (input.enable t)) := by
  rw [executeValid_contract]
  simp [validSpec, async, zero]

end Casper.BusMaddsub

namespace Casper.BusMaddsub
namespace Simulink
open Casper.Simulink Casper.HW

variable (r : Resolved)

/-- A common frame clock exists only for free-running, aligned operands. -/
def aligned : Bool := !r.asyncAdd && r.cDelay == r.multiplierDelay

def inputs : Ports :=
  let operand := fun fs n => single (packed (BusMultFamily.Simulink.sourceWidth fs n))
  { join (operand r.fieldsA r.replicationA)
      (join (operand r.fieldsB r.replicationB)
        (join (operand r.fieldsC r.replicationC) (bus (Fin r.asyncAdd.toNat) flagTy)))
    with hasSync := aligned r }

def outputs : Ports :=
  { join (single (packed (r.lanes.map Lane.widthOut).sum)) (bus (Fin r.asyncAdd.toNat) flagTy)
    with hasSync := aligned r }

def encode (x : Casper.Simulink.Stream (inputs r)) : Inputs :=
  let pin := fun i t =>
    let v := (x t).tv i
    some (⟨v.ty.w, v.bits⟩ : Word)
  ⟨pin (.inl ()), pin (.inr (.inl ())), pin (.inr (.inr (.inl ()))),
    fun t => if h : 0 < r.asyncAdd.toNat then
      ((x t).data (.inr (.inr (.inr ⟨0, h⟩)))).toNat == 1 else true⟩

def decode (x : Casper.Simulink.Stream (inputs r)) (y : Observation) :
    PortFrame (outputs r) :=
  let data := (y.data.bind fun p => p.value.toOption.map (·.bits)).getD 0
  let valid := (y.dvalid.join.getD false).toNat
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun _ => data) (fun _ => valid) i),
    (y.data.map fun p => pulses x p.abOrigin).getD false⟩

def block : SimulinkBlock (inputs r) (outputs r) :=
  ⟨fun x t => decode r x (execute r (encode r x) t)⟩

theorem spec :
    Spec (block r) (fun x t =>
      let ins := encode r x
      decode r x ⟨dataSpec r ins t, validSpec r ins t⟩) := by
  intro x
  funext t
  exact congrArg (decode r x) (complete_contract r _ t)

theorem sync (h : aligned r = true) :
    SyncContract (block r) (r.multiplierDelay + r.addDelay) := by
  refine ⟨h, h, fun x => ?_⟩
  rw [spec r x]
  funext t
  change (aligned r && ((dataSpec r (encode r x) t).map
    fun p => pulses x p.abOrigin).getD false) = _
  rw [h, Bool.true_and]
  simp only [aligned, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  by_cases ht : r.addDelay ≤ t
  · by_cases hm : r.multiplierDelay ≤ t - r.addDelay
    · have hl : r.multiplierDelay + r.addDelay ≤ t := by omega
      simp only [dataSpec, sampleTime, ht, sampleSpec, abSampleTime, cSampleTime, h.1, h.2,
        Bool.false_eq_true, ↓reduceIte, Option.bind_some, hm, shift, hl, Nat.sub_sub,
        Nat.add_comm r.addDelay]
      rfl
    · have hl : ¬r.multiplierDelay + r.addDelay ≤ t := by omega
      simp [dataSpec, sampleTime, ht, sampleSpec, abSampleTime, hm, shift, hl]
  · have hl : ¬r.multiplierDelay + r.addDelay ≤ t := by omega
    simp [dataSpec, sampleTime, ht, shift, hl]

end Simulink
end Casper.BusMaddsub
