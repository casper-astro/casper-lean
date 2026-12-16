import CasperLean.Core.Ports
import CasperLean.Blocks.GaussianRandomNumberGenerator

/-! Complete public contract for the literal fixed eight-lane source.  The
executable path is the register-vector LFSR machine followed by the represented
pipelined unsigned adder graph and signed eight-bit subtraction.  The independent
specification uses scalar linear recurrences, a flat fourteen-term sum, and an
explicit contributing clock for every lane. -/

namespace Casper.GaussianRandomNumberGenerator

/-- The actual eight-bit payload; the origin list is ghost event identity, not
an additional physical output or a vendor valid signal. -/
structure Output where
  word : Fin 256
  contributors : List (Component × Nat)
  deriving DecidableEq

def encode8 (z : Int) : Fin 256 :=
  ⟨(z % 256).toNat, by
    have h0 := Int.emod_nonneg z (by decide : (256 : Int) ≠ 0)
    have h1 := Int.emod_lt_of_pos z (by decide : (0 : Int) < 256)
    omega⟩

def decode8 (word : Fin 256) : Int :=
  if word.val < 128 then Int.ofNat word.val else Int.ofNat word.val - 256

def finish (token : Tagged) : Output :=
  ⟨encode8 (Int.ofNat token.value - 105), token.origins⟩

def componentInput (reset : Nat → Bool) (lane : Lane)
    (component : Component) (t : Nat) : Nat :=
  word4 (sourceConfig lane component) (lfsrRun (sourceConfig lane component) reset t)

def execute (reset : Nat → Bool) (lane : Lane) (t : Nat) : Option Output :=
  (evalTree (adderTree (shortPipeline lane)) (componentInput reset lane) t).map finish

/-- Independent flat arithmetic, indexed by the last reset epoch. -/
def mathematicalValue (reset : Nat → Bool) (lane : Lane) (event : Nat) : Int :=
  Int.ofNat (flatSum (fun component =>
    serialWord (sourceConfig lane component) (resetAge reset event))) - 105

def specifiedOutput (reset : Nat → Bool) (lane : Lane) (event : Nat) : Output :=
  ⟨encode8 (mathematicalValue reset lane event), origins event⟩

theorem component_word_bound (reset : Nat → Bool) (lane : Lane)
    (component : Component) (t : Nat) : componentInput reset lane component t ≤ 15 :=
  word4_bound _ _

theorem component_refinement (reset : Nat → Bool) (lane : Lane)
    (component : Component) (t : Nat) :
    componentInput reset lane component t =
      serialWord (sourceConfig lane component) (resetAge reset t) :=
  lfsr_word_refines_serial _ _ _

theorem mathematical_value_bound (reset : Nat → Bool) (lane : Lane) (event : Nat) :
    -105 ≤ mathematicalValue reset lane event ∧ mathematicalValue reset lane event ≤ 105 := by
  have h := flatSum_bound (fun component =>
    serialWord (sourceConfig lane component) (resetAge reset event))
    (fun component => serialWord_bound _ _)
  unfold mathematicalValue
  simp only [Int.ofNat_eq_natCast]
  omega

theorem decode_encode8 (z : Int) (lo : -128 ≤ z) (hi : z < 128) :
    decode8 (encode8 z) = z := by
  have h0 := Int.emod_nonneg z (by decide : (256 : Int) ≠ 0)
  have h1 := Int.emod_lt_of_pos z (by decide : (0 : Int) < 256)
  unfold decode8 encode8
  dsimp
  split <;> omega

/-- Every public output for every finite clock of every reset history.  Startup
absence is the repository model's unspecified-pipeline convention. -/
theorem complete_contract (reset : Nat → Bool) (lane : Lane) (t : Nat) :
    execute reset lane t =
      if pipelineLatency lane ≤ t then
        some (specifiedOutput reset lane (t - pipelineLatency lane))
      else none := by
  unfold execute
  rw [adder_tree_correct (shortPipeline lane) (componentInput reset lane)
    (component_word_bound reset lane) t]
  change (if pipelineLatency lane ≤ t then
    some (Tagged.mk (flatSum (fun c => componentInput reset lane c (t - pipelineLatency lane)))
      (origins (t - pipelineLatency lane))) else none).map finish = _
  by_cases h : pipelineLatency lane ≤ t
  · simp only [h, ite_true, Option.map_some, finish, specifiedOutput,
      mathematicalValue, component_refinement]
  · simp [h]

/-- The state result discharges every internal LFSR obligation in the public
contract; it contains no assumed child behavior. -/
theorem complete_state_contract (reset : Nat → Bool) (lane : Lane)
    (component : Component) (t : Nat) (i : Fin (registerLength lane)) :
    lfsrRun (sourceConfig lane component) reset t i =
      serialBit (sourceConfig lane component) (4 * resetAge reset t + i.val) :=
  lfsr_state_refines_serial _ _ _ _

theorem output_at_latency (reset : Nat → Bool) (lane : Lane) (event : Nat) :
    execute reset lane (event + pipelineLatency lane) =
      some (specifiedOutput reset lane event) := by
  rw [complete_contract]
  simp

theorem output_startup (reset : Nat → Bool) (lane : Lane) (t : Nat)
    (h : t < pipelineLatency lane) : execute reset lane t = none := by
  rw [complete_contract]
  simp [show ¬ pipelineLatency lane ≤ t by omega]

theorem productive (reset : Nat → Bool) (lane : Lane) (event : Nat) :
    ∃ output, execute reset lane (event + pipelineLatency lane) = some output :=
  ⟨specifiedOutput reset lane event, output_at_latency reset lane event⟩

theorem specified_value_exact (reset : Nat → Bool) (lane : Lane) (event : Nat) :
    decode8 (specifiedOutput reset lane event).word = mathematicalValue reset lane event := by
  have h := mathematical_value_bound reset lane event
  exact decode_encode8 _ (by omega) (by omega)

theorem specified_value_range (reset : Nat → Bool) (lane : Lane) (event : Nat) :
    -105 ≤ decode8 (specifiedOutput reset lane event).word ∧
      decode8 (specifiedOutput reset lane event).word ≤ 105 := by
  rw [specified_value_exact]
  exact mathematical_value_bound _ _ _

theorem output_word_width (output : Output) : output.word.val < 256 := output.word.isLt

/-- Every one of the fourteen component events is carried through the actual
adder network.  Equal payloads do not erase lane/component/clock identity. -/
theorem output_contributors (reset : Nat → Bool) (lane : Lane) (event : Nat) :
    (execute reset lane (event + pipelineLatency lane)).map Output.contributors =
      some (origins event) := by
  rw [output_at_latency]
  rfl

theorem origins_index (event : Nat) (component : Component) :
    (origins event)[component.val]? = some (component, event) := by
  have h : origins event = List.ofFn (fun c : Component => (c, event)) := rfl
  rw [h, List.getElem?_ofFn]
  simp [component.isLt]

/-- Every source component appears exactly at its own index, with its exact
contributing clock; the delivered list has neither missing nor repeated events. -/
theorem delivered_no_loss_or_duplication (reset : Nat → Bool) (lane : Lane) (event : Nat) :
    ∃ output, execute reset lane (event + pipelineLatency lane) = some output ∧
      output.contributors.length = 14 ∧ output.contributors.Nodup ∧
      ∀ component : Component,
        output.contributors[component.val]? = some (component, event) := by
  exact ⟨specifiedOutput reset lane event, output_at_latency reset lane event,
    origins_length event, origins_nodup event, origins_index event⟩

theorem origins_distinguish_events (a b : Nat) : origins a = origins b ↔ a = b := by
  constructor
  · intro h
    have hhead := congrArg List.head? h
    simpa [origins] using hhead
  · intro h
    exact congrArg origins h

theorem delivery_time_unique (lane : Lane) (a b : Nat) :
    a + pipelineLatency lane = b + pipelineLatency lane ↔ a = b := by omega

theorem delivery_order (lane : Lane) (a b : Nat) (h : a < b) :
    a + pipelineLatency lane < b + pipelineLatency lane := by omega

/-- A reset changes the register state at the next clock. Existing adder tokens
continue through their pipeline; no reset port is invented on these adders. -/
theorem reset_delivery (reset : Nat → Bool) (lane : Lane) (t : Nat)
    (h : reset t = true) :
    execute reset lane (t + 1 + pipelineLatency lane) =
      some (specifiedOutput (fun _ => true) lane (t + 1)) := by
  rw [output_at_latency]
  congr 1
  unfold specifiedOutput mathematicalValue
  simp [resetAge, h]

theorem no_reset_value (lane : Lane) (event : Nat) :
    mathematicalValue (fun _ => false) lane event =
      Int.ofNat (flatSum (fun component => serialWord (sourceConfig lane component) event)) - 105 := by
  simp [mathematicalValue, resetAge_no_reset]

theorem held_reset_value (lane : Lane) (event : Nat) :
    mathematicalValue (fun _ => true) lane event =
      mathematicalValue (fun _ => false) lane 0 := by
  have h : resetAge (fun _ => true) event = 0 := by cases event <;> rfl
  simp only [mathematicalValue, h, resetAge]

/-- Permanently asserted reset remains a legal productive history: payloads
repeat the seed output while each clock retains its own event identity. -/
theorem held_reset_productive (lane : Lane) (event : Nat) :
    execute (fun _ => true) lane (event + pipelineLatency lane) =
      some ⟨encode8 (mathematicalValue (fun _ => false) lane 0), origins event⟩ := by
  rw [output_at_latency]
  simp only [specifiedOutput, held_reset_value]

theorem prefix_consistency (r s : Nat → Bool) (lane : Lane) (t : Nat)
    (h : ∀ k, k < t → r k = s k) : execute r lane t = execute s lane t := by
  have component_eq (event : Nat) (he : event ≤ t) (component : Component) :
      componentInput r lane component event = componentInput s lane component event := by
    unfold componentInput
    rw [lfsr_prefix_consistency (sourceConfig lane component) r s event
      (fun k hk => h k (by omega))]
  rw [complete_contract, complete_contract]
  by_cases ht : pipelineLatency lane ≤ t
  · have hv : (fun c => serialWord (sourceConfig lane c)
          (resetAge r (t - pipelineLatency lane))) =
        (fun c => serialWord (sourceConfig lane c)
          (resetAge s (t - pipelineLatency lane))) := by
      funext c
      rw [← component_refinement, ← component_refinement]
      exact component_eq _ (by omega) c
    simp only [ht, ite_true, specifiedOutput, mathematicalValue, hv]
  · simp [ht]

theorem duplicate_component_streams (reset : Nat → Bool) (t : Nat) :
    componentInput reset (3 : Lane) (3 : Component) t =
      componentInput reset (3 : Lane) (4 : Component) t := by
  unfold componentInput
  rw [source_duplicated_components]

/-- Distinguishing finite witnesses supplement the quantified contract. -/
theorem initial_values :
    (List.range 8).map (fun n =>
      Int.ofNat (flatSum (fun c => componentInput (fun _ => false) ⟨n % 8, Nat.mod_lt _ (by decide)⟩ c 0)) - 105) =
      [-7, -17, 9, 33, -4, 13, -9, -9] := by decide

theorem shorter_lane_witness :
    execute (fun _ => false) (3 : Lane) 2 =
      some ⟨encode8 33, origins 0⟩ ∧
    execute (fun _ => false) (0 : Lane) 2 = none := by
  constructor
  · decide
  · exact output_startup _ _ _ (by decide)

theorem reset_changes_value_witness :
    execute (fun _ => false) (0 : Lane) 5 = some ⟨encode8 (-9), origins 1⟩ ∧
    execute (fun _ => true) (0 : Lane) 5 = some ⟨encode8 (-7), origins 1⟩ := by
  constructor <;> decide

theorem unequal_lane_origins (event : Nat) :
    pipelineLatency (3 : Lane) = 2 ∧ pipelineLatency (0 : Lane) = 4 ∧
    event + pipelineLatency (3 : Lane) + 2 = event + pipelineLatency (0 : Lane) := by
  change 2 = 2 ∧ 4 = 4 ∧ event + 2 + 2 = event + 4
  omega

end Casper.GaussianRandomNumberGenerator

namespace Casper.GaussianRandomNumberGenerator
namespace Simulink
open Casper.Simulink

def inputs : Ports := noSync (single flagTy)
def outputs : Ports := noSync (bus Lane (signedTy 8))

def resetPin (x : Stream inputs) (t : Nat) : Bool := (x t).data () == 1

/-- Each lane has its own fill interval. Missing words read as zero. -/
def payload (y : Option Output) : BitVec 8 :=
  BitVec.ofNat 8 ((y.map (fun o => o.word.val)).getD 0)

def block : SimulinkBlock inputs outputs :=
  ⟨fun x t => ⟨fun i => payload (execute (resetPin x) i t), false⟩⟩

theorem spec (x : Stream inputs) (t : Nat) (i : Lane) :
    (block.run x t).data i =
      payload (if pipelineLatency i ≤ t then
        some (specifiedOutput (resetPin x) i (t - pipelineLatency i))
      else none) :=
  congrArg payload (complete_contract (resetPin x) i t)

end Simulink
end Casper.GaussianRandomNumberGenerator
