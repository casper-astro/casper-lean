import CasperLean.Core.Ports
import CasperLean.Blocks.CorrelationControlBlockNoise
import CasperLean.Blocks.CorrelationControlBlockMixer
import CasperLean.Blocks.CorrelationControlBlockSource

namespace CasperLean.CorrelationControlBlock

theorem configurations_exhaustive (mode : Mixer.Mode) :
    Source.interface.maskParameters = [] ∧
    (mode.val = 0 ∨ mode.val = 1 ∨ mode.val = 2 ∨ mode.val = 3 ∨ mode.val = 4 ∨ mode.val = 5) := by
  refine ⟨rfl, ?_⟩
  have h := mode.isLt
  omega

abbrev Trajectories := (bank : Fin 4) → (lane : Fin 14) → Nat → Noise.Word

/-- The full circuit state: 56 finite-support register words, four two-register
adder trees, and the eight-lane mixer. There are no environmental child outputs. -/
structure State where
  lfsr : Fin 4 → Fin 14 → Noise.Word
  tree : Fin 4 → Noise.TreeState
  mixer : Mixer.State

def initial (seeds : Noise.Seeds) : State :=
  { lfsr := fun bank lane => Noise.initial (Noise.polynomial bank lane) (seeds bank lane)
    tree := fun _ => Noise.treeInitial
    mixer := Mixer.emptyState }

/-- Source clock edge: every child and register pipeline updates simultaneously.
The mixer observes the current tree output, before this clock's tree update. -/
def tick (state : State) (input : Mixer.Lane → Int) (selector : Mixer.Mode) : State :=
  { lfsr := fun bank lane => Noise.step (Noise.polynomial bank lane) (state.lfsr bank lane)
    tree := fun bank => Noise.treeStep (state.tree bank)
      (fun lane => Noise.nibble (Noise.polynomial bank lane) (state.lfsr bank lane))
    mixer := Mixer.tick state.mixer input selector
      (fun bank => (state.tree bank).last.map Noise.centered) }

def run (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors) : Nat → State
  | 0 => initial seeds
  | t + 1 => tick (run seeds input selector t) (input t) (selector t)

def execute (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) (lane : Mixer.Lane) : Option Int :=
  ((run seeds input selector t).mixer.final lane).third

/-- Product decomposition used only in the implementation proof, not the public contract. -/
def decomposed (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) : State :=
  { lfsr := fun bank lane => Noise.run (Noise.polynomial bank lane) (seeds bank lane) t
    tree := fun bank => Noise.treeRun (fun s => Noise.samples seeds s bank) t
    mixer := Mixer.run input selector (Noise.output seeds) t }

theorem decomposition_initial (seeds : Noise.Seeds) (input : Mixer.Inputs)
    (selector : Mixer.Selectors) : decomposed seeds input selector 0 = initial seeds := rfl

theorem decomposition_step (seeds : Noise.Seeds) (input : Mixer.Inputs)
    (selector : Mixer.Selectors) (t : Nat) :
    decomposed seeds input selector (t + 1) =
      tick (decomposed seeds input selector t) (input t) (selector t) := rfl

/-- The actual recursive family execution closes every internal child. -/
theorem run_decomposition (seeds : Noise.Seeds) (input : Mixer.Inputs)
    (selector : Mixer.Selectors) (t : Nat) :
    run seeds input selector t = decomposed seeds input selector t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, ← decomposition_step]

theorem execute_eq_mixer (seeds : Noise.Seeds) (input : Mixer.Inputs)
    (selector : Mixer.Selectors) (t : Nat) (lane : Mixer.Lane) :
    execute seeds input selector t lane =
      Mixer.execute input selector (Noise.output seeds) t lane := by
  rw [execute, run_decomposition]
  rfl

/-- Primitive nibble value of an independently specified register trajectory. -/
def referenceNibble (q : Trajectories) (bank : Fin 4) (lane : Fin 14) (t : Nat) : Nat :=
  Noise.nibbleNat (Noise.polynomial bank lane) (q bank lane t)

/-- Independent ungrouped sum of all fourteen source nibbles, centered by105.
This definition uses neither the child interpreter nor its output function. -/
def referenceNoise (q : Trajectories) (t : Nat) (bank : Fin 4) : Int :=
  ((referenceNibble q bank 0 t + referenceNibble q bank 1 t +
    referenceNibble q bank 2 t + referenceNibble q bank 3 t +
    referenceNibble q bank 4 t + referenceNibble q bank 5 t +
    referenceNibble q bank 6 t + referenceNibble q bank 7 t +
    referenceNibble q bank 8 t + referenceNibble q bank 9 t +
    referenceNibble q bank 10 t + referenceNibble q bank 11 t +
    referenceNibble q bank 12 t + referenceNibble q bank 13 t : Nat) : Int) - 105

/-- Independent public value for external event t. The common sample uses
LFSR state t+1; coefficient, gate, and equalizer clocks are t+3, t+6, and t+7. -/
def expectedValue (q : Trajectories) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) (lane : Mixer.Lane) : Int :=
  if (selector (t + 6)).val = 0 then
    Mixer.sampleValue (input t lane) 0 lane (selector (t + 3)) (selector (t + 7))
  else Mixer.sampleValue (input t lane)
    (Mixer.wrap8 (referenceNoise q (t + 1) (Mixer.bank lane) *
      Mixer.commonTable.getD (selector (t + 3)).val 0 / 128))
    lane (selector (t + 3)) (selector (t + 7))

/-- The independent full-family contract contains register equations and the
public output equation; it does not assume any child implementation result. -/
def FamilyContract (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (output : Nat → Mixer.Lane → Option Int) : Prop :=
  ∃ q : Trajectories,
    (∀ bank lane, Noise.Recurrence (Noise.polynomial bank lane) (seeds bank lane) (q bank lane)) ∧
    (∀ t lane, output t lane = if t < 10 then none
      else some (expectedValue q input selector (t - 10) lane))

/-- Concrete trajectories are used to prove existence, never as contract hypotheses. -/
def trajectories (seeds : Noise.Seeds) : Trajectories :=
  fun bank lane => Noise.run (Noise.polynomial bank lane) (seeds bank lane)

theorem trajectories_recurrence (seeds : Noise.Seeds) (bank : Fin 4) (lane : Fin 14) :
    Noise.Recurrence (Noise.polynomial bank lane) (seeds bank lane) (trajectories seeds bank lane) :=
  Noise.all_children seeds bank lane

theorem trajectories_unique (seeds : Noise.Seeds) (q : Trajectories)
    (h : ∀ bank lane, Noise.Recurrence (Noise.polynomial bank lane) (seeds bank lane) (q bank lane)) :
    q = trajectories seeds := by
  funext bank lane
  apply Noise.recurrence_unique
  · have hw := Noise.polynomial_width bank lane
    omega
  · exact h bank lane

/-- The two registered tree stages explain the one-clock offset of source
LFSR state relative to the original external input in the final contract. -/
theorem internal_noise_exact (seeds : Noise.Seeds) (t : Nat) (bank : Fin 4) :
    Noise.output seeds (t + 3) bank =
      some (referenceNoise (trajectories seeds) (t + 1) bank) := by
  change Noise.output seeds ((t + 1) + 2) bank = _
  rw [Noise.output_exact]
  rfl

theorem exact_output (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) (lane : Mixer.Lane) :
    execute seeds input selector (t + 10) lane =
      some (expectedValue (trajectories seeds) input selector t lane) := by
  rw [execute_eq_mixer, Mixer.exact_latency]
  unfold Mixer.sampleContract expectedValue
  rw [internal_noise_exact]
  split <;> rfl

theorem all_clocks (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) (lane : Mixer.Lane) :
    execute seeds input selector t lane = if t < 10 then none
      else some (expectedValue (trajectories seeds) input selector (t - 10) lane) := by
  by_cases h : t < 10
  · rw [if_pos h, execute_eq_mixer, Mixer.execute_eq_circuit,
      Mixer.circuitOutput_unfilled input selector (Noise.output seeds) t lane h]
  · rw [if_neg h]
    have ht : t = (t - 10) + 10 := by omega
    calc
      execute seeds input selector t lane =
          execute seeds input selector ((t - 10) + 10) lane :=
        congrArg (fun k => execute seeds input selector k lane) ht
      _ = some (expectedValue (trajectories seeds) input selector (t - 10) lane) :=
        exact_output seeds input selector (t - 10) lane

/-- Principal theorem: every resolved seed configuration and every unbounded
legal input/control history satisfies the independent complete-family contract. -/
theorem complete_contract (seeds : Noise.Seeds) (input : Mixer.Inputs)
    (selector : Mixer.Selectors) : FamilyContract seeds input selector (execute seeds input selector) := by
  exact ⟨trajectories seeds, trajectories_recurrence seeds, all_clocks seeds input selector⟩

/-- The public specification determines a unique output history. -/
theorem contract_unique (seeds : Noise.Seeds) (input : Mixer.Inputs)
    (selector : Mixer.Selectors) (output output' : Nat → Mixer.Lane → Option Int)
    (h : FamilyContract seeds input selector output)
    (h' : FamilyContract seeds input selector output') : output = output' := by
  rcases h with ⟨q, hq, ho⟩
  rcases h' with ⟨q', hq', ho'⟩
  rw [trajectories_unique seeds q hq] at ho
  rw [trajectories_unique seeds q' hq'] at ho'
  funext t lane
  exact (ho t lane).trans (ho' t lane).symm

theorem startup (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) (lane : Mixer.Lane) (h : t < 10) : execute seeds input selector t lane = none := by
  rw [all_clocks, if_pos h]

/-- Every lane produces a sample every clock after fill, without fairness assumptions. -/
theorem productive (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) (lane : Mixer.Lane) :
    ∃ value, execute seeds input selector (t + 10) lane = some value :=
  ⟨expectedValue (trajectories seeds) input selector t lane, exact_output _ _ _ _ _⟩

theorem exact_presence (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) (lane : Mixer.Lane) :
    (∃ value, execute seeds input selector t lane = some value) ↔ 10 ≤ t := by
  rw [all_clocks]
  by_cases h : t < 10
  · simp [h, show ¬ 10 ≤ t by omega]
  · simp [h, show 10 ≤ t by omega]

theorem expectedValue_bounds (q : Trajectories) (input : Mixer.Inputs)
    (selector : Mixer.Selectors) (t : Nat) (lane : Mixer.Lane) :
    -128 ≤ expectedValue q input selector t lane ∧ expectedValue q input selector t lane < 128 := by
  unfold expectedValue
  split <;> exact Mixer.sampleValue_bounds _ _ _ _ _

theorem output_bounds (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) (lane : Mixer.Lane) (value : Int) (h : execute seeds input selector t lane = some value) :
    -128 ≤ value ∧ value < 128 := by
  rw [all_clocks] at h
  split at h
  · cases h
  · have he : expectedValue (trajectories seeds) input selector (t - 10) lane = value :=
      Option.some.inj h
    rw [← he]
    exact expectedValue_bounds _ _ _ _ _

/-- Encode each public signed code into its exact eight-bit hardware representation. -/
def packedOutput (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors)
    (t : Nat) (lane : Mixer.Lane) : Option (BitVec 8) :=
  (execute seeds input selector t lane).map (BitVec.ofInt 8)

/-- Packing preserves startup and every numerical result; decoding recovers the proved code. -/
theorem packed_output_decodes (seeds : Noise.Seeds) (input : Mixer.Inputs)
    (selector : Mixer.Selectors) (t : Nat) (lane : Mixer.Lane) :
    (packedOutput seeds input selector t lane).map BitVec.toInt =
      execute seeds input selector t lane := by
  unfold packedOutput
  cases h : execute seeds input selector t lane with
  | none => rfl
  | some value =>
    have hv := output_bounds seeds input selector t lane value h
    change some ((BitVec.ofInt 8 value).toInt) = some value
    rw [BitVec.toInt_ofInt_eq_self (by decide : 0 < 8) hv.1 hv.2]

def outputs (seeds : Noise.Seeds) (input : Mixer.Inputs) (selector : Mixer.Selectors) (t : Nat) :
    List (Option Int) := List.ofFn (execute seeds input selector t)

theorem eight_output_lanes (seeds : Noise.Seeds) (input : Mixer.Inputs)
    (selector : Mixer.Selectors) (t : Nat) : (outputs seeds input selector t).length = 8 := by
  simp [outputs]

/-- Declared result code metadata: eight signed bits with seven fractional bits. -/
def outputMetadata : Nat × Nat × Bool := (8, 7, true)

theorem output_metadata : outputMetadata = (8, 7, true) := rfl

theorem bit_input_contract (seeds : Noise.Seeds) (width : Mixer.Lane → Nat)
    (input : (t : Nat) → (lane : Mixer.Lane) → BitVec (width lane))
    (selector : Mixer.Selectors) :
    FamilyContract seeds (Mixer.fromBits width input) selector
      (execute seeds (Mixer.fromBits width input) selector) := complete_contract _ _ _

/-- Full circuit state depends only on the finite input prefix already clocked. -/
theorem prefix_consistency (seeds : Noise.Seeds) (input input' : Mixer.Inputs)
    (selector selector' : Mixer.Selectors) (t : Nat)
    (hi : ∀ n, n < t → input n = input' n)
    (hs : ∀ n, n < t → selector n = selector' n) :
    run seeds input selector t = run seeds input' selector' t := by
  rw [run_decomposition, run_decomposition]
  have hm := Mixer.prefix_consistency input input' selector selector'
    (Noise.output seeds) (Noise.output seeds) t hi hs (fun _ _ => rfl)
  unfold decomposed
  rw [hm]

theorem event_time_injective (a b : Nat) (h : a + 10 = b + 10) : a = b :=
  Mixer.no_duplicate_event_time a b h

theorem event_order (a b : Nat) (h : a < b) : a + 10 < b + 10 := Mixer.no_reordering a b h

/-- A productive witness for every one of the six modes using all saved default seeds. -/
theorem default_all_modes_productive (mode : Mixer.Mode) (t : Nat) (lane : Mixer.Lane) :
    ∃ value, execute Noise.defaultSeeds (Mixer.constantInput 0) (Mixer.constantSelector mode)
      (t + 10) lane = some value ∧ -128 ≤ value ∧ value < 128 := by
  refine ⟨expectedValue (trajectories Noise.defaultSeeds) (Mixer.constantInput 0)
    (Mixer.constantSelector mode) t lane, exact_output _ _ _ _ _, ?_⟩
  exact expectedValue_bounds _ _ _ _ _

/-- The complete pinned-default family preserves its nontransparent mode-zero behavior. -/
theorem default_bypass_witness :
    execute Noise.defaultSeeds (Mixer.constantInput 64) (Mixer.constantSelector ⟨0, by decide⟩)
      10 ⟨0, by decide⟩ = some 52 ∧
    execute Noise.defaultSeeds (Mixer.constantInput 64) (Mixer.constantSelector ⟨0, by decide⟩)
      10 ⟨4, by decide⟩ = some 61 := by
  constructor <;> rw [show 10 = 0 + 10 from rfl, exact_output] <;> rfl

def zeroSeeds : Noise.Seeds := fun _ _ => Noise.zeroSeed

theorem zero_reference (t : Nat) (bank : Fin 4) :
    referenceNoise (trajectories zeroSeeds) t bank = -105 := by
  simp [referenceNoise, referenceNibble, trajectories, zeroSeeds, Noise.zero_absorbing,
    Noise.nibbleNat, Noise.feedback, Noise.zeroSeed]

/-- Zero seeds are legal and remain productive deterministic sources. The differing
mode-five equalizers are observable in the fully composed family. -/
theorem zero_seed_mode_five_asymmetry (t : Nat) :
    execute zeroSeeds (Mixer.constantInput 0) (Mixer.constantSelector ⟨5, by decide⟩)
      (t + 10) ⟨0, by decide⟩ = some (-96) ∧
    execute zeroSeeds (Mixer.constantInput 0) (Mixer.constantSelector ⟨5, by decide⟩)
      (t + 10) ⟨4, by decide⟩ = some (-88) := by
  constructor <;> rw [exact_output] <;>
    simp [expectedValue, Mixer.constantSelector, Mixer.constantInput, zero_reference,
      Mixer.sampleValue, Mixer.mainTable, Mixer.commonTable, Mixer.eqFirstTable,
      Mixer.eqLastTable, Mixer.wrap8] <;>
    decide

end CasperLean.CorrelationControlBlock

namespace CasperLean.CorrelationControlBlock
namespace Simulink
open Casper.Simulink

def inputs (width : Mixer.Lane → Nat) : Ports :=
  join ⟨Mixer.Lane, fun i => signedTy (width i) 7, true⟩ (single (unsignedTy 3))

def outputs : Ports := bus Mixer.Lane (signedTy 8 7)

def samples {w : Mixer.Lane → Nat} (x : Stream (inputs w)) : Mixer.Inputs :=
  Mixer.fromBits w fun t i => (x t).data (.inl i)

/-- The caller chooses how to totalize selector codes 6 and 7 outside the model. -/
def modes {w : Mixer.Lane → Nat} (fallback : Mixer.Mode) (x : Stream (inputs w)) :
    Mixer.Selectors :=
  fun t => (Mixer.modelSelector ((x t).data (.inr ())).toNat).getD fallback

def block (seeds : Noise.Seeds) (w : Mixer.Lane → Nat) (fallback : Mixer.Mode) :
    SimulinkBlock (inputs w) outputs :=
  ⟨fun x t => ⟨fun i =>
    BitVec.ofInt 8 ((execute seeds (samples x) (modes fallback x) t i).getD 0),
    shift 10 false (pulses x) t⟩⟩

theorem spec (seeds : Noise.Seeds) (w : Mixer.Lane → Nat) (fallback : Mixer.Mode)
    (x : Stream (inputs w)) (t : Nat) (i : Mixer.Lane) :
    ((block seeds w fallback).run x t).data i = BitVec.ofInt 8 (if t < 10 then 0
      else expectedValue (trajectories seeds) (samples x) (modes fallback x) (t - 10) i) := by
  obtain ⟨q, hq, ho⟩ := complete_contract seeds (samples x) (modes fallback x)
  rw [trajectories_unique seeds q hq] at ho
  change BitVec.ofInt 8 ((execute seeds _ _ t i).getD 0) = _
  rw [ho]
  split <;> rfl

theorem sync (seeds : Noise.Seeds) (w : Mixer.Lane → Nat) (fallback : Mixer.Mode) :
    SyncContract (block seeds w fallback) 10 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  exact Bool.true_and _

end Simulink
end CasperLean.CorrelationControlBlock
