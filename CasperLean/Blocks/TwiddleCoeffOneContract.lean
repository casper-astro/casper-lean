/-
  Exact outcome contract for the existing `twiddle_coeff_1` Lean entry point.

  This file deliberately preserves the model's unconditional nonempty error.
  It does not silently turn the unreachable intended drawing into a working
  fixed-point implementation, and it makes no claim that the particular
  diagnostic has been observed in m2025a MATLAB/Simulink execution.
-/
import CasperLean.Core.Ports
import CasperLean.Blocks.Twiddle
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks.TwiddleCoeffOne

open Casper.HW

abbrev Streams := Array (Array (Option TV))

/-- The diagnostic actually returned by the existing Lean generator. -/
def linkedLatencyError : String :=
  "Unable to change parameter 'Latency' of block 'negate_real' because it is a linked block."

/-- Independent description of the only successfully generated circuit. -/
def emptyDrawing : Netlist TW := ⟨[], [], twName⟩

/-- Preserve generation errors rather than erasing them through `Netlist.sem`. -/
def execute (p : TwiddleP) (ins : Streams) (T : Nat) : Except String Streams := do
  let circuit ← twiddleCoeff1 p
  return circuit.run ins T

/-- The public outcome specification has no call to a generator or interpreter. -/
def contract (nInputs : Nat) : Except String Streams :=
  if nInputs = 0 then .ok #[] else .error linkedLatencyError

/-- Relational specification: a successful outcome has zero public outputs;
every positive lane count produces the stated error. -/
def OutcomeContract (nInputs : Nat) (result : Except String Streams) : Prop :=
  (nInputs = 0 ∧ result = .ok #[]) ∨
    (0 < nInputs ∧ result = .error linkedLatencyError)

theorem generation_partition (p : TwiddleP) :
    twiddleCoeff1 p =
      if p.nInputs = 0 then .ok emptyDrawing else .error linkedLatencyError := by
  by_cases h : p.nInputs = 0 <;>
    simp [twiddleCoeff1, h, emptyDrawing, linkedLatencyError] <;> rfl

theorem generated_empty (p : TwiddleP) (h : p.nInputs = 0) :
    twiddleCoeff1 p = .ok emptyDrawing := by
  simp [generation_partition, h]

theorem generated_error (p : TwiddleP) (h : 0 < p.nInputs) :
    twiddleCoeff1 p = .error linkedLatencyError := by
  simp [generation_partition, Nat.ne_of_gt h]

/-- Exhaustive and unique successful generation, including all otherwise unused
fields of the union parameter structure. -/
theorem generation_success_iff (p : TwiddleP) (circuit : Netlist TW) :
    twiddleCoeff1 p = .ok circuit ↔
      p.nInputs = 0 ∧ circuit = emptyDrawing := by
  by_cases h : p.nInputs = 0 <;>
    simp [generation_partition, h, eq_comm]

theorem generation_error_iff (p : TwiddleP) (message : String) :
    twiddleCoeff1 p = .error message ↔
      0 < p.nInputs ∧ message = linkedLatencyError := by
  by_cases h : p.nInputs = 0
  · simp [generation_partition, h]
  · have hp : 0 < p.nInputs := Nat.pos_of_ne_zero h
    simp [generation_partition, h, hp, eq_comm]

theorem empty_structure :
    emptyDrawing.blocks = [] ∧ emptyDrawing.wires = [] := by
  exact ⟨rfl, rfl⟩

theorem empty_primitive (node : TW) : emptyDrawing.prim node = none := by
  rfl

theorem empty_driver (node : TW) (port : Nat) :
    emptyDrawing.driver node port = none := by
  rfl

theorem successful_structure (p : TwiddleP) (circuit : Netlist TW)
    (h : twiddleCoeff1 p = .ok circuit) :
    circuit.blocks = [] ∧ circuit.wires = [] := by
  rcases (generation_success_iff p circuit).mp h with ⟨_, rfl⟩
  exact empty_structure

/-- There are no instantiated children, memories, arithmetic units, or ports
whose desired behavior could be hidden in a semantic assumption. -/
theorem successful_no_primitive (p : TwiddleP) (circuit : Netlist TW)
    (h : twiddleCoeff1 p = .ok circuit) (node : TW) :
    circuit.prim node = none := by
  rcases (generation_success_iff p circuit).mp h with ⟨_, rfl⟩
  exact empty_primitive node

theorem empty_clean : emptyDrawing.clean = emptyDrawing := by
  rfl

/-- Actual scheduler initialization has no slots, rather than slots containing
unknown or absent values. -/
theorem empty_initial_state :
    (Array.replicate emptyDrawing.blocks.length none : Netlist.RunState) = #[] := by
  rfl

theorem empty_scan (ins : Streams) (T : Nat) :
    Netlist.runScan emptyDrawing ins T #[] = (#[], false) := by
  apply Netlist.runScan_complete
  intro i hi
  simp [emptyDrawing] at hi

theorem empty_residual (ins : Streams) (T : Nat) :
    Netlist.runResidual emptyDrawing ins T #[] = .done #[] := by
  apply Netlist.runResidual_complete
  · rfl
  · intro i hi
    simp [emptyDrawing] at hi

/-- The actual internal runner table is empty for every finite horizon and
arbitrary optional input history. No service or output hypothesis is assumed. -/
theorem empty_scheduler_state (ins : Streams) (T : Nat) :
    Netlist.runSchedule emptyDrawing ins T = #[] := by
  apply Netlist.runSchedule_of_scans emptyDrawing ins T 0 (fun _ => #[])
  · simp [emptyDrawing]
  · rfl
  · intro i hi
    omega
  · rfl
  · intro i hi
    simp [emptyDrawing] at hi

theorem empty_run (ins : Streams) (T : Nat) :
    emptyDrawing.run ins T = #[] := by
  rw [Netlist.run_eq_schedule, empty_scheduler_state]
  simp [Netlist.runCollect, emptyDrawing]

theorem empty_eval (inp : Nat → Nat → Option TV) (fuel t : Nat)
    (node : TW) (port : Nat) :
    emptyDrawing.eval inp fuel t node port = none := by
  cases fuel <;> simp [Netlist.eval, empty_primitive]

theorem empty_out (inp : Nat → Nat → Option TV) (fuel port t : Nat) :
    emptyDrawing.out inp fuel port t = none := by
  simp [Netlist.out, empty_run]

/-- On the complete successful domain the public optimized runner observation
and recursive evaluator agree: neither circuit has an output node. -/
theorem successful_out_eval (p : TwiddleP) (circuit : Netlist TW)
    (h : twiddleCoeff1 p = .ok circuit) (inp : Nat → Nat → Option TV)
    (fuel port t : Nat) (node : TW) :
    circuit.out inp fuel port t = circuit.eval inp fuel t node port := by
  rcases (generation_success_iff p circuit).mp h with ⟨_, rfl⟩
  rw [empty_out, empty_eval]

theorem complete_contract (p : TwiddleP) (ins : Streams) (T : Nat) :
    execute p ins T = contract p.nInputs := by
  by_cases h : p.nInputs = 0 <;>
    simp [execute, generation_partition, h, contract, empty_run]

theorem relational_complete_contract (p : TwiddleP) (ins : Streams) (T : Nat) :
    OutcomeContract p.nInputs (execute p ins T) := by
  rw [complete_contract]
  by_cases h : p.nInputs = 0
  · exact Or.inl ⟨h, by simp [contract, h]⟩
  · exact Or.inr ⟨Nat.pos_of_ne_zero h, by simp [contract, h]⟩

theorem execution_success_iff (p : TwiddleP) (ins outs : Streams) (T : Nat) :
    execute p ins T = .ok outs ↔ p.nInputs = 0 ∧ outs = #[] := by
  rw [complete_contract]
  by_cases h : p.nInputs = 0 <;> simp [contract, h, eq_comm]

theorem execution_error_iff (p : TwiddleP) (ins : Streams) (T : Nat) (message : String) :
    execute p ins T = .error message ↔
      0 < p.nInputs ∧ message = linkedLatencyError := by
  rw [complete_contract]
  by_cases h : p.nInputs = 0
  · simp [contract, h]
  · have hp : 0 < p.nInputs := Nat.pos_of_ne_zero h
    simp [contract, h, hp, eq_comm]

theorem successful_scheduler_state (p : TwiddleP) (circuit : Netlist TW)
    (h : twiddleCoeff1 p = .ok circuit) (ins : Streams) (T : Nat) :
    Netlist.runSchedule circuit ins T = #[] := by
  rcases (generation_success_iff p circuit).mp h with ⟨_, rfl⟩
  exact empty_scheduler_state ins T

theorem no_output_event (p : TwiddleP) (ins outs : Streams) (T k t : Nat)
    (h : execute p ins T = .ok outs) :
    (outs[k]?.bind (·[t]?)).getD none = none := by
  rcases (execution_success_iff p ins outs T).mp h with ⟨_, rfl⟩
  simp

/-- Positive lane counts cannot be made productive by any input service or
fairness condition: the generator has already returned an error. -/
theorem no_nonempty_productive_witness (p : TwiddleP) (hn : 0 < p.nInputs)
    (ins : Streams) (T : Nat) :
    ¬ ∃ outs, execute p ins T = .ok outs := by
  rintro ⟨outs, h⟩
  have hz := ((execution_success_iff p ins outs T).mp h).1
  omega

/-- All finite prefixes are consistent; both empty success and rejection are
independent of input history and horizon. -/
theorem prefix_consistency (p : TwiddleP) (ins₁ ins₂ : Streams) (T₁ T₂ : Nat) :
    execute p ins₁ T₁ = execute p ins₂ T₂ := by
  rw [complete_contract, complete_contract]

theorem configuration_extensionality (p q : TwiddleP)
    (h : p.nInputs = 0 ↔ q.nInputs = 0) :
    twiddleCoeff1 p = twiddleCoeff1 q := by
  rw [generation_partition, generation_partition]
  by_cases hp : p.nInputs = 0
  · simp [hp, h.mp hp]
  · have hq : q.nInputs ≠ 0 := fun hq => hp (h.mpr hq)
    simp [hp, hq]

theorem async_immaterial (p : TwiddleP) (async : Bool) :
    twiddleCoeff1 { p with async := async } = twiddleCoeff1 p := by
  apply configuration_extensionality
  rfl

theorem dispatch_contract (p : TwiddleP)
    (cosinSem : Option (Streams → Nat → Streams)) :
    twiddle "twiddle_coeff_1" p cosinSem = twiddleCoeff1 p := by
  rfl

/-- The library wrapper erases errors. Its empty array must therefore not be
misreported as a successfully generated nonempty twiddle circuit. -/
theorem sem_erases_rejection (p : TwiddleP) (fuel : Nat) (ins : Streams) (T : Nat) :
    Netlist.sem fuel (twiddleCoeff1 p) ins T = #[] := by
  by_cases h : p.nInputs = 0 <;>
    simp [generation_partition, h, Netlist.sem, empty_run]

def maskDefaults : TwiddleP := { nInputs := 0 }

def initializerFallbacks : TwiddleP := { nInputs := 2 }

theorem mask_default_success : twiddleCoeff1 maskDefaults = .ok emptyDrawing :=
  generated_empty maskDefaults rfl

theorem mask_default_execution (ins : Streams) (T : Nat) :
    execute maskDefaults ins T = .ok #[] := by
  simp [complete_contract, contract, maskDefaults]

theorem initializer_fallback_rejected :
    twiddleCoeff1 initializerFallbacks = .error linkedLatencyError :=
  generated_error initializerFallbacks (by decide)

theorem positive_size_rejected (n : Nat) (async : Bool) :
    twiddleCoeff1 { nInputs := n + 1, async := async } = .error linkedLatencyError :=
  generated_error _ (Nat.zero_lt_succ n)

/-- A degenerate width does not become a working arithmetic configuration;
the preserved Lean model still returns its linked-block error. -/
theorem one_lane_zero_width_rejected :
    twiddleCoeff1 { nInputs := 1, inputBitWidth := 0, addLatency := 0, multLatency := 0, convLatency := 0, async := true } =
      .error linkedLatencyError := generated_error _ (by decide)

/-- This documents an existing parser boundary, not MATLAB semantics: negative
counts are clipped by the historical natural-valued parameter adapter. -/
theorem historical_negative_count_clipped :
    (TwiddleP.ofParams "twiddle_coeff_1"
      (fun key => if key = "n_inputs" then some "-1" else none)).nInputs = 0 := by
  simp only [TwiddleP.ofParams, ↓reduceIte, Option.bind_some, Int.toNat_eq_zero]
  simp only [String.toInt?, String.Slice.toInt?]
  split
  · rename_i rest _
    cases rest.toNat? with
    | none => simp
    | some n =>
      simp only [Option.map_some, Option.getD_some]
      cases n with
      | zero => simp [Int.negOfNat]
      | succ k => simp [Int.negOfNat]; omega
  · have hfalse : "-1".toSlice.isNat = false := by simp [String.Slice.isNat]
    simp [String.Slice.toNat?, hfalse]

theorem historical_negative_parser_boundary :
    twiddleCoeff1 (TwiddleP.ofParams "twiddle_coeff_1"
      (fun key => if key = "n_inputs" then some "-1" else none)) = .ok emptyDrawing := by
  exact generated_empty _ historical_negative_count_clipped

end Casper.Blocks.TwiddleCoeffOne



namespace Casper.Blocks.TwiddleCoeffOne
namespace Simulink
open Casper.Simulink

/-- Successful generation has no data or sync pins. -/
def inputs : Ports := empty
def outputs : Ports := empty

def block (p : TwiddleP) (hz : p.nInputs = 0) : SimulinkBlock inputs outputs :=
  ⟨fun _ t =>
    match h : execute p #[] t with
    | .ok ys => ⟨fun i => Empty.elim i, !ys.isEmpty⟩
    | .error msg => False.elim (by
        have hp := ((execution_error_iff p #[] t msg).mp h).1
        omega)⟩

/-- Preserve the generator's diagnostic instead of constructing a nonempty circuit. -/
def resolve (p : TwiddleP) : Except String (SimulinkBlock inputs outputs) :=
  match h : execute p #[] 0 with
  | .ok ys => .ok (block p ((execution_success_iff p #[] ys 0).mp h).1)
  | .error msg => .error msg

theorem spec (p : TwiddleP) (t : Nat) :
    OutcomeContract p.nInputs (execute p #[] t) ∧
    ((∃ h, resolve p = .ok (block p h) ∧ ∀ x, ((block p h).run x t).pulse = false) ∨
      (resolve p = .error linkedLatencyError ∧ execute p #[] t = .error linkedLatencyError)) := by
  refine ⟨relational_complete_contract p #[] t, ?_⟩
  unfold resolve
  split
  · rename_i ys he
    have hz := ((execution_success_iff p #[] ys 0).mp he).1
    refine .inl ⟨hz, rfl, fun x => ?_⟩
    unfold block
    dsimp only
    split
    next zs h => rw [((execution_success_iff p #[] zs t).mp h).2]; rfl
    next msg h => exact False.elim (((execution_error_iff p #[] t msg).mp h).1.ne' hz)
  · rename_i msg he
    obtain ⟨hp, rfl⟩ := (execution_error_iff p #[] 0 msg).mp he
    exact .inr ⟨rfl, (execution_error_iff p #[] t _).mpr ⟨hp, rfl⟩⟩

end Simulink
end Casper.Blocks.TwiddleCoeffOne
