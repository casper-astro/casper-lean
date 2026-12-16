import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
/- Complete actual-run contract for the resolved frame_len_checker family. -/
import CasperLean.Blocks.FrameLenCheckerRun
import CasperLean.Blocks.FrameLenCheckerValues
import CasperLean.Blocks.FrameLenCheckerWords

namespace Casper.Blocks.FrameLenChecker
open Casper.HW Casper.HW.Netlist

theorem inputs_read (input : Nat → Input) (T t p : Nat) (ht : t ≤ T)
    (hp : p ∈ [1,2,3]) : readInput (inputs input T) p t = booleanInp input p t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp [readInput, inputs, booleanInp, show t < T+1 by omega]

/-- Same-clock output, including startup, at every clock of an arbitrary
Boolean history. There are no service, fairness, or reset-history hypotheses. -/
theorem boolean_sample (w : Nat) (threshold : Int) (input : Nat → Input)
    (T t : Nat) (ht : t ≤ T) :
    (((drawing w threshold).run (inputs input T) T)[0]?.bind (·[t]?)).getD none =
      some (bit (errorSpec w threshold input t)) := by
  rw [run_sample w threshold _ T t ht]
  rw [outputTrace_prefix w threshold (readInput (inputs input T)) (booleanInp input) t
    (fun u hu p hp => inputs_read input T u p (by omega) hp)]
  exact outputTrace_boolean w threshold input t

/-- Principal contract: the entire public output array equals the independently
defined event-count predicate, for every resolved width, saturated integer
threshold, finite horizon and arbitrary history. The semantics is Netlist.run. -/
theorem complete_contract (w : Nat) (threshold : Int) (input : Nat → Input) (T : Nat) :
    (drawing w threshold).run (inputs input T) T =
      #[stream T (fun t => some (bit (errorSpec w threshold input t)))] := by
  rw [run_trace]
  apply congrArg (fun s : Array (Option TV) => #[s])
  apply Array.ext
  · simp
  · intro t ht ht'
    have hlt : t < T+1 := by simpa using ht'
    have h := boolean_sample w threshold input T t (by omega)
    rw [run_trace] at h
    simpa [stream, hlt] using h

/-- The counter is the admitted open-frame count modulo its exact word range;
its type, binary point, unsigned arithmetic, and initialization are explicit. -/
theorem state_contract (w : Nat) (threshold : Int) (input : Nat → Input)
    (T t : Nat) (ht : t ≤ T) :
    (((runSchedule (drawing w threshold) (inputs input T) T)[6]!).bind
      (fun ports => ports[0]?.bind (·[t]?))).getD none =
      some (word w (openWords input t % 2^w)) := by
  rw [run_state w threshold _ T t ht]
  rw [countTrace_prefix w (readInput (inputs input T)) (booleanInp input) t
    (fun u hu p hp => inputs_read input T u p (by omega) hp)]
  exact countTrace_boolean w input t

/-- The actual public integer entry point, including every positive integer
mask length. Arbitrary fuel is harmless: Netlist.sem uses the optimized runner. -/
theorem integer_complete (n : Int) (hn : 0 < n) (fuel T : Nat) (input : Nat → Input) :
    Netlist.sem fuel (frameLenChecker n) (inputs input T) T =
      #[stream T (fun t => some (bit (terminal (input t) &&
        decide (openWords input t % 2^width n.toNat ≠ n.toNat-1))))] := by
  rw [frameLenChecker_positive n hn]
  simp only [Netlist.sem, complete_contract]
  have hn' : 0 < n.toNat := by omega
  have hncast : (n.toNat : Int) = n := by omega
  have hl := limit_length n.toNat hn'
  rw [hncast] at hl
  simp only [errorSpec, hl]

/-- Exhaustive integer-resolution behavior, including negative and zero inputs.
This is a Lean adapter result; source MATLAB/vendor rejection is not asserted. -/
theorem resolution_complete (n : Int) (fuel T : Nat) (ins : Array (Array (Option TV))) :
    (n ≤ 0 ∧ Netlist.sem fuel (frameLenChecker n) ins T = #[]) ∨
    (0 < n ∧ Netlist.sem fuel (frameLenChecker n) ins T =
      (drawing (width n.toNat) (n-1)).run ins T) := by
  rcases configuration_coverage n with ⟨hn,hr⟩ | ⟨hn,hr⟩
  · exact Or.inl ⟨hn, by simp [hr, Netlist.sem]⟩
  · exact Or.inr ⟨hn, by simp [hr, Netlist.sem]⟩

@[simp] theorem bit_eq_iff (a b : Bool) : bit a = bit b ↔ a = b := by
  cases a <;> cases b <;> decide

/-- The terminal word counts towards frame length. Every alias class is
included: the circuit compares a finite-width counter, not an unbounded length. -/
theorem accepted_frame (n : Nat) (hn : 0 < n) (input : Nat → Input)
    (T t : Nat) (ht : t ≤ T) (last : terminal (input t) = true) :
    (((drawing (width n) ((n : Int)-1)).run (inputs input T) T)[0]?.bind (·[t]?)).getD none =
      some (bit false) ↔ (openWords input t + 1) % 2^width n = n := by
  rw [boolean_sample _ _ input T t ht]
  simp only [Option.some.injEq, bit_eq_iff]
  exact completed_frame n hn input t last

theorem bounded_exact (n : Nat) (hn : 0 < n) (input : Nat → Input)
    (T t : Nat) (ht : t ≤ T) (last : terminal (input t) = true)
    (bound : openWords input t + 1 ≤ 2^width n) :
    (((drawing (width n) ((n : Int)-1)).run (inputs input T) T)[0]?.bind (·[t]?)).getD none =
      some (bit false) ↔ openWords input t + 1 = n := by
  rw [boolean_sample _ _ input T t ht]
  simp only [Option.some.injEq, bit_eq_iff]
  exact completed_bounded n hn input t last bound

/-- A valid EOF, bad_frame, or both resets the following state, after the
current pre-edge state has supplied the current output comparison. -/
theorem terminal_reset (w : Nat) (threshold : Int) (input : Nat → Input)
    (T t : Nat) (ht : t+1 ≤ T) (last : terminal (input t) = true) :
    (((runSchedule (drawing w threshold) (inputs input T) T)[6]!).bind
      (fun ports => ports[0]?.bind (·[t+1]?))).getD none = some (word w 0) := by
  rw [state_contract w threshold input T (t+1) ht, openWords_terminal input t last]
  simp

/-- Invalid clocks hold the counter and never flag an error, even when both
terminal sidebands are asserted. No invalid marker is counted or consumed. -/
theorem stalled (w : Nat) (threshold : Int) (input : Nat → Input)
    (T t : Nat) (ht : t+1 ≤ T) (invalid : (input t).valid = false) :
    (((drawing w threshold).run (inputs input T) T)[0]?.bind (·[t]?)).getD none = some (bit false) ∧
    (((runSchedule (drawing w threshold) (inputs input T) T)[6]!).bind
      (fun ports => ports[0]?.bind (·[t+1]?))).getD none =
    (((runSchedule (drawing w threshold) (inputs input T) T)[6]!).bind
      (fun ports => ports[0]?.bind (·[t]?))).getD none := by
  obtain ⟨hold,noerr⟩ := openWords_stalled (w := w) (threshold := threshold) input t invalid
  constructor
  · rw [boolean_sample w threshold input T t (by omega), noerr]
  · rw [state_contract w threshold input T (t+1) ht,
      state_contract w threshold input T t (by omega), hold]

/-- Input-only useful-operation service: n-1 admitted nonterminals, with
arbitrary stalls, then an admitted terminal produces a present no-error result
on that exact clock and a reset on the next clock. -/
theorem frame_progress (n : Nat) (hn : 0 < n) (input : Nat → Input) (start ticks T : Nat)
    (fresh : openWords input start = 0)
    (quiet : ∀ j < ticks, terminal (input (start+j)) = false)
    (service : admitted input start ticks = n-1)
    (last : terminal (input (start+ticks)) = true) (hT : start+ticks+1 ≤ T) :
    (((drawing (width n) ((n : Int)-1)).run (inputs input T) T)[0]?.bind
      (·[start+ticks]?)).getD none = some (bit false) ∧
    (((runSchedule (drawing (width n) ((n : Int)-1)) (inputs input T) T)[6]!).bind
      (fun ports => ports[0]?.bind (·[start+ticks+1]?))).getD none = some (word (width n) 0) := by
  obtain ⟨accepted,_⟩ := productive_completion n hn input start ticks fresh quiet service last
  exact ⟨by rw [boolean_sample _ _ input T (start+ticks) (by omega), accepted],
    terminal_reset _ _ input T (start+ticks) hT last⟩

/-- Productive satisfiability for every positive parameter, including n=1. -/
theorem run_productive_witness (n : Nat) (hn : 0 < n) :
    (((drawing (width n) ((n : Int)-1)).run (inputs (witnessInput (n-1)) n) n)[0]?.bind
      (·[n-1]?)).getD none = some (bit false) ∧
    (((runSchedule (drawing (width n) ((n : Int)-1)) (inputs (witnessInput (n-1)) n) n)[6]!).bind
      (fun ports => ports[0]?.bind (·[n]?))).getD none = some (word (width n) 0) := by
  obtain ⟨_,_,accepted,reset⟩ := productive_witness n hn
  constructor
  · rw [boolean_sample _ _ _ n (n-1) (by omega), accepted]
  · rw [state_contract _ _ _ n n le_rfl, reset]
    simp

/-- Every resolved width/threshold class has productive present execution,
including the zero-width and saturated-constant interpreter extensions. -/
theorem resolved_run_witness (w : Nat) (threshold : Int) :
    (((drawing w threshold).run
      (inputs (witnessInput (limit w threshold)) (limit w threshold+1))
      (limit w threshold+1))[0]?.bind (·[limit w threshold]?)).getD none = some (bit false) ∧
    (((runSchedule (drawing w threshold)
      (inputs (witnessInput (limit w threshold)) (limit w threshold+1))
      (limit w threshold+1))[6]!).bind
      (fun ports => ports[0]?.bind (·[limit w threshold+1]?))).getD none = some (word w 0) := by
  obtain ⟨last,accepted,_⟩ := resolved_productive_witness w threshold
  exact ⟨by rw [boolean_sample _ _ _ _ _ (by omega), accepted],
    terminal_reset w threshold _ _ _ le_rfl last⟩

/-- A parameterized rejecting witness prevents an always-low implementation
from satisfying the family. One extra admitted word must be flagged. -/
theorem wrong_length_witness (n : Nat) (hn : 0 < n) :
    (((drawing (width n) ((n : Int)-1)).run (inputs (witnessInput n) n) n)[0]?.bind
      (·[n]?)).getD none = some (bit true) := by
  rw [boolean_sample _ _ _ _ _ le_rfl]
  simp [errorSpec, witness_terminal, witness_openWords n n le_rfl, limit_length n hn,
    Nat.mod_eq_of_lt (length_lt_modulus n), show n ≠ n-1 by omega]

/-- Arbitrarily many consecutive legal frames remain productive. No draining
or reinitialization step is inserted between periods. -/
theorem periodic_run_witness (n : Nat) (hn : 0 < n) (k : Nat) :
    terminal (periodicInput n (k*n+(n-1))) = true ∧
    (((drawing (width n) ((n : Int)-1)).run
      (inputs (periodicInput n) (k*n+(n-1)+1)) (k*n+(n-1)+1))[0]?.bind
      (·[k*n+(n-1)]?)).getD none = some (bit false) ∧
    (((runSchedule (drawing (width n) ((n : Int)-1))
      (inputs (periodicInput n) (k*n+(n-1)+1)) (k*n+(n-1)+1))[6]!).bind
      (fun ports => ports[0]?.bind (·[k*n+(n-1)+1]?))).getD none = some (word (width n) 0) := by
  obtain ⟨last,accepted,_⟩ := periodic_progress n hn k
  exact ⟨last, by rw [boolean_sample _ _ _ _ _ (by omega), accepted],
    terminal_reset _ _ _ _ _ le_rfl last⟩

/-- All overlength alias classes survive in actual execution. -/
theorem wraparound_alias (n k : Nat) (hn : 0 < n) (input : Nat → Input)
    (T t : Nat) (ht : t ≤ T)
    (count : openWords input t = n-1 + k*2^width n) (last : terminal (input t) = true) :
    (((drawing (width n) ((n : Int)-1)).run (inputs input T) T)[0]?.bind (·[t]?)).getD none =
      some (bit false) := by
  rw [boolean_sample _ _ input T t ht, overlength_alias n k hn input t count last]

/-- Exact contributing event identities are clock numbers, independent of
payload equality (the public interface has no payload port). -/
def errorEvents (w : Nat) (threshold : Int) (input : Nat → Input) (T : Nat) : List Nat :=
  (List.range (T+1)).filter fun t =>
    decide ((((drawing w threshold).run (inputs input T) T)[0]?.bind (·[t]?)).getD none =
      some (bit true))

def specifiedErrors (w : Nat) (threshold : Int) (input : Nat → Input) (T : Nat) : List Nat :=
  (List.range (T+1)).filter (errorSpec w threshold input)

theorem event_identity (w : Nat) (threshold : Int) (input : Nat → Input) (T : Nat) :
    errorEvents w threshold input T = specifiedErrors w threshold input T := by
  unfold errorEvents specifiedErrors
  apply List.filter_congr
  intro t ht
  have ht' := List.mem_range.mp ht
  simp [boolean_sample w threshold input T t (by omega)]

theorem event_membership (w : Nat) (threshold : Int) (input : Nat → Input) (T t : Nat) :
    t ∈ errorEvents w threshold input T ↔ t ≤ T ∧
      terminal (input t) = true ∧ openWords input t % 2^w ≠ limit w threshold := by
  rw [event_identity]
  simp [specifiedErrors, errorSpec, Nat.lt_succ_iff]

theorem no_duplicate_errors (w : Nat) (threshold : Int) (input : Nat → Input) (T : Nat) :
    (errorEvents w threshold input T).Nodup := by
  rw [event_identity]
  exact List.nodup_range.filter _

theorem error_events_ordered (w : Nat) (threshold : Int) (input : Nat → Input) (T : Nat) :
    (errorEvents w threshold input T).Pairwise (fun u v => u < v) := by
  rw [event_identity]
  have hr : (List.range (T+1)).Pairwise (fun u v => u < v) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa using hij
  exact List.Pairwise.filter (errorSpec w threshold input) hr

/-- Arbitrary finite prefixes are mutually consistent; no finite operating
bound, future sample, or unused port appears in the hypotheses. -/
theorem prefix_consistency (w : Nat) (threshold : Int) (input other : Nat → Input)
    (T U t : Nat) (hT : t ≤ T) (hU : t ≤ U) (h : ∀ u ≤ t, input u = other u) :
    (((drawing w threshold).run (inputs input T) T)[0]?.bind (·[t]?)).getD none =
    (((drawing w threshold).run (inputs other U) U)[0]?.bind (·[t]?)).getD none := by
  rw [boolean_sample w threshold input T t hT, boolean_sample w threshold other U t hU,
    errorSpec_prefix w threshold input other t h]

/-- Independent arbitrary-optional word contract. Bitwise arithmetic, exact
metadata compatibility, unbounded event counting and prefix presence define
the specification; it does not call a primitive or either netlist interpreter. -/
theorem optional_complete (w : Nat) (threshold : Int) (ins : Array (Array (Option TV))) (T : Nat) :
    (drawing w threshold).run ins T = #[stream T (wordContract w threshold (readInput ins))] := by
  rw [run_trace]
  exact congrArg (fun f => #[stream T f])
    (funext (outputTrace_word w threshold (readInput ins)))

/-- Exact optional register contract, with prefix absence and arbitrary input
metadata retained in the independent unbounded count. -/
theorem optional_state (w : Nat) (threshold : Int) (ins : Array (Array (Option TV)))
    (T t : Nat) (ht : t ≤ T) :
    (((runSchedule (drawing w threshold) ins T)[6]!).bind
      (fun ports => ports[0]?.bind (·[t]?))).getD none =
      (wordOpen (readInput ins) t).map (fun q => word w (q % 2^w)) := by
  rw [run_state w threshold ins T t ht]
  exact countTrace_word w (readInput ins) t

theorem optional_prefix (w : Nat) (threshold : Int) (ins other : Array (Array (Option TV)))
    (T U t : Nat) (hT : t ≤ T) (hU : t ≤ U)
    (h : ∀ u ≤ t, ∀ p ∈ [1,2,3], readInput ins p u = readInput other p u) :
    (((drawing w threshold).run ins T)[0]?.bind (·[t]?)).getD none =
    (((drawing w threshold).run other U)[0]?.bind (·[t]?)).getD none := by
  rw [run_sample w threshold ins T t hT, run_sample w threshold other U t hU]
  exact outputTrace_prefix w threshold _ _ t h

theorem missing_input_absorbing (w : Nat) (threshold : Int) (ins : Array (Array (Option TV)))
    (T t n : Nat) (ht : t+n ≤ T)
    (missing : readInput ins 1 t = none ∨ readInput ins 2 t = none ∨ readInput ins 3 t = none) :
    (((drawing w threshold).run ins T)[0]?.bind (·[t+n]?)).getD none = none := by
  rw [run_sample w threshold ins T (t+n) ht]
  exact missing_control_absorbing w threshold (readInput ins) t missing n

theorem output_metadata (w : Nat) (threshold : Int) (input : Nat → Input)
    (T t : Nat) (ht : t ≤ T) :
    ∃ v, (((drawing w threshold).run (inputs input T) T)[0]?.bind (·[t]?)).getD none = some v ∧
      v.ty = {w := 1, bool := true} ∧ v.bits < 2 := by
  exact ⟨bit (errorSpec w threshold input t), boolean_sample w threshold input T t ht,
    bit_metadata _⟩

/-- Distinguishing boundary witnesses: default resolution, one-word startup,
simultaneous invalid markers, and the retained twelve-versus-four alias. -/
theorem boundary_witnesses :
    width 644 = 11 ∧ width 4 = 3 ∧ width 1 = 1 ∧
    errorSpec (width 1) 0 (fun _ => ⟨true,true,true⟩) 0 = false ∧
    errorSpec (width 4) 3 (fun _ => ⟨false,true,true⟩) 0 = false ∧
    errorSpec (width 4) 3 (witnessInput 11) 11 = false ∧
    errorSpec (width 4) 3 (witnessInput 10) 10 = true := by
  decide +kernel

end Casper.Blocks.FrameLenChecker

namespace Casper.Blocks.FrameLenChecker
namespace Simulink
open Casper.Simulink Casper.HW

inductive Pin | valid | eof | badFrame

def inputs : Ports := noSync (bus Pin flagTy)
def outputs : Ports := noSync (single flagTy)

def pins (x : Stream inputs) (t : Nat) : Input :=
  ⟨(x t).data .valid == 1, (x t).data .eof == 1, (x t).data .badFrame == 1⟩

def encode (x : Stream inputs) (t : Nat) : Bridge.Bank :=
  FrameLenChecker.inputs (pins x) t

def block (w : Nat) (threshold : Int) : SimulinkBlock inputs outputs :=
  Bridge.lift (.ok (drawing w threshold)) encode fun _ _ y =>
    ⟨fun _ => Bridge.unpack flagTy (y 0), false⟩

theorem spec (w : Nat) (threshold : Int) (x : Stream inputs) (t : Nat) :
    ((block w threshold).run x t).data () =
      Bridge.unpack flagTy (some (bit (errorSpec w threshold (pins x) t))) := by
  change Bridge.unpack flagTy (Bridge.read ((drawing w threshold).run
    (FrameLenChecker.inputs (pins x) t) t) 0 t) = _
  rw [complete_contract]
  simp [Bridge.read, stream]

end Simulink
end Casper.Blocks.FrameLenChecker
