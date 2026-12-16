import CasperLean.Program.FrameLength

namespace Casper.Contracts.FrameLength4

/-- The complete selected public interface: no payload or backpressure ports. -/
structure Input where
  valid : Bool
  eof : Bool
  badFrame : Bool
  deriving DecidableEq, Repr, Fintype

/-- A terminal marker counts only when the same clock's word is admitted. -/
def terminal (i : Input) : Bool := i.valid && (i.eof || i.badFrame)

/-- Three-bit configured counter; state is observed before the active edge.
Terminal reset has priority. No mid-run reset port exists in this configuration. -/
def step (q : BitVec 3) (i : Input) : BitVec 3 :=
  if terminal i then 0 else if i.valid then q+1 else q

/-- The public error is combinational in the current pre-edge state/inputs. -/
def flag (q : BitVec 3) (i : Input) : Bool :=
  terminal i && decide (q ≠ 3)

def state (input : Nat → Input) : Nat → BitVec 3
  | 0 => 0
  | t+1 => step (state input t) (input t)

/-- Unbounded event count since the last admitted terminal, excluding clock t. -/
def openWords (input : Nat → Input) : Nat → Nat
  | 0 => 0
  | t+1 => if terminal (input t) then 0
      else openWords input t + (if (input t).valid then 1 else 0)

def output (input : Nat → Input) (t : Nat) : Bool := flag (state input t) (input t)

theorem add_one (n : Nat) :
    BitVec.ofNat 3 n + 1 = BitVec.ofNat 3 (n+1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

/-- Exact finite-width state refinement for every clock and arbitrary controls. -/
theorem state_refines (input : Nat → Input) (t : Nat) :
    state input t = BitVec.ofNat 3 (openWords input t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases ht : terminal (input t) <;> cases hv : (input t).valid <;>
      simp [state, step, openWords, ht, hv, ih]; exact add_one _

/-- All public outputs, at every clock, under no input-history restriction.
In particular, an absent terminal never emits an error. -/
theorem complete_contract (input : Nat → Input) (t : Nat) :
    (state input t).toNat = openWords input t % 8 ∧
    output input t =
      (terminal (input t) && decide (openWords input t % 8 ≠ 3)) := by
  constructor
  · simp [state_refines]
  · rw [output, flag, state_refines]
    congr 1

/-- No EOF or bad_frame can terminate/reset a frame while valid is low. -/
theorem stalled (q : BitVec 3) (i : Input) (h : i.valid = false) :
    step q i = q ∧ flag q i = false := by
  simp [step, flag, terminal, h]

/-- A valid terminal at clock t resets the state for t+1, including repeated markers. -/
theorem terminal_resets (input : Nat → Input) (t : Nat)
    (h : terminal (input t) = true) :
    state input (t+1) = 0 ∧ openWords input (t+1) = 0 := by
  simp [state, step, openWords, h]

/-- Error classification counts the terminal word itself. It is a modulo-eight
contract, not an unrestricted exact-length detector. -/
theorem completed_frame (input : Nat → Input) (t : Nat)
    (h : terminal (input t) = true) :
    output input t = false ↔ (openWords input t + 1) % 8 = 4 := by
  rw [(complete_contract input t).2]
  simp only [h, Bool.true_and, decide_eq_false_iff_not, ne_eq, not_not]
  omega

/-- On a nonempty frame of at most eight admitted words, the complete public
contract accepts exactly length four. Longer frames may alias. -/
theorem completed_bounded (input : Nat → Input) (t : Nat)
    (h : terminal (input t) = true) (bound : openWords input t + 1 ≤ 8) :
    output input t = false ↔ openWords input t + 1 = 4 := by
  rw [completed_frame input t h]
  omega

/-- Number of admitted words in [start,start+n); invalid clocks take no index. -/
def admitted (input : Nat → Input) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => admitted input start n + (if (input (start+n)).valid then 1 else 0)

/-- Ordering and identity of frame positions: before any terminal, each admitted
word advances exactly one index despite arbitrary stalls or invalid markers. -/
theorem frame_positions (input : Nat → Input) (start n : Nat)
    (quiet : ∀ j < n, terminal (input (start+j)) = false) :
    openWords input (start+n) = openWords input start + admitted input start n := by
  induction n with
  | zero => simp [admitted]
  | succ n ih =>
    rw [show start+(n+1)=start+n+1 by omega, openWords]
    simp only [quiet n (by omega), Bool.false_eq_true, ite_false]
    rw [ih (fun j hj => quiet j (by omega))]
    simp [admitted, Nat.add_assoc]

/-- Productive completion: after exactly three admitted nonterminal words,
regardless of intervening stalls, the next admitted terminal is checked on that
same clock, accepted without error, and resets for the following clock. -/
theorem four_word_progress (input : Nat → Input) (start n : Nat)
    (fresh : openWords input start = 0)
    (quiet : ∀ j < n, terminal (input (start+j)) = false)
    (three : admitted input start n = 3)
    (last : terminal (input (start+n)) = true) :
    output input (start+n) = false ∧
    state input (start+n+1) = 0 ∧ openWords input (start+n+1) = 0 := by
  have count : openWords input (start+n) = 3 := by
    rw [frame_positions input start n quiet, fresh, three]
  refine ⟨?_, terminal_resets input (start+n) last⟩
  rw [(complete_contract input (start+n)).2, count, last]
  decide

/-- The retained overlength counterexample is explained by the same complete
contract for all such histories, rather than one finite test vector. -/
theorem twelve_word_alias (input : Nat → Input) (t : Nat)
    (count : openWords input t = 11) (last : terminal (input t) = true) :
    output input t = false := by
  rw [(complete_contract input t).2, count, last]
  decide

end Casper.Contracts.FrameLength4
