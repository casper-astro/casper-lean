import CasperLean.Blocks.Dsp48eBramVaccRefinement
import CasperLean.Core.Ports

/-!
# Independent timestamped accumulator contract

The public specification stores contributing input clock identities.  It does
not call the represented circuit, RAM, DSP, or runner.  Values are independently
obtained by summing the inputs named by these ordered, duplicate-free histories.
All results quantify over arbitrary streams and arbitrary finite horizons.
-/

namespace Casper.Dsp48eBramVacc

/-- The contributing clock identities in logical future-output position `i`.
Clearing discards old contributions but always admits this clock's new input. -/
def histories (c : Config) (ns : Nat → Bool) : Nat → Nat → List Nat
  | 0, _ => []
  | t + 1, i =>
    if i + 1 < c.length then histories c ns t (i + 1)
    else (if specValid c ns t then [] else histories c ns t 0) ++ [t]

/-- An independent mathematical sum over explicit event identities. -/
def eventSum (xs : Nat → Input) : List Nat → Nat
  | [] => 0
  | e :: es => ingress (xs e).numerator + eventSum xs es

def specBits (c : Config) (xs : Nat → Input) (t i : Nat) : Nat :=
  trunc c.width (eventSum xs (histories c (fun s => (xs s).newAcc) t i))

def specObserve (c : Config) (xs : Nat → Input) (t : Nat) : Observation :=
  ⟨decode c (specBits c xs t 0), specValid c (fun s => (xs s).newAcc) t⟩

theorem eventSum_append (xs : Nat → Input) (as bs : List Nat) :
    eventSum xs (as ++ bs) = eventSum xs as + eventSum xs bs := by
  induction as with
  | nil => simp [eventSum]
  | cons a as ih => simp [eventSum, ih, Nat.add_assoc]

private theorem trunc_add_reduced (w a b : Nat) :
    trunc w (a + trunc w b) = trunc w (a + b) := by
  calc
    trunc w (a + trunc w b) =
        trunc w (trunc w a + trunc w (trunc w b)) := trunc_add _ _ _
    _ = trunc w (trunc w a + trunc w b) := by rw [trunc_idempotent]
    _ = trunc w (a + b) := (trunc_add _ _ _).symm

private theorem kept_sum (c : Config) (xs : Nat → Input) (es : List Nat)
    (t : Nat) (resetActive : Bool) :
    trunc c.width (eventSum xs ((if resetActive then [] else es) ++ [t])) =
      combine c (trunc c.width (eventSum xs es)) (ingress (xs t).numerator) resetActive := by
  cases resetActive
  · simp only [Bool.false_eq_true, ↓reduceIte, eventSum_append, eventSum,
      Nat.add_zero, combine]
    rw [trunc_add_reduced]
    congr 1
    omega
  · simp [eventSum, combine]

/-- Every physical queue cell agrees with an independent timestamped sum.
The physical ring and pipeline obligations are discharged by `run_queue_step`. -/
theorem queue_refinement (c : Config) (xs : Nat → Input) (t i : Nat)
    (hi : i < c.length) :
    queueView c (run c xs t) i = specBits c xs t i := by
  induction t generalizing i with
  | zero => simp [run, queue_initial, specBits, histories, eventSum, trunc]
  | succ t ih =>
    rw [run_queue_step c xs t i hi]
    unfold specBits
    rw [histories]
    by_cases hnext : i + 1 < c.length
    · simp only [hnext, ite_true]
      exact ih (i + 1) hnext
    · simp only [hnext, ite_false]
      rw [kept_sum]
      rw [ih 0 (by have := c.length_ge; omega)]
      rfl

theorem output_bits_contract (c : Config) (xs : Nat → Input) (t : Nat) :
    outputBits c (run c xs t) = specBits c xs t 0 := by
  rw [output_is_queue_head]
  exact queue_refinement c xs t 0 (by have := c.length_ge; omega)

/-- Complete equality of both public outputs, including fixed-point metadata. -/
theorem family_contract (c : Config) (xs : Nat → Input) (t : Nat) :
    observe c (run c xs t) = specObserve c xs t := by
  simp only [observe, specObserve, output_bits_contract, valid_contract]

theorem output_shape_and_metadata (c : Config) (xs : Nat → Input) (t : Nat) :
    (observe c (run c xs t)).data.bits < 2 ^ c.width ∧
    (observe c (run c xs t)).data.width = c.width ∧
    (observe c (run c xs t)).data.binaryPoint = c.binaryPoint ∧
    (observe c (run c xs t)).data.arithmetic = c.arithmetic ∧
    (observe c (run c xs t)).data.denominator = 2 ^ c.binaryPoint := by
  refine ⟨?_, public_metadata c (run c xs t)⟩
  exact trunc_bound _ _

/-- A shifted logical position contains exactly the earlier position, until
the end of the queue is reached.  This proof only inspects the specification. -/
theorem histories_shift (c : Config) (ns : Nat → Bool) (t k i : Nat)
    (h : i + k < c.length) :
    histories c ns (t + k) i = histories c ns t (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hs : i + 1 < c.length := by omega
    have hb : i + 1 + k < c.length := by omega
    calc
      histories c ns (t + (k + 1)) i = histories c ns (t + k) (i + 1) := by
        rw [show t + (k + 1) = (t + k) + 1 by omega, histories]
        simp [hs]
      _ = histories c ns t ((i + 1) + k) := ih (i + 1) hb
      _ = histories c ns t (i + (k + 1)) := by congr 1 <;> omega

theorem histories_startup (c : Config) (ns : Nat → Bool) (t i : Nat)
    (h : t + i < c.length) : histories c ns t i = [] := by
  have hs := histories_shift c ns 0 t i (by omega)
  simpa [histories] using hs

/-- Exact vector recurrence with clock identities retained. -/
theorem histories_feedback (c : Config) (ns : Nat → Bool) (t : Nat) :
    histories c ns (t + c.length) 0 =
      (if specValid c ns t then [] else histories c ns t 0) ++ [t] := by
  have hl := c.length_ge
  have hs := histories_shift c ns (t + 1) (c.length - 1) 0 (by omega)
  have ht : t + 1 + (c.length - 1) = t + c.length := by omega
  rw [ht] at hs
  simp only [Nat.zero_add] at hs
  rw [hs, histories]
  have hb : ¬ c.length - 1 + 1 < c.length := by omega
  simp [hb]

theorem output_startup (c : Config) (xs : Nat → Input) (t : Nat)
    (ht : t < c.length) : outputBits c (run c xs t) = 0 := by
  rw [output_bits_contract]
  unfold specBits
  rw [histories_startup c _ t 0 (by omega)]
  simp [eventSum, trunc]

/-- Arbitrary-history, exact-clock value recurrence; no service assumption. -/
theorem output_recurrence (c : Config) (xs : Nat → Input) (t : Nat) :
    outputBits c (run c xs (t + c.length)) =
      combine c (outputBits c (run c xs t)) (ingress (xs t).numerator)
        (outputValid c (run c xs t)) := by
  simp only [output_bits_contract, valid_contract]
  unfold specBits
  rw [histories_feedback]
  exact kept_sum c xs _ t _

theorem history_bounds (c : Config) (ns : Nat → Bool) (t i e : Nat)
    (he : e ∈ histories c ns t i) : e < t := by
  induction t generalizing i with
  | zero => simp [histories] at he
  | succ t ih =>
    by_cases hs : i + 1 < c.length
    · simp only [histories, hs, ite_true] at he
      have hb := ih (i + 1) he
      omega
    · simp only [histories, hs, ite_false] at he
      cases hv : specValid c ns t
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_singleton] at he
        rcases he with hold | hnew
        · have hb := ih 0 hold
          omega
        · omega
      · simp only [hv, ↓reduceIte, List.nil_append, List.mem_singleton] at he
        omega

/-- Chronological event order is proved independently of any payload values. -/
theorem history_ordered (c : Config) (ns : Nat → Bool) (t i : Nat) :
    (histories c ns t i).Pairwise (· < ·) := by
  induction t generalizing i with
  | zero => simp [histories]
  | succ t ih =>
    by_cases hs : i + 1 < c.length
    · simp only [histories, hs, ite_true]
      exact ih (i + 1)
    · simp only [histories, hs, ite_false]
      cases hv : specValid c ns t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply List.pairwise_append.mpr
        refine ⟨ih 0, by simp, ?_⟩
        intro a ha b hb
        have hbt : b = t := by simpa using hb
        subst b
        exact history_bounds c ns t 0 a ha
      · simp

theorem history_nodup (c : Config) (ns : Nat → Bool) (t i : Nat) :
    (histories c ns t i).Nodup := by
  change (histories c ns t i).Pairwise (fun a b => a ≠ b)
  exact (history_ordered c ns t i).imp (fun h => Nat.ne_of_lt h)

/-- All contributions belong to the same vector lane as their output clock. -/
theorem history_lane (c : Config) (ns : Nat → Bool) (t i e : Nat)
    (hi : i < c.length) (he : e ∈ histories c ns t i) :
    e % c.length = (t + i) % c.length := by
  induction t generalizing i with
  | zero => simp [histories] at he
  | succ t ih =>
    by_cases hs : i + 1 < c.length
    · simp only [histories, hs, ite_true] at he
      have ht : t + 1 + i = t + (i + 1) := by omega
      rw [ht]
      exact ih (i + 1) hs he
    · have hend : i + 1 = c.length := by omega
      have ht : t + 1 + i = t + c.length := by omega
      have hm : (t + 1 + i) % c.length = t % c.length := by
        rw [ht, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      rw [hm]
      simp only [histories, hs, ite_false] at he
      cases hv : specValid c ns t
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_singleton] at he
        rcases he with hold | hnew
        · simpa using ih 0 (by have := c.length_ge; omega) hold
        · subst e
          rfl
      · simp only [hv, ↓reduceIte, List.nil_append, List.mem_singleton] at he
        subst e
        rfl

/-- An event cannot be observed before its complete physical vector latency. -/
theorem history_ready_age (c : Config) (ns : Nat → Bool) (t i e : Nat)
    (hi : i < c.length) (he : e ∈ histories c ns t i) :
    e + c.length ≤ t + i := by
  induction t generalizing i with
  | zero => simp [histories] at he
  | succ t ih =>
    by_cases hs : i + 1 < c.length
    · simp only [histories, hs, ite_true] at he
      have hb := ih (i + 1) hs he
      omega
    · have hend : i + 1 = c.length := by omega
      simp only [histories, hs, ite_false] at he
      cases hv : specValid c ns t
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_singleton] at he
        rcases he with hold | hnew
        · have hb := ih 0 (by have := c.length_ge; omega) hold
          omega
        · omega
      · simp only [hv, ↓reduceIte, List.nil_append, List.mem_singleton] at he
        omega

/-- Every incoming event is delivered after exactly L clocks, for all control
histories.  No fairness premise is necessary because the source never stalls. -/
theorem event_delivery (c : Config) (ns : Nat → Bool) (t : Nat) :
    t ∈ histories c ns (t + c.length) 0 := by
  rw [histories_feedback]
  exact List.mem_append_right _ (by simp)

theorem no_early_delivery (c : Config) (ns : Nat → Bool) (eventTime t : Nat)
    (ht : t < eventTime + c.length) :
    eventTime ∉ histories c ns t 0 := by
  intro he
  have hb := history_ready_age c ns t 0 eventTime
    (by have := c.length_ge; omega) he
  omega

theorem reset_keeps_current_event (c : Config) (ns : Nat → Bool) (t : Nat)
    (hv : specValid c ns t = true) : histories c ns (t + c.length) 0 = [t] := by
  rw [histories_feedback]
  simp [hv]

theorem retention_preserves_order (c : Config) (ns : Nat → Bool) (t : Nat)
    (hv : specValid c ns t = false) :
    histories c ns (t + c.length) 0 = histories c ns t 0 ++ [t] := by
  rw [histories_feedback]
  simp [hv]

/-- A rising-edge service event at the end of an input vector makes all its
L corresponding output clocks valid.  Other controls and all payloads remain
arbitrary, and the statement names each contributing event independently. -/
theorem valid_frame_progress (c : Config) (xs : Nat → Input) (frameStart j : Nat)
    (hr : rising (fun s => (xs s).newAcc) (frameStart + c.length - 1) = true)
    (hj : j < c.length) :
    outputValid c (run c xs (frameStart + c.length + j)) = true ∧
      frameStart + j ∈ histories c (fun s => (xs s).newAcc)
        (frameStart + c.length + j) 0 := by
  have hl := c.length_ge
  constructor
  · apply (valid_exact_window c xs (frameStart + c.length + j)).2
    exact ⟨frameStart + c.length - 1, by omega, hr, by omega⟩
  · have hd := event_delivery c (fun s => (xs s).newAcc) (frameStart + j)
    have ht : frameStart + j + c.length = frameStart + c.length + j := by omega
    simpa only [ht] using hd

/-- Empty initial history gives a singleton on first delivery even without a request. -/
theorem first_vector_identity (c : Config) (ns : Nat → Bool) (j : Nat)
    (hj : j < c.length) : histories c ns (c.length + j) 0 = [j] := by
  rw [Nat.add_comm, histories_feedback, histories_startup c ns j 0 (by omega)]
  simp

theorem cold_start_quiet (c : Config) (xs : Nat → Input) (t : Nat)
    (quiet : ∀ s < t, (xs s).newAcc = false) :
    (observe c (run c xs t)).valid = false := by
  change outputValid c (run c xs t) = false
  apply Bool.eq_false_iff.mpr
  intro hv
  obtain ⟨s, hs, hr, _⟩ := (valid_exact_window c xs t).mp hv
  simp [rising, quiet s hs] at hr

def firstVectorInput (c : Config) (t : Nat) : Input :=
  ⟨singlePulse (c.length - 1) t, Int.ofNat (t + 1)⟩

/-- A legal productive witness for every length, width, sign and binary point.
Exactly one distinct timestamp contributes to each valid first-vector output;
small widths may wrap payload values but cannot conceal identity mistakes. -/
theorem useful_operation (c : Config) (j : Nat) (hj : j < c.length) :
    outputValid c (run c (firstVectorInput c) (c.length + j)) = true ∧
    outputBits c (run c (firstVectorInput c) (c.length + j)) =
      trunc c.width (ingress (Int.ofNat (j + 1))) ∧
    histories c (fun s => (firstVectorInput c s).newAcc) (c.length + j) 0 = [j] := by
  have hl := c.length_ge
  have hh := first_vector_identity c (fun s => (firstVectorInput c s).newAcc) j hj
  constructor
  · rw [valid_contract]
    change specValid c (singlePulse (c.length - 1)) (c.length + j) = true
    apply (single_pulse_window c (c.length - 1) (c.length + j)).2
    constructor <;> omega
  · constructor
    · rw [output_bits_contract]
      unfold specBits
      rw [hh]
      simp [eventSum, firstVectorInput]
    · exact hh

/-- Equal input prefixes have equal full circuit states; future data cannot
change a previously observed prefix. -/
theorem run_prefix_consistent (c : Config) (xs ys : Nat → Input) (t : Nat) :
    (∀ s, s < t → xs s = ys s) → run c xs t = run c ys t := by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    have hp : ∀ s, s < t → xs s = ys s := fun s hs => h s (by omega)
    rw [run_succ, run_succ, ih hp, h t (by omega)]

theorem observation_prefix_consistent (c : Config) (xs ys : Nat → Input)
    (horizon t : Nat) (ht : t ≤ horizon)
    (h : ∀ s, s < horizon → xs s = ys s) :
    observe c (run c xs t) = observe c (run c ys t) := by
  rw [run_prefix_consistent c xs ys t (fun s hs => h s (by omega))]

/-- Input-only description of a request, including the initial low delay bit. -/
def requestAt (xs : Nat → Input) (s : Nat) : Prop :=
  (xs s).newAcc = true ∧ (s = 0 ∨ (xs (s - 1)).newAcc = false)

theorem request_exact (xs : Nat → Input) (s : Nat) :
    rising (fun i => (xs i).newAcc) s = true ↔
    (xs s).newAcc = true ∧ (s = 0 ∨ (xs (s - 1)).newAcc = false) := by
  cases s <;> simp [rising, previousInput]

/-- CASPER-354. The physical output and the registered DSP selector follow the
same union of input windows. The current input cannot start a window at t. -/
theorem embedded_windows (c : Config) (xs : Nat → Input) (t : Nat) :
    let active := ∃ s, s < t ∧ (xs s).newAcc = true ∧
      (s = 0 ∨ (xs (s - 1)).newAcc = false) ∧ t ≤ s + c.length
    ((observe c (run c xs t)).valid = true ↔ active) ∧
    ((run c xs (t + 1)).dsp.op = 12 ↔ active) ∧
    ((run c xs (t + 1)).dsp.op = 15 ↔ ¬ active) := by
  intro active
  have h : outputValid c (run c xs t) = true ↔ active := by
    simp only [valid_exact_window, request_exact, active, and_assoc]
  refine ⟨h, ?_⟩
  rw [← h, run_succ]
  cases hv : outputValid c (run c xs t) <;> simp [step, dspLoad, opmode, hv]

/-- An edge resets even an already active counter. After that edge, until
another edge takes effect, age alone determines both count and public valid. -/
theorem restart_window (c : Config) (xs : Nat → Input) (s t : Nat)
    (hr : requestAt xs s) (hst : s < t)
    (last : ∀ u, s < u → u < t → ¬ requestAt xs u) :
    (run c xs t).pulse.count = min c.length (t - (s + 1)) ∧
    (outputValid c (run c xs t) = true ↔ t ≤ s + c.length) := by
  let ns := fun i => (xs i).newAcc
  have h := rise_le_epoch ns t s hst ((request_exact xs s).2 hr)
  have he : epoch ns t = s + 1 := by
    rcases epoch_origin ns t with hzero | ⟨u, hut, hu, he⟩
    · omega
    · have : u ≤ s := by
        apply Nat.le_of_not_lt
        intro h'
        exact last u h' hut ((request_exact xs u).1 hu)
      omega
  rw [run_pulse, pulseRun_count, countSpec, valid_contract, specValid, he, decide_eq_true_eq]
  simp
  omega

/-- Held input can start at any clock after any history. This includes the
first low output while the request is still asserted, and all later clocks. -/
theorem held_level_window (c : Config) (xs : Nat → Input) (s j : Nat)
    (start : s = 0 ∨ (xs (s - 1)).newAcc = false)
    (held : ∀ u, s ≤ u → u ≤ s + j → (xs u).newAcc = true) :
    (run c xs (s + j + 1)).pulse.count = min c.length j ∧
    (outputValid c (run c xs (s + j + 1)) = true ↔ j < c.length) := by
  have hr : requestAt xs s := ⟨held s (by omega) (by omega), start⟩
  have last : ∀ u, s < u → u < s + j + 1 → ¬ requestAt xs u := by
    rintro u hu ht ⟨_, hz | hp⟩
    · omega
    · rw [held (u - 1) (by omega) (by omega)] at hp
      contradiction
  obtain ⟨hc, hv⟩ := restart_window c xs s (s + j + 1) hr (by omega) last
  rw [show s + j + 1 - (s + 1) = j by omega] at hc
  exact ⟨hc, hv.trans (by omega)⟩

/-- Two edges with overlapping windows give uninterrupted service through the
second endpoint, strictly beyond the first. Later requests can only extend it. -/
theorem active_restart (c : Config) (xs : Nat → Input) (a b : Nat)
    (ha : requestAt xs a) (hb : requestAt xs b) (hab : a < b) (overlap : b ≤ a + c.length) :
    a + c.length < b + c.length ∧
    (run c xs (b + 1)).pulse.count = 0 ∧
    (∀ t, a < t → t ≤ b + c.length → outputValid c (run c xs t) = true) ∧
    ((∀ u, b < u → u ≤ b + c.length → ¬ requestAt xs u) →
      outputValid c (run c xs (b + c.length + 1)) = false) := by
  refine ⟨Nat.add_lt_add_right hab _, ?_, ?_, ?_⟩
  · rw [run_pulse]
    exact (pulse_rising_resets_next c _ b ((request_exact xs b).2 hb)).1
  · intro t ht he
    apply (valid_exact_window c xs t).2
    by_cases h : b < t
    · exact ⟨b, h, (request_exact xs b).2 hb, he⟩
    · exact ⟨a, ht, (request_exact xs a).2 ha, by omega⟩
  · intro h
    have hv := (restart_window c xs b (b + c.length + 1) hb (by omega)
      (fun u hu ht => h u hu (by omega))).2
    exact Bool.eq_false_iff.mpr (fun hh => by have := hv.mp hh; omega)

/-- The selected window clears feedback only. The input word is consumed on
every clock and reappears in its lane exactly one vector later. -/
theorem window_feedback (c : Config) (xs : Nat → Input) (t : Nat) :
    let active := ∃ s, s < t ∧ requestAt xs s ∧ t ≤ s + c.length
    let input := ((xs t).numerator % (2 ^ 48 : Int)).toNat
    let later := outputBits c (run c xs (t + c.length))
    (active → later = input % 2 ^ c.width) ∧
    (¬ active → later = (input + outputBits c (run c xs t)) % 2 ^ c.width) := by
  intro active input later
  have hv : outputValid c (run c xs t) = true ↔ active := by
    simp only [valid_exact_window, request_exact, active, requestAt]
  dsimp only [later]
  rw [output_recurrence, ← hv]
  cases outputValid c (run c xs t) <;> simp [combine, input, ingress, trunc]

/-- For every legal length there are two late requests two clocks apart.
Both restarts occur, and the second extends service past the first endpoint. -/
def pairedRequests (s : Nat) (t : Nat) : Input :=
  ⟨decide (t = s ∨ t = s + 2), 1⟩

theorem overlap_delivery (c : Config) (s : Nat) (late : c.length ≤ s) :
    let xs := pairedRequests s
    outputValid c (run c xs s) = false ∧
    (run c xs (s + 3)).pulse.count = 0 ∧
    (∀ t, s < t → t ≤ s + 2 + c.length → outputValid c (run c xs t) = true) ∧
    outputValid c (run c xs (s + 2 + c.length + 1)) = false := by
  intro xs
  have hl := c.length_ge
  have first : requestAt xs s := by simp [requestAt, xs, pairedRequests]; omega
  have second : requestAt xs (s + 2) := by simp [requestAt, xs, pairedRequests]
  obtain ⟨_, reset, service, stop⟩ := active_restart c xs s (s + 2) first second (by omega) (by omega)
  refine ⟨?_, reset, service, stop ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hv
    obtain ⟨u, hu, hr, _⟩ := (valid_exact_window c xs s).mp hv
    have high := ((request_exact xs u).1 hr).1
    simp only [xs, pairedRequests, decide_eq_true_eq] at high
    omega
  · intro u hu _ hr
    have high := hr.1
    simp only [xs, pairedRequests, decide_eq_true_eq] at high
    omega

end Casper.Dsp48eBramVacc

namespace Casper.Dsp48eBramVacc
namespace Simulink
open Casper.Simulink Casper.HW

variable (ty : Ty) (c : Config)

/-- The input pulse drives new_acc. Data timing tracks delivery of each numerator. -/
def inputs : Ports := single ty

def outputs : Ports :=
  ⟨Bool, fun valid => if valid then flagTy else
    ⟨c.width, if c.arithmetic == .signed then .signed else .unsigned,
      c.binaryPoint, false⟩, true⟩

def encode (x : Stream (inputs ty)) (t : Nat) : Input :=
  ⟨(x t).sync, ((x t).tv ()).val⟩

def frame (x : Stream (inputs ty)) (t : Nat) (y : Observation) : PortFrame (outputs c) :=
  ⟨fun i : Bool => BitVec.ofNat _ (if i then y.valid.toNat else y.data.bits),
    shift c.length false (pulses x) t⟩

def block : SimulinkBlock (inputs ty) (outputs c) :=
  ⟨fun x t => frame ty c x t (observe c (run c (encode ty x) t))⟩

theorem spec :
    Spec (block ty c) (fun x t => frame ty c x t (specObserve c (encode ty x) t)) := by
  intro x
  funext t
  exact congrArg (frame ty c x t) (family_contract c _ t)

theorem sync : SyncContract (block ty c) c.length := ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end Casper.Dsp48eBramVacc
