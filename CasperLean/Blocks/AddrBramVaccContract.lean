import CasperLean.Blocks.AddrBramVaccConfig
import CasperLean.Blocks.AddrBramVaccControl
import CasperLean.Blocks.AddrBramVaccDatapath
import CasperLean.Blocks.AddrBramVaccWidths
import CasperLean.Blocks.AddrBramVaccNumeric
import CasperLean.Blocks.AddrBramVaccMemory
import CasperLean.Blocks.AddrBramVaccStructure
import CasperLean.Core.Ports

/-!
Independent public contract.  Input events are identified by clock, not payload.
For each lane, its list is replaced at a clearing event and otherwise extended
in chronological order.  No definition of the specification calls the circuit
step, memory implementation, feedback evaluator, or public runner.
-/

namespace Casper.AddrBramVacc

/-- Chronological input-event identities contributing to feedback at `t`.
The parameter proof only rules out a zero lane period; it is not a behavioral hypothesis. -/
def eventHistory (span : Nat) (positive : 0 < span) (pulse : Nat → Bool)
    (t : Nat) : List Nat :=
  if _h : span ≤ t then
    let source := t - span
    if pulse source then [source]
    else eventHistory span positive pulse source ++ [source]
  else []
termination_by t
decreasing_by omega

def eventSum (input : Nat → Int) (events : List Nat) : Int :=
  (events.map input).sum

def feedbackSpec (span width : Nat) (positive : 0 < span)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) : Int :=
  eventSum input (eventHistory span positive pulse t) % (2 ^ width : Int)

def dataSpec (span width : Nat) (positive : 0 < span)
    (input : Nat → Int) (pulse : Nat → Bool) : Nat → Int
  | 0 => 0
  | t + 1 => feedbackSpec span width positive input pulse t

theorem eventHistory_startup (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t : Nat) (h : t < span) :
    eventHistory span positive pulse t = [] := by
  rw [eventHistory]
  simp [show ¬span ≤ t by omega]

theorem eventHistory_step (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t : Nat) :
    eventHistory span positive pulse (t + span) =
      if pulse t then [t] else eventHistory span positive pulse t ++ [t] := by
  rw [eventHistory]
  simp

theorem eventHistory_before_clock (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t k : Nat) (h : k ∈ eventHistory span positive pulse t) :
    k < t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [eventHistory] at h
    split at h
    next ht =>
      dsimp only at h
      split at h
      next hp => simp only [List.mem_singleton] at h; omega
      next hp =>
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · have hk := ih (t - span) (by omega) h
          omega
        · omega
    next ht => simp at h

/-- No event can reach feedback before one complete physical lane traversal. -/
theorem eventHistory_min_delay (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t k : Nat) (h : k ∈ eventHistory span positive pulse t) :
    k + span ≤ t := by
  rw [eventHistory] at h
  split at h
  next ht =>
    dsimp only at h
    split at h
    next hp => simp only [List.mem_singleton] at h; omega
    next hp =>
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · have hk := eventHistory_before_clock span positive pulse (t - span) k h
        omega
      · omega
  next ht => simp at h

theorem eventHistory_ordered (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t : Nat) :
    (eventHistory span positive pulse t).Pairwise (· < ·) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [eventHistory]
    split
    next ht =>
      dsimp only
      split
      next hp => simp
      next hp =>
        apply List.pairwise_append.mpr
        refine ⟨ih (t - span) (by omega), by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact eventHistory_before_clock span positive pulse (t - span) a ha
    next ht => simp

theorem eventHistory_no_duplicates (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t : Nat) :
    (eventHistory span positive pulse t).Nodup := by
  exact (eventHistory_ordered span positive pulse t).imp (fun h => Nat.ne_of_lt h)

/-- Every contributing event remains in its original interleaved lane. -/
theorem eventHistory_lane (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t k : Nat) (h : k ∈ eventHistory span positive pulse t) :
    k % span = t % span := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [eventHistory] at h
    split at h
    next ht =>
      have he : (t - span) % span = t % span := by
        have eq : t - span + span = t := by omega
        have hm : (t - span + span) % span = (t - span) % span := by simp
        exact hm.symm.trans (congrArg (fun n => n % span) eq)
      dsimp only at h
      split at h
      next hp => simp only [List.mem_singleton] at h; subst k; exact he
      next hp =>
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · exact (ih (t - span) (by omega) h).trans he
        · subst k; exact he
    next ht => simp at h

/-- At every input clock there is exactly one new event, including when its value is zero. -/
theorem eventHistory_current_event (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t : Nat) :
    t ∈ eventHistory span positive pulse (t + span) ∧
    (eventHistory span positive pulse (t + span)).getLast? = some t := by
  rw [eventHistory_step]
  split <;> simp

theorem eventHistory_clear_priority (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t : Nat) (h : pulse t = true) :
    eventHistory span positive pulse (t + span) = [t] := by
  simp [eventHistory_step, h]

theorem eventHistory_accumulation (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t : Nat) (h : pulse t = false) :
    eventHistory span positive pulse (t + span) =
      eventHistory span positive pulse t ++ [t] := by
  simp [eventHistory_step, h]

theorem eventSum_append (input : Nat → Int) (xs ys : List Nat) :
    eventSum input (xs ++ ys) = eventSum input xs + eventSum input ys := by
  simp [eventSum, List.sum_append]

theorem feedbackSpec_step (span width : Nat) (positive : 0 < span)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) :
    feedbackSpec span width positive input pulse (t + span) =
      wrap width (input t + if pulse t then 0 else
        feedbackSpec span width positive input pulse t) := by
  unfold feedbackSpec
  rw [eventHistory_step]
  cases hp : pulse t <;>
    simp [eventSum, List.sum_append, wrap, Int.add_emod, Int.add_comm]

/-- The actual register/memory execution equals the independent labelled-event sum. -/
theorem feedback_complete (span width : Nat) (hs : 7 ≤ span)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) :
    feedback span width input pulse t =
      feedbackSpec span width (by omega) input pulse t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < span
    · rw [feedback_startup span width input pulse t hs ht]
      simp [feedbackSpec, eventHistory_startup span (by omega) pulse t ht, eventSum]
    · have hp : 0 < span := by omega
      have he : t - span + span = t := by omega
      rw [← he, feedback_recurrence span width input pulse (t - span) hs,
        feedbackSpec_step]
      rw [ih (t - span) (by omega)]

theorem dataOut_complete (span width : Nat) (hs : 7 ≤ span)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) :
    dataOut span width input pulse t =
      dataSpec span width (by omega) input pulse t := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [dataOut_succ]
    exact feedback_complete span width hs input pulse t

/-- A wall-clock input identity appears at the public data output after exactly N+1 clocks. -/
theorem public_event_delivery (span : Nat) (positive : 0 < span)
    (pulse : Nat → Bool) (t : Nat) :
    t ∈ eventHistory span positive pulse (t + span) ∧
    ∀ s, s < t + span → t ∉ eventHistory span positive pulse s := by
  refine ⟨(eventHistory_current_event span positive pulse t).1, ?_⟩
  intro s hs hm
  have := eventHistory_min_delay span positive pulse s t hm
  omega

/-- `nextpow2(N)` for positive integral N, with explicit zero/one extension. -/
def addressWidth (span : Nat) : Nat := nextPowerWidth span

def addressPeriod (span : Nat) : Nat := span

structure PublicOutput where
  addr : Nat
  dout : Int
  we : Bool
  width : Nat
  binaryPoint : Int
  arithmetic : Arithmetic
  deriving DecidableEq, Repr

def publicSample (c : Configuration) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) : PublicOutput :=
  let ctrl := controlRun c.span (addressPeriod c.span) newAcc
  let pulse := fun s => pulseSelect c.span (ctrl s)
  { addr := (ctrl t).address
    dout := dataOut c.span c.width (fun s => quantize inputPoint c.binaryPoint (data s)) pulse t
    we := (ctrl t).we
    width := c.width
    binaryPoint := c.binaryPoint
    arithmetic := c.arithmetic }

def publicSpec (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) : PublicOutput :=
  { addr := (t - lastReset newAcc t) % addressPeriod c.span
    dout := dataSpec c.span c.width (by have := legal.ring; omega)
      (fun s => quantize inputPoint c.binaryPoint (data s))
      (controlPulseSpec c.span newAcc) t
    we := controlWeSpec c.span newAcc t
    width := c.width
    binaryPoint := c.binaryPoint
    arithmetic := c.arithmetic }

/-- Complete public interface: all three outputs, metadata, arbitrary controls and clocks. -/
theorem public_complete (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    publicSample c inputPoint data newAcc t = publicSpec c legal inputPoint data newAcc t := by
  have hp : (fun s => pulseSelect c.span
      (controlRun c.span (addressPeriod c.span) newAcc s)) =
      controlPulseSpec c.span newAcc := by
    funext s
    exact controlPulse_exact c.span (addressPeriod c.span) newAcc s
  simp only [publicSample, publicSpec]
  rw [controlAddress_exact, controlWe_exact, hp,
    dataOut_complete c.span c.width legal.ring]

def run (c : Configuration) (inputPoint : Int) (data : Nat → Int)
    (newAcc : Nat → Bool) (horizon : Nat) : List PublicOutput :=
  (List.range horizon).map (publicSample c inputPoint data newAcc)

def contractTrace (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (horizon : Nat) : List PublicOutput :=
  (List.range horizon).map (publicSpec c legal inputPoint data newAcc)

theorem run_complete (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (horizon : Nat) :
    run c inputPoint data newAcc horizon =
      contractTrace c legal inputPoint data newAcc horizon := by
  unfold run contractTrace
  congr 1
  funext t
  exact public_complete c legal inputPoint data newAcc t

theorem run_length (c : Configuration) (inputPoint : Int) (data : Nat → Int)
    (newAcc : Nat → Bool) (horizon : Nat) :
    (run c inputPoint data newAcc horizon).length = horizon := by simp [run]

theorem run_prefix_consistent (c : Configuration) (inputPoint : Int) (data : Nat → Int)
    (newAcc : Nat → Bool) (horizon extra : Nat) :
    (run c inputPoint data newAcc (horizon + extra)).take horizon =
      run c inputPoint data newAcc horizon := by
  unfold run
  rw [← List.map_take]
  simp [List.take_range, Nat.min_eq_left (Nat.le_add_right horizon extra)]

/-- Public causality when two input streams agree on the strict time prefix. -/
theorem public_input_causality (c : Configuration) (inputPoint : Int)
    (data otherData : Nat → Int) (newAcc otherNewAcc : Nat → Bool) (t : Nat)
    (hd : ∀ s, s < t → data s = otherData s)
    (hn : ∀ s, s < t → newAcc s = otherNewAcc s) :
    publicSample c inputPoint data newAcc t =
      publicSample c inputPoint otherData otherNewAcc t := by
  have hc : ∀ j, j ≤ t →
      controlRun c.span (addressPeriod c.span) newAcc j =
      controlRun c.span (addressPeriod c.span) otherNewAcc j := by
    intro j hj
    exact controlRun_prefix_consistent _ _ _ _ j (fun s hs => hn s (by omega))
  have hm := datapathRun_prefix c.span c.width
    (fun s => quantize inputPoint c.binaryPoint (data s))
    (fun s => quantize inputPoint c.binaryPoint (otherData s))
    (fun s => pulseSelect c.span (controlRun c.span (addressPeriod c.span) newAcc s))
    (fun s => pulseSelect c.span (controlRun c.span (addressPeriod c.span) otherNewAcc s)) t
    (fun s hs => by rw [hd s hs])
    (fun s hs => by rw [hc s (by omega)])
  simp only [publicSample, dataOut]
  rw [hc t (by omega), hm]

theorem public_metadata (c : Configuration) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    (publicSample c inputPoint data newAcc t).width = c.width ∧
    (publicSample c inputPoint data newAcc t).binaryPoint = c.binaryPoint ∧
    (publicSample c inputPoint data newAcc t).arithmetic = c.arithmetic := by
  exact ⟨rfl, rfl, rfl⟩

/-- Unconditional in-bounds addressing: every emitted address is strictly below `c.span`. -/
theorem public_address_in_bounds (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    (publicSample c inputPoint data newAcc t).addr < c.span := by
  exact controlAddress_bounded c.span (addressPeriod c.span)
    (by unfold addressPeriod; have := legal.1; omega) newAcc t

theorem public_address_range (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    (publicSample c inputPoint data newAcc t).addr < 2 ^ addressWidth c.span := by
  have hb := public_address_in_bounds c legal inputPoint data newAcc t
  have hp := nextPowerPeriod_ge c.span
  unfold addressWidth
  unfold nextPowerPeriod at hp
  omega

/-- Cold-start quietness: before the first `new_acc` assertion, `we` stays `false`. -/
theorem public_cold_start_quiet (c : Configuration) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat)
    (quiet : ∀ s, s < t → newAcc s = false) :
    (publicSample c inputPoint data newAcc t).we = false :=
  (control_cold_start_quiet c.span (addressPeriod c.span) newAcc t quiet).2

theorem public_write_iff_recent_edge (c : Configuration) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    (publicSample c inputPoint data newAcc t).we = true ↔
      ∃ r, r + 2 ≤ t ∧ risingInput newAcc r = true ∧ t ≤ r + 1 + c.span := by
  cases t with
  | zero => simp [publicSample, controlRun, controlInitial]
  | succ t =>
    simp only [publicSample, controlWe_delay, pulse_iff_recent_edge]
    apply exists_congr
    intro r
    constructor <;> rintro ⟨hl, he, hu⟩ <;> exact ⟨by omega, he, by omega⟩

theorem public_regular_write_window (c : Configuration) (inputPoint : Int)
    (data : Nat → Int) (i : Nat) (hi : i < c.span) :
    (publicSample c inputPoint data isolatedNewAcc (i + 2)).we = true ∧
    (publicSample c inputPoint data isolatedNewAcc (i + 2)).addr = i := by
  exact control_isolated_useful c.span (addressPeriod c.span)
    (by unfold addressPeriod; exact Nat.le_refl _) i hi

/-- Held-high `new_acc` sweeps every vector bin `0..c.span-1` in order without bin-0 overwrite. -/
theorem public_held_high_window (c : Configuration) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t k : Nat)
    (before : t = 0 ∨ newAcc (t - 1) = false)
    (high : ∀ j, t ≤ j → j ≤ t + k → newAcc j = true)
    (hk : k < c.span) :
    (publicSample c inputPoint data newAcc (t + 2 + k)).we = true ∧
    (publicSample c inputPoint data newAcc (t + 2 + k)).addr = k := by
  have hw := control_held_window c.span (addressPeriod c.span) newAcc t k before high
  simp only [publicSample]
  refine ⟨by simpa [hk] using hw.2.1, ?_⟩
  simpa [addressPeriod, Nat.mod_eq_of_lt hk] using hw.2.2

theorem public_held_high_no_overwrite (c : Configuration) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t i j : Nat)
    (before : t = 0 ∨ newAcc (t - 1) = false)
    (high : ∀ m, t ≤ m → m ≤ t + max i j → newAcc m = true)
    (hi : i < c.span) (hj : j < c.span) (hne : i ≠ j) :
    (publicSample c inputPoint data newAcc (t + 2 + i)).we = true ∧
    (publicSample c inputPoint data newAcc (t + 2 + j)).we = true ∧
    (publicSample c inputPoint data newAcc (t + 2 + i)).addr ≠
      (publicSample c inputPoint data newAcc (t + 2 + j)).addr := by
  have hwi := public_held_high_window c inputPoint data newAcc t i before
    (fun m hlo hhi => high m hlo (by omega)) hi
  have hwj := public_held_high_window c inputPoint data newAcc t j before
    (fun m hlo hhi => high m hlo (by omega)) hj
  refine ⟨hwi.1, hwj.1, ?_⟩
  rw [hwi.2, hwj.2]
  exact hne

theorem public_code_range (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    0 ≤ (publicSample c inputPoint data newAcc t).dout ∧
    (publicSample c inputPoint data newAcc t).dout < (2 ^ c.width : Int) := by
  cases t with
  | zero =>
    change 0 ≤ (0 : Int) ∧ (0 : Int) < 2 ^ c.width
    exact ⟨by decide, Int.pow_pos (by decide)⟩
  | succ t =>
    simp only [publicSample, dataOut_succ]
    rw [feedback_complete c.span c.width legal.ring]
    exact wrap_range c.width _

/-- One nonzero data event is delivered in every meaningful configuration class. -/
theorem public_nonzero_witness (c : Configuration) (legal : Legal c)
    (newAcc : Nat → Bool) :
    (publicSample c c.binaryPoint (fun _ => 1) newAcc c.span).dout = 0 ∧
    (publicSample c c.binaryPoint (fun _ => 1) newAcc (c.span + 1)).dout = 1 := by
  simp only [publicSample, quantize_same_point]
  exact datapath_productive_witness c.span c.width _ _ legal.ring legal.2.1 rfl

def sourceConfiguration (c : Configuration) : SourceConfiguration :=
  ⟨c.span, c.width, c.binaryPoint, c.arithmetic == .signed⟩

/-- The model's memory/format parameters are the resolved source expressions. -/
theorem source_execution_parameters (c : Configuration) (legal : Legal c) :
    (resolveSourceParameters (sourceConfiguration c)).dataWidth = c.width ∧
    (resolveSourceParameters (sourceConfiguration c)).binaryPoint = c.binaryPoint ∧
    (resolveSourceParameters (sourceConfiguration c)).activeRing = c.span - 6 ∧
    (resolveSourceParameters (sourceConfiguration c)).bramDelay = c.span - 4 ∧
    (resolveSourceParameters (sourceConfiguration c)).addressCounterMaximum = c.span - 1 ∧
    (resolveSourceParameters (sourceConfiguration c)).addressWidth = addressWidth c.span ∧
    (resolveSourceParameters (sourceConfiguration c)).pulseWidth = nextPowerWidth (c.span + 1) ∧
    (resolveSourceParameters (sourceConfiguration c)).ramAddressWidth = physicalRamWidth c.span := by
  have hs := legal.ring
  have he : c.span - 2 - 2 = c.span - 4 := by omega
  have he6 : c.span - 4 - 2 = c.span - 6 := by omega
  simp [resolveSourceParameters, sourceConfiguration, addressWidth, nextPowerWidth,
    sourceCeilLog2, physicalRamWidth, he, he6] <;> constructor <;> rfl

/-- At every reachable clock, the actual pulse-counter value fits the width
configured by the source, so finite-width wrapping does not change it. -/
theorem control_source_counter_storage_exact (c : Configuration)
    (newAcc : Nat → Bool) (t : Nat) :
    (controlRun c.span (addressPeriod c.span) newAcc t).count %
        2 ^ (resolveSourceParameters (sourceConfiguration c)).pulseWidth =
      (controlRun c.span (addressPeriod c.span) newAcc t).count := by
  change (controlRun c.span (addressPeriod c.span) newAcc t).count %
      nextPowerPeriod (c.span + 1) = _
  cases t with
  | zero => simp [controlRun, controlInitial]
  | succ t =>
    exact pulseCounter_next_storage_exact _ _ (newAcc t &&
      !(controlRun c.span (addressPeriod c.span) newAcc t).previous)
      (controlRun c.span (addressPeriod c.span) newAcc t).armed
      (controlCount_bounded _ _ _ _)

theorem eventSum_zero (events : List Nat) : eventSum (fun _ => 0) events = 0 := by
  induction events with
  | nil => rfl
  | cons a rest ih => simp [eventSum, List.sum_cons] at ih ⊢; exact ih

theorem zero_input_is_useful (span width : Nat) (hs : 7 ≤ span) (pulse : Nat → Bool)
    (t : Nat) : feedback span width (fun _ => 0) pulse t = 0 := by
  rw [feedback_complete span width hs]
  simp [feedbackSpec, eventSum_zero]

theorem address_nonpower_witness :
    addressWidth 9 = 4 ∧ addressPeriod 9 = 9 ∧
    (controlRun 9 (addressPeriod 9) (fun _ => false) 9).address = 0 ∧
    (controlRun 9 (addressPeriod 9) (fun _ => false) 9).we = false ∧
    (controlRun 9 (addressPeriod 9) (fun _ => true) 10).address = 8 ∧
    (controlRun 9 (addressPeriod 9) (fun _ => true) 10).we = true ∧
    (controlRun 9 (addressPeriod 9) (fun _ => true) 11).address = 0 ∧
    (controlRun 9 (addressPeriod 9) (fun _ => true) 11).we = false := by decide

/-- No spacing premise. The address/write response and the cleared input
contribution travel through distinct paths to the public outputs. -/
theorem public_restart_clears (c : Configuration) (legal : Legal c) (bi : Int)
    (din : Nat → Int) (x : Nat → Bool) (t : Nat)
    (rise : x t = true ∧ (t = 0 ∨ x (t - 1) = false)) :
    (publicSample c bi din x (t + 2)).addr = 0 ∧
    (publicSample c bi din x (t + 2)).we = true ∧
    (publicSample c bi din x (t + c.span + 2)).dout =
      quantize bi c.binaryPoint (din (t + 1)) % (2 ^ c.width : Int) := by
  have pos : 0 < c.span := by have := legal.1; omega
  have hr : risingInput x t = true := by
    cases t <;> simp [risingInput, previousInput] at rise ⊢ <;> exact rise
  have hw := control_restart_window c.span (addressPeriod c.span) x t 0 rise (by intros; omega)
  simp only [Nat.add_zero, pos, decide_true] at hw
  refine ⟨control_reset_priority _ _ x t hr, hw.2.1, ?_⟩
  simp only [publicSample]
  rw [show t + c.span + 2 = (t + 1) + c.span + 1 by omega,
    dataOut_recurrence _ _ _ _ _ legal.ring, hw.1]
  simp [wrap]

end Casper.AddrBramVacc

namespace Casper.AddrBramVacc
namespace Simulink
open Casper.Simulink Casper.HW

variable (ty : Ty) (c : Configuration)

/-- The new_acc pulse drives the control path. Sync follows the data event
through the feedback ring and final output register. -/
def inputs : Ports := single ty

def outputs : Ports :=
  let dataTy : Ty :=
    ⟨c.width, if c.arithmetic == .signed then .signed else .unsigned, c.binaryPoint, false⟩
  join (single (unsignedTy (addressWidth c.span))) (join (single dataTy) (single flagTy))

def data (x : Stream (inputs ty)) (t : Nat) : Int := ((x t).tv ()).val

def decode (x : Stream (inputs ty)) (t : Nat) (y : PublicOutput) : PortFrame (outputs c) :=
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun _ => y.addr)
    (Sum.elim (fun _ => (BitVec.ofInt c.width y.dout).toNat) (fun _ => y.we.toNat)) i),
    shift (c.span + 1) false (pulses x) t⟩

def block : SimulinkBlock (inputs ty) (outputs c) :=
  ⟨fun x t => decode ty c x t (publicSample c ty.bp (data ty x) (pulses x) t)⟩

theorem spec (legal : Legal c) :
    Spec (block ty c) (fun x t =>
      decode ty c x t (publicSpec c legal ty.bp (data ty x) (pulses x) t)) := by
  intro x
  funext t
  have h := congrArg (fun ys => ys[t]?)
    (run_complete c legal ty.bp (data ty x) (pulses x) (t + 1))
  simp [run, contractTrace] at h
  exact congrArg (decode ty c x t) h

theorem sync : SyncContract (block ty c) (c.span + 1) := ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end Casper.AddrBramVacc
