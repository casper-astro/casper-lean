import CasperLean.Blocks.AddrBramVaccContract
import CasperLean.Blocks.AddrBramVaccDatapath

/-!
# Executable event provenance for addr_bram_vacc

This is an instrumented execution of the same registers, Mux, wrapping adder,
read-before-write memory, and output register as `datapathRun`.  Event identities
travel with words through every primitive.  Erasure is proved to recover the
original numerical state transition and every finite execution.  Thus the event
contract is not inferred from equality of possibly equal or cancelling payloads.

The adder concatenates its older feedback identities before its current-input
identities.  This is chronological provenance of addition, not a change to the
numeric operand order or to the source's physical port numbering.
-/

namespace Casper.AddrBramVacc

structure TaggedWord where
  value : Int
  events : List Nat
  deriving DecidableEq, Repr

def taggedZero : TaggedWord := ⟨0, []⟩

def taggedAdder (width : Nat) (input feedbackWord : TaggedWord) : TaggedWord :=
  ⟨wrap width (input.value + feedbackWord.value), feedbackWord.events ++ input.events⟩

structure TaggedRingState where
  cells : Nat → TaggedWord
  cursor : Nat

def taggedRingInit : TaggedRingState := ⟨fun _ => taggedZero, 0⟩

def taggedRingStep (size : Nat) (word : TaggedWord)
    (state : TaggedRingState) : TaggedRingState where
  cells := fun i => if i + 1 < size then state.cells (i + 1) else word
  cursor := (state.cursor + 1) % size

def taggedRingRun (size : Nat) (input : Nat → TaggedWord) : Nat → TaggedRingState
  | 0 => taggedRingInit
  | t + 1 => taggedRingStep size (input t) (taggedRingRun size input t)

def eraseTaggedRing (state : TaggedRingState) : RingState :=
  ⟨fun i => (state.cells i).value, state.cursor⟩

theorem erase_taggedRingInit : eraseTaggedRing taggedRingInit = ringInit := rfl

theorem erase_taggedRingStep (size : Nat) (word : TaggedWord)
    (state : TaggedRingState) :
    eraseTaggedRing (taggedRingStep size word state) =
      ringStep size word.value (eraseTaggedRing state) := by
  simp only [eraseTaggedRing, taggedRingStep, ringStep]
  congr 1
  funext i
  split <;> rfl

theorem erase_taggedRingRun (size : Nat) (input : Nat → TaggedWord) (t : Nat) :
    eraseTaggedRing (taggedRingRun size input t) =
      ringRun size (fun s => (input s).value) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [taggedRingRun, erase_taggedRingStep, ih, ringRun]

/-- Both payload and identity list come from the actual earlier write. -/
theorem taggedRing_cell (size : Nat) (input : Nat → TaggedWord) (t i : Nat)
    (hi : i < size) :
    (taggedRingRun size input t).cells i =
      if t + i < size then taggedZero else input (t + i - size) := by
  induction t generalizing i with
  | zero => simp [taggedRingRun, taggedRingInit, hi]
  | succ t ih =>
    change (if i + 1 < size then (taggedRingRun size input t).cells (i + 1)
            else input t) =
      if t + 1 + i < size then taggedZero else input (t + 1 + i - size)
    by_cases hnext : i + 1 < size
    · rw [ite_eq_left hnext, ih (i + 1) hnext]
      have he : t + (i + 1) = t + 1 + i := by omega
      rw [he]
    · rw [ite_eq_right hnext]
      have hfill : ¬t + 1 + i < size := by omega
      have he : t + 1 + i - size = t := by omega
      simp only [hfill, ite_false, he]

theorem taggedRing_read_delay (size : Nat) (input : Nat → TaggedWord) (t : Nat)
    (positive : 0 < size) :
    (taggedRingRun size input (t + size)).cells 0 = input t := by
  rw [taggedRing_cell size input (t + size) 0 positive]
  have hfill : ¬t + size + 0 < size := by omega
  have he : t + size + 0 - size = t := by omega
  simp only [hfill, ite_false, he]

structure TaggedDatapathState where
  dinFirst : TaggedWord
  dinSecond : TaggedWord
  muxFirst : TaggedWord
  muxSecond : TaggedWord
  adderFirst : TaggedWord
  adderSecond : TaggedWord
  bram : TaggedRingState
  ramFirst : TaggedWord
  ramSecond : TaggedWord
  dout : TaggedWord

def taggedDatapathInit : TaggedDatapathState where
  dinFirst := taggedZero
  dinSecond := taggedZero
  muxFirst := taggedZero
  muxSecond := taggedZero
  adderFirst := taggedZero
  adderSecond := taggedZero
  bram := taggedRingInit
  ramFirst := taggedZero
  ramSecond := taggedZero
  dout := taggedZero

/-- Actual primitive composition with instrumentation. Neither the independent
event history nor the independent numerical specification is called here. -/
def taggedDatapathStep (length width : Nat) (input : TaggedWord) (pulse : Bool)
    (state : TaggedDatapathState) : TaggedDatapathState where
  dinFirst := input
  dinSecond := state.dinFirst
  muxFirst := if pulse then taggedZero else state.ramSecond
  muxSecond := state.muxFirst
  adderFirst := taggedAdder width state.dinSecond state.muxSecond
  adderSecond := state.adderFirst
  bram := taggedRingStep (length - 6) state.adderSecond state.bram
  ramFirst := state.bram.cells 0
  ramSecond := state.ramFirst
  dout := state.ramSecond

def taggedDatapathRun (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) : Nat → TaggedDatapathState
  | 0 => taggedDatapathInit
  | t + 1 => taggedDatapathStep length width ⟨input t, [t]⟩ (pulse t)
      (taggedDatapathRun length width input pulse t)

def eraseTaggedDatapath (state : TaggedDatapathState) : DatapathState where
  dinFirst := state.dinFirst.value
  dinSecond := state.dinSecond.value
  muxFirst := state.muxFirst.value
  muxSecond := state.muxSecond.value
  adderFirst := state.adderFirst.value
  adderSecond := state.adderSecond.value
  bram := eraseTaggedRing state.bram
  ramFirst := state.ramFirst.value
  ramSecond := state.ramSecond.value
  dout := state.dout.value

theorem erase_taggedDatapathInit :
    eraseTaggedDatapath taggedDatapathInit = datapathInit := rfl

/-- Erasure commutes with every individual clock transition, for arbitrary
states and words; it does not assume an invariant or the desired contract. -/
theorem erase_taggedDatapathStep (length width : Nat) (input : TaggedWord)
    (pulse : Bool) (state : TaggedDatapathState) :
    eraseTaggedDatapath (taggedDatapathStep length width input pulse state) =
      datapathStep length width input.value pulse (eraseTaggedDatapath state) := by
  cases pulse <;>
    simp [eraseTaggedDatapath, taggedDatapathStep, datapathStep, taggedAdder,
      taggedZero, erase_taggedRingStep]
      <;> rfl

/-- Instrumentation erases to the complete original register and memory state. -/
theorem erase_taggedDatapathRun (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    eraseTaggedDatapath (taggedDatapathRun length width input pulse t) =
      datapathRun length width input pulse t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [taggedDatapathRun, erase_taggedDatapathStep, ih, datapathRun]

def taggedFeedback (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) : TaggedWord :=
  (taggedDatapathRun length width input pulse t).ramSecond

def taggedDataOut (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) : TaggedWord :=
  (taggedDatapathRun length width input pulse t).dout

theorem taggedFeedback_erasure (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    (taggedFeedback length width input pulse t).value =
      feedback length width input pulse t := by
  change (eraseTaggedDatapath (taggedDatapathRun length width input pulse t)).ramSecond =
    (datapathRun length width input pulse t).ramSecond
  rw [erase_taggedDatapathRun]

theorem taggedDataOut_erasure (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    (taggedDataOut length width input pulse t).value =
      dataOut length width input pulse t := by
  change (eraseTaggedDatapath (taggedDatapathRun length width input pulse t)).dout =
    (datapathRun length width input pulse t).dout
  rw [erase_taggedDatapathRun]

theorem tagged_adderSecond_four (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    (taggedDatapathRun length width input pulse (t + 4)).adderSecond =
      taggedAdder width ⟨input t, [t]⟩
        (if pulse t then taggedZero else taggedFeedback length width input pulse t) := rfl

theorem tagged_ramSecond_two (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    (taggedDatapathRun length width input pulse (t + 2)).ramSecond =
      (taggedDatapathRun length width input pulse t).bram.cells 0 := rfl

theorem tagged_bram_eq_ring (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    (taggedDatapathRun length width input pulse t).bram =
      taggedRingRun (length - 6)
        (fun j => (taggedDatapathRun length width input pulse j).adderSecond) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [taggedDatapathRun, taggedDatapathStep, taggedRingRun]
    rw [ih]

theorem tagged_adderSecond_startup (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (ht : t < 4) :
    (taggedDatapathRun length width input pulse t).adderSecond = taggedZero := by
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [taggedDatapathRun, taggedDatapathStep, taggedDatapathInit,
      taggedAdder, taggedZero, wrap]

theorem taggedFeedback_startup (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (hLength : 7 ≤ length) (ht : t < length) :
    taggedFeedback length width input pulse t = taggedZero := by
  have hsize : 0 < length - 6 := by omega
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ t =>
      change (taggedDatapathRun length width input pulse (t + 2)).ramSecond = taggedZero
      rw [tagged_ramSecond_two, tagged_bram_eq_ring]
      rw [taggedRing_cell (length - 6)
        (fun j => (taggedDatapathRun length width input pulse j).adderSecond) t 0 hsize]
      simp only [Nat.add_zero]
      by_cases hfill : t < length - 6
      · simp only [hfill, ite_true]
      · rw [ite_eq_right hfill]
        exact tagged_adderSecond_startup length width input pulse _ (by omega)

/-- Proven composition of the tagged registers and actual tagged memory. -/
theorem taggedFeedback_recurrence (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (hLength : 7 ≤ length) :
    taggedFeedback length width input pulse (t + length) =
      taggedAdder width ⟨input t, [t]⟩
        (if pulse t then taggedZero else taggedFeedback length width input pulse t) := by
  have hsize : 0 < length - 6 := by omega
  have ht : t + length = (t + 4 + (length - 6)) + 2 := by omega
  unfold taggedFeedback
  rw [ht, tagged_ramSecond_two, tagged_bram_eq_ring]
  rw [taggedRing_read_delay (length - 6)
    (fun j => (taggedDatapathRun length width input pulse j).adderSecond) (t + 4) hsize]
  exact tagged_adderSecond_four length width input pulse t

theorem taggedFeedback_events_step (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (hLength : 7 ≤ length) :
    (taggedFeedback length width input pulse (t + length)).events =
      if pulse t then [t] else (taggedFeedback length width input pulse t).events ++ [t] := by
  rw [taggedFeedback_recurrence length width input pulse t hLength]
  cases hp : pulse t <;> simp [taggedAdder, taggedZero]

/-- The independently specified identities are the actual circuit's propagated
identities, even when payloads are equal, zero, or cancel modulo the word width. -/
theorem taggedFeedback_events_exact (length width : Nat) (hLength : 7 ≤ length)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) :
    (taggedFeedback length width input pulse t).events =
      eventHistory length (by omega) pulse t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < length
    · rw [taggedFeedback_startup length width input pulse t hLength ht]
      simpa [taggedZero] using (eventHistory_startup length (by omega) pulse t ht).symm
    · have he : t - length + length = t := by omega
      rw [← he, taggedFeedback_events_step length width input pulse (t - length) hLength,
        eventHistory_step]
      rw [ih (t - length) (by omega)]

theorem taggedDataOut_zero (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) : taggedDataOut length width input pulse 0 = taggedZero := rfl

theorem taggedDataOut_succ (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    taggedDataOut length width input pulse (t + 1) =
      taggedFeedback length width input pulse t := rfl

/-- Independent output-event specification with the separate public output register. -/
def outputEventHistory (length : Nat) (positive : 0 < length)
    (pulse : Nat → Bool) : Nat → List Nat
  | 0 => []
  | t + 1 => eventHistory length positive pulse t

theorem taggedDataOut_events_exact (length width : Nat) (hLength : 7 ≤ length)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) :
    (taggedDataOut length width input pulse t).events =
      outputEventHistory length (by omega) pulse t := by
  cases t with
  | zero => rfl
  | succ t => exact taggedFeedback_events_exact length width hLength input pulse t

/-- Joint payload/provenance contract for the executable instrumented datapath. -/
theorem taggedDataOut_complete (length width : Nat) (hLength : 7 ≤ length)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) :
    (taggedDataOut length width input pulse t).value =
        dataSpec length width (by omega) input pulse t ∧
    (taggedDataOut length width input pulse t).events =
        outputEventHistory length (by omega) pulse t := by
  constructor
  · rw [taggedDataOut_erasure]
    exact dataOut_complete length width hLength input pulse t
  · exact taggedDataOut_events_exact length width hLength input pulse t

theorem taggedDataOut_ordered (length width : Nat) (hLength : 7 ≤ length)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) :
    (taggedDataOut length width input pulse t).events.Pairwise (· < ·) := by
  rw [taggedDataOut_events_exact length width hLength]
  cases t with
  | zero => simp [outputEventHistory]
  | succ t => exact eventHistory_ordered length (by omega) pulse t

theorem taggedDataOut_no_duplicates (length width : Nat) (hLength : 7 ≤ length)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) :
    (taggedDataOut length width input pulse t).events.Nodup :=
  (taggedDataOut_ordered length width hLength input pulse t).imp
    (fun h => Nat.ne_of_lt h)

theorem taggedDataOut_lane (length width : Nat) (hLength : 7 ≤ length)
    (input : Nat → Int) (pulse : Nat → Bool) (t k : Nat)
    (hk : k ∈ (taggedDataOut length width input pulse (t + 1)).events) :
    k % length = t % length := by
  rw [taggedDataOut_events_exact length width hLength] at hk
  exact eventHistory_lane length (by omega) pulse t k hk

/-- Every actual feedback contributor has traversed the full feedback pipeline. -/
theorem taggedFeedback_event_latency (length width : Nat) (hLength : 7 ≤ length)
    (input : Nat → Int) (pulse : Nat → Bool) (t k : Nat)
    (hk : k ∈ (taggedFeedback length width input pulse t).events) :
    k + length ≤ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < length
    · rw [taggedFeedback_startup length width input pulse t hLength ht] at hk
      simp [taggedZero] at hk
    · have he : t - length + length = t := by omega
      rw [← he, taggedFeedback_events_step length width input pulse (t - length) hLength] at hk
      split at hk
      next hp => simp only [List.mem_singleton] at hk; omega
      next hp =>
        simp only [List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | hk
        · have hprev := ih (t - length) (by omega) hk
          omega
        · omega

theorem taggedDataOut_event_latency (length width : Nat) (hLength : 7 ≤ length)
    (input : Nat → Int) (pulse : Nat → Bool) (t k : Nat)
    (hk : k ∈ (taggedDataOut length width input pulse t).events) :
    k + length + 1 ≤ t := by
  cases t with
  | zero => simp [taggedDataOut, taggedDatapathRun, taggedDatapathInit, taggedZero] at hk
  | succ t =>
    rw [taggedDataOut_succ] at hk
    have h := taggedFeedback_event_latency length width hLength input pulse t k hk
    omega

/-- Exact first possible delivery of every input identity, with no fairness,
nonzero-payload, no-overflow, or no-reset premise. -/
theorem taggedDataOut_event_delivery (length width : Nat) (hLength : 7 ≤ length)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) :
    t ∈ (taggedDataOut length width input pulse (t + length + 1)).events ∧
    ∀ s, s < t + length + 1 → t ∉ (taggedDataOut length width input pulse s).events := by
  constructor
  · rw [taggedDataOut_succ, taggedFeedback_events_step length width input pulse t hLength]
    split <;> simp
  · intro s hs hk
    have h := taggedDataOut_event_latency length width hLength input pulse s t hk
    omega

/-- An actual clearing Mux discards all preceding identities while retaining
the current input; absence of old contributors is not inferred from zero sums. -/
theorem taggedDataOut_clear_priority (length width : Nat) (hLength : 7 ≤ length)
    (input : Nat → Int) (pulse : Nat → Bool) (t : Nat) (hp : pulse t = true) :
    (taggedDataOut length width input pulse (t + length + 1)).events = [t] := by
  rw [taggedDataOut_succ, taggedFeedback_events_step length width input pulse t hLength]
  simp [hp]

theorem taggedDatapathRun_causal (length width : Nat) (input other : Nat → Int)
    (pulse otherPulse : Nat → Bool) (t : Nat)
    (hinput : ∀ j, j < t → input j = other j)
    (hpulse : ∀ j, j < t → pulse j = otherPulse j) :
    taggedDatapathRun length width input pulse t =
      taggedDatapathRun length width other otherPulse t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs := ih (fun j hj => hinput j (by omega))
      (fun j hj => hpulse j (by omega))
    rw [taggedDatapathRun, taggedDatapathRun, hs,
      hinput t (by omega), hpulse t (by omega)]

/-- Public observation computed from the tagged circuit and the actual control
circuit. The first component is the ordinary public interface. -/
def taggedPublicSample (c : Configuration) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) : PublicOutput × List Nat :=
  let ctrl := controlRun c.span (addressPeriod c.span) newAcc
  let pulse := fun s => pulseSelect c.span (ctrl s)
  let word := taggedDataOut c.span c.width
    (fun s => quantize inputPoint c.binaryPoint (data s)) pulse t
  ({ addr := (ctrl t).address
     dout := word.value
     we := (ctrl t).we
     width := c.width
     binaryPoint := c.binaryPoint
     arithmetic := c.arithmetic }, word.events)

theorem taggedPublic_erasure (c : Configuration) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    (taggedPublicSample c inputPoint data newAcc t).1 =
      publicSample c inputPoint data newAcc t := by
  simp only [taggedPublicSample, publicSample, taggedDataOut_erasure]

/-- Public payloads, sidebands, metadata and executable contributor identities
jointly refine the independent public contract for every legal family member. -/
theorem taggedPublic_complete (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    (taggedPublicSample c inputPoint data newAcc t).1 =
        publicSpec c legal inputPoint data newAcc t ∧
    (taggedPublicSample c inputPoint data newAcc t).2 =
        outputEventHistory c.span (by have := legal.ring; omega)
          (controlPulseSpec c.span newAcc) t := by
  constructor
  · rw [taggedPublic_erasure]
    exact public_complete c legal inputPoint data newAcc t
  · have hp : (fun s => pulseSelect c.span
        (controlRun c.span (addressPeriod c.span) newAcc s)) =
        controlPulseSpec c.span newAcc := by
      funext s
      exact controlPulse_exact c.span (addressPeriod c.span) newAcc s
    simp only [taggedPublicSample]
    rw [taggedDataOut_events_exact c.span c.width legal.ring, hp]

theorem taggedPublic_ordered (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    (taggedPublicSample c inputPoint data newAcc t).2.Pairwise (· < ·) := by
  exact taggedDataOut_ordered c.span c.width legal.ring _ _ t

theorem taggedPublic_no_duplicates (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    (taggedPublicSample c inputPoint data newAcc t).2.Nodup := by
  exact taggedDataOut_no_duplicates c.span c.width legal.ring _ _ t

theorem taggedPublic_event_delivery (c : Configuration) (legal : Legal c) (inputPoint : Int)
    (data : Nat → Int) (newAcc : Nat → Bool) (t : Nat) :
    t ∈ (taggedPublicSample c inputPoint data newAcc (t + c.span + 1)).2 ∧
    ∀ s, s < t + c.span + 1 →
      t ∉ (taggedPublicSample c inputPoint data newAcc s).2 := by
  exact taggedDataOut_event_delivery c.span c.width legal.ring _ _ t

end Casper.AddrBramVacc
