import Std

/-!
# `bus_addsub`: arbitrary clock and enabled-event histories

The machine below is an executable bank of `L` registers. `shift` updates every
register from its predecessor; a disabled clock leaves every register unchanged.
The contract independently filters the strictly earlier clock indices by enable,
reverses that list, and selects the appropriate contributing input event.

`fill` is an explicit data value, not an `Option` convention. Numeric callers use
zero words; identity callers use `none : Option Nat`. At latency zero the modeled
vendor operation is combinational and enable has no effect. No reset, resync, or
backpressure port exists in the source family.
-/

namespace Casper.BusAddsubFamily.History

abbrev Stream (α : Type u) := Nat → α
abbrev Registers (α : Type u) (latency : Nat) := Fin latency → α

/-- The source pipeline stages initialize to the supplied modeled fill value. -/
def initial (latency : Nat) (fill : α) : Registers α latency := fun _ => fill

/-- Simultaneous register update. Register zero receives the current input. -/
def shift {latency : Nat} (q : Registers α latency) (input : α) : Registers α latency :=
  fun i => if h : i.val = 0 then input else q ⟨i.val - 1, by omega⟩

/-- State immediately before clock `t`; clocks are zero based. -/
def state (latency : Nat) (fill : α) (enable : Stream Bool) (input : Stream α) :
    Nat → Registers α latency
  | 0 => initial latency fill
  | t + 1 => if enable t then shift (state latency fill enable input t) (input t)
             else state latency fill enable input t

/-- Executable enabled delay, including its combinational zero-delay case. -/
def enabled (latency : Nat) (fill : α) (enable : Stream Bool) (input : Stream α) : Stream α :=
  fun t => if h : latency = 0 then input t
           else state latency fill enable input t ⟨latency - 1, by omega⟩

/-- Executable ordinary clock delay. -/
def clock (latency : Nat) (fill : α) (input : Stream α) : Stream α :=
  enabled latency fill (fun _ => true) input

/-- Independent input-side event history, newest event first. -/
def eventTimes (enable : Stream Bool) (t : Nat) : List Nat :=
  ((List.range t).filter enable).reverse

/-- Independent enabled-delay contract. It never calls `state`, `shift`, or `enabled`. -/
def enabledSpec (latency : Nat) (fill : α) (enable : Stream Bool) (input : Stream α) : Stream α :=
  fun t => if latency = 0 then input t
           else ((eventTimes enable t).map input).getD (latency - 1) fill

/-- Independent ordinary delay contract. -/
def clockSpec (latency : Nat) (fill : α) (input : Stream α) : Stream α :=
  fun t => if latency ≤ t then input (t - latency) else fill

/-- Generic three-bank lemma library. The circuit instantiates the middle CE with true. -/
def run (pipelineLatency arithmeticLatency : Nat) (fill : α)
    (enable : Stream Bool) (input : Stream α) : Stream α :=
  clock pipelineLatency fill
    (enabled arithmeticLatency fill enable (clock pipelineLatency fill input))

/-- Independent contract of the three stages, with the same externally given fills. -/
def runSpec (pipelineLatency arithmeticLatency : Nat) (fill : α)
    (enable : Stream Bool) (input : Stream α) : Stream α :=
  clockSpec pipelineLatency fill
    (enabledSpec arithmeticLatency fill enable (clockSpec pipelineLatency fill input))

/-- A combinational child operates after the input registers and before enabled registers. -/
def compose (pipelineLatency arithmeticLatency : Nat) (inputFill : α) (outputFill : β)
    (op : α → β) (enable : Stream Bool) (input : Stream α) : Stream β :=
  clock pipelineLatency outputFill
    (enabled arithmeticLatency outputFill enable
      (fun t => op (clock pipelineLatency inputFill input t)))

/-- Independent contract for a combinational child between the two register classes. -/
def composeSpec (pipelineLatency arithmeticLatency : Nat) (inputFill : α) (outputFill : β)
    (op : α → β) (enable : Stream Bool) (input : Stream α) : Stream β :=
  clockSpec pipelineLatency outputFill
    (enabledSpec arithmeticLatency outputFill enable
      (fun t => op (clockSpec pipelineLatency inputFill input t)))

/-- Both sidebands take the total delay supplied by the circuit. -/
def misc (arithmeticLatency : Nat) (fill : α) (input : Stream α) : Stream α :=
  clock arithmeticLatency fill input

/-- This is an ordinary clock delay of enable, not an enabled delay of valid tokens. -/
def dvalid (arithmeticLatency : Nat) (enable : Stream Bool) : Stream Bool :=
  clock arithmeticLatency false enable

@[simp] theorem eventTimes_zero (enable : Stream Bool) : eventTimes enable 0 = [] := rfl

@[simp] theorem eventTimes_succ (enable : Stream Bool) (t : Nat) :
    eventTimes enable (t + 1) =
      if enable t then t :: eventTimes enable t else eventTimes enable t := by
  cases he : enable t <;>
    simp [eventTimes, List.range_succ, List.filter_append, List.reverse_append, he]

@[simp] theorem getD_cons_zero (a default : α) (xs : List α) :
    (a :: xs).getD 0 default = a := rfl

@[simp] theorem getD_cons_succ (a default : α) (xs : List α) (i : Nat) :
    (a :: xs).getD (i + 1) default = xs.getD i default := rfl

/-- Every represented register equals the corresponding independent prior-event sample. -/
theorem state_history (latency : Nat) (fill : α) (enable : Stream Bool)
    (input : Stream α) (t : Nat) (i : Fin latency) :
    state latency fill enable input t i =
      ((eventTimes enable t).map input).getD i.val fill := by
  induction t generalizing i with
  | zero => simp [state, initial]
  | succ t ih =>
    cases he : enable t with
    | false => simpa [state, he, eventTimes_succ] using ih i
    | true =>
      simp only [state, he, ↓reduceIte, eventTimes_succ, List.map_cons]
      unfold shift
      split
      · rename_i hz
        simp [hz]
      · rename_i hnz
        rw [ih]
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hnz
        simp [hj]

/-- Complete arbitrary-history enabled-register value contract. -/
theorem enabled_correct (latency : Nat) (fill : α) (enable : Stream Bool)
    (input : Stream α) (t : Nat) :
    enabled latency fill enable input t = enabledSpec latency fill enable input t := by
  unfold enabled enabledSpec
  split
  · rfl
  · exact state_history latency fill enable input t _

/-- Each ordinary register holds exactly the specified previous clock's input. -/
theorem state_clock (latency : Nat) (fill : α) (input : Stream α)
    (t : Nat) (i : Fin latency) :
    state latency fill (fun _ => true) input t i =
      if i.val < t then input (t - (i.val + 1)) else fill := by
  induction t generalizing i with
  | zero => simp [state, initial]
  | succ t ih =>
    simp only [state, ↓reduceIte, shift]
    split
    · rename_i hz
      simp [hz]
    · rename_i hnz
      rw [ih]
      have hpos : 0 < i.val := by omega
      have hcmp : i.val - 1 < t ↔ i.val < t + 1 := by omega
      simp only [hcmp]
      split
      · congr 1
        omega
      · rfl

/-- All latencies, including zero and the complete zero-filled startup interval. -/
theorem clock_correct (latency : Nat) (fill : α) (input : Stream α) (t : Nat) :
    clock latency fill input t = clockSpec latency fill input t := by
  unfold clock enabled clockSpec
  split
  · rename_i hz
    subst latency
    simp
  · rename_i hnz
    rw [state_clock]
    have hcmp : latency - 1 < t ↔ latency ≤ t := by omega
    have hadd : latency - 1 + 1 = latency := by omega
    simp [hcmp, hadd]

/-- Main three-stage contract for arbitrary unbounded input and enable histories. -/
theorem run_correct (pipelineLatency arithmeticLatency : Nat) (fill : α)
    (enable : Stream Bool) (input : Stream α) (t : Nat) :
    run pipelineLatency arithmeticLatency fill enable input t =
      runSpec pipelineLatency arithmeticLatency fill enable input t := by
  have hclock : clock pipelineLatency fill input = clockSpec pipelineLatency fill input := by
    funext k
    exact clock_correct _ _ _ _
  have hcore : enabled arithmeticLatency fill enable (clockSpec pipelineLatency fill input) =
      enabledSpec arithmeticLatency fill enable (clockSpec pipelineLatency fill input) := by
    funext k
    exact enabled_correct _ _ _ _ _
  simp only [run, runSpec, hclock, hcore, clock_correct]

/-- Arithmetic composition needs no assumed child correctness or output equality. -/
theorem compose_correct (pipelineLatency arithmeticLatency : Nat) (inputFill : α)
    (outputFill : β) (op : α → β) (enable : Stream Bool) (input : Stream α) (t : Nat) :
    compose pipelineLatency arithmeticLatency inputFill outputFill op enable input t =
      composeSpec pipelineLatency arithmeticLatency inputFill outputFill op enable input t := by
  have hclock : clock pipelineLatency inputFill input =
      clockSpec pipelineLatency inputFill input := by
    funext k
    exact clock_correct _ _ _ _
  have hcore : enabled arithmeticLatency outputFill enable
      (fun k => op (clockSpec pipelineLatency inputFill input k)) =
      enabledSpec arithmeticLatency outputFill enable
        (fun k => op (clockSpec pipelineLatency inputFill input k)) := by
    funext k
    exact enabled_correct _ _ _ _ _
  unfold compose composeSpec
  rw [hclock, hcore, clock_correct]

/-- Disabled clocks hold every register, independently of the current input. -/
theorem state_stall (latency : Nat) (fill : α) (enable : Stream Bool)
    (input : Stream α) (t : Nat) (h : enable t = false) :
    state latency fill enable input (t + 1) = state latency fill enable input t := by
  simp [state, h]

/-- Positive-latency outputs hold through a disabled update. -/
theorem enabled_stall (latency : Nat) (fill : α) (enable : Stream Bool)
    (input : Stream α) (t : Nat) (hl : 0 < latency) (he : enable t = false) :
    enabled latency fill enable input (t + 1) = enabled latency fill enable input t := by
  have hn : latency ≠ 0 := by omega
  simp [enabled, hn, state_stall latency fill enable input t he]

/-- At zero latency CE has no represented register to stall. -/
theorem enabled_zero (fill : α) (enable : Stream Bool) (input : Stream α) (t : Nat) :
    enabled 0 fill enable input t = input t := by simp [enabled]

/-- All positive-latency data registers start at the explicit fill value. -/
theorem enabled_startup (latency : Nat) (fill : α) (enable : Stream Bool)
    (input : Stream α) (hl : 0 < latency) :
    enabled latency fill enable input 0 = fill := by
  have hn : latency ≠ 0 := by omega
  simp [enabled, hn, state, initial]

/-- An index occurs in the contract precisely when that earlier input clock was enabled. -/
theorem eventTimes_member (enable : Stream Bool) (s t : Nat) :
    s ∈ eventTimes enable t ↔ s < t ∧ enable s = true := by
  simp [eventTimes]

/-- Equal payloads cannot conceal duplicate input identities in the event history. -/
theorem eventTimes_unique (enable : Stream Bool) (t : Nat) :
    (eventTimes enable t).Nodup := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [eventTimes_succ]
    split
    · change List.Pairwise (fun a b => a ≠ b) (t :: eventTimes enable t)
      simp only [List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro s hs
      have hst := ((eventTimes_member enable s t).mp hs).1
      omega
    · exact ih

/-- The independent history is strictly newest-first, for every enable pattern. -/
theorem eventTimes_ordered (enable : Stream Bool) (t : Nat) :
    (eventTimes enable t).Pairwise (fun newer older => older < newer) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [eventTimes_succ]
    split
    · simp only [List.pairwise_cons]
      exact ⟨fun s hs => ((eventTimes_member enable s t).mp hs).1, ih⟩
    · exact ih

/-- Optional identity labels retain the precise contributing event. -/
theorem getD_map_some (xs : List α) (i : Nat) :
    (xs.map some).getD i none = xs[i]? := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa using ih i

/-- Exact arbitrary-history event identity, separately from numeric startup fill. -/
theorem enabled_identity (latency : Nat) (enable : Stream Bool) (t : Nat) :
    enabled latency (none : Option Nat) enable (fun s => some s) t =
      if latency = 0 then some t else (eventTimes enable t)[latency - 1]? := by
  rw [enabled_correct]
  unfold enabledSpec
  split
  · rfl
  · exact getD_map_some _ _

/-- A projection of the payload commutes with the independent history lookup. -/
theorem getD_map (f : α → β) (xs : List α) (i : Nat) (fill : α) :
    (xs.map f).getD i (f fill) = f (xs.getD i fill) := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp

/-- Values, tags, and lane identifiers all follow the same enabled register evolution. -/
theorem enabled_map (latency : Nat) (fill : α) (f : α → β)
    (enable : Stream Bool) (input : Stream α) (t : Nat) :
    enabled latency (f fill) enable (fun s => f (input s)) t =
      f (enabled latency fill enable input t) := by
  rw [enabled_correct, enabled_correct]
  unfold enabledSpec
  split
  · rfl
  · simpa only [List.map_map, Function.comp_def] using
      getD_map f ((eventTimes enable t).map input) (latency - 1) fill

/-- Reading the element after a known prefix is independent of its contents. -/
theorem getD_append_length (front : List α) (a default : α) (suffix : List α) :
    (front ++ a :: suffix).getD front.length default = a := by
  induction front with
  | nil => rfl
  | cons b bs ih => simp

/-- Input-side service condition: precisely `L-1` newer events precede event `s`.
It mentions only the enable history, and never the machine or its outputs. -/
def Service (enable : Stream Bool) (s latency t : Nat) : Prop :=
  ∃ newer older : List Nat,
    eventTimes enable t = newer ++ s :: older ∧ newer.length + 1 = latency

/-- Every input event is delivered after its required number of enabled services,
including arbitrary inserted stalls. No payload distinctness assumption is needed. -/
theorem service_delivery (latency : Nat) (fill : α) (enable : Stream Bool)
    (input : Stream α) (s t : Nat) (h : Service enable s latency t) :
    enabled latency fill enable input t = input s := by
  obtain ⟨newer, older, hh, hl⟩ := h
  have hn : latency ≠ 0 := by omega
  rw [enabled_correct]
  simp only [enabledSpec, hn, ↓reduceIte, hh, List.map_append, List.map_cons]
  have hi : latency - 1 = (newer.map input).length := by simp; omega
  rw [hi]
  exact getD_append_length _ _ _ _

/-- Progress is conditional solely on eventual sufficient input-side service. -/
theorem eventual_delivery (latency : Nat) (fill : α) (enable : Stream Bool)
    (input : Stream α) (s : Nat) (h : ∃ t, Service enable s latency t) :
    ∃ t, enabled latency fill enable input t = input s := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, service_delivery _ _ _ _ _ _ ht⟩

/-- The service premise selects an actual admitted earlier input, not an invented event. -/
theorem service_admitted (enable : Stream Bool) (s latency t : Nat)
    (h : Service enable s latency t) : s < t ∧ enable s = true := by
  obtain ⟨newer, older, hh, _⟩ := h
  apply (eventTimes_member enable s t).mp
  rw [hh]
  simp

/-- A whole finite prefix of state is independent of every later input/control choice. -/
theorem state_prefix (latency : Nat) (fill : α) (enable₁ enable₂ : Stream Bool)
    (input₁ input₂ : Stream α) (t : Nat)
    (he : ∀ s, s < t → enable₁ s = enable₂ s)
    (hi : ∀ s, s < t → input₁ s = input₂ s) :
    state latency fill enable₁ input₁ t = state latency fill enable₂ input₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht := ih (fun s hs => he s (by omega)) (fun s hs => hi s (by omega))
    simp [state, he t (by omega), hi t (by omega), ht]

/-- Current zero-latency values and delayed positive-latency values are both causal. -/
theorem enabled_prefix (latency : Nat) (fill : α) (enable₁ enable₂ : Stream Bool)
    (input₁ input₂ : Stream α) (t : Nat)
    (he : ∀ s, s ≤ t → enable₁ s = enable₂ s)
    (hi : ∀ s, s ≤ t → input₁ s = input₂ s) :
    enabled latency fill enable₁ input₁ t = enabled latency fill enable₂ input₂ t := by
  unfold enabled
  split
  · exact hi t (by omega)
  · rw [state_prefix latency fill enable₁ enable₂ input₁ input₂ t
          (fun s hs => he s (by omega)) (fun s hs => hi s (by omega))]

/-- Any property shared by the initialization and all input samples holds in
all registers throughout every arbitrary enable history. -/
theorem state_preserves (Q : α → Prop) (latency : Nat) (fill : α)
    (enable : Stream Bool) (input : Stream α) (hfill : Q fill)
    (hin : ∀ t, Q (input t)) (t : Nat) (i : Fin latency) :
    Q (state latency fill enable input t i) := by
  induction t generalizing i with
  | zero => simpa [state, initial] using hfill
  | succ t ih =>
    cases he : enable t with
    | false => simpa [state, he] using ih i
    | true =>
      simp only [state, he, ↓reduceIte, shift]
      split
      · exact hin t
      · exact ih _

/-- Arbitrary payload invariants propagate through enabled storage and latency zero. -/
theorem enabled_preserves (Q : α → Prop) (latency : Nat) (fill : α)
    (enable : Stream Bool) (input : Stream α) (hfill : Q fill)
    (hin : ∀ t, Q (input t)) (t : Nat) :
    Q (enabled latency fill enable input t) := by
  unfold enabled
  split
  · exact hin t
  · exact state_preserves Q latency fill enable input hfill hin t _

/-- The same invariant holds through every ordinary pipeline stage. -/
theorem clock_preserves (Q : α → Prop) (latency : Nat) (fill : α)
    (input : Stream α) (hfill : Q fill) (hin : ∀ t, Q (input t)) (t : Nat) :
    Q (clock latency fill input t) := by
  exact enabled_preserves Q latency fill (fun _ => true) input hfill hin t

/-- A child which establishes a result property for all inputs preserves that
property through both downstream register classes, including all startup clocks. -/
theorem compose_preserves (Q : β → Prop) (pipelineLatency arithmeticLatency : Nat)
    (inputFill : α) (outputFill : β) (op : α → β) (enable : Stream Bool)
    (input : Stream α) (hfill : Q outputFill) (hop : ∀ a, Q (op a)) (t : Nat) :
    Q (compose pipelineLatency arithmeticLatency inputFill outputFill op enable input t) := by
  exact clock_preserves Q pipelineLatency outputFill _ hfill
    (fun k => enabled_preserves Q arithmeticLatency outputFill enable _ hfill
      (fun j => hop (clock pipelineLatency inputFill input j)) k) t

/-- The corresponding composition rule also supports nontrivial input domains. -/
theorem compose_preserves_input (Qin : α → Prop) (Qout : β → Prop)
    (pipelineLatency arithmeticLatency : Nat) (inputFill : α) (outputFill : β)
    (op : α → β) (enable : Stream Bool) (input : Stream α)
    (hifill : Qin inputFill) (hofill : Qout outputFill)
    (hin : ∀ t, Qin (input t)) (hop : ∀ a, Qin a → Qout (op a)) (t : Nat) :
    Qout (compose pipelineLatency arithmeticLatency inputFill outputFill op enable input t) := by
  exact clock_preserves Qout pipelineLatency outputFill _ hofill
    (fun k => enabled_preserves Qout arithmeticLatency outputFill enable _ hofill
      (fun j => hop _ (clock_preserves Qin pipelineLatency inputFill input hifill hin j)) k) t

/-- Every combinational child result is delivered after `L+2*P` clocks under
always-enabled service. Startup fills may be unrelated; no fill-preservation
hypothesis is needed at the specified productive observation time. -/
theorem compose_always_enabled_delivery (pipelineLatency arithmeticLatency : Nat)
    (inputFill : α) (outputFill : β) (op : α → β) (input : Stream α) (s : Nat) :
    compose pipelineLatency arithmeticLatency inputFill outputFill op (fun _ => true) input
      (s + (arithmeticLatency + 2 * pipelineLatency)) = op (input s) := by
  change clock pipelineLatency outputFill
    (clock arithmeticLatency outputFill (fun t => op (clock pipelineLatency inputFill input t)))
      (s + (arithmeticLatency + 2 * pipelineLatency)) = _
  have h₁ : pipelineLatency ≤ s + (arithmeticLatency + 2 * pipelineLatency) := by omega
  have h₂ : arithmeticLatency ≤ s + (arithmeticLatency + 2 * pipelineLatency) - pipelineLatency := by omega
  have h₃ : pipelineLatency ≤
      s + (arithmeticLatency + 2 * pipelineLatency) - pipelineLatency - arithmeticLatency := by omega
  have hsub : s + (arithmeticLatency + 2 * pipelineLatency) - pipelineLatency -
      arithmeticLatency - pipelineLatency = s := by omega
  rw [clock_correct]
  simp only [clockSpec, h₁, ↓reduceIte]
  rw [clock_correct]
  simp only [clockSpec, h₂, ↓reduceIte]
  rw [clock_correct]
  simp only [clockSpec, h₃, ↓reduceIte, hsub]

/-- Composing ordinary delays gives the sum of clock latencies, with one fill value. -/
theorem clockSpec_add (a b : Nat) (fill : α) (input : Stream α) (t : Nat) :
    clockSpec a fill (clockSpec b fill input) t = clockSpec (a + b) fill input t := by
  unfold clockSpec
  by_cases ha : a ≤ t
  · simp only [ha, ↓reduceIte]
    by_cases hb : b ≤ t - a
    · have hab : a + b ≤ t := by omega
      have heq : t - a - b = t - (a + b) := by omega
      simp [hb, hab, heq]
    · have hab : ¬ a + b ≤ t := by omega
      simp [hb, hab]
  · have hab : ¬ a + b ≤ t := by omega
    simp [ha, hab]

/-- A productive parameterized witness for every `P,L`: always-enabled input.
The exact data latency is `2*P+L`, including all zero/one boundary choices. -/
theorem run_always_enabled (pipelineLatency arithmeticLatency : Nat) (fill : α)
    (input : Stream α) (t : Nat) :
    run pipelineLatency arithmeticLatency fill (fun _ => true) input t =
      clockSpec (2 * pipelineLatency + arithmeticLatency) fill input t := by
  change clock pipelineLatency fill
    (clock arithmeticLatency fill (clock pipelineLatency fill input)) t = _
  have hinner : clock pipelineLatency fill input = clockSpec pipelineLatency fill input := by
    funext k
    exact clock_correct _ _ _ _
  have hmiddle : clock arithmeticLatency fill (clockSpec pipelineLatency fill input) =
      clockSpec arithmeticLatency fill (clockSpec pipelineLatency fill input) := by
    funext k
    exact clock_correct _ _ _ _
  rw [hinner, hmiddle, clock_correct, clockSpec_add, clockSpec_add]
  congr 1
  omega

/-- Every clock event eventually appears under the explicit always-enabled service history. -/
theorem run_productive (pipelineLatency arithmeticLatency : Nat) (fill : α)
    (input : Stream α) (s : Nat) :
    run pipelineLatency arithmeticLatency fill (fun _ => true) input
      (s + (2 * pipelineLatency + arithmeticLatency)) = input s := by
  rw [run_always_enabled]
  simp [clockSpec]

/-- Ghost input identities prove exact contributing clocks independently of payload equality. -/
theorem run_identity (pipelineLatency arithmeticLatency s : Nat) :
    run pipelineLatency arithmeticLatency (none : Option Nat) (fun _ => true)
      (fun t => some t) (s + (2 * pipelineLatency + arithmeticLatency)) = some s := by
  exact run_productive _ _ _ _ _

/-- Distinct source clocks remain ordered and distinct after the constant-latency map. -/
theorem run_identity_order (pipelineLatency arithmeticLatency s₁ s₂ : Nat) (h : s₁ < s₂) :
    s₁ + (2 * pipelineLatency + arithmeticLatency) <
      s₂ + (2 * pipelineLatency + arithmeticLatency) := by omega

/-- The final output pipeline delays the enabled-stage observation by `P` clocks. -/
theorem run_output_stage (pipelineLatency arithmeticLatency : Nat) (fill : α)
    (enable : Stream Bool) (input : Stream α) (t : Nat) :
    run pipelineLatency arithmeticLatency fill enable input t =
      if pipelineLatency ≤ t then
        enabled arithmeticLatency fill enable (clock pipelineLatency fill input)
          (t - pipelineLatency)
      else fill := by
  exact clock_correct _ _ _ _

/-- Ordinary delay of the misc word. -/
theorem misc_correct (arithmeticLatency : Nat) (fill : α) (input : Stream α) (t : Nat) :
    misc arithmeticLatency fill input t = clockSpec arithmeticLatency fill input t := by
  exact clock_correct _ _ _ _

/-- Source dvalid contract on every enable history. -/
theorem dvalid_correct (arithmeticLatency : Nat) (enable : Stream Bool) (t : Nat) :
    dvalid arithmeticLatency enable t =
      if arithmeticLatency ≤ t then enable (t - arithmeticLatency) else false := by
  exact clock_correct _ _ _ _

/-- hold_input selects the live operand or the pre-clock enabled register. -/
def hold (fill : α) (en : Stream Bool) (x : Stream α) : Stream α :=
  fun t => if en t then x t else enabled 1 fill en x t

def holdSpec (fill : α) (en : Stream Bool) (x : Stream α) : Stream α :=
  fun t => ((eventTimes en (t+1)).map x).getD 0 fill

theorem hold_correct (fill : α) (en : Stream Bool) (x : Stream α) (t : Nat) :
    hold fill en x t = holdSpec fill en x t := by
  cases h : en t <;> simp [hold, holdSpec, eventTimes_succ, h, enabled_correct, enabledSpec]

theorem bubble_repeats (fill : α) (en : Stream Bool) (x : Stream α) (t : Nat)
    (h : en (t+1) = false) : hold fill en x (t+1) = hold fill en x t := by
  rw [hold_correct, hold_correct]
  unfold holdSpec
  rw [eventTimes_succ en (t+1), ite_eq_right (by simp [h])]

theorem hold_origin (fill : α) (en : Stream Bool) (x : Stream α) (t s : Nat)
    (ho : hold none en some t = some s) : hold fill en x t = x s := by
  rw [hold_correct, holdSpec, getD_map_some] at ho
  rw [hold_correct, holdSpec]
  cases h : eventTimes en (t+1) with
  | nil => rw [h] at ho; contradiction
  | cons k ks =>
    rw [h] at ho; simp at ho
    subst k
    rfl

end Casper.BusAddsubFamily.History
