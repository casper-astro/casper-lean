import CasperLean.Blocks.BusNegateFullStateComposition

/-!
Clock and simultaneous-branch semantics for the `complex_conj` family. The
source has one unconditional real Delay and one equally delayed Negate per
imaginary lane. There is no enable, reset, resync, valid, or backpressure port.

`none` denotes an absent modeled value. In the repository convention absence at
the observation clock suppresses that observation; registers still advance.
This is not a claim that physical hardware contains a valid signal. Startup
stores raw output zeros, even in floating mode: it does not negate zero before
initializing registers. Ghost origins identify contributing clocks independently
of payload equality and are erased when public output bits are observed.
-/
namespace CasperLean.ComplexConjFull

open Casper.BusNegateFull

/-- The combinational drawing result is loaded into simultaneous clocked stages.
An arithmetic error is a model diagnostic carrying its imaginary-lane index. -/
def runClock (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t : Nat) : Option (Event (Except Nat Nat)) :=
  eventPipe L (.ok 0) (fun s => (input s).map F) t

/-- Independent closed form. Select the exact contributing input clock before
applying the mathematical data specification. -/
def clockSpec (L : Nat) (G : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t : Nat) : Option (Event (Except Nat Nat)) :=
  presentGate (input t)
    (if L ≤ t then (input (t - L)).map (fun bits => ⟨some (t - L), G bits⟩)
     else some ⟨none, .ok 0⟩)

/-- Composition principle: proven combinational refinement lifts to every
history and every clock of the actual register recurrence. -/
theorem runClock_refines (L : Nat) (F G : Nat → Except Nat Nat)
    (hFG : ∀ bits, F bits = G bits) (input : Nat → Option Nat) (t : Nat) :
    runClock L F input t = clockSpec L G input t := by
  cases hnow : input t <;>
    simp [runClock, eventPipe_history, clockSpec, hnow, presentGate,
      Option.map_map, Function.comp_def, hFG]

/-- Exact closed form of the executable clock recurrence. -/
theorem runClock_history (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t : Nat) :
    runClock L F input t =
      presentGate (input t)
        (if L ≤ t then (input (t - L)).map (fun bits => ⟨some (t - L), F bits⟩)
         else some ⟨none, .ok 0⟩) :=
  runClock_refines L F F (fun _ => rfl) input t

/-- Presence at admission and observation is the only service condition. -/
theorem runClock_delivery (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (s bits current : Nat)
    (hs : input s = some bits) (hn : input (s + L) = some current) :
    runClock L F input (s + L) = some ⟨some s, F bits⟩ := by
  simpa [runClock] using eventPipe_delivery L (Except.ok 0 : Except Nat Nat)
    (fun t => (input t).map F) s (F bits) (F current)
    (by simp [hs]) (by simp [hn])

/-- Fill clocks produce the literal raw zero word, never an input event. -/
theorem runClock_startup (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t bits : Nat) (ht : t < L)
    (hx : input t = some bits) :
    runClock L F input t = some ⟨none, .ok 0⟩ := by
  simp [runClock_history, hx, Nat.not_le.mpr ht]

theorem runClock_zero_latency (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t bits : Nat) (hx : input t = some bits) :
    runClock 0 F input t = some ⟨some t, F bits⟩ := by
  simpa using runClock_delivery 0 F input t bits bits hx hx

/-- Any nonstartup observation comes from exactly the stated admission clock. -/
theorem runClock_origin (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t s : Nat) (value : Except Nat Nat)
    (h : runClock L F input t = some ⟨some s, value⟩) :
    t = s + L ∧ ∃ bits, input s = some bits ∧ F bits = value := by
  have ho := eventPipe_origin L (Except.ok 0 : Except Nat Nat)
    (fun t => (input t).map F) t s value h
  refine ⟨ho.1, ?_⟩
  have hh := ho.2
  cases hx : input s with
  | none => simp [hx] at hh
  | some bits =>
    exact ⟨bits, by simp, by simpa [hx] using hh⟩

/-- Equal payloads cannot hide a repeated contributing event. -/
theorem runClock_no_duplication (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t u s : Nat) (a b : Except Nat Nat)
    (ht : runClock L F input t = some ⟨some s, a⟩)
    (hu : runClock L F input u = some ⟨some s, b⟩) : t = u :=
  eventPipe_no_duplication L (Except.ok 0 : Except Nat Nat)
    (fun t => (input t).map F) t u s a b ht hu

theorem runClock_order (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t u s r : Nat) (a b : Except Nat Nat)
    (ht : runClock L F input t = some ⟨some s, a⟩)
    (hu : runClock L F input u = some ⟨some r, b⟩) :
    t < u ↔ s < r :=
  eventPipe_order L (Except.ok 0 : Except Nat Nat)
    (fun t => (input t).map F) t u s r a b ht hu

/-- Under continuous input presence, every clock's input event is delivered
exactly L clocks later. No output-side fairness assumption is supplied. -/
theorem runClock_all_delivered (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (h : ∀ t, ∃ bits, input t = some bits) (s : Nat) :
    ∃ bits, input s = some bits ∧
      runClock L F input (s + L) = some ⟨some s, F bits⟩ := by
  obtain ⟨bits, hb⟩ := h s
  obtain ⟨current, hc⟩ := h (s + L)
  exact ⟨bits, hb, runClock_delivery L F input s bits current hb hc⟩

/-- Earlier register observations do not depend on any future input. -/
theorem runClock_prefix (L : Nat) (F : Nat → Except Nat Nat)
    (x y : Nat → Option Nat) (T t : Nat) (ht : t ≤ T)
    (h : ∀ s ≤ T, x s = y s) :
    runClock L F x t = runClock L F y t := by
  exact eventPipe_prefix L (Except.ok 0 : Except Nat Nat)
    (fun s => (x s).map F) (fun s => (y s).map F) T t ht
    (by intro s hs; rw [h s hs])

/-- No future service can alter the already observed part of a finite trace. -/
def clockTrace (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (T : Nat) : List (Option (Event (Except Nat Nat))) :=
  (List.range (T + 1)).map (runClock L F input)

theorem clockTrace_length (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (T : Nat) : (clockTrace L F input T).length = T + 1 := by
  simp [clockTrace]

theorem clockTrace_refines (L : Nat) (F G : Nat → Except Nat Nat)
    (hFG : ∀ bits, F bits = G bits) (input : Nat → Option Nat) (T : Nat) :
    clockTrace L F input T = (List.range (T + 1)).map (clockSpec L G input) := by
  apply List.map_congr_left
  intro t _
  exact runClock_refines L F G hFG input t

theorem clockTrace_prefix (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (T U : Nat) (h : T ≤ U) :
    (clockTrace L F input U).take (T + 1) = clockTrace L F input T := by
  simp [clockTrace, ← List.map_take, List.take_range,
    Nat.min_eq_left (by omega : T + 1 ≤ U + 1)]

/-- Current absence suppresses observation while all internal stages still load. -/
theorem runClock_missing_current (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t : Nat) (h : input t = none) :
    runClock L F input t = none := by
  simp [runClock_history, h]

/-- An absent earlier sample appears as absence at its fixed scheduled time. -/
theorem runClock_missing_admission (L : Nat) (F : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t : Nat) (ht : L ≤ t)
    (h : input (t - L) = none) : runClock L F input t = none := by
  rw [runClock_history]
  simp only [ht, h, Option.map_none, ↓reduceIte]
  cases input t <;> rfl

/-- A missing sample does not change the clock assigned to later samples. -/
theorem runClock_missing_does_not_stall (F : Nat → Except Nat Nat) :
    runClock 1 F (fun t => if t = 1 then none else some t) 3 =
      some ⟨some 2, F 2⟩ := by
  simp [runClock_history]

theorem runClock_current_gate_witness (F : Nat → Except Nat Nat) :
    runClock 1 F (fun t => if t = 0 then some 9 else none) 1 = none := by
  simp [runClock_history]

/-- Identical data words retain distinct event identities at distinct clocks. -/
theorem runClock_equal_payload_origins (L : Nat) (F : Nat → Except Nat Nat)
    (a b bits : Nat) :
    runClock L F (fun _ => some bits) (a + L) = some ⟨some a, F bits⟩ ∧
    runClock L F (fun _ => some bits) (b + L) = some ⟨some b, F bits⟩ := by
  constructor <;> exact runClock_delivery L F (fun _ => some bits) _ bits bits rfl rfl

/-! ## Actual parallel real/imaginary register paths -/

/-- Before recombination, the source has a raw real bus and the result of all
imaginary Negates. The error index is only a diagnostic observer's annotation. -/
abbrev BranchValues := Nat × Except Nat Nat

/-- Independent physical branches are loaded simultaneously for the same latency. -/
def parallelClock (L : Nat) (realF : Nat → Nat) (imagF : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t : Nat) : Option (Event BranchValues) :=
  eventPipe L (0, .ok 0)
    (fun s => (input s).map (fun bits => (realF bits, imagF bits))) t

/-- Post-register concatenation and output permutation, represented by `join`. -/
def observeBranches (join : Nat → Nat → Nat) (values : BranchValues) : Except Nat Nat :=
  values.2.map (join values.1)

/-- The public clocked interpreter is the observation of the actual parallel
register composition. The sole extra premise is the concrete wiring fact that
joining raw zero buses produces raw zero; the parent proves it for its join. -/
theorem parallelClock_observed (L : Nat) (realF : Nat → Nat)
    (imagF : Nat → Except Nat Nat) (join : Nat → Nat → Nat)
    (hzero : join 0 0 = 0) (input : Nat → Option Nat) (t : Nat) :
    (parallelClock L realF imagF input t).map (eventMap (observeBranches join)) =
      runClock L (fun bits => (imagF bits).map (join (realF bits))) input t := by
  unfold parallelClock
  rw [eventPipe_map]
  simp [runClock, observeBranches, hzero, Except.map, Option.map_map, Function.comp_def]

/-- The real path of the paired register interpretation is exactly a raw Delay. -/
theorem parallelClock_real (L : Nat) (realF : Nat → Nat)
    (imagF : Nat → Except Nat Nat) (input : Nat → Option Nat) (t : Nat) :
    (parallelClock L realF imagF input t).map (eventMap Prod.fst) =
      eventPipe L 0 (fun s => (input s).map realF) t := by
  unfold parallelClock
  rw [eventPipe_map]
  simp [Option.map_map, Function.comp_def]

/-- The imaginary path is exactly the accepted bus-negate register interpretation. -/
theorem parallelClock_imag (L : Nat) (realF : Nat → Nat)
    (imagF : Nat → Except Nat Nat) (input : Nat → Option Nat) (t : Nat) :
    (parallelClock L realF imagF input t).map (eventMap Prod.snd) =
      eventPipe L (.ok 0) (fun s => (input s).map imagF) t := by
  unfold parallelClock
  rw [eventPipe_map]
  simp [Option.map_map, Function.comp_def]

/-- Both paths begin with output zeros for every arithmetic mode and width. -/
theorem parallel_register_initial (realF : Nat → Nat) (imagF : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (stage : Nat) :
    registers (some (0, .ok 0) : Option BranchValues)
      (fun s => (input s).map (fun bits => (realF bits, imagF bits))) 0 stage =
        some (0, .ok 0) := rfl

theorem parallel_register_load (realF : Nat → Nat) (imagF : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t : Nat) :
    registers (some (0, .ok 0) : Option BranchValues)
      (fun s => (input s).map (fun bits => (realF bits, imagF bits))) (t + 1) 0 =
        (input t).map (fun bits => (realF bits, imagF bits)) := rfl

theorem parallel_register_shift (realF : Nat → Nat) (imagF : Nat → Except Nat Nat)
    (input : Nat → Option Nat) (t stage : Nat) :
    registers (some (0, .ok 0) : Option BranchValues)
      (fun s => (input s).map (fun bits => (realF bits, imagF bits)))
        (t + 1) (stage + 1) =
    registers (some (0, .ok 0) : Option BranchValues)
      (fun s => (input s).map (fun bits => (realF bits, imagF bits))) t stage := rfl

/-- Projection commutes with every register stage: neither path observes a
neighbor's just-updated state. This proves simultaneous rather than in-place updates. -/
theorem parallel_register_real_projection (realF : Nat → Nat)
    (imagF : Nat → Except Nat Nat) (input : Nat → Option Nat) (t stage : Nat) :
    registers (some 0)
      (fun s => (input s).map realF) t stage =
      (registers (some (0, .ok 0) : Option BranchValues)
        (fun s => (input s).map (fun bits => (realF bits, imagF bits))) t stage).map
          Prod.fst := by
  simpa [Option.map_map, Function.comp_def] using
    registers_map (fun x : Option BranchValues => x.map Prod.fst)
      (some (0, .ok 0))
      (fun s => (input s).map (fun bits => (realF bits, imagF bits))) t stage

theorem parallel_register_imag_projection (realF : Nat → Nat)
    (imagF : Nat → Except Nat Nat) (input : Nat → Option Nat) (t stage : Nat) :
    registers (some (.ok 0) : Option (Except Nat Nat))
      (fun s => (input s).map imagF) t stage =
      (registers (some (0, .ok 0) : Option BranchValues)
        (fun s => (input s).map (fun bits => (realF bits, imagF bits))) t stage).map
          Prod.snd := by
  simpa [Option.map_map, Function.comp_def] using
    registers_map (fun x : Option BranchValues => x.map Prod.snd)
      (some (0, .ok 0))
      (fun s => (input s).map (fun bits => (realF bits, imagF bits))) t stage

end CasperLean.ComplexConjFull
