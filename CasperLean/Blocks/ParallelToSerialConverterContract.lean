import CasperLean.Blocks.ParallelToSerialConverter

/-! Complete value, identity, control and timing contract for the represented
register-chain interpreter. The independent public specification is `stageSpec`:
scan the control history backwards to the newest load, count intervening shifts,
and identify the exact original lane. No correctness hypothesis on a child is used.
-/

namespace Casper.ParallelToSerial

theorem child_load {α : Type u} (shift : Bool) (old previous loaded : α) :
    childStep true shift old previous loaded = loaded := by
  simp [childStep, register, mux]

theorem child_shift {α : Type u} (old previous loaded : α) :
    childStep false true old previous loaded = previous := by
  simp [childStep, register, mux]

theorem child_hold {α : Type u} (old previous loaded : α) :
    childStep false false old previous loaded = old := by
  simp [childStep, register]

theorem stageSpec_initial {n : Nat} {α : Type u} (zero : α)
    (loaded : Nat → Cells n α) (i : Fin n) : stageSpec zero loaded [] i = zero := rfl

theorem stageSpec_load {n : Nat} {α : Type u} (zero : α)
    (loaded : Nat → Cells n α) (clock : Nat) (history : List Event) (i : Fin n) :
    stageSpec zero loaded (.load clock :: history) i = loaded clock i := by
  simp [stageSpec, latest]

theorem stageSpec_shift {n : Nat} {α : Type u} (zero : α)
    (loaded : Nat → Cells n α) (history : List Event) (i : Fin n) :
    stageSpec zero loaded (.shift :: history) i =
      previous zero (stageSpec zero loaded history) i := by
  cases hf : latest history with
  | none => simp [stageSpec, latest, hf, previous]
  | some f =>
    by_cases hi : i.val = 0
    · simp [stageSpec, latest, hf, previous, hi]
    · by_cases hs : f.shifts + 1 ≤ i.val
      · have hs' : f.shifts ≤ i.val - 1 := by omega
        have heq : i.val - (f.shifts + 1) = i.val - 1 - f.shifts := by omega
        simp [stageSpec, latest, hf, previous, hi, hs, hs', heq]
      · have hs' : ¬f.shifts ≤ i.val - 1 := by omega
        simp [stageSpec, latest, hf, previous, hi, hs, hs']

/-- Generic child-composition proof for every register bank and arbitrary control
history. It discharges the whole chain, not an assumed child correctness premise. -/
theorem chainRun_contract {n : Nat} {α : Type u} (zero : α)
    (loaded : Nat → Cells n α) (controls : Nat → Bool × Bool) (t : Nat) :
    chainRun zero loaded controls t =
      stageSpec zero loaded (events controls t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    cases hl : (controls t).1 <;> cases hs : (controls t).2 <;>
      simp [chainRun, chainStep, childStep, register, mux, events, hl, hs, ih,
        stageSpec_load, stageSpec_shift]

/-- Main physical contract: every register, every clock, every bit-vector input,
and every simultaneous load/shift/idle history. -/
theorem run_contract (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) :
    run o inputs t = wordSpec o inputs t :=
  chainRun_contract _ _ _ _

/-- Main event-identity contract. Tags survive the executable chain independently
of whether payload words happen to be equal. -/
theorem trackedRun_contract (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) :
    trackedRun o inputs t = trackedSpec o inputs t :=
  chainRun_contract _ _ _ _

/-- Instrumentation does not change physical word semantics. -/
theorem trackedRun_erases (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) (i : Fin n) :
    (trackedRun o inputs t i).bits = run o inputs t i := by
  rw [trackedRun_contract, run_contract]
  unfold trackedSpec wordSpec stageSpec
  cases hf : latest (events (fun k => ((inputs k).ld, (inputs k).shift)) t) with
  | none => rfl
  | some f =>
    by_cases h : f.shifts ≤ i.val <;> simp [h, trackedZero]

theorem run_initial (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (i : Fin n) :
    run o inputs 0 i = 0 := rfl

theorem run_successor (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) :
    run o inputs (t + 1) = step o (run o inputs t) (inputs t) := rfl

theorem run_load (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat)
    (h : (inputs t).ld = true) (i : Fin n) :
    run o inputs (t + 1) i = slice (inputs t).pin (stageLane o n i.val) := by
  simp [run, chainRun, chainStep, h, child_load]

theorem run_shift (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat)
    (hl : (inputs t).ld = false) (hs : (inputs t).shift = true) (i : Fin n) :
    run o inputs (t + 1) i = previous (0 : BitVec w) (run o inputs t) i := by
  simp [run, chainRun, chainStep, hl, hs, child_shift]

theorem run_hold (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat)
    (hl : (inputs t).ld = false) (hs : (inputs t).shift = false) :
    run o inputs (t + 1) = run o inputs t := by
  funext i
  simp [run, chainRun, chainStep, hl, hs, child_hold]

theorem output_contract (o : ChunkOrder) {n w : Nat} (hn : 0 < n) (inputs : Nat → Input n w) (t : Nat) :
    output o inputs t = some (wordSpec o inputs t ⟨n - 1, by omega⟩) := by
  simp [output, hn, run_contract]

theorem output_empty (o : ChunkOrder) {w : Nat} (inputs : Nat → Input 0 w) (t : Nat) :
    output o inputs t = none := by simp [output]

theorem output_present (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) :
    (∃ value, output o inputs t = some value) ↔ 0 < n := by
  by_cases hn : 0 < n <;> simp [output, hn]

theorem output_startup (o : ChunkOrder) {n w : Nat} (hn : 0 < n) (inputs : Nat → Input n w) :
    output o inputs 0 = some 0 := by simp [output, hn, run_initial]

theorem output_load (o : ChunkOrder) {n w : Nat} (hn : 0 < n) (inputs : Nat → Input n w) (t : Nat)
    (h : (inputs t).ld = true) :
    output o inputs (t + 1) = some (slice (inputs t).pin (serialLane o n 0)) := by
  simp [output, hn, run_load o inputs t h, show stageLane o n (n - 1) = serialLane o n 0 from order_routing o hn]

theorem output_hold (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat)
    (hl : (inputs t).ld = false) (hs : (inputs t).shift = false) :
    output o inputs (t + 1) = output o inputs t := by
  simp [output, run_hold o inputs t hl hs]

theorem slice_exact {n w : Nat} (pin : BitVec (n * w)) (lane : Nat) :
    (slice pin lane).toNat = (pin.toNat / 2 ^ (lane * w)) % 2 ^ w := by
  simp [slice, BitVec.toNat_ofNat]

theorem word_width_bound (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) (i : Fin n) :
    (run o inputs t i).toNat < 2 ^ w := BitVec.isLt _

theorem latest_shift_prefix (clock count : Nat) (older : List Event) :
    latest (List.replicate count Event.shift ++ Event.load clock :: older) =
      some ⟨clock, count⟩ := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, latest, ih]

/-- Latest-load scan characterized by a concrete unique leading shift prefix.
Events older than the newest load do not affect the contract. -/
theorem latest_decomposition (history : List Event) (frame : Frame) :
    latest history = some frame ↔
      ∃ older, history = List.replicate frame.shifts Event.shift ++
        Event.load frame.clock :: older := by
  constructor
  · intro h
    induction history generalizing frame with
    | nil => simp [latest] at h
    | cons event rest ih =>
      cases event with
      | load clock =>
        have he : (⟨clock, 0⟩ : Frame) = frame := by simpa [latest] using h
        subst frame
        exact ⟨rest, rfl⟩
      | shift =>
        cases hf : latest rest with
        | none => simp [latest, hf] at h
        | some f =>
          have he : (⟨f.clock, f.shifts + 1⟩ : Frame) = frame := by
            simpa [latest, hf] using h
          subst frame
          obtain ⟨older, ho⟩ := ih f hf
          exact ⟨older, by simp [List.replicate_succ, ho]⟩
  · rintro ⟨older, rfl⟩
    exact latest_shift_prefix _ _ _

/-- The backwards scan identifies a real earlier load edge, never a fabricated
clock or a current/future event. -/
theorem latest_sound (controls : Nat → Bool × Bool) (t : Nat) (frame : Frame)
    (h : latest (events controls t) = some frame) :
    frame.clock < t ∧ (controls frame.clock).1 = true := by
  induction t generalizing frame with
  | zero => simp [events, latest] at h
  | succ t ih =>
    cases hl : (controls t).1 with
    | true =>
      have he : (⟨t, 0⟩ : Frame) = frame := by
        simpa [events, hl, latest] using h
      subst frame
      exact ⟨Nat.lt_succ_self t, hl⟩
    | false =>
      cases hs : (controls t).2 with
      | false =>
        have hp : latest (events controls t) = some frame := by
          simpa [events, hl, hs] using h
        obtain ⟨hb, hp⟩ := ih frame hp
        exact ⟨by omega, hp⟩
      | true =>
        cases hf : latest (events controls t) with
        | none => simp [events, hl, hs, latest, hf] at h
        | some f =>
          have he : (⟨f.clock, f.shifts + 1⟩ : Frame) = frame := by
            simpa [events, hl, hs, latest, hf] using h
          subst frame
          obtain ⟨hb, hp⟩ := ih f hf
          exact ⟨Nat.lt_trans hb (Nat.lt_succ_self t), hp⟩

theorem latest_no_load {n w : Nat} (inputs : Nat → Input n w) (t : Nat)
    (h : NoLoad inputs 0 t) :
    latest (events (fun k => ((inputs k).ld, (inputs k).shift)) t) = none := by
  cases hf : latest (events (fun k => ((inputs k).ld, (inputs k).shift)) t) with
  | none => rfl
  | some frame =>
    obtain ⟨hb, hl⟩ := latest_sound _ t frame hf
    have hn := h frame.clock hb
    simp at hn
    simp [hn] at hl

/-- Arbitrary shifts and stalls before the first load preserve zero filler,
without pretending that the physical output has a validity port. -/
theorem startup_no_load (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat)
    (h : NoLoad inputs 0 t) (i : Fin n) :
    trackedRun o inputs t i = trackedZero w := by
  rw [trackedRun_contract]
  simp [trackedSpec, stageSpec, latest_no_load inputs t h]

/-- Every extant tag refers to a real earlier load and a valid source lane. -/
theorem origin_sound (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) (i : Fin n)
    (origin : Origin) (h : (trackedRun o inputs t i).origin = some origin) :
    origin.clock < t ∧ (inputs origin.clock).ld = true ∧ origin.lane < n := by
  rw [trackedRun_contract] at h
  unfold trackedSpec stageSpec at h
  cases hf : latest (events (fun k => ((inputs k).ld, (inputs k).shift)) t) with
  | none => simp [hf, trackedZero] at h
  | some frame =>
    by_cases hs : frame.shifts ≤ i.val
    · have he : (⟨frame.clock, stageLane o n (i.val - frame.shifts)⟩ : Origin) = origin := by
        simpa [hf, hs] using h
      subst origin
      obtain ⟨hb, hl⟩ := latest_sound _ t frame hf
      exact ⟨hb, hl, stageLane_lt o (show i.val - frame.shifts < n from by omega)⟩
    · simp [hf, hs, trackedZero] at h

theorem shiftCount_zero {n w : Nat} (inputs : Nat → Input n w) (start : Nat) :
    shiftCount inputs start 0 = 0 := rfl

theorem shiftCount_succ {n w : Nat} (inputs : Nat → Input n w) (start length : Nat) :
    shiftCount inputs start (length + 1) = shiftCount inputs start length +
      (if (inputs (start + length)).shift then 1 else 0) := by
  simp only [shiftCount, List.range_succ, List.filter_append, List.length_append]
  by_cases h : (inputs (start + length)).shift = true <;>
    simp [h]

theorem latest_after_load {n w : Nat} (inputs : Nat → Input n w) (clock elapsed : Nat)
    (hl : (inputs clock).ld = true) (hn : NoLoad inputs (clock + 1) elapsed) :
    latest (events (fun k => ((inputs k).ld, (inputs k).shift)) (clock + 1 + elapsed)) =
      some ⟨clock, shiftCount inputs (clock + 1) elapsed⟩ := by
  induction elapsed with
  | zero => simp [events, hl, latest, shiftCount]
  | succ elapsed ih =>
    have hp : NoLoad inputs (clock + 1) elapsed :=
      fun j hj => hn j (by omega)
    have hc := hn elapsed (by omega)
    have he : clock + 1 + (elapsed + 1) = (clock + 1 + elapsed) + 1 := by omega
    rw [he]
    simp only [events, hc, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : (inputs (clock + 1 + elapsed)).shift = true <;>
      simp [hs, latest, ih hp, shiftCount_succ]

/-- All state and exact event identities after any load, through any mixture of
stalls and shifts, until the next load. There is no bound on elapsed clocks. -/
theorem tracked_after_load (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (clock elapsed : Nat)
    (hl : (inputs clock).ld = true) (hn : NoLoad inputs (clock + 1) elapsed) (i : Fin n) :
    trackedRun o inputs (clock + 1 + elapsed) i =
      if shiftCount inputs (clock + 1) elapsed ≤ i.val then
        ⟨slice (inputs clock).pin (stageLane o n (i.val - shiftCount inputs (clock + 1) elapsed)),
          some ⟨clock, stageLane o n (i.val - shiftCount inputs (clock + 1) elapsed)⟩⟩
      else trackedZero w := by
  rw [trackedRun_contract]
  simp [trackedSpec, stageSpec, latest_after_load inputs clock elapsed hl hn]

/-- Exact public delivery at the j-th shift count after a load. It proves both
payload and event identity, including j=0 at the first post-load clock. -/
theorem delivery (o : ChunkOrder) {n w : Nat} (hn : 0 < n) (inputs : Nat → Input n w)
    (clock elapsed j : Nat) (hl : (inputs clock).ld = true)
    (hno : NoLoad inputs (clock + 1) elapsed)
    (hs : shiftCount inputs (clock + 1) elapsed = j) (hj : j < n) :
    trackedOutput o inputs (clock + 1 + elapsed) =
      some ⟨slice (inputs clock).pin (serialLane o n j), some ⟨clock, serialLane o n j⟩⟩ := by
  have hle : j ≤ n - 1 := by omega
  simp [trackedOutput, hn, tracked_after_load o inputs clock elapsed hl hno, hs, hle, order_routing o hj]

/-- Once n shift events have occurred after a load, every register is filler;
all later stalls keep filler and all later shifts shift filler, until reload. -/
theorem drained (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (clock elapsed : Nat)
    (hl : (inputs clock).ld = true) (hno : NoLoad inputs (clock + 1) elapsed)
    (hs : n ≤ shiftCount inputs (clock + 1) elapsed) (i : Fin n) :
    trackedRun o inputs (clock + 1 + elapsed) i = trackedZero w := by
  have hle : ¬shiftCount inputs (clock + 1) elapsed ≤ i.val := by omega
  simp [tracked_after_load o inputs clock elapsed hl hno, hle]

/-- Reload cancels every old tag immediately, regardless of simultaneous shift. -/
theorem reload_cancels (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (clock : Nat)
    (hl : (inputs clock).ld = true) (i : Fin n) :
    (trackedRun o inputs (clock + 1) i).origin = some ⟨clock, stageLane o n i.val⟩ := by
  simp [trackedRun, chainRun, chainStep, hl, child_load]

theorem same_prefix_run (o : ChunkOrder) {n w : Nat} (a b : Nat → Input n w) (t : Nat)
    (h : SamePrefix a b t) : run o a t = run o b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : SamePrefix a b t := fun k hk => h k (by omega)
    rw [run_successor, run_successor, ih hp, h t (by omega)]

/-- A finite-prefix theorem for arbitrarily long operation, with consistency
under extension of the input history. -/
theorem same_prefix_output (o : ChunkOrder) {n w : Nat} (a b : Nat → Input n w) (t : Nat)
    (h : SamePrefix a b t) : output o a t = output o b t := by
  simp [output, same_prefix_run o a b t h]

theorem burst_noReload {n w : Nat} (pin : BitVec (n * w)) (elapsed : Nat) :
    NoLoad (burst pin) 1 elapsed := by
  intro j _
  simp [burst]

theorem burst_shifts {n w : Nat} (pin : BitVec (n * w)) (elapsed : Nat) :
    shiftCount (burst pin) 1 elapsed = elapsed := by
  induction elapsed with
  | zero => rfl
  | succ elapsed ih => simp [shiftCount_succ, ih, burst]

/-- Parameterized productive witness: every loaded lane is observed on the
next n clocks, in the requested chunk order, then zero filler. -/
theorem burst_delivery (o : ChunkOrder) {n w : Nat} (hn : 0 < n) (pin : BitVec (n * w))
    (j : Nat) (hj : j < n) :
    trackedOutput o (burst pin) (1 + j) =
      some ⟨slice pin (serialLane o n j), some ⟨0, serialLane o n j⟩⟩ := by
  have h := delivery o hn (burst pin) 0 j j (by simp [burst])
    (burst_noReload pin j) (burst_shifts pin j) hj
  simpa [burst] using h

def burst_service {n w : Nat} (pin : BitVec (n * w)) :
    ServiceSchedule (burst pin) 0 :=
  ⟨by simp [burst], id, fun j _ => burst_noReload pin j,
    fun j _ => burst_shifts pin j⟩

theorem shiftCount_le_length {n w : Nat} (inputs : Nat → Input n w) (start length : Nat) :
    shiftCount inputs start length ≤ length := by
  simpa [shiftCount] using
    List.length_filter_le (fun j => (inputs (start + j)).shift) (List.range length)

theorem shiftCount_mono {n w : Nat} (inputs : Nat → Input n w) (start a b : Nat)
    (h : a ≤ b) : shiftCount inputs start a ≤ shiftCount inputs start b := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le h
  induction extra with
  | zero => simp
  | succ extra ih =>
    have he : a + (extra + 1) = (a + extra) + 1 := by omega
    rw [he, shiftCount_succ]
    omega

/-- Input-side service necessarily orders the observation clocks. -/
theorem service_time_order {n w : Nat} {inputs : Nat → Input n w} {clock : Nat}
    (service : ServiceSchedule inputs clock) (j k : Nat) (hjk : j < k) (hk : k < n) :
    service.elapsed j < service.elapsed k := by
  have hj : j < n := by omega
  have hsJ := service.serviced j hj
  have hsK := service.serviced k hk
  by_cases h : service.elapsed k ≤ service.elapsed j
  · have hm := shiftCount_mono inputs (clock + 1) (service.elapsed k) (service.elapsed j) h
    omega
  · omega

/-- Progress is unconditional on output observations: an input-side schedule
with n-1 subsequent shifts delivers every one of the n loaded source lanes. -/
theorem service_delivery (o : ChunkOrder) {n w : Nat} {inputs : Nat → Input n w} {clock : Nat}
    (service : ServiceSchedule inputs clock) (j : Nat) (hj : j < n) :
    trackedOutput o inputs (clock + 1 + service.elapsed j) =
      some ⟨slice (inputs clock).pin (serialLane o n j), some ⟨clock, serialLane o n j⟩⟩ :=
  delivery o (by omega) inputs clock (service.elapsed j) j service.loaded
    (service.noReload j hj) (service.serviced j hj) hj

/-- Every source lane appears at a specified service ordinal; no lane is lost
when the explicit no-reload/service obligations hold. -/
theorem service_no_loss (o : ChunkOrder) {n w : Nat} {inputs : Nat → Input n w} {clock : Nat}
    (service : ServiceSchedule inputs clock) (lane : Nat) (hl : lane < n) :
    trackedOutput o inputs (clock + 1 + service.elapsed (serialLane o n lane)) =
      some ⟨slice (inputs clock).pin lane, some ⟨clock, lane⟩⟩ := by
  simpa only [serialLane_inverse o hl] using
    service_delivery o service (serialLane o n lane) (serialLane_lt o hl)

/-- Distinct service ordinals have distinct input-event identities, even when
their payload words are equal. No claim of unique physical value per clock is
made: idle clocks deliberately repeat the register output. -/
theorem service_no_duplication (o : ChunkOrder) {n w : Nat} {inputs : Nat → Input n w} {clock : Nat}
    (service : ServiceSchedule inputs clock) (j k : Nat) (hj : j < n) (hk : k < n) :
    (trackedOutput o inputs (clock + 1 + service.elapsed j)).map Tracked.origin =
      (trackedOutput o inputs (clock + 1 + service.elapsed k)).map Tracked.origin ↔ j = k := by
  rw [service_delivery o service j hj, service_delivery o service k hk]
  simp only [Option.map_some, Option.some.injEq, Origin.mk.injEq, true_and]
  cases o <;> simp only [serialLane] <;> omega

/-- Service moves strictly in the chosen direction, independent of payload. -/
theorem service_lane_order (o : ChunkOrder) {n : Nat} (j k : Nat) (hjk : j < k) (hk : k < n) :
    match o with
    | .msb => serialLane o n k < serialLane o n j
    | .lsb => serialLane o n j < serialLane o n k := by
  cases o <;> simp only [serialLane] <;> omega

/-- Discrete intermediate value for input-side service: the shift count of a
window grows by at most one per clock, so every smaller count is reached exactly
at some prefix of that window. A statement about inputs only. -/
theorem shiftCount_reaches {n w : Nat} (inputs : Nat → Input n w) (start window j : Nat)
    (hj : j ≤ shiftCount inputs start window) :
    ∃ e, e ≤ window ∧ shiftCount inputs start e = j := by
  induction window with
  | zero => exact ⟨0, Nat.le_refl 0, by rw [shiftCount_zero] at hj ⊢; omega⟩
  | succ window ih =>
    by_cases h : j ≤ shiftCount inputs start window
    · obtain ⟨e, he, hc⟩ := ih h
      exact ⟨e, by omega, hc⟩
    · refine ⟨window + 1, Nat.le_refl _, ?_⟩
      rw [shiftCount_succ] at hj ⊢
      split at hj <;> simp_all <;> omega

/-- Fairness-form progress with an explicit clock bound: a load followed by a
finite window with no reload and at least `n-1` asserted shift inputs delivers
every loaded lane, with its exact payload and event identity, at some clock
within that window. Only input-side facts are assumed; no output behavior is. -/
theorem fair_window_delivery (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (clock window : Nat)
    (hl : (inputs clock).ld = true) (hno : NoLoad inputs (clock + 1) window)
    (hs : n - 1 ≤ shiftCount inputs (clock + 1) window) (lane : Nat) (hlane : lane < n) :
    ∃ e, e ≤ window ∧ trackedOutput o inputs (clock + 1 + e) =
      some ⟨slice (inputs clock).pin lane, some ⟨clock, lane⟩⟩ := by
  have hj := serialLane_lt o hlane
  obtain ⟨e, he, hc⟩ :=
    shiftCount_reaches inputs (clock + 1) window (serialLane o n lane) (by omega)
  refine ⟨e, he, ?_⟩
  have hno' : NoLoad inputs (clock + 1) e := fun j hj => hno j (by omega)
  have h := delivery o (by omega) inputs clock e (serialLane o n lane) hl hno' hc (by omega)
  simpa only [serialLane_inverse o hlane] using h

/-- The same input-side fairness window always yields a `ServiceSchedule`, so
the service theorems (delivery, no loss, no duplication, order, reconstruction)
apply to every such history, not only to a hand-picked schedule. -/
theorem fair_window_schedule {n w : Nat} (inputs : Nat → Input n w) (clock window : Nat)
    (hl : (inputs clock).ld = true) (hno : NoLoad inputs (clock + 1) window)
    (hs : n - 1 ≤ shiftCount inputs (clock + 1) window) :
    ∃ service : ServiceSchedule inputs clock, ∀ j, j < n → service.elapsed j ≤ window := by
  have reach : ∀ j, j < n →
      ∃ e, e ≤ window ∧ shiftCount inputs (clock + 1) e = j :=
    fun j hj => shiftCount_reaches inputs (clock + 1) window j (by omega)
  classical
  let elapsed : Nat → Nat := fun j =>
    if h : j < n then Classical.choose (reach j h) else 0
  have bound : ∀ j (h : j < n), elapsed j ≤ window := fun j h => by
    simp only [elapsed, h, dite_true]
    exact (Classical.choose_spec (reach j h)).1
  have count : ∀ j (h : j < n), shiftCount inputs (clock + 1) (elapsed j) = j := fun j h => by
    simp only [elapsed, h, dite_true]
    exact (Classical.choose_spec (reach j h)).2
  exact ⟨⟨hl, elapsed, fun j hj k hk => hno k (by have := bound j hj; omega), count⟩, bound⟩

/-- Useful-operation witnesses exist for every positive size and every pin
word. Their service schedule requires only a load followed by shift inputs. -/
theorem productive_witness (o : ChunkOrder) {n w : Nat} (hn : 0 < n) (pin : BitVec (n * w)) :
    ∃ inputs : Nat → Input n w,
      (∃ service : ServiceSchedule inputs 0, ∀ j, j < n → service.elapsed j = j) ∧
      (∀ j, j < n → trackedOutput o inputs (1 + j) =
        some ⟨slice pin (serialLane o n j), some ⟨0, serialLane o n j⟩⟩) := by
  refine ⟨burst pin, ?_, fun j hj => burst_delivery o hn pin j hj⟩
  exact ⟨burst_service pin, fun _ _ => rfl⟩

/-- Equal words do not identify equal events: two seven-valued slices have
different original lane tags. -/
theorem equal_payload_distinct_identity :
    output .msb (burst (n := 2) (w := 4) (BitVec.ofNat 8 119)) 1 =
      output .msb (burst (n := 2) (w := 4) (BitVec.ofNat 8 119)) 2 ∧
    (trackedOutput .msb (burst (n := 2) (w := 4) (BitVec.ofNat 8 119)) 1).map Tracked.origin ≠
      (trackedOutput .msb (burst (n := 2) (w := 4) (BitVec.ofNat 8 119)) 2).map Tracked.origin := by
  decide

def controlWitness (t : Nat) : Input 2 4 :=
  if t = 0 then ⟨BitVec.ofNat 8 163, true, true⟩
  else if t = 1 then ⟨0, false, false⟩
  else ⟨0, false, true⟩

theorem simultaneous_load_and_stall_witness :
    output .msb controlWitness 1 = some (BitVec.ofNat 4 10) ∧
    output .msb controlWitness 2 = some (BitVec.ofNat 4 10) ∧
    output .msb controlWitness 3 = some (BitVec.ofNat 4 3) ∧
    output .msb controlWitness 4 = some 0 := by decide

def reloadWitness (t : Nat) : Input 2 4 :=
  if t = 0 then ⟨BitVec.ofNat 8 163, true, false⟩
  else if t = 1 then ⟨BitVec.ofNat 8 180, true, true⟩
  else ⟨0, false, true⟩

/-- Early reload discards the old frame's pending low slice, disproving a
global lossless-stream claim under arbitrary load histories. -/
theorem reload_loss_counterexample :
    trackedOutput .msb reloadWitness 1 = some ⟨BitVec.ofNat 4 10, some ⟨0, 1⟩⟩ ∧
    trackedOutput .msb reloadWitness 2 = some ⟨BitVec.ofNat 4 11, some ⟨1, 1⟩⟩ ∧
    trackedOutput .msb reloadWitness 3 = some ⟨BitVec.ofNat 4 4, some ⟨1, 0⟩⟩ ∧
    trackedOutput .msb reloadWitness 4 = some (trackedZero 4) := by decide

theorem one_stage_witness :
    trackedOutput .msb (burst (n := 1) (w := 4) (BitVec.ofNat 4 13)) 1 =
      some ⟨BitVec.ofNat 4 13, some ⟨0, 0⟩⟩ ∧
    trackedOutput .msb (burst (n := 1) (w := 4) (BitVec.ofNat 4 13)) 2 =
      some (trackedZero 4) := by decide

end Casper.ParallelToSerial
