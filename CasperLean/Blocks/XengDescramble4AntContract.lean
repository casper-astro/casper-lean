import CasperLean.Blocks.XengDescramble4AntModel

/-! Event-history specification. Memory is specified by the latest write event
before a read, not by executing RAM updates. Numeric results use
numericLaneSpec (signed arithmetic and mathematical lane identities). The
public read schedule (`read_history_schedule`) and sync marker
(`sync_latch_history`) are closed-form histories over the raw sync input and
the start-event trace. Write-event identity, write address, conjugation flag
(`wrote`, `lastWrite`, `expectedWriter`, `expectedNumerator`) and readability
(`readable`) are latest-event provenance over the reviewed write/read control
recurrences (`writeTrace`, `readTrace`, `startTrace`). They are not an
independent closed-form address specification for arbitrary histories; the
raw-input window, valid, and reset theorems below and the burst tables in Burst
cover those controls separately. -/
namespace Casper.Blocks.XengDescramble4Ant

def wrote (c : Config) (input : Nat → Input c) (a t : Nat) : Bool :=
  writeEnable (writeTrace c input t) && decide (writeAddress (writeTrace c input t) = a)

/-- Latest write clock strictly before the observation clock. -/
def lastWrite (c : Config) (input : Nat → Input c) (a : Nat) : Nat → Option Nat
  | 0 => none
  | t + 1 => if wrote c input a t then some t else lastWrite c input a t

def alignedInput (c : Config) (input : Nat → Input c) : Nat → Payload c.laneBits
  | 0 => zeroPayload c.laneBits
  | 1 => zeroPayload c.laneBits
  | t + 2 => (input t).acc

def alignedOrigin : Nat → Option Nat
  | 0 => none
  | 1 => none
  | t + 2 => some t

def tracedCell (c : Config) (input : Nat → Input c) (t : Nat) : Cell c :=
  { word := numericTransform c (lastTriangle (writeTrace c input t)) (alignedInput c input t)
    writer := (alignedOrigin t).map (fun k => ⟨k, lastTriangle (writeTrace c input t)⟩) }

/-- A representation lemma target only. The public numerical specification
below does not use this transformed-word reconstruction. -/
def memorySpec (c : Config) (image : InitialMemory c) (input : Nat → Input c) (a t : Nat) : Cell c :=
  match lastWrite c input a t with
  | none => ⟨image a, none⟩
  | some k => tracedCell c input k

theorem pipeline_projection (c : Config) (image : InitialMemory c)
    (input : Nat → Input c) (t : Nat) :
    (state c image input t).data2 = alignedInput c input t ∧
    (state c image input t).origin2 = alignedOrigin t := by
  cases t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t =>
    cases t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t => exact ⟨rfl, rfl⟩

theorem pending_cell_correct (c : Config) (image : InitialMemory c)
    (input : Nat → Input c) (t : Nat) :
    pendingCell c (state c image input t) = tracedCell c input t := by
  simp only [pendingCell, tracedCell]
  rw [(control_projection c image input t).1,
    (pipeline_projection c image input t).1, (pipeline_projection c image input t).2]

/-- Every memory cell equals its latest writing event, for arbitrary unbounded
histories, including resets, stalls, repeated starts and overwrites. -/
theorem memory_history (c : Config) (image : InitialMemory c) (input : Nat → Input c)
    (t a : Nat) : (state c image input t).memory a = memorySpec c image input a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (if writeEnable (state c image input t).write &&
      decide (writeAddress (state c image input t).write = a)
      then pendingCell c (state c image input t) else (state c image input t).memory a) = _
    rw [(control_projection c image input t).1]
    change (if wrote c input a t then pendingCell c (state c image input t)
      else (state c image input t).memory a) = _
    simp only [memorySpec, lastWrite]
    cases h : wrote c input a t
    · simpa only [memorySpec, Bool.false_eq_true, ↓reduceIte] using ih
    · simp only [↓reduceIte]
      exact pending_cell_correct c image input t

theorem last_write_is_latest (c : Config) (input : Nat → Input c) (a t k : Nat)
    (h : lastWrite c input a t = some k) :
    k < t ∧ wrote c input a k = true ∧
      ∀ j, k < j → j < t → wrote c input a j = false := by
  induction t with
  | zero => cases h
  | succ t ih =>
    simp only [lastWrite] at h
    cases hw : wrote c input a t
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hk, he, hn⟩ := ih h
      refine ⟨by omega, he, ?_⟩
      intro j hkj hj
      by_cases hjt : j = t
      · simpa [hjt] using hw
      · exact hn j hkj (by omega)
    · simp only [hw, ↓reduceIte, Option.some.injEq] at h
      subst k
      exact ⟨by omega, hw, by intro j hj hj'; omega⟩

theorem no_write_during_fill (c : Config) (input : Nat → Input c) (a : Nat) :
    wrote c input a 0 = false ∧ wrote c input a 1 = false := by
  exact ⟨rfl, rfl⟩

theorem last_write_has_input (c : Config) (input : Nat → Input c) (a t k : Nat)
    (h : lastWrite c input a t = some k) : 2 ≤ k := by
  have hw := (last_write_is_latest c input a t k h).2.1
  have hf := no_write_during_fill c input a
  cases k with
  | zero => rw [hf.1] at hw; cases hw
  | succ k =>
    cases k with
    | zero => rw [hf.2] at hw; cases hw
    | succ k => omega

/-- Public specification for the signed numerator of each narrow output lane.
It uses the latest write event of the reviewed control trace (and that
trace's conjugation flag), closed-form signed scalar arithmetic
(numericLaneSpec), the declared initial image, and mathematical group indices. -/
def expectedNumerator (c : Config) (image : InitialMemory c) (input : Nat → Input c)
    (a t : Nat) (lane : Fin c.groupLanes) : Int :=
  match lastWrite c input (a / c.demux.factor) t with
  | none => (image (a / c.demux.factor) (readSlot c a lane)).toInt
  | some k => numericLaneSpec (lastTriangle (writeTrace c input k))
      (alignedInput c input k) (groupSource c a lane)

def expectedWriter (c : Config) (input : Nat → Input c) (a t : Nat) : Option Writer :=
  (lastWrite c input (a / c.demux.factor) t).bind fun k =>
    (alignedOrigin k).map fun j => ⟨j, lastTriangle (writeTrace c input k)⟩

def readable (c : Config) (input : Nat → Input c) (t : Nat) : Bool :=
  decide ((readTrace c input t).address < 11 * c.demux.factor) &&
    !(writeEnable (writeTrace c input t) &&
      decide ((readTrace c input t).address / c.demux.factor = writeAddress (writeTrace c input t)))

theorem ram_readability (c : Config) (image : InitialMemory c) (input : Nat → Input c) (t : Nat) :
    ramSample c (state c image input t) =
      if readable c input t then
        some (sampleCell c (memorySpec c image input ((readTrace c input t).address / c.demux.factor) t)
          (readTrace c input t).address)
      else none := by
  simp only [ramSample, collides, (control_projection c image input t).1,
    (control_projection c image input t).2, memory_history, readable]
  rfl

/-- A closed-form existential account of the source sync latch over raw sync
inputs and the start-event trace: a sync is pending exactly when no read-start
at or after it has consumed it. -/
theorem sync_latch_history (c : Config) (image : InitialMemory c)
    (input : Nat → Input c) (t : Nat) :
    (state c image input t).syncLatch = true ↔
      ∃ k, k < t ∧ (input k).sync = true ∧
        ∀ j, k ≤ j → j < t → startTrace c input j = false := by
  induction t with
  | zero => simp [state, initialState]
  | succ t ih =>
    change syncStep (input t).sync (startRead (state c image input t).write)
      (state c image input t).syncLatch = true ↔ _
    rw [(control_projection c image input t).1]
    change syncStep (input t).sync (startTrace c input t)
      (state c image input t).syncLatch = true ↔ _
    cases hr : startTrace c input t
    · cases hs : (input t).sync
      · simp only [syncStep, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        constructor
        · rintro ⟨k, hk, hsync, hquiet⟩
          refine ⟨k, by omega, hsync, ?_⟩
          intro j hkj hj
          by_cases he : j = t
          · simpa [he] using hr
          · exact hquiet j hkj (by omega)
        · rintro ⟨k, hk, hsync, hquiet⟩
          have hne : k ≠ t := by intro he; subst k; rw [hs] at hsync; cases hsync
          exact ⟨k, by omega, hsync, by intro j hkj hj; exact hquiet j hkj (by omega)⟩
      · simp only [syncStep, ↓reduceIte, Bool.false_eq_true, true_iff]
        refine ⟨t, by omega, hs, ?_⟩
        intro j hj hj'
        have he : j = t := by omega
        simpa [he] using hr
    · simp only [syncStep, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro ⟨k, hk, _, hquiet⟩
      have hf := hquiet t (by omega) (by omega)
      rw [hr] at hf
      cases hf

/-- Principal arbitrary-history value, event identity, shape and latency
contract. Every public lane is covered even on a clock with valid_out=false.
validOut is also characterized by the closed-form read_history_schedule epochs,
and syncOut by the closed-form sync_latch_history expression; neither of those
clauses mentions the executable state. -/
theorem complete_output_contract (c : Config) (image : InitialMemory c)
    (input : Nat → Input c) (t : Nat) :
    ((executeWith c image input (t + 2)).accOut = none ↔ readable c input t = false) ∧
    (∀ s, (executeWith c image input (t + 2)).accOut = some s →
      s.writer = expectedWriter c input (readTrace c input t).address t ∧
      s.subword = (readTrace c input t).address % c.demux.factor ∧
      ∀ lane, (s.lanes lane).toInt =
        expectedNumerator c image input (readTrace c input t).address t lane) ∧
    (executeWith c image input (t + 2)).validOut =
      (readFire (familyReadConfig c) (readTrace c input t) && readArmed c input t) ∧
    ((executeWith c image input (t + 2)).validOut = true ↔
      readArmed c input t = true ∧ ∃ j, j < readWordCount c ∧
        (((∀ k, k < t → startTrace c input k = false) ∧
            t = j * readPeriod c + c.shipDelay) ∨
          ∃ k, k < t ∧ startTrace c input k = true ∧
            (∀ r, k < r → r < t → startTrace c input r = false) ∧
            t = k + 1 + (j * readPeriod c + c.shipDelay))) ∧
    ((executeWith c image input (t + 2)).syncOut = true ↔
      startTrace c input t = true ∧
        ∃ k, k < t ∧ (input k).sync = true ∧
          ∀ j, k ≤ j → j < t → startTrace c input j = false) := by
  obtain ⟨ha, hv, hs⟩ := public_latency_exact c image input t
  have hschedule : (executeWith c image input (t + 2)).validOut = true ↔
      readArmed c input t = true ∧ ∃ j, j < readWordCount c ∧
        (((∀ k, k < t → startTrace c input k = false) ∧
            t = j * readPeriod c + c.shipDelay) ∨
          ∃ k, k < t ∧ startTrace c input k = true ∧
            (∀ r, k < r → r < t → startTrace c input r = false) ∧
            t = k + 1 + (j * readPeriod c + c.shipDelay)) := by
    rw [hv, Bool.and_eq_true, and_comm]
    apply and_congr_right
    intro _
    exact read_history_schedule c (startTrace c input) t
  have hsync : (executeWith c image input (t + 2)).syncOut = true ↔
      startTrace c input t = true ∧
        ∃ k, k < t ∧ (input k).sync = true ∧
          ∀ j, k ≤ j → j < t → startTrace c input j = false := by
    rw [hs]
    constructor
    · intro h
      have h' : startTrace c input t = true ∧ (state c image input t).syncLatch = true := by
        simpa using h
      exact ⟨h'.1, (sync_latch_history c image input t).1 h'.2⟩
    · rintro ⟨h1, h2⟩
      have h3 := (sync_latch_history c image input t).2 h2
      simp [h1, h3]
  rw [ha, ram_readability]
  refine ⟨?_, ?_, hv, hschedule, hsync⟩
  · cases readable c input t <;> simp
  · intro s he
    cases hr : readable c input t
    · simp [hr] at he
    · simp only [hr, ↓reduceIte, Option.some.injEq] at he
      subst s
      unfold memorySpec
      cases hw : lastWrite c input ((readTrace c input t).address / c.demux.factor) t with
      | none =>
        simp [sampleCell, expectedWriter, expectedNumerator, hw, readGroup]
      | some k =>
        refine ⟨?_, rfl, ?_⟩
        · simp [sampleCell, tracedCell, expectedWriter, hw]
        · intro lane
          simp only [sampleCell, tracedCell, expectedNumerator, hw]
          exact readGroup_numeric_contract c _ _ _ lane

theorem output_writer_is_prior_input (c : Config) (image : InitialMemory c)
    (input : Nat → Input c) (t : Nat) (s : Sample c) (w : Writer)
    (hs : (executeWith c image input (t + 2)).accOut = some s)
    (hw : s.writer = some w) :
    ∃ k, k < t ∧ 2 ≤ k ∧ w.inputClock = k - 2 ∧
      wrote c input ((readTrace c input t).address / c.demux.factor) k = true ∧
      ∀ j, k < j → j < t →
        wrote c input ((readTrace c input t).address / c.demux.factor) j = false := by
  have he := ((complete_output_contract c image input t).2.1 s hs).1
  rw [he] at hw
  unfold expectedWriter at hw
  cases hl : lastWrite c input ((readTrace c input t).address / c.demux.factor) t with
  | none => simp [hl] at hw
  | some k =>
    have hk := last_write_has_input c input _ t k hl
    obtain ⟨hkt, hwrite, hlast⟩ := last_write_is_latest c input _ t k hl
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [hl, Option.bind_some, alignedOrigin, Option.map_some, Option.some.injEq] at hw
    subst w
    exact ⟨j + 2, hkt, hk, by simp, hwrite, hlast⟩

theorem state_prefix_consistent (c : Config) (image : InitialMemory c)
    (input other : Nat → Input c) (t : Nat) (h : ∀ k, k < t → input k = other k) :
    state c image input t = state c image other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [state]
    rw [h t (by omega), ih (by intro k hk; exact h k (by omega))]

theorem run_prefix_consistent (c : Config) (t : Nat) (s : MachineState c)
    (xs ys : List (Input c)) :
    (runFrom c t s (xs ++ ys)).take xs.length = runFrom c t s xs := by
  induction xs generalizing t s with
  | nil => simp [runFrom]
  | cons i rest ih => simp [runFrom, ih]

/-- The incremental list evaluator (reusing transition) agrees with the stream evaluator
on every finite interval of every input history. -/
theorem runFrom_eq_executeWith (c : Config) (image : InitialMemory c)
    (input : Nat → Input c) (t n : Nat) :
    runFrom c t (state c image input t)
      (List.ofFn (fun j : Fin n => input (t + j.val))) =
      List.ofFn (fun j : Fin n => executeWith c image input (t + j.val)) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, runFrom]
    congr 1
    simpa only [state, Fin.val_zero, Fin.val_succ, Nat.add_zero,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using ih (t + 1)

theorem run_eq_executeWith (c : Config) (image : InitialMemory c)
    (input : Nat → Input c) (n : Nat) :
    run c image (List.ofFn (fun j : Fin n => input j.val)) =
      List.ofFn (fun j : Fin n => executeWith c image input j.val) := by
  simpa only [run, state, Nat.zero_add] using runFrom_eq_executeWith c image input 0 n

/-- The resolved wide-memory constructor decodes to the intended saturated
port-A word at every narrow address. Equality is of complete W-bit scalars,
including every sign/padding bit, rather than only of an aggregate value.
The external claim that this is the vendor's initialization interpretation
remains a separate boundary. -/
theorem source_initial_group_lane (c : Config) (a : Nat) (lane : Fin c.groupLanes) :
    readGroup c (sourceInitialMemory c (a / c.demux.factor)) a lane =
      BitVec.ofNat c.paddedBits
        (sourceInitialNarrow c a /
          2 ^ ((c.groupLanes - 1 - lane.val) * c.paddedBits)) := by
  have hword : (a / c.demux.factor) * c.demux.factor +
      (c.demux.factor - 1 - (readSlot c a lane).val / c.groupLanes) = a := by
    have hl := lane.isLt
    cases hd : c.demux <;>
      simp only [readSlot, Config.groupLanes, hd, Demux.factor] at hl ⊢ <;> omega
  have hlane : (readSlot c a lane).val % c.groupLanes = lane.val := by
    have hl := lane.isLt
    cases hd : c.demux <;>
      simp only [readSlot, Config.groupLanes, hd, Demux.factor] at hl ⊢ <;> omega
  simp only [readGroup, sourceInitialMemory, hword, hlane]

/-- Raw one-clock signal history, with the declared zero initial value. -/
def previousControl (signal : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => signal t

/-- A falling edge is specified directly from the external window input. -/
def rawWindowFall (c : Config) (input : Nat → Input c) (t : Nat) : Bool :=
  !(input t).winValid && previousControl (fun k => (input k).winValid) t

/-- Unbounded elapsed clocks since the most recent raw falling edge. This
specification neither reads nor executes the circuit's window counter. -/
def rawWindowAge (c : Config) (input : Nat → Input c) (t : Nat) : Nat :=
  sinceReset (rawWindowFall c input) (fun _ => true) t

def extendedWindowSpec (c : Config) (input : Nat → Input c) (t : Nat) : Bool :=
  (input t).winValid || previousControl (fun k => (input k).winValid) t ||
    decide (rawWindowAge c input t ≤ c.pulseLength - 2)

def inputResetSpec (c : Config) (input : Nat → Input c) (t : Nat) : Bool :=
  previousControl (fun k => (input k).sync) t ||
    ((input t).winValid && !previousControl (fun k => (input k).winValid) t)

theorem previous_controls_raw (c : Config) (input : Nat → Input c) (t : Nat) :
    (writeTrace c input t).previousWindow =
      previousControl (fun k => (input k).winValid) t ∧
    (writeTrace c input t).syncDelay =
      previousControl (fun k => (input k).sync) t := by
  cases t <;> exact ⟨rfl, rfl⟩

theorem raw_window_age_step (c : Config) (input : Nat → Input c) (t : Nat) :
    rawWindowAge c input (t + 1) =
      if rawWindowFall c input t then 0 else rawWindowAge c input t + 1 := by
  rfl

/-- The bounded hardware counter is exactly the saturation of an independent
unbounded age. Its holding value L-1 is representable for every configuration,
including the warned L=2 case, so reachable window operation never wraps. -/
theorem window_counter_age (c : Config) (input : Nat → Input c) (t : Nat) :
    (writeTrace c input t).windowCounter =
      min (rawWindowAge c input t) (c.pulseLength - 1) := by
  have hlength : 2 ≤ c.pulseLength := by
    have h := c.accLen_pos
    unfold Config.pulseLength
    omega
  have hroom := pulse_counter_width_covers c
  induction t with
  | zero => simp [writeTrace, writeState, rawWindowAge, sinceReset]
  | succ t ih =>
    change countStep (2 ^ c.pulseBits)
      (!(input t).winValid && (writeTrace c input t).previousWindow)
      (decide ((writeTrace c input t).windowCounter ≤ c.pulseLength - 2))
      (writeTrace c input t).windowCounter = _
    rw [(previous_controls_raw c input t).1, ih, raw_window_age_step]
    change countStep (2 ^ c.pulseBits) (rawWindowFall c input t)
      (decide (min (rawWindowAge c input t) (c.pulseLength - 1) ≤ c.pulseLength - 2))
      (min (rawWindowAge c input t) (c.pulseLength - 1)) =
      min (if rawWindowFall c input t then 0 else rawWindowAge c input t + 1)
        (c.pulseLength - 1)
    cases hf : rawWindowFall c input t
    · simp only [countStep, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : rawWindowAge c input t ≤ c.pulseLength - 2
      · have hm : min (rawWindowAge c input t) (c.pulseLength - 1) =
            rawWindowAge c input t := by omega
        have hn : min (rawWindowAge c input t + 1) (c.pulseLength - 1) =
            rawWindowAge c input t + 1 := by omega
        have hmod : rawWindowAge c input t + 1 < 2 ^ c.pulseBits := by omega
        simp [hm, ha, hn, Nat.mod_eq_of_lt hmod]
      · have hm : min (rawWindowAge c input t) (c.pulseLength - 1) =
            c.pulseLength - 1 := by omega
        have hn : min (rawWindowAge c input t + 1) (c.pulseLength - 1) =
            c.pulseLength - 1 := by omega
        have hhold : ¬ c.pulseLength - 1 ≤ c.pulseLength - 2 := by omega
        simp [hm, hn, hhold]
    · simp [countStep]

theorem raw_window_age_startup (c : Config) (input : Nat → Input c) (t : Nat)
    (quiet : ∀ k, k < t → rawWindowFall c input k = false) :
    rawWindowAge c input t = t := by
  revert quiet
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro quiet
    rw [raw_window_age_step, quiet t (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih (by intro k hk; exact quiet k (by omega))]

/-- Raw falling edges restart the age after their edge, and only the strict
past interval is constrained; future falling edges are unrestricted. -/
theorem raw_window_age_after_fall (c : Config) (input : Nat → Input c) (k n : Nat)
    (hk : rawWindowFall c input k = true)
    (quiet : ∀ r, r < n → rawWindowFall c input (k + 1 + r) = false) :
    rawWindowAge c input (k + 1 + n) = n := by
  revert quiet
  induction n with
  | zero =>
    intro _
    simp only [Nat.add_zero, raw_window_age_step, hk, ↓reduceIte]
  | succ n ih =>
    intro quiet
    have he : k + 1 + (n + 1) = (k + 1 + n) + 1 := by omega
    rw [he, raw_window_age_step, quiet n (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih (by intro r hr; exact quiet r (by omega))]

/-- Finite source-input history gives the complete window-counter value:
startup age before any falling edge, or elapsed age after its latest edge. -/
theorem window_counter_finite_history (c : Config) (input : Nat → Input c) (t : Nat) :
    ((∀ k, k < t → rawWindowFall c input k = false) →
      (writeTrace c input t).windowCounter = min t (c.pulseLength - 1)) ∧
    (∀ k, k < t → rawWindowFall c input k = true →
      (∀ r, k < r → r < t → rawWindowFall c input r = false) →
      (writeTrace c input t).windowCounter = min (t - (k + 1)) (c.pulseLength - 1)) := by
  constructor
  · intro quiet
    rw [window_counter_age, raw_window_age_startup c input t quiet]
  · intro k hkt hk quiet
    have hs := raw_window_age_after_fall c input k (t - (k + 1)) hk
      (by intro r hr; exact quiet (k + 1 + r) (by omega) (by omega))
    have he : k + 1 + (t - (k + 1)) = t := by omega
    rw [he] at hs
    rw [window_counter_age, hs]

/-- Exact raw-input window extension, independent of the represented state. -/
theorem extended_window_raw_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    extendedWindow (familyWriteConfig c) (input t).controls (writeTrace c input t) =
      extendedWindowSpec c input t := by
  have hlength : 2 ≤ c.pulseLength := by
    have h := c.accLen_pos
    unfold Config.pulseLength
    omega
  have htest : min (rawWindowAge c input t) (c.pulseLength - 1) ≤ c.pulseLength - 2 ↔
      rawWindowAge c input t ≤ c.pulseLength - 2 := by omega
  change ((input t).winValid || (writeTrace c input t).previousWindow ||
    decide ((writeTrace c input t).windowCounter ≤ c.pulseLength - 2)) = _
  rw [(previous_controls_raw c input t).1, window_counter_age]
  simp only [extendedWindowSpec, htest]

/-- Source valid gating has exactly two clocks of alignment with the raw
input, even across arbitrary gaps, sync pulses, or changes in the window. -/
theorem valid_pipeline_raw (c : Config) (input : Nat → Input c) (t : Nat) :
    (writeTrace c input (t + 1)).validDelay =
      ((input t).valid && extendedWindowSpec c input t) ∧
    (writeTrace c input (t + 2)).validDelay2 =
      ((input t).valid && extendedWindowSpec c input t) := by
  have h : ((input t).valid &&
      extendedWindow (familyWriteConfig c) (input t).controls (writeTrace c input t)) =
      ((input t).valid && extendedWindowSpec c input t) := by
    rw [extended_window_raw_contract]
  exact ⟨h, h⟩

theorem write_eligibility_raw (c : Config) (input : Nat → Input c) (t : Nat) :
    writeEnable (writeTrace c input (t + 2)) =
      (((input t).valid && extendedWindowSpec c input t) &&
        !blankWrite (writeTrace c input (t + 2))) := by
  unfold writeEnable
  rw [(valid_pipeline_raw c input t).2]

theorem write_requires_raw_valid_window (c : Config) (input : Nat → Input c) (a t : Nat)
    (hw : wrote c input a (t + 2) = true) :
    (input t).valid = true ∧ extendedWindowSpec c input t = true := by
  change (writeEnable (writeTrace c input (t + 2)) &&
    decide (writeAddress (writeTrace c input (t + 2)) = a)) = true at hw
  have he : writeEnable (writeTrace c input (t + 2)) = true := by
    cases h : writeEnable (writeTrace c input (t + 2))
    · simp [h] at hw
    · rfl
  rw [write_eligibility_raw] at he
  cases hv : (input t).valid <;> cases hwindow : extendedWindowSpec c input t <;>
    simp [hv, hwindow] at he ⊢

/-- Equal payloads cannot disguise an ineligible origin: every overwritten
or retained writer identity denotes an actual valid raw input inside the
independently specified extended window at that same input clock. -/
theorem output_writer_valid_input (c : Config) (image : InitialMemory c)
    (input : Nat → Input c) (t : Nat) (s : Sample c) (w : Writer)
    (hs : (executeWith c image input (t + 2)).accOut = some s)
    (hw : s.writer = some w) :
    (input w.inputClock).valid = true ∧ extendedWindowSpec c input w.inputClock = true := by
  obtain ⟨k, _, hk, hid, he, _⟩ := output_writer_is_prior_input c image input t s w hs hw
  have htime : k = (k - 2) + 2 := by omega
  have hr := write_requires_raw_valid_window c input
    ((readTrace c input t).address / c.demux.factor) (k - 2)
    (by simpa only [← htime] using he)
  rw [hid]
  exact hr

/-- The reset signal is a one-clock delayed external sync or the current
raw rising window edge. The regular-address reset carries one further delay. -/
theorem input_reset_raw_identity (c : Config) (input : Nat → Input c) (t : Nat) :
    inputReset (input t).controls (writeTrace c input t) = inputResetSpec c input t ∧
    (writeTrace c input (t + 1)).resetDelay = inputResetSpec c input t := by
  have h : inputReset (input t).controls (writeTrace c input t) = inputResetSpec c input t := by
    change ((writeTrace c input t).syncDelay ||
      ((input t).winValid && !(writeTrace c input t).previousWindow)) = _
    rw [(previous_controls_raw c input t).1, (previous_controls_raw c input t).2]
    rfl
  exact ⟨h, h⟩

theorem raw_reset_priority (c : Config) (input : Nat → Input c) (t : Nat)
    (hr : inputResetSpec c input t = true) :
    (writeTrace c input (t + 1)).tap = 0 ∧
    (writeTrace c input (t + 1)).line = 0 ∧
    (writeTrace c input (t + 1)).element = 0 ∧
    (writeTrace c input (t + 2)).regular = 0 := by
  have hreset : inputReset (input t).controls (writeTrace c input t) = true :=
    (input_reset_raw_identity c input t).1.trans hr
  have hdel : (writeTrace c input (t + 1)).resetDelay = true :=
    (input_reset_raw_identity c input t).2.trans hr
  constructor
  · change countStep 3 (inputReset (input t).controls (writeTrace c input t)) _ _ = 0
    simp [countStep, hreset]
  constructor
  · change countStep 4 (inputReset (input t).controls (writeTrace c input t)) _ _ = 0
    simp [countStep, hreset]
  constructor
  · change countStep 12 (inputReset (input t).controls (writeTrace c input t)) _ _ = 0
    simp [countStep, hreset]
  · change countStep 9 (writeTrace c input (t + 1)).resetDelay _ _ = 0
    simp [countStep, hdel]

private theorem count_step_preserves_bound (modulus : Nat) (positive : 0 < modulus)
    (reset enable : Bool) (value : Nat) (hvalue : value < modulus) :
    countStep modulus reset enable value < modulus := by
  unfold countStep
  split
  · exact positive
  · split
    · exact Nat.mod_lt _ positive
    · exact hvalue

/-- Every reachable write address and counter fits its declared limited
range under arbitrary valids, windows, simultaneous events, and resyncs. -/
theorem write_reachable_bounds (c : Config) (input : Nat → Input c) (t : Nat) :
    (writeTrace c input t).tap < 3 ∧ (writeTrace c input t).line < 4 ∧
    (writeTrace c input t).element < 12 ∧ (writeTrace c input t).regular < 9 := by
  induction t with
  | zero =>
    change 0 < 3 ∧ 0 < 4 ∧ 0 < 12 ∧ 0 < 9
    decide
  | succ t ih =>
    exact ⟨count_step_preserves_bound 3 (by decide) _ _ _ ih.1,
      count_step_preserves_bound 4 (by decide) _ _ _ ih.2.1,
      count_step_preserves_bound 12 (by decide) _ _ _ ih.2.2.1,
      count_step_preserves_bound 9 (by decide) _ _ _ ih.2.2.2⟩

theorem write_address_bound (c : Config) (input : Nat → Input c) (t : Nat) :
    writeAddress (writeTrace c input t) < 10 := by
  have h := (write_reachable_bounds c input t).2.2.2
  unfold writeAddress
  split <;> omega

theorem written_address_bound (c : Config) (input : Nat → Input c) (a t : Nat)
    (hw : wrote c input a t = true) : a < 10 := by
  change (writeEnable (writeTrace c input t) &&
    decide (writeAddress (writeTrace c input t) = a)) = true at hw
  by_cases ha : writeAddress (writeTrace c input t) = a
  · rw [← ha]
    exact write_address_bound c input t
  · simp [ha] at hw

end Casper.Blocks.XengDescramble4Ant
