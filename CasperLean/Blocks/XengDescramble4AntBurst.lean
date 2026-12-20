import CasperLean.Blocks.XengDescramble4AntContract

/-! Productive input-side witnesses for every resolved configuration.
Sync pulses at clock zero. A window rises at clock zero and stays high. Twelve valid input words arrive at
clocks 1 through 12, followed by silence. Payloads and initial memory are arbitrary.
The proofs derive the internal read-start schedule instead of assuming it. -/
namespace Casper.Blocks.XengDescramble4Ant

def burstControls (t : Nat) : WriteInput :=
  ⟨decide (1 ≤ t ∧ t ≤ 12), decide (t = 0), true⟩

def burstInput (c : Config) (payload : Nat → Payload c.laneBits) (t : Nat) : Input c :=
  { acc := payload t, valid := decide (1 ≤ t ∧ t ≤ 12), sync := decide (t = 0), winValid := true }

def stripWindowCounter (s : WriteState) : WriteState := { s with windowCounter := 0 }
def burstReferenceConfig : WriteConfig := ⟨2, 4⟩
def burstReference (t : Nat) : WriteState := writeState burstReferenceConfig burstControls t

def writeCommand (s : WriteState) : Option (Nat × Bool) :=
  if writeEnable s then some (writeAddress s, lastTriangle s) else none

/-- Independent expected command table. Entry clock t identifies input clock
 t-2 through the separately proved two-clock payload/origin pipeline. -/
def burstWriteSpec : Nat → Option (Nat × Bool)
  | 4 => some (9, true)
  | 5 => some (0, false)
  | 7 => some (1, false)
  | 8 => some (2, false)
  | 9 => some (3, false)
  | 10 => some (4, false)
  | 11 => some (5, false)
  | 12 => some (6, false)
  | 13 => some (7, false)
  | 14 => some (8, false)
  | _ => none

def burstTailState : WriteState :=
  { previousWindow := true, windowCounter := 1, zeroDelay := true }

private theorem stripped_burst_step (c : WriteConfig) (t : Nat) (s : WriteState) :
    stripWindowCounter (writeStep c (burstControls t) s) =
      stripWindowCounter (writeStep burstReferenceConfig (burstControls t) (stripWindowCounter s)) := by
  cases s
  rfl

/-- While this external window is high, the extension counter cannot affect
any other control. This closes the parameter-independence argument. -/
theorem burst_control_projection (c : WriteConfig) (t : Nat) :
    stripWindowCounter (writeState c burstControls t) = stripWindowCounter (burstReference t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change stripWindowCounter (writeStep c (burstControls t) (writeState c burstControls t)) =
      stripWindowCounter (writeStep burstReferenceConfig (burstControls t) (burstReference t))
    calc
      _ = stripWindowCounter (writeStep burstReferenceConfig (burstControls t)
          (stripWindowCounter (writeState c burstControls t))) := stripped_burst_step c t _
      _ = stripWindowCounter (writeStep burstReferenceConfig (burstControls t)
          (stripWindowCounter (burstReference t))) := by rw [ih]
      _ = _ := (stripped_burst_step burstReferenceConfig t (burstReference t)).symm

private theorem burst_reference_prefix : ∀ t : Fin 16,
    startRead (burstReference t.val) = decide (t.val = 12) ∧
    writeCommand (burstReference t.val) = burstWriteSpec t.val := by decide

private theorem burst_reference_fifteen : burstReference 15 = burstTailState := by decide

private theorem burst_tail_step (t : Nat) (ht : 13 ≤ t) :
    writeStep burstReferenceConfig (burstControls t) burstTailState = burstTailState := by
  have hv : ¬ (1 ≤ t ∧ t ≤ 12) := by omega
  have hc : burstControls t = ⟨false, false, true⟩ := by simp [burstControls, hv, show t ≠ 0 by omega]
  rw [hc]
  rfl

private theorem burst_reference_tail (n : Nat) : burstReference (15 + n) = burstTailState := by
  induction n with
  | zero => simpa using burst_reference_fifteen
  | succ n ih =>
    have he : 15 + (n + 1) = (15 + n) + 1 := by omega
    rw [he]
    change writeStep burstReferenceConfig (burstControls (15 + n)) (burstReference (15 + n)) = _
    rw [ih]
    exact burst_tail_step _ (by omega)

private theorem burst_spec_tail (t : Nat) (ht : 15 ≤ t) : burstWriteSpec t = none := by
  have he : t = (t - 15) + 15 := by omega
  rw [he]
  rfl

private theorem burst_reference_start (t : Nat) :
    startRead (burstReference t) = decide (t = 12) := by
  by_cases ht : t < 16
  · exact (burst_reference_prefix ⟨t, ht⟩).1
  · have he : 15 + (t - 15) = t := by omega
    have hs := burst_reference_tail (t - 15)
    rw [he] at hs
    rw [hs]
    have hn : t ≠ 12 := by omega
    simp [startRead, burstTailState, hn]

private theorem burst_reference_writes (t : Nat) :
    writeCommand (burstReference t) = burstWriteSpec t := by
  by_cases ht : t < 16
  · exact (burst_reference_prefix ⟨t, ht⟩).2
  · have he : 15 + (t - 15) = t := by omega
    have hs := burst_reference_tail (t - 15)
    rw [he] at hs
    rw [hs, burst_spec_tail t (by omega)]
    rfl

theorem burst_generic_start (c : WriteConfig) (t : Nat) :
    startRead (writeState c burstControls t) = decide (t = 12) := by
  have hp := congrArg startRead (burst_control_projection c t)
  have he : startRead (writeState c burstControls t) = startRead (burstReference t) := by
    simpa [startRead, stripWindowCounter] using hp
  rw [he, burst_reference_start]

theorem burst_generic_writes (c : WriteConfig) (t : Nat) :
    writeCommand (writeState c burstControls t) = burstWriteSpec t := by
  have hp := congrArg writeCommand (burst_control_projection c t)
  have he : writeCommand (writeState c burstControls t) = writeCommand (burstReference t) := by
    simpa [writeCommand, writeEnable, blankWrite, lastTriangle, writeAddress, stripWindowCounter] using hp
  rw [he, burst_reference_writes]

/-- Exact single internal start, derived from actual external controls for
all numerical widths, accumulation lengths and demux modes. -/
theorem burst_start_trace (c : Config) (payload : Nat → Payload c.laneBits) (t : Nat) :
    startTrace c (burstInput c payload) t = decide (t = 12) := by
  change startRead (writeState (familyWriteConfig c) burstControls t) = _
  exact burst_generic_start _ t

/-- Complete write-command trace, including the two dropped input positions,
conjugated event, regular address order, and absence of later writes. -/
theorem burst_write_trace (c : Config) (payload : Nat → Payload c.laneBits) (t : Nat) :
    writeCommand (writeTrace c (burstInput c payload) t) = burstWriteSpec t := by
  change writeCommand (writeState (familyWriteConfig c) burstControls t) = _
  exact burst_generic_writes _ t

theorem burst_machine_commands (c : Config) (image : InitialMemory c)
    (payload : Nat → Payload c.laneBits) (t : Nat) :
    writeCommand (state c image (burstInput c payload) t).write = burstWriteSpec t := by
  rw [(control_projection c image (burstInput c payload) t).1]
  exact burst_write_trace c payload t

/-- An enabled command at clock u+2 is tagged with actual input clock u;
identical input payloads cannot hide a wrong event identity. -/
theorem burst_pending_identity (c : Config) (image : InitialMemory c)
    (payload : Nat → Payload c.laneBits) (u : Nat) :
    (pendingCell c (state c image (burstInput c payload) (u + 2))).writer =
      some ⟨u, lastTriangle (state c image (burstInput c payload) (u + 2)).write⟩ := by
  simp only [pendingCell]
  rw [(data_pipeline_exact c image (burstInput c payload) u).2]
  rfl

private theorem burst_restart_present (c : Config) (payload : Nat → Payload c.laneBits) :
    startTrace c (burstInput c payload) 12 = true := by
  rw [burst_start_trace]
  decide

private theorem burst_restart_quiet (c : Config) (payload : Nat → Payload c.laneBits) :
    ∀ n, startTrace c (burstInput c payload) (12 + 1 + n) = false := by
  intro n
  rw [burst_start_trace]
  simp [show 12 + 1 + n ≠ 12 by omega]

/-- Useful readout for the actual whole-block external input witness. The
child's reset and quietness obligations are discharged, not postulated. -/
theorem burst_read_schedule (c : Config) (payload : Nat → Payload c.laneBits) (t : Nat) :
    readFire (familyReadConfig c) (readTrace c (burstInput c payload) (13 + t)) = true ↔
      ∃ j, j < readWordCount c ∧ t = j * readPeriod c + c.shipDelay := by
  simpa [readEnable, readTrace] using
    isolated_restart_schedule c (startTrace c (burstInput c payload)) 12
      (burst_restart_present c payload) (burst_restart_quiet c payload) t

theorem burst_read_identity (c : Config) (payload : Nat → Payload c.laneBits)
    (j : Nat) (hj : j < readWordCount c) :
    (readTrace c (burstInput c payload) (13 + (j * readPeriod c + c.shipDelay))).address = j := by
  simpa [readTrace] using
    (isolated_restart_event_identity c (startTrace c (burstInput c payload)) 12
      (burst_restart_present c payload) (burst_restart_quiet c payload) j hj).2

theorem burst_sync (c : Config) (image : InitialMemory c) (payload : Nat → Payload c.laneBits) :
    (executeWith c image (burstInput c payload) 14).syncOut = true := by
  apply (complete_output_contract c image (burstInput c payload) 12).2.2.2.2.mpr
  refine ⟨burst_restart_present c payload, 0, by decide, rfl, ?_⟩
  intro j _ hj
  rw [burst_start_trace]
  simp [show j ≠ 12 by omega]

theorem burst_armed (c : Config) (payload : Nat → Payload c.laneBits) (t : Nat) :
    readArmed c (burstInput c payload) (13+t) = true := by
  have hs := burst_sync c (sourceInitialMemory c) payload
  rw [(public_latency_exact c _ _ 12).2.2, Bool.and_eq_true, latch_projection] at hs
  exact Casper.XengDescrambleGate.after_start _ _ 12 t hs.1 hs.2

/-- Public valid pulses occur exactly two clocks after the derived memory
read commands. This excludes the earlier autonomous startup prefix. -/
theorem burst_public_valid_schedule (c : Config) (image : InitialMemory c)
    (payload : Nat → Payload c.laneBits) (t : Nat) :
    (executeWith c image (burstInput c payload) (15 + t)).validOut = true ↔
      ∃ j, j < readWordCount c ∧ t = j * readPeriod c + c.shipDelay := by
  have h := (public_latency_exact c image (burstInput c payload) (13 + t)).2.1
  have he : 13 + t + 2 = 15 + t := by omega
  rw [he] at h
  rw [h, burst_armed, Bool.and_true]
  exact burst_read_schedule c payload t

/-- Productive legal histories exist for every meaningful configuration
class, including back-to-back output words. -/
theorem useful_burst_produces_output (c : Config) (image : InitialMemory c)
    (payload : Nat → Payload c.laneBits) :
    ∃ t, (executeWith c image (burstInput c payload) t).validOut = true := by
  refine ⟨15 + c.shipDelay, ?_⟩
  apply (burst_public_valid_schedule c image payload c.shipDelay).2
  exact ⟨0, read_word_count_positive c, by simp⟩


/-- Independent retained-element table, indexed in read order. -/
def burstWriteClock (a : Fin 10) : Nat :=
  if a.val = 9 then 4 else if a.val = 0 then 5 else a.val + 6

def burstConjugated (a : Fin 10) : Bool := decide (a.val = 9)

def burstWritesTo (a t : Nat) : Bool :=
  match burstWriteSpec t with
  | none => false
  | some (address, _) => decide (address = a)

private theorem burst_write_clock_bounds : ∀ a : Fin 10,
    2 ≤ burstWriteClock a ∧ burstWriteClock a ≤ a.val + 6 ∧ burstWriteClock a < 15 := by decide

private theorem burst_write_clock_spec : ∀ a : Fin 10,
    burstWriteSpec (burstWriteClock a) = some (a.val, burstConjugated a) := by decide

private theorem burst_write_clock_finite : ∀ a : Fin 10, ∀ t : Fin 15,
    burstWritesTo a.val t.val = decide (t.val = burstWriteClock a) := by decide

private theorem burst_writes_to_clock (a : Fin 10) (t : Nat) :
    burstWritesTo a.val t = decide (t = burstWriteClock a) := by
  by_cases ht : t < 15
  · exact burst_write_clock_finite a ⟨t, ht⟩
  · have hb := (burst_write_clock_bounds a).2.2
    have hn : t ≠ burstWriteClock a := by omega
    simp [burstWritesTo, burst_spec_tail t (by omega), hn]

private theorem burst_wrote_projection (c : Config) (payload : Nat → Payload c.laneBits)
    (a t : Nat) : wrote c (burstInput c payload) a t = burstWritesTo a t := by
  unfold burstWritesTo
  rw [← burst_write_trace c payload t]
  unfold writeCommand
  cases he : writeEnable (writeTrace c (burstInput c payload) t) <;> simp [wrote, he]

/-- Each retained address is written exactly once in the productive history. -/
theorem burst_wrote_schedule (c : Config) (payload : Nat → Payload c.laneBits)
    (a : Fin 10) (t : Nat) :
    wrote c (burstInput c payload) a.val t = decide (t = burstWriteClock a) := by
  rw [burst_wrote_projection, burst_writes_to_clock]

/-- Latest-write identity is derived from the input witness's command trace;
there is no memory-correctness or desired-output hypothesis. -/
theorem burst_latest_write (c : Config) (payload : Nat → Payload c.laneBits)
    (a : Fin 10) (t : Nat) :
    lastWrite c (burstInput c payload) a.val t =
      if burstWriteClock a < t then some (burstWriteClock a) else none := by
  induction t with
  | zero => simp [lastWrite]
  | succ t ih =>
    simp only [lastWrite]
    rw [burst_wrote_schedule, ih]
    by_cases he : t = burstWriteClock a
    · subst t
      simp
    · have hi : (burstWriteClock a < t + 1) ↔ burstWriteClock a < t := by omega
      simp [he, hi]

private theorem burst_triangle_at_write (c : Config) (payload : Nat → Payload c.laneBits)
    (a : Fin 10) :
    lastTriangle (writeTrace c (burstInput c payload) (burstWriteClock a)) = burstConjugated a := by
  have h := burst_write_trace c payload (burstWriteClock a)
  rw [burst_write_clock_spec a] at h
  unfold writeCommand at h
  cases he : writeEnable (writeTrace c (burstInput c payload) (burstWriteClock a))
  · simp [he] at h
  · have hp :
        (writeAddress (writeTrace c (burstInput c payload) (burstWriteClock a)),
          lastTriangle (writeTrace c (burstInput c payload) (burstWriteClock a))) =
          (a.val, burstConjugated a) := by simpa [he] using h
    exact congrArg Prod.snd hp

def burstReadElement (c : Config) (j : Fin (readWordCount c)) : Fin 10 :=
  ⟨j.val / c.demux.factor,
    (Nat.div_lt_iff_lt_mul (demux_factor_positive c.demux)).2 j.isLt⟩

def burstReadClock (c : Config) (j : Fin (readWordCount c)) : Nat :=
  13 + (j.val * readPeriod c + c.shipDelay)

theorem burst_write_before_read (c : Config) (j : Fin (readWordCount c)) :
    burstWriteClock (burstReadElement c j) < burstReadClock c j := by
  have hw := (burst_write_clock_bounds (burstReadElement c j)).2.1
  have ha : (burstReadElement c j).val ≤ j.val := Nat.div_le_self _ _
  have hp : j.val ≤ j.val * readPeriod c := by
    simp only [readPeriod, Nat.mul_add, Nat.mul_one]
    omega
  unfold burstReadClock
  omega

private theorem burst_selected_address (c : Config) (payload : Nat → Payload c.laneBits)
    (j : Fin (readWordCount c)) :
    (readTrace c (burstInput c payload) (burstReadClock c j)).address = j.val :=
  burst_read_identity c payload j.val j.isLt

/-- Shipping reads are in range and cannot collide with a simultaneous write.
The proof uses exact latest-write times, not a collision-free assumption. -/
theorem burst_selected_readable (c : Config) (payload : Nat → Payload c.laneBits)
    (j : Fin (readWordCount c)) : readable c (burstInput c payload) (burstReadClock c j) = true := by
  have htime := burst_write_before_read c j
  have hw : wrote c (burstInput c payload) (j.val / c.demux.factor) (burstReadClock c j) = false := by
    change wrote c (burstInput c payload) (burstReadElement c j).val (burstReadClock c j) = false
    rw [burst_wrote_schedule]
    simp [show burstReadClock c j ≠ burstWriteClock (burstReadElement c j) by omega]
  have hcollision :
      (writeEnable (writeTrace c (burstInput c payload) (burstReadClock c j)) &&
        decide (j.val / c.demux.factor = writeAddress
          (writeTrace c (burstInput c payload) (burstReadClock c j)))) = false := by
    simpa only [wrote, eq_comm] using hw
  have hbound : j.val < 11 * c.demux.factor := by
    have hj := j.isLt
    have hp := demux_factor_positive c.demux
    unfold readWordCount at hj
    omega
  unfold readable
  rw [burst_selected_address, hcollision]
  simp [hbound]

private theorem burst_selected_last_write (c : Config) (payload : Nat → Payload c.laneBits)
    (j : Fin (readWordCount c)) :
    lastWrite c (burstInput c payload) (j.val / c.demux.factor) (burstReadClock c j) =
      some (burstWriteClock (burstReadElement c j)) := by
  change lastWrite c (burstInput c payload) (burstReadElement c j).val (burstReadClock c j) = _
  rw [burst_latest_write, ite_eq_left (burst_write_before_read c j)]

private theorem burst_aligned_origin (a : Fin 10) :
    alignedOrigin (burstWriteClock a) = some (burstWriteClock a - 2) := by
  have hb := (burst_write_clock_bounds a).1
  have he : burstWriteClock a = (burstWriteClock a - 2) + 2 := by omega
  conv => lhs; rw [he]
  rfl

private theorem burst_aligned_payload (c : Config) (payload : Nat → Payload c.laneBits)
    (a : Fin 10) :
    alignedInput c (burstInput c payload) (burstWriteClock a) = payload (burstWriteClock a - 2) := by
  have hb := (burst_write_clock_bounds a).1
  have he : burstWriteClock a = (burstWriteClock a - 2) + 2 := by omega
  conv => lhs; rw [he]
  rfl

private theorem burst_expected_writer (c : Config) (payload : Nat → Payload c.laneBits)
    (j : Fin (readWordCount c)) :
    expectedWriter c (burstInput c payload) j.val (burstReadClock c j) =
      some ⟨burstWriteClock (burstReadElement c j) - 2, burstConjugated (burstReadElement c j)⟩ := by
  simp only [expectedWriter, burst_selected_last_write, Option.bind_some]
  rw [burst_aligned_origin, burst_triangle_at_write]
  rfl

private theorem burst_expected_numerator (c : Config) (image : InitialMemory c)
    (payload : Nat → Payload c.laneBits) (j : Fin (readWordCount c)) (lane : Fin c.groupLanes) :
    expectedNumerator c image (burstInput c payload) j.val (burstReadClock c j) lane =
      numericLaneSpec (burstConjugated (burstReadElement c j))
        (payload (burstWriteClock (burstReadElement c j) - 2)) (groupSource c j.val lane) := by
  simp only [expectedNumerator, burst_selected_last_write]
  rw [burst_triangle_at_write, burst_aligned_payload]

theorem burst_sync_after_start (c : Config) (image : InitialMemory c)
    (payload : Nat → Payload c.laneBits) (t : Nat) :
    (executeWith c image (burstInput c payload) (13 + t + 2)).syncOut = false := by
  rw [(public_latency_exact c image _ _).2.2, burst_restart_quiet, Bool.false_and]

/-- Principal nonvacuity theorem: every retained scalar group is actually
produced with valid asserted, its unique input clock, correct conjugation/order,
and independent signed arithmetic. Initial memory and equal payloads cannot
supply a vacuous witness. All internal scheduling/collision obligations close. -/
theorem useful_burst_complete_delivery (c : Config) (image : InitialMemory c)
    (payload : Nat → Payload c.laneBits) (j : Fin (readWordCount c)) :
    ∃ s,
      (executeWith c image (burstInput c payload) (burstReadClock c j + 2)).accOut = some s ∧
      (executeWith c image (burstInput c payload) (burstReadClock c j + 2)).validOut = true ∧
      (executeWith c image (burstInput c payload) (burstReadClock c j + 2)).syncOut = false ∧
      s.writer = some ⟨burstWriteClock (burstReadElement c j) - 2,
        burstConjugated (burstReadElement c j)⟩ ∧
      s.subword = j.val % c.demux.factor ∧
      ∀ lane, (s.lanes lane).toInt =
        numericLaneSpec (burstConjugated (burstReadElement c j))
          (payload (burstWriteClock (burstReadElement c j) - 2)) (groupSource c j.val lane) := by
  have hread := burst_selected_readable c payload j
  have hcontract := complete_output_contract c image (burstInput c payload) (burstReadClock c j)
  have hvalid : readFire (familyReadConfig c)
      (readTrace c (burstInput c payload) (burstReadClock c j)) = true :=
    (burst_read_schedule c payload (j.val * readPeriod c + c.shipDelay)).2 ⟨j.val, j.isLt, rfl⟩
  have hv := (public_latency_exact c image (burstInput c payload) (burstReadClock c j)).2.1
  rw [hvalid, burstReadClock, burst_armed, Bool.true_and] at hv
  cases he : (executeWith c image (burstInput c payload) (burstReadClock c j + 2)).accOut with
  | none =>
    have hf := hcontract.1.mp (by simp [he])
    rw [hread] at hf
    cases hf
  | some s =>
    have hs := hcontract.2.1 s (by simp [he])
    rw [burst_selected_address] at hs
    refine ⟨s, by simp, hv, burst_sync_after_start c image payload _, ?_, hs.2.1, ?_⟩
    · exact hs.1.trans (burst_expected_writer c payload j)
    · intro lane
      exact (hs.2.2 lane).trans (burst_expected_numerator c image payload j lane)

/-- The same twelve valid events, with one empty clock inserted before the
third event. The external window remains high, so pulse extension cannot be
responsible for the changed write schedule. -/
def stalledBurstControls (t : Nat) : WriteInput :=
  ⟨decide (1 ≤ t ∧ t ≤ 13 ∧ t ≠ 3), false, true⟩

def stalledBurstInput (c : Config) (payload : Nat → Payload c.laneBits)
    (t : Nat) : Input c :=
  { acc := payload t, valid := (stalledBurstControls t).valid,
    sync := false, winValid := true }

/-- A real external input history reaches tap two without delayed valid and
then wraps the tap without advancing the line. Contiguous valid input instead
advances the line. This is a reachable defect, not an arbitrary-state premise. -/
theorem stalled_burst_reachable_wrap (payload : Nat → Payload defaultConfig.laneBits) :
    (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 4).tap = 2 ∧
    (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 4).line = 0 ∧
    (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 4).validDelay = false ∧
    (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 5).tap = 0 ∧
    (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 5).line = 0 ∧
    (writeTrace defaultConfig (burstInput defaultConfig payload) 5).line = 1 := by
  change
    (writeState (familyWriteConfig defaultConfig) stalledBurstControls 4).tap = 2 ∧
    (writeState (familyWriteConfig defaultConfig) stalledBurstControls 4).line = 0 ∧
    (writeState (familyWriteConfig defaultConfig) stalledBurstControls 4).validDelay = false ∧
    (writeState (familyWriteConfig defaultConfig) stalledBurstControls 5).tap = 0 ∧
    (writeState (familyWriteConfig defaultConfig) stalledBurstControls 5).line = 0 ∧
    (writeState (familyWriteConfig defaultConfig) burstControls 5).line = 1
  decide

/-- Event number two (the third valid event) writes address zero in the
contiguous burst. Inserting the single stall moves its raw input clock from
three to four and causes it to be blanked at clock six. The ghost input clocks
remain distinct even if every supplied payload happens to be equal. -/
theorem stalled_burst_loses_third_event (image : InitialMemory defaultConfig)
    (payload : Nat → Payload defaultConfig.laneBits) :
    writeCommand (writeTrace defaultConfig (burstInput defaultConfig payload) 5) =
      some (0, false) ∧
    (pendingCell defaultConfig
      (state defaultConfig image (burstInput defaultConfig payload) 5)).writer =
      some ⟨3, false⟩ ∧
    (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 6).validDelay2 = true ∧
    blankWrite (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 6) = true ∧
    writeCommand (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 6) = none ∧
    (pendingCell defaultConfig
      (state defaultConfig image (stalledBurstInput defaultConfig payload) 6)).writer =
      some ⟨4, true⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change writeCommand (writeState (familyWriteConfig defaultConfig) burstControls 5) = some (0, false)
    decide
  · rw [pending_cell_correct]
    rfl
  · change (writeState (familyWriteConfig defaultConfig) stalledBurstControls 6).validDelay2 = true
    decide
  · change blankWrite (writeState (familyWriteConfig defaultConfig) stalledBurstControls 6) = true
    decide
  · change writeCommand (writeState (familyWriteConfig defaultConfig) stalledBurstControls 6) = none
    decide
  · rw [pending_cell_correct]
    have htriangle : lastTriangle
        (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 6) = true := by
      change lastTriangle (writeState (familyWriteConfig defaultConfig) stalledBurstControls 6) = true
      decide
    change some (Writer.mk 4
      (lastTriangle (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 6))) = _
    rw [htriangle]

/-- The next valid event, at raw clock five, is conjugated and overwrites the
earlier conjugated event at address nine. The theorem observes actual stored
writer identities before and after that overwrite, for every initial image. -/
theorem stalled_burst_overwrites_conjugate (image : InitialMemory defaultConfig)
    (payload : Nat → Payload defaultConfig.laneBits) :
    writeCommand (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 4) =
      some (9, true) ∧
    writeCommand (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 7) =
      some (9, true) ∧
    ((state defaultConfig image (stalledBurstInput defaultConfig payload) 5).memory 9).writer =
      some ⟨2, true⟩ ∧
    ((state defaultConfig image (stalledBurstInput defaultConfig payload) 8).memory 9).writer =
      some ⟨5, true⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change writeCommand (writeState (familyWriteConfig defaultConfig) stalledBurstControls 4) = some (9, true)
    decide
  · change writeCommand (writeState (familyWriteConfig defaultConfig) stalledBurstControls 7) = some (9, true)
    decide
  · rw [memory_history]
    rfl
  · rw [memory_history]
    have hw : wrote defaultConfig (stalledBurstInput defaultConfig payload) 9 7 = true := by
      change (writeEnable (writeState (familyWriteConfig defaultConfig) stalledBurstControls 7) &&
        decide (writeAddress (writeState (familyWriteConfig defaultConfig) stalledBurstControls 7) = 9)) = true
      decide
    have hl : lastWrite defaultConfig (stalledBurstInput defaultConfig payload) 9 8 = some 7 := by
      rw [lastWrite, hw]
      rfl
    have htriangle : lastTriangle
        (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 7) = true := by
      change lastTriangle (writeState (familyWriteConfig defaultConfig) stalledBurstControls 7) = true
      decide
    simp only [memorySpec, hl]
    change some (Writer.mk 5
      (lastTriangle (writeTrace defaultConfig (stalledBurstInput defaultConfig payload) 7))) = _
    rw [htriangle]

end Casper.Blocks.XengDescramble4Ant
