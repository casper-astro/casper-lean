import CasperLean.Blocks.PktBufModel

/-!
Productive and distinguishing control histories of the source-directed model.
All concrete calculations use Lean kernel reduction. The two larger negative
histories identify accepted input events, not merely equal numerical payloads.
These results preserve source behavior; they do not repair the packet buffer.
-/

namespace Casper.PktBuf.Witnesses

def serviceIdle : Input := { ack := true }

def smallConfig : Config := ⟨2, 1, 64, 32⟩

def roomyConfig : Config := ⟨3, 2, 64, 32⟩

def leakConfig : Config := ⟨2, 2, 64, 32⟩

def productiveInput : Nat → Input
  | 3 => { payload := 11, valid := true, ip := 101, ack := true }
  | 4 => { payload := 12, valid := true, ip := 101, ack := true }
  | 5 => { payload := 13, valid := true, ip := 101, eof := true, ack := true }
  | _ => serviceIdle

def discardedThenGoodInput : Nat → Input
  | 3 => { payload := 11, valid := true, ip := 101, ack := true }
  | 4 => { payload := 12, valid := true, ip := 101, ack := true }
  | 5 => { payload := 13, valid := true, ip := 101, eof := true, discard := true, ack := true }
  | 9 => { payload := 21, valid := true, ip := 202, ack := true }
  | 10 => { payload := 22, valid := true, ip := 202, ack := true }
  | 11 => { payload := 23, valid := true, ip := 202, eof := true, ack := true }
  | _ => serviceIdle

def uncommittedInput : Nat → Input
  | 3 => { payload := 11, valid := true, ip := 101, ack := true }
  | 4 => { payload := 12, valid := true, ip := 101, ack := true }
  | 5 => { payload := 13, valid := true, ip := 101, ack := true }
  | 6 => { payload := 14, valid := true, ip := 101, ack := true }
  | _ => serviceIdle

/-- Two three-word packets are buffered, followed by an ACK pulse of length two.
The source warning excludes this service schedule from its intended packet use;
the executable model nevertheless represents it and exposes its consequence. -/
def stalledInput : Nat → Input
  | 3 => { payload := 11, valid := true, ip := 101 }
  | 4 => { payload := 12, valid := true, ip := 101 }
  | 5 => { payload := 13, valid := true, ip := 101, eof := true }
  | 6 => { payload := 14, valid := true, ip := 202 }
  | 7 => { payload := 15, valid := true, ip := 202 }
  | 8 => { payload := 16, valid := true, ip := 202, eof := true }
  | 12 => serviceIdle
  | 13 => serviceIdle
  | _ => {}

/-- A physical observation together with its two independent input-event tags. -/
def observedWord (o : Output) : Nat × Bool × Nat × Bool × Option Nat × Option Nat :=
  (o.data, o.valid, o.ip, o.eof, o.dataOrigin, o.headerOrigin)

theorem witness_configs_supported :
    Supported smallConfig ∧ Supported roomyConfig ∧ Supported leakConfig := by
  simp [Supported, smallConfig, roomyConfig, leakConfig]

/-- This is the named zero-startup convention, not a vendor reset assertion. -/
theorem zero_startup_valid (c : Config) (i : Input) :
    (observe c (initial zeroStartup) i).valid = true := by
  rfl

theorem idle_clears_startup_valid :
    (outputAt smallConfig zeroStartup (fun _ => serviceIdle) 1).valid = false := by
  decide

/-- A legal productive witness uses three distinct data origins and one EOF
header origin. The fourth observation proves the drain boundary explicitly. -/
theorem productive_three_word_packet :
    observedWord (outputAt smallConfig zeroStartup productiveInput 8) =
      (11, true, 101, false, some 3, some 5) ∧
    observedWord (outputAt smallConfig zeroStartup productiveInput 9) =
      (12, true, 101, false, some 4, some 5) ∧
    observedWord (outputAt smallConfig zeroStartup productiveInput 10) =
      (13, true, 101, true, some 5, some 5) ∧
    (outputAt smallConfig zeroStartup productiveInput 11).valid = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Discard is absent from the parent header gate but present in the data
rollback commit gate. No assumption about the desired output behavior is used. -/
theorem simultaneous_discard_splits_commit (c : Config) (tick : Nat)
    (s : State) (i : Input) (hv : i.valid = true) (he : i.eof = true)
    (hd : i.discard = true) (hdf : dataFull c s = false)
    (hhf : headerFull c s = false) :
    (step c tick s i).dataWrite.pendingCommit = false ∧
    (step c tick s i).headerWrite.pendingCommit = true := by
  simp [step, rollbackStep, dataSignals, headerSignals, headerCommit,
    hv, he, hd, hdf, hhf]

theorem discard_without_write_cannot_rewind (capacity : Nat) (s : Rollback)
    (commit : Bool) :
    (rollbackStep capacity s commit true false).write = s.write := by
  rfl

theorem previous_commit_inhibits_rollback (capacity : Nat) (s : Rollback)
    (commit : Bool) (hp : s.pendingCommit = true) :
    (rollbackStep capacity s commit true true).write = wrap capacity (s.write + 1) := by
  simp [rollbackStep, hp]

/-- Header fullness never feeds the public data acknowledgement gate. -/
theorem header_backpressure_not_reflected_in_data_ack (c : Config) (s : State)
    (i : Input) (hv : i.valid = true) (hdf : dataFull c s = false)
    (hhf : headerFull c s = true) :
    (observe c s i).ackIn = true ∧ (headerSignals c s i).writeAck = false := by
  simp [observe, dataSignals, headerSignals, hv, hdf, hhf]

theorem discarded_packet_leaves_committed_header :
    (stateAt roomyConfig zeroStartup discardedThenGoodInput 7).dataWrite.committed = 0 ∧
    (stateAt roomyConfig zeroStartup discardedThenGoodInput 7).headerWrite.committed = 1 := by
  decide

/-- Both packets have three words, ACK stays true, and all six input events are
accepted. The later packet is nevertheless paired with the discarded IP. -/
theorem discard_mislabels_following_packet :
    (outputAt roomyConfig zeroStartup discardedThenGoodInput 3).ackIn = true ∧
    (outputAt roomyConfig zeroStartup discardedThenGoodInput 4).ackIn = true ∧
    (outputAt roomyConfig zeroStartup discardedThenGoodInput 5).ackIn = true ∧
    (outputAt roomyConfig zeroStartup discardedThenGoodInput 9).ackIn = true ∧
    (outputAt roomyConfig zeroStartup discardedThenGoodInput 10).ackIn = true ∧
    (outputAt roomyConfig zeroStartup discardedThenGoodInput 11).ackIn = true ∧
    observedWord (outputAt roomyConfig zeroStartup discardedThenGoodInput 14) =
      (21, true, 101, false, some 9, some 5) ∧
    observedWord (outputAt roomyConfig zeroStartup discardedThenGoodInput 15) =
      (22, true, 101, false, some 10, some 5) ∧
    observedWord (outputAt roomyConfig zeroStartup discardedThenGoodInput 16) =
      (23, true, 101, true, some 11, some 5) ∧
    (discardedThenGoodInput 9).ip ≠
      (outputAt roomyConfig zeroStartup discardedThenGoodInput 14).ip := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem uncommitted_input_has_no_eof (n : Nat) : (uncommittedInput n).eof = false := by
  unfold uncommittedInput
  split <;> rfl

theorem full_pending_overrides_empty :
    (stateAt leakConfig zeroStartup uncommittedInput 7).dataWrite.committed = 0 ∧
    (stateAt leakConfig zeroStartup uncommittedInput 7).dataRead = 0 ∧
    dataFull leakConfig (stateAt leakConfig zeroStartup uncommittedInput 7) = true ∧
    dataEmpty leakConfig (stateAt leakConfig zeroStartup uncommittedInput 7) = false := by
  decide

/-- The same accepted input event, not just an equal word, appears twice. -/
theorem uncommitted_event_leaks_and_duplicates :
    (outputAt leakConfig zeroStartup uncommittedInput 3).ackIn = true ∧
    observedWord (outputAt leakConfig zeroStartup uncommittedInput 8) =
      (11, true, 0, false, some 3, none) ∧
    observedWord (outputAt leakConfig zeroStartup uncommittedInput 12) =
      (11, true, 0, false, some 3, none) ∧
    (stateAt leakConfig zeroStartup uncommittedInput 12).dataWrite.committed = 0 ∧
    (uncommittedInput 8).ack = true ∧ (uncommittedInput 12).ack = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Even the weak property that some EOF precedes every valid output is false
after the startup interval. This is stronger than an initial-value objection. -/
theorem eof_before_valid_claim_is_false :
    ¬ (∀ n, 1 ≤ n →
      (outputAt leakConfig zeroStartup uncommittedInput n).valid = true →
      ∃ t, t < n ∧ (uncommittedInput t).eof = true) := by
  intro h
  have hv : (outputAt leakConfig zeroStartup uncommittedInput 8).valid = true := by
    decide
  obtain ⟨t, _, ht⟩ := h 8 (by decide) hv
  rw [uncommitted_input_has_no_eof t] at ht
  cases ht

/-- A delivery convention requiring both valid and ACK does not rescue this
identity failure: the same origin is present at two serviced cycles. -/
theorem serviced_origin_uniqueness_claim_is_false :
    ¬ (∀ n m origin,
      (outputAt leakConfig zeroStartup uncommittedInput n).valid = true →
      (outputAt leakConfig zeroStartup uncommittedInput m).valid = true →
      (uncommittedInput n).ack = true → (uncommittedInput m).ack = true →
      (outputAt leakConfig zeroStartup uncommittedInput n).dataOrigin = some origin →
      (outputAt leakConfig zeroStartup uncommittedInput m).dataOrigin = some origin →
      n = m) := by
  intro h
  have heq : (8 : Nat) = 12 := h 8 12 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  omega

/-- The overflow output is a full level and can assert without an input write. -/
theorem overflow_is_not_attempted_write_error :
    (uncommittedInput 7).valid = false ∧
    (outputAt leakConfig zeroStartup uncommittedInput 7).bufferOverflow = true ∧
    (outputAt leakConfig zeroStartup uncommittedInput 7).ackIn = false := by
  decide

/-- Header advancement sees a raw EOF during the FWFT suppression bubble. -/
theorem raw_eof_fetches_header_during_invalid_stall :
    (stalledInput 15).ack = false ∧
    (outputAt roomyConfig zeroStartup stalledInput 15).valid = false ∧
    (outputAt roomyConfig zeroStartup stalledInput 15).eof = true ∧
    (stateAt roomyConfig zeroStartup stalledInput 15).headerRead = 0 ∧
    (stateAt roomyConfig zeroStartup stalledInput 16).headerRead = 1 ∧
    observedWord (outputAt roomyConfig zeroStartup stalledInput 17) =
      (12, true, 202, false, some 4, some 8) := by
  decide

/-- Widening the inherited payload moves concatenated EOF away from bit64. -/
theorem wider_payload_aliases_eof :
    let c : Config := ⟨3, 2, 65, 32⟩
    let i : Input := { payload := pow2 64, valid := true, eof := false }
    Supported c ∧ eofBit (packedInput c i) = true ∧
      packedInput c i % pow2 64 = 0 := by
  dsimp [Supported]
  decide


theorem serviced_idle_erases_startup (c : Config) (startup : Startup) :
    step c 0 (initial startup) serviceIdle =
      step c 0 (initial zeroStartup) serviceIdle := by
  cases startup with
  | mk dataPending headerPending empty bubble previous almost =>
    cases dataPending <;> cases headerPending <;>
      simp [step, initial, zeroStartup, serviceIdle, rollbackStep,
        dataSignals, headerSignals, dataFull, headerFull, fullNode,
        dataEmpty, headerEmpty, fallingAck, headerCommit, eofBit,
        nextDataRead, nextDataMemory, nextHeaderMemory,
        nextRewindRemember, nextRewindBlock]

theorem stateAt_startup_erased (c : Config) (startup : Startup)
    (input : Nat → Input) (hi : input 0 = serviceIdle) (n : Nat) :
    stateAt c startup input (n + 1) = stateAt c zeroStartup input (n + 1) := by
  induction n with
  | zero => simpa only [stateAt, hi] using serviced_idle_erases_startup c startup
  | succ n ih =>
    exact congrArg (fun s => step c (n + 1) s (input (n + 1))) ih

theorem outputAt_startup_erased (c : Config) (startup : Startup)
    (input : Nat → Input) (hi : input 0 = serviceIdle) (n : Nat) :
    outputAt c startup input (n + 1) = outputAt c zeroStartup input (n + 1) := by
  unfold outputAt
  rw [stateAt_startup_erased c startup input hi n]

theorem discard_misassociation_all_startups (startup : Startup) :
    observedWord (outputAt roomyConfig startup discardedThenGoodInput 14) =
      (21, true, 101, false, some 9, some 5) := by
  rw [show outputAt roomyConfig startup discardedThenGoodInput 14 =
      outputAt roomyConfig zeroStartup discardedThenGoodInput 14 from
    outputAt_startup_erased roomyConfig startup discardedThenGoodInput (by rfl) 13]
  decide

theorem duplicate_origin_all_startups (startup : Startup) :
    (outputAt leakConfig startup uncommittedInput 8).dataOrigin = some 3 ∧
    (outputAt leakConfig startup uncommittedInput 12).dataOrigin = some 3 ∧
    (outputAt leakConfig startup uncommittedInput 8).valid = true ∧
    (outputAt leakConfig startup uncommittedInput 12).valid = true := by
  rw [show outputAt leakConfig startup uncommittedInput 8 =
      outputAt leakConfig zeroStartup uncommittedInput 8 from
    outputAt_startup_erased leakConfig startup uncommittedInput (by rfl) 7,
    show outputAt leakConfig startup uncommittedInput 12 =
      outputAt leakConfig zeroStartup uncommittedInput 12 from
    outputAt_startup_erased leakConfig startup uncommittedInput (by rfl) 11]
  decide

/-- Header overflow on a two-entry header FIFO. Three two-word packets are presented
on consecutive clocks with ACK high. -/
def headerDropConfig : Config := ⟨3, 1, 64, 32⟩

def headerDropInput : Nat → Input
  | 1 => { payload := 10, valid := true, ip := 101, ack := true }
  | 2 => { payload := 11, valid := true, ip := 101, eof := true, ack := true }
  | 3 => { payload := 20, valid := true, ip := 202, ack := true }
  | 4 => { payload := 21, valid := true, ip := 202, eof := true, ack := true }
  | 5 => { payload := 30, valid := true, ip := 303, ack := true }
  | 6 => { payload := 31, valid := true, ip := 303, eof := true, ack := true }
  | _ => serviceIdle

/-- The header FIFO is full when the third EOF arrives, but the public data ACK stays
high: all six words are accepted, the third header write is refused, IP 303 is lost,
and the third packet's EOF word is labelled with the stale IP 101 of header origin 2. -/
theorem header_overflow_drops_ip :
    Supported headerDropConfig ∧
    (outputAt headerDropConfig zeroStartup headerDropInput 1).ackIn = true ∧
    (outputAt headerDropConfig zeroStartup headerDropInput 2).ackIn = true ∧
    (outputAt headerDropConfig zeroStartup headerDropInput 3).ackIn = true ∧
    (outputAt headerDropConfig zeroStartup headerDropInput 4).ackIn = true ∧
    (outputAt headerDropConfig zeroStartup headerDropInput 5).ackIn = true ∧
    (outputAt headerDropConfig zeroStartup headerDropInput 6).ackIn = true ∧
    headerFull headerDropConfig (stateAt headerDropConfig zeroStartup headerDropInput 6) = true ∧
    dataFull headerDropConfig (stateAt headerDropConfig zeroStartup headerDropInput 6) = false ∧
    (headerSignals headerDropConfig (stateAt headerDropConfig zeroStartup headerDropInput 6)
      (headerDropInput 6)).writeAck = false ∧
    (outputAt headerDropConfig zeroStartup headerDropInput 6).bufferOverflow = true ∧
    observedWord (outputAt headerDropConfig zeroStartup headerDropInput 6) =
      (11, true, 101, true, some 2, some 2) ∧
    observedWord (outputAt headerDropConfig zeroStartup headerDropInput 8) =
      (21, true, 202, true, some 4, some 4) ∧
    observedWord (outputAt headerDropConfig zeroStartup headerDropInput 10) =
      (31, true, 101, true, some 6, some 2) ∧
    (headerDropInput 6).ip = 303 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Supported, headerDropConfig]
  all_goals decide

theorem header_overflow_all_startups (startup : Startup) :
    observedWord (outputAt headerDropConfig startup headerDropInput 10) =
      (31, true, 101, true, some 6, some 2) := by
  rw [show outputAt headerDropConfig startup headerDropInput 10 =
      outputAt headerDropConfig zeroStartup headerDropInput 10 from
    outputAt_startup_erased headerDropConfig startup headerDropInput (by rfl) 9]
  decide

/-- A two-word packet followed immediately by two one-word packets, ACK high. -/
def backToBackInput : Nat → Input
  | 3 => { payload := 11, valid := true, ip := 101, ack := true }
  | 4 => { payload := 12, valid := true, ip := 101, eof := true, ack := true }
  | 5 => { payload := 21, valid := true, ip := 202, eof := true, ack := true }
  | 6 => { payload := 31, valid := true, ip := 303, eof := true, ack := true }
  | _ => serviceIdle

/-- Without any header overflow or discard, the header read pointer lags one packet
behind a back-to-back one-word packet: word 21 (origin 5) is labelled with IP 101 of
header origin 4, and word 31 (origin 6) with IP 202 of header origin 5. -/
theorem back_to_back_one_word_ip_mixup :
    (outputAt roomyConfig zeroStartup backToBackInput 3).ackIn = true ∧
    (outputAt roomyConfig zeroStartup backToBackInput 4).ackIn = true ∧
    (outputAt roomyConfig zeroStartup backToBackInput 5).ackIn = true ∧
    (outputAt roomyConfig zeroStartup backToBackInput 6).ackIn = true ∧
    headerFull roomyConfig (stateAt roomyConfig zeroStartup backToBackInput 3) = false ∧
    headerFull roomyConfig (stateAt roomyConfig zeroStartup backToBackInput 4) = false ∧
    headerFull roomyConfig (stateAt roomyConfig zeroStartup backToBackInput 5) = false ∧
    headerFull roomyConfig (stateAt roomyConfig zeroStartup backToBackInput 6) = false ∧
    observedWord (outputAt roomyConfig zeroStartup backToBackInput 8) =
      (12, true, 101, true, some 4, some 4) ∧
    observedWord (outputAt roomyConfig zeroStartup backToBackInput 9) =
      (21, true, 101, true, some 5, some 4) ∧
    observedWord (outputAt roomyConfig zeroStartup backToBackInput 10) =
      (31, true, 202, true, some 6, some 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem back_to_back_mixup_all_startups (startup : Startup) :
    observedWord (outputAt roomyConfig startup backToBackInput 9) =
      (21, true, 101, true, some 5, some 4) := by
  rw [show outputAt roomyConfig startup backToBackInput 9 =
      outputAt roomyConfig zeroStartup backToBackInput 9 from
    outputAt_startup_erased roomyConfig startup backToBackInput (by rfl) 8]
  decide

end Casper.PktBuf.Witnesses
