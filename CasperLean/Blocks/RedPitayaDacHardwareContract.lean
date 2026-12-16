import CasperLean.Blocks.RedPitayaDacHardware

namespace CasperLean.RedPitayaDac.Hardware

theorem conversion_exact (x : Sample w) :
    (convert x).toNat = (if x.sign then w.half else 0) + (w.half - 1 - x.low.val) ∧
    (convert x).toNat < 2 * w.half := by
  have hx := x.low.isLt
  cases w <;> cases hs : x.sign <;>
    simp_all [convert, Width.half, BitVec.toNat_ofNat] <;> omega

theorem conversion_signed_exact (x : Sample w) :
    ((convert x).toNat : Int) = (w.half : Int) - 1 - signedValue x := by
  rw [(conversion_exact x).1]
  have hx := x.low.isLt
  cases w <;> cases hs : x.sign <;>
    simp_all [signedValue, Width.half] <;> omega

theorem input_word_bounds (x : Sample w) : rawValue x < 2 ^ w.bits := by
  have hx := x.low.isLt
  cases w <;> cases hs : x.sign <;>
    simp_all [rawValue, Width.half, Width.bits] <;> omega

theorem packing_exact (p : Packet) :
    (pack p).toNat = p.q.toNat * 65536 + p.i.toNat ∧
    unpackI (pack p) = p.i ∧ unpackQ (pack p) = p.q := by
  have hi := p.i.isLt
  have hq := p.q.isLt
  have hb : p.q.toNat * 65536 + p.i.toNat < 4294967296 := by
    simp only [Nat.reducePow] at hi hq
    omega
  have hn : (pack p).toNat = p.q.toNat * 65536 + p.i.toNat := by
    simp only [pack, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hb
  refine ⟨hn, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [unpackI, BitVec.toNat_ofNat, hn]
    simp only [Nat.reducePow] at hi hq ⊢
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [unpackQ, BitVec.toNat_ofNat, hn]
    simp only [Nat.reducePow] at hi hq ⊢
    omega

/-- Independent register recurrence: both clock domains use the common
pre-event state.  The delayed read flag is modeled even though it is unused. -/
def WrapperContract (s : Registers) (e : Input w) (o : FifoObservation)
    (t : Nat) (next : Registers) : Prop :=
  next.data = (if dspReset s e then zeroPacket else if e.dspTick then encodePair t e.i e.q else s.data) ∧
  next.valid = (if dspReset s e then false else if e.dspTick then e.valid else s.valid) ∧
  next.readEnable = (if adcReset s e then false else if e.adcTick then !o.empty else s.readEnable) ∧
  next.readEnableD1 = (if adcReset s e then false else if e.adcTick then s.readEnable else s.readEnableD1) ∧
  next.dspSync = (if reset e then {} else if e.dspTick then ⟨s.dspSync.lo, false⟩ else s.dspSync) ∧
  next.adcSync = (if reset e then {} else if e.adcTick then ⟨s.adcSync.lo, false⟩ else s.adcSync)

theorem wrapper_step_contract (t : Nat) (s : Registers) (e : Input w) (o : FifoObservation) :
    WrapperContract s e o t (wrapperStep t s e o) := by
  cases hr : reset e <;> cases hs : s.dspSync.hi <;> cases hs' : s.adcSync.hi <;>
    cases hd : e.dspTick <;> cases ha : e.adcTick <;>
    simp [WrapperContract, wrapperStep, registerInput, registerRead,
      initialRegisters, dspReset, adcReset, resetSyncStep, hr, hs, hs', hd, ha]

theorem wrapper_trace_contract (events : Nat → Input w) (observations : Nat → FifoObservation) :
    wrapperRun events observations 0 = initialRegisters ∧
    ∀ n, WrapperContract (wrapperRun events observations n) (events n)
      (observations n) n (wrapperRun events observations (n + 1)) := by
  exact ⟨rfl, fun n => wrapper_step_contract n _ _ _⟩

theorem wrapper_contract_unique (s : Registers) (e : Input w) (o : FifoObservation)
    (t : Nat) (a b : Registers) (ha : WrapperContract s e o t a)
    (hb : WrapperContract s e o t b) : a = b := by
  cases a
  cases b
  simp only [WrapperContract] at ha hb
  rcases ha with ⟨ha₁, ha₂, ha₃, ha₄, ha₅, ha₆⟩
  rcases hb with ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩
  simp_all

theorem reset_priority (t : Nat) (s : Registers) (e : Input w) (o : FifoObservation)
    (h : reset e = true) :
    wrapperStep t s e o = initialRegisters ∧
    (fifoPins s e o).writeEnable = false := by
  simp [wrapperStep, registerInput, registerRead, fifoPins, dspReset, adcReset, resetSyncStep, initialRegisters, h]

/-- Restated CASPER-023 contract: all local raw/effective reset sources are
explicit, and loss of either board lock drives the named public dsp_rst output.
Both board reset domains then release only through their own two clock edges. -/
theorem reset_sources (s : Registers) (e : Input w) :
    (reset e = true ↔ e.dacReset = true ∨ e.dacReset2 = true ∨ e.dspReset = true) ∧
    (dspReset s e = true ↔ e.dacReset = true ∨ e.dacReset2 = true ∨
      e.dspReset = true ∨ s.dspSync.hi = true) ∧
    (adcReset s e = true ↔ e.dacReset = true ∨ e.dacReset2 = true ∨
      e.dspReset = true ∨ s.adcSync.hi = true) ∧
    publicDspResetBinding = ("dsp_reset_sync", "dsp_clk", "clocks_unlocked", "dsp_rst") ∧
    (∀ board a d, a = false ∨ d = false →
      boardResetOutput board a d "dsp_rst" = some true ∧
      boardResetOutput board a d "adc_rst" = some true) ∧
    (∀ board,
      boardDspReset (infrastructureResetStep
        (infrastructureResetStep board true true true false) true true true false) true true = false ∧
      boardAdcReset (infrastructureResetStep
        (infrastructureResetStep board true true false true) true true false true) true true = false) := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp [reset, Bool.or_eq_true, or_assoc]
  · simp [dspReset, reset, Bool.or_eq_true, or_assoc]
  · simp [adcReset, reset, Bool.or_eq_true, or_assoc]
  · intro board a d h
    rcases h with h | h <;>
      simp [boardResetOutput, boardDspReset, boardAdcReset, clocksUnlocked, h]
  · intro board
    simp [boardDspReset, boardAdcReset, infrastructureResetStep, clocksUnlocked, resetSyncStep]

/-- The previously undriven public net now carries the lock-derived reset. -/
theorem board_dsp_reset_driven (board : InfrastructureResetSync) (a d : Bool) :
    boardResetOutput board a d "dsp_rst" = some (clocksUnlocked a d || board.dsp.hi) ∧
    boardResetBindings =
      [("dsp_rst", "sys_rst"), ("adc_rst", "adc_rst"), ("dac_rst", "dac_rst")] := by
  exact ⟨rfl, rfl⟩

/-- Initial or freshly asserted board reset holds high over the first two
own-domain edges and releases on the third downstream observation. -/
theorem board_reset_release_timing :
    boardDspReset {} true true = true ∧
    boardDspReset (infrastructureResetStep {} true true true false) true true = true ∧
    boardDspReset (infrastructureResetStep
      (infrastructureResetStep {} true true true false) true true true false) true true = false ∧
    boardAdcReset {} true true = true ∧
    boardAdcReset (infrastructureResetStep {} true true false true) true true = true ∧
    boardAdcReset (infrastructureResetStep
      (infrastructureResetStep {} true true false true) true true false true) true true = false := by
  decide

theorem board_lock_loss_async (board : InfrastructureResetSync)
    (a d dspEdge adcEdge : Bool) (h : a = false ∨ d = false) :
    infrastructureResetStep board a d dspEdge adcEdge = ({} : InfrastructureResetSync) ∧
    boardResetOutput board a d "dsp_rst" = some true ∧
    boardResetOutput board a d "adc_rst" = some true ∧
    boardResetOutput board a d "dac_rst" = some true := by
  rcases h with h | h <;>
    simp [infrastructureResetStep, boardResetOutput, boardDspReset, boardAdcReset,
      boardDacReset, clocksUnlocked, resetSyncStep, h]

theorem fifo_pin_contract (s : Registers) (e : Input w) (o : FifoObservation) :
    (fifoPins s e o).data = pack s.data ∧
    (fifoPins s e o).writeEnable = (s.valid && !(dspReset s e) && !o.full) ∧
    (fifoPins s e o).readEnable = s.readEnable ∧
    (fifoPins s e o).reset = reset e := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem physical_pin_contract (s : Registers) (e : Input w) (o : FifoObservation) :
    (physicalPins s e o).iqClock = ⟨0, 1, .dacPhase, true, false, false⟩ ∧
    (physicalPins s e o).iqWrite = ⟨0, 1, .dac, true, false, false⟩ ∧
    (physicalPins s e o).iqSelect = ⟨0, 1, .adc, true, adcReset s e, false⟩ ∧
    (physicalPins s e o).iqReset =
      ⟨BitVec.ofNat 1 (adcReset s e).toNat, BitVec.ofNat 1 (adcReset s e).toNat,
        .adc, true, false, false⟩ ∧
    (physicalPins s e o).data =
      ⟨BitVec.ofNat w.bits o.data.toNat, BitVec.ofNat w.bits (o.data.toNat / 65536),
        .adc, true, adcReset s e, false⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The two source synchronizers are part of every wrapper transition. -/
theorem wrapper_reset_sync_contract (t : Nat) (s : Registers) (e : Input w)
    (o : FifoObservation) :
    (wrapperStep t s e o).dspSync = resetSyncStep s.dspSync (reset e) e.dspTick ∧
    (wrapperStep t s e o).adcSync = resetSyncStep s.adcSync (reset e) e.adcTick :=
  ⟨rfl, rfl⟩

theorem reset_sync_async_assert (s : ResetSync) (edge : Bool) :
    resetSyncStep s true edge = ({} : ResetSync) := rfl

theorem reset_sync_no_edge (s : ResetSync) : resetSyncStep s false false = s := rfl

theorem reset_sync_two_release_edges (s : ResetSync) :
    resetSyncStep (resetSyncStep s false true) false true = releasedSync := rfl

theorem initial_reset_stages :
    initialRegisters.dspSync = ({} : ResetSync) ∧
    initialRegisters.adcSync = ({} : ResetSync) := ⟨rfl, rfl⟩

/-- DSP reset suppresses capture and writes, independently of ADC release. -/
theorem dsp_reset_capture_and_write (t : Nat) (s : Registers) (e : Input w)
    (o : FifoObservation) (hr : dspReset s e = true) :
    (wrapperStep t s e o).data = zeroPacket ∧
    (wrapperStep t s e o).valid = false ∧ (fifoPins s e o).writeEnable = false := by
  have hc := wrapper_step_contract t s e o
  exact ⟨by simpa [hr] using hc.1, by simpa [hr] using hc.2.1,
    by simp [fifoPins, hr]⟩

/-- ADC reset holds the reader and the physical select/data/reset ODDR pins.
The two free-running DAC clock ODDRs remain unchanged. -/
theorem adc_reset_reader_and_pins (t : Nat) (s : Registers) (e : Input w)
    (o : FifoObservation) (hr : adcReset s e = true) :
    (wrapperStep t s e o).readEnable = false ∧
    (wrapperStep t s e o).readEnableD1 = false ∧
    (physicalPins s e o).iqSelect.reset = true ∧
    (physicalPins s e o).data.reset = true ∧
    (physicalPins s e o).iqReset.d1 = 1 ∧ (physicalPins s e o).iqReset.d2 = 1 := by
  have hc := wrapper_step_contract t s e o
  refine ⟨by simpa [hr] using hc.2.2.1, by simpa [hr] using hc.2.2.2.1, ?_⟩
  simp [physicalPins, hr]

/-- Nonblocking timing: the first two DSP release edges still reset the
capture process; the third edge sees reset low. -/
theorem dsp_reset_release_edges (t : Nat) (s : Registers) (o : FifoObservation) (w : Width) :
    let e := { idleInput w with dspTick := true }
    let r := { s with dspSync := ({} : ResetSync) }
    dspReset r e = true ∧ dspReset (wrapperStep t r e o) e = true ∧
    dspReset (wrapperStep (t + 1) (wrapperStep t r e o) e o) e = false := by
  simp [dspReset, wrapperStep, resetSyncStep, reset, idleInput]

/-- The ADC read/output side releases only on its own edges. -/
theorem adc_reset_release_edges (t : Nat) (s : Registers) (o : FifoObservation) (w : Width) :
    let e := { idleInput w with adcTick := true }
    let r := { s with adcSync := ({} : ResetSync) }
    adcReset r e = true ∧ adcReset (wrapperStep t r e o) e = true ∧
    adcReset (wrapperStep (t + 1) (wrapperStep t r e o) e o) e = false := by
  simp [adcReset, wrapperStep, resetSyncStep, reset, idleInput]

theorem unused_delayed_read (s : Registers) (e : Input w) (o : FifoObservation) (v : Bool) :
    fifoPins {s with readEnableD1 := v} e o = fifoPins s e o := by
  rfl

theorem remainder_length_le (q : Queue) (r : Request) :
    (remainder q r).length ≤ q.pending.length := by
  cases hr : r.read <;> cases hp : q.pending <;> simp [remainder, hr, hp]

theorem fifo_capacity (q : Queue) (r : Request) (h : q.pending.length ≤ 512) :
    (fifoStep q r).state.pending.length ≤ 512 := by
  by_cases hr : r.reset = true
  · simp [fifoStep, hr, initialQueue]
  · have hl := remainder_length_le q r
    by_cases hc : q.pending.length < 512
    · have hw : r.write.toList.length ≤ 1 := by cases r.write <;> simp
      simpa only [fifoStep, hr, Bool.false_eq_true, ↓reduceIte, admissible, hc, List.length_append] using
        (show (remainder q r).length + r.write.toList.length ≤ 512 by omega)
    · simpa [fifoStep, hr, admissible, hc] using Nat.le_trans hl h

/-- Retired items are deliveries on ordinary events and explicit discards on
reset.  Thus this equality preserves identity and ordering while exposing
reset flushing rather than claiming that reset loses nothing. -/
theorem fifo_conservation (q : Queue) (r : Request) :
    (fifoStep q r).retired ++ (fifoStep q r).state.pending =
      q.pending ++ (fifoStep q r).accepted.toList := by
  cases hr : r.reset <;> cases hd : r.read <;> cases hp : q.pending <;>
    simp [fifoStep, hr, readHead, remainder, hd, hp, initialQueue]

theorem fifo_trace_conservation (initial : Queue) (requests : Nat → Request) (n : Nat) :
    (fifoTrace initial requests n).retired ++ (fifoTrace initial requests n).state.pending =
      initial.pending ++ (fifoTrace initial requests n).accepted := by
  induction n with
  | zero => simp [fifoTrace]
  | succ n ih =>
    simp only [fifoTrace, queueTraceStep]
    rw [List.append_assoc, fifo_conservation, ← List.append_assoc, ih, List.append_assoc]

theorem fifo_reset_flush (q : Queue) (r : Request) (h : r.reset = true) :
    fifoStep q r = ⟨initialQueue, none, none, q.pending⟩ := by
  simp [fifoStep, h]

theorem fifo_full_rejects (q : Queue) (r : Request) (h : 512 ≤ q.pending.length) :
    (fifoStep q r).accepted = none := by
  have hc : ¬ q.pending.length < 512 := by omega
  cases hr : r.reset <;> simp [fifoStep, hr, admissible, hc]

theorem fifo_empty_holds (q : Queue) (r : Request) (hn : q.pending = [])
    (hr : r.reset = false) :
    (fifoStep q r).delivered = none ∧ (fifoStep q r).state.output = q.output := by
  cases hd : r.read <;> simp [fifoStep, hr, readHead, hd, hn, holdOutput]

theorem fifo_head_delivery (q : Queue) (r : Request) (p : Packet) (tail : List Packet)
    (hq : q.pending = p :: tail) (hr : r.reset = false) (hd : r.read = true) :
    (fifoStep q r).delivered = some p ∧
    (fifoStep q r).state.pending = tail ++ (admissible q r).toList ∧
    (fifoStep q r).state.output = some p := by
  simp [fifoStep, hr, readHead, remainder, hd, hq, holdOutput]

/-- Independent public queue recurrence.  Reset clears the held output;
ordinary empty reads preserve it, and admissions use pre-event capacity. -/
def QueueContract (q : Queue) (r : Request) (next : Queue) : Prop :=
  next.pending =
    (if r.reset then [] else
      (if r.read then q.pending.tail else q.pending) ++
        (if q.pending.length < 512 then r.write else none).toList) ∧
  next.output =
    (if r.reset then none else
      if r.read then
        match q.pending with
        | [] => q.output
        | p :: _ => some p
      else q.output)

theorem fifo_step_contract (q : Queue) (r : Request) :
    QueueContract q r (fifoStep q r).state := by
  cases hr : r.reset <;> cases hd : r.read <;> cases hp : q.pending <;>
    simp [QueueContract, fifoStep, hr, hd, hp, remainder, readHead,
      holdOutput, initialQueue, admissible]

def SystemContract (t : Nat) (s : SystemState) (e : Input w) (next : SystemState) : Prop :=
  WrapperContract s.registers e (observe s.queue) t next.registers ∧
  QueueContract s.queue (systemRequest s e) next.queue

theorem system_step_contract (t : Nat) (s : SystemState) (e : Input w) :
    SystemContract t s e (systemStep t s e) := by
  exact ⟨wrapper_step_contract _ _ _ _, fifo_step_contract _ _⟩

/-- Exact old-state FIFO request: the FIFO uses raw reset, its write port is
gated by effective DSP reset, and its read port is the old read register. -/
theorem system_request_contract (s : SystemState) (e : Input w) :
    (systemRequest s e).reset = reset e ∧
    (systemRequest s e).write =
      (if e.dspTick && (s.registers.valid && !(dspReset s.registers e) &&
          !decide (512 ≤ s.queue.pending.length)) then some s.registers.data else none) ∧
    (systemRequest s e).read = (e.adcTick && s.registers.readEnable) := ⟨rfl, rfl, rfl⟩

/-- Exact Python/xsg reset routing for both supported Red Pitaya clock sources. -/
theorem board_input_reset_bindings (board : InfrastructureResetSync) (a d : Bool)
    (clock : PlatformClock) (e : Input w) :
    (boardResetInput board a d clock e).dacReset = e.dacReset ∧
    (boardResetInput board a d clock e).dacReset2 = boardAdcReset board a d ∧
    (boardResetInput board a d clock e).dspReset =
      (match clock with | .sys => boardDspReset board a d | .adc => boardAdcReset board a d) ∧
    userResetSignal .sys = "sys_rst" ∧ userResetSignal .adc = "adc_rst" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Board lock loss reaches the actual composed DAC transition through the
source-wired reset input, for both public clock-source branches and with any
local data, valid, read-enable, and clock-edge combination. -/
theorem board_lock_loss_resets_system (t : Nat) (board : InfrastructureResetSync)
    (s : SystemState) (a d : Bool) (clock : PlatformClock) (e : Input w)
    (h : a = false ∨ d = false) :
    systemStep t s (boardResetInput board a d clock e) = initialSystem := by
  have hr : reset (boardResetInput board a d clock e) = true := by
    rcases h with h | h <;>
      simp [boardResetInput, reset, boardDacReset, boardAdcReset, clocksUnlocked, h]
  have hw := (reset_priority t s.registers (boardResetInput board a d clock e)
    (observe s.queue) hr).1
  have hf := fifo_reset_flush s.queue (systemRequest s (boardResetInput board a d clock e)) hr
  simp only [systemStep, hw, hf]
  rfl

theorem fifo_delivery_member (q : Queue) (r : Request) (p : Packet)
    (h : (fifoStep q r).delivered = some p) : p ∈ q.pending := by
  cases hr : r.reset <;> cases hd : r.read <;> cases hp : q.pending <;>
    simp [fifoStep, hr, readHead, hd, hp] at h ⊢
  all_goals subst p; simp

theorem fifo_pending_origin (q : Queue) (r : Request) (p : Packet)
    (h : p ∈ (fifoStep q r).state.pending) : p ∈ q.pending ∨ r.write = some p := by
  cases hr : r.reset
  · simp only [fifoStep, hr, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
    rcases h with h | h
    · left
      cases hd : r.read <;> cases hp : q.pending <;>
        simp_all [remainder]
    · right
      unfold admissible at h
      split at h
      · simpa using h
      · simp at h
  · simp [fifoStep, hr, initialQueue] at h

theorem serve_shift (initial : Queue) (writes : Nat → Option Packet) (n : Nat) :
    serve initial writes (n + 1) =
      serve (fifoStep initial ⟨false, writes 0, true⟩).state (fun k => writes (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [serve] using
        (congrArg (fun q => (fifoStep q ⟨false, writes (n + 1), true⟩).state) ih)

/-- Every item initially at position `ahead.length` is delivered after that
many preceding service events, even with arbitrary competing writes. -/
theorem fifo_service_progress (ahead : List Packet) (p : Packet) (suffix : List Packet)
    (old : Option Packet) (writes : Nat → Option Packet) :
    (fifoStep (serve ⟨ahead ++ p :: suffix, old⟩ writes ahead.length)
      ⟨false, writes ahead.length, true⟩).delivered = some p := by
  induction ahead generalizing suffix old writes with
  | nil => simp [serve, fifoStep, readHead]
  | cons head ahead ih =>
    let first : Queue := ⟨(head :: ahead) ++ p :: suffix, old⟩
    let added := admissible first ⟨false, writes 0, true⟩
    have hs : (fifoStep first ⟨false, writes 0, true⟩).state =
        ⟨ahead ++ p :: (suffix ++ added.toList), some head⟩ := by
      simp [first, fifoStep, remainder, readHead, holdOutput, added, List.append_assoc]
    change (fifoStep (serve first writes (ahead.length + 1))
      ⟨false, writes (ahead.length + 1), true⟩).delivered = some p
    rw [serve_shift, hs]
    exact ih (suffix ++ added.toList) (some head) (fun k => writes (k + 1))

theorem contributed_mono (events : Nat → Input w) (a b : Nat) (p : Packet)
    (hab : a ≤ b) (h : contributed events a p) : contributed events b p := by
  rcases h with ⟨k, hk, rest⟩
  exact ⟨k, Nat.lt_of_lt_of_le hk hab, rest⟩

theorem system_register_contributor (events : Nat → Input w) (n : Nat)
    (hv : (systemRun events n).registers.valid = true) :
    contributed events n (systemRun events n).registers.data := by
  induction n with
  | zero => simp [systemRun, initialSystem, initialRegisters] at hv
  | succ n ih =>
    have hc := wrapper_step_contract n (systemRun events n).registers (events n)
      (observe (systemRun events n).queue)
    rcases hc with ⟨hdata, hvalid, _⟩
    change (wrapperStep n (systemRun events n).registers (events n)
      (observe (systemRun events n).queue)).valid = true at hv
    change contributed events (n + 1) (wrapperStep n (systemRun events n).registers
      (events n) (observe (systemRun events n).queue)).data
    rw [hdata]
    rw [hvalid] at hv
    cases hr : dspReset (systemRun events n).registers (events n)
    · cases hd : (events n).dspTick
      · simp only [hr, hd, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        exact contributed_mono events n (n + 1) _ (Nat.le_succ n) (ih hv)
      · simp only [hr, hd, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        have hraw : reset (events n) = false := (Bool.or_eq_false_iff.mp hr).1
        exact ⟨n, Nat.lt_succ_self n, hd, hraw, hr, hv, rfl⟩
    · simp [hr] at hv

theorem system_write_registered (s : SystemState) (e : Input w) (p : Packet)
    (h : (systemRequest s e).write = some p) :
    s.registers.valid = true ∧ p = s.registers.data := by
  unfold systemRequest at h
  split at h
  · rename_i hc
    constructor
    · simp_all [fifoPins, Bool.and_eq_true]
    · exact (Option.some.inj h).symm
  · simp at h

theorem system_queue_contributors (events : Nat → Input w) (n : Nat) :
    ∀ p ∈ (systemRun events n).queue.pending, contributed events n p := by
  induction n with
  | zero => simp [systemRun, initialSystem, initialQueue]
  | succ n ih =>
    intro p hp
    have ho := fifo_pending_origin (systemRun events n).queue
      (systemRequest (systemRun events n) (events n)) p hp
    rcases ho with hold | hwrite
    · exact contributed_mono events n (n + 1) p (Nat.le_succ n) (ih p hold)
    · rcases system_write_registered (systemRun events n) (events n) p hwrite with ⟨hv, he⟩
      rw [he]
      exact contributed_mono events n (n + 1) _ (Nat.le_succ n)
        (system_register_contributor events n hv)

/-- No delivered identity is invented: it comes from an earlier enabled valid
DSP capture, with the exact two independently encoded source lanes. -/
theorem system_delivery_contributor (events : Nat → Input w) (n : Nat) (p : Packet)
    (h : (fifoStep (systemRun events n).queue
      (systemRequest (systemRun events n) (events n))).delivered = some p) :
    contributed events n p := by
  exact system_queue_contributors events n p (fifo_delivery_member _ _ p h)

def systemRequests (events : Nat → Input w) (n : Nat) : Request :=
  systemRequest (systemRun events n) (events n)

theorem system_fifo_correspondence (events : Nat → Input w) (n : Nat) :
    (fifoTrace initialQueue (systemRequests events) n).state = (systemRun events n).queue := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fifoTrace, queueTraceStep, systemRun, systemStep, systemRequests, ih]

theorem system_conservation (events : Nat → Input w) (n : Nat) :
    (fifoTrace initialQueue (systemRequests events) n).retired ++
      (systemRun events n).queue.pending =
      (fifoTrace initialQueue (systemRequests events) n).accepted := by
  have h := fifo_trace_conservation initialQueue (systemRequests events) n
  rw [system_fifo_correspondence] at h
  simpa [initialQueue] using h

theorem system_capacity (events : Nat → Input w) (n : Nat) :
    (systemRun events n).queue.pending.length ≤ 512 := by
  induction n with
  | zero => simp [systemRun, initialSystem, initialQueue]
  | succ n ih => exact fifo_capacity _ _ ih

theorem system_register_contract (events : Nat → Input w) (n : Nat) :
    WrapperContract (systemRun events n).registers (events n)
      (observe (systemRun events n).queue) n (systemRun events (n + 1)).registers := by
  exact wrapper_step_contract _ _ _ _

theorem contributed_origin_lt (events : Nat → Input w) (n : Nat) (p : Packet)
    (h : contributed events n p) : p.origin < n := by
  rcases h with ⟨k, hk, _, _, _, _, hp⟩
  simpa [hp, encodePair] using hk

theorem fifo_accepted_from_request (q : Queue) (r : Request) (p : Packet)
    (h : (fifoStep q r).accepted = some p) : r.write = some p := by
  cases hr : r.reset
  · simp only [fifoStep, hr, Bool.false_eq_true, ↓reduceIte, admissible] at h
    split at h
    · exact h
    · simp at h
  · simp [fifoStep, hr] at h

theorem fifo_no_write (q : Queue) (r : Request) (h : r.write = none) :
    (fifoStep q r).accepted = none := by
  cases hr : r.reset <;> simp [fifoStep, hr, admissible, h]

def admissions (events : Nat → Input w) (n : Nat) : List Packet :=
  (fifoTrace initialQueue (systemRequests events) n).accepted

def retirementLog (events : Nat → Input w) (n : Nat) : List Packet :=
  (fifoTrace initialQueue (systemRequests events) n).retired

def systemAdmission (events : Nat → Input w) (n : Nat) : Option Packet :=
  (fifoStep (systemRun events n).queue (systemRequests events n)).accepted

theorem admissions_succ (events : Nat → Input w) (n : Nat) :
    admissions events (n + 1) = admissions events n ++ (systemAdmission events n).toList := by
  simp [admissions, fifoTrace, queueTraceStep, systemAdmission, system_fifo_correspondence]

theorem system_admission_registered (events : Nat → Input w) (n : Nat) (p : Packet)
    (h : systemAdmission events n = some p) :
    (systemRun events n).registers.valid = true ∧
      p = (systemRun events n).registers.data := by
  exact system_write_registered _ _ p (fifo_accepted_from_request _ _ p h)

theorem system_admission_origin_lt (events : Nat → Input w) (n : Nat) (p : Packet)
    (h : systemAdmission events n = some p) : p.origin < n := by
  rcases system_admission_registered events n p h with ⟨hv, hp⟩
  rw [hp]
  exact contributed_origin_lt events n _ (system_register_contributor events n hv)

/-- The second invariant is the distinction between fresh captured identities
and repeated payloads: any still-valid register is newer than every admission,
including admissions before a reset. -/
theorem admission_bounds (events : Nat → Input w) (n : Nat) :
    (∀ p ∈ admissions events n, p.origin < n) ∧
    ((systemRun events n).registers.valid = true →
      ∀ p ∈ admissions events n, p.origin < (systemRun events n).registers.data.origin) := by
  induction n with
  | zero => simp [admissions, fifoTrace, systemRun, initialSystem, initialRegisters]
  | succ n ih =>
    have hext : ∀ p ∈ admissions events (n + 1), p.origin < n := by
      intro p hp
      rw [admissions_succ] at hp
      simp only [List.mem_append] at hp
      rcases hp with hold | hnew
      · exact ih.1 p hold
      · have hn : systemAdmission events n = some p := by simpa using hnew
        exact system_admission_origin_lt events n p hn
    constructor
    · intro p hp
      exact Nat.lt_trans (hext p hp) (Nat.lt_succ_self n)
    · intro hv p hp
      rcases system_register_contract events n with ⟨hdata, hvalid, _⟩
      rw [hvalid] at hv
      rw [hdata]
      cases hr : dspReset (systemRun events n).registers (events n)
      · cases hd : (events n).dspTick
        · have hnwrite : (systemRequests events n).write = none := by
            simp [systemRequests, systemRequest, hd]
          have hnacc : systemAdmission events n = none := fifo_no_write _ _ hnwrite
          have hvalidOld : (systemRun events n).registers.valid = true := by
            simpa [hr, hd] using hv
          have hpOld : p ∈ admissions events n := by
            simpa [admissions_succ, hnacc] using hp
          simpa [hr, hd] using ih.2 hvalidOld p hpOld
        · simpa [hr, hd, encodePair] using hext p hp
      · simp [hr] at hv

theorem system_admission_order (events : Nat → Input w) (n : Nat) :
    (admissions events n).Pairwise (fun a b => a.origin < b.origin) := by
  induction n with
  | zero => simp [admissions, fifoTrace]
  | succ n ih =>
    rw [admissions_succ]
    cases ha : systemAdmission events n with
    | none => simpa [ha] using ih
    | some p =>
      simp only [Option.toList_some]
      apply List.pairwise_append.mpr
      refine ⟨ih, by simp, ?_⟩
      intro a had b hb
      have hb' : b = p := by simpa using hb
      subst b
      rcases system_admission_registered events n p ha with ⟨hv, hp⟩
      rw [hp]
      exact (admission_bounds events n).2 hv a had

theorem system_retirement_order (events : Nat → Input w) (n : Nat) :
    (retirementLog events n).Pairwise (fun a b => a.origin < b.origin) ∧
    (systemRun events n).queue.pending.Pairwise (fun a b => a.origin < b.origin) := by
  have h := system_admission_order events n
  change (fifoTrace initialQueue (systemRequests events) n).accepted.Pairwise _ at h
  rw [← system_conservation events n] at h
  exact ⟨(List.pairwise_append.mp h).1, (List.pairwise_append.mp h).2.1⟩

theorem system_identity_unique (events : Nat → Input w) (n : Nat) :
    (admissions events n).Pairwise (fun a b => a.origin ≠ b.origin) ∧
    (retirementLog events n).Pairwise (fun a b => a.origin ≠ b.origin) ∧
    (systemRun events n).queue.pending.Pairwise (fun a b => a.origin ≠ b.origin) := by
  exact ⟨(system_admission_order events n).imp (fun h => Nat.ne_of_lt h),
    (system_retirement_order events n).1.imp (fun h => Nat.ne_of_lt h),
    (system_retirement_order events n).2.imp (fun h => Nat.ne_of_lt h)⟩

def productiveInput (i q : Sample w) (n : Nat) : Input w :=
  if n < 2 then {idleInput w with dspTick := true}
  else if n = 2 then {idleInput w with dspTick := true, valid := true, i := i, q := q}
  else if n = 3 then {idleInput w with dspTick := true}
  else {idleInput w with adcTick := true}

/-- A complete useful run for every modeled width and every input pair: release the DSP reset, capture, enqueue using old valid, release the ADC reset,
arm the reader, and dequeue.  No vendor fairness or
desired-output hypothesis is assumed. -/
theorem system_productive_witness (i q : Sample w) :
    (systemRun (productiveInput i q) 7).queue.pending = [encodePair 2 i q] ∧
    (fifoStep (systemRun (productiveInput i q) 7).queue
      (systemRequests (productiveInput i q) 7)).delivered = some (encodePair 2 i q) ∧
    (systemRun (productiveInput i q) 8).queue.pending = [] ∧
    (systemRun (productiveInput i q) 8).queue.output = some (encodePair 2 i q) ∧
    admissions (productiveInput i q) 8 = [encodePair 2 i q] := by
  simp [productiveInput, systemRun, systemStep, systemRequests, systemRequest,
    wrapperStep, registerInput, registerRead, fifoPins, reset, idleInput,
    initialSystem, initialRegisters, fifoStep, initialQueue, observe,
    admissible, remainder, readHead, holdOutput, admissions, fifoTrace, queueTraceStep, dspReset, adcReset, resetSyncStep]

theorem full_drop_witness (p : Packet) :
    (fifoStep ⟨List.replicate 512 zeroPacket, none⟩ ⟨false, some p, true⟩).accepted = none ∧
    (fifoStep ⟨List.replicate 512 zeroPacket, none⟩ ⟨false, some p, true⟩).delivered = some zeroPacket := by
  constructor
  · apply fifo_full_rejects
    change 512 ≤ (List.replicate 512 zeroPacket).length
    simpa only [List.length_replicate] using (Nat.le_refl 512)
  · rfl

theorem empty_read_hold_witness (p : Packet) :
    (fifoStep ⟨[], some p⟩ ⟨false, none, true⟩).state.output = some p ∧
    (fifoStep ⟨[], some p⟩ ⟨false, none, true⟩).delivered = none := by
  simp [fifoStep, admissible, remainder, readHead, holdOutput]

theorem registered_write_witness (w : Width) :
    let settled : SystemState := ⟨{ initialRegisters with dspSync := releasedSync, adcSync := releasedSync }, initialQueue⟩
    (systemRequest settled {idleInput w with dspTick := true, valid := true}).write = none ∧
    (systemStep 7 settled {idleInput w with dspTick := true, valid := true}).registers.data =
      encodePair 7 (zeroSample w) (zeroSample w) ∧
    (systemStep 7 settled {idleInput w with dspTick := true, valid := true}).queue.pending = [] := by
  simp [systemRequest, systemStep, wrapperStep, registerInput, registerRead, fifoPins,
    reset, idleInput, initialSystem, initialRegisters, fifoStep, initialQueue, observe,
    admissible, remainder, readHead, dspReset, adcReset, resetSyncStep, releasedSync]

theorem simultaneous_tick_witness (p : Packet) (w : Width) :
    let s : SystemState := ⟨⟨p, true, false, false, releasedSync, releasedSync⟩, initialQueue⟩
    let e := {idleInput w with dspTick := true, adcTick := true, valid := true}
    (systemStep 8 s e).queue.pending = [p] ∧
    (systemStep 8 s e).queue.output = none ∧
    (systemStep 8 s e).registers.readEnable = false ∧
    (systemStep 8 s e).registers.data = encodePair 8 (zeroSample w) (zeroSample w) := by
  simp [systemStep, systemRequest, wrapperStep, registerInput, registerRead, fifoPins,
    reset, idleInput, fifoStep, initialQueue, observe,
    admissible, remainder, readHead, holdOutput, dspReset, adcReset, resetSyncStep, releasedSync]

theorem reset_priority_witness (s : SystemState) (w : Width) :
    systemStep 9 s {idleInput w with dspTick := true, adcTick := true, valid := true, dacReset2 := true} = initialSystem := by
  simp [systemStep, systemRequest, wrapperStep, registerInput, registerRead, fifoStep, reset, idleInput, initialSystem, initialRegisters, dspReset, adcReset, resetSyncStep]

end CasperLean.RedPitayaDac.Hardware
