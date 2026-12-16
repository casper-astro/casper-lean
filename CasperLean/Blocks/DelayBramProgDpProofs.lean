import CasperLean.Core.Ports
import CasperLean.Blocks.DelayBramProgDpModel

/-!
# Kernel proofs for the resolved programmable dual-port RAM delay

The principal statements quantify over arbitrary input histories and every
physical-clock prefix. Their only family-domain hypothesis is positive RAM
width; all RAM, counter, address-register and output-register obligations are
proved here. The independent specification searches input history and does not
assume any output behavior or child-correctness proposition.
-/

namespace CasperLean.DelayBramProgDp

universe u

theorem depth_positive (c : Config) : 0 < c.depth := by
  have h : ∀ bits : Nat, 0 < 2 ^ bits := by
    intro bits
    induction bits with
    | zero => decide
    | succ bits ih =>
      simp only [Nat.pow_succ]
      omega
  exact h c.ramBits

theorem runtime_depth_at_least_two (c : Config) (hc : RuntimeConfig c) :
    2 ≤ c.depth := by
  cases hb : c.ramBits with
  | zero => simp [RuntimeConfig, hb] at hc
  | succ bits =>
    rw [Config.depth, hb, Nat.pow_succ]
    have hp := depth_positive ({ ramBits := bits, latency := 0, async := false } : Config)
    simp only [Config.depth] at hp
    omega

theorem wrapSub_bounded (depth address delay : Nat) (hd : 0 < depth) :
    wrapSub depth address delay < depth := by
  exact Nat.mod_lt _ hd

theorem wrapSub_zero (depth address : Nat) :
    wrapSub depth address 0 = address % depth := by
  simp [wrapSub]

/-- The represented subtractor preserves the exact modular arithmetic relation. -/
theorem wrapSub_arithmetic (depth address delay : Nat) (hd : 0 < depth) :
    (wrapSub depth address delay + delay % depth) % depth = address % depth := by
  have hdelay : delay % depth < depth := Nat.mod_lt _ hd
  have hle : delay % depth ≤ address % depth + depth := by omega
  calc
    (wrapSub depth address delay + delay % depth) % depth =
        (address % depth + depth - delay % depth + delay % depth) % depth := by
          simp [wrapSub, Nat.add_mod]
    _ = (address % depth + depth) % depth := by
      rw [Nat.sub_add_cancel hle]
    _ = address % depth := by simp

theorem writeAddress_bounded (c : Config) (xs : Nat → Input α) (t : Nat) :
    writeAddress c xs t < c.depth := by
  exact Nat.mod_lt _ (depth_positive c)

theorem readAddress_bounded (c : Config) (xs : Nat → Input α) (t : Nat) :
    readAddress c xs t < c.depth := by
  cases t with
  | zero => exact depth_positive c
  | succ t => exact wrapSub_bounded _ _ _ (depth_positive c)

theorem registered_address_arithmetic (c : Config) (xs : Nat → Input α) (t : Nat) :
    (readAddress c xs (t + 1) + (xs t).delay % c.depth) % c.depth =
      writeAddress c xs t := by
  simpa [readAddress, writeAddress] using
    wrapSub_arithmetic c.depth (writeAddress c xs t) (xs t).delay (depth_positive c)

theorem latestWriter_some_iff (c : Config) (xs : Nat → Input α)
    (time address event : Nat) :
    latestWriter c xs time address = some event ↔
      LatestAt c xs time address event := by
  induction time with
  | zero => simp [latestWriter, LatestAt]
  | succ time ih =>
    by_cases ha : address = writeAddress c xs time
    · simp only [latestWriter, ite_eq_left ha, Option.some.injEq]
      constructor
      · intro he
        subst event
        refine ⟨by omega, ha, ?_⟩
        intro later hafter hbefore
        omega
      · intro he
        by_cases heq : time = event
        · exact heq
        · have hlt : event < time := by
            have := he.1
            omega
          exact False.elim (he.2.2 time hlt (by omega) ha)
    · simp only [latestWriter, ite_eq_right ha, ih]
      constructor
      · intro he
        refine ⟨by have := he.1; omega, he.2.1, ?_⟩
        intro later hafter hbefore
        by_cases hlast : later = time
        · subst later
          exact ha
        · exact he.2.2 later hafter (by omega)
      · intro he
        have hlt : event < time := by
          have hne : event ≠ time := by
            intro heq
            subst event
            exact ha he.2.1
          have := he.1
          omega
        refine ⟨hlt, he.2.1, ?_⟩
        intro later hafter hbefore
        exact he.2.2 later hafter (by omega)

theorem latestWriter_none_iff (c : Config) (xs : Nat → Input α)
    (time address : Nat) :
    latestWriter c xs time address = none ↔
      ∀ event, event < time → address ≠ writeAddress c xs event := by
  induction time with
  | zero => simp [latestWriter]
  | succ time ih =>
    by_cases ha : address = writeAddress c xs time
    · simp only [latestWriter, ite_eq_left ha, reduceCtorEq]
      constructor
      · intro h
        exact False.elim h
      · intro h
        exact h time (by omega) ha
    · simp only [latestWriter, ite_eq_right ha, ih]
      constructor
      · intro h event he
        by_cases hlast : event = time
        · subst event
          exact ha
        · exact h event (by omega)
      · intro h event he
        exact h event (by omega)

theorem historyCell_succ (c : Config) (zero : α) (xs : Nat → Input α)
    (time address : Nat) :
    historyCell c zero xs (time + 1) address =
      if address = writeAddress c xs time then eventCell xs time
      else historyCell c zero xs time address := by
  by_cases h : address = writeAddress c xs time
  · simp [historyCell, latestWriter, h]
  · simp [historyCell, latestWriter, h]

theorem historyCell_origin (c : Config) (zero : α) (xs : Nat → Input α)
    (time address : Nat) :
    (historyCell c zero xs time address).origin = latestWriter c xs time address := by
  unfold historyCell
  cases latestWriter c xs time address <;> rfl

/-- Data equality alone is never used to identify an event: the stamp is checked. -/
theorem historyCell_event_iff (c : Config) (zero : α) (xs : Nat → Input α)
    (time address event : Nat) :
    historyCell c zero xs time address = eventCell xs event ↔
      LatestAt c xs time address event := by
  constructor
  · intro he
    have ho := congrArg (fun cell : Cell α => cell.origin) he
    rw [historyCell_origin] at ho
    exact (latestWriter_some_iff c xs time address event).mp ho
  · intro he
    have hw := (latestWriter_some_iff c xs time address event).mpr he
    simp [historyCell, hw]

theorem eventCell_injective (xs : Nat → Input α) {left right : Nat}
    (h : eventCell xs left = eventCell xs right) : left = right := by
  have ho := congrArg (fun cell : Cell α => cell.origin) h
  simpa [eventCell] using ho

theorem run_clock (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    (run c zero xs t).clock = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, step, ih]

theorem run_writeAddress (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    (run c zero xs t).wrAddr = writeAddress c xs t := by
  induction t with
  | zero => simp [run, initialState, writeAddress, advanceCount]
  | succ t ih =>
    simp only [run, step, ih, writeAddress, advanceCount]
    simp [Nat.add_mod]

theorem run_readAddress (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    (run c zero xs t).rdAddr = readAddress c xs t := by
  cases t with
  | zero => rfl
  | succ t => simp [run, step, readAddress, run_writeAddress]

theorem run_memory (c : Config) (zero : α) (xs : Nat → Input α)
    (t address : Nat) :
    (run c zero xs t).memory address = historyCell c zero xs t address := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, step, run_clock, run_writeAddress, historyCell_succ]
    split
    · rfl
    · exact ih

theorem run_read (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    (run c zero xs t).memory (run c zero xs t).rdAddr = readSpec c zero xs t := by
  rw [run_readAddress, run_memory]
  rfl

/-- The functional RAM has exactly the represented finite address support;
its extra mathematical indices never acquire a write. -/
theorem memory_outside_depth (c : Config) (zero : α) (xs : Nat → Input α)
    (time address : Nat) (ha : c.depth ≤ address) :
    (run c zero xs time).memory address = initialCell zero := by
  rw [run_memory]
  have hw : latestWriter c xs time address = none := by
    apply (latestWriter_none_iff c xs time address).mpr
    intro event _ he
    have hb := writeAddress_bounded c xs event
    omega
  simp [historyCell, hw]

theorem run_registers (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    ∀ i : Fin c.latency,
      (run c zero xs t).registers i = registerSpec c zero xs t i := by
  induction t with
  | zero =>
    intro i
    simp [run, initialState, registerSpec]
  | succ t ih =>
    intro i
    change shiftRegisters (run c zero xs t).registers
      ((run c zero xs t).memory (run c zero xs t).rdAddr) i = _
    rw [run_read]
    unfold shiftRegisters
    split
    · rename_i hi
      simp [registerSpec, hi]
    · rename_i hi
      rw [ih]
      unfold registerSpec
      dsimp only
      by_cases ht : i.val < t + 1
      · have hp : i.val - 1 < t := by omega
        simp only [ite_eq_left hp, ite_eq_left ht]
        congr 2
        omega
      · have hp : ¬i.val - 1 < t := by omega
        simp only [ite_eq_right hp, ite_eq_right ht]

/-- Main interpreter-to-independent-history refinement, for every finite prefix. -/
theorem observe_eq_contract (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    observe c zero xs t = contract c zero xs t := by
  unfold observe output
  split
  · rename_i hzero
    rw [run_read]
    simp [contract, hzero]
  · rename_i hpos
    rw [run_registers]
    unfold registerSpec contract
    dsimp only
    by_cases ht : t < c.latency
    · have hr : ¬c.latency - 1 < t := by omega
      simp only [ite_eq_right hr, ite_eq_left ht]
    · have hr : c.latency - 1 < t := by omega
      simp only [ite_eq_left hr, ite_eq_right ht]
      congr 2
      omega

theorem dout_eq_publicContract (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    dout c zero xs t = publicContract c zero xs t := by
  simp only [dout, publicContract, observe_eq_contract]

/-- Full state, output, address-width, and finite register-shape clauses together.
The sole hypothesis excludes the separate empty source branch. -/
theorem family_contract (c : Config) (_hc : RuntimeConfig c)
    (zero : α) (xs : Nat → Input α) (t : Nat) :
    dout c zero xs t = publicContract c zero xs t ∧
    observe c zero xs t = contract c zero xs t ∧
    (run c zero xs t).clock = t ∧
    (run c zero xs t).wrAddr = writeAddress c xs t ∧
    (run c zero xs t).rdAddr = readAddress c xs t ∧
    (∀ address, (run c zero xs t).memory address = historyCell c zero xs t address) ∧
    (∀ i : Fin c.latency, (run c zero xs t).registers i = registerSpec c zero xs t i) ∧
    (run c zero xs t).wrAddr < c.depth ∧
    (run c zero xs t).rdAddr < c.depth := by
  refine ⟨dout_eq_publicContract c zero xs t, observe_eq_contract c zero xs t, run_clock c zero xs t,
    run_writeAddress c zero xs t, run_readAddress c zero xs t,
    run_memory c zero xs t, run_registers c zero xs t, ?_, ?_⟩
  · rw [run_writeAddress]
    exact writeAddress_bounded c xs t
  · rw [run_readAddress]
    exact readAddress_bounded c xs t

/-- Every RAM read is delivered exactly `latency` physical clocks later. -/
theorem exact_read_latency (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    observe c zero xs (t + c.latency) = some (readSpec c zero xs t) := by
  rw [observe_eq_contract]
  have ht : ¬t + c.latency < c.latency := by omega
  simp [contract, ht]

theorem startup_iff (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    observe c zero xs t = none ↔ t < c.latency := by
  rw [observe_eq_contract]
  unfold contract
  split <;> simp_all

theorem initial_read_delivery (c : Config) (zero : α) (xs : Nat → Input α) :
    observe c zero xs c.latency = some (initialCell zero) := by
  simpa [readSpec, readAddress, historyCell, latestWriter] using
    exact_read_latency c zero xs 0

/-- No fairness hypothesis is needed for register delivery once physical clocks
are supplied. Initial zero cells remain real outputs in this resolved model. -/
theorem clock_progress (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    ∃ cell : Cell α, observe c zero xs (t + c.latency) = some cell := by
  exact ⟨readSpec c zero xs t, exact_read_latency c zero xs t⟩

/-- Necessary and sufficient contributing-event identity, independent of payload. -/
theorem delivered_event_iff (c : Config) (zero : α) (xs : Nat → Input α)
    (time event : Nat) :
    observe c zero xs time = some (eventCell xs event) ↔
      c.latency ≤ time ∧
      LatestAt c xs (time - c.latency)
        (readAddress c xs (time - c.latency)) event := by
  rw [observe_eq_contract]
  unfold contract
  by_cases ht : time < c.latency
  · have hn : ¬c.latency ≤ time := by omega
    simp [ht, hn]
  · have hl : c.latency ≤ time := by omega
    simp only [ite_eq_right ht, Option.some.injEq, hl, true_and]
    exact historyCell_event_iff c zero xs (time - c.latency)
      (readAddress c xs (time - c.latency)) event

/-- Input-side address service suffices for delivery; no output behavior is assumed. -/
theorem selected_event_delivery (c : Config) (zero : α) (xs : Nat → Input α)
    (time event : Nat)
    (h : LatestAt c xs time (readAddress c xs time) event) :
    observe c zero xs (time + c.latency) = some (eventCell xs event) := by
  rw [exact_read_latency]
  congr 1
  exact (historyCell_event_iff c zero xs time (readAddress c xs time) event).mpr h

/-- The data path copies the selected payload exactly: this is polymorphic in
all payload metadata, bit widths, signed encodings, and real/complex packing. -/
theorem selected_payload_preserved (c : Config) (zero : α) (xs : Nat → Input α)
    (time event : Nat)
    (h : LatestAt c xs time (readAddress c xs time) event) :
    dout c zero xs (time + c.latency) = some (xs event).data := by
  unfold dout
  rw [selected_event_delivery c zero xs time event h]
  rfl

theorem write_occurs_on_every_clock (c : Config) (s : State c α) (x : Input α) :
    (step c s x).memory s.wrAddr = (⟨some s.clock, x.data⟩ : Cell α) := by
  simp [step]

theorem async_counter_holds (c : Config) (s : State c α) (x : Input α)
    (hc : c.async = true) (hx : x.en = false) (hw : s.wrAddr < c.depth) :
    (step c s x).wrAddr = s.wrAddr := by
  simp [step, tickIncrement, advances, hc, hx, Nat.mod_eq_of_lt hw]

theorem synchronous_counter_advances (c : Config) (s : State c α) (x : Input α)
    (hc : c.async = false) :
    (step c s x).wrAddr = (s.wrAddr + 1) % c.depth := by
  simp [step, tickIncrement, advances, hc]

/-- Changing enable alone never gates writes, reads, or either pipeline. -/
theorem enable_only_changes_counter (c : Config) (s : State c α)
    (left right : Input α) (hd : left.data = right.data) (hdelay : left.delay = right.delay) :
    (step c s left).memory = (step c s right).memory ∧
    (step c s left).rdAddr = (step c s right).rdAddr ∧
    (step c s left).registers = (step c s right).registers := by
  simp [step, hd, hdelay]

/-- Finite-prefix consistency makes the statements cover unbounded operation. -/
theorem run_prefix_consistent (c : Config) (zero : α)
    (left right : Nat → Input α) (time : Nat) :
    (∀ event, event < time → left event = right event) →
      run c zero left time = run c zero right time := by
  induction time with
  | zero => intro _; rfl
  | succ time ih =>
    intro h
    have hp : ∀ event, event < time → left event = right event := by
      intro event he
      exact h event (by omega)
    simp only [run]
    rw [ih hp, h time (by omega)]

theorem output_prefix_consistent (c : Config) (zero : α)
    (left right : Nat → Input α) (time : Nat)
    (h : ∀ event, event < time → left event = right event) :
    observe c zero left time = observe c zero right time := by
  unfold observe
  rw [run_prefix_consistent c zero left right time h]

/-- A zero resolved delay selects the preceding physical write even during stalls. -/
theorem zero_delay_latest (c : Config) (xs : Nat → Input α) (time : Nat)
    (hd : (xs time).delay % c.depth = 0) :
    LatestAt c xs (time + 1) (readAddress c xs (time + 1)) time := by
  refine ⟨by omega, ?_, ?_⟩
  · simp [readAddress, wrapSub, hd, writeAddress]
  · intro later hafter hbefore
    omega

/-- Useful operation for all widths, all latency choices, both async modes and
arbitrary enable histories. The extra address-register clock is indispensable. -/
theorem zero_delay_delivery (c : Config) (zero : α) (xs : Nat → Input α) (time : Nat)
    (hd : (xs time).delay % c.depth = 0) :
    observe c zero xs (time + 1 + c.latency) = some (eventCell xs time) := by
  exact selected_event_delivery c zero xs (time + 1) time
    (zero_delay_latest c xs time hd)

def zeroDelayInputs (data : Nat → α) (enable : Nat → Bool) (time : Nat) : Input α :=
  ⟨data time, 0, enable time⟩

theorem zero_delay_stream_contract (c : Config) (zero : α)
    (data : Nat → α) (enable : Nat → Bool) (time : Nat) :
    observe c zero (zeroDelayInputs data enable) (time + 1 + c.latency) =
      some (⟨some time, data time⟩ : Cell α) := by
  simpa [zeroDelayInputs, eventCell] using
    zero_delay_delivery c zero (zeroDelayInputs data enable) time (by simp [zeroDelayInputs])

/-- Event stamps rule out loss, duplication, and reordering on the productive
zero-delay subclass; the unrestricted dynamic-delay contract makes no FIFO claim. -/
theorem zero_delay_unique_delivery (c : Config) (zero : α)
    (data : Nat → α) (enable : Nat → Bool) (left right : Nat) :
    observe c zero (zeroDelayInputs data enable) (left + 1 + c.latency) =
      observe c zero (zeroDelayInputs data enable) (right + 1 + c.latency) ↔
      left = right := by
  rw [zero_delay_stream_contract, zero_delay_stream_contract]
  constructor
  · intro h
    have hc := Option.some.inj h
    have ho := congrArg (fun cell : Cell α => cell.origin) hc
    exact Option.some.inj ho
  · intro h
    subst right
    rfl

theorem zero_delay_delivery_order (c : Config) (left right : Nat) :
    left + 1 + c.latency < right + 1 + c.latency ↔ left < right := by
  omega

/-- A productive witness exists for every supported runtime parameter choice,
including async mode with its enable constantly false. -/
theorem productive_runtime_witness (c : Config) (_hc : RuntimeConfig c) :
    ∃ xs : Nat → Input Nat, ∀ time,
      observe c 0 xs (time + 1 + c.latency) = some (⟨some time, time + 1⟩ : Cell Nat) := by
  refine ⟨zeroDelayInputs (fun time => time + 1) (fun _ => false), ?_⟩
  intro time
  exact zero_delay_stream_contract c 0 (fun time => time + 1) (fun _ => false) time

/-! ## Every fixed resolved delay, including the wrap/collision boundary -/

/-- Strictly fewer than one ring's worth of advancing clocks cannot revisit an
address. Only the elementary quotient/remainder identity is used. -/
theorem residue_ne_inside_period (period earlier later : Nat)
    (hafter : earlier < later) (hbefore : later < earlier + period) :
    later % period ≠ earlier % period := by
  intro heq
  have hearlier := Nat.mod_add_div earlier period
  have hlater := Nat.mod_add_div later period
  have hdiv : earlier / period < later / period := by
    by_cases hh : earlier / period < later / period
    · exact hh
    · have hm := Nat.mul_le_mul_left period
        (show later / period ≤ earlier / period by omega)
      omega
  have hm := Nat.mul_le_mul_left period
    (show earlier / period + 1 ≤ later / period by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hm
  omega

theorem common_offset_mod_cancel (period left right offset : Nat)
    (hl : left < period) (hr : right < period)
    (he : (left + offset) % period = (right + offset) % period) :
    left = right := by
  by_cases hlt : left < right
  · have hn := residue_ne_inside_period period (left + offset) (right + offset)
      (by omega) (by omega)
    exact False.elim (hn he.symm)
  · by_cases hgt : right < left
    · have hn := residue_ne_inside_period period (right + offset) (left + offset)
        (by omega) (by omega)
      exact False.elim (hn he)
    · omega

theorem wrapSub_after_add (period time delay : Nat)
    (hp : 0 < period) (hd : delay < period) :
    wrapSub period ((time + delay) % period) delay = time % period := by
  apply common_offset_mod_cancel period _ _ delay
    (wrapSub_bounded period _ delay hp) (Nat.mod_lt _ hp)
  calc
    (wrapSub period ((time + delay) % period) delay + delay) % period =
        (time + delay) % period := by
          simpa [Nat.mod_eq_of_lt hd] using
            wrapSub_arithmetic period ((time + delay) % period) delay hp
    _ = (time % period + delay) % period := by simp [Nat.add_mod]

theorem advanceCount_every_clock (c : Config) (xs : Nat → Input α)
    (h : ∀ time, advances c (xs time) = true) (time : Nat) :
    advanceCount c xs time = time := by
  induction time with
  | zero => rfl
  | succ time ih => simp [advanceCount, tickIncrement, h time, ih]

theorem writeAddress_every_clock (c : Config) (xs : Nat → Input α)
    (h : ∀ time, advances c (xs time) = true) (time : Nat) :
    writeAddress c xs time = time % c.depth := by
  rw [writeAddress, advanceCount_every_clock c xs h]

theorem fixed_delay_read_address (c : Config) (xs : Nat → Input α)
    (delay : Nat) (hd : delay < c.depth)
    (ha : ∀ time, advances c (xs time) = true)
    (hdelay : ∀ time, (xs time).delay % c.depth = delay) (event : Nat) :
    readAddress c xs (event + delay + 1) = event % c.depth := by
  rw [readAddress, writeAddress_every_clock c xs ha]
  simpa only [wrapSub, hdelay (event + delay), Nat.mod_eq_of_lt hd] using
    wrapSub_after_add c.depth event delay (depth_positive c) hd

/-- The selected write has not been overwritten before its read, even when
`delay = depth - 1`: in that case the next overwrite is simultaneous with the
read and the explicitly resolved old-memory priority selects the old event. -/
theorem fixed_delay_latest (c : Config) (xs : Nat → Input α)
    (delay : Nat) (hd : delay < c.depth)
    (ha : ∀ time, advances c (xs time) = true)
    (hdelay : ∀ time, (xs time).delay % c.depth = delay) (event : Nat) :
    LatestAt c xs (event + delay + 1)
      (readAddress c xs (event + delay + 1)) event := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [fixed_delay_read_address c xs delay hd ha hdelay,
      writeAddress_every_clock c xs ha]
  · intro later hafter hbefore heq
    rw [fixed_delay_read_address c xs delay hd ha hdelay,
      writeAddress_every_clock c xs ha] at heq
    exact residue_ne_inside_period c.depth event later hafter (by omega) heq.symm

/-- Exact useful-operation latency for every resolved delay word, not just zero.
The hypotheses constrain only the input-side counter service and delay signal. -/
theorem fixed_delay_delivery (c : Config) (zero : α) (xs : Nat → Input α)
    (delay : Nat) (hd : delay < c.depth)
    (ha : ∀ time, advances c (xs time) = true)
    (hdelay : ∀ time, (xs time).delay % c.depth = delay) (event : Nat) :
    observe c zero xs (event + delay + 1 + c.latency) = some (eventCell xs event) := by
  exact selected_event_delivery c zero xs (event + delay + 1) event
    (fixed_delay_latest c xs delay hd ha hdelay event)

def fixedDelayInputs (data : Nat → α) (delay : Nat) (time : Nat) : Input α :=
  ⟨data time, delay, true⟩

theorem fixed_delay_stream_contract (c : Config) (zero : α)
    (data : Nat → α) (delay : Nat) (hd : delay < c.depth) (event : Nat) :
    observe c zero (fixedDelayInputs data delay) (event + delay + 1 + c.latency) =
      some (⟨some event, data event⟩ : Cell α) := by
  simpa [eventCell, fixedDelayInputs] using
    fixed_delay_delivery c zero (fixedDelayInputs data delay) delay hd
      (by intro time; simp [advances, fixedDelayInputs])
      (by intro time; simp [fixedDelayInputs, Nat.mod_eq_of_lt hd]) event

theorem fixed_delay_unique_delivery (c : Config) (zero : α)
    (data : Nat → α) (delay : Nat) (hd : delay < c.depth) (left right : Nat) :
    observe c zero (fixedDelayInputs data delay) (left + delay + 1 + c.latency) =
      observe c zero (fixedDelayInputs data delay) (right + delay + 1 + c.latency) ↔
      left = right := by
  rw [fixed_delay_stream_contract c zero data delay hd,
    fixed_delay_stream_contract c zero data delay hd]
  constructor
  · intro h
    have hc := Option.some.inj h
    have ho := congrArg (fun cell : Cell α => cell.origin) hc
    exact Option.some.inj ho
  · intro h
    subst right
    rfl

theorem fixed_delay_delivery_order (c : Config) (delay left right : Nat) :
    left + delay + 1 + c.latency < right + delay + 1 + c.latency ↔ left < right := by
  omega

/-- All meaningful runtime configuration classes have productive witnesses,
including every possible fixed delay word and both async modes. -/
theorem every_delay_productive_witness (c : Config) (_hc : RuntimeConfig c)
    (delay : Nat) (hd : delay < c.depth) :
    ∃ xs : Nat → Input Nat, ∀ event,
      observe c 0 xs (event + delay + 1 + c.latency) =
        some (⟨some event, event + 1⟩ : Cell Nat) := by
  refine ⟨fixedDelayInputs (fun event => event + 1) delay, ?_⟩
  intro event
  exact fixed_delay_stream_contract c 0 (fun event => event + 1) delay hd event

end CasperLean.DelayBramProgDp

namespace CasperLean.DelayBramProgDp
namespace Simulink
open Casper.Simulink

/-- The extra enable pin is installed only in asynchronous mode. -/
def inputs (c : Config) (ty : Casper.HW.Ty) : Ports :=
  noSync (join (single ty) (join (single (unsignedTy c.ramBits))
    (bus (Fin c.async.toNat) flagTy)))

def outputs (ty : Casper.HW.Ty) : Ports := noSync (single ty)

variable (c : Config) (ty : Casper.HW.Ty)

def encode (x : Stream (inputs c ty)) (t : Nat) : Input (BitVec ty.w) :=
  { data := (x t).data (.inl ())
    delay := ((x t).data (.inr (.inl ()))).toNat
    en := if h : 0 < c.async.toNat then
      ((x t).data (.inr (.inr ⟨0, h⟩))).getLsbD 0 else true }

def block : SimulinkBlock (inputs c ty) (outputs ty) :=
  ⟨fun x t => ⟨fun _ => (dout c 0 (encode c ty x) t).getD 0, false⟩⟩

theorem spec (hc : RuntimeConfig c) : Spec (block c ty) (fun x t =>
    ⟨fun _ => (publicContract c 0 (encode c ty x) t).getD 0, false⟩) := by
  intro x
  funext t
  simp only [block, (family_contract c hc 0 (encode c ty x) t).1]

end Simulink
end CasperLean.DelayBramProgDp
