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
  unfold RuntimeConfig at hc
  unfold Config.depth
  have hsplit : c.ramBits = (c.ramBits - 1) + 1 := by omega
  rw [hsplit, Nat.pow_succ]
  have hp : 0 < 2 ^ (c.ramBits - 1) := Nat.pow_pos (by decide)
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
  induction t with
  | zero => exact depth_positive c
  | succ t ih =>
    rw [readAddress]
    split
    · exact wrapSub_bounded _ _ _ (depth_positive c)
    · exact ih

theorem registered_address_arithmetic (c : Config) (xs : Nat → Input α) (t : Nat)
    (ha : advances c (xs t) = true) :
    (readAddress c xs (t + 1) + (xs t).delay % c.depth) % c.depth =
      writeAddress c xs t := by
  simpa [readAddress, ha, writeAddress] using
    wrapSub_arithmetic c.depth (writeAddress c xs t) (xs t).delay (depth_positive c)

theorem latestWriter_some_iff (c : Config) (xs : Nat → Input α)
    (time address event : Nat) :
    latestWriter c xs time address = some event ↔
      LatestAt c xs time address event := by
  induction time with
  | zero => simp [latestWriter, LatestAt]
  | succ time ih =>
    by_cases ha : advances c (xs time) = true ∧ address = writeAddress c xs time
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
      ∀ event, event < time → ¬(advances c (xs event) = true ∧ address = writeAddress c xs event) := by
  induction time with
  | zero => simp [latestWriter]
  | succ time ih =>
    by_cases ha : advances c (xs time) = true ∧ address = writeAddress c xs time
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
      if advances c (xs time) = true ∧ address = writeAddress c xs time then eventCell xs time
      else historyCell c zero xs time address := by
  by_cases h : advances c (xs time) = true ∧ address = writeAddress c xs time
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
    cases ha : advances c (xs t) <;>
      simp [run, step, ih, writeAddress, advanceCount, tickIncrement, ha, ← Nat.add_assoc,
        Nat.mod_add_mod]

theorem run_readAddress (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    (run c zero xs t).rdAddr = readAddress c xs t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, step, readAddress, run_writeAddress, ih]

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
    intro event _ ⟨_, he⟩
    have hb := writeAddress_bounded c xs event
    omega
  simp [historyCell, hw]

theorem run_registers (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    ∀ i : Fin c.latency,
      (run c zero xs t).registers i = registerSpec c zero xs t i := by
  induction t with
  | zero =>
    intro i
    simp [run, initialState, registerSpec, sampleClock]
  | succ t ih =>
    intro i
    simp only [run, step, run_read, registerSpec, sampleClock]
    split
    · unfold shiftRegisters
      split
      · rename_i hi
        simp [hi, sampleClock]
      · rename_i hi
        rw [ih]
        simp [registerSpec, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
    · exact ih i

theorem observe_eq_contract (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    observe c zero xs t = contract c zero xs t := by
  unfold observe output
  split
  · rename_i hzero
    rw [run_read]
    simp [contract, hzero, sampleClock]
  · rename_i hpos
    rw [run_registers]
    simp [registerSpec, contract, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos)]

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

theorem async_stall_preserves (c : Config) (s : State c α) (x : Input α)
    (mode : c.async = true) (stall : x.en = false) :
    step c s x = {s with clock := s.clock + 1} ∧
    output c (step c s x) = output c s := by
  simp [step, advances, mode, stall, output]

theorem async_counter_holds (c : Config) (s : State c α) (x : Input α)
    (hc : c.async = true) (hx : x.en = false) (_hw : s.wrAddr < c.depth) :
    (step c s x).wrAddr = s.wrAddr := by
  rw [(async_stall_preserves c s x hc hx).1]

theorem synchronous_counter_advances (c : Config) (s : State c α) (x : Input α)
    (hc : c.async = false) :
    (step c s x).wrAddr = (s.wrAddr + 1) % c.depth := by
  simp [step, advances, hc]

theorem sampleClock_none (c : Config) (xs : Nat → Input α) (t k : Nat) :
    sampleClock c xs t k = none ↔ advanceCount c xs t < k := by
  induction t generalizing k with
  | zero => cases k <;> simp [sampleClock, advanceCount]
  | succ t ih =>
    cases k with
    | zero => simp [sampleClock]
    | succ k =>
      cases ha : advances c (xs t) <;> simp [sampleClock, advanceCount, tickIncrement, ha, ih]

theorem startup_iff (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    observe c zero xs t = none ↔ advanceCount c xs t < c.latency := by
  simp [observe_eq_contract, contract, sampleClock_none]

theorem clock_progress (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat)
    (h : c.latency ≤ advanceCount c xs t) :
    ∃ cell : Cell α, observe c zero xs t = some cell := by
  cases ho : observe c zero xs t with
  | none => exact False.elim (Nat.not_lt.mpr h ((startup_iff c zero xs t).mp ho))
  | some v => exact ⟨v, rfl⟩

theorem sampleClock_bound (c : Config) (xs : Nat → Input α) (t k r : Nat)
    (h : sampleClock c xs t k = some r) : r + k ≤ t := by
  induction t generalizing k with
  | zero => cases k <;> simp [sampleClock] at h <;> omega
  | succ t ih =>
    cases k with
    | zero => simp [sampleClock] at h; omega
    | succ k =>
      rw [sampleClock] at h
      split at h <;> have := ih _ h <;> omega

theorem sampleClock_continuous (c : Config) (xs : Nat → Input α)
    (ha : ∀ t, advances c (xs t) = true) (t k : Nat) :
    sampleClock c xs t k = if k ≤ t then some (t-k) else none := by
  induction t generalizing k with
  | zero => cases k <;> simp [sampleClock]
  | succ t ih => cases k <;> simp [sampleClock, ha, ih]

theorem exact_read_latency (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat)
    (ha : ∀ u, advances c (xs u) = true) :
    observe c zero xs (t + c.latency) = some (readSpec c zero xs t) := by
  simp [observe_eq_contract, contract, sampleClock_continuous c xs ha]

theorem initial_read_delivery (c : Config) (zero : α) (xs : Nat → Input α)
    (ha : ∀ u, advances c (xs u) = true) :
    observe c zero xs c.latency = some (initialCell zero) := by
  simpa [readSpec, readAddress, historyCell, latestWriter] using
    exact_read_latency c zero xs 0 ha

theorem delivered_event_iff (c : Config) (zero : α) (xs : Nat → Input α)
    (time event : Nat) :
    observe c zero xs time = some (eventCell xs event) ↔
      ∃ r, sampleClock c xs time c.latency = some r ∧
        LatestAt c xs r (readAddress c xs r) event := by
  rw [observe_eq_contract]
  simp [contract, Option.map_eq_some_iff, readSpec, historyCell_event_iff]

theorem selected_event_delivery (c : Config) (zero : α) (xs : Nat → Input α)
    (time event : Nat) (ha : ∀ u, advances c (xs u) = true)
    (h : LatestAt c xs time (readAddress c xs time) event) :
    observe c zero xs (time + c.latency) = some (eventCell xs event) := by
  rw [exact_read_latency _ _ _ _ ha]
  exact congrArg some ((historyCell_event_iff _ _ _ _ _ _).mpr h)

theorem selected_payload_preserved (c : Config) (zero : α) (xs : Nat → Input α)
    (time event : Nat) (ha : ∀ u, advances c (xs u) = true)
    (h : LatestAt c xs time (readAddress c xs time) event) :
    dout c zero xs (time + c.latency) = some (xs event).data := by
  unfold dout
  rw [selected_event_delivery c zero xs time event ha h]
  rfl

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
def zeroDelayInputs (data : Nat → α) (enable : Nat → Bool) (time : Nat) : Input α :=
  ⟨data time, 0, enable time⟩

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
    writeAddress c xs time = (1 + time) % c.depth := by
  rw [writeAddress, advanceCount_every_clock c xs h]

/-- Even before the first enabled subtraction, the addresses are distinct.
Covers arbitrary retuning and stalls, with no memory collision convention. -/
theorem addresses_distinct (c : Config) (hc : RuntimeConfig c) (zero : α) (xs : Nat → Input α)
    (margin : ∀ t, (xs t).delay + 1 < c.depth) (t : Nat) :
    (run c zero xs t).wrAddr ≠ (run c zero xs t).rdAddr := by
  induction t with
  | zero =>
    have h2 := runtime_depth_at_least_two c hc
    simp [run, initialState, Nat.mod_eq_of_lt h2]
  | succ t ih =>
    simp only [run, step]
    split
    · let a := (run c zero xs t).wrAddr
      let d := (xs t).delay
      have hd : d + 1 < c.depth := margin t
      intro he
      have ar := wrapSub_arithmetic c.depth a d (depth_positive c)
      change (a + 1) % c.depth = wrapSub c.depth a d at he
      rw [← he, Nat.mod_eq_of_lt (show d < c.depth by omega), Nat.mod_add_mod] at ar
      exact residue_ne_inside_period c.depth a (a + 1 + d) (by omega) (by omega) ar
    · exact ih

theorem advertised_collision_free (c : Config) (hc : RuntimeConfig c) (zero : α) (xs : Nat → Input α)
    (within : ∀ t, (xs t).delay ≤ c.maxDelay) (t : Nat) :
    (run c zero xs t).wrAddr ≠ (run c zero xs t).rdAddr := by
  apply addresses_distinct c hc
  intro u
  have h := within u
  have h2 := runtime_depth_at_least_two c hc
  unfold Config.maxDelay at h
  unfold Config.depth at h2 ⊢
  omega

/-- Only the command sampled at the request clock matters. -/
theorem requested_delay_latest (c : Config) (xs : Nat → Input α)
    (delay : Nat) (hd : delay < c.depth)
    (ha : ∀ time, advances c (xs time) = true) (event : Nat)
    (cmd : (xs (event + delay)).delay % c.depth = delay) :
    LatestAt c xs (event + delay + 1)
      (readAddress c xs (event + delay + 1)) event := by
  have hr : readAddress c xs (event + delay + 1) = (1 + event) % c.depth := by
    rw [readAddress, ite_eq_left (ha _), writeAddress_every_clock c xs ha, ← Nat.add_assoc]
    simpa only [wrapSub, cmd, Nat.mod_eq_of_lt hd] using
      wrapSub_after_add c.depth (1 + event) delay (depth_positive c) hd
  rw [hr]
  unfold LatestAt
  rw [writeAddress_every_clock c xs ha]
  refine ⟨by omega, ⟨ha _, rfl⟩, ?_⟩
  intro later hafter hbefore heq
  have h := heq.2
  rw [writeAddress_every_clock c xs ha] at h
  exact residue_ne_inside_period c.depth (1 + event) (1 + later) (by omega) (by omega) h.symm

theorem fixed_delay_latest (c : Config) (xs : Nat → Input α)
    (delay : Nat) (hd : delay < c.depth)
    (ha : ∀ time, advances c (xs time) = true)
    (hdelay : ∀ time, (xs time).delay % c.depth = delay) (event : Nat) :
    LatestAt c xs (event + delay + 1)
      (readAddress c xs (event + delay + 1)) event :=
  requested_delay_latest c xs delay hd ha event (hdelay _)

theorem fixed_delay_read_address (c : Config) (xs : Nat → Input α)
    (delay : Nat) (hd : delay < c.depth)
    (ha : ∀ time, advances c (xs time) = true)
    (hdelay : ∀ time, (xs time).delay % c.depth = delay) (event : Nat) :
    readAddress c xs (event + delay + 1) = (1 + event) % c.depth := by
  rw [← writeAddress_every_clock c xs ha]
  exact (fixed_delay_latest c xs delay hd ha hdelay event).2.1.2

theorem zero_delay_latest (c : Config) (xs : Nat → Input α) (time : Nat)
    (hd : (xs time).delay % c.depth = 0) (ha : advances c (xs time) = true) :
    LatestAt c xs (time + 1) (readAddress c xs (time + 1)) time := by
  refine ⟨by omega, ⟨ha, ?_⟩, ?_⟩
  · simp [readAddress, ha, wrapSub, hd, writeAddress]
  · intro later hafter hbefore
    omega

theorem zero_delay_delivery (c : Config) (zero : α) (xs : Nat → Input α) (time : Nat)
    (hd : (xs time).delay % c.depth = 0) (ha : ∀ t, advances c (xs t) = true) :
    observe c zero xs (time + 1 + c.latency) = some (eventCell xs time) :=
  selected_event_delivery c zero xs _ _ ha (requested_delay_latest c xs 0 (depth_positive c) ha time hd)

theorem advances_mono (c : Config) (xs : Nat → Input α) {i j : Nat} (h : i ≤ j) :
    advanceCount c xs i ≤ advanceCount c xs j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [advanceCount]; omega

/-- Address selection depends on the number of accepted samples between the
writer and the command, irrespective of intervening disabled clocks. -/
theorem enabled_command_read (c : Config) (zero : α) (xs : Nat → Input α)
    (event request : Nat) (he : advances c (xs event) = true)
    (hr : advances c (xs request) = true)
    (rank : advanceCount c xs request = advanceCount c xs event + (xs request).delay)
    (bound : (xs request).delay < c.depth) :
    readSpec c zero xs (request + 1) = eventCell xs event := by
  have earlier : event ≤ request := by
    apply Classical.byContradiction
    intro h
    have hle := advances_mono c xs (show request + 1 ≤ event by omega)
    rw [advanceCount, tickIncrement, ite_eq_left hr] at hle
    omega
  unfold readSpec
  rw [readAddress, ite_eq_left hr, writeAddress, rank, ← Nat.add_assoc,
    wrapSub_after_add _ _ _ (depth_positive c) bound, historyCell_event_iff]
  refine ⟨by omega, ⟨he, rfl⟩, ?_⟩
  intro later hafter hbefore collision
  have hlo := advances_mono c xs (show event + 1 ≤ later by omega)
  rw [advanceCount, tickIncrement, ite_eq_left he] at hlo
  have hhi := advances_mono c xs (show later ≤ request by omega)
  exact residue_ne_inside_period c.depth (1 + advanceCount c xs event)
    (1 + advanceCount c xs later) (by omega) (by omega) collision.2.symm

theorem sampleClock_enabled (c : Config) (xs : Nat → Input α) (t k r : Nat)
    (h : sampleClock c xs t (k+1) = some r) : advances c (xs r) = true := by
  induction t generalizing k with
  | zero => simp [sampleClock] at h
  | succ t ih =>
    rw [sampleClock] at h
    split at h
    · rename_i ht
      cases k with
      | zero => simp [sampleClock] at h; exact h ▸ ht
      | succ k => exact ih k h
    · exact ih _ h

theorem read_stall (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat)
    (h : advances c (xs t) ≠ true) :
    readSpec c zero xs (t+1) = readSpec c zero xs t := by
  simp [readSpec, readAddress, historyCell_succ, h]

theorem accepted_read_pipeline (c : Config) (zero : α) (xs : Nat → Input α) (t k r : Nat)
    (h : sampleClock c xs t (k+1) = some r) :
    (sampleClock c xs t k).map (readSpec c zero xs) = some (readSpec c zero xs (r+1)) := by
  induction t generalizing k with
  | zero => simp [sampleClock] at h
  | succ t ih =>
    rw [sampleClock] at h
    split at h
    · rename_i ht
      cases k with
      | zero => simp [sampleClock] at h; subst r; rfl
      | succ k => rw [sampleClock, ite_eq_left ht]; exact ih _ h
    · rename_i ht
      cases k with
      | zero => simpa only [sampleClock, Option.map_some, read_stall c zero xs t ht] using ih 0 h
      | succ k => rw [sampleClock, ite_eq_right ht]; exact ih _ h

/-- Exact delivery over arbitrary stalls, in enabled clocks. -/
theorem enabled_delay_delivery (c : Config) (zero : α) (xs : Nat → Input α)
    (event request t : Nat) (he : advances c (xs event) = true)
    (sample : sampleClock c xs t (c.latency+1) = some request)
    (rank : advanceCount c xs request = advanceCount c xs event + (xs request).delay)
    (bound : (xs request).delay < c.depth) :
    observe c zero xs t = some (eventCell xs event) := by
  rw [observe_eq_contract, contract, accepted_read_pipeline c zero xs _ _ _ sample,
    enabled_command_read c zero xs event request he (sampleClock_enabled _ _ _ _ _ sample) rank bound]

theorem fixed_delay_delivery (c : Config) (zero : α) (xs : Nat → Input α)
    (delay : Nat) (hd : delay < c.depth)
    (ha : ∀ time, advances c (xs time) = true)
    (hdelay : ∀ time, (xs time).delay % c.depth = delay) (event : Nat) :
    observe c zero xs (event + delay + 1 + c.latency) = some (eventCell xs event) := by
  exact selected_event_delivery c zero xs (event + delay + 1) event ha
    (requested_delay_latest c xs delay hd ha event (hdelay _))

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

theorem zero_delay_stream_contract (c : Config) (zero : α)
    (data : Nat → α) (enable : Nat → Bool) (time : Nat)
    (ha : ∀ u, advances c (zeroDelayInputs data enable u) = true) :
    observe c zero (zeroDelayInputs data enable) (time + 1 + c.latency) =
      some (⟨some time, data time⟩ : Cell α) :=
  zero_delay_delivery c zero _ time (by simp [zeroDelayInputs]) ha

theorem zero_delay_unique_delivery (c : Config) (zero : α)
    (data : Nat → α) (enable : Nat → Bool) (left right : Nat)
    (ha : ∀ u, advances c (zeroDelayInputs data enable u) = true) :
    observe c zero (zeroDelayInputs data enable) (left + 1 + c.latency) =
      observe c zero (zeroDelayInputs data enable) (right + 1 + c.latency) ↔ left = right := by
  rw [zero_delay_stream_contract _ _ _ _ _ ha, zero_delay_stream_contract _ _ _ _ _ ha]
  constructor
  · intro h
    exact Option.some.inj (congrArg Cell.origin (Option.some.inj h))
  · rintro rfl; rfl

theorem zero_delay_delivery_order (c : Config) (left right : Nat) :
    left + 1 + c.latency < right + 1 + c.latency ↔ left < right := by omega

theorem productive_runtime_witness (c : Config) (hc : RuntimeConfig c) :
    ∃ xs : Nat → Input Nat, ∀ time,
      observe c 0 xs (time + 1 + c.latency) = some (⟨some time, time + 1⟩ : Cell Nat) :=
  every_delay_productive_witness c hc 0 (depth_positive c)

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
