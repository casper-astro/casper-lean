import CasperLean.Blocks.BiRealUnscr4xIdentity
import CasperLean.Blocks.ReorderFamilyNoDup

/-!
Whole-parent productive ancestry under eventual input-enable service. The
single-buffer reorder proof derives freshness from the actual finite memory
addresses and accepted physical read/write coherence. The parent composition
then covers all four public streams after one trace-dependent fill bound, with
arbitrary synchronization/reset history and both original input clocks beyond
any requested cutoff. This is eventual ancestry and exact payload production;
it does not assert conservation of every original contribution under reset.
-/
namespace Casper.BiRealUnscr4x.Progress

open Casper.ReorderFamily

/-- Every late read of a finite address has an earlier read of that address
after the chosen cutoff. Addresses never visited after the cutoff contribute
no condition. The finite maximum is constructed in the proof. -/
theorem finite_read_tail_repeat (n start : Nat) (address : Nat → Nat) :
    ∃ bound, start ≤ bound ∧ ∀ t, bound ≤ t → address t < n →
      ∃ s, start ≤ s ∧ s < t ∧ address s = address t := by
  classical
  induction n with
  | zero =>
    refine ⟨start, Nat.le_refl _, ?_⟩
    intro t ht impossible
    omega
  | succ n ih =>
    obtain ⟨bound, hbound, previous⟩ := ih
    by_cases visited : ∃ s, start ≤ s ∧ address s = n
    · obtain ⟨s, hs, haddress⟩ := visited
      refine ⟨max bound (s + 1), Nat.le_trans hbound (Nat.le_max_left _ _), ?_⟩
      intro t ht hrange
      have hbt : bound ≤ t := Nat.le_trans (Nat.le_max_left _ _) ht
      have hst : s + 1 ≤ t := Nat.le_trans (Nat.le_max_right _ _) ht
      by_cases last : address t = n
      · exact ⟨s, hs, by omega, haddress.trans last.symm⟩
      · exact previous t hbt (by omega)
    · refine ⟨bound, hbound, ?_⟩
      intro t ht hrange
      have last : address t ≠ n := by
        intro same
        exact visited ⟨t, Nat.le_trans hbound ht, same⟩
      exact previous t ht (by omega)

def MemoryFresh (cutoff : Nat) (cell : Cell LaneData) : Prop :=
  ∃ event, cutoff ≤ event ∧ cell.origin = some event

theorem memoryFresh_tick (memory : Memory Address LaneData) (address : Address)
    (cutoff : Nat) (write : Option (Write Address LaneData))
    (old : MemoryFresh cutoff (memory address))
    (fresh : ∀ event, write = some event → cutoff ≤ event.eventId) :
    MemoryFresh cutoff (memoryTick memory write address) := by
  cases write with
  | none => exact old
  | some event =>
    by_cases same : address = event.address
    · refine ⟨event.eventId, fresh event rfl, ?_⟩
      simp [memoryTick, memoryStep, same, writtenCell]
    · simpa [memoryTick, memoryStep, same] using old

/-- Once a cell contains an event beyond cutoff, all later writes preserve
that fact, because their actual source clocks are later still. -/
theorem reorder_memoryFresh_persists (c : Resolved) (trace : Nat → Input)
    (initial : Nat → LaneData) (cutoff start : Nat) (address : Address)
    (late : cutoff + dataWriteDelay c ≤ start)
    (fresh : MemoryFresh cutoff ((stateAt c trace initial start).dataMemory address))
    (later : Nat) :
    MemoryFresh cutoff ((stateAt c trace initial (start + later)).dataMemory address) := by
  induction later with
  | zero => simpa using fresh
  | succ later ih =>
    have clock : start + (later + 1) = (start + later) + 1 := by omega
    rw [clock, stateAt_dataMemory_succ]
    apply memoryFresh_tick _ address cutoff _ ih
    intro event emitted
    have identity := written_input_identity c trace initial (start + later) event emitted
    omega

/-- After service and source-clock fill, each actual read replaces that same
physical cell with a fresh event. The read/write equality is an accepted
single-buffer circuit theorem, not a memory-schedule premise. -/
theorem reorder_read_written_fresh (c : Resolved) (mode : c.mode ≠ .doubleBuffer)
    (trace : Nat → Input) (initial : Nat → LaneData) (serviceStart cutoff time : Nat)
    (service : ∀ t, serviceStart ≤ t → (trace t).en = true)
    (enabled : serviceStart + dataWriteDelay c ≤ time)
    (late : cutoff + dataWriteDelay c ≤ time) :
    MemoryFresh cutoff
      ((stateAt c trace initial (time + 1)).dataMemory
        (physicalReadAddress c (actualSample c trace initial time).physical)) := by
  have physicalEnabled : (actualSample c trace initial time).physical.enabled = true := by
    rw [physical_enable_exact]
    have available : ¬ time < dataWriteDelay c := by omega
    rw [clockDelay, ite_eq_right available]
    exact service _ (by omega)
  have emitted : (actualSample c trace initial time).dataWrite =
      some (⟨physicalWriteAddress c (actualSample c trace initial time).physical,
        (actualSample c trace initial time).physical.data,
        time - dataWriteDelay c⟩ : Write Address LaneData) := by
    change dataWriteAt c time (actualSample c trace initial time).physical = _
    simp [dataWriteAt, physicalEnabled]
  rw [stateAt_dataMemory_succ]
  change MemoryFresh cutoff
    (memoryTick (stateAt c trace initial time).dataMemory
      (actualSample c trace initial time).dataWrite
      (physicalReadAddress c (actualSample c trace initial time).physical))
  rw [emitted, nondouble_physical_addresses_same c trace initial mode time]
  change MemoryFresh cutoff
    (memoryStep (stateAt c trace initial time).dataMemory
      (⟨physicalWriteAddress c (actualSample c trace initial time).physical,
        (actualSample c trace initial time).physical.data,
        time - dataWriteDelay c⟩ : Write Address LaneData)
      (physicalWriteAddress c (actualSample c trace initial time).physical))
  rw [memory_step_same]
  exact ⟨time - dataWriteDelay c, by omega, rfl⟩

/-- Every sufficiently late physical read is fresh, independently of the
address order and of arbitrary synchronization/reset history. -/
theorem reorder_raw_cofinal_origin (c : Resolved) (hc : WellFormed c)
    (mode : c.mode ≠ .doubleBuffer) (trace : Nat → Input)
    (initial : Nat → LaneData)
    (service : ∃ serviceStart, ∀ t, serviceStart ≤ t → (trace t).en = true)
    (cutoff : Nat) :
    ∃ fill, ∀ t, fill ≤ t → MemoryFresh cutoff (actualSample c trace initial t).rawData := by
  obtain ⟨serviceStart, hservice⟩ := service
  let start := max serviceStart cutoff + dataWriteDelay c
  let address := fun t =>
    (actualSample c trace initial t).physical.readAddress % frameLength c
  obtain ⟨fill, afterStart, repeatRead⟩ :=
    finite_read_tail_repeat (frameLength c) start address
  refine ⟨fill, ?_⟩
  intro time afterFill
  have addressRange : address time < frameLength c := Nat.mod_lt _ hc.1
  obtain ⟨first, afterCutoff, beforeTime, sameIndex⟩ :=
    repeatRead time afterFill addressRange
  have serviceBound : serviceStart + dataWriteDelay c ≤ first := by
    have hmax := Nat.le_max_left serviceStart cutoff
    dsimp only [start] at afterCutoff
    omega
  have cutoffBound : cutoff + dataWriteDelay c ≤ first := by
    have hmax := Nat.le_max_right serviceStart cutoff
    dsimp only [start] at afterCutoff
    omega
  have fresh := reorder_read_written_fresh c mode trace initial serviceStart cutoff first
    hservice serviceBound cutoffBound
  have sameAddress : physicalReadAddress c (actualSample c trace initial first).physical =
      physicalReadAddress c (actualSample c trace initial time).physical := by
    have paired := congrArg (fun index : Nat => (false, index)) sameIndex
    simpa [physicalReadAddress, mode_beq_eq_decide, mode, address] using paired
  have preserved := reorder_memoryFresh_persists c trace initial cutoff (first + 1)
    (physicalReadAddress c (actualSample c trace initial first).physical)
    (by omega) fresh (time - (first + 1))
  have clock : first + 1 + (time - (first + 1)) = time := by omega
  rw [clock, sameAddress] at preserved
  change MemoryFresh cutoff
    ((stateAt c trace initial time).dataMemory
      (physicalReadAddress c (actualSample c trace initial time).physical))
  exact preserved

theorem nondouble_origin_from_raw (c : Resolved) (mode : c.mode ≠ .doubleBuffer)
    (trace : Nat → Input) (initial : Nat → LaneData) (time : Nat) :
    (circuitAt c trace initial (time + c.readLatency)).origin =
      (actualSample c trace initial time).rawData.origin := by
  have source : sourceOutputCell c trace (executionWires c trace initial)
      (time + c.readLatency) = (actualSample c trace initial time).rawData := by
    unfold sourceOutputCell
    simp only [mode_beq_eq_decide, mode, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]
    rw [Nat.add_comm time c.readLatency, clockDelay_add_time]
    rfl
  have output := (circuit_refines_source c trace initial).outputOrigin_eq (time + c.readLatency)
  rw [source] at output
  exact output

/-- Cofinal provenance for every non-double-buffer resolved reorder. There is
one fill bound for all later clocks at each requested input cutoff. Only the
eventual input-enable service condition is assumed; sync is unrestricted. -/
theorem reorder_cofinal_origin (c : Resolved) (hc : WellFormed c)
    (mode : c.mode ≠ .doubleBuffer) (trace : Nat → Input)
    (initial : Nat → LaneData)
    (service : ∃ serviceStart, ∀ t, serviceStart ≤ t → (trace t).en = true)
    (cutoff : Nat) :
    ∃ fill, ∀ t, fill ≤ t → ∃ event, cutoff ≤ event ∧
      (circuitAt c trace initial t).origin = some event := by
  obtain ⟨fill, rawFresh⟩ := reorder_raw_cofinal_origin c hc mode trace initial service cutoff
  refine ⟨fill + c.readLatency, ?_⟩
  intro time afterFill
  have later : fill ≤ time - c.readLatency := by omega
  obtain ⟨event, beyondCutoff, origin⟩ := rawFresh (time - c.readLatency) later
  refine ⟨event, beyondCutoff, ?_⟩
  have clock : time - c.readLatency + c.readLatency = time := by omega
  have output := nondouble_origin_from_raw c mode trace initial (time - c.readLatency)
  rw [clock, origin] at output
  exact output

open Identity

def Eventually (P : Nat → Prop) : Prop := ∃ fill, ∀ t, fill ≤ t → P t

def SomeEventually {α : Type} (P : α → Prop) (signal : Nat → Option α) : Prop :=
  Eventually (fun t => ∃ value, P value ∧ signal t = some value)

def CofinalOrigin (origin : Nat → Option Nat) : Prop :=
  ∀ cutoff, SomeEventually (fun event => cutoff ≤ event) origin

def PairAfter (cutoff : Nat) (pair : Identity.PairEvents) : Prop :=
  cutoff ≤ pair.left.clock ∧ cutoff ≤ pair.right.clock

def InputService (c : Config) (x : Inputs) : Prop :=
  Eventually (fun t => inputEnable c x t = true)

theorem eventually_all_fin (n : Nat) (P : Fin n → Nat → Prop)
    (h : ∀ i, Eventually (P i)) : Eventually (fun t => ∀ i, P i t) := by
  induction n with
  | zero => exact ⟨0, fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨first, hf⟩ := h 0
    obtain ⟨rest, hr⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    refine ⟨first + rest, ?_⟩
    intro t ht i
    exact Fin.cases (hf t (by omega)) (fun j => hr t (by omega) j) i

theorem someEventually_map {α β : Type} (P : α → Prop) (Q : β → Prop)
    (signal : Nat → Option α) (f : α → β) (h : SomeEventually P signal)
    (preserves : ∀ x, P x → Q (f x)) :
    SomeEventually Q (fun t => (signal t).map f) := by
  obtain ⟨fill, hf⟩ := h
  refine ⟨fill, ?_⟩
  intro t ht
  obtain ⟨value, hp, hv⟩ := hf t ht
  exact ⟨f value, preserves value hp, by simp [hv]⟩

theorem someEventually_if {α : Type} (P : α → Prop) (select : Nat → Bool)
    (left right : Nat → Option α) (hl : SomeEventually P left)
    (hr : SomeEventually P right) :
    SomeEventually P (fun t => if select t then left t else right t) := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  refine ⟨a + b, ?_⟩
  intro t ht
  cases hs : select t with
  | false => simpa only [hs, Bool.false_eq_true, ite_false] using hb t (by omega)
  | true => simpa only [hs, ite_true] using ha t (by omega)

theorem someEventually_bind {α : Type} (P : α → Prop) (origin : Nat → Option Nat)
    (signal : Nat → Option α) (ho : CofinalOrigin origin)
    (hs : SomeEventually P signal) :
    SomeEventually P (fun t => (origin t).bind signal) := by
  obtain ⟨start, available⟩ := hs
  obtain ⟨fill, fresh⟩ := ho start
  refine ⟨fill, ?_⟩
  intro t ht
  obtain ⟨source, hsource, horigin⟩ := fresh t ht
  obtain ⟨value, hp, hv⟩ := available source hsource
  exact ⟨value, hp, by simp [horigin, hv]⟩

theorem clockOrigin_cofinal (delay : Nat) : CofinalOrigin (Identity.clockOrigin delay) := by
  intro cutoff
  refine ⟨cutoff + delay, ?_⟩
  intro t ht
  refine ⟨t - delay, by omega, ?_⟩
  simp [Identity.clockOrigin, show delay ≤ t by omega]

theorem holdOrigin_as_delay (d : Nat) (en : Nat → Bool) (t : Nat) :
    Controls.holdOrigin d en t = Controls.holdDelay d none en (fun s => some s) t := by
  rw [Controls.holdDelay_correct]
  cases d with
  | zero => rfl
  | succ d =>
    change Controls.eventAt (Controls.enabledPrefix en t) d =
      match Controls.eventAt (Controls.enabledPrefix en t) d with
      | none => none
      | some i => some i
    cases Controls.eventAt (Controls.enabledPrefix en t) d <;> rfl

theorem holdOrigin_cofinal (d : Nat) (en : Nat → Bool)
    (service : Eventually (fun t => en t = true)) :
    CofinalOrigin (Controls.holdOrigin d en) := by
  obtain ⟨start, hs⟩ := service
  intro cutoff
  refine ⟨start + cutoff + d, ?_⟩
  intro t ht
  have he : ∀ s, t - d ≤ s → s < (t - d) + d → en s = true := by
    intro s hlo _
    exact hs s (by omega)
  have h := Controls.holdDelay_progress d (t - d) none en (fun s => some s) he
  have clock : t - d + d = t := by omega
  rw [clock, ← holdOrigin_as_delay] at h
  exact ⟨t - d, by omega, h⟩

theorem tap_eventually_true (d : Nat) (signal : Nat → Bool)
    (service : Eventually (fun t => signal t = true)) :
    Eventually (fun t => Controls.tap d false signal t = true) := by
  obtain ⟨start, hs⟩ := service
  refine ⟨start + d, ?_⟩
  intro t ht
  rw [Controls.tap_correct]
  simp [Controls.tapSpec, show d ≤ t by omega, hs (t - d) (by omega)]

theorem reorder_valid_eventually (r : Casper.ReorderFamily.Resolved)
    (trace : Nat → Casper.ReorderFamily.Input)
    (initial : Nat → Casper.ReorderFamily.LaneData)
    (service : Eventually (fun t => (trace t).en = true)) :
    Eventually (fun t => (Casper.ReorderFamily.circuitAt r trace initial t).valid = true) := by
  obtain ⟨start, hs⟩ := service
  refine ⟨start + Casper.ReorderFamily.outputDelay r, ?_⟩
  intro t ht
  rw [Casper.ReorderFamily.public_valid_exact]
  have ready : ¬t < Casper.ReorderFamily.outputDelay r := by omega
  simp [Casper.ReorderFamily.clockDelay, ready,
    hs (t - Casper.ReorderFamily.outputDelay r) (by omega)]

/-- Successful child resolution preserves all source-owned geometry used by
the progress proof; no map correctness or memory schedule is a premise. -/
theorem reorder_ready_geometry (raw : Casper.ReorderFamily.RawConfig)
    (r : Casper.ReorderFamily.Resolved)
    (ready : Casper.ReorderFamily.resolve raw = .ready r) :
    r.raw = raw ∧ r.lanes = raw.nInputs.toNat ∧
    r.mode = Casper.ReorderFamily.modeOf (Casper.ReorderFamily.effectiveDoubleBuffer raw) r.order := by
  obtain ⟨plan, emitted, readyPlan⟩ := Casper.ReorderFamily.resolved_plan _ _ ready
  have choose := (Casper.ReorderFamily.planRaw_emitted _ _ emitted).2.2.2.2.2.2.2
  obtain ⟨order, _, after, _⟩ := Casper.ReorderFamily.chooseOrder_plan _ _ choose
  have hplan := (Casper.ReorderFamily.afterOrder_plan _ _ _ after).1
  have hr := (Casper.ReorderFamily.resolvePlan_emission _ _ readyPlan).1
  rw [hr, hplan]
  exact ⟨rfl, rfl, rfl⟩

theorem parent_reorder_nondouble (c : Config) (kind : MapKind)
    (r : Casper.ReorderFamily.Resolved)
    (ready : Casper.ReorderFamily.resolve (reorderRaw c.raw kind) = .ready r) :
    r.mode ≠ .doubleBuffer := by
  have hmode := (reorder_ready_geometry _ r ready).2.2
  have hdb : Casper.ReorderFamily.effectiveDoubleBuffer (reorderRaw c.raw kind) = 0 := rfl
  rw [hdb] at hmode
  rw [hmode]
  by_cases h1 : r.order = 1 <;> by_cases h2 : r.order = 2 <;>
    simp [Casper.ReorderFamily.modeOf, h1, h2]

theorem output_reorder_lanes (c : Config) : c.output.lanes = 4 := by
  simpa [reorderRaw] using (reorder_ready_geometry _ _ c.outputResolved).2.1

theorem front_eventual (c : Config) (x : Inputs) (service : InputService c x)
    (odd : Bool) (cutoff : Nat) :
    SomeEventually (fun event : Identity.InputEvent => cutoff ≤ event.clock)
      (Identity.frontIdentity c x odd) := by
  have ready := Identity.frontConfig_resolved c odd
  have nonDouble := parent_reorder_nondouble c (if odd then .odd else .even)
    (Identity.frontConfig c odd) ready
  obtain ⟨fill, hf⟩ := reorder_cofinal_origin (Identity.frontConfig c odd)
    (Casper.ReorderFamily.resolve_wellFormed _ _ ready).1 nonDouble
    (reorderInput c x odd) (zeroMemory c) service cutoff
  refine ⟨fill, ?_⟩
  intro t ht
  obtain ⟨event, after, origin⟩ := hf t ht
  exact ⟨⟨odd, event⟩, after, by simp [Identity.frontIdentity, origin]⟩

theorem odd_service (c : Config) (x : Inputs) (service : InputService c x) :
    Eventually (fun t => oddEnable c (front c x) t = true) := by
  have h : Eventually (fun t => ((front c x).odd.output t).valid = true) :=
    reorder_valid_eventually c.odd (reorderInput c x true) (zeroMemory c) service
  cases ha : asynchronous c.raw with
  | false => exact ⟨0, fun _ _ => by simp [oddEnable, ha]⟩
  | true => simpa only [oddEnable, ha, ite_true] using h

theorem half_service (c : Config) (x : Inputs) (service : InputService c x) :
    Eventually (fun t => halfEnable c (execute c x).hilberts t = true) := by
  have h := tap_eventually_true (enableLatency c) (inputEnable c x) service
  have he : Eventually (fun t => (execute c x).hilberts.enable t = true) := by
    simpa only [enable_history] using h
  cases ha : asynchronous c.raw with
  | false => exact ⟨0, fun _ _ => by simp [halfEnable, ha]⟩
  | true => simpa only [halfEnable, ha, ite_true] using he

theorem reverse_service (c : Config) (x : Inputs) (service : InputService c x) :
    Eventually (fun t => reverseEnable c (execute c x).reverse t = true) := by
  have h : Eventually (fun t => ((execute c x).reverse.output t).valid = true) :=
    reorder_valid_eventually c.output
      (reverseInput c (execute c x).delays (execute c x).hilberts)
      (zeroMemory c) (half_service c x service)
  cases ha : asynchronous c.raw with
  | false => exact ⟨0, fun _ _ => by simp [reverseEnable, ha]⟩
  | true => simpa only [reverseEnable, ha, ite_true] using h

theorem operand_eventual (c : Config) (x : Inputs) (service : InputService c x)
    (cutoff : Nat) (operand : Operand) :
    SomeEventually (fun event : Identity.InputEvent => cutoff ≤ event.clock)
      (Identity.operandIdentity c x operand) := by
  cases operand with
  | even => exact front_eventual c x service false cutoff
  | delayedOdd =>
    exact someEventually_bind _ _ _
      (holdOrigin_cofinal 1 _ (odd_service c x service))
      (front_eventual c x service true cutoff)

theorem mux_eventual (c : Config) (x : Inputs) (service : InputService c x)
    (cutoff : Nat) (k : Stream) :
    SomeEventually (fun event : Identity.InputEvent => cutoff ≤ event.clock)
      (Identity.muxIdentity c x k) := by
  have selected := someEventually_if (fun event : Identity.InputEvent => cutoff ≤ event.clock)
    (fun t => selector c (execute c x).muxes.count (muxPath k).compare t)
    (Identity.operandIdentity c x (muxPath k).high)
    (Identity.operandIdentity c x (muxPath k).low)
    (operand_eventual c x service cutoff _) (operand_eventual c x service cutoff _)
  have selected' : SomeEventually (fun event : Identity.InputEvent => cutoff ≤ event.clock)
      (fun t => Identity.operandIdentity c x
        (if selector c (execute c x).muxes.count (muxPath k).compare t
          then (muxPath k).high else (muxPath k).low) t) := by
    convert selected using 1
    funext t
    split <;> rfl
  exact someEventually_bind _ _ _ (clockOrigin_cofinal _) selected'

theorem pairOptions_eventual (cutoff : Nat) (left right : Nat → Option Identity.InputEvent)
    (hl : SomeEventually (fun event => cutoff ≤ event.clock) left)
    (hr : SomeEventually (fun event => cutoff ≤ event.clock) right) :
    SomeEventually (PairAfter cutoff) (fun t => Identity.pairOptions (left t) (right t)) := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  refine ⟨a + b, ?_⟩
  intro t ht
  obtain ⟨l, hleft, el⟩ := ha t (by omega)
  obtain ⟨r, hright, er⟩ := hb t (by omega)
  exact ⟨⟨l, r⟩, ⟨hleft, hright⟩, by simp [Identity.pairOptions, el, er]⟩

theorem arithmetic_eventual (c : Config) (x : Inputs) (service : InputService c x)
    (cutoff : Nat) (second : Bool) :
    SomeEventually (PairAfter cutoff) (Identity.arithmeticIdentity c x second) := by
  exact someEventually_bind _ _ _ (clockOrigin_cofinal _)
    (pairOptions_eventual cutoff _ _ (mux_eventual c x service cutoff _)
      (mux_eventual c x service cutoff _))

theorem fanout_eventual (c : Config) (x : Inputs) (service : InputService c x)
    (cutoff : Nat) (second : Bool) :
    SomeEventually (PairAfter cutoff) (Identity.fanoutIdentity c x second) :=
  someEventually_bind _ _ _ (clockOrigin_cofinal _) (arithmetic_eventual c x service cutoff second)

theorem delayed_eventual (c : Config) (x : Inputs) (service : InputService c x)
    (cutoff : Nat) : SomeEventually (PairAfter cutoff) (Identity.delayedIdentity c x) :=
  someEventually_bind _ _ _ (holdOrigin_cofinal _ _ (half_service c x service))
    (fanout_eventual c x service cutoff false)

theorem direct_eventual (c : Config) (x : Inputs) (service : InputService c x)
    (cutoff : Nat) (k : Stream) :
    SomeEventually (fun event : Identity.ComponentEvents => PairAfter cutoff event.pair)
      (Identity.directIdentity c x k) := by
  have delayed := delayed_eventual c x service cutoff
  have fanout := fanout_eventual c x service cutoff true
  by_cases h0 : k.val = 0
  · simpa [SomeEventually, Eventually, Identity.directIdentity, h0] using
      someEventually_map (PairAfter cutoff) (fun event : Identity.ComponentEvents => PairAfter cutoff event.pair)
        _ (fun pair => (⟨pair, false⟩ : Identity.ComponentEvents)) delayed (fun _ h => h)
  · by_cases h1 : k.val = 1
    · simpa [SomeEventually, Eventually, Identity.directIdentity, h0, h1] using
        someEventually_map (PairAfter cutoff) (fun event : Identity.ComponentEvents => PairAfter cutoff event.pair)
          _ (fun pair => (⟨pair, true⟩ : Identity.ComponentEvents)) delayed (fun _ h => h)
    · by_cases h2 : k.val = 2
      · simpa [SomeEventually, Eventually, Identity.directIdentity, h0, h1, h2] using
          someEventually_map (PairAfter cutoff) (fun event : Identity.ComponentEvents => PairAfter cutoff event.pair)
            _ (fun pair => (⟨pair, false⟩ : Identity.ComponentEvents)) fanout (fun _ h => h)
      · simpa [SomeEventually, Eventually, Identity.directIdentity, h0, h1, h2] using
          someEventually_map (PairAfter cutoff) (fun event : Identity.ComponentEvents => PairAfter cutoff event.pair)
            _ (fun pair => (⟨pair, true⟩ : Identity.ComponentEvents)) fanout (fun _ h => h)

theorem reverse_eventual (c : Config) (x : Inputs) (service : InputService c x)
    (cutoff : Nat) (k : Stream) :
    SomeEventually (fun event : Identity.ComponentEvents => PairAfter cutoff event.pair)
      (Identity.reverseIdentity c x k) := by
  have fresh : CofinalOrigin (fun t => ((execute c x).reverse.output t).origin) := by
    intro lower
    exact reorder_cofinal_origin c.output
      (Casper.ReorderFamily.resolve_wellFormed _ _ c.outputResolved).1
      (parent_reorder_nondouble c .output c.output c.outputResolved)
      (reverseInput c (execute c x).delays (execute c x).hilberts) (zeroMemory c)
      (half_service c x service) lower
  have h := someEventually_bind _ _ _ fresh (direct_eventual c x service cutoff k)
  have hk : k.val < c.output.lanes := by rw [output_reorder_lanes]; exact k.isLt
  simpa only [SomeEventually, Eventually, Identity.reverseIdentity, hk, ite_true] using h

theorem reordered_eventual (c : Config) (x : Inputs) (service : InputService c x)
    (cutoff : Nat) (k : Stream) :
    SomeEventually (fun event : Identity.ComponentEvents => PairAfter cutoff event.pair)
      (Identity.reorderedIdentity c x k) :=
  someEventually_bind _ _ _ (holdOrigin_cofinal _ _ (reverse_service c x service))
    (reverse_eventual c x service cutoff k)

/-- Every configuration and every stream eventually has full ancestry from
arbitrarily late original input clocks. The fill is trace-dependent, and one
bound covers every later clock and all four streams. Input enables need only
eventually remain asserted; all synchronization/reset histories are arbitrary. -/
theorem whole_parent_cofinal_ancestry (c : Config) (x : Inputs) (service : InputService c x)
    (cutoff : Nat) :
    ∃ fill, ∀ t, fill ≤ t → ∀ k : Stream,
      ∃ event : Identity.PublicEvents,
        Identity.publicIdentity c x k t = some event ∧
        PairAfter cutoff event.component.pair := by
  obtain ⟨directFill, hd⟩ := eventually_all_fin 4
    (fun k t => ∃ p : Identity.ComponentEvents, PairAfter cutoff p.pair ∧
      Identity.directIdentity c x k t = some p)
    (fun k => direct_eventual c x service cutoff k)
  obtain ⟨reverseFill, hr⟩ := eventually_all_fin 4
    (fun k t => ∃ p : Identity.ComponentEvents, PairAfter cutoff p.pair ∧
      Identity.reorderedIdentity c x k t = some p)
    (fun k => reordered_eventual c x service cutoff k)
  let latency := max c.mirror.totalLatency c.mirror.reorderLatency
  refine ⟨directFill + reverseFill + latency, ?_⟩
  intro t ht k
  have ready : max c.mirror.totalLatency c.mirror.reorderLatency ≤ t := by
    dsimp only [latency] at ht
    omega
  obtain ⟨origin, ho⟩ := CasperLean.MirrorSpectrumFull.all_filled_outputs_have_origin
    c.mirror (child_obligations c).2.2.2.2 (mirrorWidths c)
    (mirrorInputs c (execute c x).delays (execute c x).hilberts (execute c x).reverse) k t ready
  change ((run c x t).data k).origin = some origin at ho
  have path := (output_event_origin c x k t origin ho).2
  rcases path with ⟨side, clock⟩ | ⟨side, clock⟩
  · have leLatency : c.mirror.totalLatency ≤ latency := Nat.le_max_left _ _
    obtain ⟨component, after, hc⟩ := hd origin.clock (by omega) origin.stream
    exact ⟨⟨origin, component⟩, by simp [Identity.publicIdentity, ho, side, hc], after⟩
  · have leLatency : c.mirror.reorderLatency ≤ latency := Nat.le_max_right _ _
    obtain ⟨component, after, hc⟩ := hr origin.clock (by omega) origin.stream
    exact ⟨⟨origin, component⟩, by simp [Identity.publicIdentity, ho, side, hc], after⟩

/-- Full productive ancestry also supplies the already-proved public numerical
value and original input admission, with the same uniform eventual bound. -/
theorem whole_parent_productive_contract (c : Config) (x : Inputs)
    (service : InputService c x) (cutoff : Nat) :
    ∃ fill, ∀ t, fill ≤ t → ∀ k : Stream,
      ∃ event : Identity.PublicEvents,
        Identity.publicIdentity c x k t = some event ∧
        PairAfter cutoff event.component.pair ∧
        Identity.Admitted c x event.component.pair ∧ event.mirror.stream = k ∧
        ((run c x t).data k).value = Identity.publicValue c x event := by
  obtain ⟨fill, h⟩ := whole_parent_cofinal_ancestry c x service cutoff
  refine ⟨fill, ?_⟩
  intro t ht k
  obtain ⟨event, he, after⟩ := h t ht k
  exact ⟨event, he, after, Identity.publicIdentity_correct c x k t event he⟩

theorem continuously_enabled_service (c : Config) (x : Inputs) (h : ∀ t, x.en t = true) :
    InputService c x := by
  refine ⟨0, ?_⟩
  intro t _
  simp [inputEnable, h t]

end Casper.BiRealUnscr4x.Progress

