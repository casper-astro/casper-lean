import CasperLean.Blocks.FftFamilyCoreService

/-!
Fresh data production for the actual optional final stage, including a finite
asynchronous startup. The argument uses finite read-before-write storage rather
than assuming that the source's current-map feedback realizes an ideal frame
permutation. A single buffer that reads and writes on N+1 consecutive clocks
must revisit an address; its later read therefore contains a write from that
window, or a still newer write. Source event identities are ghost annotations,
not numerical payload comparisons.
-/
namespace Casper.FftFamily

namespace Service

/-- A fresh cell remains fresh: every later physical write carries its actual
input clock, so replacing it cannot introduce an older input identity. -/
theorem memory_fresh_after_write (c : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (start lower : Nat) (event : ReorderFamily.Write ReorderFamily.Address ReorderFamily.LaneData)
    (clockBound : lower + ReorderFamily.dataWriteDelay c ≤ start)
    (written : (ReorderFamily.actualSample c trace initial start).dataWrite = some event)
    (later : Nat) :
    ∃ origin, lower ≤ origin ∧
      ((ReorderFamily.stateAt c trace initial (start + 1 + later)).dataMemory
        event.address).origin = some origin := by
  induction later with
  | zero =>
      have identity := ReorderFamily.written_input_identity c trace initial start event written
      refine ⟨event.eventId, by omega, ?_⟩
      change (ReorderFamily.memoryTick (ReorderFamily.stateAt c trace initial start).dataMemory
        (ReorderFamily.actualSample c trace initial start).dataWrite event.address).origin = _
      rw [written]
      simp only [ReorderFamily.memoryTick, ReorderFamily.memory_step_same,
        ReorderFamily.writtenCell]
  | succ later ih =>
      obtain ⟨old, oldBound, oldOrigin⟩ := ih
      rw [show start + 1 + (later + 1) = (start + 1 + later) + 1 by omega]
      change ∃ origin, lower ≤ origin ∧
        (ReorderFamily.memoryTick
          (ReorderFamily.stateAt c trace initial (start + 1 + later)).dataMemory
          (ReorderFamily.actualSample c trace initial (start + 1 + later)).dataWrite
          event.address).origin = some origin
      cases emitted : (ReorderFamily.actualSample c trace initial
          (start + 1 + later)).dataWrite with
      | none => exact ⟨old, oldBound, oldOrigin⟩
      | some newer =>
          by_cases same : event.address = newer.address
          · have identity := ReorderFamily.written_input_identity c trace initial
              (start + 1 + later) newer emitted
            refine ⟨newer.eventId, by omega, ?_⟩
            simp only [ReorderFamily.memoryTick, ReorderFamily.memoryStep,
              same, ↓reduceIte, ReorderFamily.writtenCell]
          · refine ⟨old, oldBound, ?_⟩
            simpa only [ReorderFamily.memoryTick, ReorderFamily.memoryStep,
              same, ↓reduceIte] using oldOrigin

/-- In a window of N+1 reads from N physical cells, two clocks select the same
cell. This finite address argument makes no assumption about the map feedback. -/
theorem repeated_read_address (c : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (positive : 0 < ReorderFamily.frameLength c)
    (single : c.mode ≠ .doubleBuffer) (start : Nat) :
    ∃ first second, start ≤ first ∧ first < second ∧
      second ≤ start + ReorderFamily.frameLength c ∧
      ReorderFamily.physicalReadAddress c
        (ReorderFamily.actualSample c trace initial first).physical =
      ReorderFamily.physicalReadAddress c
        (ReorderFamily.actualSample c trace initial second).physical := by
  classical
  let address : Fin (ReorderFamily.frameLength c + 1) → Fin (ReorderFamily.frameLength c) :=
    fun index => ⟨(ReorderFamily.actualSample c trace initial (start + index.val)).physical.readAddress %
      ReorderFamily.frameLength c, Nat.mod_lt _ positive⟩
  have collision : ∃ first second, first ≠ second ∧ address first = address second := by
    by_contra absent
    have injective : Function.Injective address := by
      intro first second equal
      by_contra different
      exact absent ⟨first, second, different, equal⟩
    have cardinal := Fintype.card_le_of_injective address injective
    simp only [Fintype.card_fin] at cardinal
    omega
  obtain ⟨first, second, different, equal⟩ := collision
  have words := congrArg Fin.val equal
  have physical : ReorderFamily.physicalReadAddress c
      (ReorderFamily.actualSample c trace initial (start + first.val)).physical =
      ReorderFamily.physicalReadAddress c
      (ReorderFamily.actualSample c trace initial (start + second.val)).physical := by
    simpa only [ReorderFamily.physicalReadAddress, ReorderFamily.mode_beq_eq_decide,
      single, decide_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
      using words
  rcases lt_or_gt_of_ne different with forward | backward
  · exact ⟨start + first.val, start + second.val, by omega, by exact Nat.add_lt_add_left forward _,
      by have := second.isLt; omega, physical⟩
  · exact ⟨start + second.val, start + first.val, by omega, by exact Nat.add_lt_add_left backward _,
      by have := first.isLt; omega, physical.symm⟩

theorem nondouble_raw_origin_delivery (c : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (single : c.mode ≠ .doubleBuffer) (time event : Nat)
    (raw : (ReorderFamily.actualSample c trace initial time).rawData.origin = some event) :
    (ReorderFamily.circuitAt c trace initial (time + c.readLatency)).origin = some event := by
  have output := (ReorderFamily.circuit_refines_source c trace initial).outputOrigin_eq
    (time + c.readLatency)
  change ((ReorderFamily.executionWires c trace initial).output
    (time + c.readLatency)).origin = some event
  rw [output]
  simpa only [ReorderFamily.sourceOutputCell, ReorderFamily.mode_beq_eq_decide,
    single, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
    ReorderFamily.clockDelay, show ¬time + c.readLatency < c.readLatency by omega,
    Nat.add_sub_cancel, ReorderFamily.executionWires] using raw

/-- Every positive single-buffer configuration produces a fresh real input
event in a finite window after any requested input-clock lower bound. Both
payload and valid are conclusions. Startup may contain any finite pattern,
and sync remains arbitrary. This is production, not a no-loss permutation law. -/
theorem nondouble_fresh_production (c : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (positive : 0 < ReorderFamily.frameLength c) (single : c.mode ≠ .doubleBuffer)
    (start : Nat) (enabled : ∀ time, start ≤ time → (trace time).en = true)
    (lower : Nat) :
    ∃ time event, lower ≤ event ∧ lower ≤ time ∧
      time ≤ ReorderFamily.dataWriteDelay c + start + lower +
        ReorderFamily.frameLength c + c.readLatency ∧
      (ReorderFamily.circuitAt c trace initial time).origin = some event ∧
      (ReorderFamily.circuitAt c trace initial time).valid = true ∧
      (trace event).en = true ∧
      (ReorderFamily.circuitAt c trace initial time).data =
        (List.range c.lanes).map (ReorderFamily.encodeLanes c (trace event).data) := by
  let begin := ReorderFamily.dataWriteDelay c + start + lower
  obtain ⟨first, second, firstBound, ordered, secondBound, same⟩ :=
    repeated_read_address c trace initial positive single begin
  have physicalEnabled : (ReorderFamily.actualSample c trace initial first).physical.enabled = true := by
    rw [ReorderFamily.physical_enable_exact, ReorderFamily.clockDelay,
      if_neg (by dsimp [begin] at firstBound; omega)]
    exact enabled _ (by dsimp [begin] at firstBound; omega)
  let write : ReorderFamily.Write ReorderFamily.Address ReorderFamily.LaneData :=
    ⟨ReorderFamily.physicalWriteAddress c (ReorderFamily.actualSample c trace initial first).physical,
      (ReorderFamily.actualSample c trace initial first).physical.data,
      first - ReorderFamily.dataWriteDelay c⟩
  have written : (ReorderFamily.actualSample c trace initial first).dataWrite = some write := by
    change ReorderFamily.dataWriteAt c first
      (ReorderFamily.actualSample c trace initial first).physical = _
    simp only [ReorderFamily.dataWriteAt, physicalEnabled, ↓reduceIte]
    rfl
  obtain ⟨event, fresh, memory⟩ := memory_fresh_after_write c trace initial first lower write
    (by dsimp [begin] at firstBound; omega) written (second - (first + 1))
  have secondClock : first + 1 + (second - (first + 1)) = second := by omega
  rw [secondClock] at memory
  have raw : (ReorderFamily.actualSample c trace initial second).rawData.origin = some event := by
    change ((ReorderFamily.stateAt c trace initial second).dataMemory
      (ReorderFamily.physicalReadAddress c
        (ReorderFamily.actualSample c trace initial second).physical)).origin = _
    rw [← same, ReorderFamily.nondouble_physical_addresses_same c trace initial single first]
    exact memory
  have delivered := nondouble_raw_origin_delivery c trace initial single second event raw
  have valid : (ReorderFamily.circuitAt c trace initial (second + c.readLatency)).valid = true := by
    rw [ReorderFamily.public_valid_exact, ReorderFamily.nondouble_output_delay c single,
      ReorderFamily.clockDelay, if_neg (by dsimp [begin] at firstBound; omega)]
    apply enabled
    dsimp [begin] at firstBound
    omega
  have payload := ReorderFamily.output_has_input_event c trace initial
    (second + c.readLatency) event delivered
  refine ⟨second + c.readLatency, event, fresh, ?_, ?_, delivered, valid,
    payload.1, payload.2⟩ <;> dsimp [begin] at firstBound secondBound <;> omega

/-- The newest enabled clocks in a fully serviced finite suffix have their
literal clock identities, independent of any earlier stalls. -/
theorem accepted_clock_suffix (enable : Nat → Bool) (start count : Nat) :
    ∀ index, index < count →
      (∀ time, start ≤ time → time < start + count → enable time = true) →
      (Blocks.SquareTransposer.acceptedBefore enable (start + count))[index]? =
        some (start + count - 1 - index) := by
  induction count with
  | zero => intro index bound _; omega
  | succ count ih =>
      intro index bound active
      have last := active (start + count) (by omega) (by omega)
      rw [show start + (count + 1) = (start + count) + 1 by omega,
        Blocks.SquareTransposer.acceptedBefore_succ, last]
      simp only [↓reduceIte]
      cases index with
      | zero => simp
      | succ index =>
          rw [List.getElem?_cons_succ, ih index (by omega)
            (fun time lower upper => active time lower (by omega))]
          congr 1
          omega

theorem previous_clock_suffix (enable : Nat → Bool) (start delay time : Nat)
    (active : ∀ clock, start ≤ clock → enable clock = true)
    (filled : start + delay ≤ time) :
    Blocks.SquareTransposer.previousClock delay enable time = some (time - delay) := by
  by_cases zero : delay = 0
  · simp [Blocks.SquareTransposer.previousClock, zero]
  · have recent := accepted_clock_suffix enable (time - delay) delay (delay - 1)
      (by omega) (fun clock lower _ => active clock (by omega))
    rw [Nat.sub_add_cancel (by omega : delay ≤ time)] at recent
    have clock : time - 1 - (delay - 1) = time - delay := by omega
    rw [clock] at recent
    simpa only [Blocks.SquareTransposer.previousClock, zero, ↓reduceIte] using recent

/-- Front delays, the registered barrel and back delays consume at most two
lane counts plus the barrel depth once service is continuous. Counter resets
may alter the selected lane but cannot make this supplying event old. -/
theorem transposer_fresh_origin (depth : Nat) (async : Bool)
    (enable reset : Nat → Bool) (start lower time lane : Nat)
    (active : ∀ clock, start ≤ clock → enable clock = true)
    (filled : start + lower + depth + 2 * Blocks.SquareTransposer.laneCount depth ≤ time) :
    ∃ source laneSource, lower ≤ source ∧ laneSource < Blocks.SquareTransposer.laneCount depth ∧
      Blocks.SquareTransposer.sourceOrigin depth async enable reset time lane =
        some (source, laneSource) := by
  let count := Blocks.SquareTransposer.laneCount depth
  let backDelay := count - 1 - lane
  let back := time - backDelay
  let front := back - depth
  have backBound : backDelay ≤ count := by dsimp [backDelay]; omega
  have backActive : ∀ clock, start + depth ≤ clock →
      Blocks.SquareTransposer.backService depth async enable clock = true := by
    intro clock bound
    cases async with
    | false => rfl
    | true =>
        simp only [Blocks.SquareTransposer.backService, ↓reduceIte,
          Blocks.SquareTransposer.outputService, show ¬clock < depth by omega]
        exact active _ (by omega)
  have backClock := previous_clock_suffix
    (Blocks.SquareTransposer.backService depth async enable) (start + depth) backDelay time
    backActive (by dsimp [count] at backBound; omega)
  let selected := Blocks.SquareTransposer.negResidue count
    (lane + Blocks.SquareTransposer.negResidue count
      (Blocks.SquareTransposer.epochCount enable reset front))
  have selectedBound : selected < count :=
    Blocks.SquareTransposer.negResidue_lt (Blocks.SquareTransposer.laneCount_pos depth)
  have frontClock := previous_clock_suffix enable start selected front active
    (by dsimp [front, back, count] at *; omega)
  refine ⟨front - selected, selected, ?_, selectedBound, ?_⟩
  · dsimp [front, back, count] at *
    omega
  · unfold Blocks.SquareTransposer.sourceOrigin
    change (Blocks.SquareTransposer.previousClock backDelay
      (Blocks.SquareTransposer.backService depth async enable) time).bind _ = _
    rw [backClock]
    simp only [Option.bind_some,
      show ¬time - backDelay < depth by dsimp [count] at backBound; omega, ↓reduceIte]
    change (Blocks.SquareTransposer.previousClock selected enable front).map
      (fun source => (source, selected)) = _
    rw [frontClock]
    rfl

theorem reorder_enable_suffix (c : FftUnscrambler.CircuitConfig) (input : FftUnscrambler.Input)
    (start : Nat)
    (active : ∀ time, start ≤ time → FftUnscrambler.inputService c input time = true)
    (constant : c.async = false → c.synchronousEnable = true) :
    ∀ time, start + c.logLanes ≤ time → (FftUnscrambler.reorderInput c input time).en = true := by
  intro time filled
  rw [FftUnscrambler.intermediate_enable_exact]
  cases async : c.async with
  | false => simpa only [FftUnscrambler.intermediateEnable, async,
      Bool.false_eq_true, ↓reduceIte] using constant async
  | true =>
      simp only [FftUnscrambler.intermediateEnable, async, ↓reduceIte,
        Blocks.SquareTransposer.outputService, show ¬time < c.logLanes by omega]
      exact active _ (by omega)

/-- The final child's complete original clock/stream/lane identity is fresh
at arbitrarily late serviced outputs. This covers identity, order two and the
general feedback drawing uniformly, and allows arbitrary finite async startup
and arbitrary sync histories. It does not assert delivery of every input cell. -/
theorem final_fresh_origin (c : FftUnscrambler.CircuitConfig)
    (raw : ReorderFamily.RawConfig) (resolved : ReorderFamily.resolve raw = .ready c.reorder)
    (single : c.reorder.mode ≠ .doubleBuffer) (compatible : FftUnscrambler.ConfigCompatible c)
    (input : FftUnscrambler.Input) (initial : Nat → ReorderFamily.LaneData)
    (start : Nat)
    (active : ∀ time, start ≤ time → FftUnscrambler.inputService c input time = true)
    (constant : c.async = false → c.synchronousEnable = true)
    (lower stream lane : Nat) (streamBound : stream < c.streams)
    (laneBound : lane < FftUnscrambler.laneCount c) :
    ∃ (time : Nat) (original : FftUnscrambler.InputEvent),
      lower ≤ time ∧ lower ≤ original.clock ∧ original.stream = stream ∧
      original.lane < FftUnscrambler.laneCount c ∧
      FftUnscrambler.originalEvent c input initial time stream lane = some original ∧
      (FftUnscrambler.reorderAt c input initial time).valid = true ∧
      FftUnscrambler.publicLane c input initial time stream lane =
        (⟨input.data original.clock original.stream original.lane %
            FftUnscrambler.radix (FftUnscrambler.complexWidth c),
          FftUnscrambler.complexWidth c, false, 0⟩ : ReorderFamily.Word) := by
  let sourceLower := start + lower + c.logLanes + 2 * FftUnscrambler.laneCount c
  have positive := (ReorderFamily.resolve_wellFormed raw c.reorder resolved).1.1
  obtain ⟨time, event, eventBound, timeBound, _, origin, valid, _, _⟩ :=
    nondouble_fresh_production c.reorder (FftUnscrambler.reorderInput c input) initial
      positive single (start + c.logLanes) (reorder_enable_suffix c input start active constant)
      sourceLower
  obtain ⟨source, sourceLane, fresh, sourceBound, transposed⟩ :=
    transposer_fresh_origin c.logLanes c.async (FftUnscrambler.inputService c input) input.sync
      start lower event (FftUnscrambler.laneIndex c lane).val active eventBound
  let original : FftUnscrambler.InputEvent := ⟨source, stream, sourceLane⟩
  have present : FftUnscrambler.originalEvent c input initial time stream lane = some original := by
    unfold FftUnscrambler.originalEvent
    rw [show (FftUnscrambler.reorderAt c input initial time).origin = some event from origin]
    simp only [Option.bind_some]
    rw [show FftUnscrambler.laneOrigin c input event lane = some (source, sourceLane) from transposed]
    rfl
  have payload := FftUnscrambler.original_event_payload c input initial time stream lane original
    compatible streamBound (by simpa only [compatible.lanes] using laneBound) present
  exact ⟨time, original, by dsimp [sourceLower] at timeBound; omega,
    fresh, rfl, sourceBound, present, valid, payload.2⟩

/-- A generic payload predicate, once written, survives all later writes that
also satisfy it. This is a statement about ghost labels as well as data. -/
theorem memory_property_after_write {N : Nat} {α : Type} (property : α → Prop)
    (initial : Fin N → α) (write : Nat → Bool) (address : Nat → Fin N) (data : Nat → α)
    (start : Nat) (written : write start = true)
    (fresh : ∀ time, start ≤ time → property (data time)) (later : Nat) :
    property (Reorder.HW.mem initial write address data (start + 1 + later) (address start)) := by
  induction later with
  | zero =>
      simp only [Nat.add_zero, Reorder.HW.mem, written, ↓reduceIte, Function.update_self]
      exact fresh start (Nat.le_refl _)
  | succ later ih =>
      rw [show start + 1 + (later + 1) = (start + 1 + later) + 1 by omega,
        Reorder.HW.mem]
      split
      · by_cases same : address start = address (start + 1 + later)
        · rw [same, Function.update_self]
          exact fresh _ (by omega)
        · rw [Function.update_of_ne same]
          exact ih
      · exact ih

/-- A finite RAM with eventually enabled shared reads/writes eventually stops
returning any old label. Cells never selected after the cutoff need no write.
For each selected cell, its first post-cutoff write suffices. -/
theorem memory_read_eventually {N : Nat} {α : Type} (property : α → Prop)
    (initial : Fin N → α) (write : Nat → Bool) (address : Nat → Fin N) (data : Nat → α)
    (enabled : FftUnscrambler.Eventually (fun time => write time = true))
    (fresh : FftUnscrambler.Eventually (fun time => property (data time))) :
    FftUnscrambler.Eventually (fun time =>
      property (Reorder.HW.mem initial write address data time (address time))) := by
  classical
  obtain ⟨writeStart, writing⟩ := enabled
  obtain ⟨dataStart, good⟩ := fresh
  let start := writeStart + dataStart
  let first : Fin N → Nat := fun cell =>
    if found : ∃ time, start ≤ time ∧ address time = cell then Nat.find found else 0
  let bound := (Finset.univ : Finset (Fin N)).sup first
  refine ⟨start + 1 + bound, ?_⟩
  intro time late
  let cell := address time
  have found : ∃ clock, start ≤ clock ∧ address clock = cell := ⟨time, by omega, rfl⟩
  have chosen : first cell = Nat.find found := by simp only [first, dif_pos found]
  have firstSpec : start ≤ first cell ∧ address (first cell) = cell := by
    rw [chosen]
    exact Nat.find_spec found
  have firstBound : first cell ≤ bound := Finset.le_sup (Finset.mem_univ cell)
  have propertyAt := memory_property_after_write property initial write address data (first cell)
    (writing _ (by dsimp [start] at firstSpec; omega))
    (fun clock lower => good clock (by dsimp [start] at firstSpec; omega))
    (time - (first cell + 1))
  have clock : first cell + 1 + (time - (first cell + 1)) = time := by omega
  rw [clock, firstSpec.2] at propertyAt
  exact propertyAt

theorem delay_property_eventually {α : Type} (property : α → Prop)
    (latency : Nat) (initial : α) (data : Nat → α)
    (fresh : FftUnscrambler.Eventually (fun time => property (data time))) :
    FftUnscrambler.Eventually (fun time => property (Reorder.HW.dly latency initial data time)) := by
  obtain ⟨start, after⟩ := fresh
  refine ⟨start + latency, ?_⟩
  intro time late
  rw [Reorder.HW.dly, if_pos (by omega)]
  exact after _ (by omega)

theorem ram_property_eventually {N : Nat} {α : Type} (property : α → Prop)
    (latency : Nat) (zero : α) (initial : Fin N → α)
    (write : Nat → Bool) (address : Nat → Fin N) (data : Nat → α)
    (enabled : FftUnscrambler.Eventually (fun time => write time = true))
    (fresh : FftUnscrambler.Eventually (fun time => property (data time))) :
    FftUnscrambler.Eventually (fun time =>
      property (Reorder.HW.spram latency zero initial write address data time)) :=
  delay_property_eventually property latency zero _
    (memory_read_eventually property initial write address data enabled fresh)

def BcuCoreAfter (lower : Nat) : BcuBusOrigin → Prop
  | .core clock _ => lower ≤ clock
  | .registerStartup => False
  | .memoryInitial _ _ => False

def BcuNonInput (origin : BcuBusOrigin) : Prop :=
  ∀ clock second, origin ≠ .core clock second

theorem bcu_enable_eventually (p : Blocks.BiplexCplxUnscramblerP) (enable : Nat → Bool)
    (active : FftUnscrambler.Eventually (fun time => enable time = true))
    (constant : p.async = false → p.syncEnableDefault = true) :
    FftUnscrambler.Eventually (fun time => BiplexCplxUnscrambler.childEnable p enable time = true) := by
  cases async : p.async with
  | false => exact ⟨0, fun _ _ => by simp only [BiplexCplxUnscrambler.childEnable,
      async, Bool.false_eq_true, ↓reduceIte, constant async]⟩
  | true =>
      simpa only [BiplexCplxUnscrambler.childEnable, async, ↓reduceIte,
        HW.delayed, Reorder.HW.dly] using
        delay_property_eventually (fun value : Bool => value = true) 1 false enable active

theorem first_barrel_fresh (p : Blocks.BiplexCplxUnscramblerP) (sync enable : Nat → Bool)
    (second : Bool) (lower : Nat) :
    FftUnscrambler.Eventually (fun time => BcuCoreAfter lower
      (originBarrel p sync enable .registerStartup
        (fun clock => .core clock false) (fun clock => .core clock true) second time)) := by
  refine ⟨lower + 1, ?_⟩
  intro time late
  unfold originBarrel
  rw [Reorder.HW.dly, if_pos (by omega)]
  split <;> cases second <;> exact (by change lower ≤ time - 1; omega)

theorem bcu_child_origin_fresh (p : Blocks.BiplexCplxUnscramblerP) (positive : 0 < p.FFTSize)
    (sync enable : Nat → Bool)
    (active : FftUnscrambler.Eventually (fun time => enable time = true))
    (constant : p.async = false → p.syncEnableDefault = true) (second : Bool) (lower : Nat) :
    FftUnscrambler.Eventually (fun time =>
      BcuCoreAfter lower (bcuChildOrigin p positive sync enable second time)) := by
  let config := bcuOriginConfig p positive second sync enable
  have enabling : FftUnscrambler.Eventually (fun time => config.en time = true) :=
    bcu_enable_eventually p enable active constant
  have incoming : FftUnscrambler.Eventually (fun time => BcuCoreAfter lower (config.din 0 time)) :=
    first_barrel_fresh p sync enable second lower
  by_cases small : second = false ∧ p.FFTSize ≤ 2
  · have writing : FftUnscrambler.Eventually (fun time => config.o1We time = true) :=
      delay_property_eventually (fun value : Bool => value = true) config.rep false _
        (delay_property_eventually (fun value : Bool => value = true) (2 + config.ml) false _ enabling)
    have data := delay_property_eventually (BcuCoreAfter lower) config.o1P config.z
      (config.din 0) incoming
    have memory := ram_property_eventually (BcuCoreAfter lower) (config.bl + config.fl)
      config.z (fun _ => config.z) config.o1We config.o1Ctr (config.o1Din 0) writing data
    simpa only [bcuChildOrigin, if_pos small, Reorder.HW.Cfg.o1Dout] using memory
  · have writing : FftUnscrambler.Eventually (fun time => config.o2We time = true) :=
      delay_property_eventually (fun value : Bool => value = true) config.rep false _
        (delay_property_eventually (fun value : Bool => value = true) (config.ml + 1) false _ enabling)
    have data := delay_property_eventually (BcuCoreAfter lower) config.o2P config.z
      (config.din 0) incoming
    have memory := ram_property_eventually (BcuCoreAfter lower) (config.bl + config.fl)
      config.z config.ram0 config.o2We config.o2Addr (config.o2Din 0) writing data
    simpa only [bcuChildOrigin, if_neg small, Reorder.HW.Cfg.o2Dout,
      Reorder.HW.Cfg.bufRam, config, bcuOriginConfig, ↓reduceIte] using memory

/-- With the actual synchronous service Constant enabled, every sufficiently
late BCU word has a genuine, arbitrarily fresh core bus event. No reset pattern
or ideal permutation assertion is needed. Async startup is arbitrary finite. -/
theorem bcu_bus_origin_fresh (p : Blocks.BiplexCplxUnscramblerP) (positive : 0 < p.FFTSize)
    (sync enable : Nat → Bool)
    (active : FftUnscrambler.Eventually (fun time => enable time = true))
    (constant : p.async = false → p.syncEnableDefault = true) (lower : Nat) :
    ∃ start, ∀ time, start ≤ time → ∀ second,
      BcuCoreAfter lower (bcuBusOrigin p positive sync enable second time) := by
  obtain ⟨leftStart, left⟩ := bcu_child_origin_fresh p positive sync enable active constant false lower
  obtain ⟨rightStart, right⟩ := bcu_child_origin_fresh p positive sync enable active constant true lower
  refine ⟨leftStart + rightStart + 1, ?_⟩
  intro time late second
  have first := left (time - 1) (by omega)
  have last := right (time - 1) (by omega)
  unfold bcuBusOrigin originBarrel
  rw [Reorder.HW.dly, if_pos (by omega)]
  split <;> cases second <;> assumption

theorem ram_no_write_property {N : Nat} {α : Type} (property : α → Prop)
    (latency : Nat) (zero : α) (initial : Fin N → α)
    (write : Nat → Bool) (address : Nat → Fin N) (data : Nat → α)
    (disabled : ∀ time, write time = false) (zeroGood : property zero)
    (initialGood : ∀ cell, property (initial cell)) (time : Nat) :
    property (Reorder.HW.spram latency zero initial write address data time) := by
  unfold Reorder.HW.spram Reorder.HW.dly
  split
  · change property (Reorder.HW.mem initial write address data (time - latency)
      (address (time - latency)))
    rw [Reorder.HW.mem_of_noWrite initial write address data (time - latency)
      (fun clock _ => disabled clock) (time - latency) (Nat.le_refl _)]
    exact initialGood _
  · exact zeroGood

theorem bcu_child_disabled_noninput (p : Blocks.BiplexCplxUnscramblerP) (positive : 0 < p.FFTSize)
    (sync enable : Nat → Bool) (async : p.async = false) (constant : p.syncEnableDefault = false)
    (second : Bool) (time : Nat) :
    BcuNonInput (bcuChildOrigin p positive sync enable second time) := by
  let config := bcuOriginConfig p positive second sync enable
  have disabled (clock : Nat) : config.en clock = false := by
    simp only [config, bcuOriginConfig, Reorder.HW.Cfg.en,
      BiplexCplxUnscrambler.childEnable, async, Bool.false_eq_true, ↓reduceIte, constant]
  have zeroGood : BcuNonInput config.z := by intro clock side same; cases same
  by_cases small : second = false ∧ p.FFTSize ≤ 2
  · have writing (clock : Nat) : config.o1We clock = false := by
      simp only [Reorder.HW.Cfg.o1We, Reorder.HW.dly, disabled, ite_self]
    have noInput := ram_no_write_property BcuNonInput (config.bl + config.fl)
      config.z (fun _ => config.z) config.o1We config.o1Ctr (config.o1Din 0)
      writing zeroGood (fun _ => zeroGood) time
    simpa only [bcuChildOrigin, if_pos small, Reorder.HW.Cfg.o1Dout] using noInput
  · have writing (clock : Nat) : config.o2We clock = false := by
      simp only [Reorder.HW.Cfg.o2We, Reorder.HW.dly, disabled, ite_self]
    have initialGood (cell : Fin (2 ^ p.FFTSize)) : BcuNonInput (config.ram0 cell) := by
      intro clock side same
      cases same
    have noInput := ram_no_write_property BcuNonInput (config.bl + config.fl)
      config.z config.ram0 config.o2We config.o2Addr (config.o2Din 0)
      writing zeroGood initialGood time
    simpa only [bcuChildOrigin, if_neg small, Reorder.HW.Cfg.o2Dout,
      Reorder.HW.Cfg.bufRam, config, bcuOriginConfig, ↓reduceIte] using noInput

theorem bcu_bus_disabled_noninput (p : Blocks.BiplexCplxUnscramblerP) (positive : 0 < p.FFTSize)
    (sync enable : Nat → Bool) (async : p.async = false) (constant : p.syncEnableDefault = false)
    (second : Bool) (time : Nat) :
    BcuNonInput (bcuBusOrigin p positive sync enable second time) := by
  have left := bcu_child_disabled_noninput p positive sync enable async constant false (time - 1)
  have right := bcu_child_disabled_noninput p positive sync enable async constant true (time - 1)
  unfold bcuBusOrigin originBarrel
  by_cases filled : 1 ≤ time
  · rw [Reorder.HW.dly, if_pos filled]
    split <;> cases second <;> assumption
  · rw [Reorder.HW.dly, if_neg filled]
    intro clock side same
    cases same

end Service

theorem disabled_bcu_has_no_core_event (network : Network) (env : Environment network)
    (core : CoreTrace) (async : network.source.async = false)
    (constant : network.bcuSyncEnable = false) (second : Bool) (time : Nat) :
    Service.BcuNonInput (bcuBusOrigin (bcuConfig network) (bcu_config_positive network)
      (completedCoreSync env core) (completedCoreEnable env core) second time) :=
  Service.bcu_bus_disabled_noninput (bcuConfig network) (bcu_config_positive network)
    (completedCoreSync env core) (completedCoreEnable env core)
    ((bcu_async network).trans async) constant second time

def liveFinalInput (network : Network) (env : Environment network) (input : Nat → Input) :
    FftUnscrambler.Input :=
  finalInput network env (directTrace network env input
    (biplexTrace network env (coreTrace network env input)))

/-- Actual upstream valid propagation supplies the final transposer's eventual
service. The synchronous source uses its own enable. Asynchronous startup
is bounded by the composed core/BCU/direct control delay. -/
theorem live_final_input_service (network : Network) (env : Environment network)
    (input : Nat → Input) (config : FftUnscrambler.CircuitConfig)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config)
    (fullRate : ∀ time, (input time).enable = true) :
    ∀ time, finalInputEnableLatency network env ≤ time →
      FftUnscrambler.inputService config (liveFinalInput network env input) time = true := by
  have asyncEq := (final_config_source network config ready).2.2.2.1
  intro time filled
  cases async : network.source.async with
  | false =>
      have selected : config.async = false := asyncEq.trans async
      simp only [FftUnscrambler.inputService, selected, Bool.false_eq_true, ↓reduceIte]
  | true =>
      have selected : config.async = true := asyncEq.trans async
      simp only [FftUnscrambler.inputService, selected, ↓reduceIte]
      exact full_rate_final_input_enabled_suffix network env input async fullRate time filled

/-- Fresh original events and their exact ancestry/payload occur at arbitrarily
late public clocks in the actual parent. This applies to every successful
identity, order-two or general final drawing and both interface modes. Source
sync is unrestricted. Only the source's unset synchronous Constant must be
resolved to true when it is used. No child-output behavior is a premise. -/
theorem enabled_final_fresh_events (network : Network) (env : Environment network)
    (input : Nat → Input) (config : FftUnscrambler.CircuitConfig)
    (enabled : network.source.unscramble = true)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config)
    (selected : network.final = .reorder config enabled ready)
    (constant : network.source.async = false → network.finalSyncEnable = true)
    (fullRate : ∀ time, (input time).enable = true)
    (lower stream lane : Nat) (streamBound : stream < streams network.source)
    (laneBound : lane < lanes network.source) :
    ∃ (time : Nat) (original : FftUnscrambler.InputEvent),
      lower ≤ time ∧ lower ≤ original.clock ∧ original.stream = stream ∧
      original.lane < lanes network.source ∧
      FftUnscrambler.originalEvent config (liveFinalInput network env input)
        env.finalInitial time stream lane = some original ∧
      (execute network env input time).valid =
        (if network.source.async then some (some true) else none) ∧
      publicAncestry network env input time stream lane =
        .truncate (2 * (finalWidth network.source).toNat)
          (finalInputAncestry network env input original.clock original.stream original.lane) ∧
      (execute network env input time).data stream lane = some
        ⟨2 * (finalWidth network.source).toNat,
          (liveFinalInput network env input).data original.clock original.stream original.lane %
            2 ^ (2 * (finalWidth network.source).toNat)⟩ := by
  obtain ⟨sourceStreams, sourceLanes, _, sourceAsync, compatible⟩ :=
    final_config_source network config ready
  have source := FftUnscrambler.resolveCircuit_source _ _ _ config ready
  have childReady := source.2.2.1
  have single := FftUnscrambler.child_ready_single_buffer _ _ childReady rfl rfl
  have syncEq : config.synchronousEnable = network.finalSyncEnable :=
    congrArg FftUnscrambler.CircuitConfig.synchronousEnable source.2.2.2
  have sourceConstant : config.async = false → config.synchronousEnable = true := by
    intro synchronous
    exact syncEq.trans (constant (sourceAsync.symm.trans synchronous))
  obtain ⟨time, original, timeBound, fresh, sameStream, originalLane, present, valid, _⟩ :=
    Service.final_fresh_origin config _ childReady single compatible
      (liveFinalInput network env input) env.finalInitial (finalInputEnableLatency network env)
      (live_final_input_service network env input config ready fullRate) sourceConstant
      lower stream lane (by simpa only [sourceStreams] using streamBound)
      (by simpa only [sourceLanes] using laneBound)
  have ancestry := reordered_ancestry_substitution network env input config enabled ready selected
    time stream lane streamBound laneBound original present
  have publicValid : (execute network env input time).valid =
      (if network.source.async then some (some true) else none) := by
    rw [execute_reorder network env input config enabled ready selected]
    change (FftUnscrambler.runAt config (liveFinalInput network env input)
      env.finalInitial time).valid.map some = _
    simp only [FftUnscrambler.runAt, FftUnscrambler.observe, valid, sourceAsync]
    cases network.source.async <;> rfl
  exact ⟨time, original, timeBound, fresh, sameStream,
    by simpa only [sourceLanes] using originalLane, present, publicValid,
    ancestry.2.1, ancestry.2.2⟩

/-- A finite bound on every actual direct output path, used only to discard
startup before claiming that a final event carries a present arithmetic word. -/
def tailDataFill (network : Network) (env : Environment network) : Nat :=
  (Finset.univ : Finset (Fin (lanes network.source))).sup
    (fun lane => tailLatency network env lane.val)

theorem tail_latency_le_fill (network : Network) (env : Environment network)
    (lane : Nat) (bound : lane < lanes network.source) :
    tailLatency network env lane ≤ tailDataFill network env := by
  exact Finset.le_sup (f := fun index : Fin (lanes network.source) =>
    tailLatency network env index.val) (Finset.mem_univ ⟨lane, bound⟩)

/-- Complete enabled-final progress with a genuine direct arithmetic word:
the final original event and its direct-stage source clock are both arbitrarily
fresh, the word is present before completion, and the same word and ancestry
reach the actual public port. The accepted TotalNetwork condition is a
primitive numerical-mode condition, not a desired child-output assumption. -/
theorem enabled_final_fresh_payload (network : Network)
    (total : FftDirectFamily.TotalNetwork network.direct) (env : Environment network)
    (input : Nat → Input) (config : FftUnscrambler.CircuitConfig)
    (enabled : network.source.unscramble = true)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config)
    (selected : network.final = .reorder config enabled ready)
    (constant : network.source.async = false → network.finalSyncEnable = true)
    (fullRate : ∀ time, (input time).enable = true)
    (lower stream lane : Nat) (streamBound : stream < streams network.source)
    (laneBound : lane < lanes network.source) :
    ∃ (time : Nat) (original : FftUnscrambler.InputEvent) (event : Nat) (word : PackedWord),
      lower ≤ time ∧ lower ≤ original.clock ∧ lower ≤ event ∧ original.stream = stream ∧
      original.lane < lanes network.source ∧
      FftUnscrambler.originalEvent config (liveFinalInput network env input)
        env.finalInitial time stream lane = some original ∧
      (directTrace network env input (biplexTrace network env (coreTrace network env input))
        original.clock).data original.stream original.lane = some word ∧
      tailOrigin network env input original.lane original.clock = some event ∧
      (execute network env input time).data stream lane = some
        ⟨2 * (finalWidth network.source).toNat, word.bits %
          2 ^ (2 * (finalWidth network.source).toNat)⟩ ∧
      (execute network env input time).valid =
        (if network.source.async then some (some true) else none) ∧
      publicAncestry network env input time stream lane =
        .truncate (2 * (finalWidth network.source).toNat)
          (directOutputAncestry network env input original.clock original.stream original.lane) := by
  obtain ⟨time, original, timeBound, fresh, sameStream, originalLane, present, valid,
      ancestry, payload⟩ := enabled_final_fresh_events network env input config enabled ready
    selected constant fullRate (lower + tailDataFill network env) stream lane streamBound laneBound
  have pathBound := tail_latency_le_fill network env original.lane originalLane
  let event := original.clock - tailLatency network env original.lane
  have eventBound : lower ≤ event := by dsimp [event]; omega
  have clock : event + tailLatency network env original.lane = original.clock := by
    dsimp [event]
    omega
  obtain ⟨word, arithmetic, tailEvent⟩ := tail_numeric_delivery network total env input
    original.stream original.lane event (by simpa only [sameStream] using streamBound) originalLane
  rw [clock] at arithmetic tailEvent
  have value : (liveFinalInput network env input).data
      original.clock original.stream original.lane = word.bits := by
    simp only [liveFinalInput, finalInput, arithmetic, Option.map_some, Option.getD_some]
  rw [value] at payload
  have actualAncestry : finalInputAncestry network env input
      original.clock original.stream original.lane =
      directOutputAncestry network env input original.clock original.stream original.lane := by
    simp only [finalInputAncestry, arithmetic]
  rw [actualAncestry] at ancestry
  exact ⟨time, original, event, word, by omega, by omega, eventBound, sameStream,
    originalLane, present, arithmetic, tailEvent, payload, valid, ancestry⟩

/-! Root-event production through the complete parent.

`RootContributor` is a path in the exact typed ancestry expression. Pack and
Slice nodes remain in that expression: this relation does not discard their
widths or claim that every retained bus leaf influences every selected bit.
In particular it cannot repair the pinned source's width discrepancies.
-/

inductive RootContributor (event : RootEvent) : DataAncestry → Prop
  | input : RootContributor event (.input event)
  | pack {width : Nat} {values : List DataAncestry} {value : DataAncestry}
      (member : value ∈ values) (inside : RootContributor event value) :
      RootContributor event (.pack width values)
  | slice {actual requested index : Nat} {source : DataAncestry}
      (inside : RootContributor event source) :
      RootContributor event (.slice actual requested index source)
  | truncate {width : Nat} {source : DataAncestry}
      (inside : RootContributor event source) : RootContributor event (.truncate width source)
  | coreA {stage : Int} {second : Bool} {clock : Nat} {a real imag : DataAncestry}
      (inside : RootContributor event a) :
      RootContributor event (.coreArithmetic stage second clock a real imag)
  | coreReal {stage : Int} {second : Bool} {clock : Nat} {a real imag : DataAncestry}
      (inside : RootContributor event real) :
      RootContributor event (.coreArithmetic stage second clock a real imag)
  | coreImag {stage : Int} {second : Bool} {clock : Nat} {a real imag : DataAncestry}
      (inside : RootContributor event imag) :
      RootContributor event (.coreArithmetic stage second clock a real imag)
  | directA {stage group : Nat} {second : Bool} {clock : Nat} {a real imag : DataAncestry}
      (inside : RootContributor event a) :
      RootContributor event (.directArithmetic stage group second clock a real imag)
  | directReal {stage group : Nat} {second : Bool} {clock : Nat} {a real imag : DataAncestry}
      (inside : RootContributor event real) :
      RootContributor event (.directArithmetic stage group second clock a real imag)
  | directImag {stage group : Nat} {second : Bool} {clock : Nat} {a real imag : DataAncestry}
      (inside : RootContributor event imag) :
      RootContributor event (.directArithmetic stage group second clock a real imag)

def FreshRoot (lower : Nat) (ancestry : DataAncestry) : Prop :=
  ∃ event, lower ≤ event.clock ∧ RootContributor event ancestry

namespace Service

theorem fresh_root_slice (lower actual requested index : Nat) (source : DataAncestry)
    (fresh : FreshRoot lower source) :
    FreshRoot lower (.slice actual requested index source) := by
  obtain ⟨event, bound, inside⟩ := fresh
  exact ⟨event, bound, .slice inside⟩

theorem lift_core_fresh (p : Parameters) (positive : 0 < busLanes p)
    (lower : Nat) (lineage : Blocks.BiplexCoreFamily.Lineage)
    (fresh : CoreService.FreshLineage lower lineage) :
    FreshRoot lower (liftCoreLineage p lineage) := by
  revert fresh
  induction lineage with
  | input clock second =>
      intro fresh
      refine ⟨rootBusEvent p clock second 0, fresh, ?_⟩
      exact .pack (List.mem_map.mpr ⟨0, List.mem_range.mpr positive, rfl⟩) .input
  | startup => intro fresh; exact False.elim fresh
  | absentWire clock second => intro fresh; exact False.elim fresh
  | arithmetic stage second clock a real imag aIH realIH imagIH =>
      intro fresh
      rcases fresh with fromA | fromReal | fromImag
      · obtain ⟨event, bound, inside⟩ := aIH fromA
        exact ⟨event, bound, .coreA inside⟩
      · obtain ⟨event, bound, inside⟩ := realIH fromReal
        exact ⟨event, bound, .coreReal inside⟩
      · obtain ⟨event, bound, inside⟩ := imagIH fromImag
        exact ⟨event, bound, .coreImag inside⟩

theorem actual_core_enable_eventually (network : Network) (env : Environment network)
    (input : Nat → Input) (fullRate : ∀ time, (input time).enable = true) :
    FftUnscrambler.Eventually (fun time =>
      completedCoreEnable env (coreTrace network env input) time = true) := by
  cases async : network.source.async with
  | false => exact ⟨0, fun _ _ => by
      simp only [completedCoreEnable, async, Bool.false_eq_true, ↓reduceIte]⟩
  | true =>
      refine ⟨coreControlLatency network env, ?_⟩
      intro time late
      have delivered := core_control_completion_unused_after_fill network env input async
        (time - coreControlLatency network env)
      rw [Nat.sub_add_cancel late, fullRate] at delivered
      exact delivered

theorem direct_entry_fresh (network : Network) (env : Environment network)
    (input : Nat → Input) (lower time : Nat)
    (incoming : ∀ stream lane, FreshRoot lower (biplexAncestry network env input time stream lane))
    (second : Bool) : FreshRoot lower (directEntryAncestry network env input time second) := by
  have positiveStreams : 0 < streams network.source := by
    have positive := network.parentReady.2.2.1
    unfold streams
    omega
  have positive : 0 < FftDirectFamily.firstHalfLanes network.direct.source := by
    unfold FftDirectFamily.firstHalfLanes
    rw [direct_streams]
    exact Nat.mul_pos positiveStreams (Nat.pow_pos (by decide))
  obtain ⟨event, bound, inside⟩ := incoming
    (0 % FftDirectFamily.streamCount network.direct.source)
    (0 / FftDirectFamily.streamCount network.direct.source +
      if second then 2 ^ (FftDirectFamily.stageCount network.direct.source - 1) else 0)
  exact ⟨event, bound,
    .pack (List.mem_map.mpr ⟨0, List.mem_range.mpr positive, rfl⟩) inside⟩

/-- The actual generated direct cascade substitutes fresh BCU ancestry at the
same source-frame clock as its accepted numeric delivery. Every intermediate
selected word is present under the finite primitive arithmetic condition. -/
theorem direct_stage_fresh_at (network : Network)
    (total : FftDirectFamily.TotalNetwork network.direct) (env : Environment network)
    (input : Nat → Input) (lower event : Nat)
    (entry : ∀ second, FreshRoot lower (directEntryAncestry network env input event second))
    (stage group : Nat) (stageBound : stage < FftDirectFamily.stageCount network.direct.source)
    (groupBound : group < 2 ^ stage) (second : Bool) :
    FreshRoot lower (directStageAncestry network env input stage group
      (event + FftDirectFamily.pathDataLatency network.direct env.direct stage group) second) := by
  induction stage generalizing group second with
  | zero =>
      rw [FftDirectFamily.pathDataLatency, direct_ancestry_delivery]
      obtain ⟨root, bound, inside⟩ := entry false
      exact ⟨root, bound, .directA inside⟩
  | succ stage ih =>
      rw [FftDirectFamily.pathDataLatency, ← Nat.add_assoc, direct_ancestry_delivery]
      have ancestorBound := FftDirectFamily.ancestor_group_is_generated stage group groupBound
      have previousFresh := ih (group / 2) (by omega) ancestorBound (decide (group % 2 ≠ 0))
      obtain ⟨plus, minus, plusPresent, minusPresent⟩ :=
        FftDirectFamily.stage_outputs_present network.direct total env.direct
          (tailInput network env input) stage (group / 2) event (by omega) ancestorBound
      have selected : ∃ word, FftDirectFamily.selectedButterflyBus group
          (FftDirectFamily.stageTrace network.direct env.direct (tailInput network env input)
            stage (group / 2)
            (event + FftDirectFamily.pathDataLatency network.direct env.direct stage (group / 2))) =
          some word := by
        by_cases choosePlus : group % 2 = 0
        · exact ⟨plus, by simp only [FftDirectFamily.selectedButterflyBus, choosePlus,
            ↓reduceIte, plusPresent]⟩
        · exact ⟨minus, by simp only [FftDirectFamily.selectedButterflyBus, choosePlus,
            ↓reduceIte, minusPresent]⟩
      obtain ⟨word, present⟩ := selected
      obtain ⟨root, bound, inside⟩ := previousFresh
      refine ⟨root, bound, .directA ?_⟩
      simp only [directOperandAncestry, directInternalAncestry, present]
      exact .slice inside

theorem direct_output_fresh_at (network : Network)
    (total : FftDirectFamily.TotalNetwork network.direct) (env : Environment network)
    (input : Nat → Input) (lower event stream lane : Nat)
    (entry : ∀ second, FreshRoot lower (directEntryAncestry network env input event second)) :
    FreshRoot lower (directOutputAncestry network env input
      (event + tailLatency network env lane) stream lane) := by
  let internal := FftDirectFamily.bitReverse (FftDirectFamily.stageCount network.direct.source) lane
  let last := FftDirectFamily.stageCount network.direct.source - 1
  have generated := FftDirectFamily.final_child_is_generated network.direct lane
  have fresh := direct_stage_fresh_at network total env input lower event entry last (internal / 2)
    generated.1 generated.2 (decide (internal % 2 ≠ 0))
  obtain ⟨plus, minus, plusPresent, minusPresent⟩ :=
    FftDirectFamily.stage_outputs_present network.direct total env.direct
      (tailInput network env input) last (internal / 2) event generated.1 generated.2
  have selected : ∃ word, FftDirectFamily.selectedButterflyBus internal
      (FftDirectFamily.stageTrace network.direct env.direct (tailInput network env input)
        last (internal / 2) (event + tailLatency network env lane)) = some word := by
    by_cases choosePlus : internal % 2 = 0
    · exact ⟨plus, by simpa only [FftDirectFamily.selectedButterflyBus, choosePlus,
        ↓reduceIte, tailLatency, FftDirectFamily.finalPathLatency] using plusPresent⟩
    · exact ⟨minus, by simpa only [FftDirectFamily.selectedButterflyBus, choosePlus,
        ↓reduceIte, tailLatency, FftDirectFamily.finalPathLatency] using minusPresent⟩
  obtain ⟨word, present⟩ := selected
  change FreshRoot lower (match FftDirectFamily.selectedButterflyBus internal
      (FftDirectFamily.stageTrace network.direct env.direct (tailInput network env input)
        last (internal / 2) (event + tailLatency network env lane)) with
    | none => .directAbsent (event + tailLatency network env lane) stream lane
    | some value => .slice value.width (FftDirectFamily.finalWordWidth network.direct.source) stream
        (directStageAncestry network env input last (internal / 2)
          (event + tailLatency network env lane) (decide (internal % 2 ≠ 0))))
  rw [present]
  exact fresh_root_slice _ _ _ _ _ fresh

end Service

/-- Productive BCU service preserves arbitrarily fresh root-event ancestry,
not just a later core output timestamp. The exact accepted core numerical
presence excludes a completion label at the BCU boundary. -/
theorem biplex_root_fresh_suffix (network : Network)
    (total : CoreService.TotalCore network.core.stages) (env : Environment network)
    (input : Nat → Input)
    (constant : network.source.async = false → network.bcuSyncEnable = true)
    (fullRate : ∀ time, (input time).enable = true) (lower : Nat) :
    ∃ start, ∀ time, start ≤ time → ∀ stream lane,
      FreshRoot lower (biplexAncestry network env input time stream lane) := by
  obtain ⟨coreStart, coreFresh⟩ := core_fresh_suffix network env input total 0
    (fun time _ => fullRate time) lower
  have enabling := Service.actual_core_enable_eventually network env input fullRate
  have childConstant : (bcuConfig network).async = false →
      (bcuConfig network).syncEnableDefault = true := by
    intro synchronous
    change network.bcuSyncEnable = true
    exact constant ((bcu_async network).symm.trans synchronous)
  obtain ⟨start, originFresh⟩ := Service.bcu_bus_origin_fresh
    (bcuConfig network) (bcu_config_positive network)
    (completedCoreSync env (coreTrace network env input))
    (completedCoreEnable env (coreTrace network env input)) enabling childConstant coreStart
  have positive : 0 < busLanes network.source := by
    have streamPositive : 0 < streams network.source := by
      have p := network.parentReady.2.2.1
      unfold streams
      omega
    exact Nat.mul_pos streamPositive (Nat.pow_pos (by decide))
  refine ⟨start, ?_⟩
  intro time late stream lane
  have fresh := originFresh time late (decide (lane % 2 = 1))
  unfold biplexAncestry
  apply Service.fresh_root_slice
  cases origin : bcuBusOrigin (bcuConfig network) (bcu_config_positive network)
      (completedCoreSync env (coreTrace network env input))
      (completedCoreEnable env (coreTrace network env input)) (decide (lane % 2 = 1)) time with
  | core clock second =>
      rw [origin] at fresh
      have actual := coreFresh clock fresh second
      simpa only [liftBcuOrigin, actual.1, ↓reduceIte] using
        Service.lift_core_fresh network.source positive lower
          ((coreTrace network env input).lineage clock second) actual.2
  | registerStartup =>
      exact False.elim (by simpa only [origin, Service.BcuCoreAfter] using fresh)
  | memoryInitial second address =>
      exact False.elim (by simpa only [origin, Service.BcuCoreAfter] using fresh)

/-- Every sufficiently late direct output has fresh root ancestry. The finite
maximum of actual path delays handles all output lanes together. -/
theorem tail_root_fresh_suffix (network : Network)
    (coreTotal : CoreService.TotalCore network.core.stages)
    (directTotal : FftDirectFamily.TotalNetwork network.direct) (env : Environment network)
    (input : Nat → Input)
    (constant : network.source.async = false → network.bcuSyncEnable = true)
    (fullRate : ∀ time, (input time).enable = true) (lower : Nat) :
    ∃ start, ∀ time, start ≤ time → ∀ stream lane, lane < lanes network.source →
      FreshRoot lower (directOutputAncestry network env input time stream lane) := by
  obtain ⟨bcuStart, bcuFresh⟩ :=
    biplex_root_fresh_suffix network coreTotal env input constant fullRate lower
  refine ⟨bcuStart + tailDataFill network env, ?_⟩
  intro time late stream lane laneBound
  have pathBound := tail_latency_le_fill network env lane laneBound
  let event := time - tailLatency network env lane
  have afterBcu : bcuStart ≤ event := by dsimp [event]; omega
  have clock : event + tailLatency network env lane = time := by dsimp [event]; omega
  have entry := Service.direct_entry_fresh network env input lower event
    (bcuFresh event afterBcu)
  have result := Service.direct_output_fresh_at network directTotal env input lower
    event stream lane entry
  rwa [clock] at result

/-- The enabled final stage actually emits present arithmetic words with
arbitrarily fresh original root events in their typed contributor ancestry.
Both synchronous enable constants are accounted for. Source sync, payload,
shifts and coefficient values are unrestricted; represented child startup is included. -/
theorem enabled_final_root_production (network : Network)
    (coreTotal : CoreService.TotalCore network.core.stages)
    (directTotal : FftDirectFamily.TotalNetwork network.direct) (env : Environment network)
    (input : Nat → Input) (config : FftUnscrambler.CircuitConfig)
    (enabled : network.source.unscramble = true)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config)
    (selected : network.final = .reorder config enabled ready)
    (bcuConstant : network.source.async = false → network.bcuSyncEnable = true)
    (finalConstant : network.source.async = false → network.finalSyncEnable = true)
    (fullRate : ∀ time, (input time).enable = true)
    (lower stream lane : Nat) (streamBound : stream < streams network.source)
    (laneBound : lane < lanes network.source) :
    ∃ (time : Nat) (original : FftUnscrambler.InputEvent) (event : Nat) (word : PackedWord),
      lower ≤ time ∧ lower ≤ original.clock ∧ lower ≤ event ∧
      FreshRoot lower (publicAncestry network env input time stream lane) ∧
      FftUnscrambler.originalEvent config (liveFinalInput network env input)
        env.finalInitial time stream lane = some original ∧
      (directTrace network env input (biplexTrace network env (coreTrace network env input))
        original.clock).data original.stream original.lane = some word ∧
      tailOrigin network env input original.lane original.clock = some event ∧
      (execute network env input time).data stream lane = some
        ⟨2 * (finalWidth network.source).toNat, word.bits %
          2 ^ (2 * (finalWidth network.source).toNat)⟩ ∧
      (execute network env input time).valid =
        (if network.source.async then some (some true) else none) := by
  obtain ⟨start, fresh⟩ := tail_root_fresh_suffix network coreTotal directTotal env input
    bcuConstant fullRate lower
  obtain ⟨time, original, event, word, timeBound, clockBound, eventBound, _, originalLane,
      originalAt, arithmetic, tailEvent, payload, valid, ancestry⟩ :=
    enabled_final_fresh_payload network directTotal env input config enabled ready selected
      finalConstant fullRate (lower + start) stream lane streamBound laneBound
  obtain ⟨root, rootBound, inside⟩ := fresh original.clock (by omega)
    original.stream original.lane originalLane
  have publicFresh : FreshRoot lower (publicAncestry network env input time stream lane) := by
    rw [ancestry]
    exact ⟨root, rootBound, .truncate inside⟩
  exact ⟨time, original, event, word, by omega, by omega, by omega, publicFresh,
    originalAt, arithmetic, tailEvent, payload, valid⟩

theorem full_rate_public_valid (network : Network) (env : Environment network)
    (input : Nat → Input) (fullRate : ∀ time, (input time).enable = true)
    (time : Nat) (filled : publicValidLatency network env ≤ time) :
    (execute network env input time).valid =
      (if network.source.async then some (some true) else none) := by
  cases async : network.source.async with
  | false =>
      simp only [async, Bool.false_eq_true, ↓reduceIte]
      have shape := public_valid_mode network env input time
      cases observed : (execute network env input time).valid with
      | none => rfl
      | some value =>
          rw [observed, async] at shape
          cases shape
  | true =>
      have delivered := root_valid_exact_clock network env input async
        (time - publicValidLatency network env)
      rw [Nat.sub_add_cancel filled, fullRate] at delivered
      simpa only [async, ↓reduceIte] using delivered

/-- The bypass branch also produces genuine root ancestry and present public
words with the actual serviced validity value at arbitrarily late clocks,
under the same productive BCU service. -/
theorem bypass_root_production (network : Network)
    (coreTotal : CoreService.TotalCore network.core.stages)
    (directTotal : FftDirectFamily.TotalNetwork network.direct) (env : Environment network)
    (input : Nat → Input) (disabled : network.source.unscramble = false)
    (constant : network.source.async = false → network.bcuSyncEnable = true)
    (fullRate : ∀ time, (input time).enable = true)
    (lower stream lane : Nat) (streamBound : stream < streams network.source)
    (laneBound : lane < lanes network.source) :
    ∃ time event word, lower ≤ time ∧ lower ≤ event ∧
      FreshRoot lower (publicAncestry network env input time stream lane) ∧
      (execute network env input time).data stream lane = some word ∧
      tailOrigin network env input lane time = some event ∧
      (execute network env input time).valid =
        (if network.source.async then some (some true) else none) := by
  obtain ⟨start, fresh⟩ := tail_root_fresh_suffix network coreTotal directTotal env input
    constant fullRate lower
  let event := lower + start + publicValidLatency network env
  let time := event + tailLatency network env lane
  obtain ⟨word, arithmetic, origin⟩ := tail_numeric_delivery network directTotal env input
    stream lane event streamBound laneBound
  have publicFresh : FreshRoot lower (publicAncestry network env input time stream lane) := by
    rw [bypass_ancestry_substitution network env input disabled]
    exact fresh time (by dsimp [time, event]; omega) stream lane laneBound
  refine ⟨time, event, word, by dsimp [time, event]; omega, by dsimp [event]; omega,
    publicFresh, ?_, origin, ?_⟩
  · rw [execute_bypass network env input disabled]
    exact arithmetic
  · exact full_rate_public_valid network env input fullRate time (by dsimp [time, event]; omega)

/-- End-to-end widths of the actual words at the two inputs of the public OR.
This also checks the direct path during start-up of both reduction registers. -/
private theorem or_mask_width (width : Nat) (words : List (Option PackedWord))
    (shape : ∀ member ∈ words, ∀ w, member = some w → w.width = width)
    (result : PackedWord) (present : FftDirectFamily.orWords words = some result) :
    result.width = if words.isEmpty then 0 else width := by
  induction words generalizing result with
  | nil => cases present; rfl
  | cons x xs ih =>
    cases x with
    | none => cases present
    | some w =>
      have head := shape (some w) (by simp) w rfl
      cases tail : FftDirectFamily.orWords xs with
      | none => simp [FftDirectFamily.orWords, tail] at present
      | some z =>
        have h := ih (fun y m => shape y (by simp [m])) z tail
        simp only [FftDirectFamily.orWords, tail] at present
        cases present
        change max w.width z.width = width
        rw [head, h]
        split <;> simp

theorem direct_mask_width (n : Network) (env : Environment n) (input : Nat → Input)
    (time : Nat) (word : PackedWord)
    (present : (directTrace n env input (biplexTrace n env (coreTrace n env input)) time).overflow =
      some word) : word.width = streams n.source := by
  let tail := directInput n env input (biplexTrace n env (coreTrace n env input))
  rw [← direct_streams]
  by_cases one : FftDirectFamily.stageCount n.direct.source = 1
  · unfold directTrace at present
    rw [FftDirectFamily.one_stage_overflow_bypass _ _ _ one,
      FftDirectFamily.stageTrace_is_child_execution] at present
    have hw := Blocks.BiplexCoreFamily.butterfly_overflow_width _ _ _ _ _ present
    rw [FftDirectFamily.each_child_source n.direct 0 0 (by omega) (by decide)] at hw
    simpa [ButterflyDirectFamily.overflowPortWidth, FftDirectFamily.stageParameters,
      FftDirectFamily.stageMultiplicity, one, FftDirectFamily.streamCount] using hw
  · change FftDirectFamily.combinedOverflow n.direct.source
      (FftDirectFamily.stageTrace n.direct env.direct tail) time = some word at present
    unfold FftDirectFamily.combinedOverflow at present
    rw [ite_eq_right one] at present
    cases time with
    | zero => cases present; rfl
    | succ time =>
      cases time with
      | zero => cases present; rfl
      | succ t =>
        let wide := FftDirectFamily.firstOverflowRegisters n.direct.source
          (FftDirectFamily.stageTrace n.direct env.direct tail) t
        let width := FftDirectFamily.streamCount n.direct.source
        let count := 2 ^ (FftDirectFamily.stageCount n.direct.source - 1)
        let slices := (List.range count).map fun g => FftDirectFamily.sliceWire width g wide
        have shape : ∀ member ∈ slices, ∀ w, member = some w → w.width = width := by
          intro member belongs w h
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp belongs
          cases hw : wide <;> simp [FftDirectFamily.sliceWire, hw] at h
          exact (congrArg ButterflyDirectFamily.PackedWord.width h).symm
        have widthEq := or_mask_width width slices shape word present
        have pos : 0 < count := Nat.two_pow_pos _
        have ne : slices.isEmpty = false := by simp [slices, Nat.ne_of_gt pos]
        rw [ne] at widthEq
        exact widthEq

theorem public_join_width_and_bits (n : Network) (env : Environment n) (input : Nat → Input)
    (time : Nat) (raw right : PackedWord)
    (leftPresent : ((coreTrace n env input).values time).overflow = some raw)
    (rightPresent : (directTrace n env input (biplexTrace n env (coreTrace n env input)) time).overflow =
      some right) :
    ∃ reduced, streamOverflow n.source (some raw) = some reduced ∧
      reduced.width = streams n.source ∧ right.width = streams n.source ∧
      (execute n env input (time + 1)).overflow =
        some ⟨streams n.source, overflowBits (streams n.source) reduced.bits right.bits⟩ := by
  obtain ⟨_, reduced, hr, hw⟩ := stream_overflow_width n env input time raw leftPresent
  rw [direct_streams] at hw
  have hd := direct_mask_width n env input time right rightPresent
  refine ⟨reduced, hr, hw, hd, ?_⟩
  rw [public_overflow_next_clock, leftPresent, hr, rightPresent]
  simp [specifiedOverflowJoin, hw, hd]

end Casper.FftFamily
