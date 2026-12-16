import CasperLean.Blocks.BiRealUnscr4xIdentity
import CasperLean.Blocks.BiRealUnscr4xWitnesses

/-! A legal, continuously serviced source trace can permanently lose original
events when synchronization is repeatedly asserted. This is an unbounded RAM
argument, not a bounded simulation: address one is written exactly once and is
never read after that write. The parent has no bypass around its front reorders.
-/
namespace Casper.BiRealUnscr4x.Counterexamples

open Casper.ReorderFamily

/-- Any property proved for every reported front event propagates through the
complete original-input ancestry. The premise is instantiated below by an
all-clock theorem for the actual front RAMs, not by a correctness assumption. -/
theorem public_pair_predicate (c : Config) (x : Inputs) (P : Identity.InputEvent → Prop)
    (frontSafe : ∀ side t e, Identity.frontIdentity c x side t = some e → P e)
    (k : Stream) (t : Nat) (p : Identity.PublicEvents)
    (hp : Identity.publicIdentity c x k t = some p) :
    P p.component.pair.left ∧ P p.component.pair.right := by
  have operandSafe (operand : Operand) (t : Nat) (e : Identity.InputEvent)
      (h : Identity.operandIdentity c x operand t = some e) : P e := by
    cases operand with
    | even => exact frontSafe false t e h
    | delayedOdd =>
      obtain ⟨s, _, he⟩ := Identity.bind_some _ _ _ h
      exact frontSafe true s e he
  have muxSafe (k : Stream) (t : Nat) (e : Identity.InputEvent)
      (h : Identity.muxIdentity c x k t = some e) : P e := by
    obtain ⟨s, _, he⟩ := Identity.bind_some _ _ _ h
    exact operandSafe _ s e he
  have arithmeticSafe (second : Bool) (t : Nat) (p : Identity.PairEvents)
      (h : Identity.arithmeticIdentity c x second t = some p) : P p.left ∧ P p.right := by
    obtain ⟨s, _, hp⟩ := Identity.bind_some _ _ _ h
    obtain ⟨hl, hr⟩ := Identity.pairOptions_some _ _ p hp
    exact ⟨muxSafe _ s p.left hl, muxSafe _ s p.right hr⟩
  have fanoutSafe (second : Bool) (t : Nat) (p : Identity.PairEvents)
      (h : Identity.fanoutIdentity c x second t = some p) : P p.left ∧ P p.right := by
    obtain ⟨s, _, hp⟩ := Identity.bind_some _ _ _ h
    exact arithmeticSafe second s p hp
  have delaySafe (t : Nat) (p : Identity.PairEvents)
      (h : Identity.delayedIdentity c x t = some p) : P p.left ∧ P p.right := by
    obtain ⟨s, _, hp⟩ := Identity.bind_some _ _ _ h
    exact fanoutSafe false s p hp
  have directSafe (k : Stream) (t : Nat) (p : Identity.ComponentEvents)
      (h : Identity.directIdentity c x k t = some p) : P p.pair.left ∧ P p.pair.right := by
    unfold Identity.directIdentity at h
    split at h
    next =>
      obtain ⟨q, hq, he⟩ := Identity.map_some _ _ _ h
      subst p
      exact delaySafe t q hq
    next =>
      split at h
      next =>
        obtain ⟨q, hq, he⟩ := Identity.map_some _ _ _ h
        subst p
        exact delaySafe t q hq
      next =>
        split at h
        next =>
          obtain ⟨q, hq, he⟩ := Identity.map_some _ _ _ h
          subst p
          exact fanoutSafe true t q hq
        next =>
          obtain ⟨q, hq, he⟩ := Identity.map_some _ _ _ h
          subst p
          exact fanoutSafe true t q hq
  have reverseSafe (k : Stream) (t : Nat) (p : Identity.ComponentEvents)
      (h : Identity.reverseIdentity c x k t = some p) : P p.pair.left ∧ P p.pair.right := by
    unfold Identity.reverseIdentity at h
    split at h
    next =>
      obtain ⟨s, _, hp⟩ := Identity.bind_some _ _ _ h
      exact directSafe k s p hp
    next => cases h
  have reorderedSafe (k : Stream) (t : Nat) (p : Identity.ComponentEvents)
      (h : Identity.reorderedIdentity c x k t = some p) : P p.pair.left ∧ P p.pair.right := by
    obtain ⟨s, _, hp⟩ := Identity.bind_some _ _ _ h
    exact reverseSafe k s p hp
  obtain ⟨o, _, hq⟩ := Identity.bind_some _ _ _ hp
  obtain ⟨q, hq, he⟩ := Identity.map_some _ _ _ hq
  subst p
  cases hs : o.side with
  | direct => exact directSafe o.stream o.clock q (by simpa [hs] using hq)
  | reordered => exact reorderedSafe o.stream o.clock q (by simpa [hs] using hq)

/-- Every cycle is serviced. Reset is absent at clock zero and present at all
later clocks. Both payload streams remain completely arbitrary. -/
def resyncInput (even odd : Nat → Nat) : Inputs :=
  ⟨fun t => decide (0 < t), fun _ => true, even, odd⟩

def child (side : Bool) : Resolved := Identity.frontConfig fixedConfig side
def childTrace (side : Bool) (even odd : Nat → Nat) : Nat → Input :=
  reorderInput fixedConfig (resyncInput even odd) side
def childWires (side : Bool) (even odd : Nat → Nat) : WireTrace :=
  executionWires (child side) (childTrace side even odd) (zeroMemory fixedConfig)
def childMemory (side : Bool) (even odd : Nat → Nat) (t : Nat) : Memory Address LaneData :=
  (stateAt (child side) (childTrace side even odd) (zeroMemory fixedConfig) t).dataMemory

theorem child_parameters (side : Bool) :
    (child side).mode = .inplaceTwo ∧ frameLength (child side) = 4 ∧
    inputDelay (child side) = 2 ∧ (child side).mapLatency = 1 ∧
    (child side).repLatency = 0 ∧ (child side).writeFanLatency = 0 ∧
    (child side).readLatency = 2 ∧ dataWriteDelay (child side) = 2 := by
  cases side <;> decide +kernel

theorem continuous_service (even odd : Nat → Nat) (t : Nat) :
    inputEnable fixedConfig (resyncInput even odd) t = true := by
  simp [inputEnable, resyncInput]

theorem front_counter (side : Bool) (even odd : Nat → Nat) (t : Nat) :
    (childWires side even odd).q t = if t = 1 then 1 else 0 := by
  have contract := circuit_refines_source (child side) (childTrace side even odd) (zeroMemory fixedConfig)
  obtain ⟨hm, hH, _, _, _, _, _, _⟩ := child_parameters side
  have hsync (s : Nat) : (childTrace side even odd s).sync = decide (0 < s) := rfl
  have hen (s : Nat) : (childTrace side even odd s).en = true := continuous_service even odd s
  cases t with
  | zero => simpa [childWires] using contract.q_zero
  | succ t =>
    change (executionWires (child side) (childTrace side even odd) (zeroMemory fixedConfig)).q (t + 1) = _
    rw [contract.q_succ, hsync, hen]
    cases t with
    | zero =>
      simp [hm, hH, mode_beq_eq_decide, contract.q_zero]
    | succ t =>
      simp [hm, mode_beq_eq_decide]

theorem front_order_two_address (side : Bool) (even odd : Nat → Nat) (t : Nat) :
    (childWires side even odd).orderTwoWord t = if t = 1 then 1 else 0 := by
  have contract := circuit_refines_source (child side) (childTrace side even odd) (zeroMemory fixedConfig)
  have hH := (child_parameters side).2.1
  change (executionWires (child side) (childTrace side even odd) (zeroMemory fixedConfig)).orderTwoWord t = _
  rw [contract.orderTwo_eq, contract.phase_eq, contract.low_eq]
  change (if (((childWires side even odd).q t / frameLength (child side)) % 2 == 1)
    then mapAt (child side) ((childWires side even odd).q t % frameLength (child side))
    else (childWires side even odd).q t % frameLength (child side)) = _
  rw [front_counter, hH]
  by_cases ht : t = 1 <;> simp [ht]

theorem physical_read_address (side : Bool) (even odd : Nat → Nat) (t : Nat) :
    ((childWires side even odd).physical t).readAddress = if t = 3 then 1 else 0 := by
  have contract := circuit_refines_source (child side) (childTrace side even odd) (zeroMemory fixedConfig)
  obtain ⟨hm, _, _, hM, hRep, hFan, _, _⟩ := child_parameters side
  change ((executionWires (child side) (childTrace side even odd) (zeroMemory fixedConfig)).physical t).readAddress = _
  rw [contract.physical_eq]
  simp [hm, mode_beq_eq_decide, hFan, clockDelay]
  rw [contract.requestedRead_eq]
  simp only [sourceReadAddress, hm, hRep, clockDelay, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  rw [contract.core_eq]
  simp only [sourceCoreAddress, hm, hM]
  have hword : (executionWires (child side) (childTrace side even odd) (zeroMemory fixedConfig)).orderTwoWord =
      fun s => if s = 1 then 1 else 0 := funext (front_order_two_address side even odd)
  rw [hword]
  by_cases ht : t < 2
  · have h3 : t ≠ 3 := by omega
    simp [clockDelay, ht, h3]
  · by_cases h3 : t = 3
    · subst t; decide
    · have h1 : t - 2 ≠ 1 := by omega
      simp [clockDelay, ht, h3, h1]

theorem physical_write_address (side : Bool) (even odd : Nat → Nat) (t : Nat) :
    ((childWires side even odd).physical t).writeAddress = if t = 3 then 1 else 0 := by
  have contract := circuit_refines_source (child side) (childTrace side even odd) (zeroMemory fixedConfig)
  obtain ⟨hm, _, _, _, _, hFan, _, _⟩ := child_parameters side
  have hr := physical_read_address side even odd t
  change ((executionWires (child side) (childTrace side even odd) (zeroMemory fixedConfig)).physical t).writeAddress = _
  change ((executionWires (child side) (childTrace side even odd) (zeroMemory fixedConfig)).physical t).readAddress = _ at hr
  rw [contract.physical_eq] at hr ⊢
  simp [hm, mode_beq_eq_decide, hFan, clockDelay] at hr ⊢
  rw [contract.requestedWrite_eq]
  simpa [hm, mode_beq_eq_decide] using hr

theorem physical_enable (side : Bool) (even odd : Nat → Nat) (t : Nat) :
    ((childWires side even odd).physical t).enabled = decide (2 ≤ t) := by
  have he := physical_enable_exact (child side) (childTrace side even odd) (zeroMemory fixedConfig) t
  have hD := (child_parameters side).2.2.2.2.2.2.2
  change ((childWires side even odd).physical t).enabled = _ at he
  rw [he, hD]
  by_cases ht : t < 2
  · have hn : ¬ 2 ≤ t := by omega
    simp [clockDelay, ht, hn]
  · have hn : 2 ≤ t := by omega
    simp [clockDelay, ht, hn, childTrace, reorderInput, continuous_service]

/-- One pre-edge read followed by its source write. The only write tagged 1
targets address one; all writes to address zero have different identities. -/
theorem memory_origin_step (side : Bool) (even odd : Nat → Nat) (t : Nat) (a : Address) :
    (childMemory side even odd (t + 1) a).origin =
      if 2 ≤ t ∧ a = (false, if t = 3 then 1 else 0) then some (t - 2)
      else (childMemory side even odd t a).origin := by
  obtain ⟨hm, hH, _, _, _, _, _, hD⟩ := child_parameters side
  change (memoryTick (childMemory side even odd t)
    (dataWriteAt (child side) t ((childWires side even odd).physical t)) a).origin = _
  have hp : physicalWriteAddress (child side) ((childWires side even odd).physical t) =
      (false, if t = 3 then 1 else 0) := by
    rw [physicalWriteAddress, physical_write_address, hH]
    by_cases ht : t = 3 <;> simp [hm, mode_beq_eq_decide, ht]
  simp only [dataWriteAt, physical_enable, hp, hD]
  by_cases ht : 2 ≤ t
  · by_cases ha : a = (false, if t = 3 then 1 else 0) <;>
      simp [ht, ha, memoryTick, memoryStep, writtenCell]
  · simp [ht, memoryTick]

theorem initial_memory_origin (side : Bool) (even odd : Nat → Nat) (a : Address) :
    (childMemory side even odd 0 a).origin = none := by
  exact initial_data_origin_none (child side) (childTrace side even odd 0) (zeroMemory fixedConfig) a

theorem address_zero_excludes_one (side : Bool) (even odd : Nat → Nat) (t : Nat) :
    (childMemory side even odd t (false, 0)).origin ≠ some 1 := by
  induction t with
  | zero => rw [initial_memory_origin]; simp
  | succ t ih =>
    rw [memory_origin_step]
    by_cases ht : 2 ≤ t
    · by_cases h3 : t = 3
      · simpa [ht, h3] using ih
      · have h1 : t - 2 ≠ 1 := by omega
        simp [ht, h3, h1]
    · simpa [ht] using ih

theorem unique_address_one_read_is_initial (side : Bool) (even odd : Nat → Nat) :
    (childMemory side even odd 3 (false, 1)).origin = none := by
  calc
    _ = (childMemory side even odd 2 (false, 1)).origin := by
      rw [memory_origin_step side even odd 2]; simp
    _ = (childMemory side even odd 1 (false, 1)).origin := by
      rw [memory_origin_step side even odd 1]; simp
    _ = (childMemory side even odd 0 (false, 1)).origin := by
      rw [memory_origin_step side even odd 0]; simp
    _ = none := initial_memory_origin side even odd _

theorem raw_read_excludes_one (side : Bool) (even odd : Nat → Nat) (t : Nat) :
    ((childWires side even odd).rawData t).origin ≠ some 1 := by
  obtain ⟨hm, hH, _, _, _, _, _, _⟩ := child_parameters side
  have hp : physicalReadAddress (child side) ((childWires side even odd).physical t) =
      (false, if t = 3 then 1 else 0) := by
    rw [physicalReadAddress, physical_read_address, hH]
    by_cases ht : t = 3 <;> simp [hm, mode_beq_eq_decide, ht]
  change (childMemory side even odd t
    (physicalReadAddress (child side) ((childWires side even odd).physical t))).origin ≠ some 1
  rw [hp]
  by_cases ht : t = 3
  · subst t
    simp [unique_address_one_read_is_initial]
  · simpa [ht] using address_zero_excludes_one side even odd t

/-- Both admitted original events at clock one are permanently absent from
every front-reorder output. The quantifier includes all future clocks. -/
theorem front_permanent_loss (side : Bool) (even odd : Nat → Nat) (t : Nat) :
    ((childWires side even odd).output t).origin ≠ some 1 := by
  have contract := circuit_refines_source (child side) (childTrace side even odd) (zeroMemory fixedConfig)
  obtain ⟨hm, _, _, _, _, _, hR, _⟩ := child_parameters side
  change ((executionWires (child side) (childTrace side even odd) (zeroMemory fixedConfig)).output t).origin ≠ _
  rw [contract.outputOrigin_eq]
  simp only [sourceOutputCell, hm, mode_beq_eq_decide, hR]
  by_cases ht : t < 2
  · simp [clockDelay, ht]
  · simpa [clockDelay, ht, childWires] using raw_read_excludes_one side even odd (t - 2)

theorem front_identity_excludes_one (side : Bool) (even odd : Nat → Nat) (t : Nat)
    (e : Identity.InputEvent)
    (h : Identity.frontIdentity fixedConfig (resyncInput even odd) side t = some e) :
    e.clock ≠ 1 := by
  obtain ⟨s, ho, he⟩ := Identity.map_some _ _ _ h
  subst e
  intro hs
  change s = 1 at hs
  subst s
  exact front_permanent_loss side even odd t ho

/-- A whole-parent counterexample to unconditional original-event conservation:
both inputs are admitted at every clock, yet every complete public contribution
pair at every future clock excludes the two input events from clock one. The
stronger preceding theorem establishes their absence even before pair fill. -/
theorem repeated_resync_loses_original_events (even odd : Nat → Nat) :
    (∀ t, inputEnable fixedConfig (resyncInput even odd) t = true) ∧
    (∀ side t, ((childWires side even odd).output t).origin ≠ some 1) ∧
    (∀ k t p, Identity.publicIdentity fixedConfig (resyncInput even odd) k t = some p →
      p.component.pair.left.clock ≠ 1 ∧ p.component.pair.right.clock ≠ 1) := by
  refine ⟨continuous_service even odd, fun side t => front_permanent_loss side even odd t, ?_⟩
  intro k t p hp
  exact public_pair_predicate fixedConfig (resyncInput even odd) (fun e => e.clock ≠ 1)
    (fun side t e h => front_identity_excludes_one side even odd t e h) k t p hp

end Casper.BiRealUnscr4x.Counterexamples
