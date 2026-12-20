import CasperLean.Core.Ports
import CasperLean.Blocks.AutoTapModel
import CasperLean.Blocks.AutoTapDelay
import CasperLean.Blocks.AutoTapSource

namespace Casper.AutoTap

/-- loopWidth is the independently inherited packed loop bus width, not a mask
parameter. The two operands and chain bus have the accepted child's exact widths. -/
structure Input (c : Config) (loopWidth : Nat) where
  aDel : BitVec ((c.width + c.width) + (c.width + c.width))
  aNdel : BitVec ((c.width + c.width) + (c.width + c.width))
  aLoop : BitVec loopWidth
  accIn : BitVec (DualPolCmac.quadWidth (DualPolCmac.chainWordWidth (childConfig c)))
  validIn : Bool
  syncIn : Bool
  deriving DecidableEq, Repr

structure Output (c : Config) (loopWidth : Nat) where
  aDelOut : BitVec ((c.width + c.width) + (c.width + c.width))
  aNdelOut : BitVec ((c.width + c.width) + (c.width + c.width))
  aEndOut : BitVec loopWidth
  accOut : BitVec (DualPolCmac.quadWidth (DualPolCmac.resultWordWidth (childConfig c)))
  validOut : Bool
  rstOut : Bool
  syncOut : Bool
  deriving DecidableEq, Repr

structure Startup (c : Config) (loopWidth : Nat) where
  child : DualPolCmac.Startup (childConfig c)
  loopStartup : Nat → BitVec loopWidth

def projectInput (c : Config) {w : Nat} (input : Input c w) : DualPolCmac.Input (childConfig c) :=
  ⟨input.aDel, input.aNdel, input.accIn, input.syncIn, input.validIn⟩

def childTrace (c : Config) {w : Nat} (input : Nat → Input c w) :
    Nat → DualPolCmac.Input (childConfig c) := fun t => projectInput c (input t)

def sourcePort (target : String) (port : Nat) : Source.Endpoint :=
  (Source.incoming Source.parentWires (Source.endpoint target port)).getD 0 (Source.endpoint "" 0)

def readOperand (c : Config) {w : Nat} (input : Input c w) (endpoint : Source.Endpoint) :
    BitVec ((c.width + c.width) + (c.width + c.width)) :=
  if endpoint = Source.endpoint "1:1" 1 then input.aDel
  else if endpoint = Source.endpoint "1:2" 1 then input.aNdel else 0

def readBoolean (c : Config) {w : Nat} (input : Input c w) (endpoint : Source.Endpoint) : Bool :=
  if endpoint = Source.endpoint "1:5" 1 then input.validIn
  else if endpoint = Source.endpoint "1:6" 1 then input.syncIn else false

def wiredInput (c : Config) {w : Nat} (input : Input c w) : DualPolCmac.Input (childConfig c) :=
  ⟨readOperand c input (sourcePort "1:21" 1),
    readOperand c input (sourcePort "1:21" 2),
    if sourcePort "1:21" 3 = Source.endpoint "1:4" 1 then input.accIn else 0,
    readBoolean c input (sourcePort "1:21" 4),
    readBoolean c input (sourcePort "1:21" 5)⟩

theorem source_input_refines (c : Config) {w : Nat} (input : Input c w) :
    wiredInput c input = projectInput c input := by
  rfl

theorem source_configuration_bridge (c : Config) :
    loopLength c = Source.loopDelay c.ants c.accLen ∧
    syncLength c = Source.syncDelay c.ants c.accLen c.addLatency c.mulLatency ∧
    Cmac.implementationName (implementation c.multType) = Source.multiplierName c.multType := by
  refine ⟨?_, rfl, ?_⟩
  · simpa only [Source.loopDelay, Source.halfUp, Source.halfDown, halfCeil, halfFloor]
      using source_loop_formula c
  · unfold implementation Source.multiplierName
    split <;> try rfl
    split <;> rfl

def loopExecute (c : Config) {w : Nat} (startup : Nat → BitVec w)
    (input : Nat → BitVec w) (t : Nat) : BitVec w :=
  if c.useBram then Delay.ramRead (ringSlots c) (ramLatency c) 0 startup input t
  else Delay.shiftRead (loopDelay c) startup input t

/-- Independently indexed loop contract. RAM initVector=0 and the pipeline's
arbitrary initial contents are distinct phases. Saved init_reg=0/rst=off remain
source evidence; the model generalizes startup without a physical reset claim. -/
def loopSpecification (c : Config) {w : Nat} (startup : Nat → BitVec w)
    (input : Nat → BitVec w) (t : Nat) : BitVec w :=
  if c.useBram then
    if t < ramLatency c then startup t
    else if t < loopDelay c then 0 else input (t - loopDelay c)
  else if t < loopDelay c then startup t else input (t - loopDelay c)

theorem loop_contract (c : Config) (h : Legal c) {w : Nat}
    (startup : Nat → BitVec w) (input : Nat → BitVec w) (t : Nat) :
    loopExecute c startup input t = loopSpecification c startup input t := by
  cases hb : c.useBram
  · simp only [loopExecute, loopSpecification, hb, Bool.false_eq_true, ite_false]
    exact Delay.shiftRead_spec (loopDelay c) startup input t
  · have hr := ring_slots_positive c h hb
    simp only [loopExecute, loopSpecification, hb, ite_true]
    exact Delay.ramRead_totalDelay (by omega) (ramLatency c) (loopDelay c) hr.2 0 startup input t

inductive LoopState (w : Nat) where
  | slr (registers : Nat → BitVec w)
  | bram (memory : Nat → BitVec w) (readRegisters : Nat → BitVec w)

def loopState (c : Config) {w : Nat} (startup : Nat → BitVec w)
    (input : Nat → BitVec w) (t : Nat) : LoopState w :=
  if c.useBram then
    .bram (Delay.ringMemory (ringSlots c) 0 input t)
      (Delay.shiftState (fun k => startup (ramLatency c - 1 - k))
        (Delay.ringRead (ringSlots c) 0 input) t)
  else .slr (Delay.shiftState (fun k => startup (loopDelay c - 1 - k)) input t)

def observeLoop (c : Config) {w : Nat} (state : LoopState w) (current : BitVec w) (t : Nat) : BitVec w :=
  match state with
  | .slr registers => if loopDelay c = 0 then current else registers (loopDelay c - 1)
  | .bram memory registers =>
    if ramLatency c = 0 then memory (Delay.pointer (ringSlots c) t) else registers (ramLatency c - 1)

theorem loop_observes_state (c : Config) {w : Nat} (startup : Nat → BitVec w)
    (input : Nat → BitVec w) (t : Nat) :
    observeLoop c (loopState c startup input t) (input t) t = loopExecute c startup input t := by
  cases hb : c.useBram
  · simp only [loopState, loopExecute, hb, Bool.false_eq_true, ite_false, observeLoop]
    cases hd : loopDelay c <;> simp [Delay.shiftRead, hd]
  · simp only [loopState, loopExecute, hb, ite_true, observeLoop, Delay.ramRead]
    cases hd : ramLatency c <;> simp [Delay.shiftRead, Delay.ringRead, hd]

structure State (c : Config) (w : Nat) where
  child : DualPolCmac.State (childConfig c)
  loop : LoopState w
  syncCount : Nat

/-- Represented source composition: accepted four-CMAC machine, actual loop
register/RAM state, and the source's retriggerable sync counter. -/
def run (c : Config) {w : Nat} (initial : Startup c w) (input : Nat → Input c w) (t : Nat) : State c w :=
  ⟨DualPolCmac.runWired (childConfig c) initial.child (childTrace c input) t,
    loopState c initial.loopStartup (fun k => (input k).aLoop) t,
    Sync.run (syncDelay c) (fun k => (input k).syncIn) t⟩

def execute (c : Config) {w : Nat} (initial : Startup c w) (input : Nat → Input c w) (t : Nat) : Output c w :=
  let child := DualPolCmac.executeWired (childConfig c) initial.child (childTrace c input) t
  ⟨(input t).aDel, (input t).aNdel,
    loopExecute c initial.loopStartup (fun k => (input k).aLoop) t,
    child.accOut, child.validOut, (input t).syncIn,
    Sync.execute (syncDelay c) (fun k => (input k).syncIn) t⟩

def observe (c : Config) {w : Nat} (state : State c w) (input : Input c w) (t : Nat) : Output c w :=
  let child := DualPolCmac.wiredCollect (childConfig c) (fun lane => (state.child lane).mux.stage1)
  ⟨input.aDel, input.aNdel, observeLoop c state.loop input.aLoop t,
    child.accOut, child.validOut, input.syncIn,
    if syncDelay c = 0 then input.syncIn else decide (state.syncCount = 1)⟩

theorem execution_observes_state (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) : observe c (run c initial input t) (input t) t = execute c initial input t := by
  simp only [observe, run, execute, loop_observes_state, Sync.execute, DualPolCmac.executeWired]
  rfl

def wiredExecute (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) : Output c w :=
  let child := DualPolCmac.executeWired (childConfig c) initial.child (fun k => wiredInput c (input k)) t
  ⟨readOperand c (input t) (sourcePort "1:10" 1),
    readOperand c (input t) (sourcePort "1:11" 1),
    if sourcePort "1:12" 1 = Source.endpoint "1:7" 1 then
      loopExecute c initial.loopStartup (fun k =>
        if sourcePort "1:7" 1 = Source.endpoint "1:3" 1 then (input k).aLoop else 0) t else 0,
    if sourcePort "1:13" 1 = Source.endpoint "1:21" 1 then child.accOut else 0,
    if sourcePort "1:14" 1 = Source.endpoint "1:21" 2 then child.validOut else false,
    readBoolean c (input t) (sourcePort "1:15" 1),
    if sourcePort "1:16" 1 = Source.endpoint "1:9" 1 then
      Sync.execute (syncDelay c) (fun k => readBoolean c (input k) (sourcePort "1:9" 1)) t else false⟩

theorem source_execution_refines (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) : wiredExecute c initial input t = execute c initial input t := by
  simp only [wiredExecute, source_input_refines, execute, childTrace]
  rfl

/-- The all-clock independent child specification explicitly includes both
startup mux registers and subsequently the accepted mathematical sum specification. -/
def specifiedChild (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) : DualPolCmac.Output (childConfig c) :=
  if t = 0 then DualPolCmac.collect (childConfig c) (fun lane => (initial.child lane).mux1)
  else if t = 1 then DualPolCmac.collect (childConfig c) (fun lane => (initial.child lane).mux0)
  else DualPolCmac.specification (childConfig c) initial.child (childTrace c input) (t - 2)

theorem all_clock_child_contract (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) :
    DualPolCmac.executeWired (childConfig c) initial.child (childTrace c input) t = specifiedChild c initial input t := by
  rw [DualPolCmac.source_execution_refines_execute]
  cases t with
  | zero => simpa [specifiedChild] using
      (DualPolCmac.startup_contract (childConfig c) initial.child (childTrace c input)).1
  | succ t =>
    cases t with
    | zero => simpa [specifiedChild] using
        (DualPolCmac.startup_contract (childConfig c) initial.child (childTrace c input)).2
    | succ t => simpa [specifiedChild, Nat.add_assoc] using
        DualPolCmac.public_output_contract (childConfig c) initial.child (childTrace c input) t

def specification (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) : Output c w :=
  let child := specifiedChild c initial input t
  ⟨(input t).aDel, (input t).aNdel,
    loopSpecification c initial.loopStartup (fun k => (input k).aLoop) t,
    child.accOut, child.validOut, (input t).syncIn,
    Sync.specification (syncDelay c) (fun k => (input k).syncIn) t⟩

theorem public_output_contract (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) : execute c initial input t = specification c initial input t := by
  simp only [execute, specification, all_clock_child_contract, loop_contract c h, Sync.output_contract]

theorem wired_public_contract (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) : wiredExecute c initial input t = specification c initial input t := by
  rw [source_execution_refines, public_output_contract c h]

structure FamilyContract (c : Config) (w : Nat) (initial : Startup c w)
    (input : Nat → Input c w) : Prop where
  all_outputs : ∀ t, execute c initial input t = specification c initial input t
  source_outputs : ∀ t, wiredExecute c initial input t = specification c initial input t
  all_sync_states : ∀ t, (run c initial input t).syncCount =
    Sync.specifiedCount (syncDelay c) (fun k => (input k).syncIn) t
  child_contract : DualPolCmac.FamilyContract (childConfig c) initial.child (childTrace c input)
  loop_contract : ∀ t, loopExecute c initial.loopStartup (fun k => (input k).aLoop) t =
    loopSpecification c initial.loopStartup (fun k => (input k).aLoop) t

/-- Every public output and all three stateful children, for every legal resolved
configuration, arbitrary startup contents, arbitrary inputs and unbounded clocks. -/
theorem family_contract (c : Config) (h : Legal c) (w : Nat) (initial : Startup c w)
    (input : Nat → Input c w) : FamilyContract c w initial input := by
  refine ⟨public_output_contract c h initial input, wired_public_contract c h initial input,
    ?_, DualPolCmac.family_contract (childConfig c) initial.child (childTrace c input),
    loop_contract c h initial.loopStartup (fun k => (input k).aLoop)⟩
  intro t
  exact Sync.count_contract (syncDelay c) (fun k => (input k).syncIn) t

def childOutput (c : Config) {w : Nat} (output : Output c w) : DualPolCmac.Output (childConfig c) :=
  ⟨output.accOut, output.validOut⟩

theorem child_output_projection (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) :
    childOutput c (execute c initial input t) =
      DualPolCmac.execute (childConfig c) initial.child (childTrace c input) t := by
  simp only [childOutput, execute, DualPolCmac.source_execution_refines_execute]

def decodeOutput (c : Config) {w : Nat} (output : Output c w) (lane : DualPolCmac.Lane) : Int × Int :=
  DualPolCmac.decodeOutput (childConfig c) (childOutput c output) lane

def inputWindow (c : Config) {w : Nat} (input : Nat → Input c w)
    (lane : DualPolCmac.Lane) (first length : Nat) : Int × Int :=
  DualPolCmac.inputWindow (childConfig c) (childTrace c input) lane first length

theorem after_sync_decoded_contract (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (start : Nat) (pulse : (input start).syncIn = true)
    (quiet : ∀ k, (input (start + 1 + k)).syncIn = false) (frame : Nat) :
    (execute c initial input (start + DualPolCmac.latency (childConfig c) + c.accLen * (frame + 1) + 3)).validOut = true ∧
    ∀ lane, decodeOutput c (execute c initial input
      (start + DualPolCmac.latency (childConfig c) + c.accLen * (frame + 1) + 3)) lane =
      inputWindow c input lane (start + 1 + c.accLen * frame) c.accLen := by
  have result := DualPolCmac.after_sync_decoded_contract (childConfig c) (child_legal c h)
    rfl initial.child (childTrace c input) start pulse quiet frame
  refine ⟨?_, ?_⟩
  · change (DualPolCmac.executeWired (childConfig c) initial.child (childTrace c input)
      (start + DualPolCmac.latency (childConfig c) + c.accLen * (frame + 1) + 3)).validOut = true
    rw [DualPolCmac.source_execution_refines_execute]
    exact result.1
  · intro lane
    unfold decodeOutput
    rw [child_output_projection]
    exact result.2 lane

theorem arbitrary_sync_decoded_contract (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t first : Nat)
    (selected : DualPolCmac.resetStream (childConfig c) (childTrace c input) t = true)
    (latest : Cmac.History.lastReset (DualPolCmac.resetStream (childConfig c) (childTrace c input)) t = some first)
    (filled : DualPolCmac.latency (childConfig c) ≤ first) :
    0 < t - first ∧ t - first ≤ c.accLen ∧ (execute c initial input (t + 2)).validOut = true ∧
    ∀ lane, decodeOutput c (execute c initial input (t + 2)) lane =
      inputWindow c input lane (first - DualPolCmac.latency (childConfig c)) (t - first) := by
  have result := DualPolCmac.arbitrary_sync_decoded_contract (childConfig c) (child_legal c h)
    rfl initial.child (childTrace c input) t first selected latest filled
  refine ⟨result.1, result.2.1, ?_, ?_⟩
  · simpa only [execute, DualPolCmac.source_execution_refines_execute] using result.2.2.1
  · intro lane
    unfold decodeOutput
    rw [child_output_projection]
    exact result.2.2.2 lane

theorem loop_delivery (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (n : Nat) :
    (execute c initial input (n + loopDelay c)).aEndOut = (input n).aLoop := by
  change loopExecute c initial.loopStartup (fun k => (input k).aLoop) (n + loopDelay c) = _
  rw [loop_contract c h]
  unfold loopSpecification
  cases hb : c.useBram
  · simp [show ¬n + loopDelay c < loopDelay c by omega]
  · have hr := h.2.2.2.1 hb
    simp [show ¬n + loopDelay c < ramLatency c by omega,
      show ¬n + loopDelay c < loopDelay c by omega]

def taggedLoop (c : Config) {α : Type} (input : Nat → α) (t : Nat) : Option (Nat × α) :=
  if c.useBram then Delay.ramRead (ringSlots c) (ramLatency c) none (fun _ => none)
    (fun k => some (k, input k)) t
  else Delay.shiftRead (loopDelay c) (fun _ => none) (fun k => some (k, input k)) t

theorem loop_event_identity (c : Config) (h : Legal c) {α : Type} (input : Nat → α) (n t : Nat) :
    taggedLoop c input t = some (n, input n) ↔ t = n + loopDelay c := by
  cases hb : c.useBram
  · simp only [taggedLoop, hb, Bool.false_eq_true, ite_false, Delay.shiftRead_spec]
    by_cases ht : t < loopDelay c
    · simp [ht, show t ≠ n + loopDelay c by omega]
    · simp only [ht, ite_false, Option.some.injEq, Prod.mk.injEq]
      constructor
      · intro he; omega
      · intro he
        have hn : t - loopDelay c = n := by omega
        simp [hn]
  · have hr := ring_slots_positive c h hb
    simpa only [taggedLoop, hb, ite_true, hr.2] using
      Delay.ramRead_tag_delivery_iff (by omega : 0 < ringSlots c) (ramLatency c) n t input

theorem loop_event_order (c : Config) (a b : Nat) :
    a + loopDelay c < b + loopDelay c ↔ a < b := by omega

def ramAddressWidth (c : Config) : Nat := max 2 (Cmac.bitGrowth (loopDelay c))
def ramDepth (c : Config) : Nat := 2 ^ ramAddressWidth c

theorem ram_address_capacity (c : Config) (h : Legal c) (hb : c.useBram = true) (t : Nat) :
    Delay.pointer (ringSlots c) t < ramDepth c := by
  have slots := ring_slots_positive c h hb
  have address := Delay.pointer_lt (by omega : 0 < ringSlots c) t
  have fits := Cmac.Numerics.count_fits_growth (loopDelay c) (loop_delay_positive c h)
  have wider := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
    (Nat.le_max_right 2 (Cmac.bitGrowth (loopDelay c)))
  unfold ramDepth ramAddressWidth
  omega

theorem ram_address_roundtrip (c : Config) (h : Legal c) (hb : c.useBram = true) (t : Nat) :
    (BitVec.ofNat (ramAddressWidth c) (Delay.pointer (ringSlots c) t)).toNat =
      Delay.pointer (ringSlots c) t := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (ram_address_capacity c h hb t)

theorem loop_history_prefix (c : Config) (h : Legal c) {w : Nat} (startup : Nat → BitVec w)
    (a b : Nat → BitVec w) (t : Nat) (same : ∀ k, k ≤ t → a k = b k) :
    loopExecute c startup a t = loopExecute c startup b t := by
  rw [loop_contract c h, loop_contract c h]
  unfold loopSpecification
  rw [same (t - loopDelay c) (Nat.sub_le _ _)]

theorem execute_prefix (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (a b : Nat → Input c w) (t : Nat) (same : ∀ k, k ≤ t → a k = b k) :
    execute c initial a t = execute c initial b t := by
  have child := DualPolCmac.execute_prefix (childConfig c) initial.child
    (childTrace c a) (childTrace c b) t (fun k hk => by
      unfold childTrace
      rw [same k (by omega)])
  have loop := loop_history_prefix c h initial.loopStartup
    (fun k => (a k).aLoop) (fun k => (b k).aLoop) t (fun k hk => by rw [same k hk])
  have sync : Sync.execute (syncDelay c) (fun k => (a k).syncIn) t =
      Sync.execute (syncDelay c) (fun k => (b k).syncIn) t := by
    unfold Sync.execute
    simp only [Sync.history_prefix (syncDelay c) (fun k => (a k).syncIn) (fun k => (b k).syncIn) t
      (fun k hk => by rw [same k (by omega)]), same t (Nat.le_refl t)]
  simp only [execute, DualPolCmac.source_execution_refines_execute, child, loop, sync, same t (by omega)]

theorem sync_event_contract (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) (positive : 0 < syncDelay c) :
    (execute c initial input t).syncOut = true ↔
      ∃ k, k < t ∧ (input k).syncIn = true ∧ t = k + syncDelay c ∧
        ∀ j, k < j → j < t → (input j).syncIn = false := by
  exact Sync.event_contract (syncDelay c) positive (fun k => (input k).syncIn) t

theorem direct_output_contract (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) :
    (execute c initial input t).aDelOut = (input t).aDel ∧
    (execute c initial input t).aNdelOut = (input t).aNdel ∧
    (execute c initial input t).rstOut = (input t).syncIn := by exact ⟨rfl, rfl, rfl⟩

theorem local_event_progress (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧
      DualPolCmac.resetStream (childConfig c) (childTrace c input) t = true ∧
      (execute c initial input (t + 2)).validOut = true := by
  have hn : 0 < (childConfig c).accLen := (child_legal c h).1
  obtain ⟨t, ht, bounded, pulse, valid⟩ :=
    DualPolCmac.local_event_progress (childConfig c) initial.child (childTrace c input) hn deadline
  refine ⟨t, ht, bounded, pulse, ?_⟩
  change (DualPolCmac.executeWired (childConfig c) initial.child (childTrace c input) (t + 2)).validOut = true
  rw [DualPolCmac.source_execution_refines_execute]
  exact valid

def zeroInput (c : Config) (w : Nat) : Input c w := ⟨0, 0, 0, 0, false, false⟩
def zeroStartup (c : Config) (w : Nat) : Startup c w :=
  ⟨DualPolCmac.zeroStartup (childConfig c), fun _ => 0⟩

theorem productive_witness (c : Config) (h : Legal c) (w deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧
      DualPolCmac.resetStream (childConfig c) (childTrace c (fun _ => zeroInput c w)) t = true ∧
      (execute c (zeroStartup c w) (fun _ => zeroInput c w) (t + 2)).validOut = true := by
  exact local_event_progress c h (zeroStartup c w) (fun _ => zeroInput c w) deadline

theorem child_frame_identity (c : Config) (h : Legal c) (start f g : Nat)
    (i j : Fin c.accLen) (a b : DualPolCmac.Lane) :
    (a, DualPolCmac.frameInputClock (childConfig c) start f i) =
      (b, DualPolCmac.frameInputClock (childConfig c) start g j) ↔
      a = b ∧ f = g ∧ i = j := by
  exact DualPolCmac.lane_event_identity (childConfig c) (child_legal c h).1 start f g i j a b

theorem child_frame_total (c : Config) (h : Legal c) (start t : Nat) (later : start < t) :
    ∃ frame, ∃ slot : Fin c.accLen,
      DualPolCmac.frameInputClock (childConfig c) start frame slot = t := by
  exact DualPolCmac.frame_input_total (childConfig c) (child_legal c h).1 start t later

theorem child_frame_order (c : Config) (h : Legal c) (start f g : Nat) :
    DualPolCmac.frameOutputClock (childConfig c) start f <
      DualPolCmac.frameOutputClock (childConfig c) start g ↔ f < g := by
  exact DualPolCmac.frame_output_order (childConfig c) (child_legal c h).1 start f g

/-- Universal structure for the exact graph used by source-based execution.
Every generated endpoint and primitive input is checked, and each advertised
public output has its specified source plus a concrete path from an input. -/
structure StructuralContract (c : Config) : Prop where
  endpoints : ∀ edge, edge ∈ Source.generatedWires c.useBram →
    Source.endpointExists (Source.generatedNodes c.useBram) edge.src false = true ∧
    Source.endpointExists (Source.generatedNodes c.useBram) edge.dst true = true
  all_inputs : Source.allInputsDriven (Source.generatedNodes c.useBram)
    (Source.generatedWires c.useBram) = true
  unique_nodes : ((Source.generatedNodes c.useBram).map (·.sid)).Nodup
  unique_drivers : ((Source.generatedWires c.useBram).map (·.dst)).Nodup
  public_outputs : ∀ p, p ∈ Source.publicOutputs →
    Source.incoming (Source.generatedWires c.useBram) (Source.endpoint p.1 1) =
      [Source.publicDriver p.1] ∧
    Source.endpointExists (Source.generatedNodes c.useBram) (Source.publicDriver p.1) false = true ∧
    Source.endpointExists (Source.generatedNodes c.useBram) (Source.endpoint p.1 1) true = true ∧
    (Source.publicInputs.map (·.1)).contains (Source.publicPathStart p.1) = true ∧
    Source.concreteRoute (Source.generatedWires c.useBram) (Source.publicPathStart p.1) p.1
      (Source.publicPath c.useBram p.1) = true
  loop_positive : 0 < loopLength c
  loop_nodes : (Source.generatedLoopNodes c.useBram).isEmpty = false
  loop_wires : (Source.generatedLoopWires c.useBram).isEmpty = false
  bram_generates : c.useBram = true → Source.bramDisposition (loopLength c) c.bramLatency = "generate"

/-- Gate G1: all legal configurations, including both loop implementations and
all data/sideband outputs; no assumed output or child-correctness proposition. -/
theorem structural_completeness (c : Config) (h : Legal c) : StructuralContract c := by
  refine ⟨Source.generated_endpoints_exist c.useBram,
    Source.generated_all_inputs_driven c.useBram, Source.generated_unique_nodes c.useBram,
    Source.generated_unique_drivers c.useBram, Source.every_public_output_connected c.useBram,
    h.2.1, (Source.generated_loop_nonempty c.useBram).1,
    (Source.generated_loop_nonempty c.useBram).2.1, ?_⟩
  intro hb
  have hg := h.2.2.2.1 hb
  refine Source.bram_generation _ _ hg.1 ?_ (h.2.2.2.2.2.2 hb)
  have hd := h.2.1
  unfold loopDelay ramLatency at hg
  omega

theorem resolved_structural_completeness (r : RawConfig) (c : Config)
    (resolved : resolve r = .resolved c) (bounds : BramBounds c) : StructuralContract c :=
  structural_completeness c (resolved_config_legal r c resolved bounds)

/-- Successful guarded construction supplies both graph connectivity and the
complete unbounded-clock public/state contract. -/
theorem resolved_family_contract (r : RawConfig) (c : Config)
    (resolved : resolve r = .resolved c) (bounds : BramBounds c) (w : Nat) (initial : Startup c w)
    (input : Nat → Input c w) : FamilyContract c w initial input ∧ StructuralContract c :=
  ⟨family_contract c (resolved_config_legal r c resolved bounds) w initial input,
    resolved_structural_completeness r c resolved bounds⟩

/-- Historical out-of-domain regression configuration; the fixed wrapper rejects it. -/
def zeroSyncConfig : Config := ⟨-7, 1, 1, 1, 0, -9, 37, false, 0⟩

theorem zero_sync_domain_witness :
    ¬ Legal zeroSyncConfig ∧ loopDelay zeroSyncConfig = 1 ∧ syncDelay zeroSyncConfig = 0 ∧
    resolve (rawOfConfig zeroSyncConfig) = .antennaCountRejected := by decide

/-- Algebraic behavior outside Legal. The fixed wrapper cannot instantiate it. -/
theorem zero_sync_bypass {w : Nat} (initial : Startup zeroSyncConfig w)
    (input : Nat → Input zeroSyncConfig w) (t : Nat) :
    (execute zeroSyncConfig initial input t).syncOut = (input t).syncIn := by rfl

theorem no_general_sync_alignment :
    syncDelay defaultConfig = 71 ∧
    DualPolCmac.frameOutputClock (childConfig defaultConfig) 0 0 = 70 ∧
    loopDelay defaultConfig = 126 := by decide

end Casper.AutoTap

namespace Casper.AutoTap
namespace Simulink
open Casper.Simulink

def operands (c : Config) (w : Nat) : Ports :=
  join (join (single (packed ((c.width + c.width) + (c.width + c.width))))
             (single (packed ((c.width + c.width) + (c.width + c.width)))))
    (single (packed w))

def inputs (c : Config) (w : Nat) : Ports :=
  join (operands c w) (join
    (single (packed (DualPolCmac.quadWidth (DualPolCmac.chainWordWidth (childConfig c)))))
    (single flagTy))

def outputs (c : Config) (w : Nat) : Ports :=
  join (operands c w) (join
    (single (packed (DualPolCmac.quadWidth (DualPolCmac.resultWordWidth (childConfig c)))))
    (join (single flagTy) (single flagTy)))

def encode (c : Config) (w : Nat) (x : Stream (inputs c w)) (t : Nat) : Input c w :=
  let f := x t
  ⟨f.data (.inl (.inl (.inl ()))), f.data (.inl (.inl (.inr ()))), f.data (.inl (.inr ())),
   f.data (.inr (.inl ())), (f.data (.inr (.inr ()))).getLsbD 0, f.sync⟩

def decode (c : Config) (w : Nat) (y : Output c w) : PortFrame (outputs c w) :=
  ⟨Casper.Simulink.sumCase (Casper.Simulink.sumCase (Casper.Simulink.sumCase (fun _ => y.aDelOut) (fun _ => y.aNdelOut)) (fun _ => y.aEndOut))
    (Casper.Simulink.sumCase (fun _ => y.accOut) (Casper.Simulink.sumCase (fun _ => BitVec.ofBool y.validOut)
      (fun _ => BitVec.ofBool y.rstOut))), y.syncOut⟩

def block (c : Config) (w : Nat) (initial : Startup c w) : SimulinkBlock (inputs c w) (outputs c w) :=
  ⟨fun x t => decode c w (execute c initial (encode c w x) t)⟩

theorem spec (c : Config) (h : Legal c) (w : Nat) (initial : Startup c w) :
    Spec (block c w initial) (fun x t => decode c w (specification c initial (encode c w x) t)) :=
  fun x => funext fun t => congrArg (decode c w)
    ((family_contract c h w initial (encode c w x)).all_outputs t)

end Simulink
end Casper.AutoTap
