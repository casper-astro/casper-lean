import CasperLean.Blocks.BaselineTapContract

namespace CasperLean.BaselineTap
open Casper

def operandPayload (c : Config) (input : Nat → Input c)
    (source : OperandSource) (t : Nat) : Word c :=
  match source with
  | .delayed => (input t).aDel
  | .nonDelayed => (input t).aNdel
  | .endData => (input t).aEnd

/-- The ghost selector label names the actual source-driven child operand,
including when the two candidate payloads happen to be equal. -/
theorem selected_origin_payload (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t n : Nat) (source : OperandSource)
    (origin : selectedOrigin c input t = some (source, n)) :
    (wiredChildTrace c initial input t).a2 = operandPayload c input source n := by
  rw [wiredChildTrace, wired_child_refines]
  change (frontRun c initial input t).registers.selected = _
  cases t with
  | zero => simp [selectedOrigin] at origin
  | succ t =>
    rw [selection_contract c h]
    simp only [selectedOrigin, Option.some.injEq, Prod.mk.injEq] at origin
    rcases origin with ⟨hs, hn⟩
    subst n
    rw [← hs]
    split_ifs <;> rfl

theorem delayed_origin_payload (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t n : Nat)
    (origin : delayedOrigin c t = some n) :
    (wiredChildTrace c initial input t).a1 = (input n).aDel := by
  have ht : t = n + c.accLen + 1 := by
    unfold delayedOrigin at origin
    split at origin
    · simp only [Option.some.injEq] at origin
      omega
    · cases origin
  rw [wiredChildTrace, wired_child_refines]
  change (frontRun c initial input t).registers.delayed = _
  rw [front_contract c h, ht]
  simp [frontSpecification, specifiedRegisters, pastInput]

/-- Both contributing public input events are connected to the two operands
at the same child clock. This is stronger than comparing result payloads. -/
theorem paired_operand_identity (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t left right : Nat) (source : OperandSource)
    (hl : delayedOrigin c t = some left)
    (hr : selectedOrigin c input t = some (source, right)) :
    (wiredChildTrace c initial input t).a1 = (input left).aDel ∧
    (wiredChildTrace c initial input t).a2 = operandPayload c input source right :=
  ⟨delayed_origin_payload c h initial input t left hl,
   selected_origin_payload c h initial input t right source hr⟩

theorem age_after_reset (reset : Nat → Bool) (start : Nat)
    (pulse : reset start = true)
    (quiet : ∀ k, reset (start + 1 + k) = false) (k : Nat) :
    age reset (start + 1 + k) = k := by
  induction k with
  | zero => simp [age, pulse]
  | succ k ih =>
    have ht : start + 1 + (k + 1) = (start + 1 + k) + 1 := by omega
    rw [ht, age, quiet k]
    simp [ih]

/-- The input pair for slot j is sampled at this child clock. -/
def frameInputTick (c : Config) (start frame : Nat) (slot : Fin c.accLen) : Nat :=
  start + 2 + c.accLen * frame + slot.val

def frameOutputTick (c : Config) (start frame : Nat) : Nat :=
  start + DualPolCmac.latency (childConfig c) + c.accLen * (frame + 1) + 4

theorem frame_input_child (c : Config) (start frame : Nat) (slot : Fin c.accLen) :
    frameInputTick c start frame slot =
      DualPolCmac.frameInputClock (childConfig c) (start + 1) frame slot := by
  change start + 2 + c.accLen * frame + slot.val =
    start + 1 + 1 + c.accLen * frame + slot.val
  omega

theorem frame_output_child (c : Config) (start frame : Nat) :
    frameOutputTick c start frame =
      DualPolCmac.frameOutputClock (childConfig c) (start + 1) frame := by
  unfold frameOutputTick DualPolCmac.frameOutputClock
  change start + DualPolCmac.latency (childConfig c) + c.accLen * (frame + 1) + 4 =
    start + 1 + DualPolCmac.latency (childConfig c) + c.accLen * (frame + 1) + 3
  omega

/-- A reset at the parent's input becomes child sync one clock later. -/
theorem parent_reset_child_sync (c : Config) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    (specifiedChildTrace c initial input (t + 1)).sync = (input t).rst := rfl

/-- Fully input-side reset/quiet premises determine every later local frame.
The exact contributing pair window and output clock include the parent's
registered reset, registered operand selection, and two child output registers. -/
theorem after_reset_decoded_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (start : Nat) (pulse : (input start).rst = true)
    (quiet : ∀ k, (input (start + 1 + k)).rst = false) (frame : Nat) :
    (execute c initial input (frameOutputTick c start frame)).validOut = true ∧
    ∀ lane, decodeOutput c (execute c initial input (frameOutputTick c start frame)) lane =
      window c initial input lane (start + 2 + c.accLen * frame) c.accLen := by
  have hp : (specifiedChildTrace c initial input (start + 1)).sync = true := by
    rw [parent_reset_child_sync]
    exact pulse
  have hq : ∀ k, (specifiedChildTrace c initial input (start + 1 + 1 + k)).sync = false := by
    intro k
    have ht : start + 1 + 1 + k = (start + 1 + k) + 1 := by omega
    rw [ht, parent_reset_child_sync]
    exact quiet k
  have result := DualPolCmac.after_sync_decoded_contract (childConfig c) (child_legal c h) rfl
    initial.child (specifiedChildTrace c initial input) (start + 1) hp hq frame
  have ht : start + 1 + DualPolCmac.latency (childConfig c) +
      (childConfig c).accLen * (frame + 1) + 3 = frameOutputTick c start frame := by
    unfold frameOutputTick
    change start + 1 + DualPolCmac.latency (childConfig c) + c.accLen * (frame + 1) + 3 = _
    omega
  have hw : start + 1 + 1 + (childConfig c).accLen * frame =
      start + 2 + c.accLen * frame := by change start + 1 + 1 + c.accLen * frame = _; omega
  rw [ht, hw] at result
  constructor
  · have hv := congrArg DualPolCmac.Output.validOut
      (execute_child_projection c h initial input (frameOutputTick c start frame))
    exact hv.trans result.1
  · intro lane
    unfold decodeOutput
    rw [execute_child_projection c h]
    exact result.2 lane

/-- Within each integration slot, the input-side reset epoch gives the exact
antenna-wrap selection phase, independently of payload equality. -/
theorem frame_selected_origin (c : Config) (input : Nat → Input c) (start frame : Nat)
    (slot : Fin c.accLen) (pulse : (input start).rst = true)
    (quiet : ∀ k, (input (start + 1 + k)).rst = false) :
    selectedOrigin c input (frameInputTick c start frame slot) =
      some (if (c.accLen * frame + slot.val) % period c < threshold c
        then .endData else .nonDelayed, start + 1 + c.accLen * frame + slot.val) := by
  have ht : frameInputTick c start frame slot =
      (start + 1 + (c.accLen * frame + slot.val)) + 1 := by unfold frameInputTick; omega
  rw [ht, selectedOrigin, age_after_reset (fun k => (input k).rst) start pulse quiet]
  congr 2
  omega

theorem frame_input_identity (c : Config) (h : Legal c) (start f g : Nat)
    (i j : Fin c.accLen) :
    frameInputTick c start f i = frameInputTick c start g j ↔ f = g ∧ i = j := by
  simp only [frame_input_child]
  exact DualPolCmac.frame_input_identity (childConfig c) (length_positive c h) (start + 1) f g i j

theorem frame_lane_identity (c : Config) (h : Legal c) (start f g : Nat)
    (i j : Fin c.accLen) (a b : DualPolCmac.Lane) :
    (a, frameInputTick c start f i) = (b, frameInputTick c start g j) ↔
      a = b ∧ f = g ∧ i = j := by
  simp only [frame_input_child]
  exact DualPolCmac.lane_event_identity (childConfig c) (length_positive c h) (start + 1) f g i j a b

theorem frame_input_order (c : Config) (start frame : Nat) (i j : Fin c.accLen) :
    frameInputTick c start frame i < frameInputTick c start frame j ↔ i.val < j.val := by
  simp only [frame_input_child]
  exact DualPolCmac.frame_input_order (childConfig c) (start + 1) frame i j

/-- Every child input clock after the propagated reset belongs to one frame
and one slot; frame_input_identity proves that this representation is unique. -/
theorem frame_input_total (c : Config) (h : Legal c) (start t : Nat)
    (later : start + 1 < t) :
    ∃ frame, ∃ slot : Fin c.accLen, frameInputTick c start frame slot = t := by
  obtain ⟨frame, slot, he⟩ := DualPolCmac.frame_input_total (childConfig c)
    (length_positive c h) (start + 1) t later
  exact ⟨frame, slot, (frame_input_child c start frame slot).trans he⟩

theorem frame_output_order (c : Config) (h : Legal c) (start f g : Nat) :
    frameOutputTick c start f < frameOutputTick c start g ↔ f < g := by
  simp only [frame_output_child]
  exact DualPolCmac.frame_output_order (childConfig c) (length_positive c h) (start + 1) f g

/-- Chain slots forward each incoming lane independently, with no arithmetic
update to the payload and no requirement that chain-valid be true. -/
theorem chain_slot_decoded_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) (chain : boundaryStream c initial input t = false)
    (lane : DualPolCmac.Lane) :
    decodeOutput c (execute c initial input (t + 2)) lane =
      DualPolCmac.chainDecoded (childConfig c) (specifiedChildTrace c initial input t) lane ∧
    (execute c initial input (t + 2)).validOut = (input t).validIn := by
  have hr : DualPolCmac.resetStream (childConfig c) (specifiedChildTrace c initial input) t = false := by
    rw [DualPolCmac.reset_refines_specification]
    exact chain
  constructor
  · unfold decodeOutput
    rw [execute_child_projection c h]
    exact DualPolCmac.chain_slot_decoded (childConfig c) rfl initial.child
      (specifiedChildTrace c initial input) t hr lane
  · rw [valid_contract c h, chain]
    rfl

theorem local_boundary_priority (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) (boundary : boundaryStream c initial input t = true) :
    (execute c initial input (t + 2)).validOut = true := by
  rw [valid_contract c h, boundary]
  rfl

/-- Reset epochs depend only on already consumed reset samples. -/
theorem age_input_prefix (a b : Nat → Bool) (t : Nat) :
    (∀ k, k < t → a k = b k) → age a t = age b t := by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro same
    rw [age, age, same t (by omega), ih (fun k hk => same k (by omega))]

/-- The independently indexed register state has no future-input dependency. -/
theorem specified_registers_prefix (c : Config) (initial : Startup c)
    (a b : Nat → Input c) (t : Nat) (same : ∀ k, k < t → a k = b k) :
    specifiedRegisters c initial a t = specifiedRegisters c initial b t := by
  cases t with
  | zero => rfl
  | succ t =>
    have now : a t = b t := same t (by omega)
    have past : pastInput c a t = pastInput c b t := by
      unfold pastInput
      split_ifs
      · rfl
      · rw [same (t - c.accLen) (by omega)]
    have reset : age (fun k => (a k).rst) t = age (fun k => (b k).rst) t := by
      apply age_input_prefix
      intro k hk
      rw [same k (by omega)]
    simp only [specifiedRegisters, past, now, reset]

theorem front_specification_prefix (c : Config) (initial : Startup c)
    (a b : Nat → Input c) (t : Nat) (same : ∀ k, k < t → a k = b k) :
    frontSpecification c initial a t = frontSpecification c initial b t := by
  have reset : age (fun k => (a k).rst) t = age (fun k => (b k).rst) t := by
    apply age_input_prefix
    intro k hk
    rw [same k hk]
  rw [frontSpecification, frontSpecification, reset,
    specified_registers_prefix c initial a b t same]

theorem specified_child_prefix (c : Config) (initial : Startup c)
    (a b : Nat → Input c) (t : Nat) (same : ∀ k, k < t → a k = b k)
    (k : Nat) (hk : k < t) :
    specifiedChildTrace c initial a k = specifiedChildTrace c initial b k := by
  change childInput c (frontSpecification c initial a k) (a k) =
    childInput c (frontSpecification c initial b k) (b k)
  rw [front_specification_prefix c initial a b k (fun j hj => same j (by omega)),
    same k hk]

/-- Any finite input prefix can be extended arbitrarily without changing an
already observed output. The current clock is included because sync1 is a
combinational pass-through; all registered paths use strictly older samples. -/
theorem execute_input_prefix (c : Config) (h : Legal c) (initial : Startup c)
    (a b : Nat → Input c) (t : Nat) (same : ∀ k, k ≤ t → a k = b k) :
    execute c initial a t = execute c initial b t := by
  have sameOld : ∀ k, k < t → a k = b k := fun k hk => same k (by omega)
  have front : frontRun c initial a t = frontRun c initial b t := by
    rw [front_contract c h, front_contract c h]
    exact front_specification_prefix c initial a b t sameOld
  have child :
      DualPolCmac.execute (childConfig c) initial.child (specifiedChildTrace c initial a) t =
      DualPolCmac.execute (childConfig c) initial.child (specifiedChildTrace c initial b) t := by
    apply DualPolCmac.execute_prefix
    exact specified_child_prefix c initial a b t sameOld
  unfold execute
  simp only [wired_assemble_refines, child_composition c h]
  rw [front, child, same t (Nat.le_refl t)]

end CasperLean.BaselineTap
