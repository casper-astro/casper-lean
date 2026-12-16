import CasperLean.Blocks.FeedbackOscClock

namespace Casper.FeedbackOsc

theorem loop_latency_components (c : ClockConfig) :
    c.loopLatency = 1 + c.workingLatency + c.multiplyLatency + c.muxLatency ∧
    2 + c.muxLatency ≤ c.loopLatency := by
  constructor
  · rfl
  · simp only [ClockConfig.loopLatency, ClockConfig.multiplyLatency]
    omega

/-- Exact coefficient corresponding to input clock t, including RAM history.
No periodicity, uninterrupted-enable, or collision-freedom premise is used. -/
theorem coefficient_event (c : ClockConfig) (input : Nat → ClockInput)
    (romAlignment : c.bramLatency + c.muxLatency ≤ c.loopLatency) (t : Nat) :
    (clockTrace c input (t + c.outputLatency)).coeff =
      if c.useFeedback (counterSpec c.phaseBits input t) then
        complexMultiply c.nBits c.rotationBits c.rounding
          (memorySpec (clockTrace c input) (c.offset (counterSpec c.phaseBits input t)) (t + 1))
          c.rotation
      else c.references (c.referenceAddress (counterSpec c.phaseBits input t)) := by
  let tr := clockTrace c input
  have hc := clock_contract c input
  have hl := (loop_latency_components c).2
  have hcoeff : (tr (t + c.outputLatency)).coeff = (tr (t + c.loopLatency)).busOut := by
    rw [hc.coeff]
    rw [show t + c.outputLatency = (t + c.loopLatency) + 1 by
      simp [ClockConfig.outputLatency, Nat.add_assoc]]
    exact delaySpec_delivery zeroCode 1 _ (t + c.loopLatency)
  have hbus : (tr (t + c.loopLatency)).busOut =
      (tr (t + (c.loopLatency - c.muxLatency))).muxInput := by
    rw [hc.busOut]
    have hle : c.muxLatency ≤ t + c.loopLatency := by omega
    have he : t + c.loopLatency - c.muxLatency = t + (c.loopLatency - c.muxLatency) := by omega
    simp [delaySpec, hle, he, tr]
  have hselect : (tr (t + (c.loopLatency - c.muxLatency))).selectBus =
      c.useFeedback (counterSpec c.phaseBits input t) := by
    rw [hc.selectBus]
    have hs : t + (c.loopLatency - c.muxLatency) =
        (t + 1 + (c.loopLatency - 2 - c.muxLatency)) + 1 := by omega
    rw [hs, delaySpec_delivery, hc.dselect, delaySpec_delivery,
      hc.select1, delaySpec_delivery, hc.choice, feedback_middle_bits]
  have href : (tr (t + (c.loopLatency - c.muxLatency))).romOut =
      c.references (c.referenceAddress (counterSpec c.phaseBits input t)) := by
    have ht : t + (c.loopLatency - c.muxLatency) =
        (t + (c.loopLatency - c.bramLatency - c.muxLatency)) + c.bramLatency := by omega
    rw [hc.romOut, ht, delaySpec_delivery, hc.romRaw, hc.romAddress,
      delaySpec_delivery, hc.concat, reference_address_bits]
  have hprod : (tr (t + (c.loopLatency - c.muxLatency))).product =
      complexMultiply c.nBits c.rotationBits c.rounding
        (memorySpec tr (c.offset (counterSpec c.phaseBits input t)) (t + 1)) c.rotation := by
    have ht : t + (c.loopLatency - c.muxLatency) =
        ((t + 1) + c.workingLatency) + c.multiplyLatency := by
      simp only [ClockConfig.loopLatency]
      omega
    rw [hc.product, ht, delaySpec_delivery, hc.productRaw, hc.ramOut,
      delaySpec_delivery, hc.read_first, hc.readAddress, delaySpec_delivery]
  rw [hcoeff, hbus, hc.muxInput, hselect, href, hprod]

theorem event_write (c : ClockConfig) (input : Nat → ClockInput) (t : Nat) :
    (clockTrace c input (t + c.loopLatency)).writeEnable = (input t).enable ∧
    (clockTrace c input (t + c.loopLatency)).writeAddress = c.offset (counterSpec c.phaseBits input t) := by
  have h := clock_contract c input
  rw [h.writeEnable, h.writeAddress]
  simp [delaySpec_delivery]

theorem delay_preserves_predicate {α : Type} (P : α → Prop) (z : α) (d t : Nat)
    (s : Nat → α) (hz : P z) (hnow : P (s t))
    (hpast : ∀ k, k < t → P (s k)) : P (delaySpec z d s t) := by
  unfold delaySpec
  split
  · rename_i hd
    by_cases h : d = 0
    · simpa [h] using hnow
    · exact hpast (t - d) (by omega)
  · exact hz

structure FrameFits (nBits : Nat) (f : ClockFrame) : Prop where
  romRaw : CodeFits nBits f.romRaw
  romOut : CodeFits nBits f.romOut
  rawRead : CodeFits nBits f.rawRead
  ramOut : CodeFits nBits f.ramOut
  productRaw : CodeFits nBits f.productRaw
  product : CodeFits nBits f.product
  muxInput : CodeFits nBits f.muxInput
  busOut : CodeFits nBits f.busOut
  coeff : CodeFits nBits f.coeff

/-- A source-table word-fit condition is sufficient; no output assumption. -/
theorem all_words_fit (c : ClockConfig) (input : Nat → ClockInput)
    (referenceWords : ∀ a, CodeFits c.nBits (c.references a)) (t : Nat) :
    FrameFits c.nBits (clockTrace c input t) := by
  have hc := clock_contract c input
  have hz := zeroCode_fits c.nBits
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have hromRaw : CodeFits c.nBits (clockTrace c input t).romRaw := by
      rw [hc.romRaw]; exact referenceWords _
    have hromOut : CodeFits c.nBits (clockTrace c input t).romOut := by
      rw [hc.romOut]
      exact delay_preserves_predicate _ _ _ _ _ hz hromRaw (fun k hk => (ih k hk).romRaw)
    have hread : CodeFits c.nBits (clockTrace c input t).rawRead := by
      rw [hc.read_first]
      unfold memorySpec
      split
      · exact hz
      next writer hwriter =>
        exact (ih writer (lastWrite_before _ _ _ _ hwriter)).busOut
    have hram : CodeFits c.nBits (clockTrace c input t).ramOut := by
      rw [hc.ramOut]
      exact delay_preserves_predicate _ _ _ _ _ hz hread (fun k hk => (ih k hk).rawRead)
    have hproductRaw : CodeFits c.nBits (clockTrace c input t).productRaw := by
      rw [hc.productRaw]; exact complexMultiply_fits _ _ _ _ _
    have hproduct : CodeFits c.nBits (clockTrace c input t).product := by
      rw [hc.product]
      exact delay_preserves_predicate _ _ _ _ _ hz hproductRaw (fun k hk => (ih k hk).productRaw)
    have hmux : CodeFits c.nBits (clockTrace c input t).muxInput := by
      rw [hc.muxInput]; split <;> assumption
    have hbus : CodeFits c.nBits (clockTrace c input t).busOut := by
      rw [hc.busOut]
      exact delay_preserves_predicate _ _ _ _ _ hz hmux (fun k hk => (ih k hk).muxInput)
    have hcoeff : CodeFits c.nBits (clockTrace c input t).coeff := by
      rw [hc.coeff]
      exact delay_preserves_predicate _ _ _ _ _ hz hbus (fun k hk => (ih k hk).busOut)
    exact ⟨hromRaw, hromOut, hread, hram, hproductRaw, hproduct, hmux, hbus, hcoeff⟩

/-- Valid compile-time words suffice for preconversion headroom at every actual
multiplier input, through arbitrary RAM histories, stalls and resets. -/
theorem actual_multiplier_headroom (c : ClockConfig) (input : Nat → ClockInput)
    (dataWidth : 0 < c.nBits) (rotationWidth : 0 < c.rotationBits)
    (referenceWords : ∀ a, CodeFits c.nBits (c.references a))
    (rotationWord : CodeFits c.rotationBits c.rotation) (t : Nat) :
    let p := products (clockTrace c input t).ramOut c.rotation
    SignedFits (c.nBits + c.rotationBits) p.rere ∧
    SignedFits (c.nBits + c.rotationBits) p.imim ∧
    SignedFits (c.nBits + c.rotationBits) p.imre ∧
    SignedFits (c.nBits + c.rotationBits) p.reim ∧
    SignedFits (c.nBits + c.rotationBits + 1) (p.rere - p.imim) ∧
    SignedFits (c.nBits + c.rotationBits + 1) (p.imre + p.reim) :=
  full_precision_headroom c.nBits c.rotationBits dataWidth rotationWidth
    (clockTrace c input t).ramOut c.rotation
    (all_words_fit c input referenceWords t).ramOut rotationWord

structure PortWord where
  width : Nat
  binaryPoint : Int
  signed : Bool
  bits : Int
  deriving Repr, DecidableEq

def dataPort (c : ClockConfig) (code : Int) : PortWord :=
  ⟨c.nBits, (c.nBits : Int) - 1, true, unsigned c.nBits code⟩

def outputData (c : ClockConfig) (input : Nat → ClockInput) (t : Nat) : PortWord × PortWord :=
  let value := (clockTrace c input t).coeff
  (dataPort c value.re, dataPort c value.im)

theorem output_metadata (c : ClockConfig) (input : Nat → ClockInput) (t : Nat) :
    (outputData c input t).1.width = c.nBits ∧
    (outputData c input t).2.width = c.nBits ∧
    (outputData c input t).1.binaryPoint = (c.nBits : Int) - 1 ∧
    (outputData c input t).2.binaryPoint = (c.nBits : Int) - 1 ∧
    (outputData c input t).1.signed = true ∧
    (outputData c input t).2.signed = true := by
  repeat constructor

theorem output_packed_roundtrip (c : ClockConfig) (input : Nat → ClockInput)
    (positiveWidth : 0 < c.nBits) (referenceWords : ∀ a, CodeFits c.nBits (c.references a)) (t : Nat) :
    unpack c.nBits (pack c.nBits (clockTrace c input t).coeff) = (clockTrace c input t).coeff :=
  unpack_pack c.nBits positiveWidth _ (all_words_fit c input referenceWords t).coeff

/-! The misc input has an inherited, static type. Its packed payload is never
interpreted by the circuit. The adapter makes that type and shape explicit. -/
structure MiscFormat where
  elementWidth : Nat
  binaryPoint : Int
  signed : Bool
  shape : List Nat := []
  deriving Repr, DecidableEq

def MiscFormat.payloadWidth (format : MiscFormat) : Nat :=
  format.elementWidth * format.shape.prod

structure MiscWord where
  format : MiscFormat
  packedCode : Int
  deriving Repr, DecidableEq

def miscPort (format : MiscFormat) (code : Int) : MiscWord := ⟨format, code⟩

def outputMisc (format : MiscFormat) (c : ClockConfig)
    (input : Nat → ClockInput) (t : Nat) : MiscWord :=
  miscPort format (clockTrace c input t).miscOut

theorem misc_metadata (format : MiscFormat) (c : ClockConfig)
    (input : Nat → ClockInput) (t : Nat) :
    (outputMisc format c input t).format = format := rfl

theorem misc_delivery (format : MiscFormat) (c : ClockConfig)
    (input : Nat → ClockInput) (event : Nat) :
    outputMisc format c input (event + c.outputLatency) =
      miscPort format (input event).misc := by
  unfold outputMisc
  rw [(public_delivery c input event).2.2]

theorem misc_startup (format : MiscFormat) (c : ClockConfig)
    (input : Nat → ClockInput) (t : Nat) (h : t < c.outputLatency) :
    outputMisc format c input t = miscPort format 0 := by
  unfold outputMisc
  rw [(public_startup c input t h).2.2]

/-- Legal packed input words remain legal, including physical zero-filled startup. -/
theorem misc_word_fits (format : MiscFormat) (c : ClockConfig)
    (input : Nat → ClockInput)
    (inputWords : ∀ t, 0 ≤ (input t).misc ∧ (input t).misc < pow2 format.payloadWidth)
    (t : Nat) :
    0 ≤ (outputMisc format c input t).packedCode ∧
      (outputMisc format c input t).packedCode < pow2 format.payloadWidth := by
  change 0 ≤ (clockTrace c input t).miscOut ∧
    (clockTrace c input t).miscOut < pow2 format.payloadWidth
  rw [(clock_contract c input).miscOut]
  unfold delaySpec
  split
  · exact inputWords _
  · exact ⟨by decide, pow2_pos _⟩

end Casper.FeedbackOsc
