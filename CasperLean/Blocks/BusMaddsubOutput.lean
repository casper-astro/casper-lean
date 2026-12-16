import CasperLean.Blocks.BusMaddsubContract

/-! Public output shape follows from the actual lane map, arithmetic child
composition and MSB-first packer. No internal list-shape premise is required
from a public observer. -/
namespace Casper.BusMaddsub

theorem busSpec_width_and_bound (r : Resolved) (a b c word : Word)
    (h : busSpec r a b c = .ok word) :
    word.width = (r.lanes.map Lane.widthOut).sum ∧ word.bits < 2 ^ word.width := by
  apply pack_width_and_bound r
    (addFrame r (multiplyFrame r (replicateAB r (a, b))) (replicateC r c)) word
  · exact add_shape r _ _ (multiply_shape r (replicateAB r (a, b)))
  · simpa only [frame_composition] using h

theorem sample_width_and_bound (r : Resolved) (input : Inputs) (t : Nat)
    (packet : Packet) (word : Word) (present : sampleSpec r input t = some packet)
    (successful : packet.value = .ok word) :
    word.width = (r.lanes.map Lane.widthOut).sum ∧ word.bits < 2 ^ word.width := by
  unfold sampleSpec at present
  cases hA : abSampleTime r input t with
  | none => simp [hA] at present
  | some ka =>
      cases hC : cSampleTime r input t with
      | none => simp [hA, hC] at present
      | some kc =>
          cases ha : input.a ka <;> cases hb : input.b ka <;> cases hc : input.c kc <;>
            simp [hA, hC, ha, hb, hc] at present
          cases present
          exact busSpec_width_and_bound r _ _ _ word successful

/-- Every successful public output has the sum of the generated lane widths
and a canonical bit representation. The presence premise identifies an
observed word; useful output production is proved separately for every
successfully resolved configuration. -/
theorem output_width_and_bound (r : Resolved) (input : Inputs) (t : Nat)
    (packet : Packet) (word : Word) (present : executeData r input t = some packet)
    (successful : packet.value = .ok word) :
    word.width = (r.lanes.map Lane.widthOut).sum ∧ word.bits < 2 ^ word.width := by
  rw [executeData_contract] at present
  unfold dataSpec at present
  cases hs : sampleTime r input t with
  | none => simp [hs] at present
  | some k =>
      simp [hs] at present
      exact sample_width_and_bound r input k packet word present successful

theorem output_bits_normalized (r : Resolved) (input : Inputs) (t : Nat)
    (packet : Packet) (word : Word) (present : executeData r input t = some packet)
    (successful : packet.value = .ok word) : word.bits % 2 ^ word.width = word.bits := by
  exact Nat.mod_eq_of_lt (output_width_and_bound r input t packet word present successful).2

end Casper.BusMaddsub
