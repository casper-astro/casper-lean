import CasperLean.Blocks.BusReplicateResolved.Spec
import CasperLean.Blocks.BusReplicateProofs

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW

/-- The implementation's MSB-first concatenation equals the independent sum
of base-2^w digits. This equality is valid even on oversized model payloads. -/
theorem replicatedBits_eq_sum (R w x : ℕ) :
    Casper.Blocks.replicatedBits R w x = packedBits R w x := by
  induction R with
  | zero => rfl
  | succ R ih =>
    have hsum : packedBits (R+1) w x = packedBits R w x + x * 2^(R*w) := by
      simp [packedBits,List.range_succ,List.map_append,List.sum_append]
    calc
      Casper.Blocks.replicatedBits (R+1) w x =
          x * 2^(R*w) + Casper.Blocks.replicatedBits R w x := by
        simp [Casper.Blocks.replicatedBits,List.replicate_succ,Casper.concat]
      _ = packedBits R w x + x * 2^(R*w) := by rw [ih,Nat.add_comm]
      _ = packedBits (R+1) w x := hsum.symm

/-- Exact width, unsigned BP0 metadata, bounded bits, all recovered lane
values, and integer decode for every fitted input, including width zero. -/
theorem packedWord_contract (R : ℕ) (v : TV) (hv : Fitted v) :
    WordContract R v (packedWord R v) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · simpa [packedWord, ← replicatedBits_eq_sum] using
      Casper.Blocks.replicatedBits_lt R v.ty.w v.bits hv
  · intro lane hlane
    simpa [packedWord, ← replicatedBits_eq_sum] using
      Casper.Blocks.replicatedBits_field R v.ty.w v.bits lane hv hlane
  · rfl

theorem wordContract_unique (R : ℕ) (v a b : TV)
    (ha : WordContract R v a) (hb : WordContract R v b) : a = b := by
  rcases a with ⟨ta,ba⟩
  rcases b with ⟨tb,bb⟩
  have ht : ta = tb := ha.1.trans hb.1.symm
  have hx : ba = bb := ha.2.2.1.trans hb.2.2.1.symm
  cases ht
  cases hx
  rfl

/-- Exact bit placement in every MSB-numbered output lane. -/
theorem packedWord_lane_bit (R : ℕ) (v : TV) (hv : Fitted v)
    (lane j : ℕ) (hlane : lane < R) (hj : j < v.ty.w) :
    (packedWord R v).bits.testBit ((R-(lane+1))*v.ty.w+j) = v.bits.testBit j := by
  have h := congrArg (fun n : ℕ => n.testBit j)
    ((packedWord_contract R v hv).2.2.2.1 lane hlane)
  unfold Casper.field at h
  rw [Nat.testBit_mod_two_pow] at h
  simpa [List.drop_replicate, List.getD_replicate, hlane, hj,
    Nat.testBit_div_two_pow, Nat.add_comm] using h

@[simp] theorem packedWord_one (v : TV) :
    packedWord 1 v = ⟨{w := v.ty.w}, v.bits⟩ := by
  simp [packedWord]

theorem width_zero_fitted (v : TV) (hw : v.ty.w = 0) (hv : Fitted v) :
    v.bits = 0 := by
  simp [Fitted,hw] at hv
  omega

/-- Source reinterpretation does not preserve signed/fractional numeric value.
The input encodes -8 / 2^2 = -2; the packed single copy decodes as 56 / 2^0. -/
theorem signed_fractional_witness :
    let v : TV := ⟨{w:=6, arith:=.signed, bp:=2},56⟩
    Fitted v ∧ v.val = -8 ∧ (packedWord 1 v).val = 56 ∧
      (packedWord 2 v).bits = 3640 := by
  dsimp only [Fitted]
  decide

end Casper.Blocks.BusReplicateResolved
