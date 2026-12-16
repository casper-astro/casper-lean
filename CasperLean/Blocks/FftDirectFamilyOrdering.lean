import CasperLean.Blocks.FftDirectFamilyConfig
import CasperLean.Blocks.ButterflyDirectFamilyChildren

/-!
Identity and coverage for the source's lane-major ingress, stream-major public
port numbers, and bit-reversed final butterfly selection. These results identify
coordinates, independently of payload equality and all butterfly arithmetic.
Config proves global injectivity of the collision-aware labels.
-/

namespace Casper.FftDirectFamily

/-- Reversing a bounded low word with one additional high bit moves that bit
to the low end. This is independent of FFT circuit execution. -/
theorem bitReverse_high_bit (width low digit : Nat)
    (hl : low < 2 ^ width) (hd : digit < 2) :
    bitReverse (width + 1) (low + digit * 2 ^ width) =
      2 * bitReverse width low + digit := by
  induction width generalizing low with
  | zero =>
      have hz : low = 0 := by simpa using hl
      subst low
      simp [bitReverse, Nat.mod_eq_of_lt hd]
  | succ width ih =>
      have hlow : low / 2 < 2 ^ width := by
        simp only [Nat.pow_succ] at hl
        omega
      have hrem : (low + digit * 2 ^ (width + 1)) % 2 = low % 2 := by
        simp only [Nat.pow_succ, ← Nat.mul_assoc]
        omega
      have hdiv : (low + digit * 2 ^ (width + 1)) / 2 =
          low / 2 + digit * 2 ^ width := by
        simp only [Nat.pow_succ, ← Nat.mul_assoc]
        omega
      change ((low + digit * 2 ^ (width + 1)) % 2) * 2 ^ (width + 1) +
          bitReverse (width + 1) ((low + digit * 2 ^ (width + 1)) / 2) =
        2 * bitReverse (width + 1) low + digit
      rw [hrem, hdiv, ih (low / 2) hlow]
      have bit : low % 2 = 0 ∨ low % 2 = 1 := by omega
      rcases bit with bit | bit <;>
        simp only [bitReverse, bit, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.pow_succ] <;>
        omega

theorem bitReverse_involution (width value : Nat) (h : value < 2 ^ width) :
    bitReverse width (bitReverse width value) = value := by
  induction width generalizing value with
  | zero =>
      have hz : value = 0 := by simpa using h
      subst value
      rfl
  | succ width ih =>
      have hv : value / 2 < 2 ^ width := by
        simp only [Nat.pow_succ] at h
        omega
      have hd : value % 2 < 2 := by omega
      change bitReverse (width + 1)
        ((value % 2) * 2 ^ width + bitReverse width (value / 2)) = value
      rw [Nat.add_comm ((value % 2) * 2 ^ width) (bitReverse width (value / 2))]
      rw [bitReverse_high_bit width (bitReverse width (value / 2)) (value % 2)
        (bitReverse_bound width (value / 2)) hd]
      rw [ih (value / 2) hv]
      omega

theorem bitReverse_surjective (width target : Nat) (h : target < 2 ^ width) :
    ∃ lane, lane < 2 ^ width ∧ bitReverse width lane = target := by
  exact ⟨bitReverse width target, bitReverse_bound width target,
    bitReverse_involution width target h⟩

/-- Quotient and remainder decode coordinates without looking at payloads. -/
theorem linear_index_roundtrip (base high low : Nat) (hb : 0 < base) (hl : low < base) :
    (high * base + low) / base = high ∧ (high * base + low) % base = low := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb,
      Nat.div_eq_of_lt hl, Nat.zero_add]
  · simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]

theorem linear_index_injective (base highA lowA highB lowB : Nat)
    (ha : lowA < base) (hb : lowB < base)
    (heq : highA * base + lowA = highB * base + lowB) :
    highA = highB ∧ lowA = lowB := by
  have hpos : 0 < base := by omega
  have decodeA := linear_index_roundtrip base highA lowA hpos ha
  have decodeB := linear_index_roundtrip base highB lowB hpos hb
  have quotient := congrArg (fun value => value / base) heq
  have remainder := congrArg (fun value => value % base) heq
  rw [decodeA.1, decodeB.1] at quotient
  rw [decodeA.2, decodeB.2] at remainder
  exact ⟨quotient, remainder⟩

theorem linear_index_bound (base count high low : Nat)
    (hh : high < count) (hl : low < base) : high * base + low < count * base := by
  have hm := Nat.mul_le_mul_right base (Nat.succ_le_of_lt hh)
  simp only [Nat.succ_mul] at hm
  omega

theorem linear_index_surjective (base count index : Nat) (hb : 0 < base)
    (hi : index < count * base) :
    ∃ high low, high < count ∧ low < base ∧ high * base + low = index := by
  have decompose := Nat.mod_add_div index base
  have hlow : index % base < base := Nat.mod_lt index hb
  have hhigh : index / base < count := by
    by_cases hlt : index / base < count
    · exact hlt
    · have hle : count ≤ index / base := by omega
      have hm := Nat.mul_le_mul_left base hle
      rw [Nat.mul_comm base count] at hm
      omega
  refine ⟨index / base, index % base, hhigh, hlow, ?_⟩
  simpa [Nat.add_comm, Nat.mul_comm] using decompose

theorem ingress_identity_injective (p : Parameters) (streamA laneA streamB laneB : Nat)
    (ha : streamA < streamCount p) (hb : streamB < streamCount p)
    (heq : ingressWordIndex p streamA laneA = ingressWordIndex p streamB laneB) :
    streamA = streamB ∧ laneA = laneB := by
  have h := linear_index_injective (streamCount p) laneA streamA laneB streamB ha hb heq
  exact ⟨h.2, h.1⟩

theorem ingress_identity_bound (p : Parameters) (stream lane : Nat)
    (hs : stream < streamCount p) (hl : lane < laneCount p) :
    ingressWordIndex p stream lane < dataPortCount p := by
  have h := linear_index_bound (streamCount p) (laneCount p) lane stream hl hs
  simpa [ingressWordIndex, dataPortCount, Nat.mul_comm] using h

theorem ingress_no_missing_coordinate (p : Parameters) (index : Nat)
    (hs : 0 < streamCount p) (hi : index < dataPortCount p) :
    ∃ stream lane, stream < streamCount p ∧ lane < laneCount p ∧
      ingressWordIndex p stream lane = index := by
  have hi' : index < laneCount p * streamCount p := by
    simpa [dataPortCount, Nat.mul_comm] using hi
  obtain ⟨lane, stream, hl, hstream, hindex⟩ :=
    linear_index_surjective (streamCount p) (laneCount p) index hs hi'
  exact ⟨stream, lane, hstream, hl, hindex⟩

theorem input_port_number_injective (p : Parameters) (streamA laneA streamB laneB : Nat)
    (ha : laneA < laneCount p) (hb : laneB < laneCount p)
    (heq : inputDataPortNumber p streamA laneA = inputDataPortNumber p streamB laneB) :
    streamA = streamB ∧ laneA = laneB := by
  have hraw : streamA * laneCount p + laneA = streamB * laneCount p + laneB := by
    simp only [inputDataPortNumber] at heq
    omega
  exact linear_index_injective (laneCount p) streamA laneA streamB laneB ha hb hraw

theorem output_port_number_injective (p : Parameters) (streamA laneA streamB laneB : Nat)
    (ha : laneA < laneCount p) (hb : laneB < laneCount p)
    (heq : outputDataPortNumber p streamA laneA = outputDataPortNumber p streamB laneB) :
    streamA = streamB ∧ laneA = laneB := by
  have hraw : streamA * laneCount p + laneA = streamB * laneCount p + laneB := by
    simp only [outputDataPortNumber] at heq
    omega
  exact linear_index_injective (laneCount p) streamA laneA streamB laneB ha hb hraw

theorem public_port_offsets (p : Parameters) (stream lane : Nat) :
    inputDataPortNumber p stream lane = outputDataPortNumber p stream lane + 1 := by
  simp only [inputDataPortNumber, outputDataPortNumber]

theorem final_wire_bound (p : Parameters) (lane : Nat) :
    finalWireIndex p lane < laneCount p := bitReverse_bound (stageCount p) lane

theorem final_wire_injective (p : Parameters) (laneA laneB : Nat)
    (ha : laneA < laneCount p) (hb : laneB < laneCount p)
    (heq : finalWireIndex p laneA = finalWireIndex p laneB) : laneA = laneB :=
  bitReverse_injective (stageCount p) laneA laneB ha hb heq

theorem final_wire_no_missing_lane (p : Parameters) (wire : Nat) (hw : wire < laneCount p) :
    ∃ lane, lane < laneCount p ∧ finalWireIndex p lane = wire :=
  bitReverse_surjective (stageCount p) wire hw

def finalButterflyTarget (p : Parameters) (lane : Nat) : Nat × Nat :=
  (finalWireIndex p lane / 2, finalWireIndex p lane % 2)

theorem final_target_injective (p : Parameters) (laneA laneB : Nat)
    (ha : laneA < laneCount p) (hb : laneB < laneCount p)
    (heq : finalButterflyTarget p laneA = finalButterflyTarget p laneB) : laneA = laneB := by
  have hgroup := congrArg Prod.fst heq
  have hbranch := congrArg Prod.snd heq
  simp only [finalButterflyTarget] at hgroup hbranch
  apply final_wire_injective p laneA laneB ha hb
  omega

theorem final_target_no_missing_pair (p : Parameters) (group branch : Nat)
    (hf : 0 < stageCount p) (hg : group < 2 ^ (stageCount p - 1)) (hb : branch < 2) :
    ∃ lane, lane < laneCount p ∧ finalButterflyTarget p lane = (group, branch) := by
  have exponent : stageCount p = (stageCount p - 1) + 1 := by omega
  have power : laneCount p = 2 ^ (stageCount p - 1) * 2 := by
    exact (congrArg (fun n : Nat => 2 ^ n) exponent).trans
      (Nat.pow_succ 2 (stageCount p - 1))
  have targetBound : 2 * group + branch < laneCount p := by
    rw [power]
    omega
  obtain ⟨lane, hl, hw⟩ := final_wire_no_missing_lane p (2 * group + branch) targetBound
  refine ⟨lane, hl, ?_⟩
  unfold finalButterflyTarget
  rw [hw]
  have hdiv : (2 * group + branch) / 2 = group := by omega
  have hmod : (2 * group + branch) % 2 = branch := by omega
  simp only [hdiv, hmod]

/-- Exhaustive resolved-request outcomes: preserved hierarchy, a source setup
failure, or a child plan. -/
theorem request_partition (context : InitializationContext) (p : Parameters) :
    (∃ reason, buildRequest context p = .preserved reason) ∨
    (∃ reason, buildRequest context p = .failed reason) ∨
    (∃ plan, buildRequest context p = .planned plan) := by
  cases h : buildRequest context p with
  | preserved reason => exact Or.inl ⟨reason, rfl⟩
  | failed reason => exact Or.inr (Or.inl ⟨reason, rfl⟩)
  | planned plan => exact Or.inr (Or.inr ⟨plan, rfl⟩)

theorem ordinary_group_one_declared_mask (p : Parameters) (stage : Nat)
    (hf : p.floating = false) :
    let child := stageParameters { p with mapTail := false } stage 1
    (ButterflyDirectFamily.twiddleParameterNames
      (ButterflyDirectFamily.requestedPlan child).twiddle).Perm
      ButterflyDirectFamily.coeffOneMaskParameters := by
  apply ButterflyDirectFamily.coeff_one_declared_mask
  simp only [ButterflyDirectFamily.requestedPlan]
  rw [ordinary_group_one_dispatch, hf]
  rfl

theorem ordinary_multiple_stage_route (p : Parameters) (hf : 2 ≤ p.fftSize) :
    1 < stageCount p ∧ 1 < stageGroupCount 1 ∧
      ButterflyDirectFamily.twiddleKind (stageParameters { p with mapTail := false } 1 1) =
        if p.floating then .general else .coeffOne := by
  refine ⟨?_, by decide, ordinary_group_one_dispatch p 1⟩
  unfold stageCount
  omega


/-- Rebinding a surviving handle from a resolved old zero-based coordinate.
The caller supplies the old stride inferred from the previous drawing. -/
def rebindPort (p : Parameters) (stem : String) (oldLanes oldIndex : Nat) :
    Option (Nat × String) :=
  let s := oldIndex / oldLanes
  let n := oldIndex % oldLanes
  if s < streamCount p ∧ n < laneCount p then
    some (s * laneCount p + n, portLabel p stem s n)
  else none

theorem retained_port_identity (p : Parameters) (stem : String) (oldLanes s n : Nat)
    (hold : n < oldLanes) :
    rebindPort p stem oldLanes (s * oldLanes + n) =
      if s < streamCount p ∧ n < laneCount p then
        some (s * laneCount p + n, portLabel p stem s n) else none := by
  have h := linear_index_roundtrip oldLanes s n (by omega) hold
  simp only [rebindPort, h.1, h.2]

end Casper.FftDirectFamily
