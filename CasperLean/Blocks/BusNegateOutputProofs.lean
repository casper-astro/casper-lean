/- Packed output algebra for the generated bus-negate proof. -/
import CasperLean.Blocks.BusNegateProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private theorem bnOutputWidths (lanes : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    ((List.range lanes.length).map (fun i => (busNegateLaneValue lanes L x t i).ty.w)) =
      busNegateWidths lanes := by
  apply List.ext_getElem
  · simp [busNegateWidths]
  · intro i hi1 hi2
    have hi : i < lanes.length := by simpa [busNegateWidths] using hi2
    simp [busNegateLaneValue, busNegateWidths, List.getElem?_eq_getElem hi]

private theorem bnLane_fits (lanes : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ) (t i : ℕ) :
    (busNegateLaneValue lanes L x t i).bits < 2^(busNegateLaneValue lanes L x t i).ty.w := by
  simp only [busNegateLaneValue]
  unfold delayed
  split_ifs
  · exact toBits_lt _ _
  · positivity

/-- Each lane word fits its declared output width, including during startup. -/
theorem busNegateLaneValue_fitted (lanes : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ)
    (t i : ℕ) :
    (busNegateLaneValue lanes L x t i).bits < 2^(busNegateLaneValue lanes L x t i).ty.w :=
  bnLane_fits lanes L x t i

/-- The packed bus has the sum of the original lane widths. -/
theorem busNegateOutput_width (lanes : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    (busNegateOutput lanes L x t).ty.w = (busNegateWidths lanes).sum := by
  simp [busNegateOutput, List.map_map, Function.comp_def, bnOutputWidths]

/-- Selecting field `i` recovers the encoded negation with startup and latency. -/
theorem busNegateOutput_field (lanes : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ)
    (t i : ℕ) (hi : i < lanes.length) :
    Casper.field (busNegateWidths lanes) (busNegateOutput lanes L x t).bits i =
      delayed L 0 (fun t => busNegateLaneBits lanes i (x t)) t := by
  let vs := (List.range lanes.length).map (fun j => busNegateLaneValue lanes L x t j)
  have hf : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact bnLane_fits lanes L x t j
  have hw : busNegateWidths lanes = (vs.map (fun v => (v.bits,v.ty.w))).map Prod.snd := by
    simpa [vs, List.map_map, Function.comp_def] using (bnOutputWidths lanes L x t).symm
  change Casper.field (busNegateWidths lanes) (Casper.concat (vs.map fun v => (v.bits,v.ty.w))) i = _
  rw [hw, Casper.field_concat _ hf i (by simp [vs, hi])]
  simp [vs, busNegateLaneValue, List.getElem?_eq_getElem hi]

private theorem bnConcat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits = 0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w)) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits = 0 := h v (by simp)
    have ht : ∀ x ∈ vs, x.bits = 0 := by intro x hx; exact h x (by simp [hx])
    simp [Casper.concat, hv, ih ht]

/-- During startup every packed output bit is zero. -/
theorem busNegateOutput_startup (lanes : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ)
    (t : ℕ) (ht : t < L) :
    busNegateOutput lanes L x t = ⟨{w := (busNegateWidths lanes).sum}, 0⟩ := by
  have hz : (busNegateOutput lanes L x t).bits = 0 := by
    change Casper.concat (((List.range lanes.length).map (fun i => busNegateLaneValue lanes L x t i)).map
      fun v => (v.bits,v.ty.w)) = 0
    apply bnConcat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busNegateLaneValue, delayed_of_lt 0 _ ht]
  have hw := busNegateOutput_width lanes L x t
  cases h : busNegateOutput lanes L x t with
  | mk ty bits =>
    cases ht' : ty with
    | mk w a bp b =>
      simp [h, ht'] at hw hz
      simp [busNegateOutput] at h
      simp_all


/-- Each output field is the corresponding lane value's raw bits. -/
theorem busNegateOutput_field_lane (lanes : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ)
    (t i : ℕ) (hi : i < lanes.length) :
    Casper.field (busNegateWidths lanes) (busNegateOutput lanes L x t).bits i =
      (busNegateLaneValue lanes L x t i).bits := by
  rw [busNegateOutput_field lanes L x t i hi]
  rfl

/-- After latency the decoded lane value is the signed fitted negation. -/
theorem busNegateOutput_field_decoded_after (lanes : List BusNegateLane) (L : ℕ) (x : ℕ → ℕ)
    (t i : ℕ) (hi : i < lanes.length) (ht : L ≤ t) (hw : 0 < (lanes[i]'hi).width) :
    ofBits true (lanes[i]'hi).width
      (Casper.field (busNegateWidths lanes) (busNegateOutput lanes L x t).bits i) =
      fit (lanes[i]'hi).overflow true (lanes[i]'hi).width
        (-ofBits true (lanes[i]'hi).width (Casper.field (busNegateWidths lanes) (x (t-L)) i)) := by
  rw [busNegateOutput_field lanes L x t i hi, delayed_of_le 0 _ ht]
  simp only [busNegateLaneBits, List.getD_eq_getElem _ _ hi]
  exact ofBits_toBits_fit_signed _ _ _ hw

end Casper.Blocks
