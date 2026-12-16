/- Output packing, startup, and signed/unsigned decoded field values. -/
import CasperLean.Blocks.BusMultDrawingProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private theorem bmOutputWidths (lanes : List BusMultLane) (L : ℕ) (x y : ℕ → ℕ) (t : ℕ) :
    ((List.range lanes.length).map (fun i => (busMultLaneValue lanes L x y t i).ty.w)) =
      busMultOutputWidths lanes := by
  apply List.ext_getElem
  · simp [busMultOutputWidths]
  · intro i hi1 hi2
    have hi : i < lanes.length := by simpa [busMultOutputWidths] using hi2
    simp [busMultLaneValue,busMultAt,busMultOutputWidths,List.getElem?_eq_getElem hi]

/-- Each registered lane value fits its declared width. -/
theorem busMultLaneValue_fitted (lanes : List BusMultLane) (L : ℕ) (x y : ℕ → ℕ) (t i : ℕ) :
    (busMultLaneValue lanes L x y t i).bits < 2^(busMultLaneValue lanes L x y t i).ty.w := by
  simp only [busMultLaneValue]
  unfold delayed
  split_ifs
  · exact multUserValue_bits_lt _ _ _ _ _ _ _
  · positivity

/-- The packed output width is the sum of the declared lane widths. -/
theorem busMultOutput_width (lanes : List BusMultLane) (L : ℕ) (x y : ℕ → ℕ) (t : ℕ) :
    (busMultOutput lanes L x y t).ty.w = (busMultOutputWidths lanes).sum := by
  simp [busMultOutput,List.map_map,Function.comp_def,bmOutputWidths]

/-- Each field of the packed output is the corresponding registered lane word. -/
theorem busMultOutput_field (lanes : List BusMultLane) (L : ℕ) (x y : ℕ → ℕ)
    (t i : ℕ) (hi : i < lanes.length) :
    field (busMultOutputWidths lanes) (busMultOutput lanes L x y t).bits i =
      delayed L 0 (fun t => busMultLaneWord lanes i (x t) (y t)) t := by
  let vs := (List.range lanes.length).map (fun j => busMultLaneValue lanes L x y t j)
  have hf : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact busMultLaneValue_fitted lanes L x y t j
  have hw : busMultOutputWidths lanes = (vs.map (fun v => (v.bits,v.ty.w))).map Prod.snd := by
    simpa [vs,List.map_map,Function.comp_def] using (bmOutputWidths lanes L x y t).symm
  change field (busMultOutputWidths lanes) (Casper.concat (vs.map fun v => (v.bits,v.ty.w))) i = _
  rw [hw,Casper.field_concat _ hf i (by simp [vs,hi])]
  simp [vs,busMultLaneValue,busMultAt,List.getElem?_eq_getElem hi]

private theorem bmConcat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits = 0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w)) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits = 0 := h v (by simp)
    have ht : ∀ x ∈ vs, x.bits = 0 := by intro x hx; exact h x (by simp [hx])
    simp [Casper.concat,hv,ih ht]

/-- All output bits are zero before latency elapses. -/
theorem busMultOutput_startup (lanes : List BusMultLane) (L : ℕ) (x y : ℕ → ℕ)
    (t : ℕ) (ht : t < L) :
    busMultOutput lanes L x y t = ⟨{w := (busMultOutputWidths lanes).sum},0⟩ := by
  have hz : (busMultOutput lanes L x y t).bits = 0 := by
    change Casper.concat (((List.range lanes.length).map (fun i => busMultLaneValue lanes L x y t i)).map
      fun v => (v.bits,v.ty.w)) = 0
    apply bmConcat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busMultLaneValue,delayed_of_lt 0 _ ht]
  have hw := busMultOutput_width lanes L x y t
  cases h : busMultOutput lanes L x y t with
  | mk ty bits =>
    cases ht' : ty with
    | mk w a bp b =>
      simp [h,ht'] at hw hz
      simp [busMultOutput] at h
      simp_all

/-- After latency, decoding a field gives its quantized and fitted product. -/
theorem busMultOutput_field_decoded_after (lanes : List BusMultLane) (L : ℕ)
    (x y : ℕ → ℕ) (t i : ℕ) (hi : i < lanes.length) (ht : L ≤ t)
    (hw : 0 < (lanes[i]'hi).outputWidth) :
    ofBits (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
      (field (busMultOutputWidths lanes) (busMultOutput lanes L x y t).bits i) =
      fit (lanes[i]'hi).overflow (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          ((busMultFieldA lanes (x (t-L)) i).val * (busMultFieldB lanes (y (t-L)) i).val)
          ((busMultFieldA lanes (x (t-L)) i).ty.bp +
           (busMultFieldB lanes (y (t-L)) i).ty.bp) (lanes[i]'hi).outputBp) := by
  rw [busMultOutput_field lanes L x y t i hi,delayed_of_le 0 _ ht]
  cases hs : (lanes[i]'hi).outputSigned <;>
    simp [busMultLaneWord,busMultAt,multUserValue,BusMultLane.arith,
      List.getElem?_eq_getElem hi,hs,ofBits_toBits_fit_signed,ofBits_toBits_fit_unsigned,hw]

end Casper.Blocks
