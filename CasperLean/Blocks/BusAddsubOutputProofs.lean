/- Output packing, startup, and signed/unsigned decoded field values. -/
import CasperLean.Blocks.BusAddsubDrawingProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private theorem baOutputWidths (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ) (t : ℕ) :
    ((List.range lanes.length).map (fun i => (busAddsubLaneValue lanes L x y t i).ty.w)) =
      busAddsubOutputWidths lanes := by
  apply List.ext_getElem
  · simp [busAddsubOutputWidths]
  · intro i hi1 hi2
    have hi : i < lanes.length := by simpa [busAddsubOutputWidths] using hi2
    simp [busAddsubLaneValue,busAddsubAt,busAddsubOutputWidths,List.getElem?_eq_getElem hi]

/-- Each registered lane value fits its declared width. -/
theorem busAddsubLaneValue_fitted (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ) (t i : ℕ) :
    (busAddsubLaneValue lanes L x y t i).bits < 2^(busAddsubLaneValue lanes L x y t i).ty.w := by
  simp only [busAddsubLaneValue]
  unfold delayed
  split_ifs
  · exact addSubValue_bits_lt _ _ _ _ _ _ _ _
  · positivity

/-- The packed output width is the sum of the declared lane widths. -/
theorem busAddsubOutput_width (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ) (t : ℕ) :
    (busAddsubOutput lanes L x y t).ty.w = (busAddsubOutputWidths lanes).sum := by
  simp [busAddsubOutput,List.map_map,Function.comp_def,baOutputWidths]

/-- Each field of the packed output is the corresponding registered lane word. -/
theorem busAddsubOutput_field (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ)
    (t i : ℕ) (hi : i < lanes.length) :
    field (busAddsubOutputWidths lanes) (busAddsubOutput lanes L x y t).bits i =
      delayed L 0 (fun t => busAddsubLaneWord lanes i (x t) (y t)) t := by
  let vs := (List.range lanes.length).map (fun j => busAddsubLaneValue lanes L x y t j)
  have hf : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact busAddsubLaneValue_fitted lanes L x y t j
  have hw : busAddsubOutputWidths lanes = (vs.map (fun v => (v.bits,v.ty.w))).map Prod.snd := by
    simpa [vs,List.map_map,Function.comp_def] using (baOutputWidths lanes L x y t).symm
  change field (busAddsubOutputWidths lanes) (Casper.concat (vs.map fun v => (v.bits,v.ty.w))) i = _
  rw [hw,Casper.field_concat _ hf i (by simp [vs,hi])]
  simp [vs,busAddsubLaneValue,busAddsubAt,List.getElem?_eq_getElem hi]

private theorem baConcat_zero (vs : List TV) (h : ∀ v ∈ vs, v.bits = 0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w)) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v.bits = 0 := h v (by simp)
    have ht : ∀ x ∈ vs, x.bits = 0 := by intro x hx; exact h x (by simp [hx])
    simp [Casper.concat,hv,ih ht]

/-- All output bits are zero before latency elapses. -/
theorem busAddsubOutput_startup (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ)
    (t : ℕ) (ht : t < L) :
    busAddsubOutput lanes L x y t = ⟨{w := (busAddsubOutputWidths lanes).sum},0⟩ := by
  have hz : (busAddsubOutput lanes L x y t).bits = 0 := by
    change Casper.concat (((List.range lanes.length).map (fun i => busAddsubLaneValue lanes L x y t i)).map
      fun v => (v.bits,v.ty.w)) = 0
    apply baConcat_zero
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    simp [busAddsubLaneValue,delayed_of_lt 0 _ ht]
  have hw := busAddsubOutput_width lanes L x y t
  cases h : busAddsubOutput lanes L x y t with
  | mk ty bits =>
    cases ht' : ty with
    | mk w a bp b =>
      simp [h,ht'] at hw hz
      simp [busAddsubOutput] at h
      simp_all

/-- After latency, decoding a field gives its aligned, quantized, fitted result. -/
theorem busAddsubOutput_field_decoded_after (lanes : List BusAddsubLane) (L : ℕ)
    (x y : ℕ → ℕ) (t i : ℕ) (hi : i < lanes.length) (ht : L ≤ t)
    (hw : 0 < (lanes[i]'hi).outputWidth) :
    ofBits (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
      (field (busAddsubOutputWidths lanes) (busAddsubOutput lanes L x y t).bits i) =
      fit (lanes[i]'hi).overflow (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          (addSubExact (lanes[i]'hi).subtract (busAddsubFieldA lanes (x (t-L)) i)
            (busAddsubFieldB lanes (y (t-L)) i))
          (max (busAddsubFieldA lanes (x (t-L)) i).ty.bp
               (busAddsubFieldB lanes (y (t-L)) i).ty.bp) (lanes[i]'hi).outputBp) := by
  rw [busAddsubOutput_field lanes L x y t i hi,delayed_of_le 0 _ ht]
  cases hs : (lanes[i]'hi).outputSigned <;>
    simp [busAddsubLaneWord,busAddsubAt,addSubValue,BusAddsubLane.arith,
      List.getElem?_eq_getElem hi,hs,ofBits_toBits_fit_signed,ofBits_toBits_fit_unsigned,hw]

end Casper.Blocks
