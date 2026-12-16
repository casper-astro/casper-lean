/- Scalar parameter broadcasting for the existing bus_expand generator. -/
import CasperLean.Blocks.Bus
import CasperLean.Blocks.BusExpandProofs

namespace Casper.Blocks
open Casper.HW

/-- A scalar binary point has the same meaning as a full-length repeated vector,
even when other parameters cause a generator error. -/
theorem busExpand_broadcast_bp (ws ats : List ℤ) (bp outputNum : ℤ) :
    busExpand ⟨false, outputNum, ws, [bp], ats⟩ =
      busExpand ⟨false, outputNum, ws, List.replicate ws.length bp, ats⟩ := by
  by_cases h : ws.length = 1
  · obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp h
    rfl
  · simp [busExpand, h]

/-- The same broadcasting law for a scalar arithmetic type. -/
theorem busExpand_broadcast_arith (ws bps : List ℤ) (tyCode outputNum : ℤ) :
    busExpand ⟨false, outputNum, ws, bps, [tyCode]⟩ =
      busExpand ⟨false, outputNum, ws, bps, List.replicate ws.length tyCode⟩ := by
  by_cases h : ws.length = 1
  · obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp h
    rfl
  · simp [busExpand, h]

/-- Scalar binary-point and arithmetic-type parameters are exactly equivalent to
full-length repeated vectors in arbitrary-width mode, including the empty-width case.
This preserves both successful drawings and generator errors. -/
theorem busExpand_broadcast (ws : List ℤ) (bp tyCode : ℤ) (outputNum : ℤ) :
    busExpand ⟨false, outputNum, ws, [bp], [tyCode]⟩ =
      busExpand ⟨false, outputNum, ws, List.replicate ws.length bp,
        List.replicate ws.length tyCode⟩ := by
  by_cases h : ws.length = 1
  · obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp h
    rfl
  · simp [busExpand, h]

/-- The common scalar-parameter API inherits the arbitrary-width arithmetic-lane
contract. Output fields are ordered MSB first and have the requested common type
and binary point. Binary points may be negative, as allowed by this generator. -/
theorem busExpand_broadcast_correct (ws : List ℕ) (bp : ℤ) (signed : Bool)
    (hn : 0 < ws.length) (hval : ∀ w ∈ ws, 0 < w ∧ bp ≤ (w : ℤ))
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x t f : ℕ)
    (hw : ty.w = ws.sum) (hx : inp 1 t = some ⟨ty, x⟩) (hf : 4 ≤ f) :
    ∃ nl, busExpand ⟨false, 0, ws.map (fun w => (w : ℤ)), [bp], [if signed then 1 else 0]⟩ = .ok nl ∧
      ∀ q (hq : q < ws.length),
        nl.prim (.out (ws.length - q)) = some (.outport (q + 1)) ∧
        nl.eval inp f t (.out (ws.length - q)) 1 =
          some ⟨{ w := ws[q], arith := if signed then .signed else .unsigned, bp := bp },
            field ws x q⟩ := by
  let lanes := ws.map fun w => (⟨w, bp, signed⟩ : BusExpandLane)
  have hl : lanes.length = ws.length := by simp [lanes]
  have hwidths : busExpandWidths lanes = ws := by
    simp [busExpandWidths, lanes, List.map_map, Function.comp_def]
  have hv : ∀ a ∈ lanes, a.Valid := by
    intro a ha
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp ha
    exact hval w hw'
  obtain ⟨nl, hg, ho⟩ := busExpand_correct lanes (by omega) hv inp ty x t f
    (by simpa [hwidths] using hw) hx hf
  refine ⟨nl, ?_, ?_⟩
  · rw [busExpand_broadcast]
    cases signed <;>
      simpa [busExpandParams, lanes, List.map_map, Function.comp_def, ← List.map_eq_flatMap] using hg
  · intro q hq
    have := ho q (by omega)
    simpa [lanes, BusExpandLane.ty, hwidths] using this

end Casper.Blocks
