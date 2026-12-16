/- Equal-width arithmetic splitting uses the same actual drawing as repeated lanes. -/
import CasperLean.Blocks.BusExpandEqualProofs
import CasperLean.Blocks.BusExpandRunProofs

namespace Casper.Blocks
open Casper.HW

/-- Equal-width signed/unsigned drawings are the arbitrary-width drawing with
the lane repeated. This is equality of actual blocks, wires and names. -/
theorem busExpandEqualDrawing_eq_replicate (N w : ℕ) (bp : ℤ) (signed : Bool) :
    busExpandEqualDrawing N w bp (if signed then 1 else 0) =
      busExpandDrawing (List.replicate N ⟨w,bp,signed⟩) := by
  let lane : BusExpandLane := ⟨w,bp,signed⟩
  change
    ({blocks := [(.busIn,.inport 1)] ++ (List.range N).flatMap (fun q =>
        [(.slice (N-q),.sliceU w (-(q*w : ℤ)) ((if signed then (1:ℤ) else 0) = 2)),
         (.reint (N-q),.reinterpret (if (if signed then (1:ℤ) else 0) = 1 then .signed else .unsigned) bp),
         (.out (N-q),.outport (q+1))]),
      wires := _, name := _} : Netlist BE) =
    ({blocks := [(.busIn,.inport 1)] ++
        (List.range (List.replicate N lane).length).flatMap (fun q =>
          let a := (List.replicate N lane).getD q ⟨0,0,false⟩
          let k := (List.replicate N lane).length-q
          [(.slice k,.sliceU a.width
            (-(((((List.replicate N lane).map (·.width)).take q).sum : ℕ) : ℤ)) false),
           (.reint k,.reinterpret (if a.signed then .signed else .unsigned) a.bp),
           (.out k,.outport (q+1))]),
      wires := _, name := _} : Netlist BE)
  congr 1
  · simp only [List.length_replicate]
    congr 1
    apply List.flatMap_congr
    intro q hq
    have hq' : q < N := List.mem_range.mp hq
    cases signed <;>
      simp [lane, hq',
        List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hq'), Nat.cast_mul]
  · simp only [List.length_replicate]
    apply List.flatMap_congr
    intro q _
    change [⟨.busIn,1,.slice (N-q),1⟩,⟨.slice (N-q),1,.reint (N-q),1⟩,
        (⟨.reint (N-q),1,.out (N-q),1⟩ : Wire BE)] =
      [⟨.busIn,1,.slice ((List.replicate N lane).length-q),1⟩,
       ⟨.slice ((List.replicate N lane).length-q),1,.reint ((List.replicate N lane).length-q),1⟩,
       ⟨.reint ((List.replicate N lane).length-q),1,.out ((List.replicate N lane).length-q),1⟩]
    simp
  · funext v
    cases v <;> simp [List.length_replicate] <;> rfl

/-- Actual equal-width arithmetic generator, expressed using the proved runner drawing. -/
theorem busExpandEqual_generate_arithmetic (N w : ℕ) (bp : ℤ) (signed : Bool)
    (hN : 0 < N) (hw : 0 < w) (hb : bp ≤ w) :
    busExpand ⟨true,N,[w],[bp],[if signed then 1 else 0]⟩ =
      .ok (busExpandDrawing (List.replicate N ⟨w,bp,signed⟩)) := by
  rw [busExpandEqual_eq N w bp (if signed then 1 else 0) hN hw hb
    (by cases signed <;> simp), busExpandEqualDrawing_eq_replicate]

/-- Complete actual output streams, including missing-input and slice-failure behavior. -/
theorem busExpandEqual_run (N w : ℕ) (bp : ℤ) (signed : Bool)
    (hN : 0 < N) (hw : 0 < w) (hb : bp ≤ w) (nl : Netlist BE)
    (hg : busExpand ⟨true,N,[w],[bp],[if signed then 1 else 0]⟩ = .ok nl)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    nl.run ins T = busExpandLaneStreams (List.replicate N ⟨w,bp,signed⟩) ins T := by
  rw [busExpandEqual_generate_arithmetic N w bp signed hN hw hb] at hg
  cases Except.ok.inj hg
  exact busExpandDrawing_run _ ins T

theorem busExpandEqual_sem (N w : ℕ) (bp : ℤ) (signed : Bool)
    (hN : 0 < N) (hw : 0 < w) (hb : bp ≤ w) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busExpand ⟨true,N,[w],[bp],[if signed then 1 else 0]⟩) ins T =
      busExpandLaneStreams (List.replicate N ⟨w,bp,signed⟩) ins T := by
  rw [busExpandEqual_generate_arithmetic N w bp signed hN hw hb]
  exact busExpandDrawing_run _ ins T

/-- Each equal-width physical port reads its exact field from a present width-correct input. -/
theorem busExpandEqual_sem_value (N w : ℕ) (bp : ℤ) (signed : Bool)
    (hN : 0 < N) (hw : 0 < w) (hb : bp ≤ w) (q fuel T t : ℕ)
    (hq : q < N) (ht : t ≤ T) (ins : Array (Array (Option TV))) (v : TV)
    (hv : v.ty.w = N*w) (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busExpand ⟨true,N,[w],[bp],[if signed then 1 else 0]⟩)
      ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w := w, arith := if signed then .signed else .unsigned, bp := bp},
        field (List.replicate N w) v.bits q⟩ := by
  rw [busExpandEqual_sem N w bp signed hN hw hb]
  have h := busExpandLaneStreams_value (List.replicate N ⟨w,bp,signed⟩) q T t
    (by simpa using hq) ht ins v (by simpa [busExpandWidths] using hv) hx
  simpa [BusExpandLane.ty, busExpandWidths] using h

/-- The same lane contract through the existing optimized public output interface. -/
theorem busExpandEqual_out_value (N w : ℕ) (bp : ℤ) (signed : Bool)
    (hN : 0 < N) (hw : 0 < w) (hb : bp ≤ w) (nl : Netlist BE)
    (hg : busExpand ⟨true,N,[w],[bp],[if signed then 1 else 0]⟩ = .ok nl)
    (q t fuel : ℕ) (hq : q < N) (inp : ℕ → ℕ → Option TV) (v : TV)
    (hv : v.ty.w = N*w) (hx : inp 1 t = some v) :
    nl.out inp fuel (q+1) t =
      some ⟨{w := w, arith := if signed then .signed else .unsigned, bp := bp},
        field (List.replicate N w) v.bits q⟩ := by
  rw [busExpandEqual_generate_arithmetic N w bp signed hN hw hb] at hg
  cases Except.ok.inj hg
  have h := busExpand_out_value (List.replicate N ⟨w,bp,signed⟩) q
    (by simpa using hq) inp v t fuel (by simpa [busExpandWidths] using hv) hx
  simpa [BusExpandLane.ty, busExpandWidths] using h

end Casper.Blocks
