/- Correctness of actual generated synchronous bus_mult, with full-length vectors. -/
import CasperLean.Blocks.BusMultGenerator
import CasperLean.Blocks.BusMultOutputProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- The actual generator succeeds and every data output is its packed lane result.
Input raw words are unrestricted; the splitters mask each declared input field. -/
theorem busMult_correct (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 6 ≤ f) :
    ∃ nl, busMult (busMultParams lanes L m I) = .ok nl ∧ ∀ t,
      nl.eval inp f t .out 1 = some (busMultOutput lanes L x y t) := by
  refine ⟨busMultDrawing lanes L m I,busMult_generate lanes L m I hn hv,?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+6 := ⟨f-6,by omega⟩
  exact fun t => busMultDrawing_eval lanes L m I hn hv inp tyA tyB x y hwA hwB hx hy g t

/-- Data contract for every netlist returned by the actual generator. -/
theorem busMult_eval (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 6 ≤ f) (nl : Netlist BMu)
    (hg : busMult (busMultParams lanes L m I) = .ok nl) (t : ℕ) :
    nl.eval inp f t .out 1 = some (busMultOutput lanes L x y t) := by
  rw [busMult_generate lanes L m I hn hv] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+6 := ⟨f-6,by omega⟩
  exact busMultDrawing_eval lanes L m I hn hv inp tyA tyB x y hwA hwB hx hy g t

/-- Every field of the actual output is the corresponding delayed encoded result. -/
theorem busMult_eval_field (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 6 ≤ f) (nl : Netlist BMu)
    (hg : busMult (busMultParams lanes L m I) = .ok nl) (t i : ℕ) (hi : i < lanes.length) :
    (nl.eval inp f t .out 1).map (fun v => field (busMultOutputWidths lanes) v.bits i) =
      some (delayed L 0 (fun s => busMultLaneWord lanes i (x s) (y s)) t) := by
  rw [busMult_eval lanes L m I hn hv inp tyA tyB x y hwA hwB hx hy f hf nl hg t]
  simp only [Option.map_some,busMultOutput_field lanes L x y t i hi]

/-- After latency, each output field decodes to the exact product,
requantized to its output binary point and fitted under its overflow policy. -/
theorem busMult_eval_field_decoded_after (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 6 ≤ f) (nl : Netlist BMu)
    (hg : busMult (busMultParams lanes L m I) = .ok nl)
    (t i : ℕ) (hi : i < lanes.length) (ht : L ≤ t) :
    (nl.eval inp f t .out 1).map (fun v => ofBits (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
      (field (busMultOutputWidths lanes) v.bits i)) =
      some (fit (lanes[i]'hi).overflow (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          ((busMultFieldA lanes (x (t-L)) i).val * (busMultFieldB lanes (y (t-L)) i).val)
          ((busMultFieldA lanes (x (t-L)) i).ty.bp +
           (busMultFieldB lanes (y (t-L)) i).ty.bp) (lanes[i]'hi).outputBp)) := by
  rw [busMult_eval lanes L m I hn hv inp tyA tyB x y hwA hwB hx hy f hf nl hg t]
  simp only [Option.map_some]
  rw [busMultOutput_field_decoded_after lanes L x y t i hi ht
    (hv lanes[i] (List.getElem_mem hi)).2.2.1]

/-- Before latency elapses, the generated packed output has zero bits. -/
theorem busMult_eval_startup (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 6 ≤ f) (nl : Netlist BMu)
    (hg : busMult (busMultParams lanes L m I) = .ok nl) (t : ℕ) (ht : t < L) :
    nl.eval inp f t .out 1 = some ⟨{w := (busMultOutputWidths lanes).sum},0⟩ := by
  rw [busMult_eval lanes L m I hn hv inp tyA tyB x y hwA hwB hx hy f hf nl hg t,
    busMultOutput_startup lanes L x y t ht]

/-- The enabled miscellaneous channel is independently delayed by the same latency. -/
theorem busMult_eval_misc (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 3 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f) (nl : Netlist BMu)
    (hg : busMult (busMultParams lanes L true I) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busMult_generate lanes L true I hn hv] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  rw [Netlist.eval_outport _ inp (busMult_prim_misco lanes L I) (busMult_driver_misco lanes L I)]
  apply Netlist.eval_delay_delayed _ inp (busMult_prim_dmisc lanes L I)
    (busMult_driver_dmisc lanes L I) (g+1) _ t 1
  intro s
  rw [Netlist.eval_inport _ inp (busMult_prim_misci lanes L I)]
  exact hx s

end Casper.Blocks
