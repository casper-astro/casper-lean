/- Correctness of actual generated synchronous bus_addsub, with full-length vectors. -/
import CasperLean.Blocks.BusAddsubGenerator
import CasperLean.Blocks.BusAddsubOutputProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- The actual generator succeeds and every data output is its packed lane result.
Input raw words are unrestricted; the splitters mask each declared input field. -/
theorem busAddsub_correct (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busAddsub (busAddsubParams lanes L m) = .ok nl ∧ ∀ t,
      nl.eval inp f t .dout 1 = some (busAddsubOutput lanes L x y t) := by
  refine ⟨busAddsubDrawing lanes L m,busAddsub_generate lanes L m hn hv,?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5,by omega⟩
  exact fun t => busAddsubDrawing_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy g t

/-- Data contract for every netlist returned by the actual generator. -/
theorem busAddsub_eval (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BA)
    (hg : busAddsub (busAddsubParams lanes L m) = .ok nl) (t : ℕ) :
    nl.eval inp f t .dout 1 = some (busAddsubOutput lanes L x y t) := by
  rw [busAddsub_generate lanes L m hn hv] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5,by omega⟩
  exact busAddsubDrawing_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy g t

/-- Every field of the actual output is the corresponding delayed encoded result. -/
theorem busAddsub_eval_field (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BA)
    (hg : busAddsub (busAddsubParams lanes L m) = .ok nl) (t i : ℕ) (hi : i < lanes.length) :
    (nl.eval inp f t .dout 1).map (fun v => field (busAddsubOutputWidths lanes) v.bits i) =
      some (delayed L 0 (fun s => busAddsubLaneWord lanes i (x s) (y s)) t) := by
  rw [busAddsub_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy f hf nl hg t]
  simp only [Option.map_some,busAddsubOutput_field lanes L x y t i hi]

/-- After latency, each output field decodes to the exact aligned sum or difference,
requantized to its output binary point and fitted under its overflow policy. -/
theorem busAddsub_eval_field_decoded_after (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BA)
    (hg : busAddsub (busAddsubParams lanes L m) = .ok nl)
    (t i : ℕ) (hi : i < lanes.length) (ht : L ≤ t) :
    (nl.eval inp f t .dout 1).map (fun v => ofBits (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
      (field (busAddsubOutputWidths lanes) v.bits i)) =
      some (fit (lanes[i]'hi).overflow (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          (addSubExact (lanes[i]'hi).subtract (busAddsubFieldA lanes (x (t-L)) i)
            (busAddsubFieldB lanes (y (t-L)) i))
          (max (busAddsubFieldA lanes (x (t-L)) i).ty.bp
               (busAddsubFieldB lanes (y (t-L)) i).ty.bp) (lanes[i]'hi).outputBp)) := by
  rw [busAddsub_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy f hf nl hg t]
  simp only [Option.map_some]
  rw [busAddsubOutput_field_decoded_after lanes L x y t i hi ht
    (hv lanes[i] (List.getElem_mem hi)).2.2.1]

/-- Before latency elapses, the generated packed output has zero bits. -/
theorem busAddsub_eval_startup (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BA)
    (hg : busAddsub (busAddsubParams lanes L m) = .ok nl) (t : ℕ) (ht : t < L) :
    nl.eval inp f t .dout 1 = some ⟨{w := (busAddsubOutputWidths lanes).sum},0⟩ := by
  rw [busAddsub_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy f hf nl hg t,
    busAddsubOutput_startup lanes L x y t ht]

/-- The enabled miscellaneous channel is independently delayed by the same latency. -/
theorem busAddsub_eval_misc (lanes : List BusAddsubLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 3 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f) (nl : Netlist BA)
    (hg : busAddsub (busAddsubParams lanes L true) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busAddsub_generate lanes L true hn hv] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  rw [Netlist.eval_outport _ inp (busAddsub_prim_misco lanes L) (busAddsub_driver_misco lanes L)]
  apply Netlist.eval_delay_delayed _ inp (busAddsub_prim_dmisc lanes L)
    (busAddsub_driver_dmisc lanes L) (g+1) _ t 1
  intro s
  rw [Netlist.eval_inport _ inp (busAddsub_prim_misci lanes L)]
  exact hx s

end Casper.Blocks
