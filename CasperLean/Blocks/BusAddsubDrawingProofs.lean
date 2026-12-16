/- Evaluation of the concrete bus_addsub drawing with proved child runners. -/
import CasperLean.Blocks.BusAddsubStructure
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.RegisteredCombLemmas
import CasperLean.Core.LibraryLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- The declared arithmetic field produced by splitting input A. -/
def busAddsubFieldA (lanes : List BusAddsubLane) (x i : ℕ) : TV :=
  ⟨(busAddsubAt lanes i).a.ty, field (busAddsubWidthsA lanes) x i⟩

/-- The declared arithmetic field produced by splitting input B. -/
def busAddsubFieldB (lanes : List BusAddsubLane) (x i : ℕ) : TV :=
  ⟨(busAddsubAt lanes i).b.ty, field (busAddsubWidthsB lanes) x i⟩

/-- Encoded user-precision result before the configured latency. -/
def busAddsubLaneWord (lanes : List BusAddsubLane) (i x y : ℕ) : ℕ :=
  let l := busAddsubAt lanes i
  (addSubValue l.subtract l.arith l.outputWidth l.outputBp l.quant.mode l.overflow
    (busAddsubFieldA lanes x i) (busAddsubFieldB lanes y i)).bits

/-- A lane's typed registered result with zero startup. -/
def busAddsubLaneValue (lanes : List BusAddsubLane) (L : ℕ)
    (x y : ℕ → ℕ) (t i : ℕ) : TV :=
  let l := busAddsubAt lanes i
  ⟨{w := l.outputWidth, arith := l.arith, bp := l.outputBp},
    delayed L 0 (fun t => busAddsubLaneWord lanes i (x t) (y t)) t⟩

/-- The bus-create packer concatenates lane words from MSB to LSB. -/
def busAddsubOutput (lanes : List BusAddsubLane) (L : ℕ) (x y : ℕ → ℕ) (t : ℕ) : TV :=
  let vs := (List.range lanes.length).map (fun i => busAddsubLaneValue lanes L x y t i)
  ⟨{w := (vs.map (·.ty.w)).sum}, Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩

private theorem ba_inputs_valid_a (lanes : List BusAddsubLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busAddsubInputsA lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact (hv l hl).1

private theorem ba_inputs_valid_b (lanes : List BusAddsubLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ b ∈ busAddsubInputsB lanes, b.Valid := by
  intro b hb
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
  exact (hv l hl).2.1

private theorem ba_eval_split_a (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t i : ℕ) (hi : i < lanes.length)
    (hw : ty.w = (busAddsubWidthsA lanes).sum) (hx : inp 1 t = some ⟨ty,x⟩) :
    (busAddsubDrawing lanes L m).eval inp (g+2) t .aDebus (i+1) = some (busAddsubFieldA lanes x i) := by
  apply Netlist.eval_lib_unary_value _ inp (busAddsub_prim_aDebus lanes L m)
    (busAddsub_driver_aDebus lanes L m) (g+1) t (i+1) ⟨ty,x⟩
  · rw [Netlist.eval_inport _ inp (busAddsub_prim_a lanes L m)]
    exact hx
  · intro ins hins
    have h := busExpand_sem_value (busAddsubInputsA lanes) (by simpa [busAddsubInputsA] using hn)
      (ba_inputs_valid_a lanes hv) i 64 t t (by simpa [busAddsubInputsA] using hi) (by omega)
      ins ⟨ty,x⟩ (by simpa [busAddsubWidthsA] using hw) hins
    simpa [busAddsubSplit,debusPrim,busExpandParams,busAddsubInputsA,busAddsubWidthsA,busExpandWidths,
      busAddsubFieldA,busAddsubAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

private theorem ba_eval_split_b (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t i : ℕ) (hi : i < lanes.length)
    (hw : ty.w = (busAddsubWidthsB lanes).sum) (hx : inp 2 t = some ⟨ty,x⟩) :
    (busAddsubDrawing lanes L m).eval inp (g+2) t .bDebus (i+1) = some (busAddsubFieldB lanes x i) := by
  apply Netlist.eval_lib_unary_value _ inp (busAddsub_prim_bDebus lanes L m)
    (busAddsub_driver_bDebus lanes L m) (g+1) t (i+1) ⟨ty,x⟩
  · rw [Netlist.eval_inport _ inp (busAddsub_prim_b lanes L m)]
    exact hx
  · intro ins hins
    have h := busExpand_sem_value (busAddsubInputsB lanes) (by simpa [busAddsubInputsB] using hn)
      (ba_inputs_valid_b lanes hv) i 64 t t (by simpa [busAddsubInputsB] using hi) (by omega)
      ins ⟨ty,x⟩ (by simpa [busAddsubWidthsB] using hw) hins
    simpa [busAddsubSplit,debusPrim,busExpandParams,busAddsubInputsB,busAddsubWidthsB,busExpandWidths,
      busAddsubFieldB,busAddsubAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

private theorem ba_comb_lane (lanes : List BusAddsubLane) (L i : ℕ) (hi : i < lanes.length) (x y : ℕ) :
    ((lanes[i]'hi).primitive L).evalComb [busAddsubFieldA lanes x i,busAddsubFieldB lanes y i] =
      some ⟨{w := (lanes[i]'hi).outputWidth, arith := (lanes[i]'hi).arith, bp := (lanes[i]'hi).outputBp},
        busAddsubLaneWord lanes i x y⟩ := by
  simp [BusAddsubLane.primitive,Prim.evalComb_addSub,addSubValue,busAddsubLaneWord,busAddsubAt,
    List.getElem?_eq_getElem hi]

/-- Each actual drawn AddSub produces its own registered, typed lane result. -/
theorem busAddsubDrawing_eval_lane (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (g t i : ℕ) (hi : i < lanes.length) :
    (busAddsubDrawing lanes L m).eval inp (g+3) t (.addsub (i+1)) 1 =
      some (busAddsubLaneValue lanes L x y t i) := by
  have h := Netlist.eval_binary_delayed (busAddsubDrawing lanes L m) inp
    (busAddsub_prim_lane lanes L m i hi) (busAddsub_driver_lane_a lanes L m i hi)
    (busAddsub_driver_lane_b lanes L m i hi) rfl rfl rfl (by intro n he; cases he) (g+2)
    (fun s => busAddsubFieldA lanes (x s) i) (fun s => busAddsubFieldB lanes (y s) i)
    {w := (lanes[i]'hi).outputWidth, arith := (lanes[i]'hi).arith, bp := (lanes[i]'hi).outputBp}
    (fun s => busAddsubLaneWord lanes i (x s) (y s))
    (fun s => ba_eval_split_a lanes L m hn hv inp tyA (x s) g s i hi hwA (hx s))
    (fun s => ba_eval_split_b lanes L m hn hv inp tyB (y s) g s i hi hwB (hy s))
    (fun s => ba_comb_lane lanes L i hi (x s) (y s)) t 1
  simpa [busAddsubLaneValue,busAddsubAt,List.getElem?_eq_getElem hi,
    BusAddsubLane.primitive,Prim.latency] using h

/-- The concrete drawing's output packs all independently computed lanes. -/
theorem busAddsubDrawing_eval (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA lanes).sum) (hwB : tyB.w = (busAddsubWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (g t : ℕ) : (busAddsubDrawing lanes L m).eval inp (g+5) t .dout 1 =
      some (busAddsubOutput lanes L x y t) := by
  rw [Netlist.eval_outport _ inp (busAddsub_prim_dout lanes L m) (busAddsub_driver_dout lanes L m)]
  apply Netlist.eval_lib_values _ inp (busAddsub_prim_bussify lanes L m) (g+3) t 1
    (busAddsubLaneValue lanes L x y t)
  · intro i hi
    rw [busAddsub_driver_bussify lanes L m i hi]
    exact busAddsubDrawing_eval_lane lanes L m hn hv inp tyA tyB x y hwA hwB hx hy g t i hi
  · intro ins hins
    simpa [busAddsubOutput,List.map_map,Function.comp_def] using
      busCreate_sem_value lanes.length hn 64 t t ins (busAddsubLaneValue lanes L x y t) (by omega) hins

end Casper.Blocks
