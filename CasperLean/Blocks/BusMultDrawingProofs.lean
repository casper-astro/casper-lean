/- Evaluation of the concrete bus_mult drawing with proved child runners. -/
import CasperLean.Blocks.BusMultStructure
import CasperLean.Blocks.BusMultArithmetic
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.RegisteredCombLemmas
import CasperLean.Core.LibraryLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- The declared arithmetic field produced by splitting input A. -/
def busMultFieldA (lanes : List BusMultLane) (x i : ℕ) : TV :=
  ⟨(busMultAt lanes i).a.ty, field (busMultWidthsA lanes) x i⟩

/-- The declared arithmetic field produced by splitting input B. -/
def busMultFieldB (lanes : List BusMultLane) (x i : ℕ) : TV :=
  ⟨(busMultAt lanes i).b.ty, field (busMultWidthsB lanes) x i⟩

/-- Encoded user-precision result before the configured latency. -/
def busMultLaneWord (lanes : List BusMultLane) (i x y : ℕ) : ℕ :=
  let l := busMultAt lanes i
  (multUserValue l.arith l.outputWidth l.outputBp l.quant.mode l.overflow
    (busMultFieldA lanes x i) (busMultFieldB lanes y i)).bits

/-- A lane's typed registered result with zero startup. -/
def busMultLaneValue (lanes : List BusMultLane) (L : ℕ)
    (x y : ℕ → ℕ) (t i : ℕ) : TV :=
  let l := busMultAt lanes i
  ⟨{w := l.outputWidth, arith := l.arith, bp := l.outputBp},
    delayed L 0 (fun t => busMultLaneWord lanes i (x t) (y t)) t⟩

/-- The bus-create packer concatenates lane words from MSB to LSB. -/
def busMultOutput (lanes : List BusMultLane) (L : ℕ) (x y : ℕ → ℕ) (t : ℕ) : TV :=
  let vs := (List.range lanes.length).map (fun i => busMultLaneValue lanes L x y t i)
  ⟨{w := (vs.map (·.ty.w)).sum}, Casper.concat (vs.map fun v => (v.bits,v.ty.w))⟩

private theorem bm_inputs_valid_a (lanes : List BusMultLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busMultInputsA lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact (hv l hl).1

private theorem bm_inputs_valid_b (lanes : List BusMultLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ b ∈ busMultInputsB lanes, b.Valid := by
  intro b hb
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
  exact (hv l hl).2.1

private theorem bm_eval_rep_a (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t : ℕ) (hx : inp 1 t = some ⟨ty,x⟩) :
    (busMultDrawing lanes L m I).eval inp (g+2) t .repa 1 = some ⟨{w := ty.w},x⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (busMult_prim_repa lanes L m I)
    (busMult_driver_repa lanes L m I) (g+1) t 1 ⟨ty,x⟩
  · rw [Netlist.eval_inport _ inp (busMult_prim_a lanes L m I)]
    exact hx
  · intro ins hins
    simpa [busMultRep] using busReplicate_one_sem_value false 64 t t ins ⟨ty,x⟩ (by omega) hins

private theorem bm_eval_rep_b (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t : ℕ) (hx : inp 2 t = some ⟨ty,x⟩) :
    (busMultDrawing lanes L m I).eval inp (g+2) t .repb 1 = some ⟨{w := ty.w},x⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (busMult_prim_repb lanes L m I)
    (busMult_driver_repb lanes L m I) (g+1) t 1 ⟨ty,x⟩
  · rw [Netlist.eval_inport _ inp (busMult_prim_b lanes L m I)]
    exact hx
  · intro ins hins
    simpa [busMultRep] using busReplicate_one_sem_value false 64 t t ins ⟨ty,x⟩ (by omega) hins

private theorem bm_eval_split_a (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t i : ℕ) (hi : i < lanes.length)
    (hw : ty.w = (busMultWidthsA lanes).sum) (hx : inp 1 t = some ⟨ty,x⟩) :
    (busMultDrawing lanes L m I).eval inp (g+3) t .aDebus (i+1) = some (busMultFieldA lanes x i) := by
  apply Netlist.eval_lib_unary_value _ inp (busMult_prim_aDebus lanes L m I)
    (busMult_driver_aDebus lanes L m I) (g+2) t (i+1) ⟨{w := ty.w},x⟩
  · exact bm_eval_rep_a lanes L m I inp ty x g t hx
  · intro ins hins
    have h := busExpand_sem_value (busMultInputsA lanes) (by simpa [busMultInputsA] using hn)
      (bm_inputs_valid_a lanes hv) i 64 t t (by simpa [busMultInputsA] using hi) (by omega)
      ins ⟨{w := ty.w},x⟩ (by simpa [busMultWidthsA] using hw) hins
    simpa [busMultSplit,debusPrim,busExpandParams,busMultInputsA,busMultWidthsA,busExpandWidths,
      busMultFieldA,busMultAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

private theorem bm_eval_split_b (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t i : ℕ) (hi : i < lanes.length)
    (hw : ty.w = (busMultWidthsB lanes).sum) (hx : inp 2 t = some ⟨ty,x⟩) :
    (busMultDrawing lanes L m I).eval inp (g+3) t .bDebus (i+1) = some (busMultFieldB lanes x i) := by
  apply Netlist.eval_lib_unary_value _ inp (busMult_prim_bDebus lanes L m I)
    (busMult_driver_bDebus lanes L m I) (g+2) t (i+1) ⟨{w := ty.w},x⟩
  · exact bm_eval_rep_b lanes L m I inp ty x g t hx
  · intro ins hins
    have h := busExpand_sem_value (busMultInputsB lanes) (by simpa [busMultInputsB] using hn)
      (bm_inputs_valid_b lanes hv) i 64 t t (by simpa [busMultInputsB] using hi) (by omega)
      ins ⟨{w := ty.w},x⟩ (by simpa [busMultWidthsB] using hw) hins
    simpa [busMultSplit,debusPrim,busExpandParams,busMultInputsB,busMultWidthsB,busExpandWidths,
      busMultFieldB,busMultAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

private theorem bm_comb_lane (lanes : List BusMultLane) (L i : ℕ) (I : BusMultImpl) (hi : i < lanes.length) (x y : ℕ) :
    ((lanes[i]'hi).primitive L I).evalComb [busMultFieldA lanes x i,busMultFieldB lanes y i] =
      some ⟨{w := (lanes[i]'hi).outputWidth, arith := (lanes[i]'hi).arith, bp := (lanes[i]'hi).outputBp},
        busMultLaneWord lanes i x y⟩ := by
  simp [BusMultLane.primitive,Prim.evalComb_multUser,multUserValue,busMultLaneWord,busMultAt,
    List.getElem?_eq_getElem hi]

/-- Each actual drawn Mult produces its own registered, typed lane result. -/
theorem busMultDrawing_eval_lane (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (g t i : ℕ) (hi : i < lanes.length) :
    (busMultDrawing lanes L m I).eval inp (g+4) t (.mult (i+1)) 1 =
      some (busMultLaneValue lanes L x y t i) := by
  have h := Netlist.eval_binary_delayed (busMultDrawing lanes L m I) inp
    (busMult_prim_lane lanes L m I i hi) (busMult_driver_lane_a lanes L m I i hi)
    (busMult_driver_lane_b lanes L m I i hi) rfl rfl rfl (by intro n he; cases he) (g+3)
    (fun s => busMultFieldA lanes (x s) i) (fun s => busMultFieldB lanes (y s) i)
    {w := (lanes[i]'hi).outputWidth, arith := (lanes[i]'hi).arith, bp := (lanes[i]'hi).outputBp}
    (fun s => busMultLaneWord lanes i (x s) (y s))
    (fun s => bm_eval_split_a lanes L m I hn hv inp tyA (x s) g s i hi hwA (hx s))
    (fun s => bm_eval_split_b lanes L m I hn hv inp tyB (y s) g s i hi hwB (hy s))
    (fun s => bm_comb_lane lanes L i I hi (x s) (y s)) t 1
  simpa [busMultLaneValue,busMultAt,List.getElem?_eq_getElem hi,
    BusMultLane.primitive,Prim.latency] using h

/-- The concrete drawing's output packs all independently computed lanes. -/
theorem busMultDrawing_eval (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (g t : ℕ) : (busMultDrawing lanes L m I).eval inp (g+6) t .out 1 =
      some (busMultOutput lanes L x y t) := by
  rw [Netlist.eval_outport _ inp (busMult_prim_dout lanes L m I) (busMult_driver_dout lanes L m I)]
  apply Netlist.eval_lib_values _ inp (busMult_prim_bussify lanes L m I) (g+4) t 1
    (busMultLaneValue lanes L x y t)
  · intro i hi
    rw [busMult_driver_bussify lanes L m I i hi]
    exact busMultDrawing_eval_lane lanes L m I hn hv inp tyA tyB x y hwA hwB hx hy g t i hi
  · intro ins hins
    simpa [busMultOutput,List.map_map,Function.comp_def] using
      busCreate_sem_value lanes.length hn 64 t t ins (busMultLaneValue lanes L x y t) (by omega) hins

end Casper.Blocks
