/- Complex paired-lane bus_negate via the actual generator and real runner. -/
import CasperLean.Blocks.BusNegateEvalProofs
import CasperLean.Blocks.BusParamLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private def bncBlock (lanes : List BusNegateLane) (latency i : ℕ) : BN × Prim :=
  let l := lanes.getD i ⟨0,0,.wrap⟩
  (.neg (i+1), .negate l.width l.bp l.overflow latency)

private def bncWire (i : ℕ) : Wire BN := ⟨.debus,i+1,.neg (i+1),1⟩

private def bncStep (lanes : List BusNegateLane) (latency i : ℕ)
    (s : List (BN × Prim) × List (Wire BN) × Option Ovf) :
    List (BN × Prim) × List (Wire BN) × Option Ovf :=
  (s.1 ++ [bncBlock lanes latency i], s.2.1 ++ [bncWire i],
    some (lanes.getD i ⟨0,0,.wrap⟩).overflow)

private def bncActualStep (lanes : List BusNegateLane) (latency i : ℕ)
    (s : List (BN × Prim) × List (Wire BN) × Option Ovf) :
    Except String (ForInStep (List (BN × Prim) × List (Wire BN) × Option Ovf)) := do
  let mut oflow := s.2.2
  match (lanes.map BusNegateLane.overflowCode).getD i 0 with
  | 0 => oflow := some .wrap
  | 1 => oflow := some .saturate
  | 2 => throw "Flag as error: not modelled"
  | _ => pure ()
  let some o := oflow | throw "Unrecognized function or variable 'of'"
  pure (.yield
    (s.1 ++ [(.neg (i+1), .negate
      (((lanes.map (fun l => (l.width : ℤ))).getD i 0).toNat)
      ((lanes.map (·.bp)).getD i 0) o latency)],
     s.2.1 ++ [bncWire i], oflow))

private theorem bnc_step_eq (lanes : List BusNegateLane) (latency i : ℕ)
    (hi : i < lanes.length) (s : List (BN × Prim) × List (Wire BN) × Option Ovf) :
    bncActualStep lanes latency i s =
      (pure (.yield (bncStep lanes latency i s)) : Except String (ForInStep _)) := by
  cases ho : (lanes[i]'hi).overflow <;>
    simp [bncActualStep, bncStep, bncBlock, bncWire, BusNegateLane.overflowCode, ho,
      List.getElem?_eq_getElem hi]

private theorem bnc_forIn (lanes : List BusNegateLane) (latency : ℕ)
    (xs : List ℕ) (hxs : ∀ i ∈ xs, i < lanes.length)
    (s : List (BN × Prim) × List (Wire BN) × Option Ovf) :
    (forIn xs s (bncActualStep lanes latency)) =
      (pure (xs.foldl (fun s i => bncStep lanes latency i s) s) : Except String _) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
      rw [List.forIn_cons, bnc_step_eq lanes latency i (hxs i (by simp)) s]
      simpa [List.foldl_cons, Except.bind] using
        ih (fun j hj => hxs j (by simp [hj])) (bncStep lanes latency i s)

private theorem bnc_fold (lanes : List BusNegateLane) (latency : ℕ) (xs : List ℕ)
    (blocks : List (BN × Prim)) (wires : List (Wire BN)) (oflow : Option Ovf) :
    ∃ o, xs.foldl (fun s i => bncStep lanes latency i s) (blocks,wires,oflow) =
      (blocks ++ xs.map (bncBlock lanes latency), wires ++ xs.map bncWire, o) := by
  induction xs generalizing blocks wires oflow with
  | nil => exact ⟨oflow, by simp⟩
  | cons i xs ih =>
      obtain ⟨o,ho⟩ := ih (blocks ++ [bncBlock lanes latency i])
        (wires ++ [bncWire i]) (some (lanes.getD i ⟨0,0,.wrap⟩).overflow)
      refine ⟨o, ?_⟩
      simpa [bncStep, List.map_cons, List.append_assoc] using ho

private theorem bnc_debus_eq (lanes : List BusNegateLane) :
    busNegateDebus lanes =
      .lib "casper_library_flow_control/bus_expand"
        [("mode", "divisions of arbitrary size"),
         ("outputWidth", mat2str (lanes.map (fun l => (l.width : ℤ)))),
         ("outputBinaryPt", mat2str (lanes.map (·.bp))),
         ("outputArithmeticType", s!"ones(1,{lanes.length})")]
        1 lanes.length
        (Netlist.sem 64 (busExpand ⟨false, 0, lanes.map (fun l => (l.width : ℤ)),
          lanes.map (·.bp), List.replicate lanes.length 1⟩)) := by
  simp [busNegateDebus, busNegateInputs, busExpandParams, List.map_map,
    List.map_const', Function.comp_def]

private def bncGeneratedDebus (lanes : List BusNegateLane) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of arbitrary size"),
     ("outputWidth", mat2str (lanes.map (fun l => (l.width : ℤ)))),
     ("outputBinaryPt", mat2str (lanes.map (·.bp))),
     ("outputArithmeticType", s!"ones(1,{lanes.length})")]
    1 lanes.length
    (Netlist.sem 64 (busExpand ⟨false, 0, lanes.map (fun l => (l.width : ℤ)),
      lanes.map (·.bp), List.replicate lanes.length 1⟩))


/-- Full-length explicit vectors with complex duplication enabled. -/
def busNegateComplexParams (lanes : List BusNegateLane) (L : ℕ) (m : Bool) : BusNegateP :=
  {(busNegateParams lanes L m) with cmplx := true}

/-- Each lane is repeated for its real and imaginary parts. -/
def busNegateComplexLanes (lanes : List BusNegateLane) : List BusNegateLane :=
  lanes.flatMap (fun l => [l,l])

private theorem bncComplex_map (lanes : List BusNegateLane) (f : BusNegateLane → ℤ) :
    (busNegateComplexLanes lanes).map f = dup (lanes.map f) := by
  simp [busNegateComplexLanes,dup,List.map_flatMap,List.flatMap_map]
private theorem bncComplex_length (lanes : List BusNegateLane) :
    (busNegateComplexLanes lanes).length = 2*lanes.length := by
  simp [busNegateComplexLanes,List.length_flatMap,Nat.mul_comm]
private theorem bncComplex_valid (lanes : List BusNegateLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ l ∈ busNegateComplexLanes lanes, l.Valid := by
  intro l hl
  simp [busNegateComplexLanes] at hl
  exact hv l hl

set_option maxHeartbeats 1000000 in
theorem busNegateComplex_generate (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid) :
    busNegate (busNegateComplexParams lanes L m) =
      .ok (busNegateDrawing (busNegateComplexLanes lanes) L m) := by
  have hzero : (lanes.map (fun l => (l.width : ℤ))).all (· = 0) = false := by
    cases lanes with
    | nil => simp at hn
    | cons l ls =>
        have hl := (hv l (by simp)).1
        have hne : l.width ≠ 0 := by omega
        simp [hne]
  have hcomp : compCount [lanes.length,lanes.length] "input" = .ok lanes.length := by
    simpa using compCount_repeat lanes.length 2 (by omega) "input"
  have hr (f : BusNegateLane → ℤ) : repTo (lanes.map f) lanes.length = .ok (lanes.map f) :=
    repTo_of_length _ _ hn (by simp)
  have hlen : lanes.length * 2 = (busNegateComplexLanes lanes).length := by
    rw [bncComplex_length,Nat.mul_comm]
  cases m <;>
    simp [busNegate,busNegateComplexParams,busNegateParams,hzero,hcomp,hr,
      Bind.bind,Except.bind, ← bncComplex_map, hlen] <;>
    simp only [← List.getElem?_map]
  case false =>
    let ls := busNegateComplexLanes lanes
    change (do
      let s ← forIn (List.range ls.length)
        (([(.din,.inport 1),(.debus,bncGeneratedDebus ls)],[⟨.din,1,.debus,1⟩],none) : List (BN × Prim) × List (Wire BN) × Option Ovf) (bncActualStep ls L)
      _) = _
    rw [bnc_forIn ls L (List.range ls.length) (by simp)]
    obtain ⟨o,ho⟩ := bnc_fold ls L (List.range ls.length) [(.din,.inport 1),(.debus,bncGeneratedDebus ls)] [⟨.din,1,.debus,1⟩] none
    rw [ho, ← busNegateDrawing_clean ls L false (by rw [bncComplex_length]; omega)]
    simp [Bind.bind,Except.bind,pure,Except.pure,busNegateDrawing,bncGeneratedDebus,bnc_debus_eq,
      List.append_assoc]
    all_goals rfl

  case true =>
    let ls := busNegateComplexLanes lanes
    change (do
      let s ← forIn (List.range ls.length)
        (([(.din,.inport 1),(.misci,.inport 2),(.debus,bncGeneratedDebus ls)],[⟨.din,1,.debus,1⟩],none) : List (BN × Prim) × List (Wire BN) × Option Ovf) (bncActualStep ls L)
      _) = _
    rw [bnc_forIn ls L (List.range ls.length) (by simp)]
    obtain ⟨o,ho⟩ := bnc_fold ls L (List.range ls.length) [(.din,.inport 1),(.misci,.inport 2),(.debus,bncGeneratedDebus ls)] [⟨.din,1,.debus,1⟩] none
    rw [ho, ← busNegateDrawing_clean ls L true (by rw [bncComplex_length]; omega)]
    simp [Bind.bind,Except.bind,pure,Except.pure,busNegateDrawing,bncGeneratedDebus,bnc_debus_eq,
      List.append_assoc]
    all_goals rfl



private theorem bncComplex_nonempty (lanes : List BusNegateLane) (hn : 0 < lanes.length) :
    0 < (busNegateComplexLanes lanes).length := by
  rw [bncComplex_length]; omega

/-- Actual complex generator equals the real generator on paired lanes. -/
theorem busNegateComplex_eq_explicit (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid) :
    busNegate (busNegateComplexParams lanes L m) =
      busNegate (busNegateParams (busNegateComplexLanes lanes) L m) := by
  rw [busNegateComplex_generate lanes L m hn hv,
    busNegate_eq _ L m (bncComplex_nonempty lanes hn) (bncComplex_valid lanes hv)]

/-- Actual complex-mode data output with paired real/imaginary fields. -/
theorem busNegateComplex_eval (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths (busNegateComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BN)
    (hg : busNegate (busNegateComplexParams lanes L m) = .ok nl) (t : ℕ) :
    nl.eval inp f t .dout 1 = some (busNegateOutput (busNegateComplexLanes lanes) L x t) := by
  apply busNegate_eval (busNegateComplexLanes lanes) L m (bncComplex_nonempty lanes hn)
    (bncComplex_valid lanes hv) inp ty x hw hx f hf nl ?_ t
  rw [← busNegateComplex_eq_explicit lanes L m hn hv]
  exact hg

/-- Successful complex generation and its all-cycle data contract. -/
theorem busNegateComplex_correct (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths (busNegateComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busNegate (busNegateComplexParams lanes L m) = .ok nl ∧ ∀ t,
      nl.eval inp f t .dout 1 = some (busNegateOutput (busNegateComplexLanes lanes) L x t) := by
  refine ⟨busNegateDrawing (busNegateComplexLanes lanes) L m,
    busNegateComplex_generate lanes L m hn hv,?_⟩
  exact busNegateComplex_eval lanes L m hn hv inp ty x hw hx f hf _
    (busNegateComplex_generate lanes L m hn hv)

/-- Each physical output field is its own delayed encoded negation. -/
theorem busNegateComplex_eval_field (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths (busNegateComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BN)
    (hg : busNegate (busNegateComplexParams lanes L m) = .ok nl)
    (t i : ℕ) (hi : i < (busNegateComplexLanes lanes).length) :
    (nl.eval inp f t .dout 1).map
      (fun v => field (busNegateWidths (busNegateComplexLanes lanes)) v.bits i) =
      some (delayed L 0 (fun s => busNegateLaneBits (busNegateComplexLanes lanes) i (x s)) t) := by
  apply busNegate_eval_field (busNegateComplexLanes lanes) L m (bncComplex_nonempty lanes hn)
    (bncComplex_valid lanes hv) inp ty x hw hx f hf nl ?_ t i hi
  rw [← busNegateComplex_eq_explicit lanes L m hn hv]
  exact hg

/-- Decoding a physical output field after latency gives its signed fitted negation. -/
theorem busNegateComplex_eval_field_decoded_after (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths (busNegateComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BN)
    (hg : busNegate (busNegateComplexParams lanes L m) = .ok nl)
    (t i : ℕ) (hi : i < (busNegateComplexLanes lanes).length) (ht : L ≤ t) :
    (nl.eval inp f t .dout 1).map (fun v => ofBits true ((busNegateComplexLanes lanes)[i]'hi).width
      (field (busNegateWidths (busNegateComplexLanes lanes)) v.bits i)) =
      some (fit ((busNegateComplexLanes lanes)[i]'hi).overflow true
        ((busNegateComplexLanes lanes)[i]'hi).width
        (-ofBits true ((busNegateComplexLanes lanes)[i]'hi).width
          (field (busNegateWidths (busNegateComplexLanes lanes)) (x (t-L)) i))) := by
  apply busNegate_eval_field_decoded_after (busNegateComplexLanes lanes) L m
    (bncComplex_nonempty lanes hn) (bncComplex_valid lanes hv) inp ty x hw hx f hf nl ?_ t i hi ht
  rw [← busNegateComplex_eq_explicit lanes L m hn hv]
  exact hg

/-- Every generated output bit is zero during startup. -/
theorem busNegateComplex_eval_startup (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths (busNegateComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BN)
    (hg : busNegate (busNegateComplexParams lanes L m) = .ok nl) (t : ℕ) (ht : t < L) :
    nl.eval inp f t .dout 1 = some ⟨{w := (busNegateWidths (busNegateComplexLanes lanes)).sum},0⟩ := by
  apply busNegate_eval_startup (busNegateComplexLanes lanes) L m (bncComplex_nonempty lanes hn)
    (bncComplex_valid lanes hv) inp ty x hw hx f hf nl ?_ t ht
  rw [← busNegateComplex_eq_explicit lanes L m hn hv]
  exact hg

/-- The enabled miscellaneous channel is independently delayed in complex mode. -/
theorem busNegateComplex_eval_misc (lanes : List BusNegateLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 2 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f) (nl : Netlist BN)
    (hg : busNegate (busNegateComplexParams lanes L true) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  apply busNegate_eval_misc (busNegateComplexLanes lanes) L (bncComplex_nonempty lanes hn)
    (bncComplex_valid lanes hv) inp ty x hx f hf nl ?_ t
  rw [← busNegateComplex_eq_explicit lanes L true hn hv]
  exact hg

end Casper.Blocks
