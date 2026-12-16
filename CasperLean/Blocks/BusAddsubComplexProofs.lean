import CasperLean.Blocks.BusAddsubProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private theorem bac_width_nonzero (lanes : List BusAddsubLane) (hv : ∀ l ∈ lanes, l.Valid) :
    (lanes.map fun l => (l.a.width : ℤ)) ≠ [0] ∧
    (lanes.map fun l => (l.b.width : ℤ)) ≠ [0] := by
  constructor <;> intro h
  · have hm : (0 : ℤ) ∈ lanes.map (fun l => (l.a.width : ℤ)) := by rw [h]; simp
    obtain ⟨l,hl,he⟩ := List.mem_map.mp hm
    have hp := (hv l hl).1.1
    omega
  · have hm : (0 : ℤ) ∈ lanes.map (fun l => (l.b.width : ℤ)) := by rw [h]; simp
    obtain ⟨l,hl,he⟩ := List.mem_map.mp hm
    have hp := (hv l hl).2.1.1
    omega

private abbrev BACSState := List (BA × Prim) × List (Wire BA) × Option Arith × Option Quant × Option Ovf × Option Bool

private def bacActualStep (lanes : List BusAddsubLane) (L i : ℕ) (s : BACSState) :
    Except String (ForInStep BACSState) := do
  let mut blocks := s.1
  let mut wires := s.2.1
  let mut arith := s.2.2.1
  let mut quant := s.2.2.2.1
  let mut oflow := s.2.2.2.2.1
  let mut sub := s.2.2.2.2.2
  let qs := lanes.map (fun l => l.quant.code)
  if i ≥ lanes.length then throw "Index exceeds the number of array elements (quantization)"
  match (lanes.map (·.typeCode)).getD i 0 with
  | 0 => arith := some .unsigned | 1 => arith := some .signed | _ => pure ()
  match qs.getD i 0 with
  | 0 => quant := some .truncate | 1 => quant := some .roundInf | _ => pure ()
  match (lanes.map (·.overflowCode)).getD i 0 with
  | 0 => oflow := some .wrap | 1 => oflow := some .saturate
  | 2 => throw "Flag as error: not modelled" | _ => pure ()
  match (lanes.map (·.opCode)).getD i 0 with
  | 0 => sub := some false | 1 => sub := some true | _ => pure ()
  let some a := arith | throw "Unrecognized function or variable 'arith_type'"
  let some q := quant | throw "Unrecognized function or variable 'quant'"
  let some o := oflow | throw "Unrecognized function or variable 'of'"
  let some sb := sub | throw "Unrecognized function or variable 'm'"
  blocks := blocks ++ [(.addsub (i+1), .addSub sb a
    (((lanes.map fun l => (l.outputWidth : ℤ)).getD i 0).toNat)
    ((lanes.map (·.outputBp)).getD i 0) q o L)]
  wires := wires ++ [⟨.aDebus,i % lanes.length+1,.addsub (i+1),1⟩,
    ⟨.bDebus,i % lanes.length+1,.addsub (i+1),2⟩]
  return .yield (blocks,wires,arith,quant,oflow,sub)

private def bacDrawStep (lanes : List BusAddsubLane) (L i : ℕ) (s : BACSState) : BACSState :=
  let l := busAddsubAt lanes i
  (s.1 ++ [(.addsub (i+1),l.primitive L)],
    s.2.1 ++ [⟨.aDebus,i+1,.addsub (i+1),1⟩,⟨.bDebus,i+1,.addsub (i+1),2⟩],
    some l.arith, some l.quant.mode, some l.overflow, some l.subtract)

private theorem bac_step_eq (lanes : List BusAddsubLane) (L i : ℕ) (hi : i < lanes.length)
    (s : BACSState) : bacActualStep lanes L i s = .ok (.yield (bacDrawStep lanes L i s)) := by
  cases hs : (lanes[i]'hi).subtract <;> cases ht : (lanes[i]'hi).outputSigned <;>
    cases hq : (lanes[i]'hi).quant <;> cases ho : (lanes[i]'hi).overflow <;>
    simp [bacActualStep,bacDrawStep,busAddsubAt,busAddsubDefault,BusAddsubLane.typeCode,
      BusAddsubLane.opCode,BusAddsubLane.overflowCode,BusAddsubLane.arith,BusAddsubLane.primitive,
      BusAddsubQuant.code,BusAddsubQuant.mode,List.getElem?_map,List.getElem?_eq_getElem hi,
      Nat.mod_eq_of_lt hi,not_le_of_gt hi,hs,ht,hq,ho] <;> rfl

private theorem bac_forIn (lanes : List BusAddsubLane) (L : ℕ)
    (xs : List ℕ) (hxs : ∀ i ∈ xs, i < lanes.length) (s : BACSState) :
    forIn xs s (bacActualStep lanes L) = .ok (xs.foldl (fun s i => bacDrawStep lanes L i s) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons, bac_step_eq lanes L i (hxs i (by simp)) s]
    simpa [List.foldl_cons,Bind.bind,Except.bind,pure,Except.pure] using
      ih (fun j hj => hxs j (by simp [hj])) (bacDrawStep lanes L i s)

private theorem bac_fold (lanes : List BusAddsubLane) (L : ℕ) (xs : List ℕ)
    (blocks : List (BA × Prim)) (wires : List (Wire BA))
    (a : Option Arith) (q : Option Quant) (o : Option Ovf) (sb : Option Bool) :
    ∃ a' q' o' sb', xs.foldl (fun s i => bacDrawStep lanes L i s) (blocks,wires,a,q,o,sb) =
      (blocks ++ xs.map (fun i => (.addsub (i+1),(busAddsubAt lanes i).primitive L)),
       wires ++ xs.flatMap (fun i => [⟨.aDebus,i+1,.addsub (i+1),1⟩,
                                     ⟨.bDebus,i+1,.addsub (i+1),2⟩]), a',q',o',sb') := by
  induction xs generalizing blocks wires a q o sb with
  | nil => exact ⟨a,q,o,sb, by simp⟩
  | cons i xs ih =>
    let l := busAddsubAt lanes i
    obtain ⟨a',q',o',sb',ho⟩ := ih
      (blocks ++ [(.addsub (i+1),l.primitive L)])
      (wires ++ [⟨.aDebus,i+1,.addsub (i+1),1⟩,⟨.bDebus,i+1,.addsub (i+1),2⟩])
      (some l.arith) (some l.quant.mode) (some l.overflow) (some l.subtract)
    refine ⟨a',q',o',sb', ?_⟩
    simpa [bacDrawStep,l,List.append_assoc] using ho


private def bacASplit (lanes : List BusAddsubLane) : Prim :=
  debusPrim (lanes.map (fun l => (l.a.width : ℤ))) (lanes.map (·.a.bp))
    (lanes.map (fun l => if l.a.signed then 1 else 0)) bracketNum
private def bacBSplit (lanes : List BusAddsubLane) : Prim :=
  debusPrim (lanes.map (fun l => (l.b.width : ℤ))) (lanes.map (·.b.bp))
    (lanes.map (fun l => if l.b.signed then 1 else 0)) bracketNum
private theorem bacASplit_eq (lanes : List BusAddsubLane) :
    bacASplit lanes = busAddsubSplit (busAddsubInputsA lanes) := by
  simp [bacASplit,busAddsubSplit,busAddsubInputsA,List.map_map,Function.comp_def]
private theorem bacBSplit_eq (lanes : List BusAddsubLane) :
    bacBSplit lanes = busAddsubSplit (busAddsubInputsB lanes) := by
  simp [bacBSplit,busAddsubSplit,busAddsubInputsB,List.map_map,Function.comp_def]

/-- Full-length explicit vectors with complex real/imaginary duplication enabled. -/
def busAddsubComplexParams (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) : BusAddsubP :=
  {(busAddsubParams lanes L m) with cmplx := true}

/-- Complex expansion repeats every lane for its real and imaginary parts. -/
def busAddsubComplexLanes (lanes : List BusAddsubLane) : List BusAddsubLane :=
  lanes.flatMap (fun l => [l,l])

private theorem baComplex_map (lanes : List BusAddsubLane) (f : BusAddsubLane → ℤ) :
    (busAddsubComplexLanes lanes).map f = dup (lanes.map f) := by
  simp [busAddsubComplexLanes,dup,List.map_flatMap,List.flatMap_map]

private theorem baComplex_length (lanes : List BusAddsubLane) :
    (busAddsubComplexLanes lanes).length = 2*lanes.length := by
  simp [busAddsubComplexLanes,List.length_flatMap,Nat.mul_comm]

private theorem baComplex_valid (lanes : List BusAddsubLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ l ∈ busAddsubComplexLanes lanes, l.Valid := by
  intro l hl
  simp [busAddsubComplexLanes] at hl
  exact hv l hl

set_option maxHeartbeats 2000000 in
/-- Complex generation produces the same drawing as the real paired-lane vector. -/
theorem busAddsubComplex_generate (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid) :
    busAddsub (busAddsubComplexParams lanes L m) =
      .ok (busAddsubDrawing (busAddsubComplexLanes lanes) L m) := by
  have hnz := bac_width_nonzero lanes hv
  have he : ([lanes.length,lanes.length,lanes.length,lanes.length,lanes.length,lanes.length,
    lanes.length,lanes.length,lanes.length,lanes.length,lanes.length,lanes.length] : List ℕ).eraseDups =
      [lanes.length] := by simp [List.eraseDups_cons]
  have hr (f : BusAddsubLane → ℤ) : repTo (lanes.map f) lanes.length = .ok (lanes.map f) :=
    repTo_of_length _ _ hn (by simp)
  have h12 : ¬ ((1 : ℕ) > 2) := by decide
  have hne12 : ¬ ((1 : ℕ) = 2) := by decide
  cases m <;>
    simp (maxSteps := 1000000) only [busAddsub, busAddsubComplexParams, busAddsubParams, Bool.false_eq_true, ↓reduceIte,
      Bind.bind,Except.bind,pure,Except.pure,
      hnz.1, hnz.2, List.length_map, or_false, List.cons_append,
      List.nil_append, he, List.mergeSort_singleton, List.length_singleton, h12, hne12,
      false_and, Nat.lt_irrefl, List.foldl_cons, List.foldl_nil, Nat.zero_max, max_self,
      Nat.mod_self, Nat.div_self hn, Nat.ne_of_gt hn, ne_eq, not_true_eq_false,
      List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil, hr,
      ← baComplex_map, ← baComplex_length]
  case false =>
    let ls := busAddsubComplexLanes lanes
    change (do
      let s ← forIn (List.range ls.length)
        (([(.a,.inport 1),(.b,.inport 2),(.aDebus,bacASplit ls),(.bDebus,bacBSplit ls)],[⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩],none,none,none,none) : BACSState)
        (bacActualStep ls L)
      _) = _
    rw [bac_forIn ls L (List.range ls.length) (by simp)]
    obtain ⟨a,q,o,s,hf⟩ := bac_fold ls L (List.range ls.length)
      [(.a,.inport 1),(.b,.inport 2),(.aDebus,bacASplit ls),(.bDebus,bacBSplit ls)] [⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩] none none none none
    rw [hf, ← busAddsubDrawing_clean ls L false]
    simp [Bind.bind,Except.bind,busAddsubDrawing,bacASplit_eq,bacBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case true =>
    let ls := busAddsubComplexLanes lanes
    change (do
      let s ← forIn (List.range ls.length)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.aDebus,bacASplit ls),(.bDebus,bacBSplit ls)],[⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩],none,none,none,none) : BACSState)
        (bacActualStep ls L)
      _) = _
    rw [bac_forIn ls L (List.range ls.length) (by simp)]
    obtain ⟨a,q,o,s,hf⟩ := bac_fold ls L (List.range ls.length)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.aDebus,bacASplit ls),(.bDebus,bacBSplit ls)] [⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩] none none none none
    rw [hf, ← busAddsubDrawing_clean ls L true]
    simp [Bind.bind,Except.bind,busAddsubDrawing,bacASplit_eq,bacBSplit_eq,
      List.append_assoc]
    all_goals rfl




private theorem baComplex_nonempty (lanes : List BusAddsubLane) (hn : 0 < lanes.length) :
    0 < (busAddsubComplexLanes lanes).length := by
  rw [baComplex_length]; omega

/-- Complex parameters generate the same actual netlist as the real vector of paired lanes. -/
theorem busAddsubComplex_eq_explicit (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid) :
    busAddsub (busAddsubComplexParams lanes L m) =
      busAddsub (busAddsubParams (busAddsubComplexLanes lanes) L m) := by
  rw [busAddsubComplex_generate lanes L m hn hv,
    busAddsub_generate _ L m (baComplex_nonempty lanes hn) (baComplex_valid lanes hv)]

/-- Actual complex-mode generated data result with paired real/imaginary lanes. -/
theorem busAddsubComplex_eval (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA (busAddsubComplexLanes lanes)).sum)
    (hwB : tyB.w = (busAddsubWidthsB (busAddsubComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BA)
    (hg : busAddsub (busAddsubComplexParams lanes L m) = .ok nl) (t : ℕ) :
    nl.eval inp f t .dout 1 = some (busAddsubOutput (busAddsubComplexLanes lanes) L x y t) := by
  apply busAddsub_eval (busAddsubComplexLanes lanes) L m (baComplex_nonempty lanes hn)
    (baComplex_valid lanes hv) inp tyA tyB x y hwA hwB hx hy f hf nl ?_ t
  rw [← busAddsubComplex_eq_explicit lanes L m hn hv]
  exact hg

/-- Existence and all-cycle data correctness for the actual complex generator. -/
theorem busAddsubComplex_correct (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA (busAddsubComplexLanes lanes)).sum)
    (hwB : tyB.w = (busAddsubWidthsB (busAddsubComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busAddsub (busAddsubComplexParams lanes L m) = .ok nl ∧ ∀ t,
      nl.eval inp f t .dout 1 = some (busAddsubOutput (busAddsubComplexLanes lanes) L x y t) := by
  refine ⟨busAddsubDrawing (busAddsubComplexLanes lanes) L m,
    busAddsubComplex_generate lanes L m hn hv,?_⟩
  exact busAddsubComplex_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy f hf _
    (busAddsubComplex_generate lanes L m hn hv)

/-- Each physical output field is its own encoded registered result. -/
theorem busAddsubComplex_eval_field (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA (busAddsubComplexLanes lanes)).sum)
    (hwB : tyB.w = (busAddsubWidthsB (busAddsubComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BA)
    (hg : busAddsub (busAddsubComplexParams lanes L m) = .ok nl)
    (t i : ℕ) (hi : i < (busAddsubComplexLanes lanes).length) :
    (nl.eval inp f t .dout 1).map
      (fun v => field (busAddsubOutputWidths (busAddsubComplexLanes lanes)) v.bits i) =
      some (delayed L 0 (fun s => busAddsubLaneWord (busAddsubComplexLanes lanes) i (x s) (y s)) t) := by
  apply busAddsub_eval_field (busAddsubComplexLanes lanes) L m (baComplex_nonempty lanes hn)
    (baComplex_valid lanes hv) inp tyA tyB x y hwA hwB hx hy f hf nl ?_ t i hi
  rw [← busAddsubComplex_eq_explicit lanes L m hn hv]
  exact hg

/-- Decoding an output field after latency gives its fitted sum or difference. -/
theorem busAddsubComplex_eval_field_decoded_after (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA (busAddsubComplexLanes lanes)).sum)
    (hwB : tyB.w = (busAddsubWidthsB (busAddsubComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BA)
    (hg : busAddsub (busAddsubComplexParams lanes L m) = .ok nl)
    (t i : ℕ) (hi : i < (busAddsubComplexLanes lanes).length) (ht : L ≤ t) :
    (nl.eval inp f t .dout 1).map (fun v =>
      ofBits ((busAddsubComplexLanes lanes)[i]'hi).outputSigned
        ((busAddsubComplexLanes lanes)[i]'hi).outputWidth
        (field (busAddsubOutputWidths (busAddsubComplexLanes lanes)) v.bits i)) =
      some (fit ((busAddsubComplexLanes lanes)[i]'hi).overflow
        ((busAddsubComplexLanes lanes)[i]'hi).outputSigned ((busAddsubComplexLanes lanes)[i]'hi).outputWidth
        (requant ((busAddsubComplexLanes lanes)[i]'hi).quant.mode
          (addSubExact ((busAddsubComplexLanes lanes)[i]'hi).subtract
            (busAddsubFieldA (busAddsubComplexLanes lanes) (x (t-L)) i)
            (busAddsubFieldB (busAddsubComplexLanes lanes) (y (t-L)) i))
          (max (busAddsubFieldA (busAddsubComplexLanes lanes) (x (t-L)) i).ty.bp
               (busAddsubFieldB (busAddsubComplexLanes lanes) (y (t-L)) i).ty.bp)
          ((busAddsubComplexLanes lanes)[i]'hi).outputBp)) := by
  apply busAddsub_eval_field_decoded_after (busAddsubComplexLanes lanes) L m
    (baComplex_nonempty lanes hn) (baComplex_valid lanes hv) inp tyA tyB x y hwA hwB hx hy f hf nl ?_ t i hi ht
  rw [← busAddsubComplex_eq_explicit lanes L m hn hv]
  exact hg

/-- Every generated output bit is zero during startup. -/
theorem busAddsubComplex_eval_startup (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA (busAddsubComplexLanes lanes)).sum)
    (hwB : tyB.w = (busAddsubWidthsB (busAddsubComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BA)
    (hg : busAddsub (busAddsubComplexParams lanes L m) = .ok nl) (t : ℕ) (ht : t < L) :
    nl.eval inp f t .dout 1 = some ⟨{w := (busAddsubOutputWidths (busAddsubComplexLanes lanes)).sum},0⟩ := by
  apply busAddsub_eval_startup (busAddsubComplexLanes lanes) L m (baComplex_nonempty lanes hn)
    (baComplex_valid lanes hv) inp tyA tyB x y hwA hwB hx hy f hf nl ?_ t ht
  rw [← busAddsubComplex_eq_explicit lanes L m hn hv]
  exact hg

/-- The enabled miscellaneous channel is independently delayed in complex mode. -/
theorem busAddsubComplex_eval_misc (lanes : List BusAddsubLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 3 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f) (nl : Netlist BA)
    (hg : busAddsub (busAddsubComplexParams lanes L true) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  apply busAddsub_eval_misc (busAddsubComplexLanes lanes) L (baComplex_nonempty lanes hn)
    (baComplex_valid lanes hv) inp ty x hx f hf nl ?_ t
  rw [← busAddsubComplex_eq_explicit lanes L true hn hv]
  exact hg

end Casper.Blocks
