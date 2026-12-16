/- Parameter normalization and exact generator correspondence for bus_mult. -/
import CasperLean.Blocks.BusMultStructure
import CasperLean.Blocks.BusParamLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private theorem bm_cdiv_two (n : ℕ) (hn : 0 < n) : cdiv n (n*2) = 1 := by
  unfold cdiv
  apply Nat.div_eq_of_lt_le (k := 1) <;> omega

private theorem bm_cdiv_self (n : ℕ) (hn : 0 < n) : cdiv n n = 1 := by
  unfold cdiv
  apply Nat.div_eq_of_lt_le (k := 1) <;> omega

private theorem bm_allZero (lanes : List BusMultLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) :
    allZeroOr (lanes.map fun l => (l.a.width : ℤ)) (lanes.map fun l => (l.b.width : ℤ)) = .ok false := by
  have hi : 0 < lanes.length := hn
  have ha : 0 < (lanes[0]'hi).a.width := (hv lanes[0] (List.getElem_mem hi)).1.1
  have hb : 0 < (lanes[0]'hi).b.width := (hv lanes[0] (List.getElem_mem hi)).2.1.1
  simp only [allZeroOr,List.length_map,ne_eq,not_true_eq_false,false_and,↓reduceIte,max_self,
    pure,Except.pure]
  apply congrArg Except.ok
  apply List.all_eq_false.mpr
  refine ⟨0,List.mem_range.mpr hn,?_⟩
  simp [List.getElem?_eq_getElem hi, Nat.ne_of_gt ha, Nat.ne_of_gt hb]


private abbrev BMSState := List (BMu × Prim) × List (Wire BMu) × Option Arith × Option Quant × Option Ovf

private def bmActualStep (lanes : List BusMultLane) (L i : ℕ) (I : BusMultImpl) (s : BMSState) :
    Except String (ForInStep BMSState) := do
  let mut blocks := s.1
  let mut wires := s.2.1
  let mut arith := s.2.2.1
  let mut quant := s.2.2.2.1
  let mut oflow := s.2.2.2.2
  match (lanes.map (·.typeCode)).getD i 0 with
  | 0 => arith := some .unsigned | 1 => arith := some .signed
  | _ => throw "bus_mult_init: unknown arithmetic type"
  match (lanes.map (fun l => l.quant.code)).getD i 0 with
  | 0 => quant := some .truncate | 1 => quant := some .roundInf | 2 => quant := some .roundEven
  | _ => pure ()
  match (lanes.map (·.overflowCode)).getD i 0 with
  | 0 => oflow := some .wrap | 1 => oflow := some .saturate
  | 2 => throw "Flag as error: not modelled" | _ => pure ()
  let some a := arith | throw "Unrecognized function or variable 'arith_type'"
  let some q := quant | throw "Unrecognized function or variable 'quant'"
  let some o := oflow | throw "Unrecognized function or variable 'of'"
  let ai := ((List.range lanes.length).map (· + 1)).getD i 1
  let bi := ((List.range lanes.length).map (· + 1)).getD i 1
  if q = .roundEven then
    throw "Invalid setting in Xilinx Multiplier Block block (mask) for parameter 'quantization'"
  blocks := blocks ++ [(.mult (i+1), .multUser a
    (((lanes.map fun l => (l.outputWidth : ℤ)).getD i 0).toNat)
    ((lanes.map (·.outputBp)).getD i 0) q o L I.usesBehavioral I.usesEmbedded)]
  wires := wires ++ [⟨.aDebus,ai,.mult (i+1),1⟩,⟨.bDebus,bi,.mult (i+1),2⟩]
  return .yield (blocks,wires,arith,quant,oflow)

private def bmDrawStep (lanes : List BusMultLane) (L i : ℕ) (I : BusMultImpl) (s : BMSState) : BMSState :=
  let l := busMultAt lanes i
  (s.1 ++ [(.mult (i+1),l.primitive L I)],
    s.2.1 ++ [⟨.aDebus,i+1,.mult (i+1),1⟩,⟨.bDebus,i+1,.mult (i+1),2⟩],
    some l.arith, some l.quant.mode, some l.overflow)

private theorem bm_step_eq (lanes : List BusMultLane) (L i : ℕ) (I : BusMultImpl) (hi : i < lanes.length)
    (s : BMSState) : bmActualStep lanes L i I s = .ok (.yield (bmDrawStep lanes L i I s)) := by
  have hr : i < (List.range lanes.length).length := by simpa using hi
  cases ht : (lanes[i]'hi).outputSigned <;>
    cases hq : (lanes[i]'hi).quant <;> cases ho : (lanes[i]'hi).overflow <;>
    simp [bmActualStep,bmDrawStep,busMultAt,busMultDefault,BusMultLane.typeCode,
      BusMultLane.overflowCode,BusMultLane.arith,BusMultLane.primitive,
      BusMultQuant.code,BusMultQuant.mode,List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hr,ht,hq,ho] <;> rfl

private theorem bm_forIn (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (xs : List ℕ) (hxs : ∀ i ∈ xs, i < lanes.length) (s : BMSState) :
    forIn xs s (fun i s => bmActualStep lanes L i I s) =
      .ok (xs.foldl (fun s i => bmDrawStep lanes L i I s) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons, bm_step_eq lanes L i I (hxs i (by simp)) s]
    simpa [List.foldl_cons,Bind.bind,Except.bind,pure,Except.pure] using
      ih (fun j hj => hxs j (by simp [hj])) (bmDrawStep lanes L i I s)

private theorem bm_fold (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) (xs : List ℕ)
    (blocks : List (BMu × Prim)) (wires : List (Wire BMu))
    (a : Option Arith) (q : Option Quant) (o : Option Ovf) :
    ∃ a' q' o', xs.foldl (fun s i => bmDrawStep lanes L i I s) (blocks,wires,a,q,o) =
      (blocks ++ xs.map (fun i => (.mult (i+1),(busMultAt lanes i).primitive L I)),
       wires ++ xs.flatMap (fun i => [⟨.aDebus,i+1,.mult (i+1),1⟩,
                                     ⟨.bDebus,i+1,.mult (i+1),2⟩]), a',q',o') := by
  induction xs generalizing blocks wires a q o with
  | nil => exact ⟨a,q,o,by simp⟩
  | cons i xs ih =>
    let l := busMultAt lanes i
    obtain ⟨a',q',o',ho⟩ := ih
      (blocks ++ [(.mult (i+1),l.primitive L I)])
      (wires ++ [⟨.aDebus,i+1,.mult (i+1),1⟩,⟨.bDebus,i+1,.mult (i+1),2⟩])
      (some l.arith) (some l.quant.mode) (some l.overflow)
    refine ⟨a',q',o', ?_⟩
    simpa [bmDrawStep,l,List.append_assoc] using ho

private def bmASplit (lanes : List BusMultLane) : Prim :=
  debusPrim (lanes.map (fun l => (l.a.width : ℤ))) (lanes.map (·.a.bp))
    (lanes.map (fun l => if l.a.signed then 1 else 0)) mat2str
private def bmBSplit (lanes : List BusMultLane) : Prim :=
  debusPrim (lanes.map (fun l => (l.b.width : ℤ))) (lanes.map (·.b.bp))
    (lanes.map (fun l => if l.b.signed then 1 else 0)) mat2str
private theorem bmASplit_eq (lanes : List BusMultLane) :
    bmASplit lanes = busMultSplit (busMultInputsA lanes) := by
  simp [bmASplit,busMultSplit,busMultInputsA,List.map_map,Function.comp_def]
private theorem bmBSplit_eq (lanes : List BusMultLane) :
    bmBSplit lanes = busMultSplit (busMultInputsB lanes) := by
  simp [bmBSplit,busMultSplit,busMultInputsB,List.map_map,Function.comp_def]



set_option maxHeartbeats 1800000 in
theorem busMult_generate (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid) :
    busMult (busMultParams lanes L m I) = .ok (busMultDrawing lanes L m I) := by
  have hz := bm_allZero lanes hn hv
  have hr (f : BusMultLane → ℤ) : repTo (lanes.map f) lanes.length = .ok (lanes.map f) :=
    repTo_of_length _ _ hn (by simp)
  have hfan : ¬ ((2 : ℤ) < 1) := by omega
  have htwo : (2 : ℤ).toNat = 2 := rfl
  have hzero : (0 : ℤ).toNat = 0 := rfl
  cases I <;> cases m <;>
    simp (maxSteps := 1000000) only [busMult,busMultParams,Bool.false_eq_true,↓reduceIte,hz,List.length_map,
      Bind.bind,Except.bind,pure,Except.pure,false_and,and_false,ne_eq,not_true_eq_false,
      hfan,htwo,hzero,decide_false,BusMultImpl.code,
      compCount_three,compCount_five,max_self,hr,Nat.mul_one,
      bm_cdiv_two _ hn,bm_cdiv_self _ hn,List.replicate_one,List.flatten_cons,
      List.flatten_nil,List.append_nil]
  case behavioral.false =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMSState)
        (fun i s => bmActualStep lanes L i .behavioral s)
      _) = _
    rw [bm_forIn lanes L .behavioral (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bm_fold lanes L .behavioral (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultDrawing_clean lanes L false .behavioral]
    simp [Bind.bind,Except.bind,busMultDrawing,bmASplit_eq,bmBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case behavioral.true =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMSState)
        (fun i s => bmActualStep lanes L i .behavioral s)
      _) = _
    rw [bm_forIn lanes L .behavioral (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bm_fold lanes L .behavioral (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultDrawing_clean lanes L true .behavioral]
    simp [Bind.bind,Except.bind,busMultDrawing,bmASplit_eq,bmBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case embedded.false =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMSState)
        (fun i s => bmActualStep lanes L i .embedded s)
      _) = _
    rw [bm_forIn lanes L .embedded (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bm_fold lanes L .embedded (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultDrawing_clean lanes L false .embedded]
    simp [Bind.bind,Except.bind,busMultDrawing,bmASplit_eq,bmBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case embedded.true =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMSState)
        (fun i s => bmActualStep lanes L i .embedded s)
      _) = _
    rw [bm_forIn lanes L .embedded (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bm_fold lanes L .embedded (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultDrawing_clean lanes L true .embedded]
    simp [Bind.bind,Except.bind,busMultDrawing,bmASplit_eq,bmBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case standard.false =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMSState)
        (fun i s => bmActualStep lanes L i .standard s)
      _) = _
    rw [bm_forIn lanes L .standard (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bm_fold lanes L .standard (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultDrawing_clean lanes L false .standard]
    simp [Bind.bind,Except.bind,busMultDrawing,bmASplit_eq,bmBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case standard.true =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMSState)
        (fun i s => bmActualStep lanes L i .standard s)
      _) = _
    rw [bm_forIn lanes L .standard (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bm_fold lanes L .standard (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmASplit lanes),(.bDebus,bmBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultDrawing_clean lanes L true .standard]
    simp [Bind.bind,Except.bind,busMultDrawing,bmASplit_eq,bmBSplit_eq,
      List.append_assoc]
    all_goals rfl


end Casper.Blocks
