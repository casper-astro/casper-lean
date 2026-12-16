/- Exact parameter normalization for the generated both-complex bus_mult branch. -/
import CasperLean.Blocks.BusMultComplexStructure
import CasperLean.Blocks.BusParamLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private theorem bmc_cdiv_four (n : ℕ) (hn : 0 < n) : cdiv n (n*4) = 1 := by
  unfold cdiv
  apply Nat.div_eq_of_lt_le (k := 1) <;> omega

private theorem bmc_cdiv_self (n : ℕ) (hn : 0 < n) : cdiv n n = 1 := by
  unfold cdiv
  apply Nat.div_eq_of_lt_le (k := 1) <;> omega

private theorem bmc_allZero (lanes : List BusMultComplexLane) (hn : 0 < lanes.length)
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

private abbrev BMCState := List (BMu × Prim) × List (Wire BMu) × Option Arith × Option Quant × Option Ovf

private def bmcActualStep (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (i : ℕ) (I : BusMultImpl) (s : BMCState) : Except String (ForInStep BMCState) := do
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
  let some _a := arith | throw "Unrecognized function or variable 'arith_type'"
  let some q := quant | throw "Unrecognized function or variable 'quant'"
  let some o := oflow | throw "Unrecognized function or variable 'of'"
  let ai := ((List.range lanes.length).map (· + 1)).getD i 1
  let bi := ((List.range lanes.length).map (· + 1)).getD i 1
  let nbOut := (lanes.map fun l => (l.outputWidth : ℤ)).getD i 0
  let bpOut := (lanes.map (·.outputBp)).getD i 0
  let cp : CmultP := {
    nBitsA := (lanes.map fun l => (l.a.width : ℤ)).getD (ai-1) 0
    binPtA := (lanes.map (·.a.bp)).getD (ai-1) 0
    nBitsB := (lanes.map fun l => (l.b.width : ℤ)).getD (bi-1) 0
    binPtB := (lanes.map (·.b.bp)).getD (bi-1) 0
    nBitsAb := nbOut, binPtAb := bpOut, quantization := q, overflow := o,
    multLatency := L.mult, addLatency := L.add, convLatency := L.conv,
    inLatency := 0, conjugated := false, multiplierImplementation := I.code }
  blocks := blocks ++ [(.mult (i+1), .lib "casper_library_multipliers/cmult"
    [("n_bits_a", toString cp.nBitsA), ("bin_pt_a", toString cp.binPtA),
     ("n_bits_b", toString cp.nBitsB), ("bin_pt_b", toString cp.binPtB),
     ("n_bits_ab", toString nbOut), ("bin_pt_ab", toString bpOut),
     ("quantization", quantStr q), ("overflow", ovfStr o), ("conjugated", "off"),
     ("multiplier_implementation", I.code), ("in_latency", "0"),
     ("mult_latency", toString L.mult), ("add_latency", toString L.add),
     ("conv_latency", toString L.conv)] 2 1 (Netlist.sem 64 (cmult cp)))]
  wires := wires ++ [⟨.aDebus,ai,.mult (i+1),1⟩,⟨.bDebus,bi,.mult (i+1),2⟩]
  return .yield (blocks,wires,arith,quant,oflow)

private def bmcDrawStep (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (i : ℕ) (I : BusMultImpl) (s : BMCState) : BMCState :=
  let l := busMultComplexAt lanes i
  (s.1 ++ [(.mult (i+1),l.primitive L I)],
    s.2.1 ++ [⟨.aDebus,i+1,.mult (i+1),1⟩,⟨.bDebus,i+1,.mult (i+1),2⟩],
    some l.arith, some l.quant.mode, some l.overflow)

private theorem bmc_step_eq (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (i : ℕ) (I : BusMultImpl) (hi : i < lanes.length) (s : BMCState) :
    bmcActualStep lanes L i I s = .ok (.yield (bmcDrawStep lanes L i I s)) := by
  have hr : i < (List.range lanes.length).length := by simpa using hi
  cases ht : (lanes[i]'hi).outputSigned <;>
    cases hq : (lanes[i]'hi).quant <;> cases ho : (lanes[i]'hi).overflow <;>
    simp [bmcActualStep,bmcDrawStep,busMultComplexAt,busMultComplexDefault,
      BusMultComplexLane.typeCode,BusMultComplexLane.overflowCode,BusMultComplexLane.arith,
      BusMultComplexLane.primitive,BusMultComplexLane.cmultParams,
      BusMultComplexQuant.code,BusMultComplexQuant.mode,List.getElem?_map,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hr,ht,hq,ho] <;> rfl

private theorem bmc_forIn (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (xs : List ℕ) (hxs : ∀ i ∈ xs, i < lanes.length) (s : BMCState) :
    forIn xs s (fun i s => bmcActualStep lanes L i I s) =
      .ok (xs.foldl (fun s i => bmcDrawStep lanes L i I s) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons, bmc_step_eq lanes L i I (hxs i (by simp)) s]
    simpa [List.foldl_cons,Bind.bind,Except.bind,pure,Except.pure] using
      ih (fun j hj => hxs j (by simp [hj])) (bmcDrawStep lanes L i I s)

private theorem bmc_fold (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (xs : List ℕ) (blocks : List (BMu × Prim)) (wires : List (Wire BMu))
    (a : Option Arith) (q : Option Quant) (o : Option Ovf) :
    ∃ a' q' o', xs.foldl (fun s i => bmcDrawStep lanes L i I s) (blocks,wires,a,q,o) =
      (blocks ++ xs.map (fun i => (.mult (i+1),(busMultComplexAt lanes i).primitive L I)),
       wires ++ xs.flatMap (fun i => [⟨.aDebus,i+1,.mult (i+1),1⟩,
                                     ⟨.bDebus,i+1,.mult (i+1),2⟩]), a',q',o') := by
  induction xs generalizing blocks wires a q o with
  | nil => exact ⟨a,q,o,by simp⟩
  | cons i xs ih =>
    let l := busMultComplexAt lanes i
    obtain ⟨a',q',o',ho⟩ := ih
      (blocks ++ [(.mult (i+1),l.primitive L I)])
      (wires ++ [⟨.aDebus,i+1,.mult (i+1),1⟩,⟨.bDebus,i+1,.mult (i+1),2⟩])
      (some l.arith) (some l.quant.mode) (some l.overflow)
    refine ⟨a',q',o', ?_⟩
    simpa [bmcDrawStep,l,List.append_assoc] using ho

private def bmcASplit (lanes : List BusMultComplexLane) : Prim :=
  debusPrim ((lanes.map (fun l => (l.a.width : ℤ))).map (2 * ·))
    ((lanes.map (·.a.bp)).map (0 * ·))
    ((lanes.map (fun l => if l.a.signed then 1 else 0)).map (0 * ·)) mat2str
private def bmcBSplit (lanes : List BusMultComplexLane) : Prim :=
  debusPrim ((lanes.map (fun l => (l.b.width : ℤ))).map (2 * ·))
    ((lanes.map (·.b.bp)).map (0 * ·))
    ((lanes.map (fun l => if l.b.signed then 1 else 0)).map (0 * ·)) mat2str
private theorem bmcASplit_eq (lanes : List BusMultComplexLane) :
    bmcASplit lanes = busMultSplit (busMultComplexInputsA lanes) := by
  simp [bmcASplit,busMultSplit,busMultComplexInputsA,List.map_map,Function.comp_def]
private theorem bmcBSplit_eq (lanes : List BusMultComplexLane) :
    bmcBSplit lanes = busMultSplit (busMultComplexInputsB lanes) := by
  simp [bmcBSplit,busMultSplit,busMultComplexInputsB,List.map_map,Function.comp_def]

set_option maxHeartbeats 1800000 in
theorem busMultComplex_generate (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid) :
    busMult (busMultComplexParams lanes L m I) = .ok (busMultComplexDrawing lanes L m I) := by
  have hz := bmc_allZero lanes hn hv
  have hr (f : BusMultComplexLane → ℤ) : repTo (lanes.map f) lanes.length = .ok (lanes.map f) :=
    repTo_of_length _ _ hn (by simp)
  have hfan : ¬ ((2 : ℤ) < 1) := by omega
  have hfan4 : max 1 (((2 : ℤ)*2/2*2).toNat) = 4 := by decide
  have hlat0 : (max 0 ((0 : ℤ)-1)).toNat = 0 := by decide
  have hneg : ¬ ((0 : ℤ)-1 ≥ 0) := by decide
  cases I <;> cases m <;>
    simp (maxSteps := 1000000) only [busMult,busMultComplexParams,Bool.false_eq_true,↓reduceIte,hz,List.length_map,
      Bind.bind,Except.bind,pure,Except.pure,and_false,and_true,ne_eq,not_true_eq_false,
      hfan,hfan4,hlat0,hneg,decide_false,BusMultImpl.code,
      compCount_three,compCount_five,max_self,hr,Nat.mul_one,
      bmc_cdiv_four _ hn,bmc_cdiv_self _ hn,List.replicate_one,List.flatten_cons,
      List.flatten_nil,List.append_nil]
  case behavioral.false =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMCState)
        (fun i s => bmcActualStep lanes L i .behavioral s)
      _) = _
    rw [bmc_forIn lanes L .behavioral (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bmc_fold lanes L .behavioral (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultComplexDrawing_clean lanes L false .behavioral]
    simp [Bind.bind,Except.bind,busMultComplexDrawing,bmcASplit_eq,bmcBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case behavioral.true =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMCState)
        (fun i s => bmcActualStep lanes L i .behavioral s)
      _) = _
    rw [bmc_forIn lanes L .behavioral (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bmc_fold lanes L .behavioral (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultComplexDrawing_clean lanes L true .behavioral]
    simp [Bind.bind,Except.bind,busMultComplexDrawing,bmcASplit_eq,bmcBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case embedded.false =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMCState)
        (fun i s => bmcActualStep lanes L i .embedded s)
      _) = _
    rw [bmc_forIn lanes L .embedded (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bmc_fold lanes L .embedded (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultComplexDrawing_clean lanes L false .embedded]
    simp [Bind.bind,Except.bind,busMultComplexDrawing,bmcASplit_eq,bmcBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case embedded.true =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMCState)
        (fun i s => bmcActualStep lanes L i .embedded s)
      _) = _
    rw [bmc_forIn lanes L .embedded (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bmc_fold lanes L .embedded (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultComplexDrawing_clean lanes L true .embedded]
    simp [Bind.bind,Except.bind,busMultComplexDrawing,bmcASplit_eq,bmcBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case standard.false =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMCState)
        (fun i s => bmcActualStep lanes L i .standard s)
      _) = _
    rw [bmc_forIn lanes L .standard (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bmc_fold lanes L .standard (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultComplexDrawing_clean lanes L false .standard]
    simp [Bind.bind,Except.bind,busMultComplexDrawing,bmcASplit_eq,bmcBSplit_eq,
      List.append_assoc]
    all_goals rfl

  case standard.true =>
    change (do
      let s ← forIn (List.range lanes.length)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)],[⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMCState)
        (fun i s => bmcActualStep lanes L i .standard s)
      _) = _
    rw [bmc_forIn lanes L .standard (List.range lanes.length) (by simp)]
    obtain ⟨a,q,o,hf⟩ := bmc_fold lanes L .standard (List.range lanes.length)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,busMultRep),(.repb,busMultRep),(.aDebus,bmcASplit lanes),(.bDebus,bmcBSplit lanes)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hf, ← busMultComplexDrawing_clean lanes L true .standard]
    simp [Bind.bind,Except.bind,busMultComplexDrawing,bmcASplit_eq,bmcBSplit_eq,
      List.append_assoc]
    all_goals rfl


end Casper.Blocks
