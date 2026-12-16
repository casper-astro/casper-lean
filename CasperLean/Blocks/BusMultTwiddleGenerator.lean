/- Source-parameter normalization for the scalar-coefficient twiddle multiplier. -/
import CasperLean.Blocks.BusMultTwiddleStructure
import CasperLean.Blocks.BusParamLemmas
import CasperLean.Blocks.BusMultFanoutLemmas

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private abbrev BMTState := List (BMu × Prim) × List (Wire BMu) × Option Arith × Option Quant × Option Ovf

private def bmtActualStep (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (i : ℕ) (I : BusMultImpl) (s : BMTState) : Except String (ForInStep BMTState) := do
  let mut blocks := s.1
  let mut wires := s.2.1
  let mut arith := s.2.2.1
  let mut quant := s.2.2.2.1
  let mut oflow := s.2.2.2.2
  match (List.replicate c.n (1 : ℤ)).getD i 0 with
  | 0 => arith := some .unsigned | 1 => arith := some .signed
  | _ => throw "bus_mult_init: unknown arithmetic type"
  match (List.replicate c.n (0 : ℤ)).getD i 0 with
  | 0 => quant := some .truncate | 1 => quant := some .roundInf | 2 => quant := some .roundEven
  | _ => pure ()
  match (List.replicate c.n (0 : ℤ)).getD i 0 with
  | 0 => oflow := some .wrap | 1 => oflow := some .saturate
  | 2 => throw "Flag as error: not modelled" | _ => pure ()
  let some _a := arith | throw "Unrecognized function or variable 'arith_type'"
  let some q := quant | throw "Unrecognized function or variable 'quant'"
  let some o := oflow | throw "Unrecognized function or variable 'of'"
  let ai := c.aPort i
  let bi := ((List.range c.n).map (·+1)).getD i 1
  let nbOut := (List.replicate c.n ((c.iw : ℤ)+(c.cw : ℤ)+1)).getD i 0
  let bpOut := (List.replicate c.n (c.bp+(c.cw : ℤ)-1)).getD i 0
  let cp : CmultP := {
    nBitsA := (List.replicate c.copies (c.cw : ℤ)).getD (ai-1) 0
    binPtA := (List.replicate c.copies ((c.cw : ℤ)-1)).getD (ai-1) 0
    nBitsB := (List.replicate c.n (c.iw : ℤ)).getD (bi-1) 0
    binPtB := (List.replicate c.n c.bp).getD (bi-1) 0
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

private def bmtDrawStep (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (i : ℕ) (I : BusMultImpl) (s : BMTState) : BMTState :=
  (s.1 ++ [(.mult (i+1),c.lane.primitive L I)],
    s.2.1 ++ [⟨.aDebus,c.aPort i,.mult (i+1),1⟩,⟨.bDebus,i+1,.mult (i+1),2⟩],
    some .signed, some .truncate, some .wrap)

private theorem bmt_step_eq (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (i : ℕ) (I : BusMultImpl) (hi : i < c.n)
    (ha : 1 ≤ c.aPort i ∧ c.aPort i ≤ c.copies) (s : BMTState) :
    bmtActualStep c L i I s = .ok (.yield (bmtDrawStep c L i I s)) := by
  have hp : c.aPort i - 1 < c.copies := by omega
  have hr : i < (List.range c.n).length := by simpa using hi
  have hrep (x d : ℤ) : ((List.replicate c.n x)[i]?).getD d = x := by
    rw [List.getElem?_eq_getElem (by simpa using hi)]
    simp
  have hrepa (x d : ℤ) : ((List.replicate c.copies x)[c.aPort i-1]?).getD d = x := by
    rw [List.getElem?_eq_getElem (by simpa using hp)]
    simp
  simp [bmtActualStep,bmtDrawStep,BusMultTwiddleCfg.lane,BusMultComplexLane.primitive,
    BusMultComplexLane.cmultParams,BusMultComplexQuant.mode,List.getElem?_map,hrep,hrepa,
    List.getElem?_eq_getElem hr]
  rfl

private theorem bmt_forIn (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (xs : List ℕ) (hxs : ∀ i ∈ xs, i < c.n)
    (ha : ∀ i < c.n, 1 ≤ c.aPort i ∧ c.aPort i ≤ c.copies) (s : BMTState) :
    forIn xs s (fun i s => bmtActualStep c L i I s) =
      .ok (xs.foldl (fun s i => bmtDrawStep c L i I s) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons,bmt_step_eq c L i I (hxs i (by simp)) (ha i (hxs i (by simp))) s]
    simpa [List.foldl_cons,Bind.bind,Except.bind,pure,Except.pure] using
      ih (fun j hj => hxs j (by simp [hj])) (bmtDrawStep c L i I s)

private theorem bmt_fold (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (xs : List ℕ) (blocks : List (BMu × Prim)) (wires : List (Wire BMu))
    (a : Option Arith) (q : Option Quant) (o : Option Ovf) :
    ∃ a' q' o', xs.foldl (fun s i => bmtDrawStep c L i I s) (blocks,wires,a,q,o) =
      (blocks ++ xs.map (fun i => (.mult (i+1),c.lane.primitive L I)),
       wires ++ xs.flatMap (fun i => [⟨.aDebus,c.aPort i,.mult (i+1),1⟩,
                                     ⟨.bDebus,i+1,.mult (i+1),2⟩]), a',q',o') := by
  induction xs generalizing blocks wires a q o with
  | nil => exact ⟨a,q,o,by simp⟩
  | cons i xs ih =>
    obtain ⟨a',q',o',ho⟩ := ih
      (blocks ++ [(.mult (i+1),c.lane.primitive L I)])
      (wires ++ [⟨.aDebus,c.aPort i,.mult (i+1),1⟩,⟨.bDebus,i+1,.mult (i+1),2⟩])
      (some .signed) (some .truncate) (some .wrap)
    refine ⟨a',q',o',?_⟩
    simpa [bmtDrawStep,List.append_assoc] using ho

private theorem bmt_count_n_one_one (n : ℕ) (hn : 0 < n) (what : String) :
    compCount [n,1,1] what = .ok n := by
  by_cases h : n = 1
  · subst n; simp [compCount,List.eraseDups_cons]; rfl
  · have hgt : ¬ n ≤ 1 := by omega
    have hne : 1 ≠ n := Ne.symm h
    simp [compCount,List.eraseDups_cons,hne,hgt]
    rfl

private theorem bmt_cdiv_self (n : ℕ) (hn : 0 < n) : cdiv n n = 1 := by
  unfold cdiv
  apply Nat.div_eq_of_lt_le (k := 1) <;> omega

private theorem bmt_cdiv_many (n F : ℕ) (hn : 0 < n) (hf : 0 < F) :
    cdiv n (n*(2*F)) = 1 := by
  have hf' : 1 ≤ 2*F := by omega
  have hden : n ≤ n*(2*F) := by
    calc
      n = n*1 := by omega
      _ ≤ n*(2*F) := Nat.mul_le_mul_left n hf'
  unfold cdiv
  apply Nat.div_eq_of_lt_le (k := 1) <;> omega

private theorem bmt_allZero (c : BusMultTwiddleCfg) (hc : c.Valid) :
    allZeroOr [c.cw] (List.replicate c.n (c.iw : ℤ)) = .ok false := by
  rcases hc with ⟨hn,hwi,hcw,_,_⟩
  simp only [allZeroOr,List.length_cons,List.length_nil,List.length_replicate,
    ne_eq,not_true_eq_false,false_and,↓reduceIte,Nat.zero_add,pure,Except.pure]
  have hmax : max 1 c.n = c.n := by omega
  rw [hmax]
  simp only [and_false,ite_false]
  apply congrArg Except.ok
  apply List.all_eq_false.mpr
  refine ⟨0,List.mem_range.mpr hn,?_⟩
  have hzero (v : ℤ) : ((List.replicate c.n v)[0]?).getD 0 = v := by
    simp [hn]
  simp [List.getD,hzero,Nat.ne_of_gt hcw,Nat.ne_of_gt hwi]

private theorem bmt_fan (F : ℕ) (hf : 0 < F) :
    max 1 (((F : ℤ)*2/2*2).toNat) = 2*F := by
  have h2 : 1 ≤ 2*F := by omega
  have he : (((F : ℤ)*2).toNat) = 2*F := by omega
  simp [he, Nat.max_eq_right h2]

private theorem bmt_source_bounds (c : BusMultTwiddleCfg) (hc : c.Valid) :
    ∀ i < c.n, 1 ≤ c.aPort i ∧ c.aPort i ≤ c.copies := by
  have hf : 0 < c.fanout := hc.2.2.2.2
  have hd : 0 < c.copies := busMult_cdiv_pos c.n (2*c.fanout) hc.1 (by omega)
  intro i hi
  exact busMult_sourcePort_bounds c.n c.copies i hd hi

private theorem bmt_flatten_singletons {α : Type} (n : ℕ) (x : α) :
    (List.replicate n [x]).flatten = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

private def bmtRawASplit (c : BusMultTwiddleCfg) : Prim :=
  debusPrim ((List.replicate c.copies (c.cw : ℤ)).map (2*·))
    ((List.replicate c.copies ((c.cw : ℤ)-1)).map (0*·))
    ((List.replicate c.copies (1 : ℤ)).map (0*·)) mat2str

private def bmtRawBSplit (c : BusMultTwiddleCfg) : Prim :=
  debusPrim ((List.replicate c.n (c.iw : ℤ)).map (2*·))
    ((List.replicate c.n c.bp).map (0*·))
    ((List.replicate c.n (1 : ℤ)).map (0*·)) mat2str

private theorem bmt_aSplit (c : BusMultTwiddleCfg) :
    debusPrim ((List.replicate c.copies (c.cw : ℤ)).map (2*·))
      ((List.replicate c.copies ((c.cw : ℤ)-1)).map (0*·))
      ((List.replicate c.copies (1 : ℤ)).map (0*·)) mat2str = busMultSplit c.aInputs := by
  simp [busMultSplit,BusMultTwiddleCfg.aInputs,BusMultTwiddleCfg.copies]

private theorem bmt_bSplit (c : BusMultTwiddleCfg) :
    debusPrim ((List.replicate c.n (c.iw : ℤ)).map (2*·))
      ((List.replicate c.n c.bp).map (0*·))
      ((List.replicate c.n (1 : ℤ)).map (0*·)) mat2str = busMultSplit c.bInputs := by
  simp [busMultSplit,BusMultTwiddleCfg.bInputs]

set_option maxHeartbeats 2500000 in
/-- The source initializer yields the exact fanout-routed graph. -/
theorem busMultTwiddle_generate (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hc : c.Valid) :
    busMult (c.params L m I) = .ok (busMultTwiddleDrawing c L m I) := by
  have hn : 0 < c.n := hc.1
  have hf : 0 < c.fanout := hc.2.2.2.2
  have hz := bmt_allZero c hc
  have hfan : ¬ ((c.fanout : ℤ) < 1) := by omega
  have hf2 := bmt_fan c.fanout hf
  have hlat0 : (max 0 ((0 : ℤ)-1)).toNat = 0 := by decide
  have hneg : ¬ ((0 : ℤ)-1 ≥ 0) := by decide
  have hmax : max 1 c.n = c.n := by omega
  have hr (v : ℤ) : repTo (List.replicate c.n v) c.n = .ok (List.replicate c.n v) :=
    repTo_of_length _ _ hn (by simp)
  unfold busMult
  simp (config := { zeta := false }) only [BusMultTwiddleCfg.params,hz,Bind.bind,Except.bind,pure,Except.pure,hfan,
    Bool.false_eq_true,↓reduceIte]
  simp (config := { zeta := true }) (maxSteps := 250000) only [Bool.false_eq_true,not_true,
    and_true, and_false,ne_eq,decide_false, List.length_cons,List.length_nil,List.length_replicate,Nat.zero_add,
    compCount_three,compCount_five,bmt_count_n_one_one _ hn,hmax,repTo_singleton,hr,
    ↓reduceIte,hlat0,hf2,hneg,one_mul,Nat.mul_one,
    bmt_cdiv_many _ _ hn hf,bmt_cdiv_self _ hn,List.replicate_one,List.flatten_cons,
    List.flatten_nil,List.append_nil]
  cases I <;> cases m <;> simp only [BusMultImpl.code,Bool.false_eq_true,↓reduceIte,
    bmt_flatten_singletons]
  case behavioral.false =>
    change (do
      let s ← forIn (List.range c.n)
        (([(.a,.inport 1),(.b,.inport 2),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)],
          [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMTState)
        (fun i s => bmtActualStep c L i .behavioral s)
      _) = _
    rw [bmt_forIn c L .behavioral (List.range c.n) (by simp) (bmt_source_bounds c hc)]
    obtain ⟨a,q,o,hfold⟩ := bmt_fold c L .behavioral (List.range c.n)
      [(.a,.inport 1),(.b,.inport 2),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hfold, ← busMultTwiddleDrawing_clean c L false .behavioral]
    simp [Bind.bind,Except.bind,busMultTwiddleDrawing,bmtRawASplit,bmtRawBSplit,
      busMultSplit,BusMultTwiddleCfg.aInputs,BusMultTwiddleCfg.bInputs,List.append_assoc]
    all_goals rfl
  case behavioral.true =>
    change (do
      let s ← forIn (List.range c.n)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)],
          [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMTState)
        (fun i s => bmtActualStep c L i .behavioral s)
      _) = _
    rw [bmt_forIn c L .behavioral (List.range c.n) (by simp) (bmt_source_bounds c hc)]
    obtain ⟨a,q,o,hfold⟩ := bmt_fold c L .behavioral (List.range c.n)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hfold, ← busMultTwiddleDrawing_clean c L true .behavioral]
    simp [Bind.bind,Except.bind,busMultTwiddleDrawing,bmtRawASplit,bmtRawBSplit,
      busMultSplit,BusMultTwiddleCfg.aInputs,BusMultTwiddleCfg.bInputs,List.append_assoc]
    all_goals rfl
  case embedded.false =>
    change (do
      let s ← forIn (List.range c.n)
        (([(.a,.inport 1),(.b,.inport 2),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)],
          [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMTState)
        (fun i s => bmtActualStep c L i .embedded s)
      _) = _
    rw [bmt_forIn c L .embedded (List.range c.n) (by simp) (bmt_source_bounds c hc)]
    obtain ⟨a,q,o,hfold⟩ := bmt_fold c L .embedded (List.range c.n)
      [(.a,.inport 1),(.b,.inport 2),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hfold, ← busMultTwiddleDrawing_clean c L false .embedded]
    simp [Bind.bind,Except.bind,busMultTwiddleDrawing,bmtRawASplit,bmtRawBSplit,
      busMultSplit,BusMultTwiddleCfg.aInputs,BusMultTwiddleCfg.bInputs,List.append_assoc]
    all_goals rfl
  case embedded.true =>
    change (do
      let s ← forIn (List.range c.n)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)],
          [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMTState)
        (fun i s => bmtActualStep c L i .embedded s)
      _) = _
    rw [bmt_forIn c L .embedded (List.range c.n) (by simp) (bmt_source_bounds c hc)]
    obtain ⟨a,q,o,hfold⟩ := bmt_fold c L .embedded (List.range c.n)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hfold, ← busMultTwiddleDrawing_clean c L true .embedded]
    simp [Bind.bind,Except.bind,busMultTwiddleDrawing,bmtRawASplit,bmtRawBSplit,
      busMultSplit,BusMultTwiddleCfg.aInputs,BusMultTwiddleCfg.bInputs,List.append_assoc]
    all_goals rfl
  case standard.false =>
    change (do
      let s ← forIn (List.range c.n)
        (([(.a,.inport 1),(.b,.inport 2),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)],
          [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMTState)
        (fun i s => bmtActualStep c L i .standard s)
      _) = _
    rw [bmt_forIn c L .standard (List.range c.n) (by simp) (bmt_source_bounds c hc)]
    obtain ⟨a,q,o,hfold⟩ := bmt_fold c L .standard (List.range c.n)
      [(.a,.inport 1),(.b,.inport 2),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hfold, ← busMultTwiddleDrawing_clean c L false .standard]
    simp [Bind.bind,Except.bind,busMultTwiddleDrawing,bmtRawASplit,bmtRawBSplit,
      busMultSplit,BusMultTwiddleCfg.aInputs,BusMultTwiddleCfg.bInputs,List.append_assoc]
    all_goals rfl
  case standard.true =>
    change (do
      let s ← forIn (List.range c.n)
        (([(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)],
          [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩],none,none,none) : BMTState)
        (fun i s => bmtActualStep c L i .standard s)
      _) = _
    rw [bmt_forIn c L .standard (List.range c.n) (by simp) (bmt_source_bounds c hc)]
    obtain ⟨a,q,o,hfold⟩ := bmt_fold c L .standard (List.range c.n)
      [(.a,.inport 1),(.b,.inport 2),(.misci,.inport 3),(.repa,c.repA),(.repb,busMultRep),
          (.aDebus,bmtRawASplit c),(.bDebus,bmtRawBSplit c)] [⟨.a,1,.repa,1⟩,⟨.b,1,.repb,1⟩,⟨.repa,1,.aDebus,1⟩,⟨.repb,1,.bDebus,1⟩] none none none
    rw [hfold, ← busMultTwiddleDrawing_clean c L true .standard]
    simp [Bind.bind,Except.bind,busMultTwiddleDrawing,bmtRawASplit,bmtRawBSplit,
      busMultSplit,BusMultTwiddleCfg.aInputs,BusMultTwiddleCfg.bInputs,List.append_assoc]
    all_goals rfl

end Casper.Blocks
