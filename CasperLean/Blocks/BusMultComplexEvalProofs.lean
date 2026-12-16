/- Evaluation of the actual complex bus_mult drawing and its nested cmult runners. -/
import CasperLean.Blocks.BusMultComplexGenerator
import CasperLean.Blocks.BusMultComplexValues
import CasperLean.Blocks.CmultTimedValueProofs
import CasperLean.Core.LibraryStreamLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem bmc_inputs_valid_a (lanes : List BusMultComplexLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busMultComplexInputsA lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  have hp := (hv l hl).1.1
  simp [BusExpandLane.Valid]
  omega

private theorem bmc_inputs_valid_b (lanes : List BusMultComplexLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ b ∈ busMultComplexInputsB lanes, b.Valid := by
  intro b hb
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
  have hp := (hv l hl).2.1.1
  simp [BusExpandLane.Valid]
  omega

private theorem bmc_eval_rep_a (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t : ℕ) (hx : inp 1 t = some ⟨ty,x⟩) :
    (busMultComplexDrawing lanes L m .behavioral).eval inp (g+2) t .repa 1 = some ⟨{w := ty.w},x⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (busMultComplex_prim_repa lanes L m .behavioral)
    (busMultComplex_driver_repa lanes L m .behavioral) (g+1) t 1 ⟨ty,x⟩
  · rw [Netlist.eval_inport _ inp (busMultComplex_prim_a lanes L m .behavioral)]
    exact hx
  · intro ins hins
    simpa [busMultRep] using busReplicate_one_sem_value false 64 t t ins ⟨ty,x⟩ (by omega) hins

private theorem bmc_eval_rep_b (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t : ℕ) (hx : inp 2 t = some ⟨ty,x⟩) :
    (busMultComplexDrawing lanes L m .behavioral).eval inp (g+2) t .repb 1 = some ⟨{w := ty.w},x⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (busMultComplex_prim_repb lanes L m .behavioral)
    (busMultComplex_driver_repb lanes L m .behavioral) (g+1) t 1 ⟨ty,x⟩
  · rw [Netlist.eval_inport _ inp (busMultComplex_prim_b lanes L m .behavioral)]
    exact hx
  · intro ins hins
    simpa [busMultRep] using busReplicate_one_sem_value false 64 t t ins ⟨ty,x⟩ (by omega) hins

private theorem bmc_eval_split_a (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t i : ℕ) (hi : i < lanes.length)
    (hw : ty.w = (busMultComplexWidthsA lanes).sum) (hx : inp 1 t = some ⟨ty,x⟩) :
    (busMultComplexDrawing lanes L m .behavioral).eval inp (g+3) t .aDebus (i+1) =
      some (cmPacked (busMultComplexAt lanes i).a.width (busMultComplexAR lanes x i) (busMultComplexAI lanes x i)) := by
  have hp : cmPacked (busMultComplexAt lanes i).a.width (busMultComplexAR lanes x i)
      (busMultComplexAI lanes x i) = ⟨{w := 2*(busMultComplexAt lanes i).a.width},
        busMultComplexPairA lanes x i⟩ := by simp [cmPacked,← busMultComplexPairA_packed]
  rw [hp]
  apply Netlist.eval_lib_unary_value _ inp (busMultComplex_prim_aDebus lanes L m .behavioral)
    (busMultComplex_driver_aDebus lanes L m .behavioral) (g+2) t (i+1) ⟨{w := ty.w},x⟩
  · exact bmc_eval_rep_a lanes L m inp ty x g t hx
  · intro ins hins
    have h := busExpand_sem_value (busMultComplexInputsA lanes) (by simpa [busMultComplexInputsA] using hn)
      (bmc_inputs_valid_a lanes hv) i 64 t t (by simpa [busMultComplexInputsA] using hi) (by omega)
      ins ⟨{w := ty.w},x⟩ (by simpa [busMultComplexWidthsA] using hw) hins
    simpa [busMultSplit,debusPrim,busExpandParams,busMultComplexInputsA,busMultComplexWidthsA,
      busExpandWidths,BusExpandLane.ty,busMultComplexPairA,busMultComplexAt,List.map_map,
      Function.comp_def,List.getElem?_eq_getElem hi] using h

private theorem bmc_eval_split_b (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t i : ℕ) (hi : i < lanes.length)
    (hw : ty.w = (busMultComplexWidthsB lanes).sum) (hx : inp 2 t = some ⟨ty,x⟩) :
    (busMultComplexDrawing lanes L m .behavioral).eval inp (g+3) t .bDebus (i+1) =
      some (cmPacked (busMultComplexAt lanes i).b.width (busMultComplexBR lanes x i) (busMultComplexBI lanes x i)) := by
  have hp : cmPacked (busMultComplexAt lanes i).b.width (busMultComplexBR lanes x i)
      (busMultComplexBI lanes x i) = ⟨{w := 2*(busMultComplexAt lanes i).b.width},
        busMultComplexPairB lanes x i⟩ := by simp [cmPacked,← busMultComplexPairB_packed]
  rw [hp]
  apply Netlist.eval_lib_unary_value _ inp (busMultComplex_prim_bDebus lanes L m .behavioral)
    (busMultComplex_driver_bDebus lanes L m .behavioral) (g+2) t (i+1) ⟨{w := ty.w},x⟩
  · exact bmc_eval_rep_b lanes L m inp ty x g t hx
  · intro ins hins
    have h := busExpand_sem_value (busMultComplexInputsB lanes) (by simpa [busMultComplexInputsB] using hn)
      (bmc_inputs_valid_b lanes hv) i 64 t t (by simpa [busMultComplexInputsB] using hi) (by omega)
      ins ⟨{w := ty.w},x⟩ (by simpa [busMultComplexWidthsB] using hw) hins
    simpa [busMultSplit,debusPrim,busExpandParams,busMultComplexInputsB,busMultComplexWidthsB,
      busExpandWidths,BusExpandLane.ty,busMultComplexPairB,busMultComplexAt,List.map_map,
      Function.comp_def,List.getElem?_eq_getElem hi] using h

/-- Each generated complex lane invokes the proved original pipelined cmult runner. -/
theorem busMultComplexDrawing_eval_lane (lanes : List BusMultComplexLane)
    (L : BusMultComplexLatency) (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (g t i : ℕ) (hi : i < lanes.length) :
    (busMultComplexDrawing lanes L m .behavioral).eval inp (g+4) t (.mult (i+1)) 1 =
      some (busMultComplexLaneValue lanes L x y t i) := by
  have heq : busMultComplexAt lanes i = lanes[i] := by
    simp [busMultComplexAt,List.getElem?_eq_getElem hi]
  have hvalid := hv lanes[i] (List.getElem_mem hi)
  have hp := busMultComplex_prim_lane lanes L m .behavioral i hi
  simp only [BusMultComplexLane.primitive] at hp
  apply Netlist.eval_lib_binary_prefix _ inp hp
    (busMultComplex_driver_lane_a lanes L m .behavioral i hi)
    (busMultComplex_driver_lane_b lanes L m .behavioral i hi) (g+3) t 1
    (fun s => cmPacked (busMultComplexAt lanes i).a.width
      (busMultComplexAR lanes (x s) i) (busMultComplexAI lanes (x s) i))
    (fun s => cmPacked (busMultComplexAt lanes i).b.width
      (busMultComplexBR lanes (y s) i) (busMultComplexBI lanes (y s) i)) _
  · intro s hs
    exact bmc_eval_split_a lanes L m hn hv inp tyA (x s) g s i hi hwA (hx s)
  · intro s hs
    exact bmc_eval_split_b lanes L m hn hv inp tyB (y s) g s i hi hwB (hy s)
  · intro ins ha hb
    let ar := fun s => busMultComplexAR lanes (x s) i
    let ai := fun s => busMultComplexAI lanes (x s) i
    let br := fun s => busMultComplexBR lanes (y s) i
    let bi := fun s => busMultComplexBI lanes (y s) i
    have hin : CmultTimedInputPrefix (lanes[i]'hi).cmultCfg ins t ar ai br bi := by
      refine ⟨hvalid.1.1,hvalid.2.1.1,hvalid.1.2,hvalid.2.1.2,?_,?_,?_,?_,?_,?_⟩
      · intro s hs
        simpa [ar,heq,BusMultComplexLane.cmultCfg] using (busMultComplexA_fit lanes (x s) i hi).1
      · intro s hs
        simpa [ai,heq,BusMultComplexLane.cmultCfg] using (busMultComplexA_fit lanes (x s) i hi).2
      · intro s hs
        simpa [br,heq,BusMultComplexLane.cmultCfg] using (busMultComplexB_fit lanes (y s) i hi).1
      · intro s hs
        simpa [bi,heq,BusMultComplexLane.cmultCfg] using (busMultComplexB_fit lanes (y s) i hi).2
      · simpa [ar,ai,heq,BusMultComplexLane.cmultCfg] using ha
      · simpa [br,bi,heq,BusMultComplexLane.cmultCfg] using hb
    change ((Netlist.sem 64 (cmult ((lanes[i]'hi).cmultParams L .behavioral)) ins t)[0]?.bind
      (·[t]?)).getD none = _
    rw [BusMultComplexLane.cmult_eq _ L hvalid]
    have h := cmultTimed_run_value (lanes[i]'hi).cmultCfg 0 L.mult L.add L.conv (by omega)
      t t ins ar ai br bi hin (Nat.le_refl t)
    simpa [Netlist.sem,busMultComplexLaneValue,heq,BusMultComplexLatency.total,ar,ai,br,bi] using h

/-- The actual outer bus-create concatenates all independently computed complex lanes. -/
theorem busMultComplexDrawing_eval (lanes : List BusMultComplexLane)
    (L : BusMultComplexLatency) (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (g t : ℕ) : (busMultComplexDrawing lanes L m .behavioral).eval inp (g+6) t .out 1 =
      some (busMultComplexOutput lanes L x y t) := by
  rw [Netlist.eval_outport _ inp (busMultComplex_prim_dout lanes L m .behavioral)
    (busMultComplex_driver_dout lanes L m .behavioral)]
  apply Netlist.eval_lib_values _ inp (busMultComplex_prim_bussify lanes L m .behavioral) (g+4) t 1
    (busMultComplexLaneValue lanes L x y t)
  · intro i hi
    rw [busMultComplex_driver_bussify lanes L m .behavioral i hi]
    exact busMultComplexDrawing_eval_lane lanes L m hn hv inp tyA tyB x y hwA hwB hx hy g t i hi
  · intro ins hins
    simpa [busMultComplexOutput,List.map_map,Function.comp_def] using
      busCreate_sem_value lanes.length hn 64 t t ins (busMultComplexLaneValue lanes L x y t) (by omega) hins

/-- The real generator succeeds and its behavioral complex drawing computes
the packed results of its actual nested multipliers. -/
theorem busMultComplex_correct (lanes : List BusMultComplexLane)
    (L : BusMultComplexLatency) (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 6 ≤ f) :
    ∃ nl, busMult (busMultComplexParams lanes L m .behavioral) = .ok nl ∧ ∀ t,
      nl.eval inp f t .out 1 = some (busMultComplexOutput lanes L x y t) := by
  refine ⟨busMultComplexDrawing lanes L m .behavioral,
    busMultComplex_generate lanes L m .behavioral hn hv,?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+6 := ⟨f-6,by omega⟩
  exact fun t => busMultComplexDrawing_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy g t

/-- Packed data contract for every drawing returned by the actual generator. -/
theorem busMultComplex_eval (lanes : List BusMultComplexLane)
    (L : BusMultComplexLatency) (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 6 ≤ f) (nl : Netlist BMu)
    (hg : busMult (busMultComplexParams lanes L m .behavioral) = .ok nl) (t : ℕ) :
    nl.eval inp f t .out 1 = some (busMultComplexOutput lanes L x y t) := by
  rw [busMultComplex_generate lanes L m .behavioral hn hv] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+6 := ⟨f-6,by omega⟩
  exact busMultComplexDrawing_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy g t

/-- The physical field of each output complex lane is its timed cmult result. -/
theorem busMultComplex_eval_field (lanes : List BusMultComplexLane)
    (L : BusMultComplexLatency) (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 6 ≤ f) (nl : Netlist BMu)
    (hg : busMult (busMultComplexParams lanes L m .behavioral) = .ok nl) (t i : ℕ) (hi : i < lanes.length) :
    (nl.eval inp f t .out 1).map (fun v => Casper.field (busMultComplexOutputWidths lanes) v.bits i) =
      some (busMultComplexLaneValue lanes L x y t i).bits := by
  rw [busMultComplex_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy f hf nl hg t]
  simp only [Option.map_some,busMultComplexOutput_field lanes L x y t i hi]

/-- The packed output is zero before the sum of the three active latencies. -/
theorem busMultComplex_eval_startup (lanes : List BusMultComplexLane)
    (L : BusMultComplexLatency) (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 6 ≤ f) (nl : Netlist BMu)
    (hg : busMult (busMultComplexParams lanes L m .behavioral) = .ok nl) (t : ℕ) (ht : t < L.total) :
    nl.eval inp f t .out 1 = some ⟨{w := (busMultComplexOutputWidths lanes).sum},0⟩ := by
  rw [busMultComplex_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy f hf nl hg t,
    busMultComplexOutput_startup lanes L x y t ht]

/-- After pipeline fill, both physical components decode as signed,
requantized and overflow-fitted complex products. -/
theorem busMultComplex_eval_decoded_after (lanes : List BusMultComplexLane)
    (L : BusMultComplexLatency) (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ t, inp 1 t = some ⟨tyA,x t⟩) (hy : ∀ t, inp 2 t = some ⟨tyB,y t⟩)
    (f : ℕ) (hf : 6 ≤ f) (nl : Netlist BMu)
    (hg : busMult (busMultComplexParams lanes L m .behavioral) = .ok nl)
    (t i : ℕ) (hi : i < lanes.length) (ht : L.total ≤ t) :
    let l := busMultComplexAt lanes i
    let s := t-L.total
    (nl.eval inp f t .out 1).map (fun v =>
      let p := Casper.field (busMultComplexOutputWidths lanes) v.bits i
      (ofBits true l.outputWidth (p / 2^l.outputWidth % 2^l.outputWidth),
       ofBits true l.outputWidth (p % 2^l.outputWidth))) =
    some (fit l.overflow true l.outputWidth (requant l.quant.mode
        (cmReal l.cmultCfg (busMultComplexAR lanes (x s) i) (busMultComplexAI lanes (x s) i)
          (busMultComplexBR lanes (y s) i) (busMultComplexBI lanes (y s) i))
        (l.a.bp+l.b.bp) l.outputBp),
      fit l.overflow true l.outputWidth (requant l.quant.mode
        (cmImag l.cmultCfg (busMultComplexAR lanes (x s) i) (busMultComplexAI lanes (x s) i)
          (busMultComplexBR lanes (y s) i) (busMultComplexBI lanes (y s) i))
        (l.a.bp+l.b.bp) l.outputBp)) := by
  dsimp only
  rw [busMultComplex_eval lanes L m hn hv inp tyA tyB x y hwA hwB hx hy f hf nl hg t]
  simp only [Option.map_some,busMultComplexOutput_field lanes L x y t i hi]
  have hw : 0 < (busMultComplexAt lanes i).outputWidth := by
    simpa [busMultComplexAt,List.getElem?_eq_getElem hi] using (hv lanes[i] (List.getElem_mem hi)).2.2.1
  obtain ⟨hr,hj⟩ := cmOutput_decoded (busMultComplexAt lanes i).cmultCfg hw
    (busMultComplexAR lanes (x (t-L.total)) i) (busMultComplexAI lanes (x (t-L.total)) i)
    (busMultComplexBR lanes (y (t-L.total)) i) (busMultComplexBI lanes (y (t-L.total)) i)
  simp only [busMultComplexLaneValue,delayed_of_le 0 _ ht]
  simp only [BusMultComplexLane.cmultCfg] at hr hj ⊢
  rw [hr,hj]

/-- The miscellaneous channel is independently delayed by the same total latency.
This wiring fact holds for all three recognized multiplier implementations. -/
theorem busMultComplex_eval_misc (lanes : List BusMultComplexLane)
    (L : BusMultComplexLatency) (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 3 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f) (nl : Netlist BMu)
    (hg : busMult (busMultComplexParams lanes L true I) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L.total 0 x t⟩ := by
  rw [busMultComplex_generate lanes L true I hn hv] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3,by omega⟩
  rw [Netlist.eval_outport _ inp (busMultComplex_prim_misco lanes L I)
    (busMultComplex_driver_misco lanes L I)]
  apply Netlist.eval_delay_delayed _ inp (busMultComplex_prim_dmisc lanes L I)
    (busMultComplex_driver_dmisc lanes L I) (g+1) _ t 1
  intro s
  rw [Netlist.eval_inport _ inp (busMultComplex_prim_misci lanes L I)]
  exact hx s

end Casper.Blocks
