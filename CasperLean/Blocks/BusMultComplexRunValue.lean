/- Finite-prefix arithmetic contracts through the actual complex bus_mult runner. -/
import CasperLean.Blocks.BusMultComplexRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem bmcr_input_value (ins : Array (Array (Option TV))) (T k t : ℕ) (ht : t ≤ T) :
    (busMultComplexRunInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [busMultComplexRunInput,show t < T+1 by omega]

private theorem bmcr_rep_value (ins : Array (Array (Option TV))) (T k t : ℕ) (ty : Ty) (x : ℕ)
    (ht : t ≤ T) (hx : (ins[k]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busMultComplexRunRep ins T k)[0]?.bind (·[t]?)).getD none = some ⟨{w:=ty.w},x⟩ := by
  have hi : (#[busMultComplexRunInput ins T k][0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩ := by
    simpa [bmcr_input_value ins T k t ht] using hx
  simp only [busMultComplexRunRep,busMultRep]
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  exact busReplicate_one_sem_value false 64 T t _ ⟨ty,x⟩ ht hi

private theorem bmcr_inputs_valid_a (lanes : List BusMultComplexLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busMultComplexInputsA lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  have hp := (hv l hl).1.1
  simp [BusExpandLane.Valid]
  omega
private theorem bmcr_inputs_valid_b (lanes : List BusMultComplexLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ b ∈ busMultComplexInputsB lanes, b.Valid := by
  intro b hb
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
  have hp := (hv l hl).2.1.1
  simp [BusExpandLane.Valid]
  omega

private theorem bmcr_splitA_value (lanes : List BusMultComplexLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array (Array (Option TV))) (T t i : ℕ)
    (hi : i < lanes.length) (ht : t ≤ T) (ty : Ty) (x : ℕ)
    (hw : ty.w = (busMultComplexWidthsA lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busMultComplexRunSplitA lanes ins T)[i]?.bind (·[t]?)).getD none =
      some (cmPacked (busMultComplexAt lanes i).a.width (busMultComplexAR lanes x i) (busMultComplexAI lanes x i)) := by
  have hp : cmPacked (busMultComplexAt lanes i).a.width (busMultComplexAR lanes x i)
      (busMultComplexAI lanes x i) = ⟨{w := 2*(busMultComplexAt lanes i).a.width},
        busMultComplexPairA lanes x i⟩ := by simp [cmPacked,← busMultComplexPairA_packed]
  rw [hp]
  have hin : (#[((busMultComplexRunRep ins T 0)[0]?).getD (busMultComplexRunNone T)][0]?.bind
      (·[t]?)).getD none = some (⟨{w:=ty.w},x⟩ : TV) := by
    simpa [busMultComplexRunNone,run_sample_default] using bmcr_rep_value ins T 0 t ty x ht hx
  simp only [busMultComplexRunSplitA,busMultSplit,debusPrim,List.length_map]
  rw [run_lib_sample ins T _ _ 1 (busMultComplexInputsA lanes).length _ _ i t (by simpa [busMultComplexInputsA] using hi)]
  have h := busExpand_sem_value (busMultComplexInputsA lanes) (by simpa [busMultComplexInputsA] using hn)
    (bmcr_inputs_valid_a lanes hv) i 64 T t (by simpa [busMultComplexInputsA] using hi) ht
    _ ⟨{w:=ty.w},x⟩ (by simpa [busMultComplexWidthsA] using hw) hin
  simpa [busExpandParams,busMultComplexInputsA,busMultComplexWidthsA,busExpandWidths,BusExpandLane.ty,
    busMultComplexPairA,busMultComplexAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

private theorem bmcr_splitB_value (lanes : List BusMultComplexLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array (Array (Option TV))) (T t i : ℕ)
    (hi : i < lanes.length) (ht : t ≤ T) (ty : Ty) (x : ℕ)
    (hw : ty.w = (busMultComplexWidthsB lanes).sum)
    (hx : (ins[1]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busMultComplexRunSplitB lanes ins T)[i]?.bind (·[t]?)).getD none =
      some (cmPacked (busMultComplexAt lanes i).b.width (busMultComplexBR lanes x i) (busMultComplexBI lanes x i)) := by
  have hp : cmPacked (busMultComplexAt lanes i).b.width (busMultComplexBR lanes x i)
      (busMultComplexBI lanes x i) = ⟨{w := 2*(busMultComplexAt lanes i).b.width},
        busMultComplexPairB lanes x i⟩ := by simp [cmPacked,← busMultComplexPairB_packed]
  rw [hp]
  have hin : (#[((busMultComplexRunRep ins T 1)[0]?).getD (busMultComplexRunNone T)][0]?.bind
      (·[t]?)).getD none = some (⟨{w:=ty.w},x⟩ : TV) := by
    simpa [busMultComplexRunNone,run_sample_default] using bmcr_rep_value ins T 1 t ty x ht hx
  simp only [busMultComplexRunSplitB,busMultSplit,debusPrim,List.length_map]
  rw [run_lib_sample ins T _ _ 1 (busMultComplexInputsB lanes).length _ _ i t (by simpa [busMultComplexInputsB] using hi)]
  have h := busExpand_sem_value (busMultComplexInputsB lanes) (by simpa [busMultComplexInputsB] using hn)
    (bmcr_inputs_valid_b lanes hv) i 64 T t (by simpa [busMultComplexInputsB] using hi) ht
    _ ⟨{w:=ty.w},x⟩ (by simpa [busMultComplexWidthsB] using hw) hin
  simpa [busExpandParams,busMultComplexInputsB,busMultComplexWidthsB,busExpandWidths,BusExpandLane.ty,
    busMultComplexPairB,busMultComplexAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

private theorem bmcr_lane_value (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array (Array (Option TV))) (T t i : ℕ) (hi : i < lanes.length) (ht : t ≤ T)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((busMultComplexRunLane lanes L I ins T i)[0]?.bind (·[t]?)).getD none =
      some (busMultComplexLaneValue lanes L x y t i) := by
  let ar := fun s => busMultComplexAR lanes (x s) i
  let ai := fun s => busMultComplexAI lanes (x s) i
  let br := fun s => busMultComplexBR lanes (y s) i
  let bi := fun s => busMultComplexBI lanes (y s) i
  let xs := #[(busMultComplexRunSplitA lanes ins T)[i]?.getD (busMultComplexRunNone T),
    (busMultComplexRunSplitB lanes ins T)[i]?.getD (busMultComplexRunNone T)]
  have hvalid : (busMultComplexAt lanes i).Valid := by
    simpa [busMultComplexAt,List.getElem?_eq_getElem hi] using hv lanes[i] (List.getElem_mem hi)
  have ha (s : ℕ) (hs : s ≤ T) : (xs[0]?.bind (·[s]?)).getD none =
      some (cmPacked (busMultComplexAt lanes i).a.width (ar s) (ai s)) := by
    simpa [xs,ar,ai,busMultComplexRunNone,run_sample_default] using
      bmcr_splitA_value lanes hn hv ins T s i hi hs tyA (x s) hwA (hx s hs)
  have hb (s : ℕ) (hs : s ≤ T) : (xs[1]?.bind (·[s]?)).getD none =
      some (cmPacked (busMultComplexAt lanes i).b.width (br s) (bi s)) := by
    simpa [xs,br,bi,busMultComplexRunNone,run_sample_default] using
      bmcr_splitB_value lanes hn hv ins T s i hi hs tyB (y s) hwB (hy s hs)
  have hin : CmultTimedInputPrefix (busMultComplexAt lanes i).cmultCfg xs T ar ai br bi := by
    refine ⟨hvalid.1.1,hvalid.2.1.1,hvalid.1.2,hvalid.2.1.2,?_,?_,?_,?_,?_,?_⟩
    · intro s hs
      simpa [ar,BusMultComplexLane.cmultCfg] using (busMultComplexA_fit lanes (x s) i hi).1
    · intro s hs
      simpa [ai,BusMultComplexLane.cmultCfg] using (busMultComplexA_fit lanes (x s) i hi).2
    · intro s hs
      simpa [br,BusMultComplexLane.cmultCfg] using (busMultComplexB_fit lanes (y s) i hi).1
    · intro s hs
      simpa [bi,BusMultComplexLane.cmultCfg] using (busMultComplexB_fit lanes (y s) i hi).2
    · simpa [BusMultComplexLane.cmultCfg] using ha
    · simpa [BusMultComplexLane.cmultCfg] using hb
  simp only [busMultComplexRunLane,BusMultComplexLane.primitive]
  rw [run_lib_sample ins T _ _ 2 1 _ _ 0 t (by omega)]
  change ((Netlist.sem 64 (cmult ((busMultComplexAt lanes i).cmultParams L I)) xs T)[0]?.bind
    (·[t]?)).getD none = _
  rw [BusMultComplexLane.cmult_impl_eq _ L I hvalid]
  have h := cmultTimedRunStream_value (busMultComplexAt lanes i).cmultCfg 0 L.mult L.add L.conv
    (by omega) xs T ar ai br bi hin t ht
  simpa [Netlist.sem,busMultComplexCmultRaw_run,busMultComplexLaneValue,
    BusMultComplexLatency.total,ar,ai,br,bi] using h

private theorem bmcr_join_value (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((busMultComplexRunJoin lanes L I ins T)[0]?.bind (·[t]?)).getD none =
      some (busMultComplexOutput lanes L x y t) := by
  let xs := ((List.range lanes.length).map fun i =>
    (busMultComplexRunLane lanes L I ins T i)[0]?.getD (busMultComplexRunNone T)).toArray
  have hin : ∀ i < lanes.length, (xs[i]?.bind (·[t]?)).getD none =
      some (busMultComplexLaneValue lanes L x y t i) := by
    intro i hi
    simpa [xs,hi,busMultComplexRunNone,run_sample_default] using
      bmcr_lane_value lanes L I hn hv ins T t i hi ht tyA tyB x y hwA hwB hx hy
  simp only [busMultComplexRunJoin,bussifyPrim]
  rw [run_lib_sample ins T _ _ lanes.length 1 _ _ 0 t (by omega)]
  have h := busCreate_sem_value lanes.length hn 64 T t xs (busMultComplexLaneValue lanes L x y t) ht hin
  simpa [xs,busMultComplexOutput,List.map_map,Function.comp_def] using h

private theorem bmcr_misc_value (L : BusMultComplexLatency) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((busMultComplexRunMisc L ins T)[0]?.bind (·[t]?)).getD none = some ⟨ty,delayed L.total 0 x t⟩ := by
  have hn := bmcr_input_value ins T 2 t ht
  by_cases hle : L.total ≤ t
  · have ht' : t-L.total ≤ T := by omega
    have hp := bmcr_input_value ins T 2 (t-L.total) ht'
    simp [busMultComplexRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hp,hx t ht,hx (t-L.total) ht',delayed,hle]
  · simp [busMultComplexRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hx t ht,delayed,hle]

/-- On any present, fixed-width finite prefix, the generated complex bus_mult's
actual runner returns the packed timed lane results. Raw input bits are unrestricted. -/
theorem busMultComplex_sem_value (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hwA : tyA.w = (busMultComplexWidthsA lanes).sum)
    (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (busMult (busMultComplexParams lanes L m I)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busMultComplexOutput lanes L x y t) := by
  rw [busMultComplex_sem lanes L m I hn hv fuel ins T]
  cases m <;> simpa [busMultComplexRunStreams,busMultComplexRunNone,run_sample_default] using
    bmcr_join_value lanes L I hn hv ins T t ht tyA tyB x y hwA hwB hx hy

/-- The miscellaneous channel uses its own current-gated delay in the actual runner. -/
theorem busMultComplex_sem_misc_value (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busMult (busMultComplexParams lanes L true I)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L.total 0 x t⟩ := by
  rw [busMultComplex_sem lanes L true I hn hv fuel ins T]
  simpa [busMultComplexRunStreams,busMultComplexRunNone,run_sample_default] using
    bmcr_misc_value L ins T t ty x ht hx

/-- Every output pair from the actual generated runner is its corresponding timed complex product. -/
theorem busMultComplex_sem_field (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < lanes.length) (hwA : tyA.w = (busMultComplexWidthsA lanes).sum)
    (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((Netlist.sem fuel (busMult (busMultComplexParams lanes L m I)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => Casper.field (busMultComplexOutputWidths lanes) v.bits i) =
      some (busMultComplexLaneValue lanes L x y t i).bits := by
  rw [busMultComplex_sem_value lanes L m I hn hv fuel T t ins tyA tyB x y ht hwA hwB hx hy]
  simp only [Option.map_some,busMultComplexOutput_field lanes L x y t i hi]

/-- Before all three active arithmetic latencies elapse, the packed output is zero. -/
theorem busMultComplex_sem_startup (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hstart : t < L.total) (hwA : tyA.w = (busMultComplexWidthsA lanes).sum)
    (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (busMult (busMultComplexParams lanes L m I)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := (busMultComplexOutputWidths lanes).sum},0⟩ := by
  rw [busMultComplex_sem_value lanes L m I hn hv fuel T t ins tyA tyB x y ht hwA hwB hx hy,
    busMultComplexOutput_startup lanes L x y t hstart]

/-- Signed real and imaginary components after pipeline fill, decoded from
the physical output field of the actual generated runner. -/
theorem busMultComplex_sem_decoded_after (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hi : i < lanes.length) (hfill : L.total ≤ t)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    let l := busMultComplexAt lanes i
    let s := t-L.total
    (((Netlist.sem fuel (busMult (busMultComplexParams lanes L m I)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v =>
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
  rw [busMultComplex_sem_value lanes L m I hn hv fuel T t ins tyA tyB x y ht hwA hwB hx hy]
  simp only [Option.map_some,busMultComplexOutput_field lanes L x y t i hi]
  have hw : 0 < (busMultComplexAt lanes i).outputWidth := by
    simpa [busMultComplexAt,List.getElem?_eq_getElem hi] using (hv lanes[i] (List.getElem_mem hi)).2.2.1
  obtain ⟨hr,hj⟩ := cmOutput_decoded (busMultComplexAt lanes i).cmultCfg hw
    (busMultComplexAR lanes (x (t-L.total)) i) (busMultComplexAI lanes (x (t-L.total)) i)
    (busMultComplexBR lanes (y (t-L.total)) i) (busMultComplexBI lanes (y (t-L.total)) i)
  simp only [busMultComplexLaneValue,delayed_of_le 0 _ hfill]
  simp only [BusMultComplexLane.cmultCfg] at hr hj ⊢
  rw [hr,hj]

/-- The actual public output port uses the same packed result, requiring only
the finite prefix supplied to that call. -/
theorem busMultComplex_out_value (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultComplexWidthsA lanes).sum) (hwB : tyB.w = (busMultComplexWidthsB lanes).sum)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨tyA,x s⟩) (hy : ∀ s ≤ t, inp 2 s = some ⟨tyB,y s⟩)
    (nl : Netlist BMu) (hg : busMult (busMultComplexParams lanes L m I) = .ok nl) :
    nl.out inp fuel 1 t = some (busMultComplexOutput lanes L x y t) := by
  rw [busMultComplex_generate lanes L m I hn hv] at hg
  cases Except.ok.inj hg
  rw [busMultComplexDrawing_out]
  have ha : ∀ s ≤ t, ((busMultComplexOutInputs m inp t)[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩ := by
    intro s hs
    cases m <;> simpa [busMultComplexOutInputs,show s < t+1 by omega] using hx s hs
  have hb : ∀ s ≤ t, ((busMultComplexOutInputs m inp t)[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩ := by
    intro s hs
    cases m <;> simpa [busMultComplexOutInputs,show s < t+1 by omega] using hy s hs
  have h := bmcr_join_value lanes L I hn hv (busMultComplexOutInputs m inp t) t t (Nat.le_refl t)
    tyA tyB x y hwA hwB ha hb
  cases m <;> simpa [busMultComplexRunStreams,busMultComplexRunNone,run_sample_default] using h

end Casper.Blocks
