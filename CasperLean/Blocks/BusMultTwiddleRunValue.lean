/- Finite-prefix arithmetic values through the exact twiddle multiplier drawing. -/
import CasperLean.Blocks.BusMultTwiddleRunProofs
import CasperLean.Blocks.BusMultFanoutLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Uniform semantic lanes corresponding to the n actual cmult children. -/
def BusMultTwiddleCfg.lanes (c : BusMultTwiddleCfg) : List BusMultComplexLane :=
  List.replicate c.n c.lane

/-- Packed output, with an n-copy virtual coefficient bus used only to name
component values; the proof follows the actual fanout replication and wiring. -/
def busMultTwiddleOutput (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (x y : ℕ → ℕ) (t : ℕ) : TV :=
  busMultComplexOutput c.lanes L (fun s => replicatedBits c.n (2*c.cw) (x s)) y t

private theorem bmtr_copies_pos (c : BusMultTwiddleCfg) (hc : c.Valid) : 0 < c.copies :=
  busMult_cdiv_pos c.n (2*c.fanout) hc.1 (by have := hc.2.2.2.2; omega)

private theorem bmtr_port_bounds (c : BusMultTwiddleCfg) (hc : c.Valid) (i : ℕ) (hi : i < c.n) :
    1 ≤ c.aPort i ∧ c.aPort i ≤ c.copies :=
  busMult_sourcePort_bounds c.n c.copies i (bmtr_copies_pos c hc) hi

private theorem bmtr_lane_valid (c : BusMultTwiddleCfg) (hc : c.Valid) : c.lane.Valid := by
  rcases hc with ⟨hn,hwi,hcw,hbp,hf⟩
  dsimp [BusMultTwiddleCfg.lane,BusMultComplexLane.Valid,BusExpandLane.Valid]
  refine ⟨⟨hcw,by omega⟩,⟨hwi,hbp⟩,by omega,?_⟩
  omega

private theorem bmtr_virtualA (c : BusMultTwiddleCfg) (x i : ℕ)
    (hi : i < c.n) (hx : x < 2^(2*c.cw)) :
    busMultComplexPairA c.lanes (replicatedBits c.n (2*c.cw) x) i = x := by
  have h := replicatedBits_field c.n (2*c.cw) x i hx hi
  simpa [busMultComplexPairA,busMultComplexWidthsA,busExpandWidths,busMultComplexInputsA,
    BusMultTwiddleCfg.lanes,BusMultTwiddleCfg.lane,List.map_map,Function.comp_def] using h

private theorem bmtr_input_value (ins : Array BusMultTwiddleStream) (T k t : ℕ) (ht : t ≤ T) :
    (busMultTwiddleRunInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [busMultTwiddleRunInput,show t < T+1 by omega]

private theorem bmtr_repA_value (c : BusMultTwiddleCfg) (hc : c.Valid)
    (ins : Array BusMultTwiddleStream) (T t : ℕ) (ty : Ty) (x : ℕ) (ht : t ≤ T)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busMultTwiddleRunRep c ins T 0)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=c.copies*ty.w},replicatedBits c.copies ty.w x⟩ := by
  have hin : (#[busMultTwiddleRunInput ins T 0][0]?.bind (·[t]?)).getD none = some (⟨ty,x⟩ : TV) := by
    simpa [bmtr_input_value ins T 0 t ht] using hx
  simp only [busMultTwiddleRunRep,↓reduceIte,BusMultTwiddleCfg.repA]
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  have h := busReplicate_zero_sem_value c.copies (bmtr_copies_pos c hc) false 64 T t _ ⟨ty,x⟩ ht hin
  simpa [replicatedBits,List.map_const'] using h

private theorem bmtr_repB_value (ins : Array BusMultTwiddleStream) (T t : ℕ) (ty : Ty) (x : ℕ)
    (c : BusMultTwiddleCfg) (ht : t ≤ T)
    (hx : (ins[1]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busMultTwiddleRunRep c ins T 1)[0]?.bind (·[t]?)).getD none = some ⟨{w:=ty.w},x⟩ := by
  have hin : (#[busMultTwiddleRunInput ins T 1][0]?.bind (·[t]?)).getD none = some (⟨ty,x⟩ : TV) := by
    simpa [bmtr_input_value ins T 1 t ht] using hx
  simp only [busMultTwiddleRunRep,show ¬(1:ℕ)=0 by omega,↓reduceIte,busMultRep]
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  exact busReplicate_one_sem_value false 64 T t _ ⟨ty,x⟩ ht hin

private theorem bmtr_aInputs_valid (c : BusMultTwiddleCfg) (hc : c.Valid) :
    ∀ l ∈ c.aInputs, l.Valid := by
  intro l hl
  have he : l = ⟨2*c.cw,0,false⟩ := by
    simpa [BusMultTwiddleCfg.aInputs,Nat.ne_of_gt (bmtr_copies_pos c hc)] using hl
  subst l
  simp [BusExpandLane.Valid]
  have hw := hc.2.2.1
  omega

private theorem bmtr_bInputs_valid (c : BusMultTwiddleCfg) (hc : c.Valid) :
    ∀ l ∈ c.bInputs, l.Valid := by
  intro l hl
  have he : l = ⟨2*c.iw,0,false⟩ := by
    simpa [BusMultTwiddleCfg.bInputs,Nat.ne_of_gt hc.1] using hl
  subst l
  simp [BusExpandLane.Valid]
  have hw := hc.2.1
  omega

private theorem bmtr_splitA_value (c : BusMultTwiddleCfg) (hc : c.Valid)
    (ins : Array BusMultTwiddleStream) (T t i : ℕ) (hi : i < c.n) (ht : t ≤ T)
    (ty : Ty) (x : ℕ) (hw : ty.w = 2*c.cw) (hfit : x < 2^(2*c.cw))
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busMultTwiddleRunSplitA c ins T)[c.aPort i-1]?.bind (·[t]?)).getD none =
      some (cmPacked c.cw (busMultComplexAR c.lanes (replicatedBits c.n (2*c.cw) x) i)
        (busMultComplexAI c.lanes (replicatedBits c.n (2*c.cw) x) i)) := by
  have hp : c.aPort i-1 < c.copies := by have h := bmtr_port_bounds c hc i hi; omega
  have hs : busMultComplexPairA c.lanes (replicatedBits c.n (2*c.cw) x) i = x :=
    bmtr_virtualA c x i hi hfit
  have hpacked : cmPacked c.cw (busMultComplexAR c.lanes (replicatedBits c.n (2*c.cw) x) i)
      (busMultComplexAI c.lanes (replicatedBits c.n (2*c.cw) x) i) = ⟨{w:=2*c.cw},x⟩ := by
    have hlane : busMultComplexAt c.lanes i = c.lane := by
      simp [busMultComplexAt,BusMultTwiddleCfg.lanes,List.getElem?_eq_getElem
        (show i < (List.replicate c.n c.lane).length by simpa using hi)]
    simp [cmPacked,Casper.ComplexBits.packed,busMultComplexAR,busMultComplexAI,
      hlane,BusMultTwiddleCfg.lane,hs,Nat.div_add_mod']
  rw [hpacked]
  have hin : (#[((busMultTwiddleRunRep c ins T 0)[0]?).getD (busMultTwiddleRunNone T)][0]?.bind
      (·[t]?)).getD none = some (⟨{w:=c.copies*(2*c.cw)},replicatedBits c.copies (2*c.cw) x⟩ : TV) := by
    simpa [busMultTwiddleRunNone,run_sample_default,hw] using bmtr_repA_value c hc ins T t ty x ht hx
  simp only [busMultTwiddleRunSplitA,busMultSplit,debusPrim,List.length_map]
  rw [run_lib_sample ins T _ _ 1 c.aInputs.length _ _ (c.aPort i-1) t (by simpa [BusMultTwiddleCfg.aInputs] using hp)]
  have h := busExpand_sem_value c.aInputs (by simpa [BusMultTwiddleCfg.aInputs] using bmtr_copies_pos c hc)
    (bmtr_aInputs_valid c hc) (c.aPort i-1) 64 T t
    (by simpa [BusMultTwiddleCfg.aInputs] using hp) ht _
    ⟨{w:=c.copies*(2*c.cw)},replicatedBits c.copies (2*c.cw) x⟩
    (by simp [BusMultTwiddleCfg.aInputs,busExpandWidths]) hin
  have hr := replicatedBits_field c.copies (2*c.cw) x (c.aPort i-1) hfit hp
  simpa [busExpandParams,BusMultTwiddleCfg.aInputs,busExpandWidths,BusExpandLane.ty,
    List.getElem?_eq_getElem (show c.aPort i-1 < (List.replicate c.copies (⟨2*c.cw,0,false⟩ : BusExpandLane)).length by simpa using hp),hr] using h

private theorem bmtr_splitB_value (c : BusMultTwiddleCfg) (hc : c.Valid)
    (ins : Array BusMultTwiddleStream) (T t i : ℕ) (hi : i < c.n) (ht : t ≤ T)
    (ty : Ty) (y : ℕ) (hw : ty.w = 2*c.n*c.iw)
    (hx : (ins[1]?.bind (·[t]?)).getD none = some ⟨ty,y⟩) :
    ((busMultTwiddleRunSplitB c ins T)[i]?.bind (·[t]?)).getD none =
      some (cmPacked c.iw (busMultComplexBR c.lanes y i) (busMultComplexBI c.lanes y i)) := by
  have hlane : busMultComplexAt c.lanes i = c.lane := by
    simp [busMultComplexAt,BusMultTwiddleCfg.lanes,List.getElem?_eq_getElem
      (show i < (List.replicate c.n c.lane).length by simpa using hi)]
  have hp : cmPacked c.iw (busMultComplexBR c.lanes y i) (busMultComplexBI c.lanes y i) =
      ⟨{w:=2*c.iw},busMultComplexPairB c.lanes y i⟩ := by
    simp [cmPacked,Casper.ComplexBits.packed,busMultComplexBR,busMultComplexBI,
      hlane,BusMultTwiddleCfg.lane,Nat.div_add_mod']
  rw [hp]
  have hin : (#[((busMultTwiddleRunRep c ins T 1)[0]?).getD (busMultTwiddleRunNone T)][0]?.bind
      (·[t]?)).getD none = some (⟨{w:=ty.w},y⟩ : TV) := by
    simpa [busMultTwiddleRunNone,run_sample_default] using bmtr_repB_value ins T t ty y c ht hx
  simp only [busMultTwiddleRunSplitB,busMultSplit,debusPrim,List.length_map]
  rw [run_lib_sample ins T _ _ 1 c.bInputs.length _ _ i t (by simpa [BusMultTwiddleCfg.bInputs] using hi)]
  have hw' : ty.w = c.n*(2*c.iw) := by rw [hw]; ring
  have h := busExpand_sem_value c.bInputs (by simpa [BusMultTwiddleCfg.bInputs] using hc.1)
    (bmtr_bInputs_valid c hc) i 64 T t (by simpa [BusMultTwiddleCfg.bInputs] using hi) ht
    _ ⟨{w:=ty.w},y⟩ (by simpa [BusMultTwiddleCfg.bInputs,busExpandWidths] using hw') hin
  simpa [busExpandParams,BusMultTwiddleCfg.bInputs,busExpandWidths,BusExpandLane.ty,
    busMultComplexPairB,busMultComplexWidthsB,busMultComplexInputsB,BusMultTwiddleCfg.lanes,
    BusMultTwiddleCfg.lane,List.map_map,Function.comp_def,
    List.getElem?_eq_getElem (show i < (List.replicate c.n (⟨2*c.iw,0,false⟩ : BusExpandLane)).length by simpa using hi)] using h

private theorem bmtr_lane_value (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (hc : c.Valid) (ins : Array BusMultTwiddleStream) (T t i : ℕ) (hi : i < c.n) (ht : t ≤ T)
    (tyA tyB : Ty) (x y : ℕ → ℕ) (hwA : tyA.w = 2*c.cw) (hwB : tyB.w = 2*c.n*c.iw)
    (hfit : ∀ s ≤ T, x s < 2^(2*c.cw))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((busMultTwiddleRunLane c L I ins T i)[0]?.bind (·[t]?)).getD none =
      some (busMultComplexLaneValue c.lanes L (fun s => replicatedBits c.n (2*c.cw) (x s)) y t i) := by
  let xx := fun s => replicatedBits c.n (2*c.cw) (x s)
  let ar := fun s => busMultComplexAR c.lanes (xx s) i
  let ai := fun s => busMultComplexAI c.lanes (xx s) i
  let br := fun s => busMultComplexBR c.lanes (y s) i
  let bi := fun s => busMultComplexBI c.lanes (y s) i
  let xs := #[(busMultTwiddleRunSplitA c ins T)[c.aPort i-1]?.getD (busMultTwiddleRunNone T),
    (busMultTwiddleRunSplitB c ins T)[i]?.getD (busMultTwiddleRunNone T)]
  have hvalid : c.lane.Valid := bmtr_lane_valid c hc
  have hi' : i < c.lanes.length := by simpa [BusMultTwiddleCfg.lanes] using hi
  have hlane : busMultComplexAt c.lanes i = c.lane := by
    simp [busMultComplexAt,BusMultTwiddleCfg.lanes,List.getElem?_eq_getElem
      (show i < (List.replicate c.n c.lane).length by simpa using hi)]
  have ha (s : ℕ) (hs : s ≤ T) : (xs[0]?.bind (·[s]?)).getD none =
      some (cmPacked c.cw (ar s) (ai s)) := by
    simpa [xs,ar,ai,xx,busMultTwiddleRunNone,run_sample_default] using
      bmtr_splitA_value c hc ins T s i hi hs tyA (x s) hwA (hfit s hs) (hx s hs)
  have hb (s : ℕ) (hs : s ≤ T) : (xs[1]?.bind (·[s]?)).getD none =
      some (cmPacked c.iw (br s) (bi s)) := by
    simpa [xs,br,bi,busMultTwiddleRunNone,run_sample_default] using
      bmtr_splitB_value c hc ins T s i hi hs tyB (y s) hwB (hy s hs)
  have hin : CmultTimedInputPrefix c.lane.cmultCfg xs T ar ai br bi := by
    refine ⟨hvalid.1.1,hvalid.2.1.1,hvalid.1.2,hvalid.2.1.2,?_,?_,?_,?_,?_,?_⟩
    · intro s hs
      simpa [ar,BusMultComplexLane.cmultCfg,hlane] using (busMultComplexA_fit c.lanes (xx s) i hi').1
    · intro s hs
      simpa [ai,BusMultComplexLane.cmultCfg,hlane] using (busMultComplexA_fit c.lanes (xx s) i hi').2
    · intro s hs
      simpa [br,BusMultComplexLane.cmultCfg,hlane] using (busMultComplexB_fit c.lanes (y s) i hi').1
    · intro s hs
      simpa [bi,BusMultComplexLane.cmultCfg,hlane] using (busMultComplexB_fit c.lanes (y s) i hi').2
    · simpa [BusMultComplexLane.cmultCfg,BusMultTwiddleCfg.lane] using ha
    · simpa [BusMultComplexLane.cmultCfg,BusMultTwiddleCfg.lane] using hb
  simp only [busMultTwiddleRunLane,BusMultComplexLane.primitive]
  rw [run_lib_sample ins T _ _ 2 1 _ _ 0 t (by omega)]
  change ((Netlist.sem 64 (cmult (c.lane.cmultParams L I)) xs T)[0]?.bind (·[t]?)).getD none = _
  rw [BusMultComplexLane.cmult_impl_eq c.lane L I hvalid]
  have h := cmultTimedRunStream_value c.lane.cmultCfg 0 L.mult L.add L.conv
    (by omega) xs T ar ai br bi hin t ht
  simpa [Netlist.sem,busMultComplexCmultRaw_run,busMultComplexLaneValue,
    BusMultComplexLatency.total,ar,ai,br,bi,xx,hlane] using h

private theorem bmtr_join_value (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (hc : c.Valid) (ins : Array BusMultTwiddleStream) (T t : ℕ) (ht : t ≤ T)
    (tyA tyB : Ty) (x y : ℕ → ℕ) (hwA : tyA.w = 2*c.cw) (hwB : tyB.w = 2*c.n*c.iw)
    (hfit : ∀ s ≤ T, x s < 2^(2*c.cw))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((busMultTwiddleRunJoin c L I ins T)[0]?.bind (·[t]?)).getD none =
      some (busMultTwiddleOutput c L x y t) := by
  let vs := busMultComplexLaneValue c.lanes L (fun s => replicatedBits c.n (2*c.cw) (x s)) y t
  let xs := ((List.range c.n).map fun i =>
    (busMultTwiddleRunLane c L I ins T i)[0]?.getD (busMultTwiddleRunNone T)).toArray
  have hin : ∀ i < c.n, (xs[i]?.bind (·[t]?)).getD none = some (vs i) := by
    intro i hi
    simpa [xs,vs,hi,busMultTwiddleRunNone,run_sample_default] using
      bmtr_lane_value c L I hc ins T t i hi ht tyA tyB x y hwA hwB hfit hx hy
  simp only [busMultTwiddleRunJoin,bussifyPrim]
  rw [run_lib_sample ins T _ _ c.n 1 _ _ 0 t (by omega)]
  have h := busCreate_sem_value c.n hc.1 64 T t xs vs ht hin
  simpa [xs,vs,busMultTwiddleOutput,busMultComplexOutput,BusMultTwiddleCfg.lanes,
    List.map_map,Function.comp_def] using h

private theorem bmtr_misc_value (L : BusMultComplexLatency) (ins : Array BusMultTwiddleStream)
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((busMultTwiddleRunMisc L ins T)[0]?.bind (·[t]?)).getD none = some ⟨ty,delayed L.total 0 x t⟩ := by
  have hn := bmtr_input_value ins T 2 t ht
  by_cases hle : L.total ≤ t
  · have ht' : t-L.total ≤ T := by omega
    have hp := bmtr_input_value ins T 2 (t-L.total) ht'
    simp [busMultTwiddleRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hp,hx t ht,hx (t-L.total) ht',delayed,hle]
  · simp [busMultTwiddleRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hx t ht,delayed,hle]

/-- The actual routed graph's data output on finite, present input prefixes.
The coefficient pair must fit its physical width because the source's
replication concatenates raw bits without first truncating them. -/
theorem busMultTwiddleDrawing_run_value (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hc : c.Valid) (ins : Array BusMultTwiddleStream)
    (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ) (ht : t ≤ T)
    (hwA : tyA.w = 2*c.cw) (hwB : tyB.w = 2*c.n*c.iw)
    (hfit : ∀ s ≤ T, x s < 2^(2*c.cw))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((busMultTwiddleDrawing c L m I).run ins T)[0]?.bind (·[t]?)).getD none =
      some (busMultTwiddleOutput c L x y t) := by
  rw [busMultTwiddleDrawing_run]
  cases m <;> simpa [busMultTwiddleRunStreams,busMultTwiddleRunNone,run_sample_default] using
    bmtr_join_value c L I hc ins T t ht tyA tyB x y hwA hwB hfit hx hy

/-- The actual graph's separate misc path takes the source latency sum. -/
theorem busMultTwiddleDrawing_run_misc_value (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (I : BusMultImpl) (ins : Array BusMultTwiddleStream) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((busMultTwiddleDrawing c L true I).run ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L.total 0 x t⟩ := by
  rw [busMultTwiddleDrawing_run]
  simpa [busMultTwiddleRunStreams,busMultTwiddleRunNone,run_sample_default] using
    bmtr_misc_value L ins T t ty x ht hx

end Casper.Blocks
