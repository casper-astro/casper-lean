/- Finite-prefix products through the real matched-vector bus_mult streams. -/
import CasperLean.Blocks.BusMultRunStreams
import CasperLean.Blocks.BusMultOutputProofs
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem bmr_input_value (ins : Array BusMultStream) (T k t : ℕ) (ht : t ≤ T) :
    (busMultRunInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [busMultRunInput,show t < T+1 by omega]

/-- Each source replication is the real one-copy child, with its unsigned
aggregate type and the original raw bits. -/
theorem busMultRunRep_value (ins : Array BusMultStream) (T k t : ℕ) (ty : Ty) (x : ℕ)
    (ht : t ≤ T) (hx : (ins[k]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busMultRunRep ins T k)[0]?.bind (·[t]?)).getD none = some ⟨{w:=ty.w},x⟩ := by
  have hi : (#[busMultRunInput ins T k][0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩ := by
    simpa [bmr_input_value ins T k t ht] using hx
  simp only [busMultRunRep,busMultRep]
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  exact busReplicate_one_sem_value false 64 T t _ ⟨ty,x⟩ ht hi

private theorem bmr_inputs_valid_a (lanes : List BusMultLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busMultInputsA lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact (hv l hl).1

private theorem bmr_inputs_valid_b (lanes : List BusMultLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ b ∈ busMultInputsB lanes, b.Valid := by
  intro b hb
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
  exact (hv l hl).2.1

/-- The real A splitter returns the source-ordered signed or unsigned field.
The aggregate raw input need not itself fit its declared width. -/
theorem busMultRunSplitA_value (lanes : List BusMultLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array BusMultStream) (T t i : ℕ)
    (hi : i < lanes.length) (ht : t ≤ T) (ty : Ty) (x : ℕ)
    (hw : ty.w = (busMultWidthsA lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busMultRunSplitA lanes ins T)[i]?.bind (·[t]?)).getD none =
      some (busMultFieldA lanes x i) := by
  have hin : (#[((busMultRunRep ins T 0)[0]?).getD (busMultRunNone T)][0]?.bind
      (·[t]?)).getD none = some (⟨{w:=ty.w},x⟩ : TV) := by
    simpa [busMultRunNone,run_sample_default] using busMultRunRep_value ins T 0 t ty x ht hx
  simp only [busMultRunSplitA,busMultSplit,debusPrim,List.length_map]
  rw [run_lib_sample ins T _ _ 1 (busMultInputsA lanes).length _ _ i t
    (by simpa [busMultInputsA] using hi)]
  have h := busExpand_sem_value (busMultInputsA lanes) (by simpa [busMultInputsA] using hn)
    (bmr_inputs_valid_a lanes hv) i 64 T t (by simpa [busMultInputsA] using hi) ht
    _ ⟨{w:=ty.w},x⟩ (by simpa [busMultWidthsA] using hw) hin
  simpa [busExpandParams,busMultInputsA,busMultWidthsA,busExpandWidths,
    busMultFieldA,busMultAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

/-- The actual B splitter uses its independently declared per-lane types. -/
theorem busMultRunSplitB_value (lanes : List BusMultLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array BusMultStream) (T t i : ℕ)
    (hi : i < lanes.length) (ht : t ≤ T) (ty : Ty) (x : ℕ)
    (hw : ty.w = (busMultWidthsB lanes).sum)
    (hx : (ins[1]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    ((busMultRunSplitB lanes ins T)[i]?.bind (·[t]?)).getD none =
      some (busMultFieldB lanes x i) := by
  have hin : (#[((busMultRunRep ins T 1)[0]?).getD (busMultRunNone T)][0]?.bind
      (·[t]?)).getD none = some (⟨{w:=ty.w},x⟩ : TV) := by
    simpa [busMultRunNone,run_sample_default] using busMultRunRep_value ins T 1 t ty x ht hx
  simp only [busMultRunSplitB,busMultSplit,debusPrim,List.length_map]
  rw [run_lib_sample ins T _ _ 1 (busMultInputsB lanes).length _ _ i t
    (by simpa [busMultInputsB] using hi)]
  have h := busExpand_sem_value (busMultInputsB lanes) (by simpa [busMultInputsB] using hn)
    (bmr_inputs_valid_b lanes hv) i 64 T t (by simpa [busMultInputsB] using hi) ht
    _ ⟨{w:=ty.w},x⟩ (by simpa [busMultWidthsB] using hw) hin
  simpa [busExpandParams,busMultInputsB,busMultWidthsB,busExpandWidths,
    busMultFieldB,busMultAt,List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

/-- One actual user-precision multiplier returns its independently quantized,
fitted and encoded product after the source-configured latency. -/
theorem busMultRunLane_value (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array BusMultStream) (T t i : ℕ) (hi : i < lanes.length) (ht : t ≤ T)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((busMultRunLane lanes L I ins T i)[0]?.bind (·[t]?)).getD none =
      some (busMultLaneValue lanes L x y t i) := by
  let a := (busMultRunSplitA lanes ins T)[i]?.getD (busMultRunNone T)
  let b := (busMultRunSplitB lanes ins T)[i]?.getD (busMultRunNone T)
  have ha : ∀ s ≤ T, a[s]?.getD none = some (busMultFieldA lanes (x s) i) := by
    intro s hs
    simpa [a,busMultRunNone,run_sample_default] using
      busMultRunSplitA_value lanes hn hv ins T s i hi hs tyA (x s) hwA (hx s hs)
  have hb : ∀ s ≤ T, b[s]?.getD none = some (busMultFieldB lanes (y s) i) := by
    intro s hs
    simpa [b,busMultRunNone,run_sample_default] using
      busMultRunSplitB_value lanes hn hv ins T s i hi hs tyB (y s) hwB (hy s hs)
  have h := run_binary_delayed ins T ((busMultAt lanes i).primitive L I) a b
    rfl rfl (by intro n hn; cases hn)
    (fun s => busMultFieldA lanes (x s) i) (fun s => busMultFieldB lanes (y s) i)
    {w:=(busMultAt lanes i).outputWidth,arith:=(busMultAt lanes i).arith,bp:=(busMultAt lanes i).outputBp}
    (fun s => busMultLaneWord lanes i (x s) (y s)) ha hb (by
      intro s hs
      simp [BusMultLane.primitive,Prim.evalComb_multUser,multUserValue,busMultLaneWord]) t ht
  simpa [busMultRunLane,a,b,BusMultLane.primitive,Prim.latency,busMultLaneValue] using h

/-- The actual bus-create child packs the registered results in source lane
order, for any positive legal vector and either input signedness. -/
theorem busMultRunJoin_value (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array BusMultStream) (T t : ℕ) (ht : t ≤ T) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((busMultRunJoin lanes L I ins T)[0]?.bind (·[t]?)).getD none =
      some (busMultOutput lanes L x y t) := by
  let xs := ((List.range lanes.length).map fun i =>
    (busMultRunLane lanes L I ins T i)[0]?.getD (busMultRunNone T)).toArray
  have hin : ∀ i < lanes.length, (xs[i]?.bind (·[t]?)).getD none =
      some (busMultLaneValue lanes L x y t i) := by
    intro i hi
    simpa [xs,hi,busMultRunNone,run_sample_default] using
      busMultRunLane_value lanes L I hn hv ins T t i hi ht tyA tyB x y hwA hwB hx hy
  simp only [busMultRunJoin,bussifyPrim]
  rw [run_lib_sample ins T _ _ lanes.length 1 _ _ 0 t (by omega)]
  have h := busCreate_sem_value lanes.length hn 64 T t xs (busMultLaneValue lanes L x y t) ht hin
  simpa [xs,busMultOutput,List.map_map,Function.comp_def] using h

/-- Each physical packed field is the corresponding source lane's delayed
quantized and fitted product word. -/
theorem busMultRunJoin_field (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array BusMultStream) (T t i : ℕ) (ht : t ≤ T) (hi : i < lanes.length)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((busMultRunJoin lanes L I ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field (busMultOutputWidths lanes) v.bits i) =
      some (delayed L 0 (fun s => busMultLaneWord lanes i (x s) (y s)) t) := by
  rw [busMultRunJoin_value lanes L I hn hv ins T t ht tyA tyB x y hwA hwB hx hy]
  simp [busMultOutput_field lanes L x y t i hi]

/-- A packed lane decodes after fill to the actual signed/unsigned product,
requantization and configured overflow fit. -/
theorem busMultRunJoin_decoded_after (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array BusMultStream) (T t i : ℕ) (ht : t ≤ T) (hi : i < lanes.length)
    (hfill : L ≤ t) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((busMultRunJoin lanes L I ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => ofBits (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (field (busMultOutputWidths lanes) v.bits i)) =
      some (fit (lanes[i]'hi).overflow (lanes[i]'hi).outputSigned (lanes[i]'hi).outputWidth
        (requant (lanes[i]'hi).quant.mode
          ((busMultFieldA lanes (x (t-L)) i).val * (busMultFieldB lanes (y (t-L)) i).val)
          ((busMultFieldA lanes (x (t-L)) i).ty.bp + (busMultFieldB lanes (y (t-L)) i).ty.bp)
          (lanes[i]'hi).outputBp)) := by
  have hw : 0 < (lanes[i]'hi).outputWidth := (hv lanes[i] (List.getElem_mem hi)).2.2.1
  rw [busMultRunJoin_value lanes L I hn hv ins T t ht tyA tyB x y hwA hwB hx hy]
  simp only [Option.map_some]
  exact congrArg some (busMultOutput_field_decoded_after lanes L x y t i hi hfill hw)

/-- All packed data bits are zero before the multiplier latency has elapsed. -/
theorem busMultRunJoin_startup (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array BusMultStream) (T t : ℕ) (ht : t ≤ T) (hstart : t < L)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busMultWidthsA lanes).sum) (hwB : tyB.w = (busMultWidthsB lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((busMultRunJoin lanes L I ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=(busMultOutputWidths lanes).sum},0⟩ := by
  rw [busMultRunJoin_value lanes L I hn hv ins T t ht tyA tyB x y hwA hwB hx hy,
    busMultOutput_startup lanes L x y t hstart]

/-- The real misc delay is independent of the arithmetic inputs and keeps
the source current-input presence gate. -/
theorem busMultRunMisc_value (L : ℕ) (ins : Array BusMultStream) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((busMultRunMisc L ins T)[0]?.bind (·[t]?)).getD none = some ⟨ty,delayed L 0 x t⟩ := by
  have hn := bmr_input_value ins T 2 t ht
  by_cases hle : L ≤ t
  · have ht' : t-L ≤ T := by omega
    have hp := bmr_input_value ins T 2 (t-L) ht'
    simp [busMultRunMisc,runBlockStreams,show t < T+1 by omega,
      hn,hp,hx t ht,hx (t-L) ht',delayed,hle]
  · simp [busMultRunMisc,runBlockStreams,show t < T+1 by omega,hn,hx t ht,delayed,hle]

end Casper.Blocks
