import CasperLean.Blocks.BusScaleRunProofs
import CasperLean.Blocks.BusExpandCompleteFields
import CasperLean.Blocks.BusMuxCompletePacking

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Independent effective field descriptor; raw discarded kinds have already
failed the source parent's missing-port check before this checked graph. -/
def scaleOptionalMixed (a : BusScaleLane) : BusExpandMixedLane :=
  ⟨a.input.width,a.input.bp,if a.input.signed then .signed else .unsigned⟩

def scaleOptionalLanes (ls : List BusScaleLane) := ls.map scaleOptionalMixed

/-- MSB-relative extraction, independent of input signedness/BP/Boolean tags.
A short current input produces absence exactly when this division overruns. -/
def scaleOptionalField (ls : List BusScaleLane) (q : ℕ) (input : Option TV) : Option TV := do
  let v ← input
  let w := (ls.getD q ⟨⟨0,0,false⟩,0⟩).input.width
  let offset := ((ls.map (fun a => a.input.width)).take q).sum
  if offset+w≤v.ty.w then some ⟨{w:=w},v.bits/2^(v.ty.w-offset-w)%2^w⟩ else none

/-- Complete independent effective bus_scale contract. Packing is same-cycle,
MSB-first, canonical unsigned BP0, and independent of all scale factors. -/
def scaleOptionalSample (ls : List BusScaleLane) (input : Option TV) : Option TV :=
  busPackOptional ((List.range ls.length).map fun q => scaleOptionalField ls q input)

private theorem scaleMixed_valid (ls : List BusScaleLane) (hv : ∀ a∈ls,a.Valid) :
    ∀ a∈scaleOptionalLanes ls,a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  have h := hv l hl
  cases hs : l.input.signed <;> simpa [scaleOptionalMixed,BusExpandMixedLane.Valid,BusScaleLane.Valid,
    BusExpandLane.Valid,hs] using h

private theorem scaleMixed_params (ls : List BusScaleLane) :
    busExpandMixedParams (scaleOptionalLanes ls)=
      ⟨false,0,ls.map (fun a => (a.input.width:ℤ)),ls.map (fun a => a.input.bp),
        ls.map (fun a => if a.input.signed then 1 else 0)⟩ := by
  simp only [busExpandMixedParams,scaleOptionalLanes,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  cases hs : a.input.signed <;> simp [scaleOptionalMixed,Function.comp_def,hs,BusExpandMixedKind.code]

private theorem scaleMixed_kept (ls : List BusScaleLane) (q : ℕ) (hq : q<ls.length) :
    (busExpandMixedLane (scaleOptionalLanes ls) q).kind.kept=true := by
  simp only [busExpandMixedLane,scaleOptionalLanes,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_eq_getElem hq,Option.map_some,Option.getD_some,scaleOptionalMixed]
  cases (ls[q]'hq).input.signed <;> rfl

/-- Actual bus_expand child on arbitrary present/absent, narrow/wide input. -/
theorem busScale_optional_split (ls : List BusScaleLane) (hv : ∀ a∈ls,a.Valid)
    (ins : Array (Array (Option TV))) (T t q : ℕ) (ht : t≤T) (hq : q<ls.length) :
    ((busScaleRunSplit ls ins T)[q]?.bind (·[t]?)).getD none =
      busExpandFieldSample (busExpandMixedLane (scaleOptionalLanes ls) q)
        (busExpandMixedOffset (scaleOptionalLanes ls) q)
        ((ins[0]?.bind (·[t]?)).getD none) := by
  unfold busScaleRunSplit
  change ((runBlockStreams ins T (debusPrim _ _ _ mat2str) [busScaleRunInput ins T 0])[q]?.bind (·[t]?)).getD none = _
  unfold debusPrim
  simp only [List.length_map]
  rw [run_lib_sample ins T _ _ 1 ls.length _ _ q t hq]
  rw [←scaleMixed_params]
  rw [busExpand_mixed_sem_independent _ (scaleMixed_valid ls hv)]
  have hk : (List.range (scaleOptionalLanes ls).length).filter
      (fun q => (busExpandMixedLane (scaleOptionalLanes ls) q).kind.kept)=List.range ls.length := by
    simp only [scaleOptionalLanes,List.length_map]
    apply List.filter_eq_self.mpr
    intro q hq
    exact scaleMixed_kept ls q (List.mem_range.mp hq)
  simp [busExpandIndependentStreams,hk,hq,show t<T+1 by omega,busScaleRunInput]

private def scaleWordPair (v : TV) : ℕ × ℕ := (v.bits,v.ty.w)

private theorem scalePack_pairs (xs : List (Option TV)) :
    busPackOptional xs = (do
      let ps ← (xs.map (fun x => x.map scaleWordPair)).mapM id
      pure ⟨{w:=(ps.map Prod.snd).sum},Casper.concat ps⟩) := by
  have hm : (xs.map (fun x => x.map scaleWordPair)).mapM id=
      (xs.mapM id).map (fun vs => vs.map scaleWordPair) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp [List.mapM_cons,ih]
      cases xs.mapM id <;> rfl
  rw [hm]
  unfold busPackOptional
  cases xs.mapM id <;> simp [scaleWordPair,List.map_map,Function.comp_def]
  rfl

private theorem scalePack_congr (xs ys : List (Option TV))
    (h : xs.map (fun x => x.map scaleWordPair)=ys.map (fun x => x.map scaleWordPair)) :
    busPackOptional xs=busPackOptional ys := by rw [scalePack_pairs,scalePack_pairs,h]

/-- An actual Scale node preserves exactly each optional field's bits and width;
its private factor/BP/sign changes are erased by the subsequent pack. -/
theorem busScale_optional_lane_pair (ls : List BusScaleLane) (hv : ∀ a∈ls,a.Valid)
    (ins : Array (Array (Option TV))) (T t q : ℕ) (ht : t≤T) (hq : q<ls.length) :
    (((busScaleRunLane ls ins T q)[0]?.bind (·[t]?)).getD none).map scaleWordPair =
      (scaleOptionalField ls q ((ins[0]?.bind (·[t]?)).getD none)).map scaleWordPair := by
  have hsplit := busScale_optional_split ls hv ins T t q ht hq
  have hsample : ((busScaleRunSplit ls ins T)[q]?.getD (busScaleRunNone T))[t]?.getD none =
      busExpandFieldSample (busExpandMixedLane (scaleOptionalLanes ls) q)
        (busExpandMixedOffset (scaleOptionalLanes ls) q) ((ins[0]?.bind (·[t]?)).getD none) := by
    rw [busScaleRunNone,run_sample_default]
    exact hsplit
  simp only [busScaleRunLane,runBlockStreams,Prim.stateful,Bool.false_eq_true,↓reduceIte,
    Prim.latency,Nat.zero_eq,Prim.evalComb]
  simp [show t<T+1 by omega,hsample]
  simp only [busExpandFieldSample,scaleOptionalField,scaleOptionalMixed,scaleOptionalLanes,
    busExpandMixedLane,busExpandMixedOffset,busExpandMixedWidths,List.map_map,
    Function.comp_def,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hq,
    Option.map_some,Option.getD_some,BusExpandMixedLane.ty]
  cases (ls[q]'hq).input.signed <;>
    cases hx : (ins[0]?.bind (·[t]?)).getD none <;>
    simp [scaleOptionalMixed,BusExpandMixedKind.kept,scaleWordPair]
  all_goals split <;> simp_all [scaleWordPair]

private theorem scaleJoin_sample (ls : List BusScaleLane) (hn : 0<ls.length)
    (hv : ∀ a∈ls,a.Valid) (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t≤T) :
    ((busScaleRunJoin ls ins T)[0]?.bind (·[t]?)).getD none=
      scaleOptionalSample ls ((ins[0]?.bind (·[t]?)).getD none) := by
  unfold busScaleRunJoin bussifyPrim
  rw [run_lib_sample ins T _ _ ls.length 1 _ _ 0 t (by omega)]
  rw [busCreate_optional_sample ls.length hn 64 T t _ ht]
  unfold scaleOptionalSample
  apply scalePack_congr
  simp only [List.map_map]
  apply List.map_congr_left
  intro q hq
  have hq' : q<ls.length := List.mem_range.mp hq
  simpa [List.getElem?_toArray,List.getElem?_map,List.getElem?_range hq',busScaleRunNone,
    run_sample_default] using busScale_optional_lane_pair ls hv ins T t q ht hq'

/-- Universal checked effective graph contract. No input-width sum equality,
current presence, metadata consistency, factor adjacency or history is assumed. -/
theorem busScale_optional_drawing (ls : List BusScaleLane) (hn : 0<ls.length)
    (hv : ∀ a∈ls,a.Valid) (misc : Bool) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t≤T) :
    (((busScaleDrawing ls misc).run ins T)[0]?.bind (·[t]?)).getD none=
      scaleOptionalSample ls ((ins[0]?.bind (·[t]?)).getD none) := by
  rw [busScaleDrawing_run]
  cases misc <;> simpa [busScaleRunStreams,busScaleRunNone,run_sample_default] using
    scaleJoin_sample ls hn hv ins T t ht

private theorem scaleJoin_shape (ls : List BusScaleLane) (hn : 0<ls.length)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ∃ stream,busScaleRunJoin ls ins T=#[stream] ∧ stream.size=T+1 := by
  unfold busScaleRunJoin bussifyPrim
  obtain ⟨stream,hs,hsize⟩ := busCreate_output_shape ls.length hn 64 T
    (((List.range ls.length).map fun i => (busScaleRunLane ls ins T i)[0]?.getD (busScaleRunNone T)).toArray)
  refine ⟨stream,?_,hsize⟩
  simp [runBlockStreams,hs]

/-- Complete finite output arrays, including exact missing slots and the optional
miscellaneous stream. This is equality of the actual optimized graph runner. -/
def scaleOptionalStreams (ls : List BusScaleLane) (misc : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  let main := (List.range (T+1)).toArray.map fun t =>
    scaleOptionalSample ls ((ins[0]?.bind (·[t]?)).getD none)
  if misc then #[main,(List.range (T+1)).toArray.map fun t => (ins[1]?.bind (·[t]?)).getD none]
  else #[main]

theorem busScale_optional_prefix (ls : List BusScaleLane) (hn : 0<ls.length)
    (hv : ∀ a∈ls,a.Valid) (misc : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busScaleDrawing ls misc).run ins T=scaleOptionalStreams ls misc ins T := by
  obtain ⟨stream,hs,hsize⟩ := scaleJoin_shape ls hn ins T
  have hstream : stream=(List.range (T+1)).toArray.map
      (fun t => scaleOptionalSample ls ((ins[0]?.bind (·[t]?)).getD none)) := by
    apply Array.ext
    · simp [hsize]
    · intro t ht ht'
      have htT : t≤T := by simp only [Array.size_map,List.size_toArray,List.length_range] at ht';omega
      have h := scaleJoin_sample ls hn hv ins T t htT
      rw [hs] at h
      simpa [show t<T+1 by omega,Array.getElem?_eq_getElem ht] using h
  rw [busScaleDrawing_run]
  cases misc <;> simp [busScaleRunStreams,hs,hstream,scaleOptionalStreams,busScaleRunInput]

/-- Every present optional extracted field is bounded, regardless of actual
input width or input raw-bit bounds. -/
theorem scaleOptionalField_fits (ls : List BusScaleLane) (q : ℕ) (input : Option TV) :
    busOptionalFits (scaleOptionalField ls q input) := by
  cases input with
  | none => trivial
  | some v =>
    dsimp [scaleOptionalField]
    split
    · exact Nat.mod_lt _ (by positivity)
    · trivial

theorem busScale_optional_fits (ls : List BusScaleLane) (hn : 0<ls.length)
    (hv : ∀ a∈ls,a.Valid) (misc : Bool) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t≤T) :
    busOptionalFits ((((busScaleDrawing ls misc).run ins T)[0]?.bind (·[t]?)).getD none) := by
  rw [busScale_optional_drawing ls hn hv misc ins T t ht]
  apply busPackOptional_fits
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  exact scaleOptionalField_fits ls q _

theorem busScale_optional_canonical (ls : List BusScaleLane) (hn : 0<ls.length)
    (hv : ∀ a∈ls,a.Valid) (misc : Bool) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t≤T) :
    match (((busScaleDrawing ls misc).run ins T)[0]?.bind (·[t]?)).getD none with
    | none => True
    | some v => v.ty.arith=.unsigned ∧ v.ty.bp=0 ∧ v.ty.bool=false := by
  rw [busScale_optional_drawing ls hn hv misc ins T t ht]
  exact busPackOptional_canonical _

/-- Scale-to-pack erasure for arbitrary optional metadata, including Boolean
words whose internal BP changes. Independent factors cannot alter the packed
raw fields. This law executes the actual Scale evalComb callback. -/
theorem busScale_pack_scale_erasure (samples : List (Option TV)) (factor : ℕ → ℤ) :
    busPackOptional ((List.range samples.length).map fun q => do
      let v ← samples[q]?.getD none
      (Prim.scale (factor q)).evalComb [v])=busPackOptional samples := by
  apply scalePack_congr
  apply List.ext_getElem
  · simp
  · intro q hq hq'
    have hi : q<samples.length := by simpa using hq'
    simp only [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hi,Option.getD_some]
    cases samples[q]'hi <;> simp [Prim.evalComb,scaleWordPair]

end Casper.Blocks
