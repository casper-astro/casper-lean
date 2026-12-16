import CasperLean.Blocks.BusDelayCompleteAllWidths
import CasperLean.Blocks.BusMuxMultiRunValue
import CasperLean.Blocks.BusMuxSingleRunProofs
import CasperLean.Blocks.BusExpandEqualRunProofs
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem muxLanes_valid (ws : List ℕ) (hw : ∀ w∈ws,0<w) :
    ∀ l∈busMuxInputLanes ws,l.Valid := by
  intro l hl
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hl
  exact ⟨hw w hw',by simp⟩

/-- Existing arbitrary-size child on every actual input width/tag/missing value. -/
theorem busMux_debus_sample_all (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w)
    (fmt fmtW : List ℤ → String) (ins : Array BdeStream) (src : BdeStream)
    (T t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    ((runBlockStreams ins T (debusPrim (ws.map (fun w : ℕ => (w:ℤ)))
      (List.replicate ws.length 0) (List.replicate ws.length 0) fmt fmtW) [src])[q]?.bind
      (·[t]?)).getD none = busDelaySourceField ws q (src[t]?.getD none) := by
  have hs := busExpand_sem (busMuxInputLanes ws) (by simpa [busMuxInputLanes] using hn)
    (muxLanes_valid ws hw) 64 T #[src]
  have hcycle : busExpandLaneCycle (busMuxInputLanes ws) q (src[t]?.getD none) =
      busDelaySourceField ws q (src[t]?.getD none) := busDelay_field_cycle ws q hq _
  have he : ((busExpandLaneStreams (busMuxInputLanes ws) #[src] T)[q]?.bind
      (·[t]?)).getD none = busDelaySourceField ws q (src[t]?.getD none) := by
    simpa [busExpandLaneStreams,busMuxInputLanes,hq,show t<T+1 by omega] using hcycle
  have hs' := congrArg (fun outs : Array BdeStream => (outs[q]?.bind (·[t]?)).getD none) hs
  rw [he] at hs'
  unfold debusPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by simpa using hq)]
  simpa [busExpandParams,busMuxInputLanes,busExpandWidths,BusExpandLane.ty,
    List.map_map,Function.comp_def,← List.map_eq_flatMap] using hs'

/-- Existing equal arithmetic selector splitter: wider selector buses also use
actual-MSB slices, and short/missing words have exact optional failures. -/
theorem busMux_equal_sample_all (N w : ℕ) (hN : 0<N) (hw : 0<w)
    (ref : String) (ps : List (String × String)) (ins : Array BdeStream) (src : BdeStream)
    (T t q : ℕ) (ht : t≤T) (hq : q<N) :
    ((runBlockStreams ins T (.lib ref ps 1 N
      (Netlist.sem 64 (busExpand ⟨true,N,[w],[0],[0]⟩))) [src])[q]?.bind
      (·[t]?)).getD none = busDelaySourceField (List.replicate N w) q (src[t]?.getD none) := by
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ hq]
  rw [show busExpand ⟨true,(N:ℤ),[w],[0],[0]⟩ =
      busExpand ⟨true,(N:ℤ),[w],[0],[if (false : Bool) then 1 else 0]⟩ from rfl,
    busExpandEqual_sem N w 0 false hN hw (by omega) 64 T #[src]]
  have hx := busDelay_field_cycle (List.replicate N w) q (by simpa using hq) (src[t]?.getD none)
  change busExpandLaneCycle (busMuxInputLanes (List.replicate N w)) q (src[t]?.getD none) = _ at hx
  have hcycle : busExpandLaneCycle (List.replicate N (⟨w,0,false⟩ : BusExpandLane)) q
      (src[t]?.getD none) = busDelaySourceField (List.replicate N w) q (src[t]?.getD none) := by
    simpa [busMuxInputLanes] using hx
  simpa [busExpandLaneStreams,hq,show t<T+1 by omega] using hcycle

/-- Independent registered-combinational history. A current invalid or missing
combination is absent even when the delayed combination is present; startup
carries the current combination's exact metadata with zero payload. -/
def muxRegisteredSample (L : ℕ) (comb : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← comb t
  if L=0 then pure now else if L≤t then comb (t-L) else pure {now with bits:=0}

/-- Generic actual primitive sample, with the combinational function exposed
only as its executable input calculation. Family roots discharge that function
with independent arithmetic/selection lemmas below. -/
theorem busMux_run_registered_optional (n L : ℕ) (ins : Array BdeStream)
    (srcs : List BdeStream) (T t : ℕ) (ht : t≤T) :
    ((runBlockStreams ins T (.mux n L) srcs)[0]?.bind (·[t]?)).getD none =
      muxRegisteredSample L (fun s => do
        let args ← (srcs.map fun a => a[s]?.getD none).mapM id
        (Prim.mux n L).evalComb args) t := by
  simp [runBlockStreams,Prim.stateful,Prim.latency,muxRegisteredSample,show t<T+1 by omega,Option.bind_assoc]

private theorem mux_mapM_none_of_mem {α β : Type} (xs : List α) (f : α → Option β)
    (a : α) (ha : a∈xs) (hf : f a=none) : xs.mapM f=none := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [List.mapM_cons,hf]
    · rw [List.mapM_cons,ih ha]
      cases f x <;> rfl

/-- Every generated data field is required by the Lean mux's optional input tuple,
even if that field is not selected. A too-short bus therefore fails that formal tuple; this is not a vendor missing-signal claim. -/
theorem busMux_fields_short_none (ws : List ℕ) (hn : 0<ws.length) (v : TV)
    (hw : v.ty.w<ws.sum) :
    (List.range ws.length).mapM (fun q => busDelaySourceField ws q (some v)) = none := by
  have hq : ws.length-1<ws.length := by omega
  have hs := List.sum_take_succ ws (ws.length-1) hq
  have he : (ws.take (ws.length-1)).sum+ws.getD (ws.length-1) 0=ws.sum := by
    rw [show ws.length-1+1=ws.length by omega,List.take_length] at hs
    simpa [List.getD,List.getElem?_eq_getElem hq] using hs.symm
  simp only [List.getD] at he
  apply mux_mapM_none_of_mem _ _ (ws.length-1) (List.mem_range.mpr hq)
  simp [busDelaySourceField,he,show ¬ws.sum≤v.ty.w by omega]

end Casper.Blocks
