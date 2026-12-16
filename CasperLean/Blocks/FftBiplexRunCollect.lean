/- Physical-port selection of the original wrapper collector. -/
import CasperLean.Blocks.FftBiplexRunSchedule

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def fbrIsOutput (q : ℕ) : Prim → Bool
  | .outport k => k=q+1
  | _ => false

private theorem fbrIsOutput_iff (q : ℕ) (prim : Prim) :
    fbrIsOutput q prim=true ↔ prim=.outport (q+1) := by
  cases prim <;> simp [fbrIsOutput]

private def fbrOutNum : Prim → ℕ
  | .outport k => k
  | .tap b _ _ nin _ => b+nin-1
  | _ => 0

private theorem fbrFold_seed (xs : List ℕ) (z : ℕ) : z≤xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left _ _) (ih _)

private theorem fbrFold_mem (xs : List ℕ) (z x : ℕ) (hx : x∈xs) :
    x≤xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    rcases hx with rfl | hx
    · exact le_trans (Nat.le_max_right _ _) (fbrFold_seed ys _)
    · exact ih _ hx

private theorem fbrBlocks_get (p : FftBiplexP) (key : FftBiplexV) (hk : key∈fbrKeys p) :
    (fftBiplexRaw p).blocks[fbrIndex p key]?=some (key,fbrPrim p key) := by
  simp [fbrRaw_blocks,fbrKeys_index p key hk]

private theorem fbrFind_output (p : FftBiplexP) (key : FftBiplexV) (q : ℕ)
    (hk : key∈fbrKeys p) (hout : fbrPrim p key=.outport (q+1))
    (hu : ∀ v∈fbrKeys p, fbrPrim p v=.outport (q+1) → v=key) :
    ((fftBiplexRaw p).blocks.toArray.map Prod.snd).findIdx? (fbrIsOutput q)=
      some (fbrIndex p key) := by
  have hget := fbrBlocks_get p key hk
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [fbrIsOutput,List.getElem_toArray,he,hout]
  · intro j hj hmatch
    have hj' : j<(fbrKeys p).length := by simpa [fbrRaw_blocks] using (show j<(fftBiplexRaw p).blocks.length by omega)
    let v := (fbrKeys p)[j]'hj'
    have hv : v∈fbrKeys p := List.getElem_mem hj'
    have hprim : fbrPrim p v=.outport (q+1) := by
      apply (fbrIsOutput_iff q _).mp
      simpa [List.getElem_toArray,fbrRaw_blocks,v] using hmatch
    have hvk := hu v hv hprim
    have hid : (fbrKeys p)[j]'hj'=(fbrKeys p)[fbrIndex p key]'(by simpa [fbrRaw_blocks] using hi) := by
      simpa [v,hvk] using (List.getElem?_eq_some_iff.mp (fbrKeys_index p key hk)).2.symm
    have hjidx := (fbrKeys_nodup p).getElem_inj_iff.mp hid
    omega

theorem fbrOutput_count_gt (p : FftBiplexP) (key : FftBiplexV) (q : ℕ)
    (hk : key∈fbrKeys p) (hout : fbrPrim p key=.outport (q+1)) :
    q<(((fftBiplexRaw p).blocks.toArray.map Prod.snd).toList.map fbrOutNum).foldl max 0 := by
  have hget := fbrBlocks_get p key hk
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  have hb : (key,.outport (q+1)) ∈ (fftBiplexRaw p).blocks := by
    rw [←hout,←he]
    exact List.getElem_mem _
  have hm : q+1 ∈ (((fftBiplexRaw p).blocks.toArray.map Prod.snd).toList.map fbrOutNum) := by
    simp only [Array.toList_map]
    apply List.mem_map.mpr
    refine ⟨.outport (q+1), ?_, rfl⟩
    exact List.mem_map.mpr ⟨(key,.outport (q+1)),hb,rfl⟩
  have h := fbrFold_mem _ 0 _ hm
  omega

/-- A uniquely numbered real outport is selected by the original collector. -/
theorem fbrCollect_node (p : FftBiplexP) (T q : ℕ) (st : RunState) (key : FftBiplexV)
    (hk : key∈fbrKeys p) (hout : fbrPrim p key=.outport (q+1))
    (hu : ∀ v∈fbrKeys p, fbrPrim p v=.outport (q+1) → v=key) :
    (runCollect (fftBiplexRaw p) T st)[q]?=
      some (((st[fbrIndex p key]!).bind (·[0]?)).getD (Array.replicate (T+1) none)) := by
  have hf := fbrFind_output p key q hk hout hu
  have hn := fbrOutput_count_gt p key q hk hout
  unfold runCollect
  simp only [Array.getElem?_map,List.getElem?_toArray]
  change Option.map _ ((List.range ((((fftBiplexRaw p).blocks.toArray.map Prod.snd).toList.map fbrOutNum).foldl max 0))[q]?) = _
  rw [List.getElem?_range hn]
  simp only [Option.map_some]
  change some (match ((fftBiplexRaw p).blocks.toArray.map Prod.snd).findIdx? (fbrIsOutput q) with
    | some i => ((st[i]!).bind (·[0]?)).getD (Array.replicate (T+1) none)
    | none => _) = _
  rw [hf]

end Casper.Blocks
