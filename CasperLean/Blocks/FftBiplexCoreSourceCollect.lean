/- Core replacement preserves the actual physical collector. -/
import CasperLean.Blocks.FftBiplexCoreSourceSchedule

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def fbsOutNum : Prim → ℕ
  | .outport k => k | .tap b _ _ nin _ => b+nin-1 | _ => 0
private def fbsIsOut (k : ℕ) : Prim → Bool
  | .outport m => m=k+1 | _ => false
private def fbsIsTap (k : ℕ) : Prim → Bool
  | .tap b _ _ nin _ => b≤k+1 ∧ k+1<b+nin | _ => false

private theorem fbsOut_shape (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (key : FftBiplexV) (k : ℕ) :
    fbsOutNum (fbsPrim p core key)=fbsOutNum (fbrPrim p key) ∧
    fbsIsOut k (fbsPrim p core key)=fbsIsOut k (fbrPrim p key) ∧
    fbsIsTap k (fbsPrim p core key)=false ∧ fbsIsTap k (fbrPrim p key)=false := by
  cases key <;> simp [fbsPrim,fbrPrim,fftBiplexCoreSourcePrim,fftBiplexCorePrim,
    fftBiplexBus,fftBiplexSplit,fftBiplexUnscramblerPrim,fbsOutNum,fbsIsOut,fbsIsTap]

/-- Every collector decision is identical, for arbitrary computed states. -/
theorem fbsCollect_eq (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (T : ℕ) (st : RunState) :
    runCollect (fftBiplexCoreSourceRaw p core) T st=runCollect (fftBiplexRaw p) T st := by
  have hn : (((fftBiplexCoreSourceRaw p core).blocks.toArray.map Prod.snd).toList.map fbsOutNum)=
      (((fftBiplexRaw p).blocks.toArray.map Prod.snd).toList.map fbsOutNum) := by
    simp only [Array.toList_map,fbsRaw_blocks,fbrRaw_blocks,List.map_map]
    apply List.map_congr_left
    intro key hk
    exact (fbsOut_shape p core key 0).1
  have hf (k : ℕ) :
      ((fftBiplexCoreSourceRaw p core).blocks.toArray.map Prod.snd).findIdx? (fbsIsOut k)=
      ((fftBiplexRaw p).blocks.toArray.map Prod.snd).findIdx? (fbsIsOut k) := by
    rw [fbsRaw_blocks,fbrRaw_blocks]
    simp only [←List.map_toArray,Array.map_map,Array.findIdx?_map]
    congr 1
    funext key
    exact (fbsOut_shape p core key k).2.1
  have ht (k : ℕ) :
      ((fftBiplexCoreSourceRaw p core).blocks.toArray.map Prod.snd).findIdx? (fbsIsTap k)=none ∧
      ((fftBiplexRaw p).blocks.toArray.map Prod.snd).findIdx? (fbsIsTap k)=none := by
    rw [fbsRaw_blocks,fbrRaw_blocks]
    simp only [←List.map_toArray,Array.map_map,Array.findIdx?_map,Function.comp_def]
    have h0 : (fun key => fbsIsTap k (fbsPrim p core key))=(fun _ => false) :=
      funext (fun key => (fbsOut_shape p core key k).2.2.1)
    have h1 : (fun key => fbsIsTap k (fbrPrim p key))=(fun _ => false) :=
      funext (fun key => (fbsOut_shape p core key k).2.2.2)
    simp [h0,h1]
  unfold runCollect
  change (List.range ((((fftBiplexCoreSourceRaw p core).blocks.toArray.map Prod.snd).toList.map fbsOutNum).foldl max 0)).toArray.map _ = _
  rw [hn]
  apply Array.map_congr_left
  intro k hk
  change (match ((fftBiplexCoreSourceRaw p core).blocks.toArray.map Prod.snd).findIdx? (fbsIsOut k) with
    | some i => _
    | none => match ((fftBiplexCoreSourceRaw p core).blocks.toArray.map Prod.snd).findIdx? (fbsIsTap k) with
      | some i => _ | none => _) =
    (match ((fftBiplexRaw p).blocks.toArray.map Prod.snd).findIdx? (fbsIsOut k) with
    | some i => _
    | none => match ((fftBiplexRaw p).blocks.toArray.map Prod.snd).findIdx? (fbsIsTap k) with
      | some i => _ | none => _)
  rw [hf,(ht k).1,(ht k).2]

end Casper.Blocks
