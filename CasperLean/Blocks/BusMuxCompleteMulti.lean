import CasperLean.Blocks.BusMuxCompleteSelection
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def busMuxRaw (ins : Array BdeStream) (k t : ℕ) : Option TV :=
  (ins[k]?.bind (·[t]?)).getD none

def busMuxMultiCombSpec (n : ℕ) (ws : List ℕ) (ins : Array BdeStream) (q t : ℕ) : Option TV :=
  muxSelectUnsigned (busDelaySourceField (List.replicate ws.length (clog2 n)) q (busMuxRaw ins 0 t))
    ((List.range n).map fun k => busDelaySourceField ws q (busMuxRaw ins (k+1) t))

def busMuxMultiLaneSpec (n : ℕ) (ws : List ℕ) (L : ℕ) (ins : Array BdeStream) (q t : ℕ) : Option TV :=
  muxRegisteredSample L (busMuxMultiCombSpec n ws ins q) t

def busMuxMultiOutputSpec (n : ℕ) (ws : List ℕ) (L : ℕ) (ins : Array BdeStream) (t : ℕ) : Option TV :=
  busPackOptional ((List.range ws.length).map fun q => busMuxMultiLaneSpec n ws L ins q t)

theorem busMuxMulti_selector_all (n : ℕ) (ws : List ℕ) (hn : 2≤n) (hN : 0<ws.length)
    (ins : Array BdeStream) (T t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (busMuxMultiRunAt (busMuxMultiRunSelector n ws ins T) T q)[t]?.getD none =
      busDelaySourceField (List.replicate ws.length (clog2 n)) q (busMuxRaw ins 0 t) := by
  rw [busMuxMultiRunAt,run_sample_default]
  unfold busMuxMultiRunSelector busMuxMultiRunSelectorPrim
  rw [busMux_equal_sample_all ws.length (clog2 n) hN (clog2_pos_of_two_le n hn) _ _ _ _ T t q ht hq]
  simp [busMuxMultiRunInput,busMuxRaw,show t<T+1 by omega]

theorem busMuxMulti_split_all (ws : List ℕ) (hN : 0<ws.length) (hw : ∀w∈ws,0<w)
    (ins : Array BdeStream) (T t q k : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (busMuxMultiRunAt (busMuxMultiRunSplit ws ins T k) T q)[t]?.getD none =
      busDelaySourceField ws q (busMuxRaw ins (k+1) t) := by
  rw [busMuxMultiRunAt,run_sample_default]
  unfold busMuxMultiRunSplit busMuxMultiRunSplitPrim
  simpa [busMuxMultiRunInput,busMuxRaw,List.map_map,Function.comp_def,← List.map_eq_flatMap,show t<T+1 by omega] using
    (busMux_debus_sample_all ws hN hw bracketNum mat2str ins (busMuxMultiRunInput ins T (k+1)) T t q ht hq)

theorem busMuxMulti_comb_all (n : ℕ) (ws : List ℕ) (L : ℕ) (hn : 2≤n)
    (hN : 0<ws.length) (hw : ∀w∈ws,0<w) (ins : Array BdeStream)
    (T t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (((busMuxMultiRunMuxInputs n ws ins T q).map fun a => a[t]?.getD none).mapM id).bind
      ((Prim.mux n L).evalComb) = busMuxMultiCombSpec n ws ins q t := by
  have hm : (busMuxMultiRunMuxInputs n ws ins T q).map (fun a => a[t]?.getD none) =
      busDelaySourceField (List.replicate ws.length (clog2 n)) q (busMuxRaw ins 0 t) ::
      (List.range n).map (fun k => busDelaySourceField ws q (busMuxRaw ins (k+1) t)) := by
    simp only [busMuxMultiRunMuxInputs,List.map_cons,List.map_map]
    rw [busMuxMulti_selector_all n ws hn hN ins T t q ht hq]
    congr 1
    apply List.map_congr_left
    intro k _
    exact busMuxMulti_split_all ws hN hw ins T t q k ht hq
  rw [hm]
  unfold busMuxMultiCombSpec
  apply muxSelectUnsigned_actual n L (by omega) _ _ (by simp)
  · intro x hx v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    exact busMux_field_canonical ws q _ v hv
  · intro x hx v hv
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    have hf := busDelaySourceField_fits ws q (busMuxRaw ins (k+1) t)
    rw [hv] at hf
    exact hf

theorem busMuxMulti_lane_all (n : ℕ) (ws : List ℕ) (L : ℕ) (hn : 2≤n)
    (hN : 0<ws.length) (hw : ∀w∈ws,0<w) (ins : Array BdeStream)
    (T t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (busMuxMultiRunAt (busMuxMultiRunMux n ws L ins T q) T 0)[t]?.getD none =
      busMuxMultiLaneSpec n ws L ins q t := by
  rw [busMuxMultiRunAt,run_sample_default]
  unfold busMuxMultiRunMux
  rw [busMux_run_registered_optional n L ins _ T t ht]
  apply muxRegisteredSample_congr
  intro s hs
  exact busMuxMulti_comb_all n ws L hn hN hw ins T s q (by omega) hq

theorem busMuxMulti_pack_all (n : ℕ) (ws : List ℕ) (L : ℕ) (hn : 2≤n)
    (hN : 0<ws.length) (hw : ∀w∈ws,0<w) (ins : Array BdeStream)
    (T t : ℕ) (ht : t≤T) :
    (busMuxMultiRunAt (busMuxMultiRunPack n ws L ins T) T 0)[t]?.getD none =
      busMuxMultiOutputSpec n ws L ins t := by
  let srcs := (List.range ws.length).map fun q =>
    busMuxMultiRunAt (busMuxMultiRunMux n ws L ins T q) T 0
  have hs : (List.range ws.length).map (fun q => (srcs.toArray[q]?.bind (·[t]?)).getD none) =
      (List.range ws.length).map (fun q => busMuxMultiLaneSpec n ws L ins q t) := by
    apply List.map_congr_left
    intro q hq
    have hq' := List.mem_range.mp hq
    simpa [srcs,hq'] using busMuxMulti_lane_all n ws L hn hN hw ins T t q ht hq'
  have hp := busCreate_optional_sample ws.length hN 64 T t srcs.toArray ht
  rw [hs] at hp
  rw [busMuxMultiRunAt,run_sample_default]
  unfold busMuxMultiRunPack bussifyPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide : 0<1)]
  exact hp

/-- Complete optimized multi-input parent: no runtime width, metadata,
presence, or selector-range hypothesis. -/
theorem busMux_multi_optional_allwidth (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2≤n) (hN : 0<ws.length) (hw : ∀w∈ws,0<w)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busMux (busMuxParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none =
      busMuxMultiOutputSpec n ws L ins t := by
  rw [busMux_multi_sem n ws L m hn fuel T ins]
  cases m <;>
    simpa [busMuxMultiRunStreams] using busMuxMulti_pack_all n ws L hn hN hw ins T t ht
end Casper.Blocks
