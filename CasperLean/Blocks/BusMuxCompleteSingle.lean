import CasperLean.Blocks.BusMuxCompleteMulti
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def busMuxSingleCombSpec (ws : List ℕ) (ins : Array BdeStream) (t : ℕ) : Option TV :=
  muxSelectUnsigned (busDelaySourceField [clog2 ws.length] 0 (busMuxRaw ins 0 t))
    ((List.range ws.length).map fun q => busDelaySourceField ws q (busMuxRaw ins 1 t))

def busMuxSingleLaneSpec (ws : List ℕ) (L : ℕ) (ins : Array BdeStream) (t : ℕ) : Option TV :=
  muxRegisteredSample L (busMuxSingleCombSpec ws ins) t

def busMuxSingleOutputSpec (ws : List ℕ) (L : ℕ) (ins : Array BdeStream) (t : ℕ) : Option TV :=
  busPackOptional [busMuxSingleLaneSpec ws L ins t]

/-- Public, definitionally identical naming of the existing private input tuple. -/
def busMuxSingleInputsAll (ws : List ℕ) (ins : Array BdeStream) (T : ℕ) : List BdeStream :=
  busMuxMultiRunAt (busMuxSingleRunSelector ws ins T) T 0 ::
    (List.range ws.length).map fun q => busMuxMultiRunAt (busMuxSingleRunSplit ws ins T) T q

theorem busMuxSingle_selector_all (ws : List ℕ) (hN : 2≤ws.length)
    (ins : Array BdeStream) (T t : ℕ) (ht : t≤T) :
    (busMuxMultiRunAt (busMuxSingleRunSelector ws ins T) T 0)[t]?.getD none =
      busDelaySourceField [clog2 ws.length] 0 (busMuxRaw ins 0 t) := by
  rw [busMuxMultiRunAt,run_sample_default]
  change ((runBlockStreams ins T (.lib _ _ 1 1
    (Netlist.sem 64 (busExpand ⟨true,1,[clog2 ws.length],[0],[0]⟩)))
    [busMuxSingleRunInput ins T 0])[0]?.bind (·[t]?)).getD none = _
  simpa [busMuxSingleRunInput,busMuxRaw,show t<T+1 by omega] using
    (busMux_equal_sample_all 1 (clog2 ws.length) (by decide) (clog2_pos_of_two_le _ hN)
      "casper_library_flow_control/bus_expand"
      [("mode","divisions of equal size"),("outputNum","1"),
       ("outputWidth",toString (clog2 ws.length)),("outputBinaryPt","0"),("outputArithmeticType","0")]
      ins (busMuxSingleRunInput ins T 0) T t 0 ht (by decide))

theorem busMuxSingle_split_all (ws : List ℕ) (hN : 2≤ws.length) (hw : ∀w∈ws,0<w)
    (ins : Array BdeStream) (T t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (busMuxMultiRunAt (busMuxSingleRunSplit ws ins T) T q)[t]?.getD none =
      busDelaySourceField ws q (busMuxRaw ins 1 t) := by
  rw [busMuxMultiRunAt,run_sample_default]
  change ((runBlockStreams ins T (busMuxMultiRunSplitPrim ws)
    [busMuxSingleRunInput ins T 1])[q]?.bind (·[t]?)).getD none = _
  unfold busMuxMultiRunSplitPrim
  simpa [busMuxSingleRunInput,busMuxRaw,List.map_map,Function.comp_def,← List.map_eq_flatMap,show t<T+1 by omega] using
    (busMux_debus_sample_all ws (by omega) hw bracketNum mat2str ins (busMuxSingleRunInput ins T 1) T t q ht hq)

theorem busMuxSingle_comb_all (ws : List ℕ) (L : ℕ) (hN : 2≤ws.length)
    (hw : ∀w∈ws,0<w) (ins : Array BdeStream) (T t : ℕ) (ht : t≤T) :
    (((busMuxSingleInputsAll ws ins T).map fun a => a[t]?.getD none).mapM id).bind
      ((Prim.mux ws.length L).evalComb) = busMuxSingleCombSpec ws ins t := by
  have hm : (busMuxSingleInputsAll ws ins T).map (fun a => a[t]?.getD none) =
      busDelaySourceField [clog2 ws.length] 0 (busMuxRaw ins 0 t) ::
      (List.range ws.length).map (fun q => busDelaySourceField ws q (busMuxRaw ins 1 t)) := by
    simp only [busMuxSingleInputsAll,List.map_cons,List.map_map]
    rw [busMuxSingle_selector_all ws hN ins T t ht]
    congr 1
    apply List.map_congr_left
    intro q hq
    exact busMuxSingle_split_all ws hN hw ins T t q ht (List.mem_range.mp hq)
  rw [hm]
  unfold busMuxSingleCombSpec
  apply muxSelectUnsigned_actual ws.length L (by omega) _ _ (by simp)
  · intro x hx v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact busMux_field_canonical ws q _ v hv
  · intro x hx v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    have hf := busDelaySourceField_fits ws q (busMuxRaw ins 1 t)
    rw [hv] at hf
    exact hf

theorem busMuxSingle_lane_all (ws : List ℕ) (L : ℕ) (hN : 2≤ws.length)
    (hw : ∀w∈ws,0<w) (ins : Array BdeStream) (T t : ℕ) (ht : t≤T) :
    (busMuxMultiRunAt (busMuxSingleRunMux ws L ins T) T 0)[t]?.getD none =
      busMuxSingleLaneSpec ws L ins t := by
  rw [busMuxMultiRunAt,run_sample_default]
  change ((runBlockStreams ins T (.mux ws.length L) (busMuxSingleInputsAll ws ins T))[0]?.bind (·[t]?)).getD none = _
  rw [busMux_run_registered_optional ws.length L ins _ T t ht]
  apply muxRegisteredSample_congr
  intro s hs
  exact busMuxSingle_comb_all ws L hN hw ins T s (by omega)

theorem busMuxSingle_pack_all (ws : List ℕ) (L : ℕ) (hN : 2≤ws.length)
    (hw : ∀w∈ws,0<w) (ins : Array BdeStream) (T t : ℕ) (ht : t≤T) :
    (busMuxMultiRunAt (busMuxSingleRunPack ws L ins T) T 0)[t]?.getD none =
      busMuxSingleOutputSpec ws L ins t := by
  rw [busMuxMultiRunAt,run_sample_default]
  change ((runBlockStreams ins T (bussifyPrim 1)
    [busMuxMultiRunAt (busMuxSingleRunMux ws L ins T) T 0])[0]?.bind (·[t]?)).getD none = _
  unfold bussifyPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide : 0<1)]
  rw [busCreate_optional_sample 1 (by decide) 64 T t _ ht]
  change busPackOptional [(busMuxMultiRunAt (busMuxSingleRunMux ws L ins T) T 0)[t]?.getD none] = _
  rw [busMuxSingle_lane_all ws L hN hw ins T t ht]
  rfl

/-- Complete optimized one-data-port parent, including unequal-field-width
promotion to their maximum, all histories and every raw actual input width. -/
theorem busMux_single_optional_allwidth (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2≤ws.length) (hw : ∀w∈ws,0<w) (fuel T t : ℕ)
    (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busMux (busMuxParams 1 ws L m)) ins T)[0]?.bind (·[t]?)).getD none =
      busMuxSingleOutputSpec ws L ins t := by
  rw [busMux_single_sem ws L m fuel T ins]
  have hp := busMuxSingle_pack_all ws L hN hw ins T t ht
  cases m <;> change (busMuxMultiRunAt (busMuxSingleRunPack ws L ins T) T 0)[t]?.getD none = _
  all_goals exact hp
end Casper.Blocks
