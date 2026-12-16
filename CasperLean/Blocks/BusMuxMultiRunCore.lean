/- One actual forward scheduler scan for the original multiple-input bus_mux. -/
import CasperLean.Blocks.BusMuxMultiRunStreams
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

variable (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)

def bmmValue (ins : Array (Array (Option TV))) (T : ℕ) : BM → Array (Array (Option TV))
  | .sel => #[busMuxMultiRunInput ins T 0]
  | .d k => #[busMuxMultiRunInput ins T (k+1)]
  | .misci => #[busMuxMultiRunInput ins T (n+1)]
  | .selExpand => busMuxMultiRunSelector n ws ins T
  | .expand k => busMuxMultiRunSplit ws ins T k
  | .mux q => busMuxMultiRunMux n ws L ins T q
  | .dmisc => busMuxMultiRunMisc n L ins T
  | .bussify => busMuxMultiRunPack n ws L ins T
  | .out => #[busMuxMultiRunAt (busMuxMultiRunPack n ws L ins T) T 0]
  | .misco => #[busMuxMultiRunAt (busMuxMultiRunMisc n L ins T) T 0]

def bmmTable (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Array (Option TV))) :=
  (busMuxDrawing n ws L m).blocks.toArray.map (fun v => bmmValue n ws L ins T v.1)

@[simp] theorem bmmTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (bmmTable n ws L m ins T).size = (busMuxDrawing n ws L m).blocks.length := by simp [bmmTable]

theorem bmm_table_get (ins : Array (Array (Option TV))) (T i : ℕ) (key : BM) (p : Prim)
    (hb : (busMuxDrawing n ws L m).blocks[i]? = some (key,p)) :
    (bmmTable n ws L m ins T)[i]! = bmmValue n ws L ins T key := by
  simp [bmmTable,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hb]

theorem bmm_state_get (ins : Array (Array (Option TV))) (T i : ℕ) (key : BM) (p : Prim)
    (hb : (busMuxDrawing n ws L m).blocks[i]? = some (key,p)) :
    ((bmmTable n ws L m ins T).map some)[i]! = some (bmmValue n ws L ins T key) := by
  simp [bmmTable,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hb]

theorem bmm_topological : RunTopological (busMuxDrawing n ws L m) := by
  intro i hi j hj src port hd
  have hi' : i<2*n+ws.length+4+3*bmmExtra m := by simpa using hi
  rcases bmm_index_cases n ws m i hi' with rfl | ⟨k,hk,rfl⟩ | ⟨rfl,rfl⟩ | rfl |
    ⟨k,hk,rfl⟩ | ⟨q,hq,rfl⟩ | ⟨rfl,rfl⟩ | rfl | rfl | ⟨rfl,rfl⟩
  · rw [bmm_runPrim n ws L m _ _ _ (bmm_get_sel n ws L m)] at hj
    simp [Prim.arity] at hj
  · rw [bmm_runPrim n ws L m _ _ _ (bmm_get_data n ws L m k hk)] at hj
    simp [Prim.arity] at hj
  · rw [bmm_runPrim n ws L true _ _ _ (bmm_get_misci n ws L)] at hj
    simp [Prim.arity] at hj
  · rw [bmm_runPrim n ws L m _ _ _ (bmm_get_selector n ws L m)] at hj
    have hz : j=0 := by simpa [busMuxMultiRunSelectorPrim,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_selector] at hd
    omega
  · rw [bmm_runPrim n ws L m _ _ _ (bmm_get_expand n ws L m k hk)] at hj
    have hz : j=0 := by simpa [busMuxMultiRunSplitPrim,debusPrim,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_expand n ws L m k hk] at hd
    omega
  · rw [bmm_runPrim n ws L m _ _ _ (bmm_get_mux n ws L m q hq)] at hj
    have hj' : j<n+1 := hj
    cases j with
    | zero =>
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_mux n ws L m q hq] at hd
      omega
    | succ k =>
      have hk : k<n := by omega
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_mux n ws L m q hq,hk] at hd
      omega
  · rw [bmm_runPrim n ws L true _ _ _ (bmm_get_dmisc n ws L)] at hj
    have hz : j=0 := by simpa [Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_dmisc] at hd
    omega
  · rw [bmm_runPrim n ws L m _ _ _ (bmm_get_pack n ws L m)] at hj
    have hj' : j<ws.length := hj
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_pack,hj'] at hd
    omega
  · rw [bmm_runPrim n ws L m _ _ _ (bmm_get_out n ws L m)] at hj
    have hz : j=0 := by simpa [Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_out] at hd
    omega
  · rw [bmm_runPrim n ws L true _ _ _ (bmm_get_misco n ws L)] at hj
    have hz : j=0 := by simpa [Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_misco] at hd
    omega

private theorem bmm_equation (ins : Array (Array (Option TV))) (T i : ℕ)
    (hi : i < (bmmTable n ws L m ins T).size) (key : BM) (p : Prim)
    (hb : (busMuxDrawing n ws L m).blocks[i]? = some (key,p)) (srcs : List (Array (Option TV)))
    (hin : runInputs (busMuxDrawing n ws L m) T ((bmmTable n ws L m ins T).map some) i = some srcs)
    (hv : bmmValue n ws L ins T key = runBlockStreams ins T p srcs) :
    ∃ srcs, runInputs (busMuxDrawing n ws L m) T ((bmmTable n ws L m ins T).map some) i = some srcs ∧
      (bmmTable n ws L m ins T)[i] = runBlockStreams ins T (runPrim (busMuxDrawing n ws L m) i) srcs := by
  refine ⟨srcs,hin,?_⟩
  rw [← getElem!_pos _ i hi,bmm_table_get n ws L m ins T i key p hb,bmm_runPrim n ws L m i key p hb]
  exact hv

theorem bmm_equations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (busMuxDrawing n ws L m) ins T (bmmTable n ws L m ins T) := by
  intro i hi
  have hi' : i<2*n+ws.length+4+3*bmmExtra m := by simpa using hi
  rcases bmm_index_cases n ws m i hi' with rfl | ⟨k,hk,rfl⟩ | ⟨rfl,rfl⟩ | rfl |
    ⟨k,hk,rfl⟩ | ⟨q,hq,rfl⟩ | ⟨rfl,rfl⟩ | rfl | rfl | ⟨rfl,rfl⟩
  · apply bmm_equation n ws L m ins T _ hi _ _ (bmm_get_sel n ws L m) []
    · simp [runInputs,bmm_runPrim n ws L m _ _ _ (bmm_get_sel n ws L m),Prim.arity]
    · rfl
  · apply bmm_equation n ws L m ins T _ hi _ _ (bmm_get_data n ws L m k hk) []
    · simp [runInputs,bmm_runPrim n ws L m _ _ _ (bmm_get_data n ws L m k hk),Prim.arity]
    · simp [bmmValue,runBlockStreams,busMuxMultiRunInput]
  · apply bmm_equation n ws L true ins T _ hi _ _ (bmm_get_misci n ws L) []
    · simp [runInputs,bmm_runPrim n ws L true _ _ _ (bmm_get_misci n ws L),Prim.arity]
    · simp [bmmValue,runBlockStreams,busMuxMultiRunInput]
  · apply bmm_equation n ws L m ins T _ hi _ _ (bmm_get_selector n ws L m) [busMuxMultiRunInput ins T 0]
    · simp [runInputs,bmm_runPrim n ws L m _ _ _ (bmm_get_selector n ws L m),
        busMuxMultiRunSelectorPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bmm_drivers_selector,bmmTable,bmmValue]
      rfl
    · rfl
  · apply bmm_equation n ws L m ins T _ hi _ _ (bmm_get_expand n ws L m k hk)
      [busMuxMultiRunInput ins T (k+1)]
    · simp [runInputs,bmm_runPrim n ws L m _ _ _ (bmm_get_expand n ws L m k hk),
        busMuxMultiRunSplitPrim,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bmm_drivers_expand n ws L m k hk,bmmTable,bmm_get_data n ws L m k hk,bmmValue]
    · rfl
  · apply bmm_equation n ws L m ins T _ hi _ _ (bmm_get_mux n ws L m q hq)
      (busMuxMultiRunMuxInputs n ws ins T q)
    · let v (j : ℕ) := if j=0 then busMuxMultiRunAt (busMuxMultiRunSelector n ws ins T) T q
          else busMuxMultiRunAt (busMuxMultiRunSplit ws ins T (j-1)) T q
      have hv : (List.range (n+1)).map v = busMuxMultiRunMuxInputs n ws ins T q := by
        simp [v,busMuxMultiRunMuxInputs,List.range_succ_eq_map]
      unfold runInputs
      rw [bmm_runPrim n ws L m _ _ _ (bmm_get_mux n ws L m q hq)]
      simp only [Prim.arity]
      rw [← hv]
      apply bc_mapM_some
      intro j hj
      have hj' : j<n+1 := List.mem_range.mp hj
      cases j with
      | zero =>
        simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_mux n ws L m q hq,
          bmmTable,bmm_get_selector,bmmValue,v,busMuxMultiRunAt]
      | succ k =>
        have hk : k<n := by omega
        simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_mux n ws L m q hq,
          hk,bmmTable,bmm_get_expand n ws L m k hk,bmmValue,v,busMuxMultiRunAt]
    · rfl
  · apply bmm_equation n ws L true ins T _ hi _ _ (bmm_get_dmisc n ws L)
      [busMuxMultiRunInput ins T (n+1)]
    · simp [runInputs,bmm_runPrim n ws L true _ _ _ (bmm_get_dmisc n ws L),
        Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bmm_drivers_dmisc,bmmTable,bmm_get_misci,bmmValue]
    · rfl
  · apply bmm_equation n ws L m ins T _ hi _ _ (bmm_get_pack n ws L m)
      ((List.range ws.length).map fun q => busMuxMultiRunAt (busMuxMultiRunMux n ws L ins T q) T 0)
    · unfold runInputs
      rw [bmm_runPrim n ws L m _ _ _ (bmm_get_pack n ws L m)]
      simp only [bussifyPrim,Prim.arity]
      apply bc_mapM_some
      intro q hq
      have hq' : q<ws.length := List.mem_range.mp hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmm_drivers_pack,hq',
        bmmTable,bmm_get_mux n ws L m q hq',bmmValue,busMuxMultiRunAt]
    · rfl
  · apply bmm_equation n ws L m ins T _ hi _ _ (bmm_get_out n ws L m)
      [busMuxMultiRunAt (busMuxMultiRunPack n ws L ins T) T 0]
    · simp [runInputs,bmm_runPrim n ws L m _ _ _ (bmm_get_out n ws L m),
        Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bmm_drivers_out,bmmTable,bmm_get_pack,bmmValue,busMuxMultiRunAt]
    · rfl
  · apply bmm_equation n ws L true ins T _ hi _ _ (bmm_get_misco n ws L)
      [busMuxMultiRunAt (busMuxMultiRunMisc n L ins T) T 0]
    · simp [runInputs,bmm_runPrim n ws L true _ _ _ (bmm_get_misco n ws L),
        Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bmm_drivers_misco,bmmTable,bmm_get_dmisc,bmmValue,busMuxMultiRunAt]
    · rfl

end Casper.Blocks
