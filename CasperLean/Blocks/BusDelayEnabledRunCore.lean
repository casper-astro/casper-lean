/- One forward scan of the original enabled bus_delay graph. -/
import CasperLean.Blocks.BusDelayEnabledRunStreams
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x∈xs, f x=some (g x)) : xs.mapM f=some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x∈xs, f x=g x) : xs.mapM f=xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem range_get (xs : List (BusDelayV × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.din,1))=xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'; simp [List.getD,List.getElem?_eq_getElem hj']

theorem bdeRun_inputs (ws : List ℕ) (L : ℕ) (m r : Bool) (T : ℕ) (st : RunState)
    (key : BusDelayV) (hk : key∈bdeRunNodes ws m) :
    runInputs (busDelayEnabledDrawing ws L m r) T st (bdeRunIndex ws m key)=
      (bdeRunDeps ws key).mapM (fun d => (st[bdeRunIndex ws m d.1]!).map
        fun outs => bdeRunPort T outs d.2) := by
  unfold runInputs
  rw [bdeRun_runPrim ws L m r key hk,← bdeRun_arity ws L r]
  conv_rhs => rw [← range_get (bdeRunDeps ws key)]
  simp only [List.mapM_map]
  apply mapM_congr_mem
  intro j hj
  have hj' : j<(bdeRunDeps ws key).length := List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bdeRun_runDrivers ws L m r key hk,List.getD,List.getElem?_eq_getElem hj',
    bdeRunPort,bdeRunNone]

theorem bdeRunTable_size (ws : List ℕ) (L : ℕ) (m r : Bool)
    (ins : Array BdeStream) (T : ℕ) :
    (bdeRunTable ws L m r ins T).size=(busDelayEnabledDrawing ws L m r).blocks.length := by
  simp [bdeRunTable]

theorem bdeRunTable_get (ws : List ℕ) (L : ℕ) (m r : Bool)
    (ins : Array BdeStream) (T : ℕ) (key : BusDelayV) (hk : key∈bdeRunNodes ws m) :
    (bdeRunTable ws L m r ins T)[bdeRunIndex ws m key]?=
      some (bdeRunStreams ws L r ins T key) := by
  simp [bdeRunTable,bdeRun_get ws L m r key hk]

theorem bdeRun_topological (ws : List ℕ) (L : ℕ) (m r : Bool) :
    RunTopological (busDelayEnabledDrawing ws L m r) := by
  intro i hi j hj s q hd
  have hiN : i<(bdeRunNodes ws m).length := by simpa [bdeRun_blocks] using hi
  let key := (bdeRunNodes ws m)[i]
  have hk : key∈bdeRunNodes ws m := List.getElem_mem hiN
  have hidx : bdeRunIndex ws m key=i := bdeRun_node_index ws m i hiN
  rw [← hidx,bdeRun_runPrim ws L m r key hk] at hj
  have hjd : j<(bdeRunDeps ws key).length := by rwa [bdeRun_arity ws L r]
  have hb := (bdeRun_before ws m key hk (bdeRunDeps ws key)[j]
    (List.getElem_mem hjd)).2
  rw [← hidx] at hd
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bdeRun_runDrivers ws L m r key hk,Option.getD_some,Array.getElem?_map,
    List.getElem?_toArray,List.getElem?_eq_getElem hjd,Option.map_some,
    Option.some.injEq,Prod.mk.injEq] at hd
  omega

theorem bdeRun_equations (ws : List ℕ) (L : ℕ) (m r : Bool)
    (ins : Array BdeStream) (T : ℕ) :
    RunEquations (busDelayEnabledDrawing ws L m r) ins T (bdeRunTable ws L m r ins T) := by
  intro i hi
  have hiN : i<(bdeRunNodes ws m).length := by
    simpa [bdeRunTable,bdeRun_blocks] using hi
  let key := (bdeRunNodes ws m)[i]
  have hk : key∈bdeRunNodes ws m := List.getElem_mem hiN
  have hidx : bdeRunIndex ws m key=i := bdeRun_node_index ws m i hiN
  have hin : runInputs (busDelayEnabledDrawing ws L m r) T
      ((bdeRunTable ws L m r ins T).map some) i =
      some ((bdeRunDeps ws key).map fun d =>
        bdeRunPort T (bdeRunStreams ws L r ins T d.1) d.2) := by
    rw [← hidx,bdeRun_inputs ws L m r T _ key hk]
    apply mapM_some
    intro d hd
    have hs := (bdeRun_before ws m key hk d hd).1
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bdeRunTable_get ws L m r ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (bdeRunTable ws L m r ins T)[i]=bdeRunStreams ws L r ins T key := by
    simp [bdeRunTable,bdeRun_blocks,key]
  rw [hval,← hidx,bdeRun_runPrim ws L m r key hk]
  exact bdeRunStreams_equation ws L r ins T key

/-- The original creation order fills every node in one actual forward scan. -/
theorem bdeRun_schedule (ws : List ℕ) (L : ℕ) (m r : Bool)
    (ins : Array BdeStream) (T : ℕ) :
    runSchedule (busDelayEnabledDrawing ws L m r) ins T=(bdeRunTable ws L m r ins T).map some := by
  let table := bdeRunTable ws L m r ins T
  let states : ℕ → RunState := fun k =>
    if k=0 then Array.replicate (busDelayEnabledDrawing ws L m r).blocks.length none else table.map some
  have hsize : table.size=(busDelayEnabledDrawing ws L m r).blocks.length := bdeRunTable_size ws L m r ins T
  have hn : 0<(busDelayEnabledDrawing ws L m r).blocks.length := by
    simp [bdeRun_blocks,bdeRun_length]
  have h := runSchedule_of_scans (busDelayEnabledDrawing ws L m r) ins T 1 states (by omega)
    (by simp [states])
    (by intro k hk
        have hz : k=0 := by omega
        subst k
        simpa [states] using runScan_of_topological (busDelayEnabledDrawing ws L m r) ins T table hsize
          (bdeRun_topological ws L m r) (bdeRun_equations ws L m r ins T) hn)
    (by simp [states,hsize])
    (by intro i hi
        change ((table.map some)[i]!).isSome=true
        rw [getElem!_pos _ i (by simpa [hsize] using hi)]
        simp)
  simpa [states,table] using h

end Casper.Blocks
