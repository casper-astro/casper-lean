/- One forward scan of the actual banked RAM graph, with arbitrary optional streams. -/
import CasperLean.Blocks.BusSinglePortRamZeroIndex
import CasperLean.Blocks.BusSinglePortRamZeroEquations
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

private theorem range_get (xs : List (BSR × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.addr,1))=xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'; simp [List.getD,List.getElem?_eq_getElem hj']

theorem busSpramZeroRaw_inputs (p : BusSinglePortRamZeroP) (word T : ℕ) (st : RunState)
    (key : BSR) (hk : key∈busSpramZeroNodes p word) :
    runInputs (busSpramZeroRaw p word) T st (busSpramZeroIndex p word key)=
      (busSpramZeroDeps p word key).mapM (fun d => (st[busSpramZeroIndex p word d.1]!).map
        fun outs => busSpramZeroPort T outs d.2) := by
  unfold runInputs
  rw [busSpramZeroRaw_runPrim p word key hk,← busSpramZeroDeps_arity]
  conv_rhs => rw [← range_get (busSpramZeroDeps p word key)]
  simp only [List.mapM_map]
  apply mapM_congr_mem
  intro j hj
  have hj' : j<(busSpramZeroDeps p word key).length := List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    busSpramZeroRaw_runDrivers p word key hk,List.getD,List.getElem?_eq_getElem hj',
    busSpramZeroPort,busSpramZeroNone]

theorem busSpramZeroTable_size (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) :
    (busSpramZeroTable p word ins T).size=(busSpramZeroRaw p word).blocks.length := by
  simp [busSpramZeroTable]

theorem busSpramZeroTable_get (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) (key : BSR) (hk : key∈busSpramZeroNodes p word) :
    (busSpramZeroTable p word ins T)[busSpramZeroIndex p word key]?=
      some (busSpramZeroStreams p word ins T key) := by
  simp [busSpramZeroTable,busSpramZeroRaw_get p word key hk]

theorem busSpramZero_topological (p : BusSinglePortRamZeroP) (word : ℕ) :
    RunTopological (busSpramZeroRaw p word) := by
  intro i hi j hj s q hd
  have hiN : i<(busSpramZeroNodes p word).length := by simpa [busSpramZeroRaw] using hi
  let key := (busSpramZeroNodes p word)[i]
  have hk : key∈busSpramZeroNodes p word := List.getElem_mem hiN
  have hidx : busSpramZeroIndex p word key=i := busSpramZeroNode_index p word i hiN
  rw [← hidx,busSpramZeroRaw_runPrim p word key hk] at hj
  have hjd : j<(busSpramZeroDeps p word key).length := by rwa [busSpramZeroDeps_arity]
  have hb := (busSpramZeroDeps_before p word key hk (busSpramZeroDeps p word key)[j]
    (List.getElem_mem hjd)).2
  rw [← hidx] at hd
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    busSpramZeroRaw_runDrivers p word key hk,Option.getD_some,Array.getElem?_map,
    List.getElem?_toArray,List.getElem?_eq_getElem hjd,Option.map_some,
    Option.some.injEq,Prod.mk.injEq] at hd
  omega

theorem busSpramZero_equations (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) :
    RunEquations (busSpramZeroRaw p word) ins T (busSpramZeroTable p word ins T) := by
  intro i hi
  have hiN : i<(busSpramZeroNodes p word).length := by
    simpa [busSpramZeroTable,busSpramZeroRaw] using hi
  let key := (busSpramZeroNodes p word)[i]
  have hk : key∈busSpramZeroNodes p word := List.getElem_mem hiN
  have hidx : busSpramZeroIndex p word key=i := busSpramZeroNode_index p word i hiN
  have hin : runInputs (busSpramZeroRaw p word) T
      ((busSpramZeroTable p word ins T).map some) i =
      some ((busSpramZeroDeps p word key).map fun d =>
        busSpramZeroPort T (busSpramZeroStreams p word ins T d.1) d.2) := by
    rw [← hidx,busSpramZeroRaw_inputs p word T _ key hk]
    apply mapM_some
    intro d hd
    have hs := (busSpramZeroDeps_before p word key hk d hd).1
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,busSpramZeroTable_get p word ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (busSpramZeroTable p word ins T)[i]=busSpramZeroStreams p word ins T key := by
    simp [busSpramZeroTable,busSpramZeroRaw,key]
  rw [hval,← hidx,busSpramZeroRaw_runPrim p word key hk]
  exact busSpramZeroStreams_equation p word ins T key

/-- The original creation order fills every node in one actual forward scan. -/
theorem busSpramZero_schedule (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) :
    runSchedule (busSpramZeroRaw p word) ins T=(busSpramZeroTable p word ins T).map some := by
  let table := busSpramZeroTable p word ins T
  let states : ℕ → RunState := fun k =>
    if k=0 then Array.replicate (busSpramZeroRaw p word).blocks.length none else table.map some
  have hsize : table.size=(busSpramZeroRaw p word).blocks.length := busSpramZeroTable_size p word ins T
  have hn : 0<(busSpramZeroRaw p word).blocks.length := by
    simp [busSpramZeroRaw,busSpramZeroNodes_length]
  have h := runSchedule_of_scans (busSpramZeroRaw p word) ins T 1 states (by omega)
    (by simp [states])
    (by intro k hk
        have hz : k=0 := by omega
        subst k
        simpa [states] using runScan_of_topological (busSpramZeroRaw p word) ins T table hsize
          (busSpramZero_topological p word) (busSpramZero_equations p word ins T) hn)
    (by simp [states,hsize])
    (by intro i hi
        change ((table.map some)[i]!).isSome=true
        rw [getElem!_pos _ i (by simpa [hsize] using hi)]
        simp)
  simpa [states,table] using h

end Casper.Blocks
