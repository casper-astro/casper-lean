/- One forward scan of the actual banked RAM graph, with arbitrary optional streams. -/
import CasperLean.Blocks.BusSinglePortRamInitStreams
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

theorem busSpramInitRaw_inputs (p : BusSinglePortRamZeroP) (word : ℕ) (init : ℕ → Ty → List ℕ) (T : ℕ) (st : RunState)
    (key : BSR) (hk : key∈busSpramZeroNodes p word) :
    runInputs (busSpramInitRaw p word init) T st (busSpramZeroIndex p word key)=
      (busSpramZeroDeps p word key).mapM (fun d => (st[busSpramZeroIndex p word d.1]!).map
        fun outs => busSpramZeroPort T outs d.2) := by
  unfold runInputs
  rw [busSpramInitRaw_runPrim p word init key hk,busSpramInitPrim_arity,← busSpramZeroDeps_arity]
  conv_rhs => rw [← range_get (busSpramZeroDeps p word key)]
  simp only [List.mapM_map]
  apply mapM_congr_mem
  intro j hj
  have hj' : j<(busSpramZeroDeps p word key).length := List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    busSpramInitRaw_runDrivers p word init key hk,List.getD,List.getElem?_eq_getElem hj',
    busSpramZeroPort,busSpramZeroNone]

theorem busSpramInitTable_size (p : BusSinglePortRamZeroP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array BszStream) (T : ℕ) :
    (busSpramInitTable p word init ins T).size=(busSpramInitRaw p word init).blocks.length := by
  simp [busSpramInitTable]

theorem busSpramInitTable_get (p : BusSinglePortRamZeroP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array BszStream) (T : ℕ) (key : BSR) (hk : key∈busSpramZeroNodes p word) :
    (busSpramInitTable p word init ins T)[busSpramZeroIndex p word key]?=
      some (busSpramInitStreams p word init ins T key) := by
  simp [busSpramInitTable,busSpramInitRaw_get p word init key hk]

theorem busSpramInit_topological (p : BusSinglePortRamZeroP) (word : ℕ) (init : ℕ → Ty → List ℕ) :
    RunTopological (busSpramInitRaw p word init) := by
  intro i hi j hj s q hd
  have hiN : i<(busSpramZeroNodes p word).length := by simpa [busSpramInitRaw] using hi
  let key := (busSpramZeroNodes p word)[i]
  have hk : key∈busSpramZeroNodes p word := List.getElem_mem hiN
  have hidx : busSpramZeroIndex p word key=i := busSpramZeroNode_index p word i hiN
  rw [← hidx,busSpramInitRaw_runPrim p word init key hk] at hj
  have hjd : j<(busSpramZeroDeps p word key).length := by
    rw [busSpramZeroDeps_arity]
    simpa only [busSpramInitPrim_arity] using hj
  have hb := (busSpramZeroDeps_before p word key hk (busSpramZeroDeps p word key)[j]
    (List.getElem_mem hjd)).2
  rw [← hidx] at hd
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    busSpramInitRaw_runDrivers p word init key hk,Option.getD_some,Array.getElem?_map,
    List.getElem?_toArray,List.getElem?_eq_getElem hjd,Option.map_some,
    Option.some.injEq,Prod.mk.injEq] at hd
  omega

theorem busSpramInit_equations (p : BusSinglePortRamZeroP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array BszStream) (T : ℕ) :
    RunEquations (busSpramInitRaw p word init) ins T (busSpramInitTable p word init ins T) := by
  intro i hi
  have hiN : i<(busSpramZeroNodes p word).length := by
    simpa [busSpramInitTable,busSpramInitRaw] using hi
  let key := (busSpramZeroNodes p word)[i]
  have hk : key∈busSpramZeroNodes p word := List.getElem_mem hiN
  have hidx : busSpramZeroIndex p word key=i := busSpramZeroNode_index p word i hiN
  have hin : runInputs (busSpramInitRaw p word init) T
      ((busSpramInitTable p word init ins T).map some) i =
      some ((busSpramZeroDeps p word key).map fun d =>
        busSpramZeroPort T (busSpramInitStreams p word init ins T d.1) d.2) := by
    rw [← hidx,busSpramInitRaw_inputs p word init T _ key hk]
    apply mapM_some
    intro d hd
    have hs := (busSpramZeroDeps_before p word key hk d hd).1
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,busSpramInitTable_get p word init ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (busSpramInitTable p word init ins T)[i]=busSpramInitStreams p word init ins T key := by
    simp [busSpramInitTable,busSpramInitRaw,key]
  rw [hval,← hidx,busSpramInitRaw_runPrim p word init key hk]
  exact busSpramInitStreams_equation p word init ins T key

/-- The original creation order fills every node in one actual forward scan. -/
theorem busSpramInit_schedule (p : BusSinglePortRamZeroP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array BszStream) (T : ℕ) :
    runSchedule (busSpramInitRaw p word init) ins T=(busSpramInitTable p word init ins T).map some := by
  let table := busSpramInitTable p word init ins T
  let states : ℕ → RunState := fun k =>
    if k=0 then Array.replicate (busSpramInitRaw p word init).blocks.length none else table.map some
  have hsize : table.size=(busSpramInitRaw p word init).blocks.length := busSpramInitTable_size p word init ins T
  have hn : 0<(busSpramInitRaw p word init).blocks.length := by
    simp [busSpramInitRaw,busSpramZeroNodes_length]
  have h := runSchedule_of_scans (busSpramInitRaw p word init) ins T 1 states (by omega)
    (by simp [states])
    (by intro k hk
        have hz : k=0 := by omega
        subst k
        simpa [states] using runScan_of_topological (busSpramInitRaw p word init) ins T table hsize
          (busSpramInit_topological p word init) (busSpramInit_equations p word init ins T) hn)
    (by simp [states,hsize])
    (by intro i hi
        change ((table.map some)[i]!).isSome=true
        rw [getElem!_pos _ i (by simpa [hsize] using hi)]
        simp)
  simpa [states,table] using h

end Casper.Blocks
