/- Four scans of the source-ordered synchronous distributed FFT-stage graph. -/
import CasperLean.Blocks.FftStageNSyncDistStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert
variable (c : FftStageNSyncDistContext)

private theorem fsd_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem fsd_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem fsd_range_get (xs : List (FSN × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.in1,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem fsdRaw_inputs (T : ℕ) (st : RunState) (key : FSN) (hk : key∈fsdNodes) :
    runInputs (fsdRaw c) T st (fsdIndex key) =
      (fsdDeps key).mapM (fun v => (st[fsdIndex v.1]!).map fun o => fsdAt o T (v.2-1)) := by
  unfold runInputs
  rw [fsdRaw_runPrim c key hk,← fsdDeps_length c key hk]
  conv_rhs => rw [← fsd_range_get (fsdDeps key)]
  simp only [List.mapM_map]
  apply fsd_mapM_congr_mem
  intro j hj
  have hj' : j<(fsdDeps key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    fsdRaw_runDrivers c key hk,List.getD,List.getElem?_eq_getElem hj',fsdAt,fsdNone]

def fsdTable (ins : Array FSDStream) (T : ℕ) : CORTable :=
  fsdNodes.toArray.map (fsdValue c ins T)

@[simp] theorem fsdTable_size (ins : Array FSDStream) (T : ℕ) : (fsdTable c ins T).size=25 := by
  simp [fsdTable]

theorem fsdTable_get (ins : Array FSDStream) (T : ℕ) (key : FSN) (hk : key∈fsdNodes) :
    (fsdTable c ins T)[fsdIndex key]? = some (fsdValue c ins T key) := by
  simp [fsdTable,fsdIndex_node key hk]

theorem fsdNode_index (i : ℕ) (hi : i<fsdNodes.length) : fsdIndex fsdNodes[i]=i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) fsdIndex_get
  simpa [List.getElem?_eq_getElem hi,show i<25 by simpa using hi] using h

theorem fsdEquations (ins : Array FSDStream) (T : ℕ) : RunEquations (fsdRaw c) ins T (fsdTable c ins T) := by
  intro i hi
  have hiN : i<fsdNodes.length := by simpa [fsdTable] using hi
  let key := fsdNodes[i]
  have hk : key∈fsdNodes := List.getElem_mem hiN
  have hidx : fsdIndex key = i := fsdNode_index i hiN
  have hin : runInputs (fsdRaw c) T ((fsdTable c ins T).map some) i =
      some ((fsdDeps key).map fun v => fsdAt (fsdValue c ins T v.1) T (v.2-1)) := by
    rw [← hidx,fsdRaw_inputs c T _ key hk]
    apply fsd_mapM_some
    intro v hv
    have hs := fsdDeps_mem key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,fsdTable_get c ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (fsdTable c ins T)[i] = fsdValue c ins T key := by simp [fsdTable,key]
  rw [hval,← hidx,fsdRaw_runPrim c key hk]
  exact fsdValue_equation c ins T key hk

/-- Exact scan numbers: later din2, then commutating muxes, then later dmux1. -/
def fsdRank : FSN → ℕ
  | .delay0 => 1
  | .mux1 | .mux0 | .dmux0 | .dmux1 => 2
  | .delay1 | .butterfly | .logical1 | .out1 | .out2 | .ofOut | .syncOut => 3
  | _ => 0

def fsdRankAt (i : ℕ) : ℕ := fsdRank (fsdNodes[i]?.getD .in1)

@[simp] theorem fsdRankAt_index (key : FSN) (hk : key∈fsdNodes) :
    fsdRankAt (fsdIndex key) = fsdRank key := by simp [fsdRankAt,fsdIndex_node key hk]

theorem fsdDeps_ready (key : FSN) (hk : key∈fsdNodes) (v : FSN × ℕ) (hv : v∈fsdDeps key) :
    fsdRank v.1<fsdRank key ∨ (fsdRank v.1=fsdRank key ∧ fsdIndex v.1<fsdIndex key) := by
  cases key <;> simp [fsdNodes,fsdDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl | rfl <;> simp [fsdRank,fsdIndex]

def fsdBlocker : FSN → FSN × ℕ
  | .delay0 => (.din2,1) | .mux1 | .mux0 => (.delay0,1) | .dmux0 => (.mux0,1)
  | .dmux1 => (.mux1,1) | .delay1 => (.dmux1,1) | .butterfly => (.delay1,1)
  | .logical1 => (.butterfly,3) | .out1 => (.butterfly,1) | .out2 => (.butterfly,2)
  | .syncOut => (.butterfly,4) | .ofOut => (.logical1,1) | _ => (.in1,1)

theorem fsdBlocker_spec (key : FSN) (hk : key∈fsdNodes) (pass : ℕ) (hr : pass<fsdRank key) :
    fsdBlocker key∈fsdDeps key ∧ ¬(fsdRank (fsdBlocker key).1<pass ∨
      (fsdRank (fsdBlocker key).1=pass ∧ fsdIndex (fsdBlocker key).1<fsdIndex key)) := by
  cases key <;> simp [fsdNodes,fsdRank] at hk hr
  all_goals have hp : pass<3 := by omega
  all_goals interval_cases pass <;> simp_all [fsdBlocker,fsdDeps,fsdRank,fsdIndex]

private theorem fsd_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x∈xs) (hf : f x=none) : xs.mapM f=none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · simp [ih hx]

theorem fsd_ready (ins : Array FSDStream) (T pass i : ℕ)
    (hi : i<(fsdTable c ins T).size) (hr : fsdRankAt i=pass) :
    runInputs (fsdRaw c) T (corMask (fsdTable c ins T) fsdRankAt pass i) i =
      runInputs (fsdRaw c) T ((fsdTable c ins T).map some) i := by
  have hiN : i<fsdNodes.length := by simpa [fsdTable] using hi
  let key := fsdNodes[i]
  have hk : key∈fsdNodes := List.getElem_mem hiN
  have hidx : fsdIndex key=i := fsdNode_index i hiN
  rw [← hidx,fsdRankAt_index key hk] at hr
  rw [← hidx,fsdRaw_inputs c T _ key hk,fsdRaw_inputs c T _ key hk]
  apply fsd_mapM_congr_mem
  intro v hv
  have hs := fsdDeps_mem key hk v hv
  have hready : corReady fsdRankAt pass (fsdIndex key) (fsdIndex v.1) := by
    simpa [corReady,fsdRankAt_index v.1 hs,← hr] using fsdDeps_ready key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,fsdTable_get c ins T _ hs]

theorem fsd_blocked (ins : Array FSDStream) (T pass i : ℕ)
    (hi : i<(fsdTable c ins T).size) (hr : pass<fsdRankAt i) :
    runInputs (fsdRaw c) T (corMask (fsdTable c ins T) fsdRankAt pass i) i = none := by
  have hiN : i<fsdNodes.length := by simpa [fsdTable] using hi
  let key := fsdNodes[i]
  have hk : key∈fsdNodes := List.getElem_mem hiN
  have hidx : fsdIndex key=i := fsdNode_index i hiN
  rw [← hidx,fsdRankAt_index key hk] at hr
  rw [← hidx,fsdRaw_inputs c T _ key hk]
  have hspec := fsdBlocker_spec key hk pass hr
  have hs := fsdDeps_mem key hk _ hspec.1
  apply fsd_mapM_none _ _ (fsdBlocker key) hspec.1
  have hn : ¬corReady fsdRankAt pass (fsdIndex key) (fsdIndex (fsdBlocker key).1) := by
    simpa [corReady,fsdRankAt_index _ hs] using hspec.2
  simp [corMask_get,hn]

theorem fsdRank_bound (key : FSN) : fsdRank key<4 := by unfold fsdRank; split <;> omega

theorem fsd_complete (ins : Array FSDStream) (T : ℕ) :
    corMask (fsdTable c ins T) fsdRankAt 4 0 = (fsdTable c ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : fsdRankAt i<4 := fsdRank_bound _
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr,true_or,ite_true]

theorem fsd_changed (ins : Array FSDStream) (T pass : ℕ) (hp : pass<4) :
    corChanged fsdRankAt pass (fsdTable c ins T).size=true := by
  apply decide_eq_true
  interval_cases pass
  · exact ⟨0,by simp,by rfl⟩
  · exact ⟨13,by simp,by rfl⟩
  · exact ⟨9,by simp,by rfl⟩
  · exact ⟨15,by simp,by rfl⟩

theorem fsdSchedule (ins : Array FSDStream) (T : ℕ) :
    runSchedule (fsdRaw c) ins T = (fsdTable c ins T).map some := by
  let table := fsdTable c ins T
  let states := fun pass => corMask table fsdRankAt pass 0
  have hs : table.size=(fsdRaw c).blocks.length := by simp [table,fsdRaw]
  have hl : (fsdRaw c).blocks.length=25 := by simp [fsdRaw]
  have h := runSchedule_of_scans (fsdRaw c) ins T 4 states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (fsdRaw c) ins T table fsdRankAt pass hs
        (fsdEquations c ins T) (fsd_ready c ins T pass) (fsd_blocked c ins T pass)
      have hchanged : corChanged fsdRankAt pass 25=true := by
        simpa using fsd_changed c ins T pass hp
      rw [h]
      simp [states,table,hchanged])
    (by
      change (corMask table fsdRankAt 4 0).size=(fsdRaw c).blocks.length
      rw [show corMask table fsdRankAt 4 0=table.map some from fsd_complete c ins T]
      simp [table,hl])
    (by
      intro i hi
      have hi25 : i<25 := by simpa [hl] using hi
      have hib : i<(fsdTable c ins T).size := by simpa using hi25
      change ((corMask table fsdRankAt 4 0)[i]!).isSome=true
      rw [show corMask table fsdRankAt 4 0=table.map some from fsd_complete c ins T]
      simp [table,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hib])
  simpa [states,table,fsd_complete c ins T] using h

end Casper.Blocks
