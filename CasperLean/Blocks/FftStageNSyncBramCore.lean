/- Three scans of the source-ordered synchronous distributed FFT-stage graph. -/
import CasperLean.Blocks.FftStageNSyncBramStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert
variable (c : FftStageNSyncBramContext)

private theorem fsb_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem fsb_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem fsb_range_get (xs : List (FSN × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.in1,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem fsbRaw_inputs (T : ℕ) (st : RunState) (key : FSN) (hk : key∈fsbNodes) :
    runInputs (fsbRaw c) T st (fsbIndex key) =
      (fsbDeps key).mapM (fun v => (st[fsbIndex v.1]!).map fun o => fsbAt o T (v.2-1)) := by
  unfold runInputs
  rw [fsbRaw_runPrim c key hk,← fsbDeps_length c key hk]
  conv_rhs => rw [← fsb_range_get (fsbDeps key)]
  simp only [List.mapM_map]
  apply fsb_mapM_congr_mem
  intro j hj
  have hj' : j<(fsbDeps key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    fsbRaw_runDrivers c key hk,List.getD,List.getElem?_eq_getElem hj',fsbAt,fsbNone]

def fsbTable (ins : Array FSBStream) (T : ℕ) : CORTable :=
  fsbNodes.toArray.map (fsbValue c ins T)

@[simp] theorem fsbTable_size (ins : Array FSBStream) (T : ℕ) : (fsbTable c ins T).size=29 := by
  simp [fsbTable]

theorem fsbTable_get (ins : Array FSBStream) (T : ℕ) (key : FSN) (hk : key∈fsbNodes) :
    (fsbTable c ins T)[fsbIndex key]? = some (fsbValue c ins T key) := by
  simp [fsbTable,fsbIndex_node key hk]

theorem fsbNode_index (i : ℕ) (hi : i<fsbNodes.length) : fsbIndex fsbNodes[i]=i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) fsbIndex_get
  simpa [List.getElem?_eq_getElem hi,show i<29 by simpa using hi] using h

theorem fsbEquations (ins : Array FSBStream) (T : ℕ) : RunEquations (fsbRaw c) ins T (fsbTable c ins T) := by
  intro i hi
  have hiN : i<fsbNodes.length := by simpa [fsbTable] using hi
  let key := fsbNodes[i]
  have hk : key∈fsbNodes := List.getElem_mem hiN
  have hidx : fsbIndex key = i := fsbNode_index i hiN
  have hin : runInputs (fsbRaw c) T ((fsbTable c ins T).map some) i =
      some ((fsbDeps key).map fun v => fsbAt (fsbValue c ins T v.1) T (v.2-1)) := by
    rw [← hidx,fsbRaw_inputs c T _ key hk]
    apply fsb_mapM_some
    intro v hv
    have hs := fsbDeps_mem key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,fsbTable_get c ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (fsbTable c ins T)[i] = fsbValue c ins T key := by simp [fsbTable,key]
  rw [hval,← hidx,fsbRaw_runPrim c key hk]
  exact fsbValue_equation c ins T key hk

/-- Two later BRAM constants force the first RAM to wait; its mux consumers follow. -/
def fsbRank : FSN → ℕ
  | .counter | .slice1 | .dsync1 | .delay0 | .syncDelay => 1
  | .mux1 | .mux0 | .dmux0 | .delay1 | .butterfly | .logical1 | .out1 | .out2 | .ofOut | .syncOut => 2
  | _ => 0

def fsbRankAt (i : ℕ) : ℕ := fsbRank (fsbNodes[i]?.getD .in1)

@[simp] theorem fsbRankAt_index (key : FSN) (hk : key∈fsbNodes) :
    fsbRankAt (fsbIndex key) = fsbRank key := by simp [fsbRankAt,fsbIndex_node key hk]

theorem fsbDeps_ready (key : FSN) (hk : key∈fsbNodes) (v : FSN × ℕ) (hv : v∈fsbDeps key) :
    fsbRank v.1<fsbRank key ∨ (fsbRank v.1=fsbRank key ∧ fsbIndex v.1<fsbIndex key) := by
  cases key <;> simp [fsbNodes,fsbDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl | rfl <;> simp [fsbRank,fsbIndex]

def fsbBlocker : FSN → FSN × ℕ
  | .counter | .dsync1 => (.dsync2,1) | .slice1 => (.counter,1) | .delay0 => (.we0,1)
  | .syncDelay => (.dsync1,1) | .mux1 | .mux0 => (.delay0,1) | .dmux0 => (.mux0,1)
  | .delay1 => (.mux1,1) | .butterfly => (.delay1,1)
  | .logical1 => (.butterfly,3) | .out1 => (.butterfly,1) | .out2 => (.butterfly,2)
  | .syncOut => (.butterfly,4) | .ofOut => (.logical1,1) | _ => (.in1,1)

theorem fsbBlocker_spec (key : FSN) (hk : key∈fsbNodes) (pass : ℕ) (hr : pass<fsbRank key) :
    fsbBlocker key∈fsbDeps key ∧ ¬(fsbRank (fsbBlocker key).1<pass ∨
      (fsbRank (fsbBlocker key).1=pass ∧ fsbIndex (fsbBlocker key).1<fsbIndex key)) := by
  cases key <;> simp [fsbNodes,fsbRank] at hk hr
  all_goals have hp : pass<2 := by omega
  all_goals interval_cases pass <;> simp_all [fsbBlocker,fsbDeps,fsbRank,fsbIndex]

private theorem fsb_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x∈xs) (hf : f x=none) : xs.mapM f=none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · simp [ih hx]

theorem fsb_ready (ins : Array FSBStream) (T pass i : ℕ)
    (hi : i<(fsbTable c ins T).size) (hr : fsbRankAt i=pass) :
    runInputs (fsbRaw c) T (corMask (fsbTable c ins T) fsbRankAt pass i) i =
      runInputs (fsbRaw c) T ((fsbTable c ins T).map some) i := by
  have hiN : i<fsbNodes.length := by simpa [fsbTable] using hi
  let key := fsbNodes[i]
  have hk : key∈fsbNodes := List.getElem_mem hiN
  have hidx : fsbIndex key=i := fsbNode_index i hiN
  rw [← hidx,fsbRankAt_index key hk] at hr
  rw [← hidx,fsbRaw_inputs c T _ key hk,fsbRaw_inputs c T _ key hk]
  apply fsb_mapM_congr_mem
  intro v hv
  have hs := fsbDeps_mem key hk v hv
  have hready : corReady fsbRankAt pass (fsbIndex key) (fsbIndex v.1) := by
    simpa [corReady,fsbRankAt_index v.1 hs,← hr] using fsbDeps_ready key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,fsbTable_get c ins T _ hs]

theorem fsb_blocked (ins : Array FSBStream) (T pass i : ℕ)
    (hi : i<(fsbTable c ins T).size) (hr : pass<fsbRankAt i) :
    runInputs (fsbRaw c) T (corMask (fsbTable c ins T) fsbRankAt pass i) i = none := by
  have hiN : i<fsbNodes.length := by simpa [fsbTable] using hi
  let key := fsbNodes[i]
  have hk : key∈fsbNodes := List.getElem_mem hiN
  have hidx : fsbIndex key=i := fsbNode_index i hiN
  rw [← hidx,fsbRankAt_index key hk] at hr
  rw [← hidx,fsbRaw_inputs c T _ key hk]
  have hspec := fsbBlocker_spec key hk pass hr
  have hs := fsbDeps_mem key hk _ hspec.1
  apply fsb_mapM_none _ _ (fsbBlocker key) hspec.1
  have hn : ¬corReady fsbRankAt pass (fsbIndex key) (fsbIndex (fsbBlocker key).1) := by
    simpa [corReady,fsbRankAt_index _ hs] using hspec.2
  simp [corMask_get,hn]

theorem fsbRank_bound (key : FSN) : fsbRank key<3 := by unfold fsbRank; split <;> omega

theorem fsb_complete (ins : Array FSBStream) (T : ℕ) :
    corMask (fsbTable c ins T) fsbRankAt 3 0 = (fsbTable c ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : fsbRankAt i<3 := fsbRank_bound _
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr,true_or,ite_true]

theorem fsb_changed (ins : Array FSBStream) (T pass : ℕ) (hp : pass<3) :
    corChanged fsbRankAt pass (fsbTable c ins T).size=true := by
  apply decide_eq_true
  interval_cases pass
  · exact ⟨0,by simp,by rfl⟩
  · exact ⟨7,by simp,by rfl⟩
  · exact ⟨9,by simp,by rfl⟩

theorem fsbSchedule (ins : Array FSBStream) (T : ℕ) :
    runSchedule (fsbRaw c) ins T = (fsbTable c ins T).map some := by
  let table := fsbTable c ins T
  let states := fun pass => corMask table fsbRankAt pass 0
  have hs : table.size=(fsbRaw c).blocks.length := by simp [table,fsbRaw]
  have hl : (fsbRaw c).blocks.length=29 := by simp [fsbRaw]
  have h := runSchedule_of_scans (fsbRaw c) ins T 3 states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (fsbRaw c) ins T table fsbRankAt pass hs
        (fsbEquations c ins T) (fsb_ready c ins T pass) (fsb_blocked c ins T pass)
      have hchanged : corChanged fsbRankAt pass 29=true := by
        simpa using fsb_changed c ins T pass hp
      rw [h]
      simp [states,table,hchanged])
    (by
      change (corMask table fsbRankAt 3 0).size=(fsbRaw c).blocks.length
      rw [show corMask table fsbRankAt 3 0=table.map some from fsb_complete c ins T]
      simp [table,hl])
    (by
      intro i hi
      have hi29 : i<29 := by simpa [hl] using hi
      have hib : i<(fsbTable c ins T).size := by simpa using hi29
      change ((corMask table fsbRankAt 3 0)[i]!).isSome=true
      rw [show corMask table fsbRankAt 3 0=table.map some from fsb_complete c ins T]
      simp [table,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hib])
  simpa [states,table,fsb_complete c ins T] using h

end Casper.Blocks
