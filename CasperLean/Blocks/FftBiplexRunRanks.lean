/- Source creation-order ranks of the wrapper's three real scheduler passes. -/
import CasperLean.Blocks.FftBiplexRunEquations
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def fbrKeyRank : FftBiplexV → ℕ
  | .sync | .shift | .en | .dataIn .. => 0
  | .evenBus | .oddBus | .core | .unscrambler => 1
  | _ => 2

def fbrRank (p : FftBiplexP) (i : ℕ) : ℕ :=
  ((fbrKeys p)[i]?).map fbrKeyRank |>.getD 0

@[simp] theorem fbrRank_index (p : FftBiplexP) (key : FftBiplexV)
    (hk : key∈fbrKeys p) : fbrRank p (fbrIndex p key)=fbrKeyRank key := by
  simp [fbrRank,fbrKeys_index p key hk]

theorem fbrRank_bound (p : FftBiplexP) (i : ℕ) : fbrRank p i≤2 := by
  unfold fbrRank
  cases h : (fbrKeys p)[i]? with
  | none => simp
  | some key => cases key <;> simp [fbrKeyRank]

/-- An input dependency is earlier in rank, or earlier in the same scan. -/
theorem fbrEdge_ready (p : FftBiplexP) (key : FftBiplexV)
    (hk : key∈fbrKeys p) (d : FftBiplexV × ℕ) (hd : d∈fbrInputs p key) :
    fbrKeyRank d.1 < fbrKeyRank key ∨
      (fbrKeyRank d.1 = fbrKeyRank key ∧ fbrIndex p d.1<fbrIndex p key) := by
  cases key with
  | evenBus | oddBus =>
    simp only [fbrInputs,fbrBusDeps,List.mem_map] at hd
    obtain ⟨j,hj,he⟩ := hd
    rw [←he]
    simp [fbrKeyRank]
  | dataOut s n =>
    simp [fbrInputs,fbrDeps] at hd
    subst d
    by_cases he : (s*(2*p.nInputs)+n)%2=0
    all_goals simp [fbrKeyRank,fbrIndex,he,fbrPrefix]
    all_goals cases p.async <;> simp <;> omega
  | core =>
    cases hp : p.async <;> simp [fbrInputs,fbrDeps,hp] at hd
    all_goals rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals simp [fbrKeyRank,fbrIndex,fbrPrefix,hp]
    all_goals omega
  | unscrambler =>
    cases hp : p.async <;> simp [fbrInputs,fbrDeps,hp] at hd
    all_goals rcases hd with rfl | rfl | rfl | rfl
    all_goals simp [fbrKeyRank,fbrIndex,fbrPrefix,hp]
  | _ =>
    cases hp : p.async <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hk
    all_goals simp [fbrInputs,fbrDeps] at hd
    all_goals simp_all [fbrKeyRank,fbrIndex,fbrPrefix]

/-- A source dependency that prevents a later-rank node from running early. -/
def fbrWait (p : FftBiplexP) : FftBiplexV → FftBiplexV × ℕ
  | .evenBus => (.dataIn 0 0,1) | .oddBus => (.dataIn 0 1,1)
  | .evenSplit => (.unscrambler,1) | .oddSplit => (.unscrambler,2)
  | .syncOut => (.unscrambler,3) | .overflow => (.core,4) | .valid => (.unscrambler,4)
  | .dataOut s n =>
      let k := s*(2*p.nInputs)+n
      (if k%2=0 then .evenSplit else .oddSplit,k/2+1)
  | .core => (.evenBus,1) | .unscrambler => (.core,2)
  | _ => (.sync,1)

theorem fbrWait_mem (p : FftBiplexP) (key : FftBiplexV) (pass : ℕ)
    (hk : key∈fbrKeys p) (hb : 0<fftBiplexBusNum p)
    (hr : pass<fbrKeyRank key) : fbrWait p key∈fbrInputs p key := by
  cases key with
  | evenBus =>
    change (.dataIn 0 0,1) ∈ fbrBusDeps p false
    apply List.mem_map.mpr
    refine ⟨0,List.mem_range.mpr hb,?_⟩
    simp [fbrBusSource]
  | oddBus =>
    change (.dataIn 0 1,1) ∈ fbrBusDeps p true
    apply List.mem_map.mpr
    refine ⟨0,List.mem_range.mpr hb,?_⟩
    simp [fbrBusSource]
  | _ =>
    cases hp : p.async <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hk
    all_goals simp [fbrKeyRank] at hr
    all_goals simp [fbrWait,fbrInputs,fbrDeps,hp]

theorem fbrWait_notReady (p : FftBiplexP) (key : FftBiplexV) (pass : ℕ)
    (hk : key∈fbrKeys p) (hb : 0<fftBiplexBusNum p)
    (hr : pass<fbrKeyRank key) :
    ¬corReady (fbrRank p) pass (fbrIndex p key) (fbrIndex p (fbrWait p key).1) := by
  have hm := fbrWait_mem p key pass hk hb hr
  have hsrc := fbrInputs_mem p key hk (fbrWait p key) hm
  unfold corReady
  rw [show fbrRank p (fbrIndex p (fbrWait p key).1)=fbrKeyRank (fbrWait p key).1 from
    fbrRank_index p _ hsrc]
  cases hp : p.async <;> cases key <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hk
  all_goals simp [fbrKeyRank] at hr
  all_goals simp [fbrWait,fbrKeyRank,fbrIndex,fbrPrefix,hp] at *
  all_goals try omega
  all_goals split_ifs <;> simp_all <;> omega

private theorem fbrRank_mapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x∈xs, f x=g x) : xs.mapM f=xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem fbrRank_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x∈xs) (hn : f x=none) : xs.mapM f=none := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [List.mapM_cons,hn]
    · rw [List.mapM_cons,ih hx]
      cases f y <;> simp

/-- At its source rank, a block can read every actual compiled driver. -/
theorem fbrInputs_ready (p : FftBiplexP) (T pass i : ℕ)
    (table : CORTable) (hs : table.size=(fftBiplexRaw p).blocks.length)
    (hi : i<table.size) (hr : fbrRank p i=pass) :
    runInputs (fftBiplexRaw p) T (corMask table (fbrRank p) pass i) i=
      runInputs (fftBiplexRaw p) T (table.map some) i := by
  have hiN : i<(fbrKeys p).length := by simpa [hs,fbrRaw_blocks] using hi
  let key := (fbrKeys p)[i]'hiN
  have hk : key∈fbrKeys p := List.getElem_mem hiN
  have hidx : fbrIndex p key=i := by
    have h := fbrKeys_at p i hiN
    simpa [key,List.getElem?_eq_getElem hiN] using h
  have hkey : fbrKeyRank key=pass := by simpa [←hidx,fbrRank_index p key hk] using hr
  rw [←hidx,fbrRaw_inputs p T _ key hk,fbrRaw_inputs p T _ key hk]
  apply fbrRank_mapM_congr
  intro d hd
  have hm := fbrInputs_mem p key hk d hd
  have hsrc : fbrIndex p d.1<table.size := by
    have h := (List.getElem?_eq_some_iff.mp (fbrKeys_index p d.1 hm)).1
    simpa [hs,fbrRaw_blocks] using h
  have he := fbrEdge_ready p key hk d hd
  have hready : corReady (fbrRank p) pass (fbrIndex p key) (fbrIndex p d.1) := by
    unfold corReady
    rw [fbrRank_index p d.1 hm,←hkey]
    exact he
  rw [corMask_get]
  simp [hready,hsrc]

/-- Before a block's source rank, a real required input is unavailable. -/
theorem fbrInputs_blocked (p : FftBiplexP) (T pass i : ℕ)
    (table : CORTable) (hs : table.size=(fftBiplexRaw p).blocks.length)
    (hb : 0<fftBiplexBusNum p) (hi : i<table.size) (hr : pass<fbrRank p i) :
    runInputs (fftBiplexRaw p) T (corMask table (fbrRank p) pass i) i=none := by
  have hiN : i<(fbrKeys p).length := by simpa [hs,fbrRaw_blocks] using hi
  let key := (fbrKeys p)[i]'hiN
  have hk : key∈fbrKeys p := List.getElem_mem hiN
  have hidx : fbrIndex p key=i := by
    have h := fbrKeys_at p i hiN
    simpa [key,List.getElem?_eq_getElem hiN] using h
  have hkey : pass<fbrKeyRank key := by simpa [←hidx,fbrRank_index p key hk] using hr
  have hm := fbrWait_mem p key pass hk hb hkey
  have hn := fbrWait_notReady p key pass hk hb hkey
  rw [←hidx,fbrRaw_inputs p T _ key hk]
  apply fbrRank_mapM_none _ _ (fbrWait p key) hm
  simp [corMask_get,hn]

end Casper.Blocks
