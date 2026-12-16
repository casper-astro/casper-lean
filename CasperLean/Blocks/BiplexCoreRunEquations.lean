import CasperLean.Blocks.BiplexCoreRunStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem bcsMapM_some {α β : Type} (xs : List α)
    (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem bcsMapM_congr {α β : Type} (xs : List α)
    (f g : α → Option β) (h : ∀ x ∈ xs, f x = g x) :
    xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h x (by simp),
      ih (fun y hy => h y (by simp [hy]))]

private theorem bcsRange_get (xs : List (BiplexNode × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.sync,1))=xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem bcsRaw_inputs (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ha : p.async=false) (hf : 1≤p.FFTSize) (T : ℕ) (st : RunState)
    (key : BiplexNode) (hk : key ∈ bcsKeys p) :
    runInputs (bcsRaw p children) T st (bcsIndex p key) =
      (bcsDepsAt p key).mapM (fun d =>
        (st[bcsIndex p d.1]!).map fun outs => bcsAt outs T (d.2-1)) := by
  unfold runInputs
  rw [bcsRaw_runPrim p children key hk,← bcsDepsAt_length p children key hk]
  conv_rhs => rw [← bcsRange_get (bcsDepsAt p key)]
  simp only [List.mapM_map]
  apply bcsMapM_congr
  intro j hj
  have hj' : j < (bcsDepsAt p key).length := List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bcsRaw_runDrivers p children ha hf key hk,List.getD,
    List.getElem?_eq_getElem hj',bcsAt]

theorem bcsTable_raw_size (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ins : Array BcsStream) (T : ℕ) :
    (bcsTable p children ins T).size = (bcsRaw p children).blocks.length := by
  simp [bcsTable,bcsRaw]

theorem bcsRaw_equations (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false)
    (hf : 1≤p.FFTSize) (ins : Array BcsStream) (T : ℕ) :
    RunEquations (bcsRaw p children) ins T (bcsTable p children ins T) := by
  intro i hi
  have hiN : i < (bcsKeys p).length := by
    simpa [bcsTable] using hi
  let key := (bcsKeys p)[i]'hiN
  have hk : key ∈ bcsKeys p := List.getElem_mem hiN
  have hidx0 := bcs_index_at p i hiN
  have hidx : bcsIndex p key = i := by
    simpa [key,List.getElem?_eq_getElem hiN] using hidx0
  have hin : runInputs (bcsRaw p children) T
      ((bcsTable p children ins T).map some) i =
      some ((bcsDepsAt p key).map fun d =>
        bcsAt (bcsValue p children ins T d.1) T (d.2-1)) := by
    rw [← hidx,bcsRaw_inputs p children ha hf T _ key hk]
    apply bcsMapM_some
    intro d hd
    have hs := bcsDepsAt_mem p hf key hk d hd
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      bcsTable_get p children ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (bcsTable p children ins T)[i] = bcsValue p children ins T key := by
    simp [bcsTable,key]
  rw [hval,← hidx,bcsRaw_runPrim p children key hk]
  exact bcsValue_equation p children ins T key hk

end Casper.Blocks
