/- The wrapper candidate streams are the actual source primitive/library equations. -/
import CasperLean.Blocks.FftBiplexRunDrivers

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem fbrMapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x∈xs, f x=some (g x)) : xs.mapM f=some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem fbrMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x∈xs, f x=g x) : xs.mapM f=xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem fbrRange_get (xs : List (FftBiplexV × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.sync,1))=xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem fbrRaw_inputs (p : FftBiplexP) (T : ℕ) (st : RunState)
    (key : FftBiplexV) (hk : key∈fbrKeys p) :
    runInputs (fftBiplexRaw p) T st (fbrIndex p key)=
      (fbrInputs p key).mapM (fun d => (st[fbrIndex p d.1]!).map
        fun out => fbrAt out T (d.2-1)) := by
  unfold runInputs
  rw [fbrPrim_at p key hk,←fbrInputs_length p key]
  conv_rhs => rw [←fbrRange_get (fbrInputs p key)]
  simp only [List.mapM_map]
  apply fbrMapM_congr
  intro j hj
  have hj' : j<(fbrInputs p key).length := List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    fbrDrivers_row p key hk,List.getD,List.getElem?_eq_getElem hj',fbrAt]

/-- Each block value uses its actual primitive and its source-selected streams. -/
theorem fbrValue_equation (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ)
    (key : FftBiplexV) (hk : key∈fbrKeys p) :
    fbrValue p ins T key=runBlockStreams ins T (fbrPrim p key)
      ((fbrInputs p key).map fun v => fbrAt (fbrValue p ins T v.1) T (v.2-1)) := by
  cases key with
  | dataOut s n =>
    by_cases he : (s*(2*p.nInputs)+n)%2=0
    · simp [fbrValue,fbrInputs,fbrDeps,fbrPrim,fbrPort,he,Nat.add_assoc]
    · simp [fbrValue,fbrInputs,fbrDeps,fbrPrim,fbrPort,he,Nat.add_assoc]
  | _ =>
    cases hp : p.async <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hk
    all_goals simp only [fbrValue,fbrInputs,fbrDeps,fbrPrim,
      List.map_cons,List.map_nil,Nat.reduceSub]
    all_goals first
      | rfl
      | simp only [fbrBus,fbrBusDeps,fbrCore,fbrUnscrambler,fbrSplit,fbrPort,hp,
          Bool.false_eq_true,↓reduceIte,List.append_nil,List.map_map,Function.comp_def,
          List.map_append,List.cons_append,List.map_cons,List.map_nil,Nat.reduceSub]

/-- The complete table satisfies every original generated runner equation. -/
theorem fbrEquations (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) :
    RunEquations (fftBiplexRaw p) ins T (fbrValues p ins T) := by
  intro i hi
  have hiN : i<(fbrKeys p).length := by simpa [fbrValues,fbrRaw_blocks] using hi
  let key := (fbrKeys p)[i]'hiN
  have hk : key∈fbrKeys p := List.getElem_mem hiN
  have hidx : fbrIndex p key=i := by
    have h := fbrKeys_at p i hiN
    simpa [key,List.getElem?_eq_getElem hiN] using h
  have hin : runInputs (fftBiplexRaw p) T ((fbrValues p ins T).map some) i=
      some ((fbrInputs p key).map fun d => fbrAt (fbrValue p ins T d.1) T (d.2-1)) := by
    rw [←hidx,fbrRaw_inputs p T _ key hk]
    apply fbrMapM_some
    intro d hd
    have hm := fbrInputs_mem p key hk d hd
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,fbrValues_get p ins T _ hm]
  refine ⟨_,hin,?_⟩
  have hval : (fbrValues p ins T)[i]=fbrValue p ins T key := by
    simp [fbrValues,fbrRaw_blocks,key]
  rw [hval,←hidx,fbrPrim_at p key hk]
  exact fbrValue_equation p ins T key hk

end Casper.Blocks
