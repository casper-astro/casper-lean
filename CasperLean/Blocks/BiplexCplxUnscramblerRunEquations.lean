/- Candidate streams satisfy every actual source primitive/library equation. -/
import CasperLean.Blocks.BiplexCplxUnscramblerRunNodes
import CasperLean.Blocks.BiplexCplxUnscramblerRunRanks

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

private theorem bcurMapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x∈xs, f x=some (g x)) : xs.mapM f=some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem bcurMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x∈xs, f x=g x) : xs.mapM f=xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem bcurRange_get (xs : List (BiplexCplxUnscramblerV × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.even,1))=xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem bcurRaw_inputs (p : BiplexCplxUnscramblerP) (T : ℕ) (st : RunState)
    (key : BiplexCplxUnscramblerV) (hk : key∈bcurKeys p.async) :
    runInputs (biplexCplxUnscramblerRaw p) T st (bcurIndex p.async key)=
      (bcurDeps p.async key).mapM (fun d => (st[bcurIndex p.async d.1]!).map
        fun out => bcurAt out T (d.2-1)) := by
  unfold runInputs
  rw [bcurPrim_at p key hk,←bcurDeps_length p key hk]
  conv_rhs => rw [←bcurRange_get (bcurDeps p.async key)]
  simp only [List.mapM_map]
  apply bcurMapM_congr
  intro j hj
  have hj' : j<(bcurDeps p.async key).length := List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bcurDrivers_row p key hk,List.getD,List.getElem?_eq_getElem hj',bcurAt]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- Each candidate is the real primitive applied to the original child streams. -/
theorem bcurValue_equation (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ)
    (key : BiplexCplxUnscramblerV) (hk : key∈bcurKeys p.async) :
    bcurValue p ins T key=runBlockStreams ins T (bcurPrim p key)
      ((bcurDeps p.async key).map fun v => bcurAt (bcurValue p ins T v.1) T (v.2-1)) := by
  cases hp : p.async <;> cases key <;> simp [bcurKeys,hp] at hk
  all_goals simp only [bcurValue,bcurDeps,bcurPrim,Bool.false_eq_true,↓reduceIte,
    List.append_nil,List.map_cons,List.map_nil,Nat.reduceSub]
  all_goals first
    | rfl
    | simp only [bcurCounter0,bcurBarrel0,bcurReorder,bcurCounter1,bcurBarrel1,hp,
        Bool.false_eq_true,↓reduceIte,List.append_nil,List.map_append,
        List.map_cons,List.map_nil,Nat.reduceSub]

/-- Complete source candidate table satisfies the actual runner's input equations. -/
theorem bcurEquations (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) :
    RunEquations (biplexCplxUnscramblerRaw p) ins T (bcurValues p ins T) := by
  intro i hi
  have hiN : i<(bcurKeys p.async).length := by
    simpa [bcurValues,bcurRaw_blocks] using hi
  let key := (bcurKeys p.async)[i]'hiN
  have hk : key∈bcurKeys p.async := List.getElem_mem hiN
  have hidx : bcurIndex p.async key=i := by
    have h := bcurKeys_at p.async i hiN
    simpa [key,List.getElem?_eq_getElem hiN] using h
  have hin : runInputs (biplexCplxUnscramblerRaw p) T ((bcurValues p ins T).map some) i=
      some ((bcurDeps p.async key).map fun d => bcurAt (bcurValue p ins T d.1) T (d.2-1)) := by
    rw [←hidx,bcurRaw_inputs p T _ key hk]
    apply bcurMapM_some
    intro d hd
    have hm := bcurDeps_mem p.async key hk d hd
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bcurValues_get p ins T _ hm]
  refine ⟨_,hin,?_⟩
  have hval : (bcurValues p ins T)[i]=bcurValue p ins T key := by
    simp [bcurValues,bcurRaw_blocks,key]
  rw [hval,←hidx,bcurPrim_at p key hk]
  exact bcurValue_equation p ins T key hk

end Casper.Blocks
