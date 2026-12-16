/- The wrapper candidate streams are the actual source primitive/library equations. -/
import CasperLean.Blocks.FftBiplexCoreSourceStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem fbsMapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x∈xs, f x=some (g x)) : xs.mapM f=some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

/-- Each block value uses its actual primitive and its source-selected streams. -/
theorem fbsValue_equation (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ)
    (key : FftBiplexV) (hk : key∈fbrKeys p) :
    fbsValue p core ins T key=runBlockStreams ins T (fbsPrim p core key)
      ((fbrInputs p key).map fun v => fbrAt (fbsValue p core ins T v.1) T (v.2-1)) := by
  cases key with
  | dataOut s n =>
    by_cases he : (s*(2*p.nInputs)+n)%2=0
    · simp [fbsValue,fbrInputs,fbrDeps,fbsPrim,fbrPrim,fbrPort,he,Nat.add_assoc]
    · simp [fbsValue,fbrInputs,fbrDeps,fbsPrim,fbrPrim,fbrPort,he,Nat.add_assoc]
  | _ =>
    cases hp : p.async <;> simp [fbrKeys,hp,List.mem_flatMap,fbrLaneKeys_mem] at hk
    all_goals simp only [fbsValue,fbrInputs,fbrDeps,fbsPrim,fbrPrim,
      List.map_cons,List.map_nil,Nat.reduceSub,reduceCtorEq,ite_false,ite_true]
    all_goals first
      | rfl
      | simp only [fbrBus,fbrBusDeps,fbsCore,fbsUnscrambler,fbsSplit,fbrPort,hp,
          Bool.false_eq_true,↓reduceIte,List.append_nil,List.map_map,Function.comp_def,
          List.map_append,List.cons_append,List.map_cons,List.map_nil,Nat.reduceSub]

/-- The complete table satisfies every original generated runner equation. -/
theorem fbsEquations (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ) :
    RunEquations (fftBiplexCoreSourceRaw p core) ins T (fbsValues p core ins T) := by
  intro i hi
  have hiN : i<(fbrKeys p).length := by simpa [fbsValues,fbsRaw_blocks] using hi
  let key := (fbrKeys p)[i]'hiN
  have hk : key∈fbrKeys p := List.getElem_mem hiN
  have hidx : fbrIndex p key=i := by
    have h := fbrKeys_at p i hiN
    simpa [key,List.getElem?_eq_getElem hiN] using h
  have hin : runInputs (fftBiplexCoreSourceRaw p core) T ((fbsValues p core ins T).map some) i=
      some ((fbrInputs p key).map fun d => fbrAt (fbsValue p core ins T d.1) T (d.2-1)) := by
    rw [←hidx,fbsInputs_eq,fbrRaw_inputs p T _ key hk]
    apply fbsMapM_some
    intro d hd
    have hm := fbrInputs_mem p key hk d hd
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,fbsValues_get p core ins T _ hm]
  refine ⟨_,hin,?_⟩
  have hval : (fbsValues p core ins T)[i]=fbsValue p core ins T key := by
    simp [fbsValues,fbsRaw_blocks,key]
  rw [hval,←hidx,fbsPrim_at p core key hk]
  exact fbsValue_equation p core ins T key hk

end Casper.Blocks
