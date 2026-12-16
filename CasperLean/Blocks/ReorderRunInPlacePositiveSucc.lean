/- Positive-latency successor replay of the actual source scheduler. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccFirst
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccSecond
import CasperLean.Blocks.ReorderRunInPlacePositiveSuccThird
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem forIn_four {α β : Type} (xs : List α) (s0 s1 s2 s3 sf : β)
    (f : β → Id (ForInStep β)) (hx : 4≤xs.length)
    (h0 : f s0 = .yield s1) (h1 : f s1 = .yield s2)
    (h2 : f s2 = .yield s3) (h3 : f s3 = .done sf) :
    forIn xs s0 (fun _ s => f s) = (pure sf : Id β) := by
  cases xs with
  | nil => simp at hx
  | cons a xs =>
    cases xs with
    | nil => simp at hx
    | cons b xs =>
      cases xs with
      | nil => simp at hx
      | cons c xs =>
        cases xs with
        | nil => simp at hx
        | cons d xs => simp [List.forIn_cons,h0,h1,h2,h3,pure,bind,Bind.bind]

/-- At every successor cycle, the actual source replay makes exactly three
productive passes and then stops. Every field is the true optional source
value; no fixed-type or sample-presence assumption is required. -/
theorem reorderInPlaceTick_positive_succ (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (hml : 0 < ml) (ht : t+1≤T) :
    reorderInPlaceTick map ml bl fl b ins T (t+1)
      (reorderInPlacePositiveExpected map ml bl fl b ins T (t+1)) =
      reorderInPlacePositiveExpected map ml bl fl b ins T (t+2) := by
  let E := reorderInPlacePositiveExpected map ml bl fl b ins T (t+1)
  let P := reorderInPlacePositiveSucc1 map ml bl fl b ins T (t+1)
  let Q := reorderInPlacePositiveSucc2 map ml bl fl b ins T (t+1)
  let F := reorderInPlacePositiveExpected map ml bl fl b ins T (t+2)
  let step := fun (v : SDRTrace) => do
    let (next,changed) ← reorderInPlacePass map ml bl fl b ins T (t+1) v
    if !changed then (pure (.done next) : Id (ForInStep SDRTrace)) else pure (.yield next)
  have h1 : step E = .yield P := by
    simp [step,show reorderInPlacePass map ml bl fl b ins T (t+1) E = (P,true) from
      reorderInPlacePass_positive_succ1 map ml bl fl b ins T t hml ht,pure,bind,Bind.bind]
  have h2 : step P = .yield Q := by
    simp [step,show reorderInPlacePass map ml bl fl b ins T (t+1) P = (Q,true) from
      reorderInPlacePass_positive_succ2 map ml bl fl b ins T (t+1) ht,pure,bind,Bind.bind]
  have h3 : step Q = .yield F := by
    have h := reorderInPlacePass_positive_succ3 map ml bl fl b ins T (t+1) ht
    have heq : t+1+1=t+2 := by omega
    simp only [heq] at h
    simp [step,show reorderInPlacePass map ml bl fl b ins T (t+1) Q = (F,true) from h,pure,bind,Bind.bind]
  have h4 : step F = .done F := by
    have h := reorderInPlacePass_positive_stop map ml bl fl b ins T (t+1) ht
    have heq : t+1+1=t+2 := by omega
    simp only [heq] at h
    simp [step,show reorderInPlacePass map ml bl fl b ins T (t+1) F = (F,false) from h,pure,bind,Bind.bind]
  unfold reorderInPlaceTick
  change (forIn (List.range (34+reorderInPlaceExtra b+1)) E (fun _ v => step v) : Id SDRTrace) = pure F
  apply forIn_four _ E P Q F F step (by simp only [List.length_range]; omega)
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end Casper.Blocks
