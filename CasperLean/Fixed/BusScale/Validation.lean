import CasperLean.Fixed.BusScale.Mask

namespace Casper.Fixed.BusScale
open BusExpand (Class Scalar)

theorem lengths {α : Type} (cx : Bool) (xs : List α) (n : Nat) (h : fits n xs.length) :
    (physical cx (repeatTo n xs)).length = if cx then 2*n else n := by
  have hh : (repeatTo n xs).length = n := by
    rcases h with hs|hs
    · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hs
      simp [repeatTo]
    · rw [← hs]
      match xs with
      | [] | [_] | _::_::_ => simp [repeatTo]
  cases cx
  · exact hh
  · change ((repeatTo n xs).flatMap (fun x => [x,x])).length = 2*n
    have size (l : List α) : (l.flatMap (fun x => [x,x])).length = 2*l.length := by
      induction l <;> simp_all <;> omega
    rw [size, hh]

theorem replicated_member {α : Type} (xs : List α) (n : Nat) (cx : Bool) (x : α)
    (h : x ∈ physical cx (repeatTo n xs)) : x ∈ xs := by
  have hm : x ∈ repeatTo n xs := by cases cx <;> simpa [physical] using h
  match xs with
  | [v] => exact List.mem_singleton.mpr (List.mem_replicate.mp hm).2
  | [] | _::_::_ => exact hm

def Aligned (p : Plan) : Prop :=
  0 < p.widths.length ∧ p.points.length = p.widths.length ∧ p.types.length = p.widths.length ∧
  p.factors.length = p.widths.length ∧ ∀ t ∈ p.types, allowed t = true

theorem align_sound (ws bs : List Int) (ts fs : List Scalar) (fc : Class)
    (cx m : Bool) (p : Plan) (hw : ws ≠ []) (h : align ws bs ts fc fs cx m = some p) :
    Aligned p := by
  unfold align at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i checks
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checks
  obtain ⟨ht,hw',hb,hk,hf⟩ := checks
  obtain rfl := Option.some.inj h
  have hpos : 0 < ws.length := List.length_pos_iff.mpr hw
  simp only [Aligned, lengths _ _ _ hw', lengths _ _ _ hb, lengths _ _ _ hk, lengths _ _ _ hf]
  exact ⟨by split <;> omega,trivial,trivial,trivial,fun t he => ht t (replicated_member _ _ _ _ he)⟩

theorem rejected_code (w b t f cx m : Value) (c : Class) (ts : List Scalar)
    (ht : row t = some (c,ts)) (bad : ∃ x ∈ ts, allowed x = false) :
    validate w b t f cx m = none := by
  have hn : ts.all allowed = false := List.all_eq_false.mpr (by simpa using bad)
  cases e : validate w b t f cx m with
  | none => rfl
  | some p =>
    simp only [validate, ht, bind, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨_,_,_,_,_,rfl,_,_,_,_,_,_,ha⟩ := e
    simp [align, hn] at ha

theorem discard_rejected (a : Args) (c : Class) (ts : List Scalar)
    (hn : empty (get a "n_bits_in") = false)
    (ht : row (get a "type_in") = some (c,ts)) (h9 : .int 9 ∈ ts) :
    resolve a = none := by
  simp [resolve,hn,rejected_code _ _ _ _ _ _ c ts ht ⟨_,h9,rfl⟩]

theorem resolved_aligned (a : Args) (p : Plan) (h : resolve a = some (some p)) :
    Aligned p := by
  unfold resolve at h
  dsimp only at h
  split at h
  · cases h
  rename_i hn
  obtain ⟨_,hv,hp⟩ := Option.map_eq_some_iff.mp h
  cases hp
  simp only [validate, bind, Option.bind_eq_some_iff] at hv
  obtain ⟨w,hw,b,_,t,_,f,_,ws,hnw,bs,_,ha⟩ := hv
  apply align_sound _ _ _ _ _ _ _ _ _ ha
  intro he
  subst ws
  have hempty : w.2 ≠ [] := by
    cases hh : get a "n_bits_in" <;> simp [row, empty, hh] at hw hn
    grind
  cases he : w.2 with
  | nil => contradiction
  | cons x xs =>
    cases hx : asInt x <;> cases ht : xs.mapM asInt <;> simp [he,numbers,List.mapM_cons,hx,ht] at hnw

theorem complex_columns :
    resolve [("n_bits_in",vector .logical true [.int 1,.int 1]),
      ("bin_pt_in",vector (.sint 8) false [.int 0,.int (-2)]),
      ("type_in",vector .logical true [.int 0,.int 1]),
      ("scale_factor",vector (.uint 8) true [.int 2,.int 3]),
      ("cmplx",.cells 1 1 ["on"]),("misc",.cells 1 1 ["ON"])] =
    some (some ⟨[1,1,1,1],[0,0,-2,-2],[.int 0,.int 0,.int 1,.int 1],.uint 8,
      [.int 2,.int 2,.int 3,.int 3],false⟩) := by decide

end Casper.Fixed.BusScale
