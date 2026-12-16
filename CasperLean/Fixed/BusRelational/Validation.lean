import CasperLean.Fixed.BusRelational.Mask

namespace Casper.Fixed.BusRelational
open BusExpand (Class Scalar)
open BusScale (fits repeatTo)

def Types (x : Rows) := ∀ t ∈ x.types, t = .int 0 ∨ t = .int 1 ∨ t = .int 2
def Sizes (x y : Rows) :=
  let n := max (count x) (count y)
  ∀ k ∈ [x.widths.length,x.points.length,x.types.length,
    y.widths.length,y.points.length,y.types.length], k = 1 ∨ k = n

theorem component_sizes (x y : Rows) :
    let ns := lengths x ++ lengths y
    let n := max (count x) (count y)
    (compatible x y = true ↔ Sizes x y) ∧
    (compatible x y = true ↔ (∀ k ∈ ns, k = n) ∨
      (1 ∈ ns ∧ 1 < n ∧ ∀ k ∈ ns, k = 1 ∨ k = n)) := by
  dsimp only
  simp only [compatible,List.all_eq_true,decide_eq_true_eq]
  refine ⟨Iff.rfl,BusScale.count_criterion _ _ ?_⟩
  simp [lengths,count]
  omega

theorem align_iff (x y : Rows) (p : Rows × Rows) :
    align x y = some p ↔ Types x ∧ Types y ∧ Sizes x y ∧ p = (normalize x,normalize y) := by
  unfold align
  split <;> simp only [Bool.and_eq_true,List.all_eq_true,BusScale.allowed_exact,
    (component_sizes x y).1,Types,Option.some.injEq] at * <;> grind

theorem validation (a : Args) (p : Plan) :
    resolve a = some (some p) ↔
      shutdown (left a).widths = false ∧ shutdown (right a).widths = false ∧
      ∃ x y, reshape (left a) = some x ∧ reshape (right a) = some y ∧
        Types x ∧ Types y ∧ Sizes x y ∧ p = plan a (normalize x,normalize y) := by
  unfold resolve
  dsimp only
  split
  · grind
  rename_i h
  simp only [bind,Option.bind_eq_some_iff,align_iff,pure,Option.some.injEq]
  grind

theorem rejected_iff (a : Args) :
    resolve a = none ↔
      shutdown (left a).widths = false ∧ shutdown (right a).widths = false ∧
      (∀ x y, reshape (left a) = some x → reshape (right a) = some y →
        ¬ Types x ∨ ¬ Types y ∨ ¬ Sizes x y) := by
  have cases' := validation a
  have none' := empty_iff a
  change _ ↔ shutdown (left a).widths = true ∨ shutdown (right a).widths = true at none'
  cases h : resolve a with
  | none =>
    have ha : shutdown (left a).widths = false := by grind
    have hb : shutdown (right a).widths = false := by grind
    refine iff_of_true rfl ⟨ha,hb,?_⟩
    intro x y hx hy
    have := cases' (plan a (normalize x,normalize y))
    grind
  | some o =>
    cases o with
    | none => grind
    | some p =>
      obtain ⟨_,_,x,y,hx,hy,ht,ht',hs,_⟩ := (cases' p).mp h
      grind

theorem discard_rejected (a : Args) (x y : Rows)
    (ha : shutdown (left a).widths = false) (hb : shutdown (right a).widths = false)
    (hx : reshape (left a) = some x) (hy : reshape (right a) = some y)
    (bad : .int 9 ∈ x.types ∨ .int 9 ∈ y.types) : resolve a = none := by
  refine (rejected_iff _).mpr ⟨ha,hb,?_⟩
  intro u v hu hv
  obtain rfl := Option.some.inj (hx.symm.trans hu)
  obtain rfl := Option.some.inj (hy.symm.trans hv)
  rcases bad with h|h
  · exact Or.inl (fun ok => by simpa using ok _ h)
  · exact Or.inr (Or.inl (fun ok => by simpa using ok _ h))

theorem replicated (x : Rows) (n : Nat) (hn : 0 < n) (h : ∀ k ∈ lengths x, fits n k) :
    fits n (count x) ∧ (normalize x).widths.length = count x ∧
    (normalize x).points.length = count x ∧ (normalize x).types.length = count x ∧
    (∀ t ∈ (normalize x).types, t ∈ x.types) := by
  simp only [lengths,List.mem_cons,List.not_mem_nil,or_false,fits] at h
  have hs : fits n (count x) ∧ fits (count x) x.widths.length ∧
      fits (count x) x.points.length ∧ fits (count x) x.types.length := by
    unfold count fits
    have a := h _ (Or.inl rfl)
    have b := h _ (Or.inr (Or.inl rfl))
    have c := h _ (Or.inr (Or.inr rfl))
    omega
  exact ⟨hs.1,BusScale.lengths false _ _ hs.2.1,BusScale.lengths false _ _ hs.2.2.1,
    BusScale.lengths false _ _ hs.2.2.2,fun t ht => BusScale.replicated_member _ _ false t ht⟩

theorem broadcast (x : Rows) :
    normalize x = ⟨BusScale.repeatTo (max x.widths.length (max x.points.length x.types.length)) x.widths,
      BusScale.repeatTo (max x.widths.length (max x.points.length x.types.length)) x.points,
      BusScale.repeatTo (max x.widths.length (max x.points.length x.types.length)) x.types⟩ := rfl

theorem vector_contract (ca cb : Triple Class) (da db : Triple Bool) (x y : Rows)
    (en m : Bool) (s : String) (l : Value) (ha : x.widths.all nonpositive = false)
    (hb : y.widths.all nonpositive = false) (ta : Types x) (tb : Types y) (sz : Sizes x y) :
    resolve (call (vectors ca da x) (vectors cb db y) en m s l) =
      some (some ⟨normalize x,normalize y,.text s,BusDelay.latency l,en,m⟩) := by
  obtain ⟨_,hl,hr,he,hm,hs,hc⟩ := callback (vectors ca da x) (vectors cb db y) en m s l
  rw [validation,hl,hr,(row_contract _ _ _).2,(row_contract _ _ _).2]
  refine ⟨ha,hb,x,y,(row_contract ..).1,(row_contract ..).1,ta,tb,sz,?_⟩
  rw [plan,he,hm,hs,hc]

end Casper.Fixed.BusRelational
