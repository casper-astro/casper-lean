import CasperLean.Fixed.BusScale.Validation
import CasperLean.Fixed.BusExpand.Contract

namespace Casper.Fixed.BusScale
open BusExpand (Lane Class Scalar)

structure Config where
  lanes : List Lane
  factors : List Int
  cls : Class
  misc : Bool

def Legal (c : Config) : Prop :=
  0 < c.lanes.length ∧ c.lanes.length < BusExpand.maxBits ∧ BusExpand.Legal c.lanes ∧
  (∀ l ∈ c.lanes, l.kept = true) ∧ c.factors.length = c.lanes.length

def describe (c : Config) : Plan :=
  ⟨c.lanes.map (fun l => l.width), c.lanes.map Lane.bp, c.lanes.map (fun l => .int l.kind.code),
    c.cls,c.factors.map Scalar.int,c.misc⟩

/-- The caller sets eight fields. The SLX initialization expression also
forwards outputNum, even though arbitrary divisions ignore that value. -/
def expandArgs (p : Plan) (count : BusExpand.Value) : BusExpand.Args :=
  [("mode",.text "divisions of arbitrary size"),("outputNum",count),
   ("outputWidth",.array .double .row (p.widths.map Scalar.int)),
   ("outputBinaryPt",.array .double .row (p.points.map Scalar.int)),
   ("outputArithmeticType",.array .double .row p.types),
   ("show_format",.text "on"),("outputToWorkspace",.text "off"),
   ("variablePrefix",.text ""),("outputToModelAsWell",.text "on")]

def splitConfig (c : Config) : BusExpand.Config := ⟨c.lanes,false,true,"",true⟩

theorem child_arguments (p : Plan) (v : BusExpand.Value) :
    expandArgs p v = [("mode",.text "divisions of arbitrary size"),("outputNum",v),
      ("outputWidth",.array .double .row (p.widths.map Scalar.int)),
      ("outputBinaryPt",.array .double .row (p.points.map Scalar.int)),
      ("outputArithmeticType",.array .double .row p.types),("show_format",.text "on"),
      ("outputToWorkspace",.text "off"),("variablePrefix",.text ""),
      ("outputToModelAsWell",.text "on")] := rfl

theorem expand_resolves (c : Config) (h : Legal c) (v : BusExpand.Value) (test : String → Bool) :
    BusExpand.resolve test (expandArgs (describe c) v) = some (splitConfig c) := by
  have hn : BusExpand.normalize (expandArgs (describe c) v) = some c.lanes := by
    change (if BusExpand.arbitraryOK (expandArgs (describe c) v)
      ((describe c).widths.map Scalar.int).length then
      BusExpand.arbitrary ((describe c).widths.map Scalar.int)
        ((describe c).points.map Scalar.int) (describe c).types else none) = _
    have ok : BusExpand.arbitraryOK (expandArgs (describe c) v) c.lanes.length = true := by
      change (decide (c.lanes.length < BusExpand.maxBits) && true && true) = true
      simp [h.2.1]
    simp only [describe, List.length_map, List.map_map, Function.comp_def] at ok ⊢
    rw [ite_eq_left ok, BusExpand.arbitrary_all _ h.2.2.1.1, ite_eq_left h.2.2.1.2]
  rw [BusExpand.resolve, hn]
  rfl

/-- Effective integral Scale parameters are required by the primitive,
not by the parent preflight. Child format checks happen on redraw. -/
def elaborate (p : Plan) : Option Config := do
  let ls ← BusExpand.divisions 0 (p.widths.map Scalar.int) (p.points.map Scalar.int) p.types
  let fs ← p.factors.mapM asInt
  if ls.isEmpty || !(ls.length < BusExpand.maxBits) ||
     !(ls.all Lane.kept) || fs.length != ls.length then none
  else some ⟨ls, fs, p.factorClass, p.misc⟩

theorem all_legal (c : Config) (h : Legal c) : elaborate (describe c) = some c := by
  have hf (xs : List Int) : (xs.map Scalar.int).mapM asInt = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons,asInt,ih]
  obtain ⟨hp,hn,hv,hk,hl⟩ := h
  have he := List.ne_nil_of_length_pos hp
  simp [elaborate,describe,Function.comp_def, BusExpand.divisions_all c.lanes 0 hv.1
    (Nat.zero_le _), hv.2, hf, he, hn, hl]
  exact hk

theorem decode_inverse (w b t : Scalar) (l : Lane) (h : BusExpand.decode w b t = some l) :
    w = .int l.width ∧ b = .int l.bp ∧ t = .int l.kind.code := by
  cases w <;> cases b <;> cases t <;> simp [BusExpand.decode] at h
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i hv
  obtain rfl := Option.some.inj h
  have hw := hv.1
  dsimp only at hw
  simp only [Scalar.int.injEq]
  refine ⟨by omega,trivial,?_⟩
  unfold BusExpand.kindOf at hk
  split at hk <;> cases hk <;> rfl

theorem divisions_inverse (a : Nat) (w b t : List Scalar) (ls : List Lane)
    (h : BusExpand.divisions a w b t = some ls) :
    w = ls.map (fun l => .int l.width) ∧ b = ls.map (fun l => .int l.bp) ∧
    t = ls.map (fun l => .int l.kind.code) := by
  induction w generalizing a b t ls with
  | nil => cases b <;> cases t <;> simp [BusExpand.divisions] at h; subst ls; simp
  | cons x xs ih =>
    cases b <;> cases t <;> simp [BusExpand.divisions] at h
    obtain ⟨l,hd,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    obtain ⟨tail,ht,he⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj he
    obtain ⟨rfl,rfl,rfl⟩ := decode_inverse _ _ _ _ hd
    obtain ⟨rfl,rfl,rfl⟩ := ih _ _ _ _ ht
    exact ⟨rfl,rfl,rfl⟩

theorem elaborate_sound (p : Plan) (c : Config) (h : elaborate p = some c) :
    Legal c ∧ describe c = p := by
  simp only [elaborate, bind, Option.bind_eq_some_iff] at h
  obtain ⟨ls,hd,fs,hf,h⟩ := h
  split at h <;> try contradiction
  rename_i good
  obtain rfl := Option.some.inj h
  obtain ⟨hv,hb,_⟩ := BusExpand.divisions_sound _ _ _ _ _ (Nat.zero_le _) hd
  simp at good
  constructor
  · exact ⟨List.length_pos_iff.mpr good.1.1.1,good.1.1.2,⟨hv,by simpa using hb⟩,
      good.1.2,good.2⟩
  have inv (xs : List Scalar) (ys : List Int) (he : xs.mapM asInt = some ys) :
      xs = ys.map Scalar.int := by
    induction xs generalizing ys with
    | nil => simp at he; subst ys; rfl
    | cons x xs ih =>
      cases x <;> simp [List.mapM_cons,asInt] at he
      obtain ⟨ts,ht,h⟩ := Option.bind_eq_some_iff.mp he
      cases h
      rw [ih ts ht]
      rfl
  obtain ⟨hw,hp,ht⟩ := divisions_inverse _ _ _ _ _ hd
  have inj (x y : List Int) (e : x.map Scalar.int = y.map Scalar.int) : x = y := by
    have := congrArg (List.map (fun s => (asInt s).getD 0)) e
    simpa [Function.comp_def, asInt] using this
  have ew := inj p.widths (ls.map fun l => (l.width : Int)) (by simpa [Function.comp_def] using hw)
  have eb := inj p.points (ls.map Lane.bp) (by simpa [Function.comp_def] using hp)
  cases p
  simp only [describe,Plan.mk.injEq]
  exact ⟨ew.symm, eb.symm, ht.symm, trivial, (inv _ _ hf).symm, trivial⟩

theorem no_missing_ports (c : Config) (h : Legal c) :
    (BusExpand.layout c.lanes).length = c.lanes.length ∧
    ∀ pre post l, c.lanes = pre ++ l::post →
      (BusExpand.layout c.lanes)[pre.length]? =
        some ⟨l,post.length+1,pre.length+1,BusExpand.total pre⟩ := by
  have all := h.2.2.2.1
  constructor
  · rw [BusExpand.layout_size,BusExpand.retained,List.filter_eq_self.mpr all]
  intro pre post l he
  rw [he] at all ⊢
  have hp : BusExpand.retained pre = pre.length := by
    rw [BusExpand.retained,List.filter_eq_self.mpr (fun a ha => all a (by simp [ha]))]
  simpa only [hp] using BusExpand.original_position pre post l (all l (by simp))

end Casper.Fixed.BusScale
