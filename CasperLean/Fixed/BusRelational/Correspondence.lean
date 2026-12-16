import CasperLean.Fixed.BusRelational.Contract

namespace Casper.Fixed.BusRelational
open BusExpand (Lane Class Scalar)
open BusScale (vector num)

theorem typed_rows (ls : List Lane) (h : Proper ls) :
    (encode ls).widths.all nonpositive = false ∧ Types (encode ls) ∧
    normalize (encode ls) = encode ls := by
  have hn := h.2.2
  refine ⟨?_,?_,?_⟩
  · have hw := (h.1.1 _ (List.getElem_mem hn)).1
    apply List.all_eq_false.mpr
    exact ⟨.int ls[0].width,List.mem_map_of_mem (f := fun l => Scalar.int l.width)
      (List.getElem_mem hn),by simp [nonpositive,Nat.ne_of_gt hw]⟩
  · intro t ht
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
    have hk := h.2.1 l hl
    cases l with
    | mk w b k => cases k <;> simp_all [BusExpand.Kind.code,BusExpand.Lane.kept]
  · have hb (f : Lane → Scalar) : BusScale.repeatTo ls.length (ls.map f) = ls.map f := by
      simpa using (BusScale.broadcast 0 (.int 0) (ls.map f)).2
    simp [normalize,encode,count,hb]

def rawCall (c : Config) (ca cb : Triple Class) (da db : Triple Bool) :=
  call (vectors ca da (encode c.a)) (vectors cb db (encode c.b))
    c.enable c.misc c.op.mode (num c.delay)

theorem call_resolves (c : Config) (h : Legal c) (ca cb : Triple Class) (da db : Triple Bool) :
    resolve (rawCall c ca cb da db) = some (some (describe c)) := by
  obtain ⟨ha,ta,na⟩ := typed_rows c.a h.1
  obtain ⟨hb,tb,nb⟩ := typed_rows c.b h.2.1
  have sz : Sizes (encode c.a) (encode c.b) := by
    have a := h.2.2.1
    have b := h.2.2.2.1
    simp [Sizes,encode,count,BusScale.fits,Config.n] at *
    grind
  rw [rawCall,vector_contract _ _ _ _ _ _ _ _ _ _ ha hb ta tb sz,na,nb]
  rfl

theorem guard_call (e : Context) (c : Config) (h : Legal c) (ca cb : Triple Class) (da db : Triple Bool) :
    guarded e (rawCall c ca cb da db) = true := by
  have hn (k : Class) (d : Bool) (ls : List Lane) (f : Lane → Scalar) (hl : Proper ls) :
      BusScale.empty (vector k d (ls.map f)) = false := by
    have := List.ne_nil_of_length_pos hl.2.2
    cases d <;> simp [BusScale.empty,vector,this]
  have flag_ok (b : Bool) : BusScale.empty (flag b) = false := by cases b <;> rfl
  have mode_ok : BusScale.empty (.text c.op.mode) = false := by cases c.op <;> rfl
  simp only [guarded,rawCall,call,vectors,encode,List.all_cons,hn _ _ _ _ h.1,
    hn _ _ _ _ h.2.1,flag_ok,mode_ok,show BusScale.empty (num c.delay) = false from rfl,
    Bool.not_false,Bool.true_or,List.all_nil,Bool.and_self]

def RowArgs (args : BusExpand.Args) (x : Rows) : Prop :=
  BusExpand.getVar args "outputWidth" = some (.array .double .row x.widths) ∧
  BusExpand.getVar args "outputBinaryPt" = some (.array .double .row x.points) ∧
  BusExpand.getVar args "outputArithmeticType" = some (.array .double .row x.types)

theorem row_arguments (x : Rows) (v : BusExpand.Value) :
    RowArgs (dataArgs x v) x := ⟨rfl,rfl,rfl⟩

theorem vector_delivery (e : Context) (s : State) (c : Config) (h : Legal c)
    (ca cb : Triple Class) (da db : Triple Bool) (ok : e.interrupted = false) :
    let a := rawCall c ca cb da db
    let cold : State := ⟨expire s.cache,s.graph,vacant⟩
    let z := init e cold "bus_relational" a vacant
    z.status = .rebuilt ∧ z.after.cache = save e.hash e.lib a ∧
    ∃ g, loaded z.after = some g ∧ Contract c (BusExpand.scalar 2,BusExpand.scalar 2) g ∧
      ∃ u v, (Id.da,Block.expand u) ∈ g.parent.nodes ∧ (Id.db,Block.expand v) ∈ g.parent.nodes ∧
        RowArgs u (encode c.a) ∧ RowArgs v (encode c.b) := by
  intro a cold z
  unfold z
  rw [redraw _ _ _ _ c (call_resolves c h ca cb da db) h (guard_call _ c h ca cb da db)
    (expired _ s.cache a) ok]
  refine ⟨rfl,rfl,install c (counts vacant),assembled e cold a c (vacant_coherent e c),
    complete _ _ h,_,_,?_,?_,row_arguments _ (counts vacant).1,row_arguments _ (counts vacant).2⟩ <;>
    simp [install,draw,generatedNodes]

theorem column_miss (hash : Hash) (pre post : Args) (k : String) (cls : Class)
    (xs : List Scalar) (hn : 1 < xs.length) :
    hit hash (save hash false (pre ++ (k,vector cls false xs)::post))
      (pre ++ (k,vector cls true xs)::post) = false :=
  typed_miss hash pre post k cls cls 1 xs.length xs.length 1 xs xs (by omega)

end Casper.Fixed.BusRelational
