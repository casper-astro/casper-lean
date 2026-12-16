import CasperLean.Fixed.BusScale.Lifecycle
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Fixed.BusScale
open Casper.HW Casper.Blocks

def loaded (s : State) : Option Installed := do
  let g ← s.graph
  let (_,b) ← s.children.expand
  let (_,j) ← s.children.create
  return ⟨g,b.graph,j⟩

/-- No graph integrity is inferred from a cache key. Only child hits need
coherence. Both caches are independent of the parent and of one another. -/
def Coherent (e : Context) (p : Prior) (c : Config) : Prop :=
  (splitHit e p c = true → ∃ v s, p.expand = some (v,s) ∧
    s.graph = BusExpand.draw (splitConfig c)) ∧
  (joinHit e p c = true → ∃ k, p.create = some (k,BusCreate.drawing c.lanes.length))

theorem assembled (e : Context) (old : State) (a : Args) (c : Config)
    (h : Coherent e old.children c) :
    loaded (rebuild e old a c).after = some (install c (inherited old.children)) := by
  have hs : ∃ v s, (update e old.children c).expand = some (v,s) ∧
      s.graph = BusExpand.draw (splitConfig c) := by
    rw [(independent _ _ _).1]
    split
    · exact h.1 (by assumption)
    · exact ⟨_,_,rfl,rfl⟩
  have hj : ∃ k, (update e old.children c).create = some (k,BusCreate.drawing c.lanes.length) := by
    rw [(independent _ _ _).2]
    split
    · exact h.2 (by assumption)
    · exact ⟨_,rfl⟩
  obtain ⟨v,s,hs,hg⟩ := hs
  obtain ⟨k,hj⟩ := hj
  simp [loaded,rebuild,hs,hg,hj,install]

def Contract (c : Config) (v : BusExpand.Value) (g : Installed) : Prop :=
  Legal c ∧ g.parent = required c v ∧
  g.split = BusExpand.draw (splitConfig c) ∧ g.join = bcBase c.lanes.length ∧
  (∀ test, BusExpand.resolve test (expandArgs (describe c) v) = some (splitConfig c)) ∧
  (∀ xs side t, run g xs side t =
    expected c.lanes (xs t) :: (if c.misc then [side t] else [])) ∧
  ∀ x : BusExpand.Word, BusExpand.total c.lanes ≤ x.width →
    ∀ i : Nat, i < c.lanes.length →
    ∃ y, data g (some x) = some y ∧ y.ty = {w := BusExpand.total c.lanes} ∧
      field (c.lanes.map BusExpand.Lane.width) y.bits i =
        field (c.lanes.map BusExpand.Lane.width) (top c.lanes x) i

theorem complete (c : Config) (v : BusExpand.Value) (h : Legal c) :
    Contract c v (install c v) := by
  refine ⟨h,graph_exact c v h,rfl,BusCreate.drawing_exact _ h.1,expand_resolves c h v,
    all_histories c v h,?_⟩
  intro x hw i hi
  obtain ⟨y,hy,ht,hb,_⟩ := downstream c v h x hw i hi
  exact ⟨y,hy,ht,hb⟩

theorem delivery (e : Context) (old : State) (mask : String) (a : Args) (r : Prior)
    (p : Plan) (c : Config) (hv : validated e mask a = some (some p))
    (hm : hit e.hash old.cache a = false) (ok : e.interrupted = false)
    (hc : elaborate p = some c) (coherent : Coherent e old.children c) :
    describe c = p ∧ ∃ g, loaded (init e old mask a r).after = some g ∧
      Contract c (inherited old.children) g := by
  obtain ⟨hl,hp⟩ := elaborate_sound _ _ hc
  rw [redraw _ _ _ _ _ _ _ hv hm ok hc]
  exact ⟨hp,_,assembled _ _ _ _ coherent,complete _ _ hl⟩

theorem fresh (e : Context) (old : State) (mask : String) (a : Args) (r : Prior)
    (c : Config) (hv : validated e mask a = some (some (describe c)))
    (ok : e.interrupted = false) (hc : Legal c) :
    let s : State := ⟨expire old.cache,none,⟨none,none⟩⟩
    ∃ g, loaded (init e s mask a r).after = some g ∧ Contract c (BusExpand.scalar 2) g :=
  (delivery e ⟨expire old.cache,none,⟨none,none⟩⟩ mask a r _ c hv
    (expired _ _ _).2 ok (all_legal c hc) (by simp [Coherent,splitHit,joinHit])).2

theorem configurations_exhaustive (e : Context) (old : State) (mask : String) (a : Args)
    (r : Prior) :
    let z := init e old mask a r
    (validated e mask a = none ∧ z = ⟨.rejected,old,[.check]⟩) ∨
    ∃ p, validated e mask a = some p ∧
      ((hit e.hash old.cache a = true ∧ z = ⟨.reused,old,[.check,.lookup]⟩) ∨
       (hit e.hash old.cache a = false ∧
         ((z = failure old r ∧ ∀ hash b, hit hash z.after.cache b = false) ∨
          (p = none ∧ z = clear e a) ∨
          ∃ c, p = some (describe c) ∧ Legal c ∧ z = rebuild e old a c ∧
            (Coherent e old.children c → ∃ g, loaded z.after = some g ∧
              Contract c (inherited old.children) g)))) := by
  dsimp only
  cases hv : validated e mask a with
  | none => exact Or.inl ⟨rfl,by simp [init,hv]⟩
  | some q =>
    refine Or.inr ⟨q,rfl,?_⟩
    cases hh : hit e.hash old.cache a with
    | true => exact Or.inl ⟨rfl,retained _ _ _ _ _ _ hv hh⟩
    | false =>
      refine Or.inr ⟨rfl,?_⟩
      have hf (he : init e old mask a r = failure old r) :
          init e old mask a r = failure old r ∧
          ∀ hash b, hit hash (init e old mask a r).after.cache b = false := by
        rw [he]
        exact ⟨rfl,fun hash b => (expired hash old.cache b).2⟩
      cases hi : e.interrupted with
      | true => exact Or.inl (hf (by simp [init,hv,hh,hi]))
      | false =>
        cases q with
        | none => exact Or.inr (Or.inl ⟨rfl,by simp [init,hv,hh,hi]⟩)
        | some p =>
          cases hp : elaborate p with
          | none => exact Or.inl (hf (by simp [init,hv,hh,hi,hp]))
          | some c =>
            obtain ⟨hl,he⟩ := elaborate_sound _ _ hp
            exact Or.inr (Or.inr ⟨c,congrArg some he.symm,hl,by simp [init,hv,hh,hi,hp],
              fun ho => (delivery _ _ _ _ _ _ _ hv hh hi hp ho).2⟩)

end Casper.Fixed.BusScale

namespace Casper.Fixed.BusScale
namespace Simulink
open Casper.Simulink Casper.HW Casper.Blocks

variable (c : Config) (miscTy : Ty)

def inputs : Ports :=
  join (single (packed (BusExpand.total c.lanes))) (bus (Fin c.misc.toNat) miscTy)

def outputs : Ports :=
  inputs c miscTy

def word (x : Stream (inputs c miscTy)) (t : Nat) : BusExpand.Sample :=
  some ⟨BusExpand.total c.lanes, ((x t).data (.inl ())).toNat, 0, .unsigned⟩

def sidePin (x : Stream (inputs c miscTy)) (t : Nat) : Option TV :=
  if h : 0 < c.misc.toNat then some ((x t).tv (.inr ⟨0, h⟩)) else none

def decode (x : Stream (inputs c miscTy)) (t : Nat) (ys : List (Option TV)) :
    PortFrame (outputs c miscTy) :=
  ⟨fun i => Bridge.unpack ((outputs c miscTy).ty i)
    (ys.getD (Sum.elim (fun _ => 0) (fun _ => 1) i) none),
    shift 0 false (pulses x) t⟩

def block (v : BusExpand.Value) : SimulinkBlock (inputs c miscTy) (outputs c miscTy) :=
  ⟨fun x t => decode c miscTy x t
    (run (install c v) (word c miscTy x) (sidePin c miscTy x) t)⟩

theorem spec (v : BusExpand.Value) (h : Legal c) :
    Spec (block c miscTy v) (fun x t =>
      decode c miscTy x t (expected c.lanes (word c miscTy x t) ::
        (if c.misc then [sidePin c miscTy x t] else []))) := by
  intro x
  funext t
  exact congrArg (decode c miscTy x t) ((complete c v h).2.2.2.2.2.1 _ _ t)

theorem sync (v : BusExpand.Value) :
    SyncContract (block c miscTy v) 0 := ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end Casper.Fixed.BusScale
