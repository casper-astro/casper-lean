import CasperLean.Fixed.BusRelational.Graph
import CasperLean.Fixed.BusRelational.Cache
import CasperLean.Fixed.BusDelay.Children

namespace Casper.Fixed.BusRelational
open Casper.HW Casper.Blocks
open BusDelay (controlArgs createArgs controls)

abbrev Context := BusDelay.Context
abbrev DataChild := Option (BusExpand.Value × BusExpand.State)

structure Prior where
  a : DataChild
  b : DataChild
  control : Option BusExpand.State
  join : Option (BusCreate.Cache × Netlist BC)

def vacant : Prior := ⟨none,none,none,none⟩

def inherited (p : DataChild) := (p.map Prod.fst).getD (BusExpand.scalar 2)
def counts (p : Prior) : Counts := (inherited p.a,inherited p.b)

def dataHit (e : Context) (p : DataChild) (ls : List BusExpand.Lane) : Bool :=
  p.any fun (v,s) => expandHit e.eh s.cache (dataArgs (encode ls) v)

def controlHit (e : Context) (p : Prior) (c : Config) : Bool :=
  c.enable && p.control.any fun s => expandHit e.eh s.cache (controlArgs c.n)

def joinHit (e : Context) (p : Prior) (c : Config) : Bool :=
  p.join.any fun (k,_) => BusCreate.sameState e.ch k (createArgs c.n)

def fresh (e : Context) (args : BusExpand.Args) (d : BusExpand.Config) : BusExpand.State :=
  ⟨expandSave e.eh e.lib args,BusExpand.draw d,BusExpand.display d⟩

def updateData (e : Context) (p : DataChild) (ls : List BusExpand.Lane) : DataChild :=
  let v := inherited p
  if dataHit e p ls then p else some (v,fresh e (dataArgs (encode ls) v) (split ls))

def update (e : Context) (p : Prior) (c : Config) : Prior :=
  ⟨updateData e p.a c.a,updateData e p.b c.b,
   if c.enable then
     if controlHit e p c then p.control else some (fresh e (controlArgs c.n) (controls c.n))
   else none,
   if joinHit e p c then p.join else
     some (BusCreate.save e.ch e.lib (createArgs c.n),BusCreate.drawing c.n)⟩

theorem child_keys (e : Context) (c : Config) (u v : BusExpand.Value) (x y z : BusExpand.State)
    (k : BusCreate.Cache) (g : Netlist BC) :
    let p : Prior := ⟨some (u,x),some (v,y),some z,some (k,g)⟩
    counts p = (u,v) ∧
    (dataHit e p.a c.a = true ↔ Exact e.eh x.cache (dataArgs (encode c.a) u)) ∧
    (dataHit e p.b c.b = true ↔ Exact e.eh y.cache (dataArgs (encode c.b) v)) ∧
    (controlHit e p c = true ↔ c.enable = true ∧ Exact e.eh z.cache (controlArgs c.n)) ∧
    (joinHit e p c = true ↔ k.version = some 3 ∧ k.state = some (e.ch (BusCreate.key (createArgs c.n))) ∧
      k.snapshot = some ⟨[("inputNum",.integral .double 2)],createArgs c.n⟩) := by
  refine ⟨rfl,expand_hit_iff _ _ _,expand_hit_iff _ _ _,?_,BusCreate.cache_exact _ _ _⟩
  simp only [controlHit,Bool.and_eq_true,Option.any_some,expand_hit_iff]

theorem data_transition (e : Context) (p : DataChild) (ls : List BusExpand.Lane) :
    let v := (p.map Prod.fst).getD (BusExpand.scalar 2)
    let a := dataArgs (encode ls) v
    inherited p = v ∧
    (dataHit e p ls = true ↔ ∃ s, p = some (v,s) ∧ Exact e.eh s.cache a) ∧
    updateData e p ls = if dataHit e p ls then p else
      some (v,⟨expandSave e.eh e.lib a,BusExpand.draw (split ls),BusExpand.display (split ls)⟩) := by
  refine ⟨rfl,?_,rfl⟩
  rcases p with _|⟨v,s⟩ <;> simp [dataHit,expand_hit_iff]

theorem independent (e : Context) (p : Prior) (c : Config) :
    (update e p c).a = updateData e p.a c.a ∧ (update e p c).b = updateData e p.b c.b ∧
    (controlHit e p c = (c.enable && p.control.any fun s =>
      expandHit e.eh s.cache (controlArgs c.n))) ∧
    (joinHit e p c = p.join.any fun (k,_) => BusCreate.sameState e.ch k (createArgs c.n)) ∧
    (update e p c).control =
      (if controlHit e p c then p.control else if c.enable then
        some ⟨expandSave e.eh e.lib (controlArgs c.n),BusExpand.draw (controls c.n),
          BusExpand.display (controls c.n)⟩ else none) ∧
    (update e p c).join =
      (if joinHit e p c then p.join else
        some (BusCreate.save e.ch e.lib (createArgs c.n),BusCreate.drawing c.n)) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl⟩
  cases he : c.enable <;> simp [update,controlHit,he,fresh]

theorem fresh_children (e : Context) (c : Config) :
    counts vacant = (BusExpand.scalar 2,BusExpand.scalar 2) ∧
    dataHit e vacant.a c.a = false ∧ dataHit e vacant.b c.b = false ∧
    controlHit e vacant c = false ∧ joinHit e vacant c = false ∧
    (update e vacant c).a.map (fun y => y.2.graph) = some (BusExpand.draw (split c.a)) ∧
    (update e vacant c).b.map (fun y => y.2.graph) = some (BusExpand.draw (split c.b)) ∧
    (update e vacant c).control.map BusExpand.State.graph =
      (if c.enable then some (BusExpand.draw (controls c.n)) else none) ∧
    (update e vacant c).join.map Prod.snd = some (BusCreate.drawing c.n) := by
  cases he : c.enable <;> exact ⟨rfl,rfl,rfl,by simp [controlHit,vacant,he],rfl,rfl,rfl,
    by simp [update,vacant,controlHit,he,fresh],rfl⟩

def seeded (e : Context) (c : Config) (v : Counts) (x y z : BusExpand.State)
    (g : Netlist BC) (a b en j : Bool) : Prior :=
  ⟨some (v.1,{x with cache := expandSave e.eh (!a) (dataArgs (encode c.a) v.1)}),
   some (v.2,{y with cache := expandSave e.eh (!b) (dataArgs (encode c.b) v.2)}),
   some {z with cache := expandSave e.eh (!en) (controlArgs c.n)},
   some (BusCreate.save e.ch (!j) (createArgs c.n),g)⟩

/-- All sixteen combinations when CE is enabled. Matching child keys
retain even a damaged prior drawing. -/
theorem independent_reachable (e : Context) (c : Config) (v : Counts) (x y z : BusExpand.State)
    (g : Netlist BC) (a b en j : Bool) :
    let p := seeded e c v x y z g a b en j
    dataHit e p.a c.a = a ∧ dataHit e p.b c.b = b ∧
    controlHit e p c = (c.enable && en) ∧ joinHit e p c = j ∧
    (update e p c).a.map (fun w => w.2.graph) =
      some (if a then x.graph else BusExpand.draw (split c.a)) ∧
    (update e p c).b.map (fun w => w.2.graph) =
      some (if b then y.graph else BusExpand.draw (split c.b)) ∧
    (update e p c).control.map BusExpand.State.graph =
      (if c.enable then some (if en then z.graph else BusExpand.draw (controls c.n)) else none) ∧
    (update e p c).join.map Prod.snd = some (if j then g else BusCreate.drawing c.n) := by
  intro p
  have test (f : Bool) (args : BusExpand.Args) (h : (args.map Prod.fst).Nodup) :
      expandHit e.eh (expandSave e.eh (!f) args) args = f := by
    cases f
    · exact (expand_saved _ _ h).2
    · exact (expand_saved _ _ h).1
  have ha : dataHit e p.a c.a = a := test a (dataArgs (encode c.a) v.1) (by simp [dataArgs])
  have hb : dataHit e p.b c.b = b := test b (dataArgs (encode c.b) v.2) (by simp [dataArgs])
  have hz : controlHit e p c = (c.enable && en) :=
    congrArg (c.enable && ·) (test en (controlArgs c.n) (by simp [controlArgs]))
  have hj : joinHit e p c = j := by
    apply Bool.eq_iff_iff.mpr
    change BusCreate.sameState e.ch (BusCreate.save e.ch (!j) (createArgs c.n))
      (createArgs c.n) = true ↔ _
    rw [(BusCreate.save_exact _ _ _ _).2]
    simp
  refine ⟨ha,hb,hz,hj,?_,?_,?_,?_⟩
  · simp only [update,updateData,ha]; cases a <;> rfl
  · simp only [update,updateData,hb]; cases b <;> rfl
  · simp only [update,hz]; cases c.enable <;> cases en <;> rfl
  · simp only [update,hj]; cases j <;> rfl

def withSingle (e : Context) (args : BusExpand.Args) (s : BusExpand.State) : BusExpand.State :=
  {s with cache := retyped e.eh args}

theorem retyped_data (e : Context) (ls : List BusExpand.Lane) (v : BusExpand.Value)
    (s : BusExpand.State) :
    let p : DataChild := some (v,withSingle e (dataArgs (encode ls) v) s)
    dataHit e p ls = true ∧ updateData e p ls = p := by
  intro p
  have hh : dataHit e p ls = true :=
    (cell_vs_snapshot e.eh (dataArgs (encode ls) v) (by simp [dataArgs])).2.2.1
  exact ⟨hh,by simp [updateData,hh]⟩

theorem retyped_control (e : Context) (c : Config) (s : BusExpand.State) (p : Prior) :
    let old := {p with control := some (withSingle e (controlArgs c.n) s)}
    controlHit e old c = c.enable ∧
    (update e old c).control = if c.enable then old.control else none := by
  intro old
  have hh : controlHit e old c = c.enable := by
    have hz := (cell_vs_snapshot e.eh (controlArgs c.n) (by simp [controlArgs])).2.2.1
    simp [old,controlHit,withSingle,hz]
  refine ⟨hh,?_⟩
  rw [(independent e old c).2.2.2.2.1,hh]
  cases c.enable <;> rfl

end Casper.Fixed.BusRelational
