import CasperLean.Fixed.BusDelay.Graph
import CasperLean.Fixed.BusDelay.Cache

namespace Casper.Fixed.BusDelay
open Casper.HW Casper.Blocks

/-- After direct-child search, a missing or replaced path has no prior instance.
Only the arbitrary-size expander inherits an unsupplied outputNum. -/
structure Prior where
  data : Option (BusExpand.Value × BusExpand.State)
  control : Option BusExpand.State
  join : Option (BusCreate.Cache × Netlist BC)

def vacant : Prior := ⟨none,none,none⟩

structure Context where
  hash : Hash
  eh : BusExpand.Hash
  ch : BusCreate.Hash
  lib : Bool
  emptyOK : String → Bool
  interrupted : Bool

def inherited (p : Prior) := (p.data.map Prod.fst).getD (BusExpand.scalar 2)

def dataHit (e : Context) (p : Prior) (c : Config) : Bool :=
  match p.data with
  | none => false
  | some (v,s) => BusExpand.sameExact e.eh s.cache (dataArgs c.ws v)

def controlHit (e : Context) (p : Prior) (c : Config) : Bool :=
  c.enable && match p.control with
    | none => false
    | some s => BusExpand.sameExact e.eh s.cache (controlArgs c.ws.length)

def joinHit (e : Context) (p : Prior) (c : Config) : Bool :=
  match p.join with
  | none => false
  | some (k,_) => BusCreate.sameState e.ch k (createArgs c.ws.length)

def update (e : Context) (p : Prior) (c : Config) : Prior :=
  let v := inherited p
  let n := c.ws.length
  ⟨if dataHit e p c then p.data else
    some (v,⟨BusExpand.save e.eh e.lib (dataArgs c.ws v),BusExpand.draw (split c.ws),
      BusExpand.display (split c.ws)⟩),
   if c.enable then
     if controlHit e p c then p.control else
       some ⟨BusExpand.save e.eh e.lib (controlArgs n),BusExpand.draw (controls n),
         BusExpand.display (controls n)⟩
   else none,
   if joinHit e p c then p.join else
     some (BusCreate.save e.ch e.lib (createArgs n),BusCreate.drawing n)⟩

theorem child_decisions (e : Context) (p : Prior) (c : Config) :
    dataHit e p c = p.data.any (fun (v,s) =>
      BusExpand.sameExact e.eh s.cache (dataArgs c.ws v)) ∧
    controlHit e p c = (c.enable && p.control.any (fun s =>
      BusExpand.sameExact e.eh s.cache (controlArgs c.ws.length))) ∧
    joinHit e p c = p.join.any (fun (k,_) =>
      BusCreate.sameState e.ch k (createArgs c.ws.length)) ∧
    inherited p = (p.data.map Prod.fst).getD (BusExpand.scalar 2) := by
  rcases p with ⟨_ | ⟨v,s⟩,_ | z,_ | ⟨k,g⟩⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩

def Exact (hash : BusExpand.Hash) (s : BusExpand.State) (args : BusExpand.Args) : Prop :=
  s.cache.version = some 3 ∧ s.cache.hash = some (hash (BusExpand.key args)) ∧
  s.cache.snapshot = some ⟨BusExpand.defaults,args⟩ ∧
  s.cache.parameterCell = some BusExpand.defaults ∧ s.cache.parameters.length = args.length ∧
  ∀ x ∈ args, BusExpand.findKey x.1 s.cache.parameters = some x.2

theorem child_keys (e : Context) (c : Config) (v : BusExpand.Value) (s z : BusExpand.State)
    (k : BusCreate.Cache) (g : Netlist BC) :
    let p : Prior := ⟨some (v,s),some z,some (k,g)⟩
    (dataHit e p c = true ↔ Exact e.eh s (dataArgs c.ws v)) ∧
    (controlHit e p c = true ↔ c.enable = true ∧ Exact e.eh z (controlArgs c.ws.length)) ∧
    (joinHit e p c = true ↔ k.version = some 3 ∧
      k.state = some (e.ch (BusCreate.key (createArgs c.ws.length))) ∧
      k.snapshot = some ⟨[("inputNum",.integral .double 2)],createArgs c.ws.length⟩) := by
  refine ⟨BusExpand.hit_iff _ _ _,?_,BusCreate.cache_exact _ _ _⟩
  simp only [controlHit,Bool.and_eq_true,BusExpand.hit_iff,Exact]

/-- Each transition is quantified over both other paths, including stale instances. -/
theorem independent (e : Context) (p : Prior) (c : Config) :
    (update e p c).data =
      (if dataHit e p c then p.data else
        some (inherited p,⟨BusExpand.save e.eh e.lib (dataArgs c.ws (inherited p)),
          BusExpand.draw (split c.ws),BusExpand.display (split c.ws)⟩)) ∧
    (update e p c).control =
      (if controlHit e p c then p.control else if c.enable then
        some ⟨BusExpand.save e.eh e.lib (controlArgs c.ws.length),
          BusExpand.draw (controls c.ws.length),BusExpand.display (controls c.ws.length)⟩
       else none) ∧
    (update e p c).join =
      (if joinHit e p c then p.join else
        some (BusCreate.save e.ch e.lib (createArgs c.ws.length),BusCreate.drawing c.ws.length)) := by
  refine ⟨rfl,?_,rfl⟩
  cases he : c.enable <;> simp [update,controlHit,he]

theorem fresh_children (e : Context) (c : Config) :
    dataHit e vacant c = false ∧ controlHit e vacant c = false ∧ joinHit e vacant c = false ∧
    inherited vacant = BusExpand.scalar 2 ∧
    (update e vacant c).data.map (fun p => p.2.graph) = some (BusExpand.draw (split c.ws)) ∧
    (update e vacant c).control.map BusExpand.State.graph =
      (if c.enable then some (BusExpand.draw (controls c.ws.length)) else none) ∧
    (update e vacant c).join.map Prod.snd = some (BusCreate.drawing c.ws.length) := by
  cases he : c.enable <;> simp [vacant,update,dataHit,controlHit,joinHit,inherited,he]

theorem data_transition (e : Context) (p : Prior) (c : Config) (v : BusExpand.Value)
    (s : BusExpand.State) (hs : p.data = some (v,s)) :
    inherited p = v ∧
    (if BusExpand.sameExact e.eh s.cache (dataArgs c.ws v) then
      (update e p c).data = some (v,s) else
      ∃ next, (update e p c).data = some (v,next) ∧
        next.cache = BusExpand.save e.eh e.lib (dataArgs c.ws v) ∧
        next.graph = BusExpand.draw (split c.ws) ∧
        BusExpand.findKey "outputNum" next.cache.parameters = some v) := by
  rw [(independent e p c).1]
  simp only [inherited,dataHit,hs,Option.map_some,Option.getD_some]
  split
  · exact ⟨trivial,rfl⟩
  · exact ⟨trivial,_,rfl,rfl,rfl,rfl⟩

theorem control_transition (e : Context) (p : Prior) (c : Config) (s : BusExpand.State)
    (hs : p.control = some s) :
    (update e p c).control = if c.enable then
      if BusExpand.sameExact e.eh s.cache (controlArgs c.ws.length) then some s else
      some ⟨BusExpand.save e.eh e.lib (controlArgs c.ws.length),BusExpand.draw (controls c.ws.length),
        BusExpand.display (controls c.ws.length)⟩ else none := by
  cases he : c.enable <;> simp [update,controlHit,hs,he]

theorem join_transition (e : Context) (p : Prior) (c : Config) (k : BusCreate.Cache)
    (g : Netlist BC) (hs : p.join = some (k,g)) :
    (update e p c).join = if BusCreate.sameState e.ch k (createArgs c.ws.length) then some (k,g)
      else some (BusCreate.save e.ch e.lib (createArgs c.ws.length),BusCreate.drawing c.ws.length) := by
  simp [update,joinHit,hs]

theorem stale_retained (e : Context) (c : Config) (p : Prior)
    (hd : dataHit e p c = true) (he : controlHit e p c = true) (hj : joinHit e p c = true) :
    update e p c = p := by
  have ha := (Bool.and_eq_true _ _).mp he
  simp [update,hd,he,hj,ha.1]

end Casper.Fixed.BusDelay
