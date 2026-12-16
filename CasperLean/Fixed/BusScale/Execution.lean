import CasperLean.Fixed.BusScale.Graph

namespace Casper.Fixed.BusScale
open Casper.HW Casper.Blocks
open BusExpand (Word Lane Sample Event)

def typed (v : Word) : TV :=
  ⟨⟨v.width,if v.kind = .signed then .signed else .unsigned,v.bp,v.kind = .boolean⟩,v.bits⟩

theorem typed_lane (w : Word) (f : Int) :
    (Prim.scale f).evalComb [typed w] =
      some ⟨⟨w.width, if w.kind = .signed then .signed else .unsigned, w.bp - f,
        decide (w.kind = .boolean)⟩, w.bits⟩ := rfl

def lookup (g : Graph) (k : Id) := g.nodes.lookup k

theorem found (c : Config) (v : BusExpand.Value) (k : Id) (b : Block)
    (hm : (k,b) ∈ (draw c v).nodes) : lookup (draw c v) k = some b := by
  have hu := unique_ids c v
  unfold lookup
  generalize (draw c v).nodes = ns at *
  induction ns with
  | nil => contradiction
  | cons n ns ih =>
    simp only [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.mp hm with rfl|ht
    · simp
    have ne : k ≠ n.1 := by
      intro he
      exact hu.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) ht)
    simp [List.lookup,beq_eq_false_iff_ne.mpr ne,ih ht hu.2]

def applyScale (f : Int) (x : Sample) : Option TV :=
  x.bind fun w => (Prim.scale f).evalComb [typed w]

/-- Follow a numbered bus_expand output through the matching Scale and into
the corresponding input of bus_create. Missing drivers yield absent values. -/
def route (g : Graph) (e : Event) : Option TV := do
  let (.model p,x) := e | none
  let .scale _ f ← lookup g (.scale p) | none
  if (⟨.debus,p,.scale p,1⟩ : Edge) ∈ g.wires ∧ (⟨.scale p,1,.bussify,p⟩ : Edge) ∈ g.wires
    then applyScale f x else none

theorem routed (c : Config) (v : BusExpand.Value) (h : Legal c) (x : Sample)
    (i : Nat) (hi : i < c.lanes.length) :
    route (draw c v) (.model (i+1),x) =
      x.map (fun w => ⟨{(typed w).ty with bp := w.bp - c.factors.getD i 0},w.bits⟩) := by
  obtain ⟨hb,he,ht,_⟩ := lane_route c v h i hi
  have hf : i < c.factors.length := by rw [h.2.2.2.2]; exact hi
  cases x <;> simp [route,found _ _ _ _ hb,he,ht,applyScale,List.getElem?_eq_getElem hf]
  rfl

structure Installed where
  parent : Graph
  split : BusExpand.Graph
  join : Netlist BC

def install (c : Config) (v : BusExpand.Value) : Installed :=
  ⟨draw c v,BusExpand.draw (splitConfig c),BusCreate.drawing c.lanes.length⟩

def data (a : Installed) (x : Sample) : Option TV := do
  let g := a.parent
  let .input 1 ← lookup g .din | none
  let .expand _ ← lookup g .debus | none
  let .create _ ← lookup g .bussify | none
  let .output 1 ← lookup g .dout | none
  if (⟨.din,1,.debus,1⟩ : Edge) ∈ g.wires ∧ (⟨.bussify,1,.dout,1⟩ : Edge) ∈ g.wires then
    pack a.join ((BusExpand.cycle a.split x).map (route g))
  else none

def cycle (a : Installed) (x : Sample) (side : Option TV) : List (Option TV) :=
  let g := a.parent
  data a x :: (if (Id.misco,Block.output 2) ∈ g.nodes then
    [if (Id.misci,Block.input 2) ∈ g.nodes ∧ (⟨.misci,1,.misco,1⟩ : Edge) ∈ g.wires
      then side else none] else [])

def run (a : Installed) (xs : Nat → Sample) (side : Nat → Option TV) (t : Nat) :=
  cycle a (xs t) (side t)

theorem same_cycle (a : Installed) (xs : Nat → Sample) (side : Nat → Option TV) (t : Nat) :
    run a xs side t = cycle a (xs t) (side t) := by simp only [run]

theorem interface (c : Config) (v : BusExpand.Value) (x : Sample) (side : Option TV) :
    cycle (install c v) x side = data (install c v) x :: (if c.misc then [side] else []) := by
  cases hm : c.misc <;> simp [cycle,install,draw,generatedNodes,generatedWires,hm]

theorem data_path (c : Config) (v : BusExpand.Value) (x : Sample) :
    data (install c v) x = pack (BusCreate.drawing c.lanes.length)
      ((BusExpand.cycle (BusExpand.draw (splitConfig c)) x).map (route (draw c v))) := by
  have a : (Id.din,Block.input 1) ∈ (draw c v).nodes := by simp [draw,generatedNodes]
  have b : (Id.debus,Block.expand (expandArgs (describe c) v)) ∈ (draw c v).nodes :=
    by simp [draw,generatedNodes]
  have d : (Id.bussify,Block.create (createArgs c.lanes.length)) ∈ (draw c v).nodes :=
    by simp [draw,generatedNodes]
  have e : (Id.dout,Block.output 1) ∈ (draw c v).nodes := by simp [draw,generatedNodes]
  have hw : (⟨.din,1,.debus,1⟩ : Edge) ∈ (draw c v).wires ∧
      (⟨.bussify,1,.dout,1⟩ : Edge) ∈ (draw c v).wires := by simp [draw, generatedWires]
  simp only [data,install,found _ _ _ _ a,found _ _ _ _ b,found _ _ _ _ d,found _ _ _ _ e,
    bind, Option.bind_some]
  erw [ite_eq_left hw]

/-- Independent MSB-relative specification at arbitrary offsets. -/
def extract (v : Sample) (off : Nat) (l : Lane) : Option TV := do
  let x ← v
  if off + l.width ≤ x.width then
    some ⟨{w := l.width},x.bits / 2^(x.width-off-l.width) % 2^l.width⟩
  else none

def fields (v : Sample) (off : Nat) : List Lane → List (Option TV)
  | [] => []
  | l::ls => extract v off l :: fields v (off + l.width) ls

def erase (y : Option TV) := y.map (fun w => (⟨{w := w.ty.w},w.bits⟩ : TV))

theorem routes_correct (c : Config) (v : BusExpand.Value) (h : Legal c) (x : Sample)
    (ls : List Lane) (a i : Nat) (bound : i + ls.length ≤ c.lanes.length)
    (kept : ∀ l ∈ ls, l.kept = true) :
    let events := (BusExpand.layoutFrom a (i+1) ls).flatMap fun s =>
      BusExpand.emit (splitConfig c).switches s (BusExpand.field s x)
    (events.map (route (draw c v))).map erase = fields x a ls := by
  induction ls generalizing a i with
  | nil => rfl
  | cons l ls ih =>
    rw [List.length_cons] at bound
    have ht := ih (a + l.width) (i+1) (by omega) (fun y hy => kept _ (by simp [hy]))
    simp only [BusExpand.layoutFrom,kept l (by simp),↓reduceIte,List.flatMap_cons, fields]
    change erase (route (draw c v)
      (.model (i+1), BusExpand.field ⟨l,ls.length+1,i+1,a⟩ x)) :: _ = _
    rw [routed _ _ h _ _ (by omega)]
    congr 1
    · cases x <;> simp [erase,BusExpand.field,extract,typed]

theorem pack_erase (ys : List (Option TV)) :
    busPackOptional (ys.map erase) = busPackOptional ys := by
  let cast := fun w : TV => (⟨{w := w.ty.w},w.bits⟩ : TV)
  have he : (ys.map erase).mapM id = (ys.mapM id).map (List.map cast) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      cases y <;> simp [List.mapM_cons,ih,erase]
      cases ys.mapM id <;> rfl
  rw [busPackOptional,he,busPackOptional]
  cases ys.mapM id <;> simp [cast,Function.comp_def]

theorem fields_length (x : Sample) (a : Nat) (ls : List Lane) :
    (fields x a ls).length = ls.length := by
  induction ls generalizing a <;> simp [fields, *]

theorem data_exact (c : Config) (v : BusExpand.Value) (h : Legal c) (x : Sample) :
    data (install c v) x = busPackOptional (fields x 0 c.lanes) := by
  rw [data_path,BusExpand.cycle_exact _ h.2.2.1]
  let ys := (BusExpand.expected (splitConfig c) x).map (route (draw c v))
  have hr : ys.map erase = fields x 0 c.lanes :=
    routes_correct c v h x c.lanes 0 0 (by simp) h.2.2.2.1
  have hn : ys.length = c.lanes.length := by
    rw [← List.length_map (f := erase),hr,fields_length]
  change pack (BusCreate.drawing c.lanes.length) ys = _
  rw [← hn,pack_correct _ (hn.symm ▸ h.1),← pack_erase,hr]

end Casper.Fixed.BusScale
