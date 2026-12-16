import CasperLean.Fixed.BusRelational.Graph
import CasperLean.Fixed.BusRelational.Split

namespace Casper.Fixed.BusRelational
open Casper.HW Casper.Blocks
open BusDelay (Inputs controls controlArgs createArgs clocked)

def lookup (g : Graph) (k : Id) := g.nodes.lookup k

theorem found (c : Config) (v : Counts) (k : Id) (b : Block)
    (hm : (k,b) ∈ (draw c v).nodes) : lookup (draw c v) k = some b := by
  have hu := unique_ids c v
  unfold lookup
  generalize (draw c v).nodes = ns at *
  induction ns with
  | nil => contradiction
  | cons n ns ih =>
    simp only [List.map_cons,List.nodup_cons] at hu
    rcases List.mem_cons.mp hm with rfl|ht
    · simp
    have ne : k ≠ n.1 := by
      intro he
      exact hu.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) ht)
    simp [List.lookup,beq_eq_false_iff_ne.mpr ne,ih ht hu.2]

def feed (g : Graph) (src dst : Id) (port : Nat) : Option Nat := do
  let .input k ← lookup g src | none
  let .expand args ← lookup g dst | none
  if k = port ∧ (⟨src,1,dst,1⟩ : Edge) ∈ g.wires then
    return (← BusExpand.resolve (fun _ => false) args).lanes.length
  else none

theorem feeds (c : Config) (v : Counts) (h : Legal c) :
    feed (draw c v) .a .da 1 = some c.a.length ∧
    feed (draw c v) .b .db 2 = some c.b.length ∧
    (c.enable = true → feed (draw c v) .en .control 3 = some c.n) := by
  obtain ⟨ha,hb,hz,_⟩ := children_resolve c h v.1 v.2 (fun _ => false)
  have a := found c v .a (.input 1) (by simp [draw,generatedNodes])
  have b := found c v .b (.input 2) (by simp [draw,generatedNodes])
  have x := found c v .da (.expand (dataArgs (encode c.a) v.1)) (by simp [draw,generatedNodes])
  have y := found c v .db (.expand (dataArgs (encode c.b) v.2)) (by simp [draw,generatedNodes])
  have aw : (⟨.a,1,.da,1⟩ : Edge) ∈ (draw c v).wires := by simp [draw,generatedWires]
  have bw : (⟨.b,1,.db,1⟩ : Edge) ∈ (draw c v).wires := by simp [draw,generatedWires]
  refine ⟨by simp [feed,a,x,aw,ha,split],by simp [feed,b,y,bw,hb,split],?_⟩
  intro he
  have e := found c v .en (.input 3) (by simp [draw,generatedNodes,he])
  have z := found c v .control (.expand (controlArgs c.n)) (by simp [draw,generatedNodes,he])
  have ew : (⟨.en,1,.control,1⟩ : Edge) ∈ (draw c v).wires := by simp [draw,generatedWires,he]
  simp [feed,e,z,ew,hz,controls]

def routed (g : Installed) (ins : Inputs) (q t : Nat) : Option TV := do
  let p := q+1
  let .compare r l en ← lookup g.parent (.rel p) | none
  let i := q % (← feed g.parent .a .da 1)
  let j := q % (← feed g.parent .b .db 2)
  if (⟨.da,i+1,.rel p,1⟩ : Edge) ∈ g.parent.wires ∧
     (⟨.db,j+1,.rel p,2⟩ : Edge) ∈ g.parent.wires ∧
     (⟨.rel p,1,.join,p⟩ : Edge) ∈ g.parent.wires then
    let x := fun s => readPort g.a i (BusCreate.sample ins 0 s)
    let y := fun s => readPort g.b j (BusCreate.sample ins 1 s)
    if en then
      let cg ← g.control
      let n ← feed g.parent .en .control 3
      if q < n ∧ (⟨.control,p,.rel p,3⟩ : Edge) ∈ g.parent.wires then
        enabledAt r l x y (fun s => BusDelay.readPort cg q (BusCreate.sample ins 2 s)) t
      else none
    else compareAt r l x y t
  else none

theorem no_omitted_ports (c : Config) (v : Counts) (h : Legal c) (q : Nat) (hq : q < c.n)
    (x y : Option TV) :
    let i := q%c.a.length
    let j := q%c.b.length
    let g := install c v
    (⟨.da,i+1,.rel (q+1),1⟩ : Edge) ∈ g.parent.wires ∧
    (⟨.db,j+1,.rel (q+1),2⟩ : Edge) ∈ g.parent.wires ∧
    (∃ a, (BusExpand.cycle g.a (BusDelay.word x))[i]? = some (.model (i+1),a)) ∧
    (∃ b, (BusExpand.cycle g.b (BusDelay.word y))[j]? = some (.model (j+1),b)) := by
  obtain ⟨_,a,b,_⟩ := lane_route c v q hq
  exact ⟨a,b,⟨_,model_port _ h.1 _ (Nat.mod_lt _ h.1.2.2) x⟩,
    ⟨_,model_port _ h.2.1 _ (Nat.mod_lt _ h.2.1.2.2) y⟩⟩

theorem lane_history (c : Config) (v : Counts) (h : Legal c)
    (ins : Inputs) (q t : Nat) (hq : q < c.n) :
    routed (install c v) ins q t = busRelationalLaneSample (spec c h) (params c) ins q t := by
  obtain ⟨node,ha,hb,hj,hce,_⟩ := lane_route c v q hq
  obtain ⟨fa,fb,fe⟩ := feeds c v h
  have hx : (fun s => readPort (BusExpand.draw (split c.a)) (q%c.a.length)
      (BusCreate.sample ins 0 s)) = busRelationalOperandA (spec c h) ins q := by
    funext s
    rw [operand _ h.1 _ (Nat.mod_lt _ h.1.2.2),busRelationalOperandA,spec,(lane_list _ _).2.1]
    rfl
  have hy : (fun s => readPort (BusExpand.draw (split c.b)) (q%c.b.length)
      (BusCreate.sample ins 1 s)) = busRelationalOperandB (spec c h) ins q := by
    funext s
    rw [operand _ h.2.1 _ (Nat.mod_lt _ h.2.1.2.2),busRelationalOperandB,spec,(lane_list _ _).2.1]
    rfl
  simp only [routed,install,found _ _ _ _ node,fa,fb,bind,Option.bind_some,ha,hb,hj,
    and_self,↓reduceIte,hx,hy,busRelationalLaneSample,params]
  by_cases he : c.enable = true
  · simp only [he,↓reduceIte,Option.bind_some,fe he,hq,hce.mpr he,and_self,
      enabled_exact,enable_field c h q hq]
    apply servicedOutput_congr
    · intro s _; rfl
    · intro s _
      unfold busRelationalEnableEvent busRelationalEnableSample busRelationalRaw BusCreate.sample
      cases busDelaySourceEnable q ((ins[2]?.bind (·[s]?)).getD none) <;> rfl
  · simp only [he]
    exact compare_exact _ _ _ _ _

def data (g : Installed) (ins : Inputs) (t : Nat) : Option TV := do
  let .create args ← lookup g.parent .join | none
  let n ← BusCreate.validate (BusCreate.resolve args)
  let .output 1 ← lookup g.parent .out | none
  if (⟨.join,1,.out,1⟩ : Edge) ∈ g.parent.wires then
    BusScale.pack g.join ((List.range n).map fun q => routed g ins q t)
  else none

theorem data_history (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (t : Nat) :
    data (install c v) ins t = busRelationalDataSample (spec c h) (params c) ins t := by
  have d := found c v .join (.create (createArgs c.n)) (by simp [draw,generatedNodes])
  have e := found c v .out (.output 1) (by simp [draw,generatedNodes])
  have hw : (⟨.join,1,.out,1⟩ : Edge) ∈ (draw c v).wires := by simp [draw,generatedWires]
  let ys := (List.range c.n).map fun q => busRelationalLaneSample (spec c h) (params c) ins q t
  have he : (List.range c.n).map (fun q => routed (install c v) ins q t) = ys :=
    List.map_congr_left (fun q hq => lane_history _ _ h _ q t (List.mem_range.mp hq))
  have hl : ys.length = c.n := by simp [ys]
  have hp := BusScale.pack_correct ys (hl.symm ▸ (bounds c h).1)
  rw [hl] at hp
  unfold install at he
  simp only [data,install,d,e,bind,Option.bind_some,
    (children_resolve c h v.1 v.2 (fun _ => false)).2.2.2.1,hw,↓reduceIte,
    he,busRelationalDataSample,(component_count c h).1]
  exact hp

def side (g : Graph) (ins : Inputs) (t : Nat) : Option TV := do
  let .input port ← lookup g .misci | none
  let .delay l r ← lookup g .dmisc | none
  if (⟨.misci,1,.dmisc,1⟩ : Edge) ∈ g.wires ∧ (⟨.dmisc,1,.misco,1⟩ : Edge) ∈ g.wires then
    clocked l r (BusCreate.sample ins (port-1)) t
  else none

def run (g : Installed) (ins : Inputs) (t : Nat) : List (Option TV) :=
  data g ins t :: (if (Id.misco,Block.output 2) ∈ g.parent.nodes then [side g.parent ins t] else [])

theorem misc_history (c : Config) (v : Counts) (hm : c.misc = true) (ins : Inputs) (t : Nat) :
    side (draw c v) ins t =
      busDelayClockSample c.delay (BusCreate.sample ins (if c.enable then 3 else 2)) t := by
  have a := found c v .misci (.input (3+c.enable.toNat)) (by simp [draw,generatedNodes,hm])
  have b := found c v .dmisc (.delay c.delay true) (by simp [draw,generatedNodes,hm])
  have hw : (⟨.misci,1,.dmisc,1⟩ : Edge) ∈ (draw c v).wires ∧
      (⟨.dmisc,1,.misco,1⟩ : Edge) ∈ (draw c v).wires := by simp [draw,generatedWires,hm]
  simp only [side,a,b,bind,Option.bind_some,ite_eq_left hw,BusDelay.clocked_exact]
  cases c.enable <;> rfl

theorem all_histories (c : Config) (v : Counts) (h : Legal c) (ins : Inputs) (t : Nat) :
    run (install c v) ins t =
      busRelationalDataSample (spec c h) (params c) ins t ::
      (if c.misc then [busDelayClockSample c.delay (BusCreate.sample ins (if c.enable then 3 else 2)) t]
       else []) := by
  have hp : (Id.misco,Block.output 2) ∈ (draw c v).nodes ↔ c.misc = true := by
    cases hm : c.misc <;> cases he : c.enable <;> simp [draw,generatedNodes,hm,he]
  rw [run,data_history _ _ h]
  cases hm : c.misc <;> simp only [install,hp,hm,↓reduceIte,Bool.false_eq_true]
  rw [misc_history _ _ hm]

end Casper.Fixed.BusRelational
