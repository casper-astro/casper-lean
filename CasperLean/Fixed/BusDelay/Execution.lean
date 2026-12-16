import CasperLean.Fixed.BusDelay.Split

namespace Casper.Fixed.BusDelay
open Casper.HW Casper.Blocks Casper.HW.Netlist

abbrev Inputs := Array (Array (Option TV))
abbrev Signal := Nat → Option TV

def traceOf (x : Signal) (t : Nat) := (List.range (t+1)).toArray.map x

def clocked (l : Nat) (r : Bool) (x : Signal) (t : Nat) :=
  BusCreate.sample (runBlockStreams #[] t (.delay l r) [traceOf x t]) 0 t

def gated (l : Nat) (x en : Signal) (t : Nat) :=
  delayEnInput (delayEnLSem l #[traceOf x t,traceOf en t] t) 0 t

theorem clocked_exact (l : Nat) (r : Bool) (x : Signal) (t : Nat) :
    clocked l r x t = busDelayClockSample l x t := by
  simp [clocked,BusCreate.sample,runBlockStreams,traceOf,show t-l<t+1 by omega,busDelayClockSample]

theorem gated_exact (l : Nat) (x en : Signal) (t : Nat) :
    gated l x en t = servicedOutput l (some ⟨optionalBootTy (x 0),0⟩) x
      (fun s => match en s with | some v => v.bits != 0 | none => false) t := by
  let src := #[traceOf x t,traceOf en t]
  have hd (s : Nat) (hs : s ≤ t) : delayEnInput src 0 s = x s := by
    simp [src,delayEnInput_eq_sample,traceOf,show s<t+1 by omega]
  unfold gated
  rw [delayEnLSem_serviced _ src t t (by omega),hd 0 (by omega)]
  apply servicedOutput_congr
  · exact hd
  · intro s hs
    simp [delayEnEnabled,src,delayEnInput_eq_sample,traceOf,show s<t+1 by omega]
    rfl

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

def routed (a : Installed) (ins : Inputs) (q t : Nat) : Option TV := do
  let g := a.parent
  let p := q+1
  let .delay l en r ← lookup g (.del p) | none
  if (⟨.data,p,.del p,1⟩ : Edge) ∈ g.wires ∧ (⟨.del p,1,.join,p⟩ : Edge) ∈ g.wires then
    let x := fun s => readPort a.data q (BusCreate.sample ins 0 s)
    if en then
      let cg ← a.control
      if (⟨.control,p,.del p,2⟩ : Edge) ∈ g.wires ∧ (⟨.en,1,.control,1⟩ : Edge) ∈ g.wires ∧
          (.en,Block.input 2) ∈ g.nodes ∧ (lookup g .control).isSome then
        gated l x (fun s => readPort cg q (BusCreate.sample ins 1 s)) t
      else none
    else clocked l r x t
  else none

theorem enabled_path (c : Config) (v : BusExpand.Value) (he : c.enable = true) :
    (⟨.en,1,.control,1⟩ : Edge) ∈ (draw c v).wires ∧
    (Id.en,Block.input 2) ∈ (draw c v).nodes ∧
    (lookup (draw c v) .control).isSome = true := by
  refine ⟨by simp [draw,generatedWires,he],by simp [draw,generatedNodes,he],?_⟩
  rw [found c v .control (.expand (controlArgs c.ws.length)) (by simp [draw,generatedNodes,he])]
  rfl

theorem lane_history (c : Config) (v : BusExpand.Value) (h : Legal c)
    (ins : Inputs) (q t : Nat) (hq : q < c.ws.length) :
    routed (install c v) ins q t = busDelayLaneSampleSpec c.ws c.delay c.enable ins q t := by
  obtain ⟨node,hd,hj,hc,_⟩ := lane_route c v q hq
  have hx : (fun s => readPort (BusExpand.draw (split c.ws)) q (BusCreate.sample ins 0 s)) =
      busDelayDataHistory c.ws ins q := by
    funext s
    rw [data_field c h q hq]
    rfl
  simp only [routed,install,found _ _ _ _ node,bind,Option.bind_some,hd,hj,and_self,
    ↓reduceIte,hx,busDelayLaneSampleSpec]
  cases he : c.enable with
  | false => simp [clocked_exact]
  | true =>
    obtain ⟨ha,hb,hs⟩ := enabled_path c v he
    simp only [↓reduceIte,Option.bind_some,hc.mpr he,ha,hb,hs,and_self,
      gated_exact,enable_field c h q hq]
    rfl

def data (a : Installed) (ins : Inputs) (t : Nat) : Option TV := do
  let g := a.parent
  let .input 1 ← lookup g .din | none
  let .expand _ ← lookup g .data | none
  let .create args ← lookup g .join | none
  let n ← BusCreate.validate (BusCreate.resolve args)
  let .output 1 ← lookup g .dout | none
  if (⟨.din,1,.data,1⟩ : Edge) ∈ g.wires ∧ (⟨.join,1,.dout,1⟩ : Edge) ∈ g.wires then
    BusScale.pack a.join ((List.range n).map fun q => routed a ins q t)
  else none

theorem data_history (c : Config) (v : BusExpand.Value) (h : Legal c) (ins : Inputs) (t : Nat) :
    data (install c v) ins t = busDelayDataSampleSpec c.ws c.delay c.enable ins t := by
  have a := found c v .din (.input 1) (by simp [draw,generatedNodes])
  have b := found c v .data (.expand (dataArgs c.ws v)) (by simp [draw,generatedNodes])
  have d := found c v .join (.create (createArgs c.ws.length)) (by simp [draw,generatedNodes])
  have e := found c v .dout (.output 1) (by simp [draw,generatedNodes])
  have hw : (⟨.din,1,.data,1⟩ : Edge) ∈ (draw c v).wires ∧
      (⟨.join,1,.dout,1⟩ : Edge) ∈ (draw c v).wires := by simp [draw,generatedWires]
  have he : (List.range c.ws.length).map (fun q => routed (install c v) ins q t) =
      (List.range c.ws.length).map (fun q => busDelayLaneSampleSpec c.ws c.delay c.enable ins q t) :=
    List.map_congr_left (fun q hq => lane_history _ _ h _ q t (List.mem_range.mp hq))
  let ys := (List.range c.ws.length).map fun q => busDelayLaneSampleSpec c.ws c.delay c.enable ins q t
  have hl : ys.length = c.ws.length := by simp [ys]
  have hp := BusScale.pack_correct ys (hl.symm ▸ h.1)
  rw [hl] at hp
  simp only [data,install,a,b,d,e,bind,Option.bind_some,(create_resolves _ h).1,
    busDelayDataSampleSpec,ite_eq_right (List.ne_nil_of_length_pos h.1)]
  erw [ite_eq_left hw]
  unfold install at he
  rw [he]
  exact hp

def side (g : Graph) (ins : Inputs) (t : Nat) : Option TV := do
  let .input port ← lookup g .misci | none
  let .delay l false r ← lookup g .dmisc | none
  if (⟨.misci,1,.dmisc,1⟩ : Edge) ∈ g.wires ∧ (⟨.dmisc,1,.misco,1⟩ : Edge) ∈ g.wires then
    clocked l r (BusCreate.sample ins (port-1)) t
  else none

def run (a : Installed) (ins : Inputs) (t : Nat) : List (Option TV) :=
  data a ins t :: (if (Id.misco,Block.output 2) ∈ a.parent.nodes then [side a.parent ins t] else [])

theorem misc_history (c : Config) (v : BusExpand.Value) (hm : c.misc = true) (ins : Inputs) (t : Nat) :
    side (draw c v) ins t =
      busDelayClockSample c.delay (BusCreate.sample ins (if c.enable then 2 else 1)) t := by
  have a := found c v .misci (.input (2+c.enable.toNat)) (by simp [draw,generatedNodes,hm])
  have b := found c v .dmisc (.delay c.delay false true) (by simp [draw,generatedNodes,hm])
  have hw : (⟨.misci,1,.dmisc,1⟩ : Edge) ∈ (draw c v).wires ∧
      (⟨.dmisc,1,.misco,1⟩ : Edge) ∈ (draw c v).wires := by simp [draw,generatedWires,hm]
  simp only [side,a,b,bind,Option.bind_some,ite_eq_left hw,clocked_exact]
  cases c.enable <;> rfl

theorem all_histories (c : Config) (v : BusExpand.Value) (h : Legal c) (ins : Inputs) (t : Nat) :
    run (install c v) ins t =
      busDelayDataSampleSpec c.ws c.delay c.enable ins t ::
      (if c.misc then [busDelayClockSample c.delay
        (BusCreate.sample ins (if c.enable then 2 else 1)) t] else []) := by
  have hp : (Id.misco,Block.output 2) ∈ (draw c v).nodes ↔ c.misc = true := by
    cases hm : c.misc <;> cases he : c.enable <;> simp [draw,generatedNodes,hm,he]
  rw [run,data_history _ _ h]
  cases hm : c.misc <;> simp only [install,hp,hm,↓reduceIte,Bool.false_eq_true]
  rw [misc_history _ _ hm]

end Casper.Fixed.BusDelay
