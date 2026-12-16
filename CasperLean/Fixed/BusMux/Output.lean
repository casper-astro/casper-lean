import CasperLean.Fixed.BusMux.Execution

namespace Casper.Fixed.BusMux
open Casper.HW Casper.Blocks
open BusDelay (Inputs clocked createArgs)

def routed (n : Nat) (a : Installed) (ins : Inputs) (q t : Nat) :=
  if (Id.term,Block.terminator) ∈ a.parent.nodes then throughField a ins t
  else throughMux n a ins q t

def data (n : Nat) (a : Installed) (ins : Inputs) (t : Nat) : Option TV := do
  let .create args ← lookup a.parent .join | none
  let count ← BusCreate.validate (BusCreate.resolve args)
  let .output 1 ← lookup a.parent .out | none
  if (⟨.join,1,.out,1⟩ : Edge) ∈ a.parent.wires then
    BusScale.pack a.join ((List.range count).map fun q => routed n a ins q t)
  else none

def side (g : Graph) (ins : Inputs) (t : Nat) : Option TV := do
  let .input p ← lookup g .misci | none
  let .delay l r ← lookup g .dmisc | none
  if (⟨.misci,1,.dmisc,1⟩ : Edge) ∈ g.wires ∧ (⟨.dmisc,1,.misco,1⟩ : Edge) ∈ g.wires then
    clocked l r (BusCreate.sample ins (p-1)) t
  else none

def run (n : Nat) (a : Installed) (ins : Inputs) (t : Nat) : List (Option TV) :=
  data n a ins t :: (if (Id.misco,Block.output 2) ∈ a.parent.nodes then [side a.parent ins t] else [])

theorem output_path (c : Config) (v : Values) (h : Legal c) (ins : Inputs) (t : Nat) :
    data c.n (install c v) ins t =
      busPackOptional ((List.range (lanes c)).map fun q => routed c.n (install c v) ins q t) := by
  have hj := found c v .join (.create (createArgs (lanes c))) (by simp [draw,generatedNodes])
  have ho := found c v .out (.output 1) (by simp [draw,generatedNodes])
  have hw : (⟨.join,1,.out,1⟩ : Edge) ∈ (draw c v).wires := by simp [draw,generatedWires]
  let ys := (List.range (lanes c)).map fun q => routed c.n (install c v) ins q t
  have hl : ys.length = lanes c := by simp [ys]
  have hp := BusScale.pack_correct ys (by rw [hl]; exact (bounds c h).1)
  rw [hl] at hp
  simp only [data,install,hj,ho,hw,bind,Option.bind_some,↓reduceIte,(join_resolves c h).1]
  unfold ys install at hp
  rw [hp]

theorem misc_history (c : Config) (v : Values) (hm : c.misc = true) (ins : Inputs) (t : Nat) :
    side (draw c v) ins t =
      busDelayClockSample c.delay (busMuxRaw ins (c.n+1)) t := by
  have a := found c v .misci (.input (c.n+2)) (by simp [draw,generatedNodes,hm])
  have b := found c v .dmisc (.delay c.delay true) (by simp [draw,generatedNodes,hm])
  have hw : (⟨.misci,1,.dmisc,1⟩ : Edge) ∈ (draw c v).wires ∧
      (⟨.dmisc,1,.misco,1⟩ : Edge) ∈ (draw c v).wires := by simp [draw,generatedWires,hm]
  simp only [side,a,b,bind,Option.bind_some,ite_eq_left hw,BusDelay.clocked_exact]
  rfl

theorem terminated (c : Config) (v : Values) :
    (Id.term,Block.terminator) ∈ (install c v).parent.nodes ↔ bypass c = true := by
  cases hb : bypass c <;> cases hm : c.misc <;>
    simp [install,draw,generatedNodes,hb,hm]

theorem direct_output (c : Config) (v : Values) (h : Legal c)
    (hn : c.n = 1) (hw : c.ws.length = 1) (ins : Inputs) (t : Nat) :
    data c.n (install c v) ins t =
      busPackOptional [busDelayClockSample c.delay
        (fun s => busDelaySourceField c.ws 0 (busMuxRaw ins 1 s)) t] := by
  have hb := (bypass_iff c).mpr ⟨hn,hw⟩
  rw [output_path _ _ h,(dimensions c).1 hn |>.2]
  simp only [show List.range 1 = [0] from rfl,List.map_cons,List.map_nil,routed,
    ite_eq_left ((terminated c v).mpr hb),singleton_history c v h hb]
  rfl

theorem single_output (c : Config) (v : Values) (h : Legal c)
    (hn : c.n = 1) (hw : 2 ≤ c.ws.length) (ins : Inputs) (t : Nat) :
    data c.n (install c v) ins t = busMuxSingleOutputSpec c.ws c.delay ins t := by
  have hb : bypass c = false := by rw [← Bool.not_eq_true,bypass_iff]; omega
  have hl := ((dimensions c).1 hn).2
  rw [output_path _ _ h,hl]
  simp only [show List.range 1 = [0] from rfl,List.map_cons,List.map_nil,routed,
    terminated,hb,Bool.false_eq_true,↓reduceIte,mux_history c v h hb ins 0 t (by omega),
    ite_eq_left hn]
  rfl

theorem multiple_output (c : Config) (v : Values) (h : Legal c) (hn : 2 ≤ c.n)
    (ins : Inputs) (t : Nat) :
    data c.n (install c v) ins t = busMuxMultiOutputSpec c.n c.ws c.delay ins t := by
  have hb : bypass c = false := by rw [← Bool.not_eq_true,bypass_iff]; omega
  have hl := ((dimensions c).2 (by omega)).2
  rw [output_path _ _ h,hl,busMuxMultiOutputSpec]
  apply congrArg busPackOptional
  apply List.map_congr_left
  intro q hq
  have hi : q < lanes c := by rw [hl]; exact List.mem_range.mp hq
  rw [routed,ite_eq_right (by rw [terminated,hb]; decide),mux_history c v h hb ins q t hi,
    ite_eq_right (by omega)]

def expected (c : Config) (ins : Inputs) (t : Nat) :=
  if c.n = 1 then
    if c.ws.length = 1 then busPackOptional [busDelayClockSample c.delay
      (fun s => busDelaySourceField c.ws 0 (busMuxRaw ins 1 s)) t]
    else busMuxSingleOutputSpec c.ws c.delay ins t
  else busMuxMultiOutputSpec c.n c.ws c.delay ins t

theorem all_histories (c : Config) (v : Values) (h : Legal c) (ins : Inputs) (t : Nat) :
    run c.n (install c v) ins t = expected c ins t ::
      (if c.misc then [busDelayClockSample c.delay (busMuxRaw ins (c.n+1)) t] else []) := by
  have hp : (Id.misco,Block.output 2) ∈ (install c v).parent.nodes ↔ c.misc = true := by
    cases hm : c.misc <;> cases hb : bypass c <;>
      simp [install,draw,generatedNodes,hb,hm]
  rw [run]
  apply congrArg₂ List.cons
  · unfold expected
    have hn := h.1
    have hl := h.2.2.1
    split
    · split
      · exact direct_output _ _ h (by assumption) (by assumption) _ _
      · exact single_output _ _ h (by assumption) (by omega) _ _
    · exact multiple_output _ _ h (by omega) _ _
  · simp only [hp]
    split
    · exact congrArg (fun x => [x]) (misc_history c v (by assumption) ins t)
    · rfl

end Casper.Fixed.BusMux
