import CasperLean.Fixed.BusMux.Routes
import CasperLean.Fixed.BusMux.Switch

namespace Casper.Fixed.BusMux
open Casper.HW Casper.Blocks
open BusDelay (Inputs Signal readPort split clocked createArgs)

def field (a : Installed) (ins : Inputs) (i q t : Nat) : Option TV := do
  let .input port ← lookup a.parent (.din i) | none
  let .expand _ ← lookup a.parent (.expand i) | none
  let g ← a.data i
  if (⟨.din i,1,.expand i,1⟩ : Edge) ∈ a.parent.wires then
    readPort g q (BusCreate.sample ins (port-1) t)
  else none

def control (a : Installed) (ins : Inputs) (q t : Nat) : Option TV := do
  let .input port ← lookup a.parent .sel | none
  let .expand _ ← lookup a.parent .select | none
  let g ← a.control
  if (⟨.sel,1,.select,1⟩ : Edge) ∈ a.parent.wires ∧
     (⟨.select,q+1,.mux q,1⟩ : Edge) ∈ a.parent.wires then
    readPort g q (BusCreate.sample ins (port-1) t)
  else none

def choice (n : Nat) (a : Installed) (ins : Inputs) (q k : Nat) : Signal :=
  let i := (source n q k).1
  let j := (source n q k).2
  if (⟨.expand i,j+1,.mux q,k+2⟩ : Edge) ∈ a.parent.wires then field a ins i j
  else fun _ => none

theorem field_exact (c : Config) (v : Values) (h : Legal c) (ins : Inputs)
    (i q : Nat) (hi : i < c.n) (hq : q < c.ws.length) :
    field (install c v) ins i q = slice c.ws q (busMuxRaw ins (i+1)) := by
  funext t
  obtain ⟨hd,he,hw⟩ := data_path c v i hi
  simp only [field,install,hd,he,hi,hw,bind,Option.bind_some,↓reduceIte]
  exact BusDelay.data_field _ (data_legal c h) q hq _

theorem control_exact (c : Config) (v : Values) (h : Legal c) (hm : bypass c = false)
    (ins : Inputs) (q : Nat) (hq : q < lanes c) :
    control (install c v) ins q = slice (selWidths c) q (busMuxRaw ins 0) := by
  funext t
  obtain ⟨hd,he,hw⟩ := selector_path c v hm
  have hf := (lane_route c v hm q hq).2.1
  simp only [control,install,hd,he,hw,hf,hm,bind,Option.bind_some,↓reduceIte,
    and_self,Bool.false_eq_true]
  exact BusDelay.data_field _ (selector_legal c h hm) q (by simpa [ungated,selWidths] using hq) _

theorem choice_exact (c : Config) (v : Values) (h : Legal c) (hm : bypass c = false)
    (ins : Inputs) (q k : Nat) (hq : q < lanes c) (hk : k < fan c) :
    choice c.n (install c v) ins q k = slice c.ws (source c.n q k).2
      (busMuxRaw ins ((source c.n q k).1+1)) := by
  obtain ⟨hi,hj,hw⟩ := data_route c v h hm q k hq hk
  unfold choice
  simp only [install,hw,↓reduceIte]
  exact field_exact _ _ h _ _ _ hi hj

def throughMux (n : Nat) (a : Installed) (ins : Inputs) (q t : Nat) : Option TV := do
  let .mux count l ← lookup a.parent (.mux q) | none
  if (⟨.mux q,1,.join,q+1⟩ : Edge) ∈ a.parent.wires then
    muxRun count l (control a ins q) ((List.range count).map (choice n a ins q)) t
  else none

theorem mux_history (c : Config) (v : Values) (h : Legal c) (hm : bypass c = false)
    (ins : Inputs) (q t : Nat) (hq : q < lanes c) :
    throughMux c.n (install c v) ins q t =
      if c.n = 1 then busMuxSingleLaneSpec c.ws c.delay ins t
      else busMuxMultiLaneSpec c.n c.ws c.delay ins q t := by
  obtain ⟨node,_,wire,_⟩ := lane_route c v hm q hq
  have eq : (List.range (fan c)).map (choice c.n (install c v) ins q) =
      (List.range (fan c)).map (fun k => slice c.ws (source c.n q k).2
        ((fun i => busMuxRaw ins (i+1)) (source c.n q k).1)) :=
    List.map_congr_left (fun k hk => choice_exact _ _ h hm _ _ _ hq (List.mem_range.mp hk))
  unfold throughMux
  rw [show lookup (install c v).parent (.mux q) = _ from node]
  simp only [bind,Option.bind_some,show (install c v).parent = draw c v from rfl,wire,↓reduceIte]
  rw [control_exact c v h hm ins q hq,eq,
    switch _ _ _ _ _ (source c.n q) (fun i => busMuxRaw ins (i+1)) (bounds c h).2.2.1]
  split
  · rename_i hn
    have hz := (dimensions c).1 hn
    have hq0 : q = 0 := by omega
    simp [selWidths,hz.1,hz.2,hq0,slice,source,hn,busMuxSingleLaneSpec]
    rfl
  · rename_i hn
    have hz := (dimensions c).2 hn
    simp [selWidths,hz.1,hz.2,slice,source,hn,busMuxMultiLaneSpec]
    rfl

def throughField (a : Installed) (ins : Inputs) (t : Nat) : Option TV := do
  let x := field a ins 0 0
  if (⟨.expand 0,1,.join,1⟩ : Edge) ∈ a.parent.wires then x t
  else
    let .delay l r ← lookup a.parent .delay | none
    if (⟨.expand 0,1,.delay,1⟩ : Edge) ∈ a.parent.wires ∧
       (⟨.delay,1,.join,1⟩ : Edge) ∈ a.parent.wires then clocked l r x t
    else none

theorem singleton_history (c : Config) (v : Values) (h : Legal c) (hb : bypass c = true)
    (ins : Inputs) (t : Nat) :
    throughField (install c v) ins t =
      busDelayClockSample c.delay (slice c.ws 0 (busMuxRaw ins 1)) t := by
  obtain ⟨_,_,_,_,_,_,direct,_,del⟩ := singleton_path c v hb
  have eq := field_exact c v h ins 0 0 h.1 h.2.2.1
  unfold throughField
  rw [eq]
  by_cases hz : c.delay = 0
  · simp only [install,direct,hz,↓reduceIte]
    simp [busDelayClockSample]
    cases slice c.ws 0 (busMuxRaw ins 1) t <;> rfl
  · obtain ⟨node,x,y⟩ := del hz
    simp only [install,direct,hz,↓reduceIte,node,bind,Option.bind_some,x,y,and_self,
      BusDelay.clocked_exact]

end Casper.Fixed.BusMux
