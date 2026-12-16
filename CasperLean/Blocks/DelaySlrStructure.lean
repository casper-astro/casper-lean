/- Structural coverage of the resolved delay_slr family and its source interface. -/
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.DelaySlrFull

namespace Casper.Blocks
open Casper.HW

/-- The source's zero branch removes both ports and internal wiring, in either mode. -/
theorem delaySlrFull_zero_structure (async : Bool) :
    (delaySlrFull 0 async).blocks = [] ∧
      (delaySlrFull 0 async).wires = [] := by
  simp [delaySlrFull]

/-- The zero branch succeeds even with async selected; no enabled Delay is created. -/
theorem delaySlrChecked_zero (p : DelaySlrP) (hp : p.delayLen = 0) :
    delaySlrChecked p = .ok (delaySlrFull 0 p.async) := by
  simp [delaySlrChecked,hp]

/-- Every positive resolved integer is accepted without being clamped to zero. -/
theorem delaySlrChecked_positive (p : DelaySlrP) (hp : 0 < p.delayLen) :
    0 < p.delayLen.toNat ∧
      (p.delayLen.toNat : ℤ) = p.delayLen ∧
      delaySlrChecked p = .ok (delaySlrFull p.delayLen.toNat p.async) := by
  exact ⟨by omega,Int.toNat_of_nonneg (by omega),
    delaySlrChecked_nonnegative p (by omega)⟩

/-- Exhaustive integer partition: rejection, successful empty initialization,
or a positive-length accepted drawing. There is no hidden configuration premise. -/
theorem delaySlrChecked_configuration_coverage (p : DelaySlrP) :
    (p.delayLen < 0 ∧
      delaySlrChecked p = .error "delay_slr: negative resolved latency") ∨
    (p.delayLen = 0 ∧ ∃ nl, delaySlrChecked p = .ok nl ∧
      nl.blocks = [] ∧ nl.wires = []) ∨
    (0 < p.delayLen ∧ 0 < p.delayLen.toNat ∧
      (p.delayLen.toNat : ℤ) = p.delayLen ∧
      delaySlrChecked p = .ok (delaySlrFull p.delayLen.toNat p.async)) := by
  by_cases hn : p.delayLen < 0
  · exact Or.inl ⟨hn,delaySlrChecked_negative p hn⟩
  · by_cases hz : p.delayLen = 0
    · exact Or.inr (Or.inl ⟨hz,delaySlrFull 0 p.async,
        delaySlrChecked_zero p hz,delaySlrFull_zero_structure p.async⟩)
    · exact Or.inr (Or.inr ⟨by omega,delaySlrChecked_positive p (by omega)⟩)

/-- These are the current library mask defaults, not the initializer fallbacks. -/
theorem delaySlrChecked_defaults :
    ({} : DelaySlrP).delayLen = 0 ∧ ({} : DelaySlrP).async = false ∧
      delaySlrChecked ({} : DelaySlrP) = .ok (delaySlrFull 0 false) := by
  exact ⟨rfl,rfl,rfl⟩

/-- Exact input ports. Async adds only dvi; there is no reset or miscellaneous port. -/
theorem delaySlrFull_input_ports (D : ℕ) (hD : D ≠ 0) (async : Bool) :
    ((delaySlrFull D async).blocks.filterMap fun b =>
      match b.2 with | .inport k => some k | _ => none) =
        if async then [1,2] else [1] := by
  cases async <;> simp [delaySlrFull,hD]

/-- Positive configurations have one data output and no output-valid port. -/
theorem delaySlrFull_output_ports (D : ℕ) (hD : D ≠ 0) (async : Bool) :
    ((delaySlrFull D async).blocks.filterMap fun b =>
      match b.2 with | .outport k => some k | _ => none) = [1] := by
  cases async <;> simp [delaySlrFull,hD]

/-- Source names and primitive kinds exhaust the normalized graph in both modes. -/
theorem delaySlrFull_named_kinds (D : ℕ) (hD : D ≠ 0) (async : Bool) :
    ((delaySlrFull D async).blocks.map fun b =>
      ((delaySlrFull D async).name b.1,b.2.kind)) =
      if async then
        [("din","Inport"),("dvi","Inport"),("dly","xbsIndex_r4/Delay"),("dout","Outport")]
      else [("din","Inport"),("dly","xbsIndex_r4/Delay"),("dout","Outport")] := by
  cases async <;> simp [delaySlrFull,hD,Prim.kind]

/-- Public port lookup is exact; the disabled enable port is absent. -/
theorem delaySlrFull_port_primitives (D : ℕ) (hD : D ≠ 0) (async : Bool) :
    (delaySlrFull D async).prim .din = some (.inport 1) ∧
      (delaySlrFull D async).prim .dvi = (if async then some (.inport 2) else none) ∧
      (delaySlrFull D async).prim .dout = some (.outport 1) := by
  cases async <;> simp [delaySlrFull,hD,Netlist.prim]

/-- Every driver, including the absence of drivers at unused ports, is fixed by
the source's din/dvi/dly/dout wiring. No extra control or feedback is introduced. -/
theorem delaySlrFull_drivers (D : ℕ) (hD : D ≠ 0) (async : Bool)
    (b : DelaySlrFullV) (j : ℕ) :
    (delaySlrFull D async).driver b j =
      if b = .dly ∧ j = 1 then some (.din,1)
      else if async = true ∧ b = .dly ∧ j = 2 then some (.dvi,1)
      else if b = .dout ∧ j = 1 then some (.dly,1)
      else none := by
  cases async <;> cases b <;>
    by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;>
    simp [delaySlrFull,hD,Netlist.driver,h1,h2]
  all_goals simp_all [eq_comm]

/-- The sole child is the source Delay with register retiming enabled, resolved
latency, and exactly the mode-dependent input arity. The existing synchronous
primitive encodes enable-off by its constructor/arity; its params omit en=off. -/
theorem delaySlrFull_child_contract (D : ℕ) (hD : D ≠ 0) (async : Bool) :
    ∃ child : Prim, (delaySlrFull D async).prim .dly = some child ∧
      child.kind = "xbsIndex_r4/Delay" ∧
      child.arity = (if async then 2 else 1) ∧ child.outPorts = 1 ∧
      child.params =
        (if async then [("latency",toString D),("en","on"),("reg_retiming","on")]
         else [("latency",toString D),("reg_retiming","on")]) := by
  cases async with
  | false =>
    refine ⟨.delay D true,?_,rfl,rfl,rfl,rfl⟩
    simp [delaySlrFull,hD,Netlist.prim]
  | true =>
    refine ⟨.lib "xbsIndex_r4/Delay"
      [("latency",toString D),("en","on"),("reg_retiming","on")]
      2 1 (delayEnLSem D),?_,rfl,rfl,rfl,rfl⟩
    simp [delaySlrFull,hD,Netlist.prim]

end Casper.Blocks

namespace Casper.Blocks.DelaySlr
open Casper.HW

/- A literal graph equation also fixes duplicate edges, unused names, and the
enabled callback itself. Driver lookup alone would miss a shadowed edge. -/
theorem full_graph (D : ℕ) (b : Bool) :
    delaySlrFull D b =
      if D = 0 then Netlist.mk [] [] (fun _ => "")
      else if b then
        Netlist.mk
          [(.din,.inport 1),(.dvi,.inport 2),
           (.dly,.lib "xbsIndex_r4/Delay"
             [("latency",toString D),("en","on"),("reg_retiming","on")]
             2 1 (delayEnLSem D)),(.dout,.outport 1)]
          [⟨.din,1,.dly,1⟩,⟨.dvi,1,.dly,2⟩,⟨.dly,1,.dout,1⟩]
          (fun | .din => "din" | .dvi => "dvi" | .dly => "dly" | .dout => "dout")
      else Netlist.mk [(.din,.inport 1),(.dly,.delay D true),(.dout,.outport 1)]
        [⟨.din,1,.dly,1⟩,⟨.dly,1,.dout,1⟩]
        (fun | .din => "din" | .dvi => "dvi" | .dly => "dly" | .dout => "dout") := rfl

abbrev Settings := List (String × String)
abbrev Node := String × String × Settings

def nodes (name : DelaySlrFullV → String) : List (DelaySlrFullV × Prim) → List Node
  | [] => []
  | (v,p)::xs => (name v,p.kind,p.params) :: nodes name xs

def children : List (DelaySlrFullV × Prim) → List Prim
  | [] => []
  | (v,p)::xs => if v = .dly then p :: children xs else children xs

theorem inventory_step (name : DelaySlrFullV → String) (v : DelaySlrFullV) (p : Prim)
    (xs : List (DelaySlrFullV × Prim)) :
    nodes name [] = [] ∧
    nodes name ((v,p)::xs) = (name v,p.kind,p.params) :: nodes name xs ∧
    children [] = [] ∧
    children ((v,p)::xs) = (if v = .dly then p :: children xs else children xs) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem inventory (D : ℕ) (b : Bool) :
    nodes (delaySlrFull D b).name (delaySlrFull D b).blocks =
      (if D = 0 then [] else if b then
        [("din","Inport",[("Port","1")]), ("dvi","Inport",[("Port","2")]),
         ("dly","xbsIndex_r4/Delay",[("latency",toString D),("en","on"),("reg_retiming","on")]),
         ("dout","Outport",[("Port","1")])]
       else [("din","Inport",[("Port","1")]),
         ("dly","xbsIndex_r4/Delay",[("latency",toString D),("reg_retiming","on")]),
         ("dout","Outport",[("Port","1")])]) ∧
    children (delaySlrFull D b).blocks =
      (if D = 0 then [] else if b then
        [.lib "xbsIndex_r4/Delay" [("latency",toString D),("en","on"),("reg_retiming","on")]
          2 1 (delayEnLSem D)] else [.delay D true]) := by
  cases D <;> cases b <;> exact ⟨rfl,rfl⟩

/-- Internal register inventory of the executable enabled Delay.
Each index uses the previous data stream and the original enable stream. -/
def stages : ℕ → List ℕ
  | 0 => []
  | k+1 => stages k ++ [k]

theorem stages_exact (k : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    stages 0 = [] ∧ stages (k+1) = stages k ++ [k] ∧ stages k = List.range k ∧
    delayEnLSem k ins T = (stages k).foldl
      (fun acc _ => delayEnSem #[acc.getD 0 #[],ins.getD 1 #[]] T) (#[ins.getD 0 #[]]) ∧
    delayEnLSem (k+1) ins T =
      delayEnSem #[(delayEnLSem k ins T).getD 0 #[],ins.getD 1 #[]] T := by
  have h : stages k = List.range k := by
    induction k with
    | zero => rfl
    | succ n ih => rw [stages,ih,List.range_succ]
  exact ⟨rfl,rfl,h,by rw [h]; rfl,by simp [delayEnLSem,List.range_succ]⟩

/- Source creation order, including the initial dvi placement. -/
structure Request where
  name : String
  library : String
  settings : Settings
  position : List ℕ

def requests (D : ℕ) (b : Bool) : List Request :=
  if D = 0 then [] else
    (if b then [⟨"dvi","built-in/inport",[("Port","2")],[40,73,70,87]⟩] else []) ++
    [⟨"din","built-in/inport",[("Port","1")],if b then [25,28,55,42] else [25,43,55,57]⟩] ++
    (if b then [⟨"dvi","built-in/inport",[("Port","2")],[25,58,55,72]⟩] else []) ++
    [⟨"dout","built-in/outport",[("Port","1")],[165,43,195,57]⟩,
     ⟨"dly","xbsIndex_r4/Delay",[("latency","double(DelayLen)"),
       ("en",if b then "on" else "off"),("reg_retiming","on")],[80,20,140,80]⟩]

theorem requests_exact (d : ℕ) (b : Bool) :
    requests 0 b = [] ∧
    requests (d+1) false =
      [⟨"din","built-in/inport",[("Port","1")],[25,43,55,57]⟩,
       ⟨"dout","built-in/outport",[("Port","1")],[165,43,195,57]⟩,
       ⟨"dly","xbsIndex_r4/Delay",[("latency","double(DelayLen)"),("en","off"),
         ("reg_retiming","on")],[80,20,140,80]⟩] ∧
    requests (d+1) true =
      [⟨"dvi","built-in/inport",[("Port","2")],[40,73,70,87]⟩,
       ⟨"din","built-in/inport",[("Port","1")],[25,28,55,42]⟩,
       ⟨"dvi","built-in/inport",[("Port","2")],[25,58,55,72]⟩,
       ⟨"dout","built-in/outport",[("Port","1")],[165,43,195,57]⟩,
       ⟨"dly","xbsIndex_r4/Delay",[("latency","double(DelayLen)"),("en","on"),
         ("reg_retiming","on")],[80,20,140,80]⟩] := ⟨rfl,rfl,rfl⟩

def routes (D : ℕ) (b : Bool) : List (Wire DelaySlrFullV) :=
  if D = 0 then [] else
    [⟨.din,1,.dly,1⟩,⟨.dly,1,.dout,1⟩] ++ if b then [⟨.dvi,1,.dly,2⟩] else []

theorem routing (D : ℕ) (b : Bool) :
    routes D b = (if D = 0 then [] else if b then
      [⟨.din,1,.dly,1⟩,⟨.dly,1,.dout,1⟩,⟨.dvi,1,.dly,2⟩]
      else [⟨.din,1,.dly,1⟩,⟨.dly,1,.dout,1⟩]) ∧
    (delaySlrFull D b).wires = (if D = 0 then [] else if b then
      [⟨.din,1,.dly,1⟩,⟨.dvi,1,.dly,2⟩,⟨.dly,1,.dout,1⟩]
      else [⟨.din,1,.dly,1⟩,⟨.dly,1,.dout,1⟩]) ∧
    (routes D b).Perm (delaySlrFull D b).wires := by
  cases D <;> cases b <;> refine ⟨rfl,rfl,?_⟩
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact .cons _ (.swap _ _ [])

/- Handles are exact numeric identifiers, including fractional handles. -/
abbrev Handle := ℚ
structure Found where
  parent : String
  kind : String
  name : String
  handle : Handle

def direct (parent name : String) (xs : List Found) : List Handle :=
  (xs.filter fun x => x.kind == "block" && x.name == name && x.parent == parent).map Found.handle

def handles (parent name : String) (xs : List Found) : List Handle :=
  (direct parent name xs).dedup.mergeSort (fun a b => decide (a ≤ b))

theorem handles_exact (parent name : String) (xs : List Found) (h : Handle) :
    (h ∈ handles parent name xs ↔ ∃ x ∈ xs, x.kind = "block" ∧ x.name = name ∧
      x.parent = parent ∧ x.handle = h) ∧
    (handles parent name xs).Nodup ∧ (handles parent name xs).SortedLE := by
  unfold handles
  refine ⟨?_,(List.mergeSort_perm _ _).symm.nodup (List.nodup_dedup _),List.sortedLE_mergeSort⟩
  rw [(List.mergeSort_perm _ _).mem_iff,List.mem_dedup]
  simp [direct,and_assoc]

structure Link where
  status : String
  ancestor : String
  reference : String
  blockType : String

def builtin (t : String) : String :=
  if t == "SubSystem" || t == "S-Function" then "" else "built-in/" ++ t

def source (l : Link) : String :=
  if l.status == "inactive" then l.ancestor
  else if l.status == "resolved" then l.reference
  else if l.status == "none" then builtin l.blockType
  else if l.status == "implicit" then
    if l.ancestor.isEmpty then builtin l.blockType else l.ancestor
  else ""

theorem source_exact (l : Link) (t : String) :
    builtin t = (if t == "SubSystem" || t == "S-Function" then "" else "built-in/" ++ t) ∧
    source l =
      (if l.status == "inactive" then l.ancestor
       else if l.status == "resolved" then l.reference
       else if l.status == "none" then builtin l.blockType
       else if l.status == "implicit" then
         if l.ancestor.isEmpty then builtin l.blockType else l.ancestor
       else "") := ⟨rfl,rfl⟩

inductive Action where
  | add (path : String) | update (handle : Handle)
  | replace (handle : Handle) (path : String) | multiple

structure Search where
  found : List Found
  link : Handle → Link
  force : Bool

def childPath (parent name : String) := parent ++ "/" ++ name.replace "/" "//"

def reuse (parent : String) (q : Request) (search : Search) : Action :=
  match handles parent q.name search.found with
  | [] => .add (childPath parent q.name)
  | [h] =>
    if (source (search.link h) |>.replace "\n" " ").toLower == q.library.toLower || search.force
    then .update h else .replace h (childPath parent q.name)
  | _ => .multiple

theorem reuse_exact (parent : String) (q : Request) (search : Search) :
    childPath parent q.name = parent ++ "/" ++ q.name.replace "/" "//" ∧
    reuse parent q search =
      (match handles parent q.name search.found with
       | [] => .add (parent ++ "/" ++ q.name.replace "/" "//")
       | [h] =>
         if (source (search.link h) |>.replace "\n" " ").toLower == q.library.toLower || search.force
         then .update h else .replace h (parent ++ "/" ++ q.name.replace "/" "//")
       | _ => .multiple) := ⟨rfl,rfl⟩

end Casper.Blocks.DelaySlr

namespace Casper.Blocks.DelaySlr
namespace Simulink
open Casper.Simulink

open Casper.HW

def inputs (ty : Ty) (async : Bool) : Ports :=
  if async then noSync (join (single ty) (single flagTy)) else single ty

def outputs (ty : Ty) (async : Bool) : Ports :=
  { single ty with hasSync := !async }

variable (ty : Ty) (async : Bool)

def encode : (a : Bool) → Stream (inputs ty a) → Nat → Bridge.Bank
  | false, x, t => Bridge.unary x t
  | true, x, t => #[Bridge.history (fun k => (x k).tv (.inl ())) t,
    Bridge.history (fun k => (x k).tv (.inr ())) t]

variable (D : Nat)

/-- In free-running mode the sync bit traverses a one-bit instance of the delay. -/
def tags (x : Stream (inputs ty async)) (t : Nat) : Bridge.Bank :=
  #[Bridge.history (fun k => ⟨flagTy, (x k).sync.toNat⟩) t]

def decode (x : Stream (inputs ty async)) (t : Nat) (v : Option TV) :
    PortFrame (outputs ty async) :=
  ⟨fun _ => Bridge.unpack ty v, !async &&
    ((delayEnInput ((delaySlrFull D false).run (tags ty async x t) t) 0 t).map TV.bits).getD 0 == 1⟩

/-- The zero-length drawing has no pins. This interface is for installed delays. -/
def block (_hD : D ≠ 0) : SimulinkBlock (inputs ty async) (outputs ty async) :=
  ⟨fun x t => decode ty async D x t
    (delayEnInput ((delaySlrFull D async).run (encode ty async x t) t) 0 t)⟩

theorem spec (hD : D ≠ 0) :
    Spec (block ty async D hD) (fun x t =>
      decode ty async D x t (delaySlrSpec D async (encode ty async x t) t)) ∧
    ∃ child : Prim, (delaySlrFull D async).prim .dly = some child ∧
      child.kind = "xbsIndex_r4/Delay" ∧ child.arity = (if async then 2 else 1) := by
  obtain ⟨child, hc, hk, ha, _⟩ := delaySlrFull_child_contract D hD async
  refine ⟨fun x => ?_, child, hc, hk, ha⟩
  funext t
  exact congrArg (decode ty async D x t)
    (delaySlrFull_sample D async (encode ty async x t) t t le_rfl)

theorem sync (hD : D ≠ 0) : SyncContract (block ty false D hD) D := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  have tag (k : Nat) (hk : k ≤ t) : delayEnInput (tags ty false x t) 0 k =
      some ⟨flagTy, (x k).sync.toNat⟩ := by
    simp [tags, Bridge.history, delayEnInput, show k < t + 1 by omega]
  change (((delayEnInput
    ((delaySlrFull D false).run (tags ty false x t) t) 0 t).map TV.bits).getD 0 == 1) = _
  rw [delaySlrFull_sample _ _ _ _ _ le_rfl]
  simp only [delaySlrSpec, hD, ↓reduceIte, Bool.false_eq_true, tag t le_rfl,
    bind, Option.bind, shift, pulses]
  split
  · rw [tag _ (Nat.sub_le _ _)]
    cases (x (t - D)).sync <;> rfl
  · rfl

end Simulink
end Casper.Blocks.DelaySlr
