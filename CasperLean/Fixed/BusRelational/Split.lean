import CasperLean.Fixed.BusRelational.Delegation
import CasperLean.Fixed.BusRelational.Primitives

namespace Casper.Fixed.BusRelational
open Casper.HW Casper.Blocks
open BusExpand (Lane Slot Sample)
open BusDelay (controls word)

def mixed (l : Lane) : BusExpandMixedLane :=
  ⟨l.width,l.bp,match l.kind with
    | .unsigned => .unsigned | .signed => .signed | .boolean => .boolean | .discard => .ignored⟩

theorem mixed_valid (l : Lane) (h : l.Valid) : (mixed l).Valid := by
  cases l with
  | mk w b k => cases k <;> simpa [mixed,BusExpandMixedLane.Valid,BusExpand.Lane.Valid] using h

def lanes (ls : List Lane) (h : Proper ls) : List BusExpandCheckedLane :=
  ls.attach.map fun l => ⟨mixed l.val,mixed_valid _ (h.1.1 _ l.property)⟩

theorem lane_list (ls : List Lane) (h : Proper ls) :
    (lanes ls h).map Subtype.val = ls.map mixed ∧ (lanes ls h).length = ls.length ∧
    ∀ x ∈ lanes ls h, x.val.kind ≠ .ignored := by
  refine ⟨by simp [lanes,Function.comp_def],by simp [lanes],?_⟩
  intro x hx
  obtain ⟨⟨l,hl⟩,_,rfl⟩ := List.mem_map.mp hx
  have hk := h.2.1 l hl
  cases l with
  | mk w b k => cases k <;> simp_all [mixed,BusExpand.Lane.kept]

/-- Use only the mathematical lane and timing specifications on checked lists. -/
def spec (c : Config) (h : Legal c) : BusRelationalChecked :=
  ⟨lanes c.a h.1,lanes c.b h.2.1,
    by rw [(lane_list _ _).2.1]; exact h.1.2.2,
    by rw [(lane_list _ _).2.1]; exact h.2.1.2.2,
    (lane_list _ _).2.2,(lane_list _ _).2.2,c.op⟩

def params (c : Config) : BusRelationalP :=
  ⟨c.a.map (fun l => l.width),c.a.map (·.bp),c.a.map (·.kind.code),
    c.b.map (fun l => l.width),c.b.map (·.bp),c.b.map (·.kind.code),c.op.mode,c.delay,c.misc,c.enable⟩

theorem component_count (c : Config) (h : Legal c) :
    (spec c h).components = c.n ∧ (spec c h).relation = c.op ∧
    (params c).latency = c.delay ∧ (params c).en = c.enable ∧ (params c).misc = c.misc := by
  simp [BusRelationalChecked.components,spec,Config.n,lanes,params]

def typed (x : Sample) : Option TV :=
  x.map fun y => ⟨⟨y.width,if y.kind = .signed then .signed else .unsigned,y.bp,
    decide (y.kind = .boolean)⟩,y.bits⟩

theorem formats (w bits : Nat) (b : Int) :
    typed (some ⟨w,bits,b,.unsigned⟩) = some ⟨{w,bp:=b},bits⟩ ∧
    typed (some ⟨w,bits,b,.signed⟩) = some ⟨{w,arith:=.signed,bp:=b},bits⟩ ∧
    typed (some ⟨1,bits,0,.boolean⟩) = some ⟨{w:=1,bool:=true},bits⟩ ∧
    typed none = none ∧
    (⟨{w,arith:=.signed,bp:=b},bits⟩ : TV).val =
      (if 2^(w-1) ≤ bits ∧ 0 < w then (bits : Int) - 2^w else bits) := by
  exact ⟨rfl,rfl,rfl,rfl,by simp [TV.val,ofBits]⟩

def readPort (g : BusExpand.Graph) (q : Nat) (x : Option TV) : Option TV := do
  let (tag,signal) ← (BusExpand.cycle g (word x))[q]?
  if tag = .model (q+1) then typed signal else none

theorem slot (ls : List Lane) (h : Proper ls) (q : Nat) (hq : q < ls.length) :
    (BusExpand.layout ls)[q]? = some ⟨ls[q],(ls.drop (q+1)).length+1,q+1,
      BusExpand.total (ls.take q)⟩ := by
  have hr : BusExpand.retained (ls.take q) = q := by
    rw [BusExpand.retained,List.filter_eq_self.mpr (fun l hl =>
      h.2.1 l (List.mem_of_mem_take hl))]
    simp [Nat.min_eq_left (Nat.le_of_lt hq)]
  have hs := BusExpand.original_position (ls.take q) (ls.drop (q+1)) ls[q]
    (h.2.1 _ (List.getElem_mem hq))
  rw [hr,← List.drop_eq_getElem_cons hq,List.take_append_drop] at hs
  exact hs

theorem model_port (ls : List Lane) (h : Proper ls) (q : Nat) (hq : q < ls.length) (x : Option TV) :
    (BusExpand.cycle (BusExpand.draw (split ls)) (word x))[q]? =
      some (.model (q+1),BusExpand.field ⟨ls[q],(ls.drop (q+1)).length+1,q+1,
        BusExpand.total (ls.take q)⟩ (word x)) := by
  rw [split,BusDelay.events ls h.1,List.getElem?_map,slot ls h q hq]
  rfl

theorem field_format (l : Lane) (hv : l.Valid) (hk : l.kept = true) (o r k : Nat) (x : Option TV) :
    typed (BusExpand.field ⟨l,k,r,o⟩ (word x)) = busExpandFieldSample (mixed l) o x := by
  rcases l with ⟨w,b,t⟩
  cases t <;> simp [BusExpand.Lane.Valid,BusExpand.Lane.kept] at hv hk
  all_goals
    cases x <;> simp [typed,word,BusExpand.field,busExpandFieldSample,mixed,
      BusExpandMixedLane.ty,BusExpandMixedKind.kept]
  all_goals split <;> simp_all

theorem operand (ls : List Lane) (h : Proper ls) (q : Nat) (hq : q < ls.length) (x : Option TV) :
    readPort (BusExpand.draw (split ls)) q x = busRelationalOperand (lanes ls h) q x := by
  simp only [readPort,model_port ls h q hq,bind,Option.bind_some,↓reduceIte,
    field_format _ (h.1.1 _ (List.getElem_mem hq)) (h.2.1 _ (List.getElem_mem hq)),
    busRelationalOperand,(lane_list ls h).1,busExpandMixedLane,List.getD,List.getElem?_map,
    List.getElem?_eq_getElem hq,Option.map_some,Option.getD_some,busExpandMixedOffset,
    busExpandMixedWidths,BusExpand.total,List.map_map,List.map_take]
  rfl

theorem enable_field (c : Config) (h : Legal c) (q : Nat) (hq : q < c.n) (x : Option TV) :
    BusDelay.readPort (BusExpand.draw (controls c.n)) q x = busDelaySourceEnable q x := by
  let d : BusDelay.Config := ⟨List.replicate c.n 1,1,true,false,true⟩
  have hd : BusDelay.Legal d := by
    simpa [BusDelay.Legal,d] using And.intro (bounds c h).1
      (And.intro h.2.2.2.2 (Nat.le_of_lt h.2.2.2.2))
  simpa [d] using BusDelay.enable_field d hd q (by simpa [d] using hq) x

end Casper.Fixed.BusRelational
