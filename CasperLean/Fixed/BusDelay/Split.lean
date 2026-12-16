import CasperLean.Fixed.BusDelay.Graph
import CasperLean.Blocks.BusDelayCompleteWideValues

namespace Casper.Fixed.BusDelay
open Casper.HW Casper.Blocks
open BusExpand (Lane Slot Sample)

def word (x : Option TV) : Sample :=
  x.map fun y => ⟨y.ty.w,y.bits,y.ty.bp,if y.ty.bool then .boolean else
    if y.ty.arith = .signed then .signed else .unsigned⟩

def typed (x : Sample) : Option TV :=
  x.map fun y => ⟨{w := y.width, bp := y.bp, bool := y.kind = .boolean},y.bits⟩

theorem conversion (t : TV) (y : BusExpand.Word) :
    word (some t) = some ⟨t.ty.w,t.bits,t.ty.bp,
        if t.ty.bool then .boolean else if t.ty.arith = .signed then .signed else .unsigned⟩ ∧
    typed (some y) = some ⟨⟨y.width,.unsigned,y.bp,decide (y.kind = .boolean)⟩,y.bits⟩ ∧
    word none = none ∧ typed none = none := ⟨rfl,rfl,rfl,rfl⟩

/-- Select an actual model event at the requested physical rank. -/
def readPort (g : BusExpand.Graph) (q : Nat) (x : Option TV) : Option TV := do
  let (tag,signal) ← (BusExpand.cycle g (word x))[q]?
  if tag = .model (q+1) then typed signal else none

theorem events (ls : List Lane) (h : BusExpand.Legal ls) (x : Sample) :
    BusExpand.cycle (BusExpand.draw ⟨ls,false,true,"",true⟩) x =
      (BusExpand.layout ls).map (fun s => (.model s.rank,BusExpand.field s x)) := by
  rw [BusExpand.cycle_exact _ h,BusExpand.expected]
  change (BusExpand.layout ls).flatMap (fun s => [(BusExpand.Target.model s.rank,BusExpand.field s x)]) = _
  generalize BusExpand.layout ls = slots
  induction slots <;> simp [*]

theorem selected (ls : List Lane) (h : BusExpand.Legal ls) (q : Nat) (s : Slot)
    (hs : (BusExpand.layout ls)[q]? = some s) (hp : s.rank = q+1) (x : Option TV) :
    readPort (BusExpand.draw ⟨ls,false,true,"",true⟩) q x =
      typed (BusExpand.field s (word x)) := by
  simp [readPort,events ls h,List.getElem?_map,hs,hp]

theorem data_field (c : Config) (h : Legal c) (q : Nat) (hq : q < c.ws.length) (x : Option TV) :
    readPort (BusExpand.draw (split c.ws)) q x = busDelaySourceField c.ws q x := by
  let f := fun w => (⟨w,0,.unsigned⟩ : Lane)
  have hl := (split_legal c h).1
  change BusExpand.Legal (c.ws.map f) at hl
  have hr : BusExpand.retained ((c.ws.take q).map f) = q := by
    rw [BusExpand.retained,List.filter_eq_self.mpr]
    · simp [Nat.min_eq_left (Nat.le_of_lt hq)]
    · intro y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      rfl
  have hs := BusExpand.original_position ((c.ws.take q).map f)
    ((c.ws.drop (q+1)).map f) (f c.ws[q]) rfl
  rw [hr,← List.map_cons,← List.map_append,← List.drop_eq_getElem_cons hq,List.take_append_drop] at hs
  rw [show split c.ws = ⟨c.ws.map f,false,true,"",true⟩ from rfl,selected _ hl q _ hs rfl]
  cases x <;> simp [word,typed,BusExpand.field,BusExpand.total,f,Function.comp_def,
    busDelaySourceField,List.getElem?_eq_getElem hq]

theorem enable_field (c : Config) (h : Legal c) (q : Nat) (hq : q < c.ws.length) (x : Option TV) :
    readPort (BusExpand.draw (controls c.ws.length)) q x = busDelaySourceEnable q x := by
  let bit : Lane := ⟨1,0,.boolean⟩
  have hs := BusExpand.original_position (List.replicate q bit)
    (List.replicate (c.ws.length-q-1) bit) bit rfl
  rw [← List.replicate_succ,← List.replicate_add,
    show q + (c.ws.length-q-1+1) = c.ws.length by omega,BusExpand.total_repeat,
    BusExpand.retained,List.filter_eq_self.mpr (by
      intro y hy
      rw [(List.mem_replicate.mp hy).2]
      rfl),List.length_replicate] at hs
  rw [show controls c.ws.length = ⟨List.replicate c.ws.length bit,false,true,"",true⟩ from rfl,
    selected (List.replicate c.ws.length bit) (split_legal c h).2 q _ hs rfl]
  cases x <;> simp [word,typed,BusExpand.field,bit,busDelaySourceEnable]

end Casper.Fixed.BusDelay
