/- Generated bus comparisons, with exact fixed-point alignment and registered timing. -/
import CasperLean.Blocks.BusArith
import CasperLean.Blocks.BusParamLemmas
import CasperLean.Blocks.BusExpandRunProofs
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Core.LibraryLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Core.BusAlgebra

namespace Casper.Blocks
open Casper.HW

/-- The six comparison modes accepted by the actual relational primitive. -/
inductive BusRelation | eq | ne | lt | gt | le | ge
  deriving DecidableEq, Repr

def BusRelation.mode : BusRelation → String
  | .eq => "a=b" | .ne => "a!=b" | .lt => "a<b"
  | .gt => "a>b" | .le => "a<=b" | .ge => "a>=b"

def BusRelation.test (r : BusRelation) (x y : ℤ) : Bool :=
  match r with
  | .eq => x = y | .ne => x ≠ y | .lt => x < y
  | .gt => x > y | .le => x ≤ y | .ge => x ≥ y

/-- Compare exact integers at the finer of the two binary points. -/
def BusRelation.bit (r : BusRelation) (x y : TV) : ℕ :=
  let bp := max x.ty.bp y.ty.bp
  if r.test (x.val * 2^(bp-x.ty.bp).toNat) (y.val * 2^(bp-y.ty.bp).toNat)
    then 1 else 0

theorem BusRelation.bit_lt (r : BusRelation) (x y : TV) : r.bit x y < 2 := by
  simp only [BusRelation.bit]
  split <;> omega

theorem BusRelation.evalComb (r : BusRelation) (L : ℕ) (x y : TV) :
    (Prim.relational r.mode L).evalComb [x,y] =
      some ⟨{w := 1, bool := true}, r.bit x y⟩ := by
  cases r <;> rfl

/-- Full-length arithmetic vectors, without component broadcasting or enable ports. -/
def busRelationalParams (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ) : BusRelationalP :=
  ⟨as.map (fun a => (a.width : ℤ)), as.map (·.bp),
    as.map (fun a => if a.signed then 1 else 0),
    bs.map (fun a => (a.width : ℤ)), bs.map (·.bp),
    bs.map (fun a => if a.signed then 1 else 0), r.mode, L, false, false⟩

private def rlSplit (ls : List BusExpandLane) : Prim :=
  debusPrim (ls.map (fun a => (a.width : ℤ))) (ls.map (·.bp))
    (ls.map (fun a => if a.signed then 1 else 0)) bracketNum

private def rlName (r : BusRelation) : BRl → String
  | .a => "a" | .b => "b" | .misci => "misci" | .aDebus => "a_debus"
  | .bDebus => "b_debus" | .rel i => s!"relational{i}" | .dmisc => "dmisc"
  | .bussify => "bussify" | .out => r.mode | .misco => "misco"

/-- Explicit drawing of one comparison per pair of arithmetic lanes. -/
def busRelationalDrawing (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ) : Netlist BRl :=
  { blocks := [(.a,.inport 1),(.b,.inport 2),(.aDebus,rlSplit as),(.bDebus,rlSplit bs)] ++
      (List.range as.length).map (fun i => (.rel (i+1),.relational r.mode L)) ++
      [(.bussify,bussifyPrim as.length),(.out,.outport 1)]
    wires := [⟨.a,1,.aDebus,1⟩,⟨.b,1,.bDebus,1⟩] ++
      (List.range as.length).flatMap (fun i =>
        [⟨.aDebus,i+1,.rel (i+1),1⟩,⟨.bDebus,i+1,.rel (i+1),2⟩]) ++
      (List.range as.length).map (fun i => ⟨.rel (i+1),1,.bussify,i+1⟩) ++
      [⟨.bussify,1,.out,1⟩]
    name := rlName r }

private theorem rl_mem_blocks (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (v : BRl × Prim) : v ∈ (busRelationalDrawing as bs r L).blocks ↔
      v = (.a,.inport 1) ∨ v = (.b,.inport 2) ∨ v = (.aDebus,rlSplit as) ∨
      v = (.bDebus,rlSplit bs) ∨
      (∃ i < as.length, v = (.rel (i+1),.relational r.mode L)) ∨
      v = (.bussify,bussifyPrim as.length) ∨ v = (.out,.outport 1) := by
  simp [busRelationalDrawing, List.mem_map, List.mem_range]
  aesop

private theorem rl_mem_wires (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (w : Wire BRl) : w ∈ (busRelationalDrawing as bs r L).wires ↔
      w = ⟨.a,1,.aDebus,1⟩ ∨ w = ⟨.b,1,.bDebus,1⟩ ∨
      (∃ i < as.length, w = ⟨.aDebus,i+1,.rel (i+1),1⟩ ∨
        w = ⟨.bDebus,i+1,.rel (i+1),2⟩) ∨
      (∃ i < as.length, w = ⟨.rel (i+1),1,.bussify,i+1⟩) ∨
      w = ⟨.bussify,1,.out,1⟩ := by
  simp [busRelationalDrawing, List.mem_flatMap, List.mem_map, List.mem_range]
  aesop

private theorem rl_prim (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (vtx : BRl) (p : Prim) (hb : (vtx,p) ∈ (busRelationalDrawing as bs r L).blocks) :
    (busRelationalDrawing as bs r L).prim vtx = some p := by
  apply Netlist.prim_of_unique _ _ _ hb
  rintro ⟨b',p'⟩ hv he
  dsimp at he
  subst b'
  have h₁ := (rl_mem_blocks as bs r L _).mp hb
  have h₂ := (rl_mem_blocks as bs r L _).mp hv
  cases vtx <;> simp_all
  aesop

private theorem rl_driver (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (s vtx : BRl) (q j : ℕ)
    (hw : (⟨s,q,vtx,j⟩ : Wire BRl) ∈ (busRelationalDrawing as bs r L).wires) :
    (busRelationalDrawing as bs r L).driver vtx j = some (s,q) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hw
  intro w hw' hd hp
  have h₁ := (rl_mem_wires as bs r L _).mp hw
  have h₂ := (rl_mem_wires as bs r L _).mp hw'
  rcases h₁ with h | h | ⟨i,hi,h|h⟩ | ⟨i,hi,h⟩ | h <;> cases h <;>
    rcases h₂ with rfl | rfl | ⟨k,hk,rfl|rfl⟩ | ⟨k,hk,rfl⟩ | rfl <;>
    simp_all

private theorem rl_driver_a (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ) :
    (busRelationalDrawing as bs r L).driver .aDebus 1 = some (.a,1) := by
  apply rl_driver
  simp [busRelationalDrawing]

private theorem rl_driver_b (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ) :
    (busRelationalDrawing as bs r L).driver .bDebus 1 = some (.b,1) := by
  apply rl_driver
  simp [busRelationalDrawing]

private theorem rl_driver_rel_a (as bs : List BusExpandLane) (r : BusRelation) (L i : ℕ)
    (hi : i < as.length) :
    (busRelationalDrawing as bs r L).driver (.rel (i+1)) 1 = some (.aDebus,i+1) := by
  apply rl_driver
  exact (rl_mem_wires as bs r L _).mpr (Or.inr (Or.inr (Or.inl ⟨i,hi,Or.inl rfl⟩)))

private theorem rl_driver_rel_b (as bs : List BusExpandLane) (r : BusRelation) (L i : ℕ)
    (hi : i < as.length) :
    (busRelationalDrawing as bs r L).driver (.rel (i+1)) 2 = some (.bDebus,i+1) := by
  apply rl_driver
  exact (rl_mem_wires as bs r L _).mpr (Or.inr (Or.inr (Or.inl ⟨i,hi,Or.inr rfl⟩)))

private theorem rl_driver_pack (as bs : List BusExpandLane) (r : BusRelation) (L i : ℕ)
    (hi : i < as.length) :
    (busRelationalDrawing as bs r L).driver .bussify (i+1) = some (.rel (i+1),1) := by
  apply rl_driver
  exact (rl_mem_wires as bs r L _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))

private theorem rl_driver_out (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ) :
    (busRelationalDrawing as bs r L).driver .out 1 = some (.bussify,1) := by
  apply rl_driver
  simp [busRelationalDrawing]

theorem busRelationalDrawing_clean (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ) :
    (busRelationalDrawing as bs r L).clean = busRelationalDrawing as bs r L := by
  apply Netlist.clean_eq_self
  · intro vtx p hb j hj
    rcases (rl_mem_blocks as bs r L _).mp hb with h|h|h|h|⟨i,hi,h⟩|h|h <;> cases h
    · simp [Prim.arity] at hj
    · simp [Prim.arity] at hj
    · have : j = 0 := by simpa [rlSplit, debusPrim, Prim.arity] using hj
      subst j
      simp [rl_driver_a]
    · have : j = 0 := by simpa [rlSplit, debusPrim, Prim.arity] using hj
      subst j
      simp [rl_driver_b]
    · have : j = 0 ∨ j = 1 := by simp [Prim.arity] at hj; omega
      rcases this with rfl | rfl <;> simp [rl_driver_rel_a, rl_driver_rel_b, hi]
    · have hj' : j < as.length := by simpa [bussifyPrim, Prim.arity] using hj
      simp [rl_driver_pack, hj']
    · have : j = 0 := by simpa [Prim.arity] using hj
      subst j
      simp [rl_driver_out]
  · intro vtx p hb
    rcases (rl_mem_blocks as bs r L _).mp hb with h|h|h|h|⟨i,hi,h⟩|h|h <;> cases h
    · exact ⟨⟨.a,1,.aDebus,1⟩, by simp [busRelationalDrawing], by simp⟩
    · exact ⟨⟨.b,1,.bDebus,1⟩, by simp [busRelationalDrawing], by simp⟩
    · exact ⟨⟨.a,1,.aDebus,1⟩, by simp [busRelationalDrawing], by simp⟩
    · exact ⟨⟨.b,1,.bDebus,1⟩, by simp [busRelationalDrawing], by simp⟩
    · refine ⟨⟨.rel (i+1),1,.bussify,i+1⟩, ?_, by simp⟩
      exact (rl_mem_wires as bs r L _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩))))
    · exact ⟨⟨.bussify,1,.out,1⟩, by simp [busRelationalDrawing], by simp⟩
    · exact ⟨⟨.bussify,1,.out,1⟩, by simp [busRelationalDrawing], by simp⟩

private theorem rl_fold_append {α β γ : Type} (xs : List α) (init : List β × List γ)
    (f : α → List β) (g : α → List γ) :
    xs.foldl (fun s x => (s.1 ++ f x, s.2 ++ g x)) init =
      (init.1 ++ xs.flatMap f, init.2 ++ xs.flatMap g) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

private theorem rl_any_width (ls : List BusExpandLane) (hv : ∀ a ∈ ls, a.Valid) :
    (ls.map (fun a => (a.width : ℤ))).any (· ≤ 0) = false := by
  simp only [List.any_eq_false, List.mem_map]
  rintro w ⟨a,ha,rfl⟩
  have := (hv a ha).1
  simp only [decide_eq_true_eq]
  omega

/-- The generated common vector form has exactly the stated wires and blocks. -/
theorem busRelational_generate (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (hn : 0 < as.length) (hlen : bs.length = as.length)
    (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid) :
    busRelational (busRelationalParams as bs r L) = .ok (busRelationalDrawing as bs r L) := by
  have hrep (xs : List ℤ) (hxs : xs.length = as.length) :
      repTo xs as.length = .ok xs := repTo_of_length xs as.length hn hxs
  have he : [as.length,as.length,as.length,as.length,as.length,as.length].eraseDups =
      [as.length] := by simp [List.eraseDups_cons]
  have hbRep (f : BusExpandLane → ℤ) :
      repTo (bs.map f) as.length = .ok (bs.map f) := hrep _ (by simp [hlen])
  have haRep (f : BusExpandLane → ℤ) :
      repTo (as.map f) as.length = .ok (as.map f) := hrep _ (by simp)
  simp only [busRelational, busRelationalParams, Bool.false_eq_true, ↓reduceIte,
    rl_any_width as ha, rl_any_width bs hb, List.length_map, hlen]
  simp [he, List.foldl, max_self, Nat.mod_self, haRep, hbRep]
  change Except.ok (Netlist.clean _) = _
  rw [rl_fold_append]
  have hwire : (List.range as.length).flatMap (fun i =>
      [(⟨BRl.aDebus,i % as.length+1,.rel (i+1),1⟩ : Wire BRl),
        ⟨.bDebus,i % as.length+1,.rel (i+1),2⟩]) =
      (List.range as.length).flatMap (fun i =>
      [⟨.aDebus,i+1,.rel (i+1),1⟩,⟨.bDebus,i+1,.rel (i+1),2⟩]) := by
    apply List.flatMap_congr
    intro i hi
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hi)]
  simp only [hwire, ← List.map_eq_flatMap]
  rw [← busRelationalDrawing_clean as bs r L]
  apply congrArg (fun n : Netlist BRl => (Except.ok n.clean : Except String (Netlist BRl)))
  simp only [busRelationalDrawing, rlSplit, List.append_assoc]
  congr 1

/-- The selected input field, with the splitter's declared arithmetic type. -/
def busRelationalLaneValue (ls : List BusExpandLane) (x : TV) (i : ℕ) : TV :=
  ⟨(ls.getD i ⟨0,0,false⟩).ty, field (busExpandWidths ls) x.bits i⟩

/-- The per-cycle comparison result before registering, as a one-bit natural. -/
def busRelationalBit (as bs : List BusExpandLane) (r : BusRelation) (x y : TV) (i : ℕ) : ℕ :=
  r.bit (busRelationalLaneValue as x i) (busRelationalLaneValue bs y i)

/-- Expected result of each registered comparator. -/
def busRelationalLaneOutput (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (x y : ℕ → TV) (t i : ℕ) : TV :=
  ⟨{w := 1, bool := true}, delayed L 0 (fun s => busRelationalBit as bs r (x s) (y s) i) t⟩

def busRelationalOutput (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (x y : ℕ → TV) (t : ℕ) : TV :=
  ⟨{w := as.length}, Casper.concat ((List.range as.length).map fun i =>
    ((busRelationalLaneOutput as bs r L x y t i).bits,1))⟩

private theorem rl_eval_split (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (ls : List BusExpandLane) (port : ℕ) (src dst : BRl)
    (hp : (busRelationalDrawing as bs r L).prim src = some (.inport port))
    (hp' : (busRelationalDrawing as bs r L).prim dst = some (rlSplit ls))
    (hd : (busRelationalDrawing as bs r L).driver dst 1 = some (src,1))
    (hn : 0 < ls.length) (hv : ∀ a ∈ ls, a.Valid)
    (inp : ℕ → ℕ → Option TV) (x : TV) (t g i : ℕ) (hi : i < ls.length)
    (hw : x.ty.w = (busExpandWidths ls).sum) (hx : inp port t = some x) :
    (busRelationalDrawing as bs r L).eval inp (g+2) t dst (i+1) =
      some (busRelationalLaneValue ls x i) := by
  apply Netlist.eval_lib_unary_value _ inp hp' hd (g+1) t (i+1) x
  · rw [Netlist.eval_inport _ inp hp]
    exact hx
  · intro ins hins
    simpa [busRelationalLaneValue, List.getElem?_eq_getElem hi, rlSplit, debusPrim,
      busExpandParams] using busExpand_sem_value ls hn hv i 64 t t hi (by omega) ins x hw hins

private theorem rl_eval_rel (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (hn : 0 < as.length) (hlen : bs.length = as.length)
    (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid)
    (inp : ℕ → ℕ → Option TV) (x y : ℕ → TV)
    (hwx : ∀ t, (x t).ty.w = (busExpandWidths as).sum)
    (hwy : ∀ t, (y t).ty.w = (busExpandWidths bs).sum)
    (hx : ∀ t, inp 1 t = some (x t)) (hy : ∀ t, inp 2 t = some (y t))
    (t g i : ℕ) (hi : i < as.length) :
    (busRelationalDrawing as bs r L).eval inp (g+3) t (.rel (i+1)) 1 =
      some (busRelationalLaneOutput as bs r L x y t i) := by
  let nl := busRelationalDrawing as bs r L
  have hp : nl.prim (.rel (i+1)) = some (.relational r.mode L) := by
    apply rl_prim
    exact (rl_mem_blocks as bs r L _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩)))))
  have heA (s : ℕ) : nl.eval inp (g+2) s .aDebus (i+1) =
      some (busRelationalLaneValue as (x s) i) := by
    apply rl_eval_split as bs r L as 1 .a .aDebus
      (rl_prim as bs r L _ _ (by simp [busRelationalDrawing]))
      (rl_prim as bs r L _ _ (by simp [busRelationalDrawing]))
      (rl_driver_a as bs r L) hn ha inp (x s) s g i hi (hwx s) (hx s)
  have heB (s : ℕ) : nl.eval inp (g+2) s .bDebus (i+1) =
      some (busRelationalLaneValue bs (y s) i) := by
    apply rl_eval_split as bs r L bs 2 .b .bDebus
      (rl_prim as bs r L _ _ (by simp [busRelationalDrawing]))
      (rl_prim as bs r L _ _ (by simp [busRelationalDrawing]))
      (rl_driver_b as bs r L) (by omega) hb inp (y s) s g i (by omega) (hwy s) (hy s)
  dsimp only [nl] at heA heB
  have hiAll (s : ℕ) : nl.inputsAll inp (g+2) (.rel (i+1)) 2 s =
      some [busRelationalLaneValue as (x s) i, busRelationalLaneValue bs (y s) i] := by
    simp [Netlist.inputsAll, List.range_succ, rl_driver_rel_a, rl_driver_rel_b, hi,
      nl, heA, heB]
  rw [Netlist.eval_comb _ inp hp rfl rfl (by intro n h; cases h)]
  change ((nl.inputsAll inp (g+2) (.rel (i+1)) 2 t).bind fun vs =>
    ((Prim.relational r.mode L).evalComb vs).bind fun now =>
      if L = 0 then some now else if L ≤ t then
        (nl.inputsAll inp (g+2) (.rel (i+1)) 2 (t-L)).bind
          (Prim.relational r.mode L).evalComb else some {now with bits := 0}) = _
  rw [hiAll]
  simp only [Option.bind_some, BusRelation.evalComb]
  by_cases hL : L = 0
  · subst L
    simp [busRelationalLaneOutput, busRelationalBit]
  · simp only [hL, ↓reduceIte]
    split_ifs with ht
    · rw [hiAll, Option.bind_some, BusRelation.evalComb]
      simp [busRelationalLaneOutput, busRelationalBit, delayed, ht]
    · simp [busRelationalLaneOutput, delayed, ht]

private theorem rl_eval_out (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (hn : 0 < as.length) (hlen : bs.length = as.length)
    (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid)
    (inp : ℕ → ℕ → Option TV) (x y : ℕ → TV)
    (hwx : ∀ t, (x t).ty.w = (busExpandWidths as).sum)
    (hwy : ∀ t, (y t).ty.w = (busExpandWidths bs).sum)
    (hx : ∀ t, inp 1 t = some (x t)) (hy : ∀ t, inp 2 t = some (y t)) (t g : ℕ) :
    (busRelationalDrawing as bs r L).eval inp (g+5) t .out 1 =
      some (busRelationalOutput as bs r L x y t) := by
  rw [Netlist.eval_outport _ inp
    (rl_prim as bs r L .out (.outport 1) (by simp [busRelationalDrawing]))
    (rl_driver_out as bs r L)]
  apply Netlist.eval_lib_values _ inp
    (rl_prim as bs r L .bussify (bussifyPrim as.length) (by simp [busRelationalDrawing]))
    (g+3) t 1 (busRelationalLaneOutput as bs r L x y t)
  · intro i hi
    rw [rl_driver_pack as bs r L i hi]
    exact rl_eval_rel as bs r L hn hlen ha hb inp x y hwx hwy hx hy t g i hi
  · intro ins hins
    have he := busCreate_sem_value as.length hn 64 t t ins
      (busRelationalLaneOutput as bs r L x y t) (by omega) hins
    simpa [busRelationalOutput, busRelationalLaneOutput] using he

/-- The actual common bus-comparison generator succeeds, and every cycle of its
reference evaluation is the packed vector of delayed fixed-point comparisons.
The two input buses may have different per-lane widths, signedness and binary
points. Only their lane counts agree. Nested pack/split calls use actual runners. -/
theorem busRelational_correct (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (hn : 0 < as.length) (hlen : bs.length = as.length)
    (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid)
    (inp : ℕ → ℕ → Option TV) (x y : ℕ → TV)
    (hwx : ∀ t, (x t).ty.w = (busExpandWidths as).sum)
    (hwy : ∀ t, (y t).ty.w = (busExpandWidths bs).sum)
    (hx : ∀ t, inp 1 t = some (x t)) (hy : ∀ t, inp 2 t = some (y t))
    (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busRelational (busRelationalParams as bs r L) = .ok nl ∧
      ∀ t, nl.eval inp f t .out 1 = some (busRelationalOutput as bs r L x y t) := by
  refine ⟨busRelationalDrawing as bs r L, busRelational_generate as bs r L hn hlen ha hb, ?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5, by omega⟩
  intro t
  exact rl_eval_out as bs r L hn hlen ha hb inp x y hwx hwy hx hy t g

theorem busRelational_eval (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (hn : 0 < as.length) (hlen : bs.length = as.length)
    (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid)
    (inp : ℕ → ℕ → Option TV) (x y : ℕ → TV)
    (hwx : ∀ t, (x t).ty.w = (busExpandWidths as).sum)
    (hwy : ∀ t, (y t).ty.w = (busExpandWidths bs).sum)
    (hx : ∀ t, inp 1 t = some (x t)) (hy : ∀ t, inp 2 t = some (y t))
    (t f : ℕ) (hf : 5 ≤ f) (nl : Netlist BRl)
    (hg : busRelational (busRelationalParams as bs r L) = .ok nl) :
    nl.eval inp f t .out 1 = some (busRelationalOutput as bs r L x y t) := by
  rw [busRelational_generate as bs r L hn hlen ha hb] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5, by omega⟩
  exact rl_eval_out as bs r L hn hlen ha hb inp x y hwx hwy hx hy t g

theorem busRelationalLaneOutput_fitted (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (x y : ℕ → TV) (t i : ℕ) :
    (busRelationalLaneOutput as bs r L x y t i).bits < 2 := by
  simp only [busRelationalLaneOutput, delayed]
  split
  · exact r.bit_lt _ _
  · omega

theorem busRelationalOutput_fitted (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (x y : ℕ → TV) (t : ℕ) :
    (busRelationalOutput as bs r L x y t).bits < 2^as.length := by
  have h := Casper.concat_lt ((List.range as.length).map fun i =>
    ((busRelationalLaneOutput as bs r L x y t i).bits,1)) (by
      rintro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      simpa using busRelationalLaneOutput_fitted as bs r L x y t i)
  simpa [busRelationalOutput, List.map_map, Function.comp_def] using h

/-- Bit `i` in MSB-first lane order records exactly its own comparison. -/
theorem busRelationalOutput_field (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (x y : ℕ → TV) (t i : ℕ) (hi : i < as.length) :
    field (List.replicate as.length 1) (busRelationalOutput as bs r L x y t).bits i =
      delayed L 0 (fun s => busRelationalBit as bs r (x s) (y s) i) t := by
  have h := Casper.field_concat ((List.range as.length).map fun i =>
    ((busRelationalLaneOutput as bs r L x y t i).bits,1)) (by
      rintro p hp
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      simpa using busRelationalLaneOutput_fitted as bs r L x y t j) i (by simpa using hi)
  simpa [busRelationalOutput, busRelationalLaneOutput, List.map_map, Function.comp_def] using h

private theorem rl_concat_zero (n : ℕ) :
    Casper.concat (List.replicate n (0,1)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Casper.concat, ih]

theorem busRelationalOutput_startup (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (x y : ℕ → TV) (t : ℕ) (ht : t < L) :
    busRelationalOutput as bs r L x y t = ⟨{w := as.length},0⟩ := by
  simp [busRelationalOutput, busRelationalLaneOutput, delayed, show ¬ L ≤ t by omega,
    rl_concat_zero]

/-- Every bit of the generated output bus is its corresponding comparison,
delayed by the requested latency and initialized to zero. -/
theorem busRelational_eval_field (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (hn : 0 < as.length) (hlen : bs.length = as.length)
    (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid)
    (inp : ℕ → ℕ → Option TV) (x y : ℕ → TV)
    (hwx : ∀ t, (x t).ty.w = (busExpandWidths as).sum)
    (hwy : ∀ t, (y t).ty.w = (busExpandWidths bs).sum)
    (hx : ∀ t, inp 1 t = some (x t)) (hy : ∀ t, inp 2 t = some (y t))
    (t f i : ℕ) (hf : 5 ≤ f) (hi : i < as.length) (nl : Netlist BRl)
    (hg : busRelational (busRelationalParams as bs r L) = .ok nl) :
    (nl.eval inp f t .out 1).map (fun v => field (List.replicate as.length 1) v.bits i) =
      some (delayed L 0 (fun s => busRelationalBit as bs r (x s) (y s) i) t) := by
  rw [busRelational_eval as bs r L hn hlen ha hb inp x y hwx hwy hx hy t f hf nl hg]
  simp only [Option.map_some, busRelationalOutput_field as bs r L x y t i hi]

theorem busRelational_eval_startup (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (hn : 0 < as.length) (hlen : bs.length = as.length)
    (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid)
    (inp : ℕ → ℕ → Option TV) (x y : ℕ → TV)
    (hwx : ∀ t, (x t).ty.w = (busExpandWidths as).sum)
    (hwy : ∀ t, (y t).ty.w = (busExpandWidths bs).sum)
    (hx : ∀ t, inp 1 t = some (x t)) (hy : ∀ t, inp 2 t = some (y t))
    (t f : ℕ) (hf : 5 ≤ f) (ht : t < L) (nl : Netlist BRl)
    (hg : busRelational (busRelationalParams as bs r L) = .ok nl) :
    nl.eval inp f t .out 1 = some ⟨{w := as.length},0⟩ := by
  rw [busRelational_eval as bs r L hn hlen ha hb inp x y hwx hwy hx hy t f hf nl hg,
    busRelationalOutput_startup as bs r L x y t ht]

end Casper.Blocks
