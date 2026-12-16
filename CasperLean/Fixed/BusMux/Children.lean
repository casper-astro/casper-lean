import CasperLean.Fixed.BusMux.Graph
import CasperLean.Fixed.BusMux.Cache
import CasperLean.Fixed.BusDelay.Children

namespace Casper.Fixed.BusMux
open Casper.HW Casper.Blocks
open BusDelay (split dataArgs createArgs)

/-- Each path is the result of a separate direct-child lookup. A replaced
or missing block has no reusable state. -/
structure Prior where
  data : Nat → Option (BusExpand.Value × BusExpand.State)
  control : Option BusExpand.State
  join : Option (BusCreate.Cache × Netlist BC)

def vacant : Prior := ⟨fun _ => none,none,none⟩

structure Context where
  hash : Hash
  eh : BusExpand.Hash
  ch : BusCreate.Hash
  lib : Bool
  emptyOK : String → Bool
  interrupted : Bool

def inherited (p : Prior) (i : Nat) := ((p.data i).map Prod.fst).getD (BusExpand.scalar 2)

/-- Compare the elements of parameters.defaults by dimensions and value.
Scalar.other holds a canonical value, including one representative for NaN.
No fixed-width conversion is applied to the integer payloads. -/
def childValue : BusExpand.Value → Value
  | .text s => charRow s
  | .array _ .row xs => .array .double 1 xs.length xs
  | .array _ .column xs => .array .double xs.length 1 xs
  | .array _ .emptyMatrix xs => .array .double 0 0 xs

def childCell (a : BusExpand.Args) : Args := a.map fun (k,v) => (k,childValue v)

theorem child_entries (a : BusExpand.Args) (k t : String) (v : BusExpand.Value) :
    childCell [] = [] ∧ childCell ((k,v)::a) = (k,childValue v)::childCell a ∧
      childValue (.text t) = charRow t := ⟨rfl,rfl,rfl⟩

theorem child_dimensions (d : BusExpand.Class) (xs : List BusExpand.Scalar) :
    childValue (.array d .row xs) = .array .double 1 xs.length xs ∧
    childValue (.array d .column xs) = .array .double xs.length 1 xs ∧
    childValue (.array d .emptyMatrix []) = .array .double 0 0 [] := ⟨rfl,rfl,rfl⟩

theorem child_isequaln :
    childCell [("flag",.array .logical .row [.int 1]),("tag",.text "off"),
      ("nan",.array .single .row [.other "NaN"])] =
    childCell [("flag",BusExpand.scalar 1),("tag",.array (.uint 8) .row [.int 111,.int 102,.int 102]),
      ("nan",.array .double .row [.other "NaN"])] ∧
    childValue (.array .single .row [.other "NaN"]) ≠ childValue (BusExpand.scalar 0) ∧
    childValue (.text "off") ≠ childValue (.array (.uint 8) .column [.int 111,.int 102,.int 102]) ∧
    childValue (.text "") ≠ childValue (.array .logical .row []) := by decide

/-- Reuse the typed version, hash and recursive snapshot checks unchanged.
Only the separate defaults cell uses cross-class equality. -/
def expandExact (hash : BusExpand.Hash) (old : BusExpand.Cache) (a : BusExpand.Args) : Bool :=
  BusExpand.sameState hash old (BusExpand.key a) &&
  decide (old.parameterCell.map childCell = some (childCell BusExpand.defaults) ∧
    old.parameters.length = a.length) &&
  a.all (fun p => decide (BusExpand.findKey p.1 old.parameters = some p.2))

def ExpanderMatch (hash : BusExpand.Hash) (old : BusExpand.Cache) (a : BusExpand.Args) : Prop :=
  old.version = some 3 ∧ old.hash = some (hash (BusExpand.key a)) ∧
  old.snapshot = some ⟨BusExpand.defaults,a⟩ ∧
  old.parameterCell.map childCell = some (childCell BusExpand.defaults) ∧
  old.parameters.length = a.length ∧ ∀ x ∈ a, BusExpand.findKey x.1 old.parameters = some x.2

theorem expand_hit_iff (hash : BusExpand.Hash) (old : BusExpand.Cache) (a : BusExpand.Args) :
    expandExact hash old a = true ↔ ExpanderMatch hash old a := by
  simp only [expandExact,BusExpand.sameState,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true]
  simp only [ExpanderMatch,BusExpand.key,and_assoc]

theorem canonical_bridge (hash : BusExpand.Hash) (old : BusExpand.Cache) (a : BusExpand.Args)
    (h : old.parameterCell = some BusExpand.defaults) :
    expandExact hash old a = BusExpand.sameExact hash old a := by
  rw [Bool.eq_iff_iff,expand_hit_iff,BusExpand.hit_iff]
  simp only [ExpanderMatch,h,Option.map_some,true_and]

theorem child_snapshot_miss (hash : BusExpand.Hash) (old : BusExpand.Cache) (a : BusExpand.Args)
    (h : old.snapshot ≠ some ⟨BusExpand.defaults,a⟩) :
    expandExact hash old a = false := by
  rw [Bool.eq_false_iff,ne_eq,expand_hit_iff]
  exact fun ok => h ok.2.2.1

theorem child_parameter_miss (hash : BusExpand.Hash) (old : BusExpand.Cache) (a : BusExpand.Args)
    (p : String × BusExpand.Value) (hp : p ∈ a)
    (h : BusExpand.findKey p.1 old.parameters ≠ some p.2) :
    expandExact hash old a = false := by
  rw [Bool.eq_false_iff,ne_eq,expand_hit_iff]
  exact fun ok => h (ok.2.2.2.2.2 p hp)

def dataHit (e : Context) (p : Prior) (c : Config) (i : Nat) : Bool :=
  decide (i < c.n) && (p.data i).any (fun (v,s) => expandExact e.eh s.cache (dataArgs c.ws v))

def controlHit (e : Context) (p : Prior) (c : Config) : Bool :=
  !bypass c && p.control.any (fun s => expandExact e.eh s.cache (selArgs c))

def joinHit (e : Context) (p : Prior) (c : Config) : Bool :=
  p.join.any (fun (k,_) => BusCreate.sameState e.ch k (createArgs (lanes c)))

def update (e : Context) (p : Prior) (c : Config) : Prior :=
  ⟨fun i => if i < c.n then
      if dataHit e p c i then p.data i else
        let v := inherited p i
        some (v,⟨BusExpand.save e.eh e.lib (dataArgs c.ws v),BusExpand.draw (split c.ws),
          BusExpand.display (split c.ws)⟩)
    else none,
   if bypass c then none else
     if controlHit e p c then p.control else
       some ⟨BusExpand.save e.eh e.lib (selArgs c),BusExpand.draw (split (selWidths c)),
         BusExpand.display (split (selWidths c))⟩,
   if joinHit e p c then p.join else
     some (BusCreate.save e.ch e.lib (createArgs (lanes c)),BusCreate.drawing (lanes c))⟩

theorem child_keys (e : Context) (p : Prior) (c : Config) (i : Nat) :
    (dataHit e p c i = true ↔ i < c.n ∧ ∃ v s, p.data i = some (v,s) ∧
      ExpanderMatch e.eh s.cache (dataArgs c.ws v)) ∧
    (controlHit e p c = true ↔ fan c ≠ 1 ∧ ∃ s, p.control = some s ∧ ExpanderMatch e.eh s.cache (selArgs c)) ∧
    (joinHit e p c = true ↔ ∃ k g, p.join = some (k,g) ∧ k.version = some 3 ∧
      k.state = some (e.ch (BusCreate.key (createArgs (lanes c)))) ∧
      k.snapshot = some ⟨[("inputNum",.integral .double 2)],createArgs (lanes c)⟩) := by
  refine ⟨?_,?_,?_⟩
  · rcases hd : p.data i with _ | ⟨v,s⟩ <;> simp [dataHit,hd,expand_hit_iff]
  · cases hs : p.control <;> simp [controlHit,hs,expand_hit_iff,bypass]
  · rcases hj : p.join with _ | ⟨k,g⟩ <;> simp [joinHit,hj,BusCreate.cache_exact]

theorem saved_child_cell (hash : BusExpand.Hash) (a : BusExpand.Args)
    (h : (a.map Prod.fst).Nodup) (cell : Option BusExpand.Args) :
    expandExact hash {BusExpand.save hash false a with parameterCell := cell} a = true ↔
      cell.map childCell = some (childCell BusExpand.defaults) := by
  rw [expand_hit_iff]
  simp only [ExpanderMatch,BusExpand.save,Bool.false_eq_true,↓reduceIte,BusExpand.key,
    BusExpand.store_unique a h,true_and]
  exact ⟨And.left,fun he => ⟨he,BusExpand.find_member a h⟩⟩

/-- Alter just the two saved defaults cells. Each expander keeps its own
matching snapshot, named arguments, hash and arbitrary prior drawing. -/
def withCells (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State)
    (x y : BusExpand.Args) : Prior :=
  ⟨fun _ => some (v,{d with cache :=
    {BusExpand.save e.eh false (dataArgs c.ws v) with parameterCell := some x}}),
   some {z with cache := {BusExpand.save e.eh false (selArgs c) with parameterCell := some y}},
   none⟩

theorem expander_cells (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State)
    (x y : BusExpand.Args) (i : Nat) :
    let p := withCells e c v d z x y
    (dataHit e p c i = true ↔ i < c.n ∧ childCell x = childCell BusExpand.defaults) ∧
    (controlHit e p c = true ↔ fan c ≠ 1 ∧ childCell y = childCell BusExpand.defaults) := by
  have hd := saved_child_cell e.eh (dataArgs c.ws v) (by simp [dataArgs]) (some x)
  have hz := saved_child_cell e.eh (selArgs c) (by simp [selArgs,selectorArgs]) (some y)
  simp [dataHit,controlHit,withCells,bypass,hd,hz]

/-- A case-only edit of either saved output flag precludes reuse in each
expander role, even with the original typed snapshot and matching hash. -/
theorem expander_case_miss (e : Context) (c : Config) (v : BusExpand.Value)
    (d z : BusExpand.State) (i : Nat) :
    let x := BusExpand.defaults.set 5 ("outputToWorkspace",.text "OFF")
    let y := BusExpand.defaults.set 7 ("outputToModelAsWell",.text "OFF")
    let p := withCells e c v d z x y
    let q := withCells e c v d z y x
    dataHit e p c i = false ∧ controlHit e p c = false ∧
      dataHit e q c i = false ∧ controlHit e q c = false := by
  intro x y p q
  have case_ne := character_codes.2.2.2.2.1
  have hx : childCell x ≠ childCell BusExpand.defaults := by
    simp [x,BusExpand.defaults,childCell,childValue,case_ne]
  have hy : childCell y ≠ childCell BusExpand.defaults := by
    simp [y,BusExpand.defaults,childCell,childValue,case_ne]
  have hp := expander_cells e c v d z x y i
  have hq := expander_cells e c v d z y x i
  exact ⟨Bool.eq_false_iff.mpr fun h => hx (hp.1.mp h).2,
    Bool.eq_false_iff.mpr fun h => hy (hp.2.mp h).2,
    Bool.eq_false_iff.mpr fun h => hy (hq.1.mp h).2,
    Bool.eq_false_iff.mpr fun h => hx (hq.2.mp h).2⟩

theorem outputNum_test (d : BusExpand.Class) (n : Int) :
    childCell (BusExpand.defaults.set 1 ("outputNum",.array d .row [.int n])) =
      childCell BusExpand.defaults ↔ n = 2 := by
  simp [BusExpand.defaults,childCell,childValue,BusExpand.scalar]

theorem outputNum_hits (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State)
    (i : Nat) (hi : i < c.n) (hb : fan c ≠ 1) :
    let x := BusExpand.defaults.set 1 ("outputNum",.array (.uint 8) .row [.int 2])
    let p := withCells e c v d z x x
    dataHit e p c i = true ∧ controlHit e p c = true := by
  intro x p
  have h := expander_cells e c v d z x x i
  have he := (outputNum_test (.uint 8) 2).mpr rfl
  exact ⟨h.1.mpr ⟨hi,he⟩,h.2.mpr ⟨hb,he⟩⟩

theorem outputNum_misses (e : Context) (c : Config) (v : BusExpand.Value) (d z : BusExpand.State)
    (i : Nat) (n : Int) (hn : n ≠ 2) :
    let x := BusExpand.defaults.set 1 ("outputNum",.array (.uint 8) .row [.int n])
    let p := withCells e c v d z x x
    dataHit e p c i = false ∧ controlHit e p c = false := by
  intro x p
  have h := expander_cells e c v d z x x i
  have ne := mt (outputNum_test (.uint 8) n).mp hn
  exact ⟨Bool.eq_false_iff.mpr fun hh => ne (h.1.mp hh).2,
    Bool.eq_false_iff.mpr fun hh => ne (h.2.mp hh).2⟩

theorem outputNum_snapshot_miss (hash : BusExpand.Hash) (a : BusExpand.Args) :
    let x := BusExpand.defaults.set 1 ("outputNum",.array (.uint 8) .row [.int 2])
    expandExact hash {BusExpand.save hash false a with
      parameterCell := some x, snapshot := some ⟨x,a⟩} a = false := by
  intro x
  apply child_snapshot_miss
  have ne : x ≠ BusExpand.defaults := by decide
  simp [ne]

theorem independent (e : Context) (p : Prior) (c : Config) (i : Nat) :
    inherited p i = ((p.data i).map Prod.fst).getD (BusExpand.scalar 2) ∧
    (update e p c).data i =
      (if dataHit e p c i then p.data i else if i < c.n then
        some (inherited p i,⟨BusExpand.save e.eh e.lib (dataArgs c.ws (inherited p i)),
          BusExpand.draw (split c.ws),BusExpand.display (split c.ws)⟩) else none) ∧
    (update e p c).control =
      (if controlHit e p c then p.control else if fan c = 1 then none else
        some ⟨BusExpand.save e.eh e.lib (selArgs c),BusExpand.draw (split (selWidths c)),
          BusExpand.display (split (selWidths c))⟩) ∧
    (update e p c).join =
      (if joinHit e p c then p.join else
        some (BusCreate.save e.ch e.lib (createArgs (lanes c)),BusCreate.drawing (lanes c))) := by
  refine ⟨rfl,?_,?_,rfl⟩
  · by_cases hi : i < c.n <;> simp [update,dataHit,hi]
  · by_cases hb : fan c = 1 <;> simp [update,controlHit,bypass,hb]

theorem cleanup (e : Context) (p : Prior) (c : Config) :
    (∀ i ≥ c.n, dataHit e p c i = false ∧ (update e p c).data i = none) ∧
    (fan c = 1 → controlHit e p c = false ∧ (update e p c).control = none) := by
  constructor
  · intro i hi; simp [update,dataHit,Nat.not_lt.mpr hi]
  · intro h; simp [update,controlHit,bypass,h]

theorem fresh_children (e : Context) (c : Config) (i : Nat) :
    dataHit e vacant c i = false ∧ controlHit e vacant c = false ∧ joinHit e vacant c = false ∧
    inherited vacant i = BusExpand.scalar 2 ∧
    ((update e vacant c).data i).map (fun p => p.2.graph) =
      (if i < c.n then some (BusExpand.draw (split c.ws)) else none) ∧
    (update e vacant c).control.map BusExpand.State.graph =
      (if bypass c then none else some (BusExpand.draw (split (selWidths c)))) ∧
    (update e vacant c).join.map Prod.snd = some (BusCreate.drawing (lanes c)) := by
  by_cases hi : i < c.n <;> cases hb : bypass c <;>
    simp [vacant,update,dataHit,controlHit,joinHit,inherited,hi,hb]

/-- Realize arbitrary hit subsets on the input expanders, independently
of the selector and creator, even with stale connections. -/
def seeded (e : Context) (c : Config) (v : Values) (d : Nat → BusExpand.State) (z : BusExpand.State)
    (g : Netlist BC) (a : Nat → Bool) (b j : Bool) : Prior :=
  ⟨fun i => some (v i,{d i with cache := BusExpand.save e.eh (!(a i)) (dataArgs c.ws (v i))}),
   some {z with cache := BusExpand.save e.eh (!b) (selArgs c)},
   some (BusCreate.save e.ch (!j) (createArgs (lanes c)),g)⟩

theorem independent_reachable (e : Context) (c : Config) (v : Values)
    (d : Nat → BusExpand.State) (z : BusExpand.State) (g : Netlist BC)
    (a : Nat → Bool) (b j : Bool) (i : Nat) :
    let p := seeded e c v d z g a b j
    dataHit e p c i = (decide (i < c.n) && a i) ∧
    controlHit e p c = (!bypass c && b) ∧ joinHit e p c = j ∧
    ((update e p c).data i).map (fun y => y.2.graph) =
      (if i < c.n then some (if a i then (d i).graph else BusExpand.draw (split c.ws)) else none) ∧
    (update e p c).control.map BusExpand.State.graph =
      (if bypass c then none else some (if b then z.graph else BusExpand.draw (split (selWidths c)))) ∧
    (update e p c).join.map Prod.snd = some (if j then g else BusCreate.drawing (lanes c)) := by
  intro p
  have test (x : Bool) (args : BusExpand.Args) (h : (args.map Prod.fst).Nodup) :
      expandExact e.eh (BusExpand.save e.eh (!x) args) args = x := by
    rw [canonical_bridge _ _ _ rfl]
    cases x
    · exact BusExpand.library_miss _ _ _
    · exact BusExpand.saved_hit _ _ h
  have hd : dataHit e p c i = (decide (i < c.n) && a i) :=
    congrArg (decide (i < c.n) && ·) (test (a i) (dataArgs c.ws (v i)) (by simp [dataArgs]))
  have hz : controlHit e p c = (!bypass c && b) :=
    congrArg (!bypass c && ·) (test b (selArgs c) (by simp [selArgs,selectorArgs]))
  have hj : joinHit e p c = j := by
    apply Bool.eq_iff_iff.mpr
    change BusCreate.sameState e.ch (BusCreate.save e.ch (!j) (createArgs (lanes c)))
      (createArgs (lanes c)) = true ↔ _
    rw [(BusCreate.save_exact _ _ _ _).2]
    simp
  refine ⟨hd,hz,hj,?_,?_,?_⟩
  · by_cases hi : i < c.n <;> simp only [update,hd,hi,↓reduceIte] <;> cases a i <;> rfl
  · simp only [update,hz]; cases bypass c <;> cases b <;> rfl
  · simp only [update,hj]; cases j <;> rfl

end Casper.Fixed.BusMux
