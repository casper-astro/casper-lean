import CasperLean.Fixed.BusExpand.Display

namespace Casper.Fixed.BusExpand

/-- The leading 'defaults' argument is a cell. The snapshot keeps its ordered
contents as well as every name and typed value, even for inactive fields. -/
structure Key where
  cell : Args
  args : Args
  deriving DecidableEq

def key (a : Args) : Key := ⟨defaults,a⟩

def storeFields : Args → Args
  | [] => []
  | (name,v)::tail =>
    if name ∈ tail.map Prod.fst then storeFields tail else (name,v)::storeFields tail

theorem store_unique (a : Args) (h : (a.map Prod.fst).Nodup) : storeFields a = a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp [storeFields, h.1, ih h.2]

theorem find_member (a : Args) (h : (a.map Prod.fst).Nodup) (p : String × Value) (hp : p ∈ a) :
    findKey p.1 a = some p.2 := by
  induction a with
  | nil => contradiction
  | cons q a ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hp with rfl|hm
    · simp [findKey]
    have hn : p.1 ≠ q.1 := by
      intro e
      exact h.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hm)
    simp [findKey, hn, ih h.2 hm]

structure Cache where
  version : Option Nat
  hash : Option Nat
  snapshot : Option Key
  parameterCell : Option Args
  parameters : Args
  deriving DecidableEq

abbrev Hash := Key → Nat

def save (hash : Hash) (library : Bool) (a : Args) : Cache :=
  let k := key a
  ⟨if library then none else some 3, if library then none else some (hash k),
    if library then none else some k, some k.cell, storeFields a⟩

def invalidate (old : Cache) : Cache := {old with hash := none}

def sameState (hash : Hash) (old : Cache) (k : Key) : Bool :=
  decide (old.version = some 3 ∧ old.hash = some (hash k) ∧ old.snapshot = some k)

def sameExact (hash : Hash) (old : Cache) (a : Args) : Bool :=
  sameState hash old (key a) &&
    decide (old.parameterCell = some defaults ∧ old.parameters.length = a.length) &&
    a.all (fun p => decide (findKey p.1 old.parameters = some p.2))

theorem hit_iff (hash : Hash) (old : Cache) (a : Args) :
    sameExact hash old a = true ↔
      old.version = some 3 ∧ old.hash = some (hash (key a)) ∧ old.snapshot = some ⟨defaults,a⟩ ∧
      old.parameterCell = some defaults ∧ old.parameters.length = a.length ∧
      ∀ p ∈ a, findKey p.1 old.parameters = some p.2 := by
  simp only [sameExact, sameState, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  simp only [key, and_assoc]

theorem saved_hit (hash : Hash) (a : Args) (h : (a.map Prod.fst).Nodup) :
    sameExact hash (save hash false a) a = true := by
  rw [hit_iff]
  simp only [save, Bool.false_eq_true, ↓reduceIte, store_unique a h]
  refine ⟨by trivial,by trivial,by trivial,by trivial,by trivial,find_member a h⟩

theorem library_miss (hash : Hash) (a b : Args) :
    sameExact hash (save hash true a) b = false := by
  simp [sameExact, sameState, save]

/-- No property of hashcell is required. This includes constant hashes. -/
theorem collision_miss (hash : Hash) (old : Cache) (a : Args)
    (changed : old.snapshot ≠ some (key a)) : sameExact hash old a = false := by
  simp [sameExact, sameState, changed]

theorem typed_change (hash : Hash) (pre post : Args) (name : String) (c d : Class)
    (u v : Shape) (xs ys : List Scalar) (h : c ≠ d ∨ u ≠ v ∨ xs ≠ ys) :
    sameExact hash (save hash false (pre ++ (name,.array c u xs)::post))
      (pre ++ (name,.array d v ys)::post) = false := by
  apply collision_miss
  simp [save, key]
  grind

theorem damaged_parameters_miss (hash : Hash) (old : Cache) (a : Args)
    (p : String × Value) (hp : p ∈ a) (h : findKey p.1 old.parameters ≠ some p.2) :
    sameExact hash old a = false := by
  cases he : sameExact hash old a
  · rfl
  exact False.elim (h (((hit_iff _ _ _).mp he).2.2.2.2.2 p hp))

theorem invalidated_miss (hash : Hash) (old : Cache) (a : Args) :
    sameExact hash (invalidate old) a = false ∧
    (invalidate old).parameters = old.parameters := by
  simp [sameExact, sameState, invalidate]

/-- The real saved parameters support the indirect long-expression branch. -/
theorem saved_column (size : Expr → Nat) (hash : Hash) (lib : Bool) (a : Args)
    (h : (a.map Prod.fst).Nodup) (k : String) (c : Class) (xs : List Scalar)
    (hp : (k,.array c .column xs) ∈ a) :
    (backpopulate size a k).bind (evalExpr (save hash lib a).parameters) =
      some (.array c .column xs) := by
  have hfind : findKey k a = some (.array c .column xs) := find_member _ h _ hp
  apply backpopulate_exact
  · simp [getVar, hfind]
  · simpa [save, store_unique _ h] using hfind

inductive Action where
  | create | update | replace
  deriving DecidableEq

/-- Reference identity after link resolution. The two To Workspace references
are identified at the primitive boundary because their settings agree. -/
inductive Reference where
  | inport | slice | cast | gateway | workspace | outport
  deriving DecidableEq

def reference : Node → Reference
  | .input .. => .inport
  | .slice .. => .slice
  | .cast .. => .cast
  | .gateway .. => .gateway
  | .sink .. => .workspace
  | .output .. => .outport

abbrev Children := String → Option Reference

def childAction (child : Children) (n : Node) : Action :=
  match child n.name with
  | none => .create
  | some ref => if ref = reference n then .update else .replace

structure State where
  cache : Cache
  graph : Graph
  annotation : String

structure Environment where
  hash : Hash
  isvarname : String → Bool
  maskOK : Bool
  emptyOK : Bool
  library : Bool
  children : Children
  interrupted : Option Graph

inductive Outcome where
  | rejected | reused | failed | rebuilt
  deriving DecidableEq

structure Result where
  outcome : Outcome
  state : State
  actions : List (Node × Action)
  beforeWiring : Option Cache

def validated (e : Environment) (a : Args) : Option Config :=
  if e.maskOK then (resolve e.isvarname a).filter (fun _ => e.emptyOK) else none

def prepare (e : Environment) (a : Args) (old : State) : Result :=
  match validated e a with
  | none => ⟨.rejected,old,[],none⟩
  | some c =>
    if sameExact e.hash old.cache a then ⟨.reused,old,[],none⟩
    else
      let expired := invalidate old.cache
      match e.interrupted with
      | some partialGraph => ⟨.failed,⟨expired,partialGraph,old.annotation⟩,[],some expired⟩
      | none =>
        let g := draw c
        ⟨.rebuilt,⟨save e.hash e.library a,g,display c⟩,
          g.nodes.map (fun n => (n,childAction e.children n)),some expired⟩

theorem validation_first (e : Environment) (a : Args) (old : State)
    (h : ¬e.maskOK = true ∨ resolve e.isvarname a = none ∨ ¬e.emptyOK = true) :
    prepare e a old = ⟨.rejected,old,[],none⟩ := by
  have hn : validated e a = none := by
    rcases h with h|h|h <;> simp [validated, h]
  rw [prepare, hn]

theorem matching_retains (e : Environment) (a : Args) (old : State) (c : Config)
    (h : validated e a = some c) (hit : sameExact e.hash old.cache a = true) :
    prepare e a old = ⟨.reused, old, [], none⟩ := by
  simp [prepare, h, hit]

theorem redraw (e : Environment) (a : Args) (old : State) (c : Config)
    (h : validated e a = some c) (miss : sameExact e.hash old.cache a = false)
    (ok : e.interrupted = none) :
    prepare e a old =
      ⟨.rebuilt,⟨save e.hash e.library a,draw c,display c⟩,
        (draw c).nodes.map (fun n => (n,childAction e.children n)),some (invalidate old.cache)⟩ := by
  simp [prepare, h, miss, ok]

theorem collision_redraw (e : Environment) (a : Args) (old : State) (c : Config)
    (h : validated e a = some c) (changed : old.cache.snapshot ≠ some (key a))
    (ok : e.interrupted = none) :
    (prepare e a old).outcome = .rebuilt ∧ (prepare e a old).state.graph = draw c := by
  rw [redraw e a old c h (collision_miss _ _ _ changed) ok]
  exact ⟨rfl,rfl⟩

theorem failed_redraw (e : Environment) (a : Args) (old : State) (c : Config) (g : Graph)
    (h : validated e a = some c) (miss : sameExact e.hash old.cache a = false)
    (failure : e.interrupted = some g) :
    (prepare e a old).outcome = .failed ∧
    (prepare e a old).state.graph = g ∧
    (prepare e a old).state.cache.parameters = old.cache.parameters ∧
    ∀ b, sameExact e.hash (prepare e a old).state.cache b = false := by
  simp [prepare, h, miss, failure, fun b => (invalidated_miss e.hash old.cache b).1]
  rfl

theorem independent_children (e : Environment) (a : Args) (old : State) (c : Config)
    (h : validated e a = some c) (miss : sameExact e.hash old.cache a = false)
    (ok : e.interrupted = none) (n : Node) (hn : n ∈ (draw c).nodes) :
    (n, match e.children n.name with
        | none => Action.create
        | some r => if r = reference n then .update else .replace) ∈ (prepare e a old).actions := by
  rw [redraw _ _ _ _ h miss ok]
  exact List.mem_map.mpr ⟨n,hn,rfl⟩

end Casper.Fixed.BusExpand
