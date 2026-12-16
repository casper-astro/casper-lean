import CasperLean.Fixed.BusScale.Graph

namespace Casper.Fixed.BusScale

structure Key where
  cell : Args
  supplied : Args
  deriving DecidableEq

def key (a : Args) : Key := ⟨defaults,a⟩
abbrev Hash := Key → Nat

structure Cache where
  version : Option Nat
  state : Option Nat
  snapshot : Option Key
  parameters : Key
  deriving DecidableEq

def hit (hash : Hash) (old : Cache) (a : Args) :=
  decide (old.version = some 3 ∧ old.state = some (hash (key a)) ∧ old.snapshot = some (key a))

def expire (old : Cache) : Cache := {old with state := none}

def save (hash : Hash) (lib : Bool) (a : Args) : Cache :=
  if lib then ⟨none,none,none,key a⟩
  else ⟨some 3,some (hash (key a)),some (key a),key a⟩

/-- UserData.parameters is represented by the ordered setfield log.
Duplicate supplied fields are read from the last assignment. -/
def parameter (old : Cache) (k : String) := old.parameters.supplied.reverse.lookup k

theorem last_write (hash : Hash) (lib : Bool) (a : Args) (k : String) (x : Value) :
    parameter (save hash lib (a ++ [(k,x)])) k = some x := by
  cases lib <;> simp [parameter,save,key]

theorem hit_iff (hash : Hash) (old : Cache) (a : Args) :
    hit hash old a = true ↔ old.version = some 3 ∧ old.state = some (hash (key a)) ∧
      old.snapshot = some ⟨[("drawing_revision",num 3),
        ("n_bits_in",vector .double false [.int 9,.int 9,.int 9,.int 9]),
        ("bin_pt_in",num 8),("type_in",num 1),("cmplx",.text "off"),
        ("scale_factor",num (-1)),("misc",.text "on")],a⟩ := by
  rw [hit,decide_eq_true_eq]
  rfl

theorem collision_miss (hash : Hash) (old : Cache) (a : Args)
    (changed : old.snapshot ≠ some (key a)) : hit hash old a = false := by
  simp [hit,changed]

theorem saved_hit (hash : Hash) (lib : Bool) (a b : Args) :
    (save hash lib a).parameters = key a ∧
    (hit hash (save hash lib a) b = true ↔ lib = false ∧ a = b) := by
  cases lib <;> simp [save,hit,key]
  grind

theorem typed_miss (hash : Hash) (pre post : Args) (k : String) (c d : BusExpand.Class)
    (r s u v : Nat) (xs ys : List BusExpand.Scalar)
    (diff : c ≠ d ∨ r ≠ u ∨ s ≠ v ∨ xs ≠ ys) :
    hit hash (save hash false (pre ++ (k,.array c r s xs)::post))
      (pre ++ (k,.array d u v ys)::post) = false := by
  apply collision_miss
  simp [save,key]
  grind

theorem expired (hash : Hash) (old : Cache) (a : Args) :
    (expire old).parameters = old.parameters ∧ hit hash (expire old) a = false := by
  simp [expire,hit]

/-- Expiration clears only the digest. A library save carries no hit markers. -/
theorem cache_writes (hash : Hash) (old : Cache) (a : Args) :
    expire old = ⟨old.version,none,old.snapshot,old.parameters⟩ ∧
    save hash true a = ⟨none,none,none,key a⟩ ∧
    save hash false a = ⟨some 3,some (hash (key a)),some (key a),key a⟩ :=
  ⟨rfl,rfl,rfl⟩

/-- Following direct-child search and link identification, missing and
replaced instances have no old drawing. Matching ones have their own state. -/
structure Prior where
  expand : Option (BusExpand.Value × BusExpand.State)
  create : Option (BusCreate.Cache × Casper.HW.Netlist Casper.Blocks.BC)

structure Context where
  hash : Hash
  eh : BusExpand.Hash
  ch : BusCreate.Hash
  lib : Bool
  emptyOK : String → Bool
  interrupted : Bool

def inherited (p : Prior) : BusExpand.Value :=
  (p.expand.map Prod.fst).getD (BusExpand.scalar 2)

def splitHit (e : Context) (p : Prior) (c : Config) :=
  match p.expand with
  | none => false
  | some (v,old) => BusExpand.sameExact e.eh old.cache (expandArgs (describe c) v)

def joinHit (e : Context) (p : Prior) (c : Config) :=
  match p.create with
  | none => false
  | some (old,_) => BusCreate.sameState e.ch old (createArgs c.lanes.length)

def update (e : Context) (p : Prior) (c : Config) : Prior :=
  let v := inherited p
  let args := expandArgs (describe c) v
  let n := c.lanes.length
  ⟨if splitHit e p c then p.expand else
    some (v,⟨BusExpand.save e.eh e.lib args,BusExpand.draw (splitConfig c),
      BusExpand.display (splitConfig c)⟩),
   if joinHit e p c then p.create else
    some (BusCreate.save e.ch e.lib (createArgs n),BusCreate.drawing n)⟩

theorem independent (e : Context) (p : Prior) (c : Config) :
    (update e p c).expand =
      (if splitHit e p c then p.expand else
        some (inherited p,⟨BusExpand.save e.eh e.lib (expandArgs (describe c) (inherited p)),
          BusExpand.draw (splitConfig c), BusExpand.display (splitConfig c)⟩)) ∧
    (update e p c).create =
      (if joinHit e p c then p.create else
        some (BusCreate.save e.ch e.lib (createArgs c.lanes.length),
          BusCreate.drawing c.lanes.length)) := ⟨rfl,rfl⟩

theorem child_keys (e : Context) (c : Config) (v : BusExpand.Value) (s : BusExpand.State)
    (k : BusCreate.Cache) (g : Casper.HW.Netlist Casper.Blocks.BC) :
    let p : Prior := ⟨some (v,s),some (k,g)⟩
    let args := expandArgs (describe c) v
    (splitHit e p c = true ↔
      s.cache.version = some 3 ∧ s.cache.hash = some (e.eh (BusExpand.key args)) ∧
      s.cache.snapshot = some ⟨BusExpand.defaults,args⟩ ∧
      s.cache.parameterCell = some BusExpand.defaults ∧
      s.cache.parameters.length = args.length ∧
      ∀ x ∈ args, BusExpand.findKey x.1 s.cache.parameters = some x.2) ∧
    (joinHit e p c = true ↔ k.version = some 3 ∧
      k.state = some (e.ch (BusCreate.key (createArgs c.lanes.length))) ∧
      k.snapshot = some ⟨[("inputNum",.integral .double 2)],createArgs c.lanes.length⟩) :=
  ⟨BusExpand.hit_iff _ _ _,BusCreate.cache_exact _ _ _⟩

theorem fresh_children (e : Context) (c : Config) :
    splitHit e ⟨none,none⟩ c = false ∧ joinHit e ⟨none,none⟩ c = false ∧
    inherited ⟨none,none⟩ = BusExpand.scalar 2 := ⟨rfl,rfl,rfl⟩

/-- Arbitrary divisions ignore outputNum for sizing, but a redrawn child
must still save its existing typed value in the actual parameter record. -/
theorem inherited_redraw (e : Context) (p : Prior) (c : Config)
    (v : BusExpand.Value) (s : BusExpand.State) (prior : p.expand = some (v,s))
    (miss : BusExpand.sameExact e.eh s.cache (expandArgs (describe c) v) = false) :
    inherited p = v ∧ ∃ next, (update e p c).expand = some (v,next) ∧
      next.cache = BusExpand.save e.eh e.lib (expandArgs (describe c) v) ∧
      BusExpand.findKey "outputNum" next.cache.parameters = some v := by
  have hv : inherited p = v := by simp [inherited,prior]
  have hm : splitHit e p c = false := by simp [splitHit,prior,miss]
  rw [(independent e p c).1,hm,hv]
  exact ⟨rfl,_,rfl,rfl,rfl⟩

/-- A missing creator is installed independently of an exact expander hit. -/
theorem expand_without_create (e : Context) (c : Config) (v : BusExpand.Value)
    (s : BusExpand.State)
    (matched : BusExpand.sameExact e.eh s.cache (expandArgs (describe c) v) = true) :
    let p : Prior := ⟨some (v,s),none⟩
    splitHit e p c = true ∧ joinHit e p c = false ∧
      (update e p c).expand = some (v,s) ∧
      (update e p c).create = some (BusCreate.save e.ch e.lib (createArgs c.lanes.length),
        BusCreate.drawing c.lanes.length) := by
  simp [update,splitHit,joinHit,matched]

/-- A matching creator keeps its actual graph while a missing expander
is installed with the library default outputNum. -/
theorem create_without_expand (e : Context) (c : Config) (k : BusCreate.Cache)
    (g : Casper.HW.Netlist Casper.Blocks.BC)
    (matched : BusCreate.sameState e.ch k (createArgs c.lanes.length) = true) :
    let p : Prior := ⟨none,some (k,g)⟩
    let v := BusExpand.scalar 2
    joinHit e p c = true ∧ splitHit e p c = false ∧
      (update e p c).create = some (k,g) ∧
      (update e p c).expand = some (v,⟨BusExpand.save e.eh e.lib (expandArgs (describe c) v),
        BusExpand.draw (splitConfig c),BusExpand.display (splitConfig c)⟩) := by
  simp [update,joinHit,splitHit,inherited,matched]

/-- The two lookups depend only on their own optional child, even on misses. -/
theorem child_decisions (e : Context) (p : Prior) (c : Config) :
    splitHit e p c = p.expand.any (fun (v,s) =>
      BusExpand.sameExact e.eh s.cache (expandArgs (describe c) v)) ∧
    joinHit e p c = p.create.any (fun (k,_) =>
      BusCreate.sameState e.ch k (createArgs c.lanes.length)) ∧
    inherited p = (p.expand.map Prod.fst).getD (BusExpand.scalar 2) := by
  rcases p with ⟨_ | ⟨v,s⟩,_ | ⟨k,g⟩⟩ <;> exact ⟨rfl,rfl,rfl⟩

end Casper.Fixed.BusScale
