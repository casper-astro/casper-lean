/- Evaluated name/value pairs. Keep the full typed key through validation,
including ignored duplicates and the initial empty defaults cell. -/
import CasperLean.Blocks.SyncGen

namespace Casper.Blocks.SyncGen.Frontend

inductive NumberClass
  | double | single | signed (width : Nat) | unsigned (width : Nat)
  deriving DecidableEq, Repr

inductive Atom
  | real (q : ℚ) | complex (re im : ℚ) | nan | infinity (negative : Bool)
  deriving DecidableEq, Repr

/-- Cell contents are ordered cons lists. The class, dimensions, nesting and
all entries survive even when the numeric projections below coincide. -/
inductive Value
  | numeric (cls : NumberClass) (shape : List Nat) (entries : List Atom)
  | logical (shape : List Nat) (entries : List Bool)
  | text (s : String)
  | cell (shape : List Nat) (contents : Value)
  | cons (head tail : Value)
  | nil
  deriving DecidableEq, Repr

abbrev Pairs := List (String × Value)

def key (xs : Pairs) : Pairs := ("defaults", .cell [0,0] .nil) :: xs

/-- Empty fallback list, so a miss represents the NaN sentinel. -/
def getVar (xs : Pairs) (name : String) := (key xs).lookup name

def First (xs : Pairs) (name : String) (v : Value) : Prop :=
  ∃ pre post, xs = pre ++ (name, v) :: post ∧ ∀ p ∈ pre, name ≠ p.1

theorem get_first (xs : Pairs) (name : String) (v : Value) (h : name ≠ "defaults") :
    getVar xs name = some v ↔ First xs name v := by
  simp [getVar, key, List.lookup, beq_eq_false_iff_ne.mpr h, List.lookup_eq_some_iff, First]

theorem get_absent (xs : Pairs) (name : String) (h : name ≠ "defaults") :
    getVar xs name = none ↔ ∀ p ∈ xs, name ≠ p.1 := by
  simp [getVar, key, List.lookup, beq_eq_false_iff_ne.mpr h, List.lookup_eq_none_iff]

theorem defaults_first (xs : Pairs) :
    getVar xs "defaults" = some (.cell [0,0] .nil) := rfl

theorem duplicate_first (pre mid post : Pairs) (k : String) (v w : Value)
    (h : k ≠ "defaults") (absent : ∀ p ∈ pre, k ≠ p.1) :
    getVar (pre ++ (k, v) :: mid ++ (k, w) :: post) k = some v :=
  (get_first _ _ _ h).mpr ⟨pre, mid ++ (k,w) :: post, by simp, absent⟩

def number (q : ℚ) : Value := .numeric .double [1,1] [.real q]

def scalar : Option Value → Option ℚ
  | some (.numeric _ dims [.real q]) => if dims.prod = 1 then some q else none
  | some (.logical dims [b]) => if dims.prod = 1 then some (if b then 1 else 0) else none
  | _ => none

theorem scalar_iff (v : Option Value) (q : ℚ) :
    scalar v = some q ↔
      (∃ c d, v = some (.numeric c d [.real q]) ∧ d.prod = 1) ∨
      (∃ d b, v = some (.logical d [b]) ∧ d.prod = 1 ∧ q = if b then 1 else 0) := by
  cases v with
  | none => simp [scalar]
  | some v =>
    cases v with
    | numeric c d a =>
      match a with
      | [] | _ :: _ :: _ => simp [scalar]
      | [x] => cases x <;> simp [scalar, and_comm]
    | logical d b =>
      match b with
      | [] | _ :: _ :: _ => simp [scalar]
      | [x] => cases x <;> simp [scalar, eq_comm]
    | _ => simp [scalar]

def isSingle : Option Value → Bool
  | some (.numeric .single _ _) => true
  | _ => false

theorem is_single_iff (v : Option Value) :
    isSingle v = true ↔ ∃ d a, v = some (.numeric .single d a) := by
  cases v with
  | none => simp [isSingle]
  | some v =>
    cases v with
    | numeric c _ _ => cases c <;> simp [isSingle]
    | _ => simp [isSingle]

def readOrder : Atom → Option Int
  | .real q => if q.den = 1 ∧ 0 < q then some q.num else none
  | _ => none

theorem order_iff (a : Atom) (x : Int) :
    readOrder a = some x ↔ a = .real x ∧ 0 < x := by
  cases a with
  | real q =>
    simp only [readOrder, Atom.real.injEq]
    split
    · rename_i h
      constructor
      · intro e
        have hx := Option.some.inj e
        have eq := (Rat.coe_int_num_of_den_eq_one h.1).symm.trans (congrArg Int.cast hx)
        exact ⟨eq, by exact_mod_cast (show (0 : ℚ) < x by rw [← eq]; exact h.2)⟩
      · rintro ⟨rfl, _⟩
        simp
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      rintro ⟨rfl, pos⟩
      simp [pos] at h
  | _ => simp [readOrder]

def orders : Option Value → Option (List Int)
  | some (.numeric _ _ xs) => xs.mapM readOrder
  | some (.logical _ xs) => if xs.all id then some (xs.map fun _ => 1) else none
  | _ => none

theorem orders_map_iff (xs : List Atom) (r : List Int) :
    xs.mapM readOrder = some r ↔
      xs = r.map (fun x => Atom.real x) ∧ ∀ x ∈ r, 0 < x := by
  induction xs generalizing r with
  | nil => cases r <;> simp
  | cons x xs ih =>
    cases r <;> simp [List.mapM_cons, Option.bind_eq_some_iff, ih, order_iff, and_assoc,
      and_left_comm, and_comm]

theorem orders_iff (v : Option Value) (r : List Int) :
    orders v = some r ↔
      ((∃ c d, v = some (.numeric c d (r.map fun x => Atom.real x))) ∧ ∀ x ∈ r, 0 < x) ∨
      (∃ d bs, v = some (.logical d bs) ∧ (∀ b ∈ bs, b = true) ∧
        bs.map (fun _ => (1 : Int)) = r) := by
  cases v with
  | none => simp [orders]
  | some v =>
    cases v with
    | numeric _ _ _ => simp [orders, orders_map_iff]
    | logical d bs => simp [orders, List.all_eq_true, ite_eq_iff]
    | _ => simp [orders]

/-- Fields of UserData that participate in same_state, including missing fields. -/
structure Cache where
  version : Option Nat
  state : Option Nat
  snapshot : Option Pairs
  deriving DecidableEq, Repr

abbrev Hash := Pairs → Nat

def sameState (hash : Hash) (saved : Cache) (args : Pairs) : Bool :=
  decide (saved.version = some 3) && decide (saved.state = some (hash args)) &&
    decide (saved.snapshot = some args)

theorem same_state_iff (hash : Hash) (s : Cache) (args : Pairs) :
    sameState hash s args = true ↔
    s = ⟨some 3, some (hash args), some args⟩ := by
  cases s
  simp [sameState, Cache.mk.injEq, and_assoc]

theorem collision_miss (hash : Hash) (s : Cache) (args : Pairs)
    (different : s.snapshot ≠ some args) : sameState hash s args = false := by
  simp [sameState, different]

/-- Ordinary (non-separate-key) call. Library blocks still back-populate.
The parameter view records the last setfield, unlike get_var. -/
structure Saved where
  cache : Cache
  parameters : String → Option Value
  persistent : Bool

def saveState (hash : Hash) (library : Bool) (args : Pairs) : Saved :=
  ⟨if library then ⟨none, none, none⟩ else ⟨some 3, some (hash args), some args⟩,
   fun k => args.reverse.lookup k, true⟩

theorem save_roundtrip (hash : Hash) (lib : Bool) (xs ys : Pairs) :
    sameState hash (saveState hash lib (key xs)).cache (key ys) = true ↔
      lib = false ∧ xs = ys := by
  rw [same_state_iff]
  cases lib <;> simp [saveState, key, Cache.mk.injEq]
  exact fun e => by subst ys; rfl

theorem save_last (hash : Hash) (lib : Bool) (args : Pairs) (k : String) (v : Value) :
    (saveState hash lib args).parameters k = some v ↔
      ∃ pre post, args = pre ++ (k, v) :: post ∧ ∀ p ∈ post, k ≠ p.1 := by
  simp only [saveState, List.lookup_eq_some_iff, bne_iff_ne]
  constructor
  · rintro ⟨a,b,e,h⟩
    exact ⟨b.reverse, a.reverse, by simpa using congrArg List.reverse e, by simpa using h⟩
  · rintro ⟨a,b,e,h⟩
    exact ⟨b.reverse, a.reverse, by simp [e], by simpa using h⟩

end Casper.Blocks.SyncGen.Frontend
