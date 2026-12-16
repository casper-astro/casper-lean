import CasperLean.Blocks.PolynomialConfig

/-!
The SID 96 callback passes evaluated name/value pairs. Constructor tags
encode the parameter names and preserve numeric class. Empty, nonscalar,
complex and nonfinite degree values are rejected before consulting UserData.
The hash function is arbitrary, including constant functions.
-/

namespace Casper.Polynomial

inductive DegreeValue where
  | integer (value : Int)
  | fractional
  | nonfinite
  | complex
  | nonscalar
  | nonnumeric
  deriving DecidableEq

def validateDegree : DegreeValue → Option Nat
  | .integer (.ofNat n) => some n
  | _ => none

theorem degree_validation (v : DegreeValue) (n : Nat) :
    validateDegree v = some n ↔ v = .integer (n : Int) := by
  cases v with
  | integer i => cases i <;> simp [validateDegree] <;> omega
  | _ => simp [validateDegree]

theorem degree_rejection (v : DegreeValue) :
    validateDegree v = none ↔ ∀ n : Nat, v ≠ .integer (n : Int) := by
  cases v with
  | integer i => cases i <;> simp [validateDegree] <;> exact ⟨_, rfl⟩
  | _ => simp [validateDegree]

inductive Argument where
  | count (cls : String) (value : Int)
  | degree (cls : String) (value : DegreeValue)
  | multLatency (cls : String) (value : Int)
  | bitsOut (cls : String) (value : Int)
  | binPtOut (cls : String) (value : Int)
  | convLatency (cls : String) (value : Int)
  | quantization (value : Quantization)
  | overflow (value : Overflow)
  | bitsIn (cls : String) (value : Int)
  | binPtIn (cls : String) (value : Int)
  deriving DecidableEq

def maskArgs (p : Params) : List Argument :=
  [.count "double" p.nPolys, .degree "double" (.integer p.degree),
   .multLatency "double" p.multLatency, .bitsOut "double" p.bitsOut,
   .binPtOut "double" p.binPtOut, .convLatency "double" p.convLatency,
   .quantization p.quantization, .overflow p.overflow,
   .bitsIn "double" p.bitsIn, .binPtIn "double" p.binPtIn]

/-- get_var matches names only, taking the first occurrence. -/
def readDegree : List Argument → DegreeValue
  | [] => .integer fallbackDefaults.degree
  | .degree _ d :: _ => d
  | _ :: rest => readDegree rest

def setField (a : Argument) (p : Params) : Params :=
  match a with
  | .count _ n => { p with nPolys := n }
  | .degree _ _ => p
  | .multLatency _ l => { p with multLatency := l }
  | .bitsOut _ w => { p with bitsOut := w }
  | .binPtOut _ b => { p with binPtOut := b }
  | .convLatency _ l => { p with convLatency := l }
  | .quantization q => { p with quantization := q }
  | .overflow o => { p with overflow := o }
  | .bitsIn _ w => { p with bitsIn := w }
  | .binPtIn _ b => { p with binPtIn := b }

def readParams (args : List Argument) (n : Nat) : Params :=
  args.foldr setField { fallbackDefaults with degree := n }

theorem first_degree (prefixArgs : List Argument) (cls : String) (v : DegreeValue)
    (rest : List Argument) (h : ∀ c d, Argument.degree c d ∉ prefixArgs) :
    readDegree (prefixArgs ++ (.degree cls v :: rest)) = v := by
  induction prefixArgs with
  | nil => rfl
  | cons a tail ih =>
    have ht : ∀ c d, Argument.degree c d ∉ tail := fun c d hm =>
      h c d (List.mem_cons_of_mem _ hm)
    cases a with
    | degree c d => exact False.elim (h c d (by simp))
    | _ => exact ih ht

theorem get_var_first (p : Params) (tail : List Argument) (n : Nat) :
    readDegree (maskArgs p ++ tail) = .integer p.degree ∧
    readParams (maskArgs p ++ tail) n = { p with degree := n } := by
  have hd (xs : List Argument) : (readParams xs n).degree = n := by
    induction xs with
    | nil => rfl
    | cons a xs ih => cases a <;> exact ih
  constructor
  · rfl
  · simp only [readParams, maskArgs, List.cons_append, List.nil_append, List.foldr_cons, setField]
    unfold readParams at hd
    rw [hd]

theorem stored_and_fallback :
    maskArgs maskDefaults =
      [.count "double" 0, .degree "double" (.integer 0), .multLatency "double" 2,
       .bitsOut "double" 18, .binPtOut "double" 17, .convLatency "double" 2,
       .quantization .truncate, .overflow .wrap, .bitsIn "double" 8, .binPtIn "double" 0] ∧
    readDegree [] = .integer 3 ∧
    readParams [] 3 = ⟨1, 3, 2, 2, 8, 0, 18, 17, .truncate, .wrap⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-- Typed ordered pairs. The string key names are part of both the hash and snapshot. -/
inductive Pair where
  | defaults (name : String) (values : List Argument)
  | revision (name : String) (number : Nat)
  | supplied (arg : Argument)
  deriving DecidableEq

abbrev Key := List Pair

def stateArgs (args : List Argument) : Key :=
  .defaults "defaults" (maskArgs fallbackDefaults) ::
    .revision "polynomial_init_revision" 1 :: args.map Pair.supplied

theorem drawing_key (args : List Argument) :
    stateArgs args =
      .defaults "defaults" [.count "double" 1, .degree "double" (.integer 3),
        .multLatency "double" 2, .bitsOut "double" 18, .binPtOut "double" 17,
        .convLatency "double" 2, .quantization .truncate, .overflow .wrap,
        .bitsIn "double" 8, .binPtIn "double" 0] ::
      .revision "polynomial_init_revision" 1 :: args.map Pair.supplied := rfl

theorem key_identity (xs ys : List Argument) : stateArgs xs = stateArgs ys ↔ xs = ys := by
  simp only [stateArgs, List.cons.injEq, true_and]
  constructor
  · intro h
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq, Pair.supplied.injEq] at h
        rw [h.1, ih ys h.2]
  · intro h
    rw [h]

/-- A present parameters field stores the ordered setfield writes (last wins).
None represents a missing field. The library save omits the success marker. -/
structure Cache where
  version : Option Nat
  marker : Option Nat
  snapshot : Option Key
  parameters : Option Key
  persistent : Bool

def sameState (old : Cache) (hash : Key → Nat) (key : Key) : Bool :=
  old.version == some 3 && old.marker == some (hash key) && old.snapshot == some key

theorem same_state_iff (old : Cache) (hash : Key → Nat) (key : Key) :
    sameState old hash key = true ↔
    old.version = some 3 ∧ old.marker = some (hash key) ∧ old.snapshot = some key := by
  simp [sameState, and_assoc]

def invalidate (old : Cache) : Cache :=
  if old.parameters.isSome && old.marker.isSome then { old with marker := none } else old

theorem invalidate_contract (old : Cache) :
    invalidate old = if old.parameters = none then old else { old with marker := none } := by
  cases old with
  | mk v m s p b => cases p <;> cases m <;> rfl

def saveState (library : Bool) (hash : Key → Nat) (key : Key) : Cache :=
  if library then ⟨none, none, none, some key, true⟩
  else ⟨some 3, some (hash key), some key, some key, true⟩

theorem saved_hit_iff (library : Bool) (hash : Key → Nat) (xs ys : List Argument) :
    sameState (saveState library hash (stateArgs xs)) hash (stateArgs ys) = true ↔
      library = false ∧ xs = ys := by
  rw [same_state_iff]
  cases library
  · simp only [saveState, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, true_and, key_identity]
    exact ⟨And.right, fun h => ⟨by rw [h], h⟩⟩
  · simp [saveState]

theorem pre_revision_miss (old : Cache) (hash : Key → Nat) (args : List Argument)
    (h : old.snapshot = some (.defaults "defaults" (maskArgs fallbackDefaults) ::
      args.map Pair.supplied)) : sameState old hash (stateArgs args) = false := by
  cases args <;> simp [sameState, h, stateArgs]

inductive Outcome where
  | maskError
  | degreeError
  | stateError
  | reused
  | mungeError
  | redrawError
  | saved (drawing : Resolved)

/-- Abstract failures at calls that depend on the host environment. A failure
after invalidation includes a broken child, wiring or cleanup operation. -/
structure Environment where
  maskType : String := "polynomial"
  stateError : Bool := false
  mungeError : Bool := false
  redrawError : Bool := false
  library : Bool := false

def initializeBlock (env : Environment) (old : Cache) (hash : Key → Nat)
    (args : List Argument) : Outcome × Cache :=
  if env.maskType ≠ "polynomial" then (.maskError, old)
  else match validateDegree (readDegree args) with
    | none => (.degreeError, old)
    | some n =>
      let key := stateArgs args
      if env.stateError then (.stateError, old)
      else if sameState old hash key then (.reused, old)
      else if env.mungeError then (.mungeError, old)
      else
        let expired := invalidate old
        if env.redrawError then (.redrawError, expired)
        else match resolve (readParams args n) with
          | .error _ => (.redrawError, expired)
          | .ok r => (.saved r, saveState env.library hash key)

theorem mask_error_first (env : Environment) (old : Cache) (hash : Key → Nat)
    (args : List Argument) (h : env.maskType ≠ "polynomial") :
    initializeBlock env old hash args = (.maskError, old) := by simp [initializeBlock, h]

theorem invalid_degree_unchanged (env : Environment) (old : Cache) (hash : Key → Nat)
    (args : List Argument) (hm : env.maskType = "polynomial")
    (h : ∀ n : Nat, readDegree args ≠ .integer (n : Int)) :
    initializeBlock env old hash args = (.degreeError, old) := by
  simp [initializeBlock, hm, (degree_rejection _).mpr h]

theorem negative_before_cache (env : Environment) (old : Cache) (hash : Key → Nat)
    (p : Params) (hm : env.maskType = "polynomial") (hd : p.degree < 0) :
    initializeBlock env old hash (maskArgs p) = (.degreeError, old) := by
  apply invalid_degree_unchanged _ _ _ _ hm
  intro n
  change DegreeValue.integer p.degree ≠ _
  simp only [ne_eq, DegreeValue.integer.injEq]
  omega

theorem init_reuse_iff (env : Environment) (old : Cache) (hash : Key → Nat)
    (args : List Argument) :
    (initializeBlock env old hash args).1 = .reused ↔
      env.maskType = "polynomial" ∧ (∃ n : Nat, readDegree args = .integer n) ∧
      env.stateError = false ∧ old.version = some 3 ∧
      old.marker = some (hash (stateArgs args)) ∧ old.snapshot = some (stateArgs args) := by
  have hv : (∃ n : Nat, readDegree args = .integer n) ↔
      validateDegree (readDegree args) ≠ none := by
    simp only [← degree_validation]
    cases validateDegree (readDegree args) <;> simp
  rw [hv, ← same_state_iff]
  unfold initializeBlock
  cases hd : validateDegree (readDegree args) with
  | none => split <;> simp
  | some n =>
    cases he : env.stateError <;> cases hs : sameState old hash (stateArgs args) <;>
      by_cases hm : env.maskType = "polynomial" <;> simp [hm, hs] <;>
      repeat' first | split | simp

theorem cache_preserved (env : Environment) (old : Cache) (hash : Key → Nat)
    (args : List Argument) (n : Nat) (hm : env.maskType = "polynomial")
    (hd : readDegree args = .integer n) (hs : env.stateError = false)
    (hit : sameState old hash (stateArgs args) = true) :
    initializeBlock env old hash args = (.reused, old) := by
  simp [initializeBlock, hm, (degree_validation _ _).mpr hd, hs, hit]

/-- Ordered miss outcomes. The RHS states the actual cache fields independently
of invalidate and saveState. Failed draws never write a new success marker. -/
theorem init_lifecycle (env : Environment) (old : Cache) (hash : Key → Nat)
    (args : List Argument) (n : Nat) (hm : env.maskType = "polynomial")
    (hd : readDegree args = .integer n) (miss : sameState old hash (stateArgs args) = false) :
    initializeBlock env old hash args =
      if env.stateError then (.stateError, old)
      else if env.mungeError then (.mungeError, old)
      else
        let failed := (Outcome.redrawError,
          if old.parameters = none then old else { old with marker := none })
        if env.redrawError then failed
        else match resolve (readParams args n) with
          | .error _ => failed
          | .ok r => (.saved r, if env.library then
              ⟨none, none, none, some (stateArgs args), true⟩
            else ⟨some 3, some (hash (stateArgs args)), some (stateArgs args),
              some (stateArgs args), true⟩) := by
  simp only [initializeBlock, hm, ne_eq, not_true_eq_false, ↓reduceIte,
    (degree_validation _ _).mpr hd, miss, Bool.false_eq_true, invalidate_contract, saveState]

theorem state_error_before_hit (env : Environment) (old : Cache) (hash : Key → Nat)
    (args : List Argument) (n : Nat) (hm : env.maskType = "polynomial")
    (hd : readDegree args = .integer n) (hs : env.stateError = true) :
    initializeBlock env old hash args = (.stateError, old) := by
  simp [initializeBlock, hm, (degree_validation _ _).mpr hd, hs]

theorem redraw_mask (old : Cache) (hash : Key → Nat) (p : Params) (lib : Bool)
    (hd : 0 ≤ p.degree) (miss : sameState old hash (stateArgs (maskArgs p)) = false)
    (r : Resolved) (hr : resolve p = .ok r) :
    initializeBlock { library := lib } old hash (maskArgs p) =
      (.saved r, saveState lib hash (stateArgs (maskArgs p))) := by
  have he := get_var_first p [] p.degree.toNat
  simp only [List.append_nil, Int.toNat_of_nonneg hd] at he
  have h : validateDegree (readDegree (maskArgs p)) = some p.degree.toNat :=
    (degree_validation _ _).mpr (by rw [Int.toNat_of_nonneg hd, he.1])
  simp [initializeBlock, h, miss, he.2, hr]

/-- Decisions of reuse_block after direct-child filtering and handle
deduplication. Source identity is the helper's normalized comparison. -/
inductive ChildAction where
  | create
  | setParameters (handle : Nat)
  | replace (handle : Nat)
  | ambiguous
  deriving DecidableEq

def reuseChild (directHandles : List Nat) (sameSource : Nat → Bool) (forced : Bool) : ChildAction :=
  match directHandles.eraseDups with
  | [] => .create
  | [h] => if sameSource h || forced then .setParameters h else .replace h
  | _ => .ambiguous

theorem child_contract (handles : List Nat) (sameSource : Nat → Bool) (forced : Bool) :
    reuseChild handles sameSource forced =
      match handles.eraseDups with
      | [] => .create
      | [h] => if sameSource h then .setParameters h
        else if forced then .setParameters h else .replace h
      | _ :: _ :: _ => .ambiguous := by
  unfold reuseChild
  cases handles.eraseDups with
  | nil => rfl
  | cons h tail => cases tail <;> simp <;> cases sameSource h <;> cases forced <;> rfl

end Casper.Polynomial
