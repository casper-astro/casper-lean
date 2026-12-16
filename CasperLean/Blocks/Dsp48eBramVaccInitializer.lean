import CasperLean.Blocks.Dsp48eBramVaccConfiguration

/-! Parent callback on evaluated name/value pairs. The key keeps the outer
cell shape, the nested defaults cell and the numeric class of each value.
A trace records editor writes in order. Failed guards stop the trace. -/
namespace Casper.Dsp48eBramVacc

inductive Scalar where
  | number (className : String) (value : Int)
  | text (value : String)
  | empty (className : String)
  deriving DecidableEq

abbrev Arguments := List (String × Scalar)

def popupText : Arithmetic → String
  | .signed => "Signed  (2's comp)"
  | .unsigned => "Unsigned"

def callbackArgs (r : RawConfig) : Arguments :=
  [("vec_len", .number "double" r.vecLen), ("arith_type", .text (popupText r.arithmetic)),
   ("bin_pt_in", .number "double" r.binaryPoint), ("n_bits_out", .number "double" r.outputWidth)]

/-- One row of name/value pairs, including the leading defaults cell.
Dimensions are stored separately so a differently shaped snapshot misses. -/
structure DrawingKey where
  rows : Nat
  columns : Nat
  defaultsName : String
  defaultRows : Nat
  defaultColumns : Nat
  defaults : Arguments
  supplied : Arguments
  deriving DecidableEq

def drawingKey (args : Arguments) : DrawingKey :=
  ⟨1, 2 + 2 * args.length, "defaults", 1, 8, callbackArgs initializerDefault, args⟩

theorem callback_exact (r : RawConfig) :
    libraryDefault = ⟨8, .signed, 0, 32⟩ ∧ initializerDefault = ⟨8, .unsigned, 0, 32⟩ ∧
    drawingKey (callbackArgs r) =
      ⟨1, 10, "defaults", 1, 8,
       [("vec_len", .number "double" 8), ("arith_type", .text "Unsigned"),
        ("bin_pt_in", .number "double" 0), ("n_bits_out", .number "double" 32)],
       [("vec_len", .number "double" r.vecLen),
        ("arith_type", .text (if r.arithmetic = .signed then "Signed  (2's comp)" else "Unsigned")),
        ("bin_pt_in", .number "double" r.binaryPoint),
        ("n_bits_out", .number "double" r.outputWidth)]⟩ := by
  cases r with | mk l a b w => cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- get_var compares names only. Absence in both rows represents the NaN fallback. -/
def lookupArg (args : Arguments) (name : String) : Option Scalar :=
  match args.lookup name with
  | some v => some v
  | none => (drawingKey args).defaults.lookup name

theorem first_matching_key (name : String) (before after : Arguments) (v : Scalar)
    (h : ∀ pair ∈ before, pair.1 ≠ name) :
    lookupArg (before ++ (name, v) :: after) name = some v := by
  induction before with
  | nil => simp [lookupArg]
  | cons a rest ih =>
    have hn := h a (by simp)
    have hr := ih (fun p hp => h p (by simp [hp]))
    have he : (name == a.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm hn)
    simpa [lookupArg, List.lookup, he, drawingKey] using hr

theorem fallback_exact (args : Arguments) (name : String) (h : args.lookup name = none) :
    lookupArg args name =
      ([("vec_len", Scalar.number "double" 8), ("arith_type", .text "Unsigned"),
        ("bin_pt_in", .number "double" 0), ("n_bits_out", .number "double" 32)] :
        Arguments).lookup name := by
  rw [lookupArg, h]
  rfl

def Scalar.integer : Scalar → Option Int
  | .number _ n => some n
  | _ => none

def Scalar.arith : Scalar → Option Arithmetic
  | .text "Unsigned" => some .unsigned
  | .text "Signed  (2's comp)" => some .signed
  | _ => none

def resolveArgs (args : Arguments) : Option RawConfig := do
  let l ← (← lookupArg args "vec_len").integer
  let a ← (← lookupArg args "arith_type").arith
  let b ← (← lookupArg args "bin_pt_in").integer
  let n ← (← lookupArg args "n_bits_out").integer
  return ⟨l, a, b, n⟩

theorem resolve_callback (r : RawConfig) :
    resolveArgs (callbackArgs r) = some r ∧ resolveArgs [] = some ⟨8, .unsigned, 0, 32⟩ := by
  cases r with | mk l a b w => cases a <;> exact ⟨rfl, rfl⟩

/-- Each evaluated integer may have its own numeric class. Class tags are
retained in the drawing key but have no effect on argument resolution. -/
theorem resolve_typed_numeric (r : RawConfig) (lc bc wc : String) :
    resolveArgs [("vec_len", .number lc r.vecLen), ("arith_type", .text (popupText r.arithmetic)),
      ("bin_pt_in", .number bc r.binaryPoint), ("n_bits_out", .number wc r.outputWidth)] =
      some r := by
  cases r with | mk l a b w => cases a <;> rfl

theorem resolve_typed_length (cls : String) (n : Int) :
    resolveArgs [("vec_len", .number cls n)] = some ⟨n, .unsigned, 0, 32⟩ := rfl

structure Cache where
  version : Option Nat
  state : Option Nat
  snapshot : Option DrawingKey
  deriving DecidableEq

/-- None for unreadable UserData or an exception inside the cache try block.
Hash is arbitrary, including the constant function. -/
def cacheHit (hash : DrawingKey → Nat) (old : Option Cache) (k : DrawingKey) : Bool :=
  match old with
  | none => false
  | some data => decide (data.version = some 3) && decide (data.state = some (hash k)) &&
      decide (data.snapshot = some k)

theorem cache_hit_iff (hash : DrawingKey → Nat) (old : Option Cache) (k : DrawingKey) :
    cacheHit hash old k = true ↔ old = some ⟨some 3, some (hash k), some k⟩ := by
  cases old with
  | none => simp [cacheHit]
  | some data => cases data; simp [cacheHit, and_assoc]

theorem collision_misses (hash : DrawingKey → Nat) (a b : DrawingKey) (h : a ≠ b) :
    cacheHit hash (some ⟨some 3, some (hash b), some a⟩) b = false := by
  simp [cacheHit, h]

def savedCache (hash : DrawingKey → Nat) (library : Bool) (key : DrawingKey) : Cache :=
  if library then ⟨none, none, none⟩ else ⟨some 3, some (hash key), some key⟩

/-- save_state's setfield loop overwrites earlier duplicate names, unlike get_var. -/
inductive Parameter where
  | cell (values : Arguments)
  | scalar (value : Scalar)
  deriving DecidableEq

def parameterAt (key : DrawingKey) (name : String) : Option Parameter :=
  match key.supplied.reverse.lookup name with
  | some v => some (.scalar v)
  | none => if name = key.defaultsName then some (.cell key.defaults) else none

theorem saved_parameters (args : Arguments) (name : String) :
    parameterAt (drawingKey args) name =
      match args.reverse.lookup name with
      | some v => some (.scalar v)
      | none => if name = "defaults" then some (.cell (callbackArgs initializerDefault)) else none :=
  rfl

theorem save_reuse (hash : DrawingKey → Nat) (k : DrawingKey) :
    savedCache hash true k = ⟨none, none, none⟩ ∧
    cacheHit hash (some (savedCache hash true k)) k = false ∧
    savedCache hash false k = ⟨some 3, some (hash k), some k⟩ ∧
    cacheHit hash (some (savedCache hash false k)) k = true := by
  simp [savedCache, cacheHit]

/-- Empty evaluated parameters are checked before entering the cache try.
The environment supplies the result of slResolve on evaluated edit strings. -/
inductive Resolution where
  | empty | nonempty | failed
  deriving DecidableEq

structure MaskField where
  evaluated : Bool
  raw : String
  edit : Bool
  resolution : Resolution

inductive Fault where
  | evaluation | emptyMismatch | wrongMask | setter
  deriving DecidableEq

def checkEmpty (field : MaskField) : Option Fault :=
  if !field.evaluated || field.raw == "" then none
  else if !field.edit then some .emptyMismatch
  else match field.resolution with
    | .empty => none
    | .nonempty => some .emptyMismatch
    | .failed => some .evaluation

def preflight (fields : String → MaskField) (args : Arguments) : Option Fault :=
  args.findSome? fun (name, v) =>
    match v with
    | .empty _ | .text "" => checkEmpty (fields name)
    | _ => none

theorem empty_check_exact (f : MaskField) :
    checkEmpty f =
      if f.evaluated = true ∧ f.raw ≠ "" then
        if f.edit = false ∨ f.resolution = .nonempty then some .emptyMismatch
        else if f.resolution = .failed then some .evaluation else none
      else none := by
  rcases f with ⟨e, raw, edit, result⟩
  by_cases h : raw = "" <;> cases e <;> cases edit <;> cases result <;> simp [checkEmpty, h]

structure Editor where
  fields : String → MaskField
  old : Option Cache
  hash : DrawingKey → Nat
  maskType : String
  library : Bool
  setterOK : Bool

inductive Action where
  | probe (key : DrawingKey)
  | checkMask (expected : String)
  | fail (reason : Fault)
  | disableLink | dumbdown | unmask
  | get (name : String)
  | outsideScalarDomain
  | dialog (e : InitError)
  | setParam (child field value : String)
  | userData (cache : Cache) (parameters : String → Option Parameter)
  | persistentOn

def munge (library : Bool) (args : Arguments) : List Action :=
  if library then []
  else .disableLink :: match args.lookup "munge" with
    | some (.text "dumbdown") => [.dumbdown]
    | some (.text "unmask") => [.unmask]
    | _ => []

def finish (env : Editor) (k : DrawingKey) (r : RawConfig) : List Action :=
  match validate r with
  | some err => [.dialog err]
  | none =>
    .setParam "Reinterpret" "arith_type" (popupText r.arithmetic) ::
      if env.setterOK then
        [.userData (savedCache env.hash env.library k) (parameterAt k), .persistentOn]
      else [.fail .setter]

def initializeMask (env : Editor) (args : Arguments) : List Action :=
  let k := drawingKey args
  .probe k :: match preflight env.fields args with
  | some fault => [.fail fault]
  | none =>
    if cacheHit env.hash env.old k then [] else
    .checkMask "dsp48e_bram_vacc" ::
      if env.maskType ≠ "dsp48e_bram_vacc" then [.fail .wrongMask] else
      munge env.library args ++
      [.get "vec_len", .get "arith_type", .get "bin_pt_in", .get "n_bits_out"] ++
      match resolveArgs args with
      | none => [.outsideScalarDomain]
      | some r => finish env k r

theorem preflight_failure (env : Editor) (args : Arguments) (fault : Fault)
    (h : preflight env.fields args = some fault) :
    initializeMask env args = [.probe (drawingKey args), .fail fault] := by
  simp [initializeMask, h]

theorem munge_exact (lib : Bool) (args : Arguments) :
    munge lib args = if lib then [] else
      if args.lookup "munge" = some (.text "dumbdown") then [.disableLink, .dumbdown]
      else if args.lookup "munge" = some (.text "unmask") then [.disableLink, .unmask]
      else [.disableLink] := by
  unfold munge
  split
  · rfl
  · split <;> simp_all

theorem finish_exact (env : Editor) (k : DrawingKey) (r : RawConfig)
    (result : Option InitError) (h : InitResultSpec r result) :
    finish env k r =
      match result with
      | some e => [.dialog e]
      | none =>
        [.setParam "Reinterpret" "arith_type"
          (if r.arithmetic = .signed then "Signed  (2's comp)" else "Unsigned")] ++
        if env.setterOK then
          [.userData (if env.library then ⟨none, none, none⟩ else
              ⟨some 3, some (env.hash k), some k⟩) (parameterAt k), .persistentOn]
        else [.fail .setter] := by
  rw [finish, (validation_result_complete r result).2 h]
  cases result <;> cases ha : r.arithmetic <;> simp [popupText, savedCache]

theorem callback_trace (env : Editor) (r : RawConfig) :
    let k := drawingKey (callbackArgs r)
    initializeMask env (callbackArgs r) =
      [.probe k] ++
      if env.old = some ⟨some 3, some (env.hash k), some k⟩ then [] else
      [.checkMask "dsp48e_bram_vacc"] ++
        if env.maskType = "dsp48e_bram_vacc" then
          (if env.library then [] else [.disableLink]) ++
          [.get "vec_len", .get "arith_type", .get "bin_pt_in", .get "n_bits_out"] ++ finish env k r
        else [.fail .wrongMask] := by
  intro k
  have hp : preflight env.fields (callbackArgs r) = none := by
    cases r with | mk l a b w => cases a <;> rfl
  have hm : munge env.library (callbackArgs r) = if env.library then [] else [.disableLink] := by
    cases env.library <;> rfl
  simp [initializeMask, hp, cache_hit_iff, hm, (resolve_callback r).1, k, ite_not]

/-- Child initialization is independent of the parent's dialog/return path. -/
def delayFatal (L : Int) : Bool := decide (L - 2 ≤ 2)

theorem child_guard (L : Int) :
    (delayFatal L = true ↔ L ≤ 4) ∧ delayFatal 5 = false ∧ delayFatal 6 = false := by
  simp [delayFatal]
  omega

theorem empty_first (fields : String → MaskField) (name cls : String) (tail : Arguments) :
    preflight fields ((name, .empty cls) :: tail) =
      (checkEmpty (fields name)).or (preflight fields tail) ∧
    preflight fields ((name, .text "") :: tail) =
      (checkEmpty (fields name)).or (preflight fields tail) := by
  cases h : checkEmpty (fields name) <;> simp [preflight, List.findSome?, h]

theorem raw_trace (env : Editor) (args : Arguments) (h : preflight env.fields args = none) :
    let k := drawingKey args
    initializeMask env args =
      [.probe k] ++
      if env.old = some ⟨some 3, some (env.hash k), some k⟩ then [] else
      [.checkMask "dsp48e_bram_vacc"] ++
        if env.maskType = "dsp48e_bram_vacc" then
          munge env.library args ++
          [.get "vec_len", .get "arith_type", .get "bin_pt_in", .get "n_bits_out"] ++
          match resolveArgs args with
          | none => [.outsideScalarDomain]
          | some r => finish env k r
        else [.fail .wrongMask] := by
  simp [initializeMask, h, cache_hit_iff, ite_not]

/-- Collision with a class-only change and cell reshaping both force a redraw. -/
theorem typed_redraw (hash : DrawingKey → Nat) (name a b : String) (n : Int)
    (rest : Arguments) (hne : a ≠ b) :
    let first := drawingKey ((name, .number a n) :: rest)
    let next := drawingKey ((name, .number b n) :: rest)
    cacheHit hash (some (savedCache hash false first)) next = false ∧
    cacheHit hash (some (savedCache hash false { next with rows := 2 })) next = false ∧
    cacheHit hash (some (savedCache hash false { next with defaultRows := 8 })) next = false := by
  simp [cacheHit, savedCache, drawingKey, hne]

theorem duplicate_resolution :
    let xs : Arguments := [("extra", .text "vec_len"), ("vec_len", .number "double" 9),
      ("vec_len", .number "double" 4)]
    resolveArgs xs = some ⟨9, .unsigned, 0, 32⟩ ∧
    parameterAt (drawingKey xs) "vec_len" = some (.scalar (.number "double" 4)) := by
  exact ⟨rfl, rfl⟩

end Casper.Dsp48eBramVacc
