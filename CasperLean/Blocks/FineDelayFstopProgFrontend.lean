import CasperLean.Blocks.FineDelayFstopProg

/-! Evaluated MATLAB data. Shapes are MATLAB size vectors. A cell is serialized
in column-major preorder with its size and arity, so nesting, class changes
and empty arrays at any depth survive hash collisions. Atom data is already
normalized (including signed zero and each real/imaginary NaN component). -/
namespace Casper.Blocks.FineDelayFstopProg

inductive Atom where
  | integer (z : Int)
  | fraction (canonical : String)
  | nan | posInf | negInf
  deriving DecidableEq

inductive Token where
  | array (cls : String) (shape : List Nat) (data : List Atom)
  | cell (shape : List Nat) (arity : Nat)
  deriving DecidableEq

abbrev Value := List Token
abbrev Args := List (String × Value)

def scalar (cls : String) (z : Int) : Value := [.array cls [1,1] [.integer z]]
def number (z : Int) : Value := scalar "double" z
/-- MATLAB char array elements are UTF-16 code units. -/
def utf16Units (s : String) : List Nat :=
  s.toList.flatMap fun ch =>
    let n := ch.toNat
    if n < 65536 then [n] else
      [55296 + (n - 65536) / 1024, 56320 + (n - 65536) % 1024]

def chars (s : String) : Value :=
  let units := utf16Units s
  [.array "char" (if units.isEmpty then [0,0] else [1,units.length])
    (units.map fun n => .integer (Int.ofNat n))]

def cell (shape : List Nat) (xs : List Value) : Value := .cell shape xs.length :: xs.flatten
def argCell (xs : Args) : Value :=
  cell [1, 2 * xs.length] (xs.flatMap fun p => [chars p.1, p.2])

def numericClass (s : String) : Bool :=
  ["double","single","uint8","uint16","uint32","uint64",
   "int8","int16","int32","int64","logical"].contains s

def untyped : Token → Token
  | .array cls dims data =>
    .array (if numericClass cls || cls == "char" then "double" else cls) dims data
  | .cell dims n => .cell dims n

/-- isequaln on represented cells, allowing equal-valued numeric classes.
For comparison against literal 3 there is no NaN on the right, so isequal
and isequaln agree. same_values additionally checks class at every level. -/
def equalN (x y : Value) : Bool := decide (x.map untyped = y.map untyped)
def versionThree (x : Value) : Bool := equalN x (number 3)
def sameValues (x y : Value) : Bool := decide (x = y)

theorem version_contract (x : Value) :
    versionThree x = true ↔ x.map untyped = [.array "double" [1,1] [.integer 3]] := by
  exact decide_eq_true_iff

theorem snapshot_contract (x y : Value) : sameValues x y = true ↔ x = y :=
  decide_eq_true_iff

theorem numeric_class_contract (cls : String) (h : numericClass cls = true) (z : Int) :
    equalN (scalar cls z) (number z) = true ∧
    (sameValues (scalar cls z) (number z) = true ↔ cls = "double") := by
  simp [equalN, sameValues, scalar, number, untyped, h]

theorem nested_class_and_nan :
    let nan : Value := [.array "single" [1,1] [.nan]]
    let x := cell [1,2] [nan, cell [1,1] [number 1]]
    let y := cell [1,2] [nan, cell [1,1] [scalar "uint8" 1]]
    versionThree (scalar "uint32" 3) = true ∧ versionThree nan = false ∧
    equalN x y = true ∧ sameValues x y = false ∧ sameValues x x = true ∧
    sameValues x (cell [2,1] [nan, cell [1,1] [number 1]]) = false := by decide

structure Fields where
  lanes : Value
  length : Value
  width : Value
  theta : Value
  sine : Value
  cycle : Value

def fieldsOf (r : RawConfig) : Fields :=
  ⟨number r.nInput, number r.fftLen, number r.fftBits, number r.thetaBits,
    number r.sineCosBits, number r.fftCycleBits⟩

def callback (x : Fields) : Args :=
  [("n_input",x.lanes), ("fft_len",x.length), ("fft_bits",x.width),
   ("theta_bits",x.theta), ("sine_cos_bits",x.sine), ("fft_cycle_bits",x.cycle)]

def defaults : Args := callback (fieldsOf initializerDefaults) ++ [("block_version",number 2)]
def keyArgs (args : Args) : Args := ("defaults",argCell defaults) :: args

theorem callback_key_order (x : Fields) :
    keyArgs (callback x) =
    [("defaults", argCell [("n_input",number 2), ("fft_len",number 1024),
       ("fft_bits",number 18), ("theta_bits",number 14), ("sine_cos_bits",number 18),
       ("fft_cycle_bits",number 17), ("block_version",number 2)]),
     ("n_input",x.lanes), ("fft_len",x.length), ("fft_bits",x.width),
     ("theta_bits",x.theta), ("sine_cos_bits",x.sine), ("fft_cycle_bits",x.cycle)] := rfl

theorem saved_mask_arguments :
    callback (fieldsOf libraryDefaults) =
    [("n_input",number 2), ("fft_len",number 512), ("fft_bits",number 18),
     ("theta_bits",number 14), ("sine_cos_bits",number 18), ("fft_cycle_bits",number 12)] := rfl

/-- get_var only searches key positions. The initializer supplies its own
first defaults cell before any caller pairs. -/
def lookupField (key : String) : Args → Option Value
  | [] => none
  | (name,v) :: xs => if name = key then some v else lookupField key xs

def getVar (key : String) (args : Args) : Value :=
  (lookupField key args).getD ((lookupField key defaults).getD [.array "double" [1,1] [.nan]])

def resolveFields (args : Args) : Fields :=
  ⟨getVar "n_input" args, getVar "fft_len" args, getVar "fft_bits" args,
    getVar "theta_bits" args, getVar "sine_cos_bits" args, getVar "fft_cycle_bits" args⟩

theorem first_key_wins (name : String) (v : Value) (xs : Args) :
    getVar name ((name,v)::xs) = v := by simp [getVar, lookupField]

theorem ignore_value_positions (key other : String) (h : other ≠ key) (v : Value) (xs : Args) :
    getVar key ((other,v)::xs) = getVar key xs := by simp [getVar, lookupField, h]

theorem callback_resolves (x : Fields) : resolveFields (callback x) = x := by
  cases x
  rfl

theorem fallback_resolves : resolveFields [] = fieldsOf ⟨2,1024,18,14,18,17⟩ := rfl

/-- Invalid scalar, class, realness or integrality gets a negative sentinel.
Complex non-real data has two components and cannot match this singleton. -/
def readInteger : Value → Int
  | [.array cls [1,1] [.integer z]] => if numericClass cls then z else -1
  | _ => -1

theorem numeric_classes_exact (cls : String) :
    numericClass cls = true ↔ cls ∈ ["double","single","uint8","uint16","uint32","uint64",
      "int8","int16","int32","int64","logical"] := by
  simp [numericClass]

theorem supported_scalar (cls : String)
    (h : cls ∈ ["double","single","uint8","uint16","uint32","uint64",
      "int8","int16","int32","int64","logical"]) (z : Int) :
    scalar cls z = [.array cls [1,1] [.integer z]] ∧
    readInteger (scalar cls z) = z ∧ equalN (scalar cls z) (number z) = true ∧
    (sameValues (scalar cls z) (number z) = true ↔ cls = "double") := by
  have hc := (numeric_classes_exact cls).mpr h
  exact ⟨rfl, by simp [readInteger, scalar, hc], numeric_class_contract cls hc z⟩

theorem character_array_comparison (cls : String)
    (h : cls ∈ ["double","single","uint8","uint16","uint32","uint64",
      "int8","int16","int32","int64","logical","char"])
    (d e : List Nat) (x y : List Atom) :
    (equalN [.array "char" d x] [.array cls e y] = true ↔ d = e ∧ x = y) ∧
    (equalN [.array cls e y] [.array "char" d x] = true ↔ e = d ∧ y = x) ∧
    (sameValues [.array "char" d x] [.array cls e y] = true ↔
      "char" = cls ∧ d = e ∧ x = y) := by
  have hc : (numericClass cls || cls == "char") = true := by
    simp only [Bool.or_eq_true, numeric_classes_exact, beq_iff_eq]
    simpa [or_assoc] using h
  simp [equalN, sameValues, untyped, hc]

theorem utf16_character_row (s : String) :
    let units := s.toList.flatMap fun c =>
      if c.toNat ≤ 0xffff then [c.toNat] else
        [0xd800 + (c.toNat - 0x10000) / 1024, 0xdc00 + (c.toNat - 0x10000) % 1024]
    chars s = [.array "char" (if units.isEmpty then [0,0] else [1,units.length])
      (units.map fun n => .integer (Int.ofNat n))] := by
  simp only [chars, utf16Units, Nat.lt_succ_iff]

theorem character_code_examples :
    chars "" = [.array "char" [0,0] []] ∧
    chars "A" = [.array "char" [1,1] [.integer 65]] ∧
    chars "a" = [.array "char" [1,1] [.integer 97]] ∧
    equalN (chars "A") (number 65) = true ∧ equalN (chars "A") (chars "a") = false ∧
    equalN (chars "\x02") (number 2) = true ∧
    equalN (chars "\x01") (scalar "logical" 1) = true ∧
    versionThree (chars "\x03") = true ∧
    sameValues (chars "A") (number 65) = false ∧
    chars "Ω😀" = [.array "char" [1,3] [.integer 937, .integer 55357, .integer 56832]] ∧
    equalN (chars "😀") [.array "uint16" [1,2] [.integer 55357, .integer 56832]] = true ∧
    equalN (chars "😀") [.array "double" [2,1] [.integer 55357, .integer 56832]] = false := by
  decide +kernel

theorem singleton_shapes :
    equalN (chars "A") [.array "double" [1,1] [.integer 65]] = true ∧
    equalN (number 65) [.array "char" [1,1] [.integer 65]] = true ∧
    equalN (number 65) [.array "double" [1] [.integer 65]] = false ∧
    equalN (cell [1,1] [chars "A"]) (cell [1,1] [number 65]) = true ∧
    sameValues (cell [1,1] [chars "A"]) (cell [1,1] [number 65]) = false ∧
    equalN (cell [1,2] [number 1,number 2]) (cell [2,1] [number 1,number 2]) = false := by
  decide +kernel

/-- Round the positive integer cycle width to binary64, ties to even. -/
def doubleWidth (z : Int) : Int :=
  if z ≤ 2^53 then z else
    let step : Nat := 2 ^ (z.toNat.log2 - 52)
    let q := z.toNat / step
    let r := z.toNat % step
    Int.ofNat ((if 2*r > step ∨ (2*r = step ∧ q % 2 = 1) then q+1 else q) * step)

def rawFields (x : Fields) : RawConfig :=
  ⟨readInteger x.lanes, readInteger x.length, readInteger x.width, readInteger x.theta,
    readInteger x.sine, doubleWidth (readInteger x.cycle)⟩

theorem field_conversion (r : RawConfig) :
    rawFields (fieldsOf r) = {r with fftCycleBits := doubleWidth r.fftCycleBits} := rfl

theorem attribute_cases :
    readInteger (scalar "logical" 1) = 1 ∧ readInteger (scalar "uint64" 8) = 8 ∧
    readInteger (scalar "char" 8) = -1 ∧ readInteger [.array "double" [0,0] []] = -1 ∧
    readInteger [.array "single" [1,2] [.integer 2, .integer 4]] = -1 ∧
    readInteger [.array "double" [1,1] [.fraction "1/2"]] = -1 ∧
    readInteger [.array "double" [1,1] [.nan]] = -1 ∧
    readInteger [.array "double" [1,1] [.posInf]] = -1 ∧
    readInteger [.array "double" [1,1] [.integer 1,.integer 1]] = -1 ∧
    doubleWidth (2^53+1) = 2^53 ∧ doubleWidth (2^53+3) = 2^53+4 := by decide

/-- Missing fields, read/hash failures and empty state are misses. The
parameter store is a field map, separate from the ordered cache key. -/
structure Saved where
  version : Option Value
  state : Option Nat
  snapshot : Option Value
  parameters : Option (String → Option Value)
  persistent : Bool

def hit (old : Saved) (key : Args) (hash : Option Nat) : Bool :=
  match old.version, old.state, old.snapshot, hash with
  | some v, some h, some snap, some k =>
    versionThree v && h == k && sameValues snap (argCell key)
  | _, _, _, _ => false

theorem hit_iff (old : Saved) (key : Args) (hash : Option Nat) :
    hit old key hash = true ↔
    (∃ v, old.version = some v ∧ v.map untyped = [.array "double" [1,1] [.integer 3]]) ∧
    old.state.isSome = true ∧ old.state = hash ∧ old.snapshot = some (argCell key) := by
  rcases old with ⟨_|v,_|h,_|snap,_,_⟩ <;> cases hash <;>
    simp [hit, version_contract, snapshot_contract, and_assoc]

def save (library : Bool) (hash : Nat) (args : Args) : Saved :=
  let key := keyArgs args
  ⟨if library then none else some (number 3), if library then none else some hash,
   if library then none else some (argCell key), some (fun name => lookupField name key.reverse), true⟩

theorem save_contract (h : Nat) (args : Args) :
    save false h args =
      ⟨some (number 3), some h, some (argCell (("defaults",argCell defaults)::args)),
       some (fun n => lookupField n (("defaults",argCell defaults)::args).reverse), true⟩ ∧
    save true h args =
      ⟨none,none,none,some (fun n => lookupField n (("defaults",argCell defaults)::args).reverse),true⟩ :=
  ⟨rfl,rfl⟩

theorem save_hit_iff (lib : Bool) (h k : Nat) (args next : Args) :
    hit (save lib h args) (keyArgs next) (some k) = true ↔
      lib = false ∧ h = k ∧ argCell (keyArgs args) = argCell (keyArgs next) := by
  cases lib <;> simp [hit, save, sameValues, show versionThree (number 3) = true by decide]

theorem collision_miss (old : Saved) (args : Args) (hash : Option Nat)
    (h : old.snapshot ≠ some (argCell (keyArgs args))) : hit old (keyArgs args) hash = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  exact h ((hit_iff _ _ _).mp he).2.2.2

theorem parameters_ignored (old : Saved) (params : Option (String → Option Value))
    (key : Args) (hash : Option Nat) :
    hit { old with parameters := params } key hash = hit old key hash := rfl

theorem last_saved_duplicate (name : String) (v w : Value) (h : Nat) :
    (save false h [(name,v),(name,w)]).parameters.map (fun f => f name) = some (some w) := by
  simp [save, keyArgs, lookupField]

/-- Only separate-key callers can elide the write. The caller supplies
the old field names (including extra fields) and the newly built unique
parameter fields. Field order is immaterial for struct equality. -/
def topClass : Value → String
  | .array cls _ _ :: _ => cls
  | .cell _ _ :: _ => "cell"
  | [] => ""

def fieldAgrees (previous : String → Option Value) (p : String × Value) : Bool :=
  match previous p.1 with
  | some v => equalN v p.2 && topClass v == topClass p.2
  | none => false

def skipWrite (separate : Bool) (old : Saved) (sameFields : Bool)
    (key params : Args) (hash : Nat) : Bool :=
  separate && old.persistent && sameFields && hit old key (some hash) &&
    (old.parameters.any fun prior => params.all (fieldAgrees prior))

theorem skip_write_iff (sep : Bool) (old : Saved) (sameFields : Bool)
    (key params : Args) (h : Nat) :
    skipWrite sep old sameFields key params h = true ↔
      sep = true ∧ old.persistent = true ∧ sameFields = true ∧ hit old key (some h) = true ∧
      ∃ prior, old.parameters = some prior ∧
        ∀ p ∈ params, ∃ v, prior p.1 = some v ∧
          v.map untyped = p.2.map untyped ∧ topClass v = topClass p.2 := by
  have hf (f : String → Option Value) (p : String × Value) :
      fieldAgrees f p = true ↔ ∃ v, f p.1 = some v ∧
        v.map untyped = p.2.map untyped ∧ topClass v = topClass p.2 := by
    cases e : f p.1 <;> simp [fieldAgrees, e, equalN]
  cases e : old.parameters <;> simp [skipWrite, e, and_assoc, hf]

theorem ordinary_write (old : Saved) (h : Nat) (args : Args) :
    skipWrite false old true (keyArgs args) (keyArgs args) h = false := rfl

theorem parameter_class_examples :
    let prior := fun _ : String => some (argCell [("p",number 1)])
    fieldAgrees prior ("x",argCell [("p",scalar "uint8" 1)]) = true ∧
    fieldAgrees (fun _ => some (number 1)) ("x",scalar "uint8" 1) = false ∧
    fieldAgrees prior ("x",argCell [("p",number 2)]) = false := by decide

inductive Recheck where
  | literal | emptyText | evaluatesEmpty | evaluatesNonempty | evaluationError
  deriving DecidableEq

def isEmpty : Value → Bool
  | .array _ dims _ :: _ | .cell dims _ :: _ => dims.contains 0
  | [] => false

def badEmpty (probe : String → Recheck) (p : String × Value) : Bool :=
  isEmpty p.2 && decide (probe p.1 = .evaluatesNonempty ∨ probe p.1 = .evaluationError)

theorem empty_guard_iff (probe : String → Recheck) (args : Args) :
    (keyArgs args).any (badEmpty probe) = true ↔ ∃ p ∈ args,
      isEmpty p.2 = true ∧ (probe p.1 = .evaluatesNonempty ∨ probe p.1 = .evaluationError) := by
  have h : badEmpty probe ("defaults",argCell defaults) = false := rfl
  simp only [keyArgs, List.any_cons, h, Bool.false_or, List.any_eq_true]
  simp [badEmpty]

structure Context where
  correctMask : Bool
  library : Bool
  path : String
  handle : Nat
  active : List Nat
  probe : String → Recheck
  saved : Saved
  digest : Value → Option Nat

def protectedTemplate (c : Context) : Bool :=
  c.library && (c.path == sourceCatalog || c.path == "casper_library/Delays/finedelay_fstop_prog")

inductive Disposition where
  | invalid (cause : Invalid)
  | maskMismatch | template | reentrant | emptyError | cachedNoop
  | redraw (diagnostic : Resolution)
  deriving DecidableEq

def planDisposition (c : Context) (args : Args) : Disposition :=
  let r := rawFields (resolveFields args)
  match validateGeometry r with
  | some err => .invalid err
  | none =>
    if !c.correctMask then .maskMismatch
    else if protectedTemplate c then .template
    else if c.active.contains c.handle then .reentrant
    else if (keyArgs args).any (badEmpty c.probe) then .emptyError
    else if hit c.saved (keyArgs args) (c.digest (argCell (keyArgs args))) then .cachedNoop
    else .redraw (resolution r)

theorem validation_first (c : Context) (args : Args) (err : Invalid)
    (h : validateGeometry (rawFields (resolveFields args)) = some err) :
    planDisposition c args = .invalid err := by simp [planDisposition,h]

theorem mask_precedes_redraw (c : Context) (args : Args)
    (hg : validateGeometry (rawFields (resolveFields args)) = none) (hm : c.correctMask = false) :
    planDisposition c args = .maskMismatch := by simp [planDisposition,hg,hm]

theorem template_iff (c : Context) :
    protectedTemplate c = true ↔ c.library = true ∧
      (c.path = "casper_library_delays/finedelay_fstop_prog" ∨
       c.path = "casper_library/Delays/finedelay_fstop_prog") := by
  simp [protectedTemplate, sourceCatalog]

theorem redraw_partition (c : Context) (args : Args)
    (hg : validateGeometry (rawFields (resolveFields args)) = none) (hm : c.correctMask = true) :
    planDisposition c args =
      (if protectedTemplate c then .template
       else if c.handle ∈ c.active then .reentrant
       else if args.any (badEmpty c.probe) then .emptyError
       else if hit c.saved (keyArgs args) (c.digest (argCell (keyArgs args))) then .cachedNoop
       else .redraw (resolution (rawFields (resolveFields args)))) := by
  simp [planDisposition,hg,hm]
  rfl

theorem reuse_iff (c : Context) (args : Args) :
    planDisposition c args = .cachedNoop ↔
      validateGeometry (rawFields (resolveFields args)) = none ∧ c.correctMask = true ∧
      protectedTemplate c = false ∧ c.handle ∉ c.active ∧ args.any (badEmpty c.probe) = false ∧
      hit c.saved (keyArgs args) (c.digest (argCell (keyArgs args))) = true := by
  have h : (keyArgs args).any (badEmpty c.probe) = args.any (badEmpty c.probe) := rfl
  cases e : validateGeometry (rawFields (resolveFields args)) <;>
    simp [planDisposition, e, h, branch_equality]

theorem mask_blocks_saved_hit (c : Context) (args : Args) (hm : c.correctMask = false) :
    planDisposition c args ≠ .cachedNoop := by simp [reuse_iff, hm]

theorem non_power_two_rejected (c : Context) :
    planDisposition c (callback (fieldsOf ⟨2,6,4,3,3,3⟩)) = .invalid .fringeGeometry :=
  validation_first _ _ _ (by decide)

def acquire (active : List Nat) (handle : Nat) : Option (List Nat) :=
  if active.contains handle then none else some (active ++ [handle])

def release (active : List Nat) (handle : Nat) : List Nat := active.filter (· != handle)

theorem guard_lifetime (active : List Nat) (h : Nat) (fresh : h ∉ active) :
    acquire active h = some (active ++ [h]) ∧ acquire (active ++ [h]) h = none ∧
    release (active ++ [h]) h = active := by
  simp [acquire, release, fresh, List.filter_eq_self]
  intro x hx he
  exact fresh (he ▸ hx)

inductive Action where
  | munge | clearUserData | invalidate | deleteLines | reuseChildren | connect | clean | saveState
  deriving DecidableEq

inductive Stage where
  | deleteFailure | childFailure | wireFailure | cleanupFailure | success
  deriving DecidableEq

def redrawActions (stage : Stage) : List Action :=
  [.munge,.clearUserData,.invalidate,.deleteLines] ++
    if stage = .deleteFailure then [] else [.reuseChildren] ++
    if stage = .childFailure then [] else [.connect] ++
    if stage = .wireFailure then [] else [.clean] ++
    if stage = .cleanupFailure then [] else [.saveState]

def finish (c : Context) (args : Args) (stage : Stage) (hash : Nat) : List Action × Option Saved :=
  match planDisposition c args with
  | .redraw d =>
    let result := if d = .missingSincosPorts ∧ stage = .success then Stage.wireFailure else stage
    (redrawActions result, if result = .success then some (save c.library hash args) else none)
  | _ => ([],some c.saved)

theorem early_preservation (c : Context) (args : Args) (stage : Stage) (hash : Nat)
    (h : ∀ d, planDisposition c args ≠ .redraw d) :
    finish c args stage hash = ([],some c.saved) := by
  cases e : planDisposition c args <;> simp [finish,e] <;> exact (h _ e).elim

theorem failure_clears_cache (c : Context) (args : Args) (hash : Nat) (d : Resolution)
    (h : planDisposition c args = .redraw d) :
    finish c args .deleteFailure hash = ([.munge,.clearUserData,.invalidate,.deleteLines],none) ∧
    finish c args .childFailure hash = ([.munge,.clearUserData,.invalidate,.deleteLines,.reuseChildren],none) ∧
    finish c args .wireFailure hash =
      ([.munge,.clearUserData,.invalidate,.deleteLines,.reuseChildren,.connect],none) ∧
    finish c args .cleanupFailure hash =
      ([.munge,.clearUserData,.invalidate,.deleteLines,.reuseChildren,.connect,.clean],none) := by
  rw [finish, finish, finish, finish, h]
  cases d <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem successful_redraw (c : Context) (args : Args) (hash : Nat) (d : Resolution)
    (h : planDisposition c args = .redraw d) (hd : d ≠ .missingSincosPorts) :
    finish c args .success hash =
      ([.munge,.clearUserData,.invalidate,.deleteLines,.reuseChildren,.connect,.clean,.saveState],
       some (save c.library hash args)) := by
  simp only [finish,h,hd,false_and,↓reduceIte]
  rfl

theorem missing_ports_no_save (c : Context) (args : Args) (hash : Nat)
    (h : planDisposition c args = .redraw .missingSincosPorts) :
    finish c args .success hash =
      ([.munge,.clearUserData,.invalidate,.deleteLines,.reuseChildren,.connect],none) := by
  rw [finish,h]
  rfl

/-- The direct-child subset of the depth-one search. Source strings are the
first entries of any cell returned by the vendor. -/
inductive Link where
  | inactive | resolved | unlinked | implicitLink | other
  deriving DecidableEq

structure Child where
  parent : String
  handle : Nat
  link : Link
  ancestor : String
  reference : String
  kind : String

def builtin (kind : String) : String :=
  if kind = "SubSystem" ∨ kind = "S-Function" then "" else "built-in/" ++ kind

def referenceOf (x : Child) : String :=
  match x.link with
  | .inactive => x.ancestor
  | .resolved => x.reference
  | .unlinked => builtin x.kind
  | .implicitLink => if x.ancestor.isEmpty then builtin x.kind else x.ancestor
  | .other => ""

inductive Reuse where
  | add (path : String) | multiple | set (h : Nat) | unchanged (h : Nat)
  | replace (h : Nat) (path : String)
  deriving DecidableEq

def escapeChild (s : String) : String :=
  String.ofList (s.toList.flatMap fun c => if c = '/' then ['/','/'] else [c])

def lowerRef (s : String) : String := String.ofList (s.toList.map Char.toLower)

def normalizeRef (s : String) : String :=
  lowerRef (String.ofList (s.toList.map fun c => if c = '\n' then ' ' else c))

def reuseChild (parent name ref : String) (found : List Child) (force hasParams : Bool) : Reuse :=
  let path := parent ++ "/" ++ escapeChild name
  match found.filter (fun x => x.parent == parent) with
  | [] => .add path
  | x::xs =>
    if xs.any (fun y => y.handle != x.handle) then .multiple
    else if normalizeRef (referenceOf x) == lowerRef ref then
      if hasParams then .set x.handle else .unchanged x.handle
    else if force then .set x.handle else .replace x.handle path

theorem reference_contract (x : Child) :
    referenceOf x =
    (match x.link with
     | .inactive => x.ancestor
     | .resolved => x.reference
     | .implicitLink => if x.ancestor = "" then builtin x.kind else x.ancestor
     | .unlinked => builtin x.kind
     | .other => "") := by
  cases e : x.link <;> simp [referenceOf,e,String.isEmpty_iff]

theorem reuse_paths (parent name ref : String) (x : Child) (xs : List Child) (force params : Bool)
    (hx : x.parent = parent) :
    reuseChild parent name ref [] force params = .add (parent ++ "/" ++ escapeChild name) ∧
    reuseChild parent name ref (x::xs) force params =
      (if xs.any (fun y => y.parent == parent && y.handle != x.handle) then .multiple
       else if normalizeRef (referenceOf x) = lowerRef ref then
         if params then .set x.handle else .unchanged x.handle
       else if force then .set x.handle else .replace x.handle (parent ++ "/" ++ escapeChild name)) := by
  simp [reuseChild, hx, List.any_filter]

theorem reuse_examples :
    let x : Child := ⟨"p",3,.resolved,"","casper_library_misc/edge_detect","SubSystem"⟩
    let ref := "casper_library_misc/posedge"
    reuseChild "p" "a/b" ref [{x with parent := "q"}] false true = .add "p/a//b" ∧
    reuseChild "p" "posedge1" ref [x,x] false true = .replace 3 "p/posedge1" ∧
    reuseChild "p" "posedge1" ref [x] true true = .set 3 ∧
    reuseChild "p" "posedge1" ref [x,{x with handle := 7}] false true = .multiple ∧
    reuseChild "p" "n" "foo bar" [{x with reference := "FOO\nbar"}] false false = .unchanged 3 ∧
    builtin "SubSystem" = "" ∧ builtin "S-Function" = "" ∧ builtin "Inport" = "built-in/Inport" := by
  decide +kernel

end Casper.Blocks.FineDelayFstopProg
