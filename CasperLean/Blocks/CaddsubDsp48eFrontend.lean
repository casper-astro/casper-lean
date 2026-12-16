import CasperLean.Blocks.CaddsubDsp48eConfig

/-! Evaluated name/value pairs and UserData at the caddsub_dsp48e call site.
Integer payloads denote the result of double conversion. Other leaf payloads
are canonical isequaln representatives with original class and dimensions. -/
namespace Casper.CaddsubDsp48e

inductive MaskValue where
  | number (numericClass : String) (value : Int)
  | logical (value : Bool)
  | text (value : String)
  | other (className : String) (shape : List Nat) (payload : String)
  | cell (shape : List Nat) (items : List MaskValue)
  deriving Repr

mutual
def valueEq : MaskValue → MaskValue → Bool
  | .number c x, .number d y => c == d && x == y
  | .logical x, .logical y => x == y
  | .text x, .text y => x == y
  | .other c s x, .other d t y => c == d && s == t && x == y
  | .cell a xs, .cell b ys => a == b && valuesEq xs ys
  | _, _ => false
def valuesEq : List MaskValue → List MaskValue → Bool
  | [], [] => true
  | x :: xs, y :: ys => valueEq x y && valuesEq xs ys
  | _, _ => false
end

theorem valueEq_iff (v w : MaskValue) : valueEq v w = true ↔ v = w := by
  revert w
  refine MaskValue.rec
    (motive_1 := fun x => ∀ y, valueEq x y = true ↔ x = y)
    (motive_2 := fun xs => ∀ ys, valuesEq xs ys = true ↔ xs = ys)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro c x y; cases y <;> simp [valueEq]
  · intro x y; cases y <;> simp [valueEq]
  · intro x y; cases y <;> simp [valueEq]
  · intro c s x y; cases y <;> simp [valueEq, and_assoc]
  · intro s xs ih y; cases y <;> simp [valueEq, ih]
  · intro ys; cases ys <;> simp [valuesEq]
  · intro x xs ih ihs ys; cases ys <;> simp [valuesEq, ih, ihs]

theorem valuesEq_iff (xs ys : List MaskValue) : valuesEq xs ys = true ↔ xs = ys := by
  simpa [valueEq] using valueEq_iff (.cell [] xs) (.cell [] ys)

instance : DecidableEq MaskValue := fun v w => decidable_of_iff _ (valueEq_iff v w)

abbrev Arguments := List (String × MaskValue)

def maskDefaults : Arguments :=
  [("mode", .text "Addition"), ("n_bits_a", .number "double" 18),
   ("bin_pt_a", .number "double" 17), ("n_bits_b", .number "double" 8),
   ("bin_pt_b", .number "double" 7), ("full_precision", .text "on"),
   ("n_bits_c", .number "double" 19), ("bin_pt_c", .number "double" 17),
   ("quantization", .text "Truncate"), ("overflow", .text "Wrap"),
   ("cast_latency", .number "double" 0), ("draw_version", .number "double" 2)]

def drawingKey (args : Arguments) : Arguments :=
  ("defaults", .cell [1, 24] (maskDefaults.flatMap fun (k, v) => [.text k, v])) :: args

theorem drawing_key_exact (args : Arguments) :
    drawingKey args =
      ("defaults", .cell [1, 24] [.text "mode", .text "Addition", .text "n_bits_a",
       .number "double" 18, .text "bin_pt_a", .number "double" 17, .text "n_bits_b",
       .number "double" 8, .text "bin_pt_b", .number "double" 7, .text "full_precision",
       .text "on", .text "n_bits_c", .number "double" 19, .text "bin_pt_c",
       .number "double" 17, .text "quantization", .text "Truncate", .text "overflow",
       .text "Wrap", .text "cast_latency", .number "double" 0, .text "draw_version",
       .number "double" 2]) :: args := by rfl

/-- The initializer prepends its fixed defaults pair before any user pairs.
For the eleven requested names, explicit entries win over that first defaults
cell. No caller-supplied defaults can shadow it. None denotes the NaN fallback. -/
def getValue (k : String) (args defaults : Arguments) : Option MaskValue :=
  ((args ++ defaults).find? (fun entry => entry.1 == k)).map Prod.snd

theorem lookup_first_iff (k : String) (args defaults : Arguments) (v : MaskValue) :
    getValue k args defaults = some v ↔
      ∃ before after, args ++ defaults = before ++ (k, v) :: after ∧
        ∀ entry ∈ before, entry.1 ≠ k := by
  simp only [getValue, Option.map_eq_some_iff, List.find?_eq_some_iff_append, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨name, value⟩, ⟨rfl, h⟩, rfl⟩
    exact h
  · exact fun h => ⟨(k, v), ⟨rfl, h⟩, rfl⟩

theorem lookup_missing_iff (k : String) (args defaults : Arguments) :
    getValue k args defaults = none ↔
      (∀ entry ∈ args, entry.1 ≠ k) ∧ (∀ entry ∈ defaults, entry.1 ≠ k) := by
  simp [getValue, List.find?_eq_none]

def maskInteger : MaskValue → Option Int
  | .number _ x => some x
  | .logical b => some (if b then 1 else 0)
  | _ => none

theorem mask_integer_iff (v : MaskValue) (z : Int) :
    maskInteger v = some z ↔
      (∃ cls, v = .number cls z) ∨ (v = .logical true ∧ z = 1) ∨
      (v = .logical false ∧ z = 0) := by
  cases v with
  | logical b => cases b <;> simp [maskInteger, eq_comm]
  | _ => simp [maskInteger]

def roundingName : Rounding → String
  | .truncate => "Truncate"
  | .roundInf => "Round  (unbiased: +/- Inf)"
  | .roundEven => "Round  (unbiased: Even Values)"

def overflowName : Overflow → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .flagError => "Flag as error"

/-- Unique case-insensitive prefix among the fixed choices. None of the
choices is itself a prefix of another option in the same menu. -/
def popup (options : List α) (name : α → String) (s : String) : Option α :=
  match options.filter (fun x => (s.toList.map Char.toLower).isPrefixOf ((name x).toList.map Char.toLower)) with
  | [x] => some x
  | _ => none

def parseRounding := popup [.truncate, .roundInf, .roundEven] roundingName
def parseOverflow := popup [.wrap, .saturate, .flagError] overflowName

theorem popup_choices (q : Rounding) (o : Overflow) :
    parseRounding (roundingName q) = some q ∧ parseOverflow (overflowName o) = some o := by
  constructor
  · cases q <;> decide
  · cases o <;> decide

inductive FrontError where
  | integer (name : String)
  | validation (error : InitError)
  | quantization | overflow
  deriving Repr

def integerEdit (args : Arguments) (k : String) : Except FrontError Int :=
  match (getValue k args maskDefaults).bind maskInteger with
  | some n => .ok n
  | none => .error (.integer k)

def textEdit (args : Arguments) (k : String) : String :=
  match getValue k args maskDefaults with
  | some (.text s) => s
  | _ => ""

/-- Scalar strcmp accepts a character vector or its singleton cell.
This coercion does not apply to mask_integer, validatestring or the cache key. -/
def selectorEdit (args : Arguments) (k : String) : String :=
  match getValue k args maskDefaults with
  | some (.text s) | some (.cell [1, 1] [.text s]) => s
  | _ => ""

/-- A guard pass uses a known-valid manual format until the input guards have
passed. The next pass checks the active format before either popup or mode. -/
def guardPass (p : Params) : Except FrontError Unit :=
  match initializeFresh p with
  | .error e => .error (.validation e)
  | .ok _ => .ok ()

def decodeControls (args : Arguments) (p : Params) : Except FrontError Params := do
  let some q := parseRounding (textEdit args "quantization") | throw .quantization
  let some o := parseOverflow (textEdit args "overflow") | throw .overflow
  let mode := selectorEdit args "mode"
  if mode ≠ "Addition" ∧ mode ≠ "Subtraction" then throw (.validation .invalidMode)
  return { p with mode := mode, rounding := q, overflow := o }

def decodeArguments (args : Arguments) : Except FrontError Params := do
  let a ← integerEdit args "n_bits_a"
  let b ← integerEdit args "n_bits_b"
  let fa ← integerEdit args "bin_pt_a"
  let fb ← integerEdit args "bin_pt_b"
  let latency ← integerEdit args "cast_latency"
  let base : Params := {
    nBitsA := a, nBitsB := b, binPtA := fa, binPtB := fb,
    castLatency := latency, fullPrecision := "off" }
  guardPass base
  let full := selectorEdit args "full_precision"
  let mut p := { base with fullPrecision := full }
  if full ≠ "on" then
    let w ← integerEdit args "n_bits_c"
    if w ≤ 0 then throw (.validation .outputWidthNonpositive)
    let bp ← integerEdit args "bin_pt_c"
    p := { p with nBitsC := w, binPtC := bp }
  guardPass p
  decodeControls args p

def maskArguments (p : Params) : Arguments :=
  [("mode", .text p.mode), ("n_bits_a", .number "double" p.nBitsA),
   ("bin_pt_a", .number "double" p.binPtA), ("n_bits_b", .number "double" p.nBitsB),
   ("bin_pt_b", .number "double" p.binPtB), ("full_precision", .text p.fullPrecision),
   ("n_bits_c", .number "double" p.nBitsC), ("bin_pt_c", .number "double" p.binPtC),
   ("quantization", .text (roundingName p.rounding)), ("overflow", .text (overflowName p.overflow)),
   ("cast_latency", .number "double" p.castLatency)]

private theorem bind_ok {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

/-- First occurrence, including the fixed defaults after every caller pair. -/
def FirstEdit (args : Arguments) (k : String) (v : MaskValue) : Prop :=
  ∃ before after, args ++ maskDefaults = before ++ (k, v) :: after ∧
    ∀ entry ∈ before, entry.1 ≠ k

def IntegerField (args : Arguments) (k : String) (z : Int) : Prop :=
  ∃ v, FirstEdit args k v ∧
    ((∃ cls, v = .number cls z) ∨ (v = .logical true ∧ z = 1) ∨
      (v = .logical false ∧ z = 0))

theorem integer_edit_iff (args : Arguments) (k : String) (z : Int) :
    integerEdit args k = .ok z ↔ IntegerField args k z := by
  unfold IntegerField FirstEdit
  simp only [← lookup_first_iff, ← mask_integer_iff, ← Option.bind_eq_some_iff]
  unfold integerEdit
  cases (getValue k args maskDefaults).bind maskInteger <;> simp

theorem integer_edit_rejected (args : Arguments) (k : String) :
    integerEdit args k = .error (.integer k) ↔ ¬ ∃ z, IntegerField args k z := by
  simp only [← integer_edit_iff]
  unfold integerEdit
  split <;> simp

/-- All nonempty strcmp literals characterize the normalized selector.
Nontext values match no literal and normalize to the empty string. -/
def SelectorField (args : Arguments) (k s : String) : Prop :=
  ∀ t : String, t ≠ "" → (s = t ↔
    FirstEdit args k (.text t) ∨ FirstEdit args k (.cell [1, 1] [.text t]))

theorem strcmp_iff (args : Arguments) (k t : String) (ht : t ≠ "") :
    selectorEdit args k = t ↔
      FirstEdit args k (.text t) ∨ FirstEdit args k (.cell [1, 1] [.text t]) := by
  unfold FirstEdit
  simp only [← lookup_first_iff]
  unfold selectorEdit
  split <;> simp_all [Ne.symm ht]

theorem selector_edit_iff (args : Arguments) (k s : String) :
    selectorEdit args k = s ↔ SelectorField args k s := by
  unfold SelectorField
  constructor
  · rintro rfl t ht
    exact strcmp_iff args k t ht
  · intro h
    by_cases hs : s = ""
    · by_contra ne
      exact ne ((h _ (by rwa [hs] at ne)).mpr ((strcmp_iff args k _ (by rwa [hs] at ne)).mp rfl)).symm
    · exact (strcmp_iff args k _ hs).mpr ((h _ hs).mp rfl)

def MenuField (args : Arguments) (k : String) (parse : String → Option α) (x : α) : Prop :=
  ∃ s, FirstEdit args k (.text s) ∧ parse s = some x

private theorem menu_iff (args : Arguments) (k : String) (parse : String → Option α)
    (empty : parse "" = none) (x : α) :
    parse (textEdit args k) = some x ↔ MenuField args k parse x := by
  unfold MenuField FirstEdit
  simp only [← lookup_first_iff]
  unfold textEdit
  split <;> simp_all

/-- A complete successful decoding, specified on the original list. Inactive
output fields have canonical values even when the supplied edits are malformed. -/
def EvaluatedFields (args : Arguments) (p : Params) : Prop :=
  IntegerField args "n_bits_a" p.nBitsA ∧ IntegerField args "n_bits_b" p.nBitsB ∧
  IntegerField args "bin_pt_a" p.binPtA ∧ IntegerField args "bin_pt_b" p.binPtB ∧
  IntegerField args "cast_latency" p.castLatency ∧
  SelectorField args "full_precision" p.fullPrecision ∧
  (if p.fullPrecision = "on" then p.nBitsC = 19 ∧ p.binPtC = 17
   else IntegerField args "n_bits_c" p.nBitsC ∧ IntegerField args "bin_pt_c" p.binPtC) ∧
  MenuField args "quantization" parseRounding p.rounding ∧
  MenuField args "overflow" parseOverflow p.overflow ∧ SelectorField args "mode" p.mode

private theorem guard_success (p : Params) :
    guardPass p = .ok () ↔ SourceValid p := by
  unfold guardPass
  cases h : initializeFresh p with
  | error e =>
    simp only [reduceCtorEq, false_iff]
    intro hv
    have he := (initialize_success_iff p _).mpr ⟨hv, rfl⟩
    rw [h] at he
    contradiction
  | ok r => exact iff_of_true rfl ((initialize_success_iff p _).mp h).1

private theorem bind_success {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (p : β) :
    (x >>= f) = .ok p ↔ ∃ z, x = .ok z ∧ f z = .ok p := by
  cases x <;> simp [bind, Except.bind]

private theorem controls_success (args : Arguments) (p r : Params) :
    decodeControls args p = .ok r ↔
    ∃ q o, MenuField args "quantization" parseRounding q ∧
      MenuField args "overflow" parseOverflow o ∧
      (selectorEdit args "mode" = "Addition" ∨ selectorEdit args "mode" = "Subtraction") ∧
      { p with mode := selectorEdit args "mode", rounding := q, overflow := o } = r := by
  have hq := menu_iff args "quantization" parseRounding (by decide)
  have ho := menu_iff args "overflow" parseOverflow (by decide)
  simp only [← hq, ← ho, decodeControls]
  cases parseRounding (textEdit args "quantization") with
  | none => simp [throw, throwThe, MonadExceptOf.throw]
  | some q =>
    cases parseOverflow (textEdit args "overflow") with
    | none => simp [throw, throwThe, MonadExceptOf.throw]
    | some o =>
      simp only [Option.some.injEq]
      split
      · rename_i h
        simp [h.1, h.2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      · rename_i h
        have hm : selectorEdit args "mode" = "Addition" ∨ selectorEdit args "mode" = "Subtraction" := by tauto
        simp [hm, pure, Except.pure]

/-- An exact success criterion on arbitrary ordered evaluated arguments,
including duplicate names and heterogeneous values. -/
theorem decode_success_iff (args : Arguments) (p : Params) :
    decodeArguments args = .ok p ↔ EvaluatedFields args p ∧ SourceValid p := by
  constructor
  · intro h
    simp only [decodeArguments, bind_success, integer_edit_iff] at h
    obtain ⟨a, ha, b, hb, fa, hfa, fb, hfb, l, hl, _, _, h⟩ := h
    split at h
    · rename_i hf
      simp only [bind_success, integer_edit_iff] at h
      obtain ⟨w, hw, h⟩ := h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      simp only [bind_success, integer_edit_iff] at h
      obtain ⟨z, hz, _, hv, hc⟩ := h
      obtain ⟨q, o, hq, ho, hm, rfl⟩ := (controls_success _ _ _).mp hc
      have valid := (guard_success _).mp hv
      exact ⟨⟨ha, hb, hfa, hfb, hl, (selector_edit_iff ..).mp rfl,
        by simpa [hf] using And.intro hw hz, hq, ho, (selector_edit_iff ..).mp rfl⟩,
        valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1, hm⟩
    · rename_i hf
      obtain ⟨_, hv, hc⟩ := (bind_success ..).mp h
      obtain ⟨q, o, hq, ho, hm, rfl⟩ := (controls_success _ _ _).mp hc
      have valid := (guard_success _).mp hv
      exact ⟨⟨ha, hb, hfa, hfb, hl, (selector_edit_iff ..).mp rfl,
        by simp [not_ne_iff.mp hf], hq, ho, (selector_edit_iff ..).mp rfl⟩,
        valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1, hm⟩
  · rintro ⟨⟨ha, hb, hfa, hfb, hl, hf, hc, hq, ho, hm⟩, hi, hw, ht, hv, hmode⟩
    simp only [decodeArguments, (integer_edit_iff ..).mpr ha, (integer_edit_iff ..).mpr hb,
      (integer_edit_iff ..).mpr hfa, (integer_edit_iff ..).mpr hfb, (integer_edit_iff ..).mpr hl,
      (selector_edit_iff ..).mpr hf, bind_ok]
    rw [bind_success]
    refine ⟨(), (guard_success _).mpr ⟨hi, by simp [outputWidth], ht, Or.inr (by simp), Or.inl rfl⟩, ?_⟩
    split
    · rename_i hn
      rw [ite_eq_right hn] at hc
      have pos := (hv.resolve_left hn).1
      simp only [(integer_edit_iff ..).mpr hc.1, (integer_edit_iff ..).mpr hc.2,
        bind_ok, not_le.mpr pos, ↓reduceIte]
      rw [bind_success]
      refine ⟨(), (guard_success _).mpr ⟨hi, hw, ht, hv, Or.inl rfl⟩, (controls_success ..).mpr ?_⟩
      rw [(selector_edit_iff ..).mpr hm]
      exact ⟨_, _, hq, ho, hmode, rfl⟩
    · rename_i hn
      rw [ite_eq_left (not_ne_iff.mp hn)] at hc
      rw [← hc.1, ← hc.2, bind_success]
      refine ⟨(), (guard_success _).mpr ⟨hi, hw, ht, hv, Or.inl rfl⟩, (controls_success ..).mpr ?_⟩
      rw [(selector_edit_iff ..).mpr hm]
      exact ⟨_, _, hq, ho, hmode, rfl⟩

/-- Full precision never consults inactive width or binary point edits. -/
def activeParams (p : Params) : Params :=
  if p.fullPrecision = "on" then { p with nBitsC := 19, binPtC := 17 } else p

theorem decode_mask_arguments (p : Params) (h : Supported p) :
    decodeArguments (maskArguments p) = .ok (activeParams p) := by
  obtain ⟨hi, hw, hl, hm, hmode⟩ := h
  obtain ⟨qa, qb⟩ := popup_choices p.rounding p.overflow
  have bad : ¬ (p.mode ≠ "Addition" ∧ p.mode ≠ "Subtraction") := by tauto
  obtain ⟨wa, wb, fa, fb, ba, bb⟩ := hi
  by_cases hf : p.fullPrecision = "on"
  · simp [outputWidth, hf, integerBits, fractionalBits] at hw
    simp [bind_ok, decodeArguments, decodeControls, activeParams, maskArguments, integerEdit, textEdit, selectorEdit, getValue, maskInteger,
      guardPass, initializeFresh, outputWidth, integerBits, fractionalBits, hf, qa, qb, bad, not_lt.mpr hl, not_lt.mpr wa,
      not_lt.mpr wb, not_lt.mpr fa, not_lt.mpr fb, not_lt.mpr ba, not_lt.mpr bb, not_le.mpr hw]
  · simp [ManualValid, hf] at hm
    simp [outputWidth, hf] at hw
    simp [bind_ok, decodeArguments, decodeControls, activeParams, maskArguments, integerEdit, textEdit, selectorEdit, getValue, maskInteger,
      guardPass, initializeFresh, outputWidth, hf, qa, qb, bad, not_lt.mpr hl, not_lt.mpr wa,
      not_lt.mpr wb, not_lt.mpr fa, not_lt.mpr fb, not_lt.mpr ba, not_lt.mpr bb, not_lt.mpr hw,
      not_le.mpr hm.1, not_lt.mpr hm.2.1, not_lt.mpr hm.2.2]

/-- Raw mask information used by same_state to recheck empty values. None is
a failed block-scoped slResolve, distinct from a resolved empty array. -/
structure FieldInfo where
  raw : String
  evaluated : Bool
  edit : Bool
  resolved : Option MaskValue

def evalParam (f : FieldInfo) : Option MaskValue :=
  if f.raw = "" then some (.text "")
  else if !f.evaluated then some (.text f.raw)
  else if !f.edit then some (.text f.raw)
  else f.resolved

theorem eval_param_exact (f : FieldInfo) :
    evalParam f = if f.raw ≠ "" ∧ f.evaluated ∧ f.edit then f.resolved else some (.text f.raw) := by
  cases f with
  | mk s a b r => cases a <;> cases b <;> by_cases hs : s = "" <;> simp [evalParam, hs]

def isEmpty : MaskValue → Bool
  | .number .. | .logical _ => false
  | .text s => s == ""
  | .other _ shape _ | .cell shape _ => shape.contains 0

theorem empty_exact (v : MaskValue) :
    isEmpty v = true ↔ v = .text "" ∨
      (∃ c sh data, v = .other c sh data ∧ 0 ∈ sh) ∨
      (∃ sh items, v = .cell sh items ∧ 0 ∈ sh) := by
  cases v <;> simp [isEmpty]

def checkEmpty (info : String → FieldInfo) (args : Arguments) : Bool :=
  args.all fun (k, v) =>
    let f := info k
    if isEmpty v && f.evaluated && f.raw != "" then
      (evalParam f).any isEmpty
    else true

theorem check_empty_iff (info : String → FieldInfo) (args : Arguments) :
    checkEmpty info args = true ↔
      ∀ k v, (k, v) ∈ args → isEmpty v = true → (info k).evaluated = true →
        (info k).raw ≠ "" → (info k).edit = true ∧
          ∃ result, (info k).resolved = some result ∧ isEmpty result = true := by
  simp only [checkEmpty, List.all_eq_true, Prod.forall]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro v
  by_cases e : isEmpty v = true <;> by_cases a : (info k).evaluated = true <;>
    by_cases s : (info k).raw = "" <;> by_cases b : (info k).edit = true <;>
    simp [e, a, s, b, evalParam, Option.any_eq_true]
  simp [isEmpty, s]

structure UserData where
  state : Option Nat
  version : Option Nat
  snapshot : Option Arguments
  parameters : String → Option MaskValue
  persistent : Bool

/-- The legacy hash is arbitrary. An absent field or a read/comparison
exception misses. Snapshot equality checks ordering, shapes, classes and
nested values, including the default cell. -/
def cacheMatch (ud : UserData) (key : Arguments) (hash : Arguments → Nat) : Bool :=
  ud.version == some 3 && ud.state == some (hash key) && decide (ud.snapshot = some key)

theorem cache_match_iff (ud : UserData) (key : Arguments) (hash : Arguments → Nat) :
    cacheMatch ud key hash = true ↔
      ud.version = some 3 ∧ ud.state = some (hash key) ∧ ud.snapshot = some key := by
  simp [cacheMatch, and_assoc]

def savedParams (args : Arguments) (k : String) : Option MaskValue :=
  args.foldl (fun old e => if e.1 = k then some e.2 else old) none

/-- save_state uses setfield in order. The last occurrence wins, even
though get_var reads the first occurrence of the same name. -/
theorem saved_params_exact (args : Arguments) (k : String) :
    savedParams args k = (args.reverse.find? (fun e => e.1 == k)).map Prod.snd := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    unfold savedParams at *
    by_cases h : e.1 = k <;> simp [List.foldl_append, h, ih]

def saveState (key : Arguments) (hash : Arguments → Nat) (lib : Bool) : UserData :=
  if lib then ⟨none, none, none, savedParams key, true⟩
  else ⟨some (hash key), some 3, some key, savedParams key, true⟩

theorem save_exact (key : Arguments) (hash : Arguments → Nat) (lib : Bool) :
    let saved := saveState key hash lib
    saved.persistent = true ∧
    (∀ k, saved.parameters k = (key.reverse.find? (fun e => e.1 == k)).map Prod.snd) ∧
    (if lib then saved.state = none ∧ saved.version = none ∧ saved.snapshot = none
     else saved.state = some (hash key) ∧ saved.version = some 3 ∧ saved.snapshot = some key) ∧
    ∀ next, cacheMatch saved next hash = true ↔ lib = false ∧ next = key := by
  cases lib <;> simp [saveState, saved_params_exact, cache_match_iff]
  intro next
  constructor
  · exact fun h => h.2.symm
  · rintro rfl
    exact ⟨rfl, rfl⟩

inductive DrawStatus where
  | invalid (error : FrontError)
  | emptyError | hit | maskMismatch | mungeFailure
  | childFailure (index : Fin 9)
  | complete (config : Config)

structure DrawResult where
  status : DrawStatus
  data : UserData
  writes : List String

def childOrder : List String :=
  ["realign_a_re", "realign_a_im", "realign_b_re", "realign_b_im", "alumode",
   "reinterp_c_re", "reinterp_c_im", "cast_c_re", "cast_c_im"]

structure Environment where
  info : String → FieldInfo
  hash : Arguments → Nat
  maskMatches : Bool
  libraryBlock : Bool
  mungeFails : Bool
  failedChild : Option (Fin 9)

def redraw (args : Arguments) (ud : UserData) (env : Environment) : DrawResult :=
  let key := drawingKey args
  match decodeArguments args with
  | .error e => ⟨.invalid e, ud, []⟩
  | .ok p =>
    if !checkEmpty env.info key then ⟨.emptyError, ud, []⟩
    else if cacheMatch ud key env.hash then ⟨.hit, ud, []⟩
    else if !env.maskMatches then ⟨.maskMismatch, ud, []⟩
    else if !env.libraryBlock && env.mungeFails then ⟨.mungeFailure, ud, []⟩
    else
      let invalidated := { ud with state := none }
      match env.failedChild with
      | some i => ⟨.childFailure i, invalidated, childOrder.take i.val⟩
      | none => ⟨.complete (resolvedValues p), saveState key env.hash env.libraryBlock, childOrder⟩

theorem invalid_before_hit (args : Arguments) (ud : UserData) (env : Environment) (e : FrontError)
    (h : decodeArguments args = .error e) :
    redraw args ud env = ⟨.invalid e, ud, []⟩ := by simp [redraw, h]

/-- Exactly the preconditions for reaching the first active output edit.
No requirements on controls, output fields, cache contents or drawing state. -/
def ManualInputs (args : Arguments) : Prop :=
  (∃ a b fa fb latency, IntegerField args "n_bits_a" a ∧ IntegerField args "n_bits_b" b ∧
    IntegerField args "bin_pt_a" fa ∧ IntegerField args "bin_pt_b" fb ∧
    IntegerField args "cast_latency" latency ∧ 1 ≤ a ∧ 1 ≤ b ∧
    0 ≤ fa ∧ 0 ≤ fb ∧ fa ≤ a ∧ fb ≤ b ∧ 0 ≤ latency) ∧
  ¬ (FirstEdit args "full_precision" (.text "on") ∨
     FirstEdit args "full_precision" (.cell [1, 1] [.text "on"]))

theorem manual_edit_rejections (args : Arguments) (h : ManualInputs args)
    (ud : UserData) (env : Environment) :
    let reject := fun e => redraw args ud env = ⟨.invalid e, ud, []⟩
    ((¬ ∃ w, IntegerField args "n_bits_c" w) → reject (.integer "n_bits_c")) ∧
    ∀ w, IntegerField args "n_bits_c" w →
      (w ≤ 0 → reject (.validation .outputWidthNonpositive)) ∧
      (0 < w →
        ((¬ ∃ z, IntegerField args "bin_pt_c" z) → reject (.integer "bin_pt_c")) ∧
        ∀ z, IntegerField args "bin_pt_c" z →
          ((z < 0 ∨ w < z) → reject (.validation .outputBpInvalid)) ∧
          (0 ≤ z → z ≤ w → 24 < w → reject (.validation .outputTooWide))) := by
  obtain ⟨⟨a, b, fa, fb, l, ha, hb, hfa, hfb, hl, wa, wb, za, zb, ba, bb, ht⟩, hf⟩ := h
  have hn : selectorEdit args "full_precision" ≠ "on" := mt (strcmp_iff args "full_precision" "on" (by decide)).mp hf
  have base : guardPass {
      nBitsA := a, nBitsB := b, binPtA := fa, binPtB := fb,
      castLatency := l, fullPrecision := "off" } = .ok () :=
    (guard_success _).mpr ⟨⟨wa, wb, za, zb, ba, bb⟩, by simp [outputWidth], ht, Or.inr (by simp), Or.inl rfl⟩
  have stop (e : FrontError) (he : decodeArguments args = .error e) :=
    invalid_before_hit args ud env e he
  simp only [decodeArguments, (integer_edit_iff ..).mpr ha, (integer_edit_iff ..).mpr hb,
    (integer_edit_iff ..).mpr hfa, (integer_edit_iff ..).mpr hfb, (integer_edit_iff ..).mpr hl,
    bind_ok, base, ite_eq_left hn] at stop
  constructor
  · intro bad
    apply stop
    rw [(integer_edit_rejected ..).mpr bad]
    rfl
  intro w hw
  simp only [(integer_edit_iff ..).mpr hw, bind_ok] at stop
  constructor
  · intro bad
    apply stop
    rw [ite_eq_left bad]
    rfl
  intro pos
  rw [ite_eq_right (not_le.mpr pos)] at stop
  constructor
  · intro bad
    apply stop
    rw [(integer_edit_rejected ..).mpr bad]
    rfl
  intro z hz
  simp only [(integer_edit_iff ..).mpr hz, bind_ok, guardPass, initializeFresh, outputWidth,
    ne_eq, hn, not_false_eq_true, not_lt.mpr ht, not_lt.mpr wa, not_lt.mpr wb, not_lt.mpr za, not_lt.mpr zb,
    not_lt.mpr ba, not_lt.mpr bb, not_le.mpr pos, ↓reduceIte, true_and, and_false] at stop
  constructor
  · intro bad
    apply stop
    rw [ite_eq_left bad]
    rfl
  · intro lo hi wide
    apply stop
    rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr lo, not_lt.mpr hi⟩), ite_eq_left wide]
    rfl

theorem redraw_hit_iff (args : Arguments) (ud : UserData) (env : Environment) :
    (redraw args ud env).status = .hit ↔
      (∃ p, decodeArguments args = .ok p) ∧ checkEmpty env.info (drawingKey args) = true ∧
      ud.version = some 3 ∧ ud.state = some (env.hash (drawingKey args)) ∧
      ud.snapshot = some (drawingKey args) := by
  rw [← cache_match_iff]
  cases hv : decodeArguments args with
  | error => simp [redraw, hv]
  | ok p =>
    cases he : checkEmpty env.info (drawingKey args) <;>
      cases hm : cacheMatch ud (drawingKey args) env.hash <;> simp [redraw, hv, he, hm]
    split_ifs <;> cases env.failedChild <;> simp

/-- A failing write leaves all earlier writes visible and the old parameter
map intact. Even a request for the old key must retry. -/
theorem failed_child_retry (args : Arguments) (ud : UserData) (env : Environment) (p : Params)
    (i : Fin 9) (hv : decodeArguments args = .ok p) (he : checkEmpty env.info (drawingKey args))
    (hm : cacheMatch ud (drawingKey args) env.hash = false) (ht : env.maskMatches)
    (hg : env.libraryBlock ∨ env.mungeFails = false) (hi : env.failedChild = some i) :
    let r := redraw args ud env
    r.status = .childFailure i ∧ r.data = { ud with state := none } ∧
    r.writes = ["realign_a_re", "realign_a_im", "realign_b_re", "realign_b_im", "alumode",
      "reinterp_c_re", "reinterp_c_im", "cast_c_re", "cast_c_im"].take i.val ∧
    ∀ next hash, cacheMatch r.data next hash = false := by
  rcases hg with h | h <;> simp [redraw, hv, he, hm, ht, h, hi, childOrder] <;> simp [cacheMatch]

theorem successful_redraw (args : Arguments) (ud : UserData) (env : Environment) (p : Params)
    (hv : decodeArguments args = .ok p) (he : checkEmpty env.info (drawingKey args))
    (hm : cacheMatch ud (drawingKey args) env.hash = false) (ht : env.maskMatches)
    (hg : env.libraryBlock ∨ env.mungeFails = false) (hi : env.failedChild = none) :
    redraw args ud env = ⟨.complete (resolvedValues p), saveState (drawingKey args) env.hash env.libraryBlock,
      ["realign_a_re", "realign_a_im", "realign_b_re", "realign_b_im", "alumode",
       "reinterp_c_re", "reinterp_c_im", "cast_c_re", "cast_c_im"]⟩ := by
  rcases hg with h | h <;> simp [redraw, hv, he, hm, ht, h, hi, childOrder]

theorem redraw_stops (args : Arguments) (ud : UserData) (env : Environment) (p : Params)
    (hv : decodeArguments args = .ok p) :
    let key := drawingKey args
    (checkEmpty env.info key = false → redraw args ud env = ⟨.emptyError, ud, []⟩) ∧
    (checkEmpty env.info key → cacheMatch ud key env.hash →
      redraw args ud env = ⟨.hit, ud, []⟩) ∧
    (checkEmpty env.info key → cacheMatch ud key env.hash = false →
      env.maskMatches = false → redraw args ud env = ⟨.maskMismatch, ud, []⟩) ∧
    (checkEmpty env.info key → cacheMatch ud key env.hash = false →
      env.maskMatches → env.libraryBlock = false → env.mungeFails →
      redraw args ud env = ⟨.mungeFailure, ud, []⟩) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [redraw]

theorem invalid_edits :
    decodeArguments [("bin_pt_a", .number "int8" (-1))] =
      .error (.validation .inputABpNegative) ∧
    decodeArguments [("cast_latency", .other "double" [1, 2] "[0 1]")] =
      .error (.integer "cast_latency") ∧
    decodeArguments [("full_precision", .text "off"), ("n_bits_c", .logical false)] =
      .error (.validation .outputWidthNonpositive) ∧
    decodeArguments [("quantization", .text "Round")] = .error .quantization ∧
    decodeArguments [("overflow", .text "bogus")] = .error .overflow ∧
    decodeArguments [("mode", .text "Add")] = .error (.validation .invalidMode) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem typed_collision_misses (hash : Arguments → Nat) (a b : Arguments) (h : a ≠ b) :
    cacheMatch (saveState (drawingKey a) hash false) (drawingKey b) hash = false := by
  simp [saveState, cacheMatch, drawingKey, h]

/-- A validated mask miss returns exactly the Config used by the graph.
Inactive edits are absent from the arithmetic, but retained in the saved key. -/
theorem mask_redraw_config (p : Params) (h : Supported p) (ud : UserData) (env : Environment)
    (he : checkEmpty env.info (drawingKey (maskArguments p)))
    (hm : cacheMatch ud (drawingKey (maskArguments p)) env.hash = false) (ht : env.maskMatches)
    (hg : env.libraryBlock ∨ env.mungeFails = false) (hi : env.failedChild = none) :
    (redraw (maskArguments p) ud env).status = .complete (resolvedValues p) ∧
    resolve p = .ok (resolvedValues p) := by
  rw [successful_redraw _ _ _ _ (decode_mask_arguments p h) he hm ht hg hi]
  refine ⟨?_, (resolve_success_iff _ _).mpr ⟨h, rfl⟩⟩
  by_cases hf : p.fullPrecision = "on"
  · simp [activeParams, hf, resolvedValues, outputWidth, outputBp, temporaryBp, integerBits, fractionalBits]
  · simp [activeParams, hf]

theorem mask_literals :
    parseRounding "Truncate" = some .truncate ∧
    parseRounding "Round  (unbiased: +/- Inf)" = some .roundInf ∧
    parseRounding "Round  (unbiased: Even Values)" = some .roundEven ∧
    parseOverflow "Wrap" = some .wrap ∧ parseOverflow "Saturate" = some .saturate ∧
    parseOverflow "Flag as error" = some .flagError ∧
    parseRounding "tru" = some .truncate ∧ parseOverflow "SAT" = some .saturate ∧
    parseRounding "Round" = none := by decide

theorem default_decode : decodeArguments [] = .ok ({} : Params) := by rfl

theorem inactive_edits_ignored (a b : MaskValue) :
    decodeArguments [("n_bits_c", a), ("bin_pt_c", b)] = .ok ({} : Params) := by
  simp [decodeArguments, decodeControls, getValue, integerEdit, textEdit, selectorEdit, maskDefaults, maskInteger, bind_ok]
  rfl

theorem duplicate_edits (x : MaskValue) :
    decodeArguments [("note", .text "cast_latency"), ("cast_latency", .logical true),
      ("cast_latency", x)] = .ok ({ castLatency := 1 } : Params) := by
  simp [decodeArguments, decodeControls, getValue, integerEdit, textEdit, selectorEdit, maskDefaults, maskInteger, bind_ok]
  rfl

end Casper.CaddsubDsp48e
