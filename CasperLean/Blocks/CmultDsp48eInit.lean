import CasperLean.Blocks.CmultDsp48eProofs

/-! Evaluated MATLAB edits and the initializer's UserData protocol.
Values at this boundary have already been evaluated in the caller's class.
The token on a rejected value retains its class, shape and payload identity.
The two popup arguments are literal strings on the saved mask. -/
namespace Casper.CmultDsp48e

inductive NumericClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq, Repr

inductive MaskValue where
  | number (cls : NumericClass) (value : Int)
  | logical (value : Bool)
  | text (value : String)
  | stringScalar (value : String)
  | cellText (value : String)
  | empty (token : String)
  | invalid (token : String)
  deriving DecidableEq, Repr

def strcmpOn : MaskValue → Bool
  | .text s | .stringScalar s | .cellText s => s == "on"
  | _ => false

theorem scalar_cell_strcmp (s : String) :
    strcmpOn (.cellText s) = true ↔ s = "on" := by simp [strcmpOn]

/-- Integer to binary64, nearest with ties to even. The argument is a
finite integral scalar in its original class. Already integral single and
double values are exactly representable. -/
def doubleInteger (z : Int) : Int :=
  let step : Int := (2 ^ (z.natAbs.log2 - 52) : Nat)
  nearest true z step * step

theorem exact_small_double (z : Int) (h : z.natAbs.log2 ≤ 52) :
    doubleInteger z = z := by
  simp [doubleInteger, Nat.sub_eq_zero_of_le h, nearest]

def maskInteger : MaskValue → Option Int
  | .logical b => some (if b then 1 else 0)
  | .number _ z => some (doubleInteger z)
  | _ => none

theorem typed_integer (cls : NumericClass) (z : Int) :
    maskInteger (.number cls z) = some (doubleInteger z) := rfl

theorem active_integer_domain (v : MaskValue) :
    (maskInteger v).isSome = true ↔
      (∃ cls z, v = .number cls z) ∨ (∃ b, v = .logical b) := by
  cases v <;> simp [maskInteger]

def annotationLatency (r : Config) : Int := doubleInteger (4 + r.castLatency)

theorem typed_latency_examples :
    maskInteger (.number .int8 125) = some 125 ∧
    annotationLatency { castLatency := 125 } = 129 ∧
    maskInteger (.number .uint64 9007199254740993) = some 9007199254740992 ∧
    maskInteger (.number .uint64 9007199254740995) = some 9007199254740996 ∧
    maskInteger (.cellText "1") = none := by decide

abbrev Arguments := List (String × MaskValue)

def initDefaults : Arguments :=
  [("n_bits_a", .number .double 18), ("bin_pt_a", .number .double 17),
   ("n_bits_b", .number .double 18), ("bin_pt_b", .number .double 17),
   ("conjugated", .text "off"), ("full_precision", .text "on"),
   ("n_bits_c", .number .double 37), ("bin_pt_c", .number .double 34),
   ("quantization", .text "Truncate"), ("overflow", .text "Wrap"),
   ("cast_latency", .number .double 0), ("draw_version", .number .double 3)]

def getVar (a : Arguments) (k : String) : MaskValue :=
  (a.lookup k).getD ((initDefaults.lookup k).getD (.invalid "NaN"))

theorem first_key_wins (a : Arguments) (k : String) (v : MaskValue) :
    getVar ((k, v) :: a) k = v := by simp [getVar]

theorem values_are_not_keys (a : Arguments) (k t : String) (v : MaskValue) (h : k ≠ t) :
    getVar ((t, v) :: a) k = getVar a k := by simp [getVar, List.lookup, show (k == t) = false from by simp [h]]

def checkedEdit (v : MaskValue) (key : String) : Except String Int :=
  match maskInteger v with
  | none => .error key
  | some z => .ok z

def readEdit (a : Arguments) (key : String) : Except String Int :=
  checkedEdit (getVar a key) key

def popupText : MaskValue → String
  | .text s | .stringScalar s => s
  | _ => ""

def readCommon (a : Arguments) : Except String Config := do
  let aw ← readEdit a "n_bits_a"
  let bw ← readEdit a "n_bits_b"
  let ap ← readEdit a "bin_pt_a"
  let bp ← readEdit a "bin_pt_b"
  let d ← readEdit a "cast_latency"
  if d < 0 then throw "cast_latency"
  return {
    aWidth := aw, bWidth := bw, aBP := ap, bBP := bp, castLatency := d,
    fullPrecision := if strcmpOn (getVar a "full_precision") then "on" else "off",
    conjugated := if strcmpOn (getVar a "conjugated") then "on" else "off",
    quantization := popupText (getVar a "quantization"), overflow := popupText (getVar a "overflow") }

/-- Read C only after the common range checks. Its inactive placeholders
in Config never participate in shape, conversion or the UserData snapshot. -/
def readOutput (r : Config) (a : Arguments) : Except String Config := do
  if r.fullPrecision = "on" then return r
  let w ← readEdit a "n_bits_c"
  let b ← readEdit a "bin_pt_c"
  return { r with cWidth := w, cBP := b }

theorem full_edits_bypass (r : Config) (hf : r.fullPrecision = "on") (a : Arguments) :
    readOutput r a = .ok r ∧ (sourceCheck r = none ↔ InputsAccepted r) :=
  ⟨by simp [readOutput, hf]; rfl, full_precision_accepts r hf⟩

theorem custom_edits_required (r : Config) (hf : r.fullPrecision ≠ "on") (a : Arguments) :
    readOutput r a = (do
      let w ← readEdit a "n_bits_c"
      let b ← readEdit a "bin_pt_c"
      return { r with cWidth := w, cBP := b }) := by simp [readOutput, hf]

def activeArgs (full : Bool) (a : Arguments) : Arguments :=
  if full then a.filter (fun kv => kv.1 != "n_bits_c" && kv.1 != "bin_pt_c") else a

structure DrawingKey where
  defaults : Arguments
  args : Arguments
  deriving DecidableEq, Repr

def stateArgs (full : Bool) (a : Arguments) : DrawingKey :=
  ⟨initDefaults, activeArgs full a⟩

theorem inactive_key (before after : Arguments) (w b : MaskValue) :
    stateArgs true (before ++ [("n_bits_c", w), ("bin_pt_c", b)] ++ after) =
    stateArgs true (before ++ after) := by
  simp [stateArgs, activeArgs, List.filter_append]

def retained (a old : Arguments) (k : String) : MaskValue :=
  let fallback := (old.lookup k).getD (getVar [] k)
  match a.lookup k with
  | none | some (.empty _) | some (.text "") => fallback
  | some v => v

def savedParameters (full : Bool) (a old : Arguments) : Arguments :=
  if full then activeArgs true a ++
    [("n_bits_c", retained a old "n_bits_c"), ("bin_pt_c", retained a old "bin_pt_c")]
  else a

theorem empty_fallback (old a : Arguments) (k token : String) :
    retained ((k, .empty token) :: a) old k = (old.lookup k).getD (getVar [] k) := by
  simp [retained]

structure UserData where
  state : Option Nat := none
  version : Option Nat := none
  snapshot : Option DrawingKey := none
  parameters : Option Arguments := none
  deriving DecidableEq, Repr

/-- A hash collision alone is insufficient. Typed equality includes the
ordered values and class tags in the nested defaults and argument cells. -/
def sameState (ud : UserData) (key : DrawingKey) (hash : Nat) : Bool :=
  decide (ud.version = some 3 ∧ ud.state = some hash ∧ ud.snapshot = some key)

theorem cache_hit_iff (ud : UserData) (key : DrawingKey) (hash : Nat) :
    sameState ud key hash = true ↔
    ud.version = some 3 ∧ ud.state = some hash ∧ ud.snapshot = some key := by
  simp [sameState]

def saveDrawing (library full : Bool) (key : DrawingKey) (hash : Nat)
    (params : Arguments) : UserData :=
  { state := if library then none else some hash,
    version := if library || full then none else some 3,
    snapshot := if library || full then none else some key,
    parameters := some params }

theorem full_save_misses (library : Bool) (key nextKey : DrawingKey) (hash nextHash : Nat)
    (params : Arguments) :
    sameState (saveDrawing library true key hash params) nextKey nextHash = false := by
  simp [sameState, saveDrawing]

theorem custom_save_reuses (key : DrawingKey) (hash : Nat) (params : Arguments) :
    sameState (saveDrawing false false key hash params) key hash = true := by
  simp [sameState, saveDrawing]

theorem changed_key_misses (key nextKey : DrawingKey) (h : nextKey ≠ key)
    (hash : Nat) (params : Arguments) :
    sameState (saveDrawing false false key hash params) nextKey hash = false := by
  simp [sameState, saveDrawing, Ne.symm h]

inductive Action where
  | wrongMask | invalidEdit (name : String) | diagnostic (reason : SourceError)
  | cached | failedUpdate | redrawn (c : Cfg)
  deriving DecidableEq, Repr

/-- Hashing, isequaln for the optional full-hit parameter refresh, and
successful completion of all child writes are environmental observations. -/
structure Environment where
  ud : UserData
  rightMask : Bool
  library : Bool
  hash : DrawingKey → Nat
  equalParams : Arguments → Arguments → Bool
  writesSucceed : Bool

def updateDrawing (env : Environment) (a : Arguments) (c : Cfg) : Action × UserData :=
  let key := stateArgs c.fullPrecision a
  let hash := env.hash key
  let params := savedParameters c.fullPrecision a (env.ud.parameters.getD [])
  if sameState env.ud key hash then
    if c.fullPrecision && !(env.ud.parameters.any (fun old => env.equalParams old params)) then
      (.cached, { env.ud with parameters := some params })
    else (.cached, env.ud)
  else
    let cleared := { env.ud with state := none }
    if env.writesSucceed then
      (.redrawn c, saveDrawing env.library c.fullPrecision key hash params)
    else (.failedUpdate, cleared)

theorem failed_write_invalidates (env : Environment) (a : Arguments) (c : Cfg)
    (hf : (updateDrawing env a c).1 = .failedUpdate) (key : DrawingKey) (hash : Nat) :
    sameState (updateDrawing env a c).2 key hash = false := by
  unfold updateDrawing at *
  dsimp only at *
  split at hf <;> split at hf <;> try contradiction
  rename_i hmiss hfail
  rw [ite_eq_right hmiss, ite_eq_right hfail]
  simp [sameState]

def initializeMask (env : Environment) (a : Arguments) : Action × UserData :=
  if !env.rightMask then (.wrongMask, env.ud)
  else match readCommon a with
    | .error k => (.invalidEdit k, env.ud)
    | .ok r => match inputCheck r with
      | some e => (.diagnostic e, env.ud)
      | none => match readOutput r a with
        | .error k => (.invalidEdit k, env.ud)
        | .ok v => match sourceCheck v with
          | some e => (.diagnostic e, env.ud)
          | none => updateDrawing env a (resolved v)

theorem full_mask_active_only (env : Environment) (a : Arguments) (r : Config)
    (hm : env.rightMask = true) (hr : readCommon a = .ok r)
    (hf : r.fullPrecision = "on") (hi : InputsAccepted r) :
    initializeMask env a = updateDrawing env a (resolved r) ∧ Valid (resolved r) := by
  have hs := (full_precision_accepts r hf).mpr hi
  exact ⟨by simp [initializeMask, hm, hr, (inputs_accepted_iff r).mpr hi,
    (full_edits_bypass r hf a).1, hs], (configuration_coverage r ((source_acceptance_iff r).mp hs)).2⟩

theorem bad_edit_preserves_cache (env : Environment) (a : Arguments) (key : String)
    (hm : env.rightMask = true) (he : readCommon a = .error key) :
    initializeMask env a = (.invalidEdit key, env.ud) := by
  simp [initializeMask, hm, he]

theorem cell_full_example (w b : MaskValue) :
    readCommon [("full_precision", .cellText "on"), ("conjugated", .cellText "on"),
      ("n_bits_c", w), ("bin_pt_c", b), ("cast_latency", .number .int8 125)] =
      .ok { conjugated := "on", castLatency := 125 } := rfl

/-- The exact mask binding in order. -/
def maskCall (aw ap bw bp conj full w b : MaskValue) (q o : String) (d : MaskValue) : Arguments :=
  [("n_bits_a", aw), ("bin_pt_a", ap), ("n_bits_b", bw), ("bin_pt_b", bp),
   ("conjugated", conj), ("full_precision", full), ("n_bits_c", w), ("bin_pt_c", b),
   ("quantization", .text q), ("overflow", .text o), ("cast_latency", d)]

theorem mask_binding (aw ap bw bp conj full w b d : MaskValue) (q o : String) :
    let a := maskCall aw ap bw bp conj full w b q o d
    readCommon a = (do
      let x ← checkedEdit aw "n_bits_a"
      let y ← checkedEdit bw "n_bits_b"
      let u ← checkedEdit ap "bin_pt_a"
      let v ← checkedEdit bp "bin_pt_b"
      let l ← checkedEdit d "cast_latency"
      if l < 0 then throw "cast_latency"
      return {
        aWidth := x, bWidth := y, aBP := u, bBP := v, castLatency := l,
        fullPrecision := if strcmpOn full then "on" else "off",
        conjugated := if strcmpOn conj then "on" else "off",
        quantization := q, overflow := o }) ∧
    getVar a "n_bits_c" = w ∧ getVar a "bin_pt_c" = b := by
  exact ⟨rfl, rfl, rfl⟩

theorem redraw_contract (env : Environment) (a : Arguments) (c : Cfg)
    (hm : sameState env.ud (stateArgs c.fullPrecision a) (env.hash (stateArgs c.fullPrecision a)) = false)
    (hw : env.writesSucceed = true) :
    updateDrawing env a c = (.redrawn c,
      saveDrawing env.library c.fullPrecision (stateArgs c.fullPrecision a)
        (env.hash (stateArgs c.fullPrecision a))
        (savedParameters c.fullPrecision a (env.ud.parameters.getD []))) := by
  simp [updateDrawing, hm, hw]

theorem custom_mask_active (env : Environment) (a : Arguments) (r : Config) (w b : Int)
    (hm : env.rightMask = true) (hr : readCommon a = .ok r)
    (hf : r.fullPrecision ≠ "on") (hi : InputsAccepted r)
    (hw : readEdit a "n_bits_c" = .ok w) (hb : readEdit a "bin_pt_c" = .ok b) :
    let v := { r with cWidth := w, cBP := b }
    initializeMask env a =
      match customCheck v with
      | some e => (.diagnostic e, env.ud)
      | none => updateDrawing env a (resolved v) := by
  have hc := (inputs_accepted_iff r).mpr hi
  have hc' : inputCheck { r with cWidth := w, cBP := b } = none := hc
  simp [initializeMask, hm, hr, hc, custom_edits_required r hf a, hw, hb,
    Except.bind, Bind.bind, Pure.pure, Except.pure, sourceCheck, hc', hf]

theorem edit_success_iff (v : MaskValue) (key : String) (z : Int) :
    checkedEdit v key = .ok z ↔ maskInteger v = some z := by
  cases he : maskInteger v <;> simp [checkedEdit, he]

theorem custom_read_iff (r : Config) (hf : r.fullPrecision ≠ "on") (a : Arguments)
    (w b : Int) :
    readOutput r a = .ok { r with cWidth := w, cBP := b } ↔
    maskInteger (getVar a "n_bits_c") = some w ∧ maskInteger (getVar a "bin_pt_c") = some b := by
  rw [custom_edits_required r hf, ← edit_success_iff _ "n_bits_c", ← edit_success_iff _ "bin_pt_c"]
  unfold readEdit
  cases checkedEdit (getVar a "n_bits_c") "n_bits_c" <;>
    cases checkedEdit (getVar a "bin_pt_c") "bin_pt_c" <;>
    simp [Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem update_redraw_config (env : Environment) (a : Arguments) (c v : Cfg)
    (h : (updateDrawing env a c).1 = .redrawn v) : c = v := by
  unfold updateDrawing at h
  dsimp only at h
  split at h <;> split at h <;> simp_all

theorem redraw_valid (env : Environment) (a : Arguments) (c : Cfg)
    (hr : (initializeMask env a).1 = .redrawn c) : Valid c := by
  unfold initializeMask at hr
  split at hr
  · contradiction
  split at hr
  · contradiction
  split at hr
  · contradiction
  split at hr
  · contradiction
  split at hr
  · contradiction
  rename_i v _ _ hs
  rw [← update_redraw_config env a (resolved v) c hr]
  exact (configuration_coverage v ((source_acceptance_iff v).mp hs)).2

/-- A successful typed redraw provides the configuration used by the
independent clocked refinement and both physical cast profiles. -/
theorem redraw_delivery (env : Environment) (a : Arguments) (c : Cfg)
    (hr : (initializeMask env a).1 = .redrawn c) (x : Nat → Inputs) (t : Nat) :
    run c x t = spec c x t ∧
    generatedParameter c "cast_c_re" "quantization" = some (castQuantization c) ∧
    generatedParameter c "cast_c_im" "quantization" = some (castQuantization c) ∧
    generatedParameter c "cast_c_re" "overflow" = some (castOverflow c) ∧
    generatedParameter c "cast_c_im" "overflow" = some (castOverflow c) := by
  obtain ⟨q1, q2, o1, o2, _⟩ := generated_cast_modes c
  exact ⟨run_contract c (redraw_valid env a c hr) x t, q1, q2, o1, o2⟩

/- The adapter contracts below specify the accepted representations, arithmetic,
field order and cache transitions separately from their consumers. -/

theorem strcmp_on_iff (v : MaskValue) :
    strcmpOn v = true ↔
      v = .text "on" ∨ v = .stringScalar "on" ∨ v = .cellText "on" := by
  cases v <;> simp [strcmpOn]

theorem popup_text_exact (v : MaskValue) :
    popupText v = (match v with
      | .text s | .stringScalar s => s
      | _ => "") := by
  cases v <;> rfl

theorem logical_edit (b : Bool) (k : String) :
    maskInteger (.logical b) = some (if b then 1 else 0) ∧
    checkedEdit (.logical b) k = .ok (if b then 1 else 0) := by
  cases b <;> exact ⟨rfl, rfl⟩

theorem logical_latency (b : Bool) :
    readCommon [("cast_latency", .logical b)] =
      .ok { castLatency := if b then 1 else 0 } := by
  cases b <;> rfl

/-- Integer binary64 grid, including negative ties. Use the lower quotient
unless the residue exceeds a half step or ties with an odd quotient. -/
theorem binary64_grid (z : Int) :
    let d : Int := (2 ^ (z.natAbs.log2 - 52) : Nat)
    let q := z / d
    let r := z % d
    doubleInteger z =
      (if 2 * r > d ∨ (2 * r = d ∧ q % 2 ≠ 0) then q + 1 else q) * d := by
  simp only [doubleInteger, nearest, beq_iff_eq, ite_true]
  congr 1
  split <;> split <;> first | rfl | omega | (split <;> omega)

theorem annotation_rounding (r : Config) :
    let z := 4 + r.castLatency
    let d : Int := (2 ^ (z.natAbs.log2 - 52) : Nat)
    let q := z / d
    annotationLatency r =
      (if 2 * (z % d) > d ∨ (2 * (z % d) = d ∧ q % 2 ≠ 0) then q + 1 else q) * d :=
  binary64_grid (4 + r.castLatency)

/-- At 2^55 the representable latencies are eight apart. Both latencies
below are already exact doubles. Adding four selects opposite tie directions. -/
theorem annotation_half_steps :
    annotationLatency { castLatency := 36028797018963968 } = 36028797018963968 ∧
    annotationLatency { castLatency := 36028797018963976 } = 36028797018963984 := by decide

theorem initializer_defaults_exact :
    initDefaults =
      [("n_bits_a", .number .double 18), ("bin_pt_a", .number .double 17),
       ("n_bits_b", .number .double 18), ("bin_pt_b", .number .double 17),
       ("conjugated", .text "off"), ("full_precision", .text "on"),
       ("n_bits_c", .number .double 37), ("bin_pt_c", .number .double 34),
       ("quantization", .text "Truncate"), ("overflow", .text "Wrap"),
       ("cast_latency", .number .double 0), ("draw_version", .number .double 3)] := rfl

theorem get_var_missing (a : Arguments) (key : String) (h : a.lookup key = none) :
    getVar a key = (initDefaults.lookup key).getD (.invalid "NaN") := by
  simp [getVar, h]

theorem edit_result (a : Arguments) (k : String) :
    readEdit a k = (match maskInteger (getVar a k) with
      | some z => .ok z
      | none => .error k) := by
  unfold readEdit checkedEdit
  cases maskInteger (getVar a k) <;> rfl

theorem mask_call_order (aw ap bw bp conj full w b d : MaskValue) (q o : String) :
    maskCall aw ap bw bp conj full w b q o d =
      [("n_bits_a", aw), ("bin_pt_a", ap), ("n_bits_b", bw), ("bin_pt_b", bp),
       ("conjugated", conj), ("full_precision", full), ("n_bits_c", w), ("bin_pt_c", b),
       ("quantization", .text q), ("overflow", .text o), ("cast_latency", d)] := rfl

/-- Includes partial calls using lookup defaults and every failure position. -/
theorem common_edit_order (a : Arguments) :
    readCommon a = (do
      let aw ← checkedEdit (getVar a "n_bits_a") "n_bits_a"
      let bw ← checkedEdit (getVar a "n_bits_b") "n_bits_b"
      let ap ← checkedEdit (getVar a "bin_pt_a") "bin_pt_a"
      let bp ← checkedEdit (getVar a "bin_pt_b") "bin_pt_b"
      let d ← checkedEdit (getVar a "cast_latency") "cast_latency"
      if d < 0 then throw "cast_latency"
      return {
        aWidth := aw, aBP := ap, bWidth := bw, bBP := bp, cWidth := 37, cBP := 34,
        castLatency := d, conjugated := if strcmpOn (getVar a "conjugated") then "on" else "off",
        fullPrecision := if strcmpOn (getVar a "full_precision") then "on" else "off",
        quantization := popupText (getVar a "quantization"), overflow := popupText (getVar a "overflow") }) := rfl

theorem state_args_exact (a : Arguments) :
    stateArgs false a = ⟨initDefaults, a⟩ ∧
    stateArgs true a = ⟨initDefaults, a.filter fun kv =>
      !(kv.1 == "n_bits_c" || kv.1 == "bin_pt_c")⟩ := by
  simp [stateArgs, activeArgs, bne]

theorem custom_key_injective (a b : Arguments) :
    stateArgs false a = stateArgs false b ↔ a = b := by
  rw [(state_args_exact a).1, (state_args_exact b).1]
  simp

theorem full_key_fields (aw ap bw bp conj full w b d : MaskValue) (q o : String) :
    stateArgs true (maskCall aw ap bw bp conj full w b q o d) =
      ⟨initDefaults, [("n_bits_a", aw), ("bin_pt_a", ap), ("n_bits_b", bw), ("bin_pt_b", bp),
       ("conjugated", conj), ("full_precision", full), ("quantization", .text q),
       ("overflow", .text o), ("cast_latency", d)]⟩ := rfl

/-- All three forms of absent input consult the prior field, including
an explicitly empty prior field, before resorting to the default. -/
theorem retained_fallback (a old : Arguments) (k : String)
    (h : a.lookup k = none ∨ a.lookup k = some (.text "") ∨
      ∃ token, a.lookup k = some (.empty token)) :
    retained a old k = (old.lookup k).getD ((initDefaults.lookup k).getD (.invalid "NaN")) := by
  rcases h with h | h | ⟨_, h⟩ <;> simp [retained, h, getVar]

theorem retained_supplied (a old : Arguments) (k : String) (v : MaskValue)
    (h : a.lookup k = some v) (ht : v ≠ .text "") (he : ∀ token, v ≠ .empty token) :
    retained a old k = v := by
  unfold retained
  rw [h]
  split <;> simp_all

theorem saved_fields (a old : Arguments) :
    savedParameters false a old = a ∧
    savedParameters true a old =
      (stateArgs true a).args ++ [("n_bits_c", retained a old "n_bits_c"),
        ("bin_pt_c", retained a old "bin_pt_c")] := ⟨rfl, rfl⟩

theorem retained_width_example :
    savedParameters true [("n_bits_c", .number .uint8 12)] [] =
      [("n_bits_c", .number .uint8 12), ("bin_pt_c", .number .double 34)] ∧
    retained [("n_bits_c", .text "")] [("n_bits_c", .number .uint8 12)] "n_bits_c" =
      .number .uint8 12 ∧ retained [] [] "n_bits_c" = .number .double 37 := by decide

theorem saved_userdata_exact (key : DrawingKey) (hash : Nat) (params : Arguments) :
    saveDrawing true true key hash params = ⟨none, none, none, some params⟩ ∧
    saveDrawing true false key hash params = ⟨none, none, none, some params⟩ ∧
    saveDrawing false true key hash params = ⟨some hash, none, none, some params⟩ ∧
    saveDrawing false false key hash params = ⟨some hash, some 3, some key, some params⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem update_cached_iff (env : Environment) (a : Arguments) (c : Cfg) :
    let key := stateArgs c.fullPrecision a
    (updateDrawing env a c).1 = .cached ↔
      env.ud.version = some 3 ∧ env.ud.state = some (env.hash key) ∧ env.ud.snapshot = some key := by
  dsimp only
  rw [← cache_hit_iff]
  unfold updateDrawing
  dsimp only
  split <;> split <;> simp_all

/-- This includes colliding hashes, arguments of different classes and
changes to any single field of a custom request. -/
theorem changed_custom_request (env : Environment) (a previous : Arguments) (c : Cfg)
    (hc : c.fullPrecision = false) (hs : env.ud.snapshot = some (stateArgs false previous))
    (hne : previous ≠ a) : (updateDrawing env a c).1 ≠ .cached := by
  intro h
  have hit := (update_cached_iff env a c).mp h
  simp [hc, hs, custom_key_injective, hne] at hit

theorem legacy_userdata_miss (env : Environment) (a : Arguments) (c : Cfg)
    (hv : env.ud.version = none) : (updateDrawing env a c).1 ≠ .cached := by
  intro h
  have hit := (update_cached_iff env a c).mp h
  simp [hv] at hit

theorem hit_parameters (env : Environment) (a : Arguments) (c : Cfg)
    (hh : sameState env.ud (stateArgs c.fullPrecision a) (env.hash (stateArgs c.fullPrecision a)) = true) :
    let params := savedParameters true a (env.ud.parameters.getD [])
    updateDrawing env a c = (.cached,
      if c.fullPrecision then
        match env.ud.parameters with
        | none => { env.ud with parameters := some params }
        | some old => if env.equalParams old params then env.ud else { env.ud with parameters := some params }
      else env.ud) := by
  simp only [updateDrawing, hh, ite_true]
  cases hc : c.fullPrecision <;> cases hp : env.ud.parameters <;> simp [Option.any]
  split <;> simp_all

theorem miss_failed (env : Environment) (a : Arguments) (c : Cfg)
    (hm : sameState env.ud (stateArgs c.fullPrecision a) (env.hash (stateArgs c.fullPrecision a)) = false)
    (hw : env.writesSucceed = false) :
    updateDrawing env a c = (.failedUpdate, { env.ud with state := none }) := by
  simp [updateDrawing, hm, hw]

theorem wrong_mask (env : Environment) (a : Arguments) (hm : env.rightMask = false) :
    initializeMask env a = (.wrongMask, env.ud) := by simp [initializeMask, hm]

theorem input_diagnostic (env : Environment) (a : Arguments) (r : Config) (e : SourceError)
    (hm : env.rightMask = true) (hr : readCommon a = .ok r) (hi : inputCheck r = some e) :
    initializeMask env a = (.diagnostic e, env.ud) := by simp [initializeMask, hm, hr, hi]

theorem custom_edit_failure (env : Environment) (a : Arguments) (r : Config) (key : String)
    (hm : env.rightMask = true) (hr : readCommon a = .ok r)
    (hi : InputsAccepted r) (he : readOutput r a = .error key) :
    initializeMask env a = (.invalidEdit key, env.ud) := by
  simp [initializeMask, hm, hr, (inputs_accepted_iff r).mpr hi, he]

theorem custom_error_order (env : Environment) (a : Arguments) (r : Config)
    (hm : env.rightMask = true) (hr : readCommon a = .ok r)
    (hi : InputsAccepted r) (hf : r.fullPrecision ≠ "on") :
    (maskInteger (getVar a "n_bits_c") = none →
      initializeMask env a = (.invalidEdit "n_bits_c", env.ud)) ∧
    (∀ w, maskInteger (getVar a "n_bits_c") = some w → maskInteger (getVar a "bin_pt_c") = none →
      initializeMask env a = (.invalidEdit "bin_pt_c", env.ud)) := by
  constructor
  · intro h
    apply custom_edit_failure env a r _ hm hr hi
    rw [custom_edits_required r hf, edit_result, h]
    rfl
  · intro w hw hb
    apply custom_edit_failure env a r _ hm hr hi
    rw [custom_edits_required r hf, edit_result, hw]
    change (do let b ← readEdit a "bin_pt_c"; return { r with cWidth := w, cBP := b }) = _
    rw [edit_result, hb]
    rfl

theorem char_full_empty_width (env : Environment) (hm : env.rightMask = true) (b : MaskValue) :
    let a : Arguments := [("full_precision", .text "on"), ("n_bits_c", .empty "[]"), ("bin_pt_c", b)]
    initializeMask env a = updateDrawing env a {} := by
  unfold initializeMask
  rw [hm]
  rfl

/-- Use a constant hash and an always-true parameter comparison. The
overflow edit must still reach the custom drawing. -/
theorem overflow_change_redraw :
    let prev : Arguments := [("full_precision", .text "off"), ("overflow", .text "Wrap")]
    let next : Arguments := [("full_precision", .text "off"), ("overflow", .text "Saturate")]
    let env : Environment :=
      ⟨saveDrawing false false (stateArgs false prev) 0 prev, true, false, fun _ => 0, fun _ _ => true, true⟩
    (initializeMask env next).1 = .redrawn { fullPrecision := false, overflow := "Saturate" } := by
  rfl

/-- MATLAB sprintf call after resolution. The input format contains a
literal backslash-n. Its expansion is performed by sprintf. -/
def annotationCall (c : Cfg) : String × List Int :=
  ("%d_%d * %d_%d ==> %d_%d\\nLatency=%d",
    [c.aWidth, c.aBP, c.bWidth, c.bBP, outWidth c, outBP c, annotationLatency (raw c)])

/-- Fix all seven arguments, including full/custom shape selection, and
distinguish the rounded annotation from the mathematical clock count. -/
theorem annotation_arguments (c : Cfg) :
    annotationCall c =
      ("%d_%d * %d_%d ==> %d_%d\\nLatency=%d",
        [(c.aWidth : Int), (c.aBP : Int), (c.bWidth : Int), (c.bBP : Int),
         ↑(if c.fullPrecision then c.aWidth + c.bWidth + 1 else c.cWidth),
         ↑(if c.fullPrecision then c.aBP + c.bBP else c.cBP),
         doubleInteger (4 + (c.castLatency : Int))]) := rfl

theorem annotation_examples :
    annotationCall {} = ("%d_%d * %d_%d ==> %d_%d\\nLatency=%d", [18, 17, 18, 17, 37, 34, 4]) ∧
    annotationCall {
        aWidth := 25, aBP := 5, bWidth := 9, bBP := 1, fullPrecision := false,
        cWidth := 12, cBP := 3, castLatency := 36028797018963976 } =
      ("%d_%d * %d_%d ==> %d_%d\\nLatency=%d", [25, 5, 9, 1, 12, 3, 36028797018963984]) := by decide

/-- Even a versioned snapshot of exactly these invalid typed arguments
cannot short-circuit C validation. -/
theorem invalid_cached_custom_width :
    let a : Arguments := [("full_precision", .text "off"), ("n_bits_c", .empty "[]")]
    let ud := saveDrawing false false (stateArgs false a) 0 a
    let env : Environment := ⟨ud, true, false, fun _ => 0, fun _ _ => true, true⟩
    sameState ud (stateArgs false a) 0 = true ∧ initializeMask env a = (.invalidEdit "n_bits_c", ud) :=
  ⟨rfl, rfl⟩

end Casper.CmultDsp48e
