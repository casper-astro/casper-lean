import CasperLean.Blocks.LoOscContract

/-!
# Explicit state histories of the actual composed ROM register chains

`romStage` observes the accepted `SincosFamily.pipeline` interpreter applied to
the actual generated `makeROM` contents and `readROM`. It does not introduce a
different state machine. Stage zero is the current combinational ROM read;
stages 1 through `c.latency` are the represented registers. The definition is
total at larger stage numbers, but those extended cascades are not claimed to
exist in the generated circuit. `complete_state` bounds its register claims.

The independent `stageSpec` uses direct finite-image lookup at the closed-form
phase from the contributing request, and zero initialization during fill. It
does not call the register-chain interpreter or the materialized ROM reader.
-/

namespace Casper.Blocks.LoOscFamily

def romName : SincosFamily.Waveform → String
  | .sine => "rom0"
  | .cosine => "rom1"

/-- A stage of the actual generated list-ROM/register-chain interpreter. -/
def romStage (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (stage t : Nat) : Option Token :=
  SincosFamily.pipeline (some ⟨.data (word c 0), none⟩)
    (SincosFamily.readROM
      (SincosFamily.makeROM (childConfig c) images (romName w) w)
      (childInputs c reset)) stage t

/-- Independent history for a specified stage, including initialized contents. -/
def stageSpec (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (stage t : Nat) : Option Token :=
  if t < stage then some ⟨.data (word c 0), none⟩
  else some (sampleSpec c images reset w (t - stage))

theorem generated_rom_read (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    SincosFamily.readROM
      (SincosFamily.makeROM (childConfig c) images (romName w) w)
      (childInputs c reset) t = some (sampleSpec c images reset w t) := by
  rw [SincosFamily.readROM_makeROM]
  exact child_coefficientSample c images reset w t

/-- Every stage's complete history is determined, rather than postulated as
an invariant or child contract. Physical stages satisfy `stage ≤ c.latency`. -/
theorem romStage_eq_stageSpec (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (stage t : Nat) :
    romStage c images reset w stage t = stageSpec c images reset w stage t := by
  unfold romStage
  rw [SincosFamily.pipeline_eq_delaySpec]
  by_cases ht : t < stage
  · simp only [SincosFamily.delaySpec, stageSpec, ite_eq_left ht]
  · simp only [SincosFamily.delaySpec, stageSpec, ite_eq_right ht]
    exact generated_rom_read c images reset w (t - stage)

/-- Stage zero is the current value read from the actual materialized ROM. -/
theorem romStage_zero_read (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    romStage c images reset w 0 t =
      SincosFamily.readROM
        (SincosFamily.makeROM (childConfig c) images (romName w) w)
        (childInputs c reset) t := rfl

theorem romStage_zero (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    romStage c images reset w 0 t = some (sampleSpec c images reset w t) :=
  generated_rom_read c images reset w t

/-- Every positive register stage begins at a present signed zero word,
with no request origin. This is the explicit represented initialization. -/
theorem romStage_initial (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (stage : Nat) :
    romStage c images reset w (stage + 1) 0 =
      some ⟨.data (word c 0), none⟩ := rfl

/-- Simultaneous clock updates copy each preceding stage's previous value.
Reset acts through the counter/ROM request only, never as a register flush. -/
theorem romStage_transition (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (stage t : Nat) :
    romStage c images reset w (stage + 1) (t + 1) =
      romStage c images reset w stage t := rfl

/-- The final physical stage is exactly the public generated output. When
latency is zero this identifies the combinational read with that output. -/
theorem romStage_terminal_output (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) :
    romStage c images reset w c.latency t =
      outputAt (generate c images) (portInputs reset) (waveformPort w) t := by
  rw [romStage_eq_stageSpec, output_waveform]
  rfl

/-- A strict input prefix determines the complete contents of each stage.
In particular, later resets cannot erase a request already in that stage. -/
theorem romStage_prefix (c : Config) (images : Images c) (reset other : Reset)
    (w : SincosFamily.Waveform) (stage t : Nat)
    (h : ∀ k, k < t - stage → reset k = other k) :
    romStage c images reset w stage t = romStage c images other w stage t := by
  rw [romStage_eq_stageSpec, romStage_eq_stageSpec]
  by_cases ht : t < stage
  · simp only [stageSpec, ite_eq_left ht]
  · simp only [stageSpec, ite_eq_right ht]
    rw [sampleSpec_prefix c images reset other w (t - stage) h]

/-- Principal state suite: the Counter register and every physically
represented ROM register are initialized and evolve under the actual
interpreters; the last stages coincide with both public outputs. -/
theorem complete_state (c : Config) (images : Images c) (reset : Reset) :
    (∀ t, counter c.width c.start c.step reset t =
      phaseSpec c.width c.start c.step reset t) ∧
    (∀ w stage, stage ≤ c.latency → ∀ t,
      romStage c images reset w stage t = stageSpec c images reset w stage t) ∧
    (∀ w stage, stage < c.latency →
      romStage c images reset w (stage + 1) 0 =
        some ⟨.data (word c 0), none⟩) ∧
    (∀ w stage, stage < c.latency → ∀ t,
      romStage c images reset w (stage + 1) (t + 1) =
        romStage c images reset w stage t) ∧
    (∀ w t, romStage c images reset w c.latency t =
      outputAt (generate c images) (portInputs reset) (waveformPort w) t) := by
  exact ⟨counter_eq_phaseSpec c.width c.start c.step reset,
    fun w stage _ t => romStage_eq_stageSpec c images reset w stage t,
    fun w stage _ => romStage_initial c images reset w stage,
    fun w stage _ t => romStage_transition c images reset w stage t,
    romStage_terminal_output c images reset⟩

/- Use the pinned child's evaluated-value algebra in both directions. The
   representation stores canonical MATLAB sizes and exact post-cast components.
   Both text constructors denote character arrays, including unpaired units. -/
open SincosFamily (MValue MClass Scalar Component charUnits utf16 number chars cellRow
  isequal isequaln sameValues compareCells scalarEq nanValue getVar firstValue
  UserData HashCell sameState invalidate savedData saveState fieldsOf emptyArray)

inductive CharInput where
  | text (s : String)
  | chars (units : List UInt16)

def character : CharInput → MValue
  | .text s => chars s
  | .chars u => charUnits u

def strcmp (v : MValue) (s : String) : Bool :=
  match v with
  | .cell [1,1] [x] => sameValues x (chars s)
  | _ => sameValues v (chars s)

theorem utf16_consistency (s : String) :
    character (.text s) = character (.chars (utf16 s)) ∧
    utf16 s = s.toList.flatMap (fun c =>
      let n := c.toNat
      if n < 65536 then [n.toUInt16] else
      [(55296 + (n - 65536) / 1024).toUInt16, (56320 + (n - 65536) % 1024).toUInt16]) :=
  ⟨rfl,rfl⟩

theorem scalar_cell_strcmp (x : MValue) (s : String) :
    strcmp (.cell [1,1] [x]) s = sameValues x (chars s) := rfl

theorem text_examples :
    strcmp (character (.chars [55348,56606])) "𝄞" = true ∧
    strcmp (cellRow [character (.text "lo_osc")]) "lo_osc" = true ∧
    strcmp (cellRow [cellRow [chars "x"]]) "x" = false ∧
    strcmp (number .uint16 65) "A" = false ∧
    isequal (character (.text "A")) (number .uint8 65) = true ∧
    sameValues (character (.text "A")) (number .uint8 65) = false := by decide

theorem utf16_surrogate_cases :
    utf16 "😀" = [0xD83D, 0xDE00] ∧ utf16 "🐀" = [0xD83D, 0xDC00] ∧
    utf16 "😀" ≠ utf16 "🐀" ∧
    sameValues (character (.text "😀")) (character (.text "🐀")) = false ∧
    character (.chars [0xD800]) = charUnits [0xD800] :=
  ⟨by decide, by decide, by decide, by decide, rfl⟩

theorem array_predicates (a b : MClass) (d e : List Nat) (xs ys : List Scalar) :
    isequal (.array a d xs) (.array b e ys) =
      (d == e && xs.length == ys.length && (xs.zipWith (scalarEq false) ys).all id) ∧
    isequaln (.array a d xs) (.array b e ys) =
      (d == e && xs.length == ys.length && (xs.zipWith (scalarEq true) ys).all id) ∧
    sameValues (.array a d xs) (.array b e ys) =
      (a == b && d == e && xs.length == ys.length &&
       (xs.zipWith (scalarEq true) ys).all id) :=
  ⟨(SincosFamily.array_equality_contract _ _ _ _ _ _).1,
   (SincosFamily.array_equality_contract _ _ _ _ _ _).2,
   SincosFamily.typed_array_contract _ _ _ _ _ _⟩

theorem cell_predicates (d e : List Nat) (xs ys : List MValue) :
    isequal (.cell d xs) (.cell e ys) = (d == e && compareCells false false xs ys) ∧
    isequaln (.cell d xs) (.cell e ys) = (d == e && compareCells false true xs ys) ∧
    sameValues (.cell d xs) (.cell e ys) = (d == e && compareCells true true xs ys) := by
  simp [isequal, isequaln, sameValues, SincosFamily.compareValue]

theorem recursive_snapshot (d e : List Nat) (x y : MValue) (xs ys : List MValue) :
    sameValues (.cell d (x :: xs)) (.cell e (y :: ys)) =
      (d == e && (sameValues x y && compareCells true true xs ys)) :=
  SincosFamily.typed_cell_contract _ _ _ _ _ _

theorem complex_examples :
    let v := fun i => MValue.array .single [1,1] [⟨.finite 3,i⟩]
    let rpos := MValue.array .double [1,1] [⟨.posInf,.finite 0⟩]
    let rneg := MValue.array .double [1,1] [⟨.negInf,.finite 0⟩]
    let dnan := MValue.array .double [1,1] [⟨.finite 3,.nan⟩]
    isequal (v (.finite 0)) (number .int64 3) = true ∧
    isequal rpos rneg = false ∧ isequaln rpos rneg = false ∧ sameValues rpos rneg = false ∧
    isequal (v .posInf) (v .negInf) = false ∧ isequaln (v .negInf) (v .posInf) = false ∧
    isequal (v .nan) (v .nan) = false ∧ isequaln (v .nan) (v .nan) = true ∧
    isequaln (v .nan) dnan = true ∧ sameValues (v .nan) dnan = false ∧
    sameValues (cellRow [v .nan]) (cellRow [v .nan]) = true ∧
    isequaln (v .nan) (v (.finite 0)) = false ∧
    sameValues (v .nan) (.array .single [1,1] [⟨.finite 4,.nan⟩]) = false := by decide

theorem arbitrary_empty (a b : MClass) (d e : List Nat) :
    isequal (.array a d []) (.array b e []) = (d == e) ∧
    isequaln (.array a d []) (.array b e []) = (d == e) ∧
    sameValues (.array a d []) (.array b e []) = (a == b && d == e) ∧
    sameValues (.cell d []) (.cell e []) = (d == e) := by
  simp [array_predicates, cell_predicates, compareCells]

/-- Only evaluated numeric/logical scalar integers enter the word adapter.
    No rounding, flattening, or defaulting of failed values takes place here. -/
def numericClass : MClass → Bool
  | .char | .cell => false
  | _ => true

def integer : MValue → Option Int
  | .array cls [1,1] [⟨.finite q, .finite i⟩] =>
    if numericClass cls && i == 0 && q.den == 1 then some q.num else none
  | _ => none

theorem integer_exact (c : MClass) (q i : Rat) :
    integer (.array c [1,1] [⟨.finite q,.finite i⟩]) =
      if c ≠ .char ∧ c ≠ .cell ∧ i = 0 ∧ q.den = 1 then some q.num else none := by
  cases c <;> simp [integer, numericClass]

theorem numeric_classes :
    [.double,.single,.logical,.int8,.uint8,.int16,.uint16,.int32,.uint32,.int64,.uint64].all
      (fun c => integer (number c 1) == some 1) = true ∧
    integer (chars "1") = none ∧ integer (cellRow [number .double 1]) = none ∧
    isequal (number .logical 1) (number .uint8 1) = true ∧
    sameValues (number .logical 1) (number .uint8 1) = false ∧
    integer (.array .double [1,1] [⟨.finite 1,.nan⟩]) = none ∧
    integer (.array .double [1,2] [⟨.finite 1,.finite 0⟩]) = none ∧
    integer (number .double (1/2)) = none ∧ integer nanValue = none := by decide +kernel

structure Arguments where
  bits : MValue
  step : MValue
  start : MValue
  width : MValue
  latency : MValue

def evaluated (r : RawConfig) : Arguments :=
  ⟨number .double r.bitWidth, number .double r.counterStep, number .double r.counterStart,
   number .double r.counterWidth, number .double r.latency⟩

def callback (a : Arguments) : List MValue :=
  [chars "n_bits",a.bits,chars "counter_step",a.step,chars "counter_start",a.start,
   chars "counter_width",a.width,chars "csp_latency",a.latency]

def initializerDefaults : MValue :=
  cellRow [chars "vmc_parameter_version", number .double 1]

def stateArgs (a : Arguments) : List MValue :=
  chars "defaults" :: initializerDefaults :: callback a

def lookupOrder : List String :=
  ["n_bits","counter_width","counter_start","counter_step","csp_latency"]

def resolveArgs (args : List MValue) : Option RawConfig := do
  let read := fun name => (getVar name args).bind integer
  return ⟨← read "n_bits", ← read "counter_width", ← read "counter_start",
    ← read "counter_step", ← read "csp_latency"⟩

theorem defaults_exact :
    libraryDefault = ⟨0,4,4,3,2⟩ ∧
    evaluated libraryDefault = ⟨number .double 0, number .double 3, number .double 4,
      number .double 4, number .double 2⟩ ∧
    initializerDefaults = .cell [1,2] [chars "vmc_parameter_version",number .double 1] ∧
    ({} : SincosFamily.RawParameters) =
      ⟨"sincos","sine and cosine","off","off","on","off",0,16,2⟩ := ⟨rfl,rfl,rfl,rfl⟩

theorem serialization (a : Arguments) :
    stateArgs a =
      [chars "defaults", .cell [1,2] [chars "vmc_parameter_version", number .double 1],
       chars "n_bits",a.bits,chars "counter_step",a.step,chars "counter_start",a.start,
       chars "counter_width",a.width,chars "csp_latency",a.latency] := rfl

theorem callback_lookup (a : Arguments) :
    lookupOrder.map (fun n => getVar n (stateArgs a)) =
      [some a.bits,some a.width,some a.start,some a.step,some a.latency] := by
  simp only [lookupOrder, List.map_cons, List.map_nil, getVar]
  rfl

theorem recursive_defaults (key : String) (d : List Nat) (xs rest : List MValue)
    (miss : firstValue key (chars "defaults" :: .cell d xs :: rest) = none) :
    getVar key (chars "defaults" :: .cell d xs :: rest) = getVar key xs := by
  rw [getVar, miss, SincosFamily.fallbackVar]
  rfl

theorem lookup_examples (x y : MValue) :
    getVar "csp_latency" [chars "label",chars "csp_latency",chars "defaults",
      cellRow [chars "defaults", cellRow [chars "csp_latency",x]],
      chars "defaults",cellRow [chars "csp_latency",y]] = some x ∧
    getVar "csp_latency" [chars "defaults",initializerDefaults,chars "latency",y] =
      some nanValue ∧
    getVar "csp_latency" [chars "csp_latency",x,chars "csp_latency",y] = some x ∧
    fieldsOf [chars "csp_latency",x,chars "csp_latency",y] = [(chars "csp_latency",y)] := by
  refine ⟨?_,?_,?_,rfl⟩
  · have h : sameValues (chars "defaults") (chars "csp_latency") = false := by decide
    have k : sameValues (chars "label") (chars "csp_latency") = false := by decide
    have m : sameValues (chars "defaults") (chars "defaults") = true := by decide
    simp only [getVar, firstValue, cellRow, h, k, Bool.false_eq_true, ite_false]
    rw [SincosFamily.fallbackVar, ite_eq_right (by decide)]
    rw [SincosFamily.fallbackVar, ite_eq_left m]
    simp only [getVar, firstValue, SincosFamily.fallbackVar, h, m, Bool.false_eq_true,
      ite_false, ite_true]
    rfl
    all_goals simp [chars, charUnits]
  · have h : sameValues (chars "defaults") (chars "csp_latency") = false := by decide
    have k : sameValues (chars "latency") (chars "csp_latency") = false := by decide
    have l : sameValues (chars "vmc_parameter_version") (chars "csp_latency") = false := by decide
    have m : sameValues (chars "defaults") (chars "defaults") = true := by decide
    simp only [getVar, firstValue, initializerDefaults, cellRow, SincosFamily.fallbackVar,
      h, k, l, m, Bool.false_eq_true, ite_false, ite_true]
    rw [SincosFamily.fallbackVar, ite_eq_right (by decide), SincosFamily.fallbackVar]
    all_goals simp [number]
  · rw [getVar]; rfl

theorem resolve_args_exact (a : Arguments) :
    resolveArgs (stateArgs a) = (do
      return ⟨← integer a.bits, ← integer a.width, ← integer a.start,
        ← integer a.step, ← integer a.latency⟩) := by
  unfold resolveArgs
  simp only [getVar]
  rfl

theorem evaluated_roundtrip (r : RawConfig) :
    resolveArgs (stateArgs (evaluated r)) = some r := by
  rw [resolve_args_exact]
  simp [evaluated, integer, number, numericClass]

/-- The two CASPER-344 rows are keyed by the live mask names. -/
def fixtures : List (String × RawConfig) :=
  [("lo_osc_small_counter_test",⟨8,2,2,1,2⟩), ("lo_osc_normal_counter_test",⟨10,8,3,4,3⟩)]

theorem fixture_contract :
    fixtures = [("lo_osc_small_counter_test",⟨8,2,2,1,2⟩),
      ("lo_osc_normal_counter_test",⟨10,8,3,4,3⟩)] ∧
    fixtures.map (fun f => resolve (f.2)) =
      [.running ⟨8,4,2,8,4,by decide,by decide⟩, .running ⟨10,8,3,3,4,by decide,by decide⟩] ∧
    fixtures.map (fun f => (childRequest f.2).latency) = [2,3] := by decide

theorem latency_contract (r : RawConfig) (c : Config) (h : resolve r = .running c)
    (images : Images c) (reset : Reset) (req : Nat) (w : SincosFamily.Waveform) :
    getVar "csp_latency" (stateArgs (evaluated r)) = some (number .double r.latency) ∧
    (childSettings (decide (r.counterWidth < 3))).getLast? = some ("bram_latency","csp_latency") ∧
    (childRequest r).latency = r.latency ∧ (c.latency : Int) = r.latency ∧
    outputAt (generate c images) (portInputs reset) (waveformPort w) (req + r.latency.toNat) =
      some (sampleSpec c images reset w req) := by
  refine ⟨?_,rfl,rfl,(resolve_running_preserves_integers r c h).2.2.1,?_⟩
  · rw [getVar]; rfl
  · rw [← (resolve_running_fields r c h).2.2.2.1]
    exact delivery c images reset w req

/- Empty evaluated edits are probed in serialized pair order. The expression
   evaluator returns none on failure. An empty result and an exception have
   different consequences. All five parent edit fields have @ bindings. -/
structure Probe where
  evaluatedField : Bool
  source : String
  result : Option MValue

inductive Validation where
  | ok | rethrow | emptyMaskParamError
  deriving DecidableEq

def validate (v : MValue) (p : Probe) : Validation :=
  if v.shape.contains 0 && p.evaluatedField && !p.source.isEmpty then
    match p.result with
    | none => .rethrow
    | some x => if x.shape.contains 0 then .ok else .emptyMaskParamError
  else .ok

def precheck (probe : MValue → Probe) : List MValue → Validation
  | key :: v :: rest =>
    match validate v (probe key) with
    | .ok => precheck probe rest
    | e => e
  | _ => .ok

theorem validation_exact (v : MValue) (p : Probe) :
    validate v p =
      if 0 ∈ v.shape ∧ p.evaluatedField = true ∧ p.source ≠ "" then
        match p.result with
        | none => .rethrow
        | some x => if 0 ∈ x.shape then .ok else .emptyMaskParamError
      else .ok := by
  simp [validate, and_assoc]

theorem precheck_order (probe : MValue → Probe) (k v : MValue) (rest : List MValue) :
    precheck probe [] = .ok ∧
    precheck probe (k :: v :: rest) =
      if validate v (probe k) = .ok then precheck probe rest else validate v (probe k) := by
  constructor
  · rfl
  rw [precheck]
  cases validate v (probe k) <;> rfl

theorem empty_probes :
    [[0,0],[0,2],[2,0],[3,0,2]].all (fun d =>
      let v := MValue.array .uint32 d []
      decide (validate v ⟨true,"expr",some (number .single 0)⟩ = .emptyMaskParamError ∧
        validate v ⟨true,"expr",none⟩ = .rethrow ∧
        validate v ⟨true,"expr",some (.cell [0,2] [])⟩ = .ok ∧
        validate v ⟨true,"",none⟩ = .ok ∧ validate v ⟨false,"expr",none⟩ = .ok)) = true := by
  decide

theorem cache_exact (hash : HashCell) (u : UserData) (args : List MValue) :
    sameState hash u args = true ↔ u.scalarStruct = true ∧
    u.version.any (fun v => isequal v (number .double 3)) = true ∧
    u.state.any (fun s => !(s.shape.contains 0) && isequal s
      (number .uint32 (hash (cellRow args)).toNat)) = true ∧
    u.snapshot.any (fun old => sameValues old (cellRow args)) = true :=
  SincosFamily.version_three_hit hash u args

theorem collision_miss (hash : HashCell) (old : UserData) (a : Arguments)
    (h : old.snapshot.any (fun prev => sameValues prev (cellRow (stateArgs a))) = false) :
    sameState hash old (stateArgs a) = false :=
  SincosFamily.typed_snapshot_required _ _ _ h

theorem nested_collision :
    let args := fun v => [chars "a", cellRow [cellRow [v]]]
    let hash : HashCell := fun _ => 42
    let old := savedData hash false (cellRow (args (number .uint8 1))) []
    sameState hash old (args (number .uint8 1)) = true ∧
    sameState hash old (args (number .single 1)) = false ∧
    sameState hash old (args (number .uint8 2)) = false ∧
    sameState hash {old with version := some (number .double 2)} (args (number .uint8 1)) = false ∧
    sameState hash {old with snapshot := none} (args (number .uint8 1)) = false := by decide

theorem imaginary_change_miss (hash : HashCell) :
    let a := MValue.array .double [1,1] [⟨.finite 3,.finite 1⟩]
    let b := MValue.array .double [1,1] [⟨.finite 3,.finite 2⟩]
    let mk := fun x => Arguments.mk (number .double 8) (number .double 1)
      (number .double 2) x (number .double 2)
    sameValues a b = false ∧
    sameState hash (savedData hash false (cellRow (stateArgs (mk a))) [])
      (stateArgs (mk b)) = false := by
  refine ⟨by decide, ?_⟩
  apply collision_miss
  simp only [savedData, Bool.false_eq_true, ↓reduceIte]
  decide

theorem ordinary_save (hash : HashCell) (lib persist : Bool) (old : UserData)
    (ok : MValue → Bool) (a : Arguments) :
    let args := stateArgs a
    saveState hash lib persist old ok args =
      .write (if lib then {state := some emptyArray, parameters := some (fieldsOf args)}
        else {state := some (number .uint32 (hash (cellRow args)).toNat),
              parameters := some (fieldsOf args), version := some (number .double 3),
              snapshot := some (cellRow args)}) true := by
  simp [saveState, savedData, SincosFamily.hashValue, stateArgs, callback, chars, charUnits]

inductive Event where
  | checkMask | mismatch | validation (v : Validation) | hit | miss
  | munge (library : Bool) (args : List MValue)
  | lookup (name : String) (v : Option MValue)
  | expire (ud : UserData) | deleteLines | unsupported
  | draw (tree : Drawing) | childError | clean | save (result : SincosFamily.SaveResult)

def redrawChecked (childOk : Bool) (hash : HashCell) (lib : Bool) (old : UserData)
    (a : Arguments) : List Event :=
  let args := stateArgs a
  let expired := invalidate old
  [.munge lib (callback a)] ++ lookupOrder.map (fun n => .lookup n (getVar n args)) ++
    [.expire expired, .deleteLines] ++
    match resolveArgs args with
    | none => [.unsupported]
    | some r =>
      if r.bitWidth = 0 then
        [.clean,.save (saveState hash lib false expired (fun _ => true) args)]
      else if childOk then
        [Event.draw (requestedDrawing r),.clean,
         .save (saveState hash lib false expired (fun _ => true) args)]
      else
        [Event.draw (prefixDrawing (decide (r.counterWidth < 3))),.childError]

def redraw (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments) : List Event :=
  redrawChecked true hash lib old a

def initializeChecked (childOk : Bool) (mask : MValue) (probe : MValue → Probe) (hash : HashCell)
    (lib : Bool) (old : UserData) (a : Arguments) : List Event :=
  if !strcmp mask "lo_osc" then [.checkMask,.mismatch] else
  let checked := precheck probe (stateArgs a)
  [.checkMask,.validation checked] ++
    if checked ≠ .ok then []
    else if sameState hash old (stateArgs a) then [.hit]
    else .miss :: redrawChecked childOk hash lib old a

def initializeMask (mask : MValue) (probe : MValue → Probe) (hash : HashCell)
    (lib : Bool) (old : UserData) (a : Arguments) : List Event :=
  initializeChecked true mask probe hash lib old a

theorem callback_order (mask : MValue) (probe : MValue → Probe) (hash : HashCell)
    (lib : Bool) (old : UserData) (a : Arguments) :
    let checked := precheck probe (stateArgs a)
    initializeMask mask probe hash lib old a =
      if strcmp mask "lo_osc" then
        if checked = .ok then
          if sameState hash old (stateArgs a) then [.checkMask,.validation .ok,.hit]
          else [.checkMask,.validation .ok,.miss] ++ redraw hash lib old a
        else [.checkMask,.validation checked]
      else [.checkMask,.mismatch] := by
  dsimp only
  cases hm : strcmp mask "lo_osc" <;> cases hp : precheck probe (stateArgs a) <;>
    cases hh : sameState hash old (stateArgs a) <;>
    simp [initializeMask, initializeChecked, redraw, hm, hp, hh]

theorem redraw_order (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments) :
    let args := stateArgs a
    redraw hash lib old a =
      [.munge lib (callback a)] ++
        ["n_bits","counter_width","counter_start","counter_step","csp_latency"].map
          (fun n => .lookup n (getVar n args)) ++ [.expire (invalidate old),.deleteLines] ++
        match resolveArgs args with
        | none => [.unsupported]
        | some r =>
          (if r.bitWidth = 0 then [] else [Event.draw (requestedDrawing r)]) ++
            [.clean,.save (.write (savedData hash lib (cellRow args) args) true)] := by
  dsimp only
  unfold redraw redrawChecked
  dsimp only
  cases hr : resolveArgs (stateArgs a) with
  | none => simp [lookupOrder]
  | some r =>
    by_cases hz : r.bitWidth = 0 <;>
      simp [lookupOrder, hz, saveState, stateArgs, callback, chars, charUnits]

theorem validation_precedes_hit (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments)
    (probe : MValue → Probe) (e : Validation) (h : precheck probe (stateArgs a) = e)
    (bad : e ≠ .ok) :
    initializeMask (chars "lo_osc") probe hash lib old a = [.checkMask,.validation e] := by
  rw [callback_order]
  simp only [h, bad, ite_false]
  rfl

theorem delete_invalidates (hash : HashCell) (old : UserData) (args : List MValue)
    (h : old.parameters.isSome) :
    sameState hash (invalidate old) args = false :=
  SincosFamily.invalidated_miss _ _ _ h

/- find_system candidates are resolved to handles. The link API is indexed
   by handle so duplicate paths cannot disagree about source metadata. -/
structure Candidate where
  parent : String
  name : String
  block : Bool
  handle : Nat

inductive Link where
  | inactive (ancestor : String)
  | resolved (reference : String)
  | unlinked (kind : String)
  | implicitLink (ancestor kind : String)
  | other

def builtin (kind : String) : String :=
  if kind = "SubSystem" ∨ kind = "S-Function" then "" else "built-in/" ++ kind

def linkSource : Link → String
  | .inactive s | .resolved s => s
  | .unlinked kind => builtin kind
  | .implicitLink s kind => if s.isEmpty then builtin kind else s
  | .other => ""

def handles (parent name : String) (hits : List Candidate) : List Nat :=
  ((hits.filter fun h => h.block && h.parent == parent && h.name == name).map
    Candidate.handle).eraseDups.insertionSort (· ≤ ·)

def reuseChild (parent : String) (force : Bool) (hits : List Candidate) (link : Nat → Link)
    (b : SincosFamily.Child) : SincosFamily.Action :=
  let found := (handles parent b.name hits).map fun h =>
    SincosFamily.Hit.mk parent b.name true h (linkSource (link h))
  SincosFamily.reuse parent force found b

theorem handle_contract (parent name : String) (hits : List Candidate) :
    handles parent name hits =
      ((hits.filter fun h => h.block && h.parent == parent && h.name == name).map
        (fun h => h.handle)).eraseDups.insertionSort (· ≤ ·) := rfl

theorem source_contract (s kind : String) :
    linkSource (.inactive s) = s ∧ linkSource (.resolved s) = s ∧
    linkSource (.unlinked kind) =
      (if kind = "SubSystem" ∨ kind = "S-Function" then "" else "built-in/" ++ kind) ∧
    linkSource (.implicitLink s kind) =
      (if s.isEmpty then linkSource (.unlinked kind) else s) ∧ linkSource .other = "" :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem reuse_examples :
    let b : SincosFamily.Child := ⟨"x/y","built-in/Inport",[("Port","1")],[20,63,50,77]⟩
    let h := fun n => Candidate.mk "top" "x/y" true n
    let f := fun _ => Link.unlinked "Inport"
    let g := fun _ => Link.unlinked "SubSystem"
    handles "top" "x/y" [h 9,h 3,h 9,h 2,h 3] = [2,3,9] ∧
    reuseChild "top" false [⟨"","x/y",true,2⟩,⟨"top","x/y",false,3⟩,⟨"top","x",true,4⟩] f b =
      .add "top/x//y" b ∧
    reuseChild "top" false [h 9,h 9] f b = .update 9 b ∧
    reuseChild "top" false [h 9] g b = .replace 9 "top/x//y" b ∧
    reuseChild "top" true [h 9] g b = .update 9 b ∧
    reuseChild "top" true [h 9,h 3] f b = .multiple := by decide +kernel

def setParam (params : List (String × String)) (key value : String) : List (String × String) :=
  match params with
  | [] => [(key,value)]
  | (k,v) :: rest => if k == key then (key,value) :: rest else (k,v) :: setParam rest key value

def applySettings (base updates : List (String × String)) : List (String × String) :=
  updates.foldl (fun acc kv => setParam acc kv.1 kv.2) base

def appliedParams (template existing : List (String × String)) :
    SincosFamily.Action → Option (List (String × String))
  | .add _ b | .replace _ _ b => some (applySettings template b.settings)
  | .update _ b => some (applySettings existing b.settings)
  | .multiple => none

theorem setParam_lookup_other (params : List (String × String)) (key value other : String)
    (hne : other ≠ key) :
    (setParam params key value).lookup other = params.lookup other := by
  have hne' : (other == key) = false := beq_false_of_ne hne
  induction params with
  | nil => simp [setParam, List.lookup, hne']
  | cons kv rest ih =>
    rcases kv with ⟨k,v⟩
    by_cases hkk : k = key
    · subst hkk
      simp [setParam, List.lookup, hne']
    · have hb : (k == key) = false := beq_false_of_ne hkk
      by_cases hok : other = k
      · subst hok
        simp [setParam, hb, List.lookup]
      · have hok' : (other == k) = false := beq_false_of_ne hok
        simp [setParam, hb, List.lookup, hok', ih]

theorem applySettings_preserves_omitted (base updates : List (String × String)) (k : String)
    (h : k ∉ updates.map Prod.fst) :
    (applySettings base updates).lookup k = base.lookup k := by
  induction updates generalizing base with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨u,v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [applySettings, List.foldl_cons]
    change (applySettings (setParam base u v) rest).lookup k = base.lookup k
    rw [ih (setParam base u v) h.2, setParam_lookup_other base u v k h.1]

theorem reuse_preserves_omitted (template existing : List (String × String)) (h : Nat)
    (path : String) (b : SincosFamily.Child) (k : String)
    (homit : k ∉ b.settings.map Prod.fst) :
    (appliedParams template existing (.update h b)).bind (fun ps => ps.lookup k) =
      existing.lookup k ∧
    (appliedParams template existing (.add path b)).bind (fun ps => ps.lookup k) =
      template.lookup k ∧
    (appliedParams template existing (.replace h path b)).bind (fun ps => ps.lookup k) =
      template.lookup k ∧
    appliedParams template existing .multiple = none := by
  simp [appliedParams, applySettings_preserves_omitted _ _ k homit]

theorem reuse_omitted_examples :
    let counter : SincosFamily.Child :=
      ⟨"counter","xbsIndex_r4/Counter",[("rst","on"),("use_rpm","off")] ++ counterSettings true,
       [80,42,125,98]⟩
    let tpl := [("arith_type","Unsigned"),("rst","off"),("use_rpm","on")]
    let cur := [("arith_type","Signed"),("rst","off"),("use_rpm","on"),("cnt_type","Free Running")]
    appliedParams tpl cur (.update 7 counter) =
      some [("arith_type","Signed"),("rst","on"),("use_rpm","off"),("cnt_type","Free Running"),
            ("n_bits","double(counter_width)+2"),("start_count","double(counter_start)*4"),
            ("cnt_by_val","double(counter_step)*4")] ∧
    appliedParams tpl cur (.replace 7 "top/counter" counter) =
      some [("arith_type","Unsigned"),("rst","on"),("use_rpm","off"),
            ("n_bits","double(counter_width)+2"),("start_count","double(counter_start)*4"),
            ("cnt_by_val","double(counter_step)*4")] := by decide

/-- Upon callback invocation the delegated child has no cache shortcut.
    The caller supplies the child's own prior state only on handle reuse. -/
def childCallback (r : RawConfig) (k : SincosFamily.InputClasses) (hash : HashCell)
    (lib persist : Bool) (old : Nat → UserData) (action : SincosFamily.Action) :
    List SincosFamily.Event :=
  let draw := SincosFamily.redraw (childRequest r) k hash lib persist
  match action with
  | .multiple => []
  | .update h _ => draw (old h)
  | _ => draw {}

theorem child_lifecycle (r : RawConfig) (k : SincosFamily.InputClasses) (hash : HashCell)
    (lib persist : Bool) (old : Nat → UserData) (h : Nat) (b : SincosFamily.Child) (s : String) :
    let call := childCallback r k hash lib persist old
    let draw := SincosFamily.redraw (childRequest r) k hash lib persist
    call (.update h b) = draw (old h) ∧ call (.add s b) = draw {} ∧
    call (.replace h s b) = draw {} ∧ call .multiple = [] := ⟨rfl,rfl,rfl,rfl⟩

/-- In the catalog all five mask variables have evaluated edit masks. Non-mask
    keys such as defaults are skipped by same_state's MaskVariables check. -/
def isEvaluatedParam (k : MValue) : Bool :=
  sameValues k (chars "n_bits") || sameValues k (chars "counter_step") ||
  sameValues k (chars "counter_start") || sameValues k (chars "counter_width") ||
  sameValues k (chars "csp_latency")

theorem evaluated_param_keys :
    ["n_bits","counter_step","counter_start","counter_width","csp_latency"].all
      (fun n => isEvaluatedParam (chars n)) = true ∧
    isEvaluatedParam (chars "defaults") = false ∧
    isEvaluatedParam (chars "latency") = false := by decide

def catalogInitChecked (childOk : Bool) (mask : MValue) (source : MValue → String)
    (result : MValue → Option MValue) (hash : HashCell) (lib : Bool) (old : UserData)
    (a : Arguments) : List Event :=
  initializeChecked childOk mask (fun k => ⟨isEvaluatedParam k,source k,result k⟩) hash lib old a

def catalogInit (mask : MValue) (source : MValue → String) (result : MValue → Option MValue)
    (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments) : List Event :=
  catalogInitChecked true mask source result hash lib old a

theorem precheck_skip_other (source : MValue → String) (result : MValue → Option MValue)
    (k v : MValue) (rest : List MValue) (hk : isEvaluatedParam k = false) :
    precheck (fun x => ⟨isEvaluatedParam x,source x,result x⟩) (k :: v :: rest) =
      precheck (fun x => ⟨isEvaluatedParam x,source x,result x⟩) rest := by
  simp [precheck, validate, hk]

theorem nonempty_evaluated_ok (v : MValue) (p : Probe) (h : v.shape.contains 0 = false) :
    validate v p = .ok := by
  rw [validate, h]
  rfl

theorem catalog_validation (source : MValue → String) (result : MValue → Option MValue)
    (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments) (e : Validation)
    (bad : e ≠ .ok)
    (h : precheck (fun k => ⟨isEvaluatedParam k,source k,result k⟩) (callback a) = e) :
    catalogInit (chars "lo_osc") source result hash lib old a = [.checkMask,.validation e] := by
  apply validation_precedes_hit _ _ _ _ _ _ _ bad
  rw [stateArgs, precheck_skip_other source result (chars "defaults") initializerDefaults
    (callback a) (by decide)]
  exact h

theorem invalid_even_on_hit (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments)
    (h : a.bits.shape.contains 0 = true) (hit : sameState hash old (stateArgs a) = true) :
    sameState hash old (stateArgs a) = true ∧
    catalogInit (chars "lo_osc") (fun _ => "x") (fun _ => some (number .double 1)) hash lib old a =
      [.checkMask,.validation .emptyMaskParamError] ∧
    catalogInit (chars "lo_osc") (fun _ => "x") (fun _ => none) hash lib old a =
      [.checkMask,.validation .rethrow] := by
  refine ⟨hit,?_,?_⟩ <;> apply catalog_validation <;> try decide
  all_goals
    have he : isEvaluatedParam (chars "n_bits") = true := by decide
    simp only [callback, precheck, validate, h, he]
    rfl

theorem catalog_integers (source : MValue → String) (result : MValue → Option MValue)
    (hash : HashCell) (lib : Bool) (old : UserData) (r : RawConfig) :
    let a := evaluated r
    let args := stateArgs a
    catalogInit (chars "lo_osc") source result hash lib old a =
      [.checkMask,.validation .ok] ++
        if sameState hash old args then [.hit]
        else [.miss,.munge lib (callback a)] ++
          ["n_bits","counter_width","counter_start","counter_step","csp_latency"].map
            (fun n => .lookup n (getVar n args)) ++
          [.expire (invalidate old),.deleteLines] ++
          (if r.bitWidth = 0 then [] else [Event.draw (requestedDrawing r)]) ++
          [.clean,.save (.write (savedData hash lib (cellRow args) args) true)] := by
  dsimp only
  have hm : strcmp (chars "lo_osc") "lo_osc" = true := by decide
  have hp : precheck (fun k => ⟨isEvaluatedParam k,source k,result k⟩)
      (stateArgs (evaluated r)) = .ok := by
    simp [stateArgs, initializerDefaults, callback, evaluated, precheck, validate, cellRow,
      number, MValue.shape]
  rw [catalogInit, catalogInitChecked, ← initializeMask, callback_order]
  cases hh : sameState hash old (stateArgs (evaluated r)) <;>
    simp [hm, hp, redraw_order, evaluated_roundtrip]

theorem child_error_short_circuits (source : MValue → String) (result : MValue → Option MValue)
    (hash : HashCell) (lib : Bool) (old : UserData) (r : RawConfig)
    (miss : sameState hash old (stateArgs (evaluated r)) = false)
    (hparam : old.parameters.isSome) :
    let a := evaluated r
    let args := stateArgs a
    (r.bitWidth ≠ 0 →
      catalogInitChecked false (chars "lo_osc") source result hash lib old a =
        [.checkMask,.validation .ok,.miss,.munge lib (callback a)] ++
          ["n_bits","counter_width","counter_start","counter_step","csp_latency"].map
            (fun n => .lookup n (getVar n args)) ++
          [.expire (invalidate old),.deleteLines,
           .draw (prefixDrawing (decide (r.counterWidth < 3))),.childError] ∧
      sameState hash (invalidate old) args = false) ∧
    (r.bitWidth = 0 →
      catalogInitChecked false (chars "lo_osc") source result hash lib old a =
        catalogInit (chars "lo_osc") source result hash lib old a) := by
  dsimp only
  have hm : strcmp (chars "lo_osc") "lo_osc" = true := by decide
  have hp : precheck (fun k => ⟨isEvaluatedParam k,source k,result k⟩)
      (stateArgs (evaluated r)) = .ok := by
    simp [stateArgs, initializerDefaults, callback, evaluated, precheck, validate, cellRow,
      number, MValue.shape]
  constructor
  · intro hnz
    refine ⟨?_, delete_invalidates hash old _ hparam⟩
    simp [catalogInitChecked, initializeChecked, hm, hp, miss, redrawChecked, lookupOrder,
      evaluated_roundtrip, hnz]
  · intro hz
    simp [catalogInit, catalogInitChecked, initializeChecked, hm, hp, miss, redrawChecked,
      lookupOrder, evaluated_roundtrip, hz]

end Casper.Blocks.LoOscFamily
