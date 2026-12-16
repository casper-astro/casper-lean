import CasperLean.Blocks.DdsConfig
import CasperLean.Blocks.DdsContract

/-!
# DDS source-to-resolved adapter, callback lifecycle, typed validation and reuse

This module connects the validated integer request in `DdsConfig` to the
executable parent composition in `DdsModel`/`DdsContract`, and models the full
`dds_init.m` callback at `6989d899ee09873333fdad1b6c182869bcfa027f`:
mask checking, `same_state` empty-parameter precheck, `same_state_exact`
version-3 typed cache + `UserData.parameters` verification, `csp_latency`/legacy
`latency` lookup, strict upfront `validateattributes`/`dds_counter_params`
rejection ahead of `munge_block`/`delete_lines`, `invalidate_state`, legacy
`lo_osc` child deletion, `reuse_block` omitted-parameter preservation, and
short-circuiting on child errors.
-/

namespace Casper.Dds

open Casper.Blocks.SincosFamily (MValue MClass Scalar Component charUnits utf16 number chars
  cellRow isequal isequaln sameValues compareCells scalarEq nanValue getVar firstValue
  UserData HashCell sameState invalidate savedData saveState fieldsOf emptyArray Fields)

/-- Full-precision reduced modular phase expression passed to `lo_const` in
`dds_init.m` line 91 (`CASPER-063` fix). -/
def phaseExpression (p : Request) (lane : Nat) : String :=
  "sprintf('%.17g', 2*pi*(double(" ++ toString (counterStart p lane) ++
    ")/double(" ++ toString p.freqDiv ++ ")))"

def constantParams (p : Request) : ConstantParams :=
  ⟨laneCount p, p.nBits, phaseExpression p⟩

def oscillatorParams (p : Request) (h : OscillatorDomain p) : OscParams :=
  let c := Casper.Blocks.LoOscFamily.resolvedConfig (oscillatorRaw p 0)
    (child_word_domain p h 0)
  { lanes := laneCount p, width := c.width, bitWidth := c.bitWidth
    latency := c.latency
    start := fun lane => Casper.Blocks.LoOscFamily.effectiveStart (oscillatorRaw p lane)
    step := c.step, width_pos := c.width_pos, bitWidth_pos := c.bitWidth_pos }

theorem oscillator_child_exact (p : Request) (h : OscillatorDomain p) (lane : Nat) :
    oscChild (oscillatorParams p h) lane =
      Casper.Blocks.LoOscFamily.resolvedConfig (oscillatorRaw p lane)
        (child_word_domain p h lane) := rfl

theorem oscillator_child_resolves (p : Request) (h : OscillatorDomain p) (lane : Nat) :
    Casper.Blocks.LoOscFamily.resolve (oscillatorRaw p lane) =
      .running (oscChild (oscillatorParams p h) lane) := by
  rw [oscillator_child_exact]
  exact Casper.Blocks.LoOscFamily.resolve_valid _ (child_word_domain p h lane)

theorem oscillator_resolved_fields (p : Request) (h : OscillatorDomain p) (lane : Nat) :
    ((oscillatorParams p h).lanes : Int) = max p.numLo 0 ∧
    ((oscillatorParams p h).bitWidth : Int) = p.nBits ∧
    ((oscillatorParams p h).latency : Int) = p.latency ∧
    (oscillatorParams p h).width =
      (if (widthGuess p : Int) < 3 then widthGuess p + 2 else widthGuess p) ∧
    (oscillatorParams p h).start lane =
      (if (widthGuess p : Int) < 3 then counterStart p lane * 4 else counterStart p lane) ∧
    (oscillatorParams p h).step =
      (if (widthGuess p : Int) < 3 then counterStep p * 4 else counterStep p) := by
  have hb := h.2.1
  have hl := h.2.2
  have hn : (p.numLo.toNat : Int) = max p.numLo 0 := by omega
  refine ⟨hn, ?_, ?_, ?_, rfl, rfl⟩
  · change (p.nBits.toNat : Int) = p.nBits
    omega
  · change (p.latency.toNat : Int) = p.latency
    omega
  · change (Casper.Blocks.LoOscFamily.effectiveWidth (oscillatorRaw p 0)).toNat = _
    unfold Casper.Blocks.LoOscFamily.effectiveWidth oscillatorRaw
    split <;> simp
    omega

theorem constant_child_metadata (p : Request) (lane : Nat) :
    (constantRequest (constantParams p) lane).nBits = p.nBits ∧
    (constantRequest (constantParams p) lane).phase = phaseExpression p lane ∧
    (constantParams p).lanes = p.numLo.toNat := ⟨rfl, rfl, rfl⟩

/-- Finite child descriptors, not correctness premises. Proof irrelevance makes
different proofs of `OscillatorDomain p` indistinguishable. -/
structure ResolvedData (p : Request) where
  constants : Nat → Casper.LoConst.Resolved
  images : (h : OscillatorDomain p) → OscImages (oscillatorParams p h)

/-- `none` marks a request rejected by upfront validation before any drawing.
It is distinct from the represented `num_lo = 0` empty parent. -/
def assemble (p : Request) (data : ResolvedData p) : Option Circuit :=
  match h : resolve p with
  | .emptyEarly => some emptyCircuit
  | .rejected _ => none
  | .constants => some (constantCircuit (constantParams p) data.constants)
  | .oscillators =>
      some (oscillatorCircuit (oscillatorParams p (valid_oscillator_domain p h))
        (data.images (valid_oscillator_domain p h)))

/-- Independent observation contract over the resolver's exhaustive partition.
The outer option records whether validation succeeded; the inner option records
modeled output absence. -/
def requestSpec (p : Request) (data : ResolvedData p) (ins : Inputs)
    (port : Port) (t : Nat) : Option (Option Sample) :=
  match h : resolve p with
  | .emptyEarly => some none
  | .rejected _ => none
  | .constants =>
      some (publicSpec (laneCount p) (constantChildren (constantParams p) data.constants)
        (fun _ => false) port t)
  | .oscillators =>
      some (publicSpec (laneCount p)
        (oscillatorChildren (oscillatorParams p (valid_oscillator_domain p h))
          (data.images (valid_oscillator_domain p h))) (ins 1) port t)

theorem resolve_executable_contract (p : Request) (data : ResolvedData p)
    (ins : Inputs) (port : Port) (t : Nat) :
    (assemble p data).map (fun g => outputAt g ins port t) =
      requestSpec p data ins port t := by
  unfold assemble requestSpec
  split <;> rename_i hr
  · exact congrArg some ((empty_complete_contract ins).1 port t)
  · rfl
  · simp only [Option.map_some, constantCircuit, outputAt_eq_publicSpec]
    rfl
  · simp only [Option.map_some, oscillatorCircuit, outputAt_eq_publicSpec, sourceReset]
    rfl

theorem resolved_constant_assembly (p : Request) (data : ResolvedData p)
    (h : resolve p = .constants) :
    assemble p data = some (constantCircuit (constantParams p) data.constants) := by
  unfold assemble; split <;> simp_all

theorem resolved_oscillator_assembly (p : Request) (data : ResolvedData p)
    (h : OscillatorDomain p) (hr : resolve p = .oscillators) :
    assemble p data = some (oscillatorCircuit (oscillatorParams p h) (data.images h)) := by
  unfold assemble; split <;> simp_all

theorem empty_assembly (p : Request) (data : ResolvedData p) (hz : p.numLo = 0) :
    assemble p data = some emptyCircuit := by
  have he := (empty_priority p hz).2.2.1
  unfold assemble; split <;> simp_all

theorem rejected_unassembled (p : Request) (data : ResolvedData p) (err : ValidationError)
    (h : resolve p = .rejected err) (ins : Inputs) (port : Port) (t : Nat) :
    assemble p data = none ∧ requestSpec p data ins port t = none := by
  constructor
  · unfold assemble; split <;> simp_all
  · unfold requestSpec; split <;> simp_all

/-- CASPER-215 positive contract: positive-lane zero-width requests are rejected
upfront with no assembled parent and no observation specification. -/
theorem zero_width_no_drawing (p : Request) (data : ResolvedData p)
    (hl : 0 < p.numLo) (hw : p.nBits ≤ 0) (ins : Inputs) (port : Port) (t : Nat) :
    resolve p = .rejected .nonpositiveBits ∧ assemble p data = none ∧
      requestSpec p data ins port t = none := by
  have hr := (zero_width_rejected p hl hw).2.2
  exact ⟨hr, rejected_unassembled p data .nonpositiveBits hr ins port t⟩

/-- Exact structural drawing requested by `dds_init.m` for any request `p`. -/
def requestedDrawing (blk : String) (legacy : Nat → Bool) (isInt : Bool) (p : Request) :
    List DrawOp :=
  match resolve p with
  | .emptyEarly | .rejected _ => []
  | .constants =>
      constantDrawing (laneCount p) (toString p.nBits) (phaseExpression p)
  | .oscillators =>
      oscillatorDrawing blk legacy (laneCount p) (toString p.nBits) (toString p.latency)
        (toString (widthGuess p))
        (fun i => ddsIntegerExpression (phaseAccum p i).toNat isInt)
        (ddsIntegerExpression (counterStep p).toNat isInt)

/-- Prefix drawn before a failing child at lane `k < laneCount p`. -/
def failingDrawing (blk : String) (legacy : Nat → Bool) (isInt : Bool) (p : Request)
    (k : Nat) : List DrawOp :=
  match resolve p with
  | .emptyEarly | .rejected _ => []
  | .constants =>
      constantDrawing k (toString p.nBits) (phaseExpression p) ++ constantLanePrefixOps k
  | .oscillators =>
      oscillatorDrawing blk legacy k (toString p.nBits) (toString p.latency)
        (toString (widthGuess p))
        (fun i => ddsIntegerExpression (phaseAccum p i).toNat isInt)
        (ddsIntegerExpression (counterStep p).toNat isInt) ++
        oscillatorLanePrefixOps blk (legacy k) k

theorem requestedDrawing_exact (blk : String) (legacy : Nat → Bool) (isInt : Bool) (p : Request) :
    (resolve p = .emptyEarly → requestedDrawing blk legacy isInt p = []) ∧
    (∀ err, resolve p = .rejected err → requestedDrawing blk legacy isInt p = []) ∧
    (resolve p = .constants →
      requestedDrawing blk legacy isInt p =
        constantDrawing (laneCount p) (toString p.nBits) (phaseExpression p)) ∧
    (resolve p = .oscillators →
      requestedDrawing blk legacy isInt p =
        oscillatorDrawing blk legacy (laneCount p) (toString p.nBits) (toString p.latency)
          (toString (widthGuess p))
          (fun i => ddsIntegerExpression (phaseAccum p i).toNat isInt)
          (ddsIntegerExpression (counterStep p).toNat isInt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [requestedDrawing, h]
  · intro err h; simp [requestedDrawing, h]
  · intro h; simp [requestedDrawing, h]
  · intro h; simp [requestedDrawing, h]

/-! ## Typed MATLAB value algebra, UTF-16, `isequal`/`isequaln`, and `validateattributes` -/

inductive CharInput where
  | text (s : String)
  | chars (units : List UInt16)

def character : CharInput → MValue
  | .text s => chars s
  | .chars u => charUnits u

def strcmp (v : MValue) (s : String) : Bool :=
  match v with
  | .cell [1, 1] [x] => sameValues x (chars s)
  | _ => sameValues v (chars s)

theorem utf16_consistency (s : String) :
    character (.text s) = character (.chars (utf16 s)) ∧
    utf16 s = s.toList.flatMap (fun c =>
      let n := c.toNat
      if n < 65536 then [n.toUInt16] else
      [(55296 + (n - 65536) / 1024).toUInt16, (56320 + (n - 65536) % 1024).toUInt16]) :=
  ⟨rfl, rfl⟩

theorem scalar_cell_strcmp (x : MValue) (s : String) :
    strcmp (.cell [1, 1] [x]) s = sameValues x (chars s) := rfl

theorem text_examples :
    strcmp (character (.chars [55348, 56606])) "𝄞" = true ∧
    strcmp (cellRow [character (.text "dds")]) "dds" = true ∧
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
  ⟨(Casper.Blocks.SincosFamily.array_equality_contract _ _ _ _ _ _).1,
   (Casper.Blocks.SincosFamily.array_equality_contract _ _ _ _ _ _).2,
   Casper.Blocks.SincosFamily.typed_array_contract _ _ _ _ _ _⟩

theorem cell_predicates (d e : List Nat) (xs ys : List MValue) :
    isequal (.cell d xs) (.cell e ys) = (d == e && compareCells false false xs ys) ∧
    isequaln (.cell d xs) (.cell e ys) = (d == e && compareCells false true xs ys) ∧
    sameValues (.cell d xs) (.cell e ys) = (d == e && compareCells true true xs ys) := by
  simp [isequal, isequaln, sameValues, Casper.Blocks.SincosFamily.compareValue]

theorem recursive_snapshot (d e : List Nat) (x y : MValue) (xs ys : List MValue) :
    sameValues (.cell d (x :: xs)) (.cell e (y :: ys)) =
      (d == e && (sameValues x y && compareCells true true xs ys)) :=
  Casper.Blocks.SincosFamily.typed_cell_contract _ _ _ _ _ _

theorem complex_examples :
    let v := fun i => MValue.array .single [1, 1] [⟨.finite 3, i⟩]
    let rpos := MValue.array .double [1, 1] [⟨.posInf, .finite 0⟩]
    let rneg := MValue.array .double [1, 1] [⟨.negInf, .finite 0⟩]
    let dnan := MValue.array .double [1, 1] [⟨.finite 3, .nan⟩]
    isequal (v (.finite 0)) (number .int64 3) = true ∧
    isequal rpos rneg = false ∧ isequaln rpos rneg = false ∧ sameValues rpos rneg = false ∧
    isequal (v .posInf) (v .negInf) = false ∧ isequaln (v .negInf) (v .posInf) = false ∧
    isequal (v .nan) (v .nan) = false ∧ isequaln (v .nan) (v .nan) = true ∧
    isequaln (v .nan) dnan = true ∧ sameValues (v .nan) dnan = false ∧
    sameValues (cellRow [v .nan]) (cellRow [v .nan]) = true ∧
    isequaln (v .nan) (v (.finite 0)) = false ∧
    sameValues (v .nan) (.array .single [1, 1] [⟨.finite 4, .nan⟩]) = false := by decide

theorem arbitrary_empty (a b : MClass) (d e : List Nat) :
    isequal (.array a d []) (.array b e []) = (d == e) ∧
    isequaln (.array a d []) (.array b e []) = (d == e) ∧
    sameValues (.array a d []) (.array b e []) = (a == b && d == e) ∧
    sameValues (.cell d []) (.cell e []) = (d == e) := by
  simp [array_predicates, cell_predicates, compareCells]

/-- MATLAB `validateattributes(x, {'numeric'}, ...)` accepts the 10 numeric
classes (`double`, `single`, `int8..64`, `uint8..64`) and rejects `logical`,
`char` and `cell`. -/
def isNumericClass : MClass → Bool
  | .char | .cell | .logical => false
  | _ => true

def numericInteger : MValue → Option Int
  | .array cls [1, 1] [⟨.finite q, .finite i⟩] =>
      if isNumericClass cls && i == 0 && q.den == 1 then some q.num else none
  | _ => none

theorem numericInteger_exact (c : MClass) (q i : Rat) :
    numericInteger (.array c [1, 1] [⟨.finite q, .finite i⟩]) =
      if c ≠ .char ∧ c ≠ .cell ∧ c ≠ .logical ∧ i = 0 ∧ q.den = 1 then some q.num else none := by
  cases c <;> simp [numericInteger, isNumericClass]

/-- Covers all 11 numeric/logical MATLAB classes: the 10 numeric classes pass
`validateattributes(..., {'numeric'}, {'scalar','real','finite','integer'})`,
while `logical` is rejected by `'numeric'` even though `isequal(true, uint8(1))`
is true. -/
theorem numeric_logical_classes :
    [.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32, .int64, .uint64].all
      (fun c => numericInteger (number c 1) == some 1) = true ∧
    numericInteger (number .logical 1) = none ∧
    isequal (number .logical 1) (number .uint8 1) = true ∧
    sameValues (number .logical 1) (number .uint8 1) = false ∧
    numericInteger (chars "1") = none ∧
    numericInteger (cellRow [number .double 1]) = none ∧
    numericInteger (.array .double [1, 1] [⟨.finite 1, .nan⟩]) = none ∧
    numericInteger (.array .double [1, 1] [⟨.posInf, .finite 0⟩]) = none ∧
    numericInteger (.array .double [1, 1] [⟨.negInf, .finite 0⟩]) = none ∧
    numericInteger (.array .double [1, 2] [⟨.finite 1, .finite 0⟩]) = none ∧
    numericInteger (number .double (1 / 2)) = none ∧
    numericInteger nanValue = none := by decide +kernel

/-! ## Mask arguments, `same_state_exact`, latency lookup and callback order -/

structure Arguments where
  freqDiv : MValue
  freq : MValue
  numLo : MValue
  nBits : MValue
  latency : MValue

def evaluated (r : Request) : Arguments :=
  ⟨number .double r.freqDiv, number .double r.freq, number .double r.numLo,
   number .double r.nBits, number .double r.latency⟩

def callback (a : Arguments) : List MValue :=
  [chars "freq_div", a.freqDiv, chars "freq", a.freq, chars "num_lo", a.numLo,
   chars "n_bits", a.nBits, chars "csp_latency", a.latency]

def legacyCallback (a : Arguments) : List MValue :=
  [chars "freq_div", a.freqDiv, chars "freq", a.freq, chars "num_lo", a.numLo,
   chars "n_bits", a.nBits, chars "latency", a.latency]

def initDefaultsMValue : MValue :=
  cellRow [chars "num_lo", number .double 1, chars "n_bits", number .double 8,
           chars "latency", number .double 2, chars "init_version", number .double 4]

def stateArgs (varargin : List MValue) : List MValue :=
  chars "defaults" :: initDefaultsMValue :: varargin

/-- Cell-element comparison modeling `any(strcmp(key, varargin(1:2:end)))` in
`dds_init.m:45`: because `varargin(1:2:end)` is already a cell array, MATLAB
compares each odd element directly against the character vector `key` without
unwrapping nested 1×1 scalar cells (agreeing with `getVar`, in contrast to
standalone `strcmp` used by `check_mask_type`). -/
def hasOddKey (key : String) : List MValue → Bool
  | k :: _ :: rest => sameValues k (chars key) || hasOddKey key rest
  | [k] => sameValues k (chars key)
  | [] => false

def lookupLatency (varargin : List MValue) : Option MValue :=
  if hasOddKey "csp_latency" varargin then
    getVar "csp_latency" varargin
  else
    getVar "latency" (stateArgs varargin)

def sameClass : MValue → MValue → Bool
  | .array a _ _, .array b _ _ => a == b
  | .cell _ _, .cell _ _ => true
  | _, _ => false

def exactFieldCheck (fs : Fields) : List MValue → Bool
  | name :: value :: rest =>
      fs.any (fun f => sameValues f.1 name && sameClass f.2 value && isequaln f.2 value) &&
        exactFieldCheck fs rest
  | [] => true
  | [_] => false

/-- Exact model of `casper_library/same_state_exact.m`: requires `same_state`
hit AND `UserData.parameters` to have exact field count `numel(varargin)/2`
with matching class and `isequaln` for every pair in `varargin`. -/
def sameStateExact (hash : HashCell) (u : UserData) (args : List MValue) : Bool :=
  if !sameState hash u args then false
  else match u.parameters with
  | none => false
  | some fs =>
      args.length % 2 == 0 && fs.length == args.length / 2 && exactFieldCheck fs args

theorem serialization (a : Arguments) :
    stateArgs (callback a) =
      [chars "defaults",
       .cell [1, 8] [chars "num_lo", number .double 1, chars "n_bits", number .double 8,
                     chars "latency", number .double 2, chars "init_version", number .double 4],
       chars "freq_div", a.freqDiv, chars "freq", a.freq, chars "num_lo", a.numLo,
       chars "n_bits", a.nBits, chars "csp_latency", a.latency] := rfl

theorem callback_lookup (a : Arguments) :
    let args := stateArgs (callback a)
    getVar "freq_div" args = some a.freqDiv ∧
    getVar "freq" args = some a.freq ∧
    getVar "num_lo" args = some a.numLo ∧
    getVar "n_bits" args = some a.nBits ∧
    lookupLatency (callback a) = some a.latency := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [callback, stateArgs, lookupLatency, hasOddKey, sameValues,
      getVar, firstValue]
    rfl

theorem legacy_callback_lookup (a : Arguments) :
    lookupLatency (legacyCallback a) = some a.latency := by
  simp only [legacyCallback, stateArgs, lookupLatency, hasOddKey, sameValues,
    getVar, firstValue]
  rfl

theorem missing_latency_fallback (fd f nl nb : MValue) :
    lookupLatency [chars "freq_div", fd, chars "freq", f, chars "num_lo", nl, chars "n_bits", nb] =
      some (number .double 2) := by
  have h1 : sameValues (chars "freq_div") (chars "csp_latency") = false := by decide
  have h2 : sameValues (chars "freq") (chars "csp_latency") = false := by decide
  have h3 : sameValues (chars "num_lo") (chars "csp_latency") = false := by decide
  have h4 : sameValues (chars "n_bits") (chars "csp_latency") = false := by decide
  have m1 : sameValues (chars "defaults") (chars "latency") = false := by decide
  have m2 : sameValues (chars "freq_div") (chars "latency") = false := by decide
  have m3 : sameValues (chars "freq") (chars "latency") = false := by decide
  have m4 : sameValues (chars "num_lo") (chars "latency") = false := by decide
  have m5 : sameValues (chars "n_bits") (chars "latency") = false := by decide
  simp only [lookupLatency, hasOddKey, h1, h2, h3, h4, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    stateArgs, initDefaultsMValue]
  rw [Casper.Blocks.SincosFamily.recursive_defaults "latency" _ _ (by
    simp [firstValue, m1, m2, m3, m4, m5])]
  rw [getVar]
  rfl

theorem csp_latency_overrides_legacy (x y : MValue) :
    lookupLatency [chars "latency", x, chars "csp_latency", y] = some y := by
  have m1 : sameValues (chars "latency") (chars "csp_latency") = false := by decide
  have m2 : sameValues (chars "csp_latency") (chars "csp_latency") = true := by decide
  simp [lookupLatency, hasOddKey, getVar, firstValue, m1, m2]

/-- Cell-element comparison in `any(strcmp(key, varargin(1:2:end)))` never
unwraps nested 1×1 scalar cells `{key}`, matching `getVar` and contrasting with
standalone `strcmp` (used by `check_mask_type`). -/
theorem hasOddKey_nested_cell_rejected (key : String) (v : MValue) (rest : List MValue) :
    hasOddKey key (cellRow [chars key] :: v :: rest) = hasOddKey key rest ∧
    hasOddKey key [cellRow [chars key]] = false ∧
    firstValue key (cellRow [chars key] :: v :: rest) = firstValue key rest ∧
    getVar key (cellRow [chars key] :: v :: rest) = getVar key rest ∧
    strcmp (cellRow [chars key]) key = true := by
  have hneq : sameValues (cellRow [chars key]) (chars key) = false := by
    simp [cellRow, chars, charUnits, sameValues, Casper.Blocks.SincosFamily.compareValue]
  have hdef : sameValues (cellRow [chars key]) (chars "defaults") = false := by
    simp [cellRow, chars, charUnits, sameValues, Casper.Blocks.SincosFamily.compareValue]
  have heq : sameValues (chars key) (chars key) = true := by
    simp only [chars, charUnits, sameValues, Casper.Blocks.SincosFamily.compareValue,
      beq_self_eq_true, Bool.true_and, Bool.or_true]
    induction utf16 key with
    | nil => rfl
    | cons u us ih =>
      simp [Casper.Blocks.SincosFamily.scalarEq, Casper.Blocks.SincosFamily.componentEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hasOddKey, hneq]
  · simp [hasOddKey, hneq]
  · simp [firstValue, hneq]
  · simp only [getVar, firstValue, hneq, Bool.false_eq_true, ↓reduceIte]
    cases firstValue key rest with
    | some w => rfl
    | none =>
      conv_lhs => unfold Casper.Blocks.SincosFamily.fallbackVar
      simp only [hdef, Bool.false_eq_true, ↓reduceIte]
  · simp [strcmp, cellRow, heq]

theorem same_state_exact_contract (hash : HashCell) (u : UserData) (args : List MValue) :
    sameStateExact hash u args = true ↔
      sameState hash u args = true ∧
      ∃ fs, u.parameters = some fs ∧ args.length % 2 = 0 ∧
        fs.length = args.length / 2 ∧ exactFieldCheck fs args = true := by
  unfold sameStateExact
  cases hs : sameState hash u args
  · simp
  · cases hp : u.parameters <;> simp [and_assoc]

theorem same_state_exact_collision_miss (hash : HashCell) (old : UserData) (a : Arguments)
    (h : old.snapshot.any (fun prev => sameValues prev (cellRow (stateArgs (callback a)))) = false) :
    sameStateExact hash old (stateArgs (callback a)) = false := by
  have hm := Casper.Blocks.SincosFamily.typed_snapshot_required hash old (stateArgs (callback a)) h
  simp [sameStateExact, hm]

theorem same_state_exact_examples :
    let hash : HashCell := fun _ => 42
    let args := stateArgs (callback (evaluated ⟨4, 1, 2, 8, 3⟩))
    let saved := savedData hash false (cellRow args) args
    let extra := { saved with parameters := saved.parameters.map (fun fs => (chars "extra", number .double 0) :: fs) }
    let badClass := { saved with parameters := saved.parameters.map (fun fs =>
      fs.map (fun kv => if sameValues kv.1 (chars "n_bits") then (kv.1, number .uint8 8) else kv)) }
    let dupArgs := [chars "n_bits", number .double 8, chars "n_bits", number .double 8]
    let dupSaved := savedData hash false (cellRow dupArgs) dupArgs
    sameStateExact hash saved args = true ∧
    sameStateExact hash extra args = false ∧
    sameStateExact hash badClass args = false ∧
    sameState hash dupSaved dupArgs = true ∧
    sameStateExact hash dupSaved dupArgs = false := by decide +kernel

theorem same_state_exact_imaginary_change_miss (hash : HashCell) :
    let a := MValue.array .double [1, 1] [⟨.finite 3, .finite 1⟩]
    let b := MValue.array .double [1, 1] [⟨.finite 3, .finite 2⟩]
    let mk := fun x => Arguments.mk (number .double 4) (number .double 1)
      (number .double 2) (number .double 8) x
    sameValues a b = false ∧
    sameStateExact hash
      (savedData hash false (cellRow (stateArgs (callback (mk a)))) (stateArgs (callback (mk a))))
      (stateArgs (callback (mk b))) = false := by
  refine ⟨by decide, ?_⟩
  apply same_state_exact_collision_miss
  simp only [savedData, Bool.false_eq_true, ↓reduceIte]
  decide

theorem ordinary_save (hash : HashCell) (lib persist : Bool) (old : UserData)
    (ok : MValue → Bool) (a : Arguments) :
    let args := stateArgs (callback a)
    saveState hash lib persist old ok args =
      .write (if lib then { state := some emptyArray, parameters := some (fieldsOf args) }
        else { state := some (number .uint32 (hash (cellRow args)).toNat),
               parameters := some (fieldsOf args), version := some (number .double 3),
               snapshot := some (cellRow args) }) true := by
  simp [saveState, savedData, Casper.Blocks.SincosFamily.hashValue, stateArgs, callback,
    chars, charUnits]

theorem delete_invalidates (hash : HashCell) (old : UserData) (args : List MValue)
    (h : old.parameters.isSome) :
    sameStateExact hash (invalidate old) args = false := by
  have hm := Casper.Blocks.SincosFamily.invalidated_miss hash old args h
  simp [sameStateExact, hm]

/-! ## Empty-parameter precheck in `same_state` (wired ahead of cache hit) -/

structure Probe where
  evaluatedField : Bool
  source : String
  result : Option MValue

inductive Validation where
  | ok | rethrow | emptyMaskParamError
  deriving DecidableEq, Repr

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

def isEvaluatedParam (k : MValue) : Bool :=
  sameValues k (chars "freq_div") || sameValues k (chars "freq") ||
  sameValues k (chars "num_lo") || sameValues k (chars "n_bits") ||
  sameValues k (chars "csp_latency")

theorem evaluated_param_keys :
    ["freq_div", "freq", "num_lo", "n_bits", "csp_latency"].all
      (fun n => isEvaluatedParam (chars n)) = true ∧
    isEvaluatedParam (chars "defaults") = false ∧
    isEvaluatedParam (chars "latency") = false := by decide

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

theorem precheck_skip_other (source : MValue → String) (result : MValue → Option MValue)
    (k v : MValue) (rest : List MValue) (hk : isEvaluatedParam k = false) :
    precheck (fun x => ⟨isEvaluatedParam x, source x, result x⟩) (k :: v :: rest) =
      precheck (fun x => ⟨isEvaluatedParam x, source x, result x⟩) rest := by
  simp [precheck, validate, hk]

theorem nonempty_evaluated_ok (v : MValue) (p : Probe) (h : v.shape.contains 0 = false) :
    validate v p = .ok := by
  rw [validate, h]
  rfl

theorem empty_probes :
    [[0, 0], [0, 2], [2, 0], [3, 0, 2]].all (fun d =>
      let v := MValue.array .uint32 d []
      decide (validate v ⟨true, "expr", some (number .single 0)⟩ = .emptyMaskParamError ∧
        validate v ⟨true, "expr", none⟩ = .rethrow ∧
        validate v ⟨true, "expr", some (.cell [0, 2] [])⟩ = .ok ∧
        validate v ⟨true, "", none⟩ = .ok ∧ validate v ⟨false, "expr", none⟩ = .ok)) = true := by
  decide

/-! ## Typed upfront validation and complete `dds_init.m` callback trace -/

inductive TypedOutcome where
  | emptyEarly
  | constants (req : Request)
  | oscillators (req : Request)
  | rejected (reason : String)
  deriving DecidableEq, Repr

/-- Exact typed validation sequence of `dds_init.m:51-67` + `dds_counter_params.m`.
When `num_lo = 0`, none of `n_bits`, `freq`, `freq_div`, `latency` are validated.
When `counter_step = 0`, `latency` is not validated (even if non-numeric/NaN). -/
def validateTypedArgs (varargin : List MValue) : TypedOutcome :=
  let args := stateArgs varargin
  let vFd := getVar "freq_div" args
  let vF := getVar "freq" args
  let vNl := getVar "num_lo" args
  let vNb := getVar "n_bits" args
  let vLat := lookupLatency varargin
  match vNl.bind numericInteger with
  | none => .rejected "validateattributes:num_lo"
  | some nl =>
      if nl < 0 then .rejected "validateattributes:num_lo"
      else if nl = 0 then .emptyEarly
      else match vNb.bind numericInteger with
      | none => .rejected "validateattributes:n_bits"
      | some nb =>
          if nb ≤ 0 then .rejected "validateattributes:n_bits"
          else match vF.bind numericInteger with
          | none => .rejected "validateattributes:freq"
          | some f =>
              if f < 0 then .rejected "validateattributes:freq"
              else match vFd.bind numericInteger with
              | none => .rejected "validateattributes:freq_div"
              | some fd =>
                  if fd ≤ 0 then .rejected "validateattributes:freq_div"
                  else if ¬ PowerOfTwo nl then .rejected "dds_init:InvalidLaneCount"
                  else if ¬ PowerOfTwo fd ∨ fd < nl then .rejected "dds_init:InvalidDivisor"
                  else
                    let base : Request := ⟨fd, f, nl, nb, 0⟩
                    if counterStep base = 0 then
                      .constants ⟨fd, f, nl, nb, (vLat.bind numericInteger).getD 0⟩
                    else match vLat.bind numericInteger with
                    | none => .rejected "validateattributes:latency"
                    | some lat =>
                        if lat ≤ 0 then .rejected "validateattributes:latency"
                        else .oscillators ⟨fd, f, nl, nb, lat⟩

theorem validateTypedArgs_evaluated (r : Request) :
    validateTypedArgs (callback (evaluated r)) =
      match resolve r with
      | .emptyEarly => .emptyEarly
      | .constants => .constants r
      | .oscillators => .oscillators r
      | .rejected .negativeLanes => .rejected "validateattributes:num_lo"
      | .rejected .nonpositiveBits => .rejected "validateattributes:n_bits"
      | .rejected .negativeFreq => .rejected "validateattributes:freq"
      | .rejected .nonpositiveDivisor => .rejected "validateattributes:freq_div"
      | .rejected .invalidLaneCount => .rejected "dds_init:InvalidLaneCount"
      | .rejected .invalidDivisor => .rejected "dds_init:InvalidDivisor"
      | .rejected .nonpositiveLatency => .rejected "validateattributes:latency" := by
  have hlk := callback_lookup (evaluated r)
  have hnum : ∀ z : Int, numericInteger (number .double z) = some z := by
    intro z; simp [numericInteger, number, isNumericClass]
  unfold validateTypedArgs
  dsimp only
  rw [hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2]
  simp only [Option.bind_some, evaluated, hnum, Option.getD_some]
  unfold resolve branch validateRequest
  by_cases h1 : r.numLo < 0
  · simp [h1]
  by_cases h2 : r.numLo = 0
  · simp [h2]
  by_cases h3 : r.nBits ≤ 0
  · simp [h1, h2, h3]
  by_cases h4 : r.freq < 0
  · simp [h1, h2, h3, h4]
  by_cases h5 : r.freqDiv ≤ 0
  · simp [h1, h2, h3, h4, h5]
  by_cases h6 : PowerOfTwo r.numLo
  · by_cases h7 : ¬ PowerOfTwo r.freqDiv ∨ r.freqDiv < r.numLo
    · simp [h1, h2, h3, h4, h5, h6, h7]
    · by_cases h8 : counterStep r = 0
      · have hbase : counterStep ⟨r.freqDiv, r.freq, r.numLo, r.nBits, 0⟩ = 0 := h8
        simp [h1, h2, h3, h4, h5, h6, h7, h8, hbase]
      · have hbase : counterStep ⟨r.freqDiv, r.freq, r.numLo, r.nBits, 0⟩ ≠ 0 := h8
        by_cases h9 : r.latency ≤ 0
        · simp [h1, h2, h3, h4, h5, h6, h7, h8, hbase, h9]
        · simp [h1, h2, h3, h4, h5, h6, h7, h8, hbase, h9]
  · simp [h1, h2, h3, h4, h5, h6]

/-- Constant mode skips latency validation even when latency is NaN or non-numeric. -/
theorem constant_skips_nonnumeric_latency :
    validateTypedArgs (callback ⟨number .double 4, number .double 2, number .double 4,
      number .double 10, nanValue⟩) = .constants ⟨4, 2, 4, 10, 0⟩ ∧
    validateTypedArgs (callback ⟨number .double 4, number .double 1, number .double 2,
      number .double 8, nanValue⟩) = .rejected "validateattributes:latency" ∧
    validateTypedArgs (callback ⟨number .double 4, number .double 1, number .logical 1,
      number .double 8, number .double 2⟩) = .rejected "validateattributes:num_lo" := by
  refine ⟨?_, ?_, ?_⟩
  · have hlk := callback_lookup ⟨number .double 4, number .double 2, number .double 4,
      number .double 10, nanValue⟩
    unfold validateTypedArgs; dsimp only
    rw [hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2]
    decide
  · have hlk := callback_lookup ⟨number .double 4, number .double 1, number .double 2,
      number .double 8, nanValue⟩
    unfold validateTypedArgs; dsimp only
    rw [hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2]
    decide
  · have hlk := callback_lookup ⟨number .double 4, number .double 1, number .logical 1,
      number .double 8, number .double 2⟩
    unfold validateTypedArgs; dsimp only
    rw [hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2]
    decide

inductive Event where
  | checkMask
  | mismatch
  | validation (v : Validation)
  | hit
  | miss
  | lookup (name : String) (v : Option MValue)
  | typedReject (reason : String)
  | munge (library : Bool) (args : List MValue)
  | expire (ud : UserData)
  | deleteLines
  | draw (ops : List DrawOp)
  | childError (lane : Nat)
  | clean
  | annotate (text : String)
  | save (result : Casper.Blocks.SincosFamily.SaveResult)

def redrawChecked (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (failAt : Option Nat) (hash : HashCell) (lib : Bool) (old : UserData)
    (varargin : List MValue) : List Event :=
  let args := stateArgs varargin
  let lookups : List Event :=
    [.lookup "freq_div" (getVar "freq_div" args),
     .lookup "freq" (getVar "freq" args),
     .lookup "num_lo" (getVar "num_lo" args),
     .lookup "n_bits" (getVar "n_bits" args),
     .lookup "latency" (lookupLatency varargin)]
  match validateTypedArgs varargin with
  | .rejected reason => lookups ++ [.typedReject reason]
  | .emptyEarly =>
      let expired := invalidate old
      lookups ++ [.munge lib varargin, .expire expired, .deleteLines,
        .clean, .annotate "",
        .save (saveState hash lib false expired (fun _ => true) args)]
  | .constants req | .oscillators req =>
      let expired := invalidate old
      let head := lookups ++ [.munge lib varargin, .expire expired, .deleteLines]
      match failAt with
      | some k =>
          if k < laneCount req then
            head ++ [.draw (failingDrawing blk legacy isInt req k), .childError k]
          else
            head ++ [.draw (requestedDrawing blk legacy isInt req),
              .clean, .annotate (annotationText req.freq req.freqDiv),
              .save (saveState hash lib false expired (fun _ => true) args)]
      | none =>
          head ++ [.draw (requestedDrawing blk legacy isInt req),
            .clean, .annotate (annotationText req.freq req.freqDiv),
            .save (saveState hash lib false expired (fun _ => true) args)]

def initializeChecked (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (failAt : Option Nat) (mask : MValue) (probe : MValue → Probe) (hash : HashCell)
    (lib : Bool) (old : UserData) (varargin : List MValue) : List Event :=
  if !strcmp mask "dds" then [.checkMask, .mismatch] else
  let args := stateArgs varargin
  let checked := precheck probe args
  [.checkMask, .validation checked] ++
    if checked ≠ .ok then []
    else if sameStateExact hash old args then [.hit]
    else .miss :: redrawChecked blk legacy isInt failAt hash lib old varargin

def catalogInitChecked (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (failAt : Option Nat) (mask : MValue) (source : MValue → String)
    (result : MValue → Option MValue) (hash : HashCell) (lib : Bool)
    (old : UserData) (a : Arguments) : List Event :=
  initializeChecked blk legacy isInt failAt mask
    (fun k => ⟨isEvaluatedParam k, source k, result k⟩) hash lib old (callback a)

def catalogInit (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (mask : MValue) (source : MValue → String) (result : MValue → Option MValue)
    (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments) : List Event :=
  catalogInitChecked blk legacy isInt none mask source result hash lib old a

theorem callback_order (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (failAt : Option Nat) (mask : MValue) (probe : MValue → Probe) (hash : HashCell)
    (lib : Bool) (old : UserData) (varargin : List MValue) :
    let args := stateArgs varargin
    let checked := precheck probe args
    initializeChecked blk legacy isInt failAt mask probe hash lib old varargin =
      if strcmp mask "dds" then
        if checked = .ok then
          if sameStateExact hash old args then [.checkMask, .validation .ok, .hit]
          else [.checkMask, .validation .ok, .miss] ++
            redrawChecked blk legacy isInt failAt hash lib old varargin
        else [.checkMask, .validation checked]
      else [.checkMask, .mismatch] := by
  dsimp only
  cases hm : strcmp mask "dds" <;> cases hp : precheck probe (stateArgs varargin) <;>
    cases hh : sameStateExact hash old (stateArgs varargin) <;>
    simp [initializeChecked, hm, hp, hh]

theorem validation_precedes_hit (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (failAt : Option Nat) (hash : HashCell) (lib : Bool) (old : UserData)
    (varargin : List MValue) (probe : MValue → Probe) (e : Validation)
    (h : precheck probe (stateArgs varargin) = e) (bad : e ≠ .ok) :
    initializeChecked blk legacy isInt failAt (chars "dds") probe hash lib old varargin =
      [.checkMask, .validation e] := by
  rw [callback_order]
  simp only [h, bad, ite_false]
  rfl

theorem catalog_validation (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (source : MValue → String) (result : MValue → Option MValue) (hash : HashCell)
    (lib : Bool) (old : UserData) (a : Arguments) (e : Validation) (bad : e ≠ .ok)
    (h : precheck (fun k => ⟨isEvaluatedParam k, source k, result k⟩) (callback a) = e) :
    catalogInit blk legacy isInt (chars "dds") source result hash lib old a =
      [.checkMask, .validation e] := by
  apply validation_precedes_hit _ _ _ _ _ _ _ _ _ _ _ bad
  rw [stateArgs, precheck_skip_other source result (chars "defaults") initDefaultsMValue
    (callback a) (by decide)]
  exact h

theorem invalid_even_on_hit (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments)
    (h : a.freqDiv.shape.contains 0 = true)
    (hit : sameStateExact hash old (stateArgs (callback a)) = true) :
    sameStateExact hash old (stateArgs (callback a)) = true ∧
    catalogInit blk legacy isInt (chars "dds") (fun _ => "x")
      (fun _ => some (number .double 1)) hash lib old a =
      [.checkMask, .validation .emptyMaskParamError] ∧
    catalogInit blk legacy isInt (chars "dds") (fun _ => "x")
      (fun _ => none) hash lib old a =
      [.checkMask, .validation .rethrow] := by
  refine ⟨hit, ?_, ?_⟩ <;> apply catalog_validation <;> try decide
  all_goals
    have he : isEvaluatedParam (chars "freq_div") = true := by decide
    simp only [callback, precheck, validate, h, he]
    rfl

/-- Upfront validation failure in `dds_init.m:51-67` terminates immediately
after parameter lookups, before `munge_block`, `invalidate_state`,
`delete_lines`, child drawing, `clean_blocks`, annotation, or `save_state`. -/
theorem validation_precedes_munge_and_delete (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (failAt : Option Nat) (hash : HashCell) (lib : Bool) (old : UserData)
    (varargin : List MValue) (reason : String)
    (hrej : validateTypedArgs varargin = .rejected reason) :
    let args := stateArgs varargin
    redrawChecked blk legacy isInt failAt hash lib old varargin =
      [.lookup "freq_div" (getVar "freq_div" args),
       .lookup "freq" (getVar "freq" args),
       .lookup "num_lo" (getVar "num_lo" args),
       .lookup "n_bits" (getVar "n_bits" args),
       .lookup "latency" (lookupLatency varargin),
       .typedReject reason] := by
  simp [redrawChecked, hrej]

/-- CASPER-215 callback contract: positive lanes with `n_bits ≤ 0` abort before
`munge_block`, `delete_lines` and any child creation or wiring. -/
theorem zero_width_aborts_before_munge (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (failAt : Option Nat) (source : MValue → String) (result : MValue → Option MValue)
    (hash : HashCell) (lib : Bool) (old : UserData) (r : Request)
    (hl : 0 < r.numLo) (hw : r.nBits ≤ 0)
    (miss : sameStateExact hash old (stateArgs (callback (evaluated r))) = false) :
    let a := evaluated r
    catalogInitChecked blk legacy isInt failAt (chars "dds") source result hash lib old a =
      [.checkMask, .validation .ok, .miss,
       .lookup "freq_div" (some a.freqDiv),
       .lookup "freq" (some a.freq),
       .lookup "num_lo" (some a.numLo),
       .lookup "n_bits" (some a.nBits),
       .lookup "latency" (some a.latency),
       .typedReject "validateattributes:n_bits"] := by
  dsimp only
  have hm : strcmp (chars "dds") "dds" = true := by decide
  have hp : precheck (fun k => ⟨isEvaluatedParam k, source k, result k⟩)
      (stateArgs (callback (evaluated r))) = .ok := by
    simp [stateArgs, initDefaultsMValue, callback, evaluated, precheck, validate, cellRow,
      number, MValue.shape]
  have hrej : validateTypedArgs (callback (evaluated r)) = .rejected "validateattributes:n_bits" := by
    rw [validateTypedArgs_evaluated, (zero_width_rejected r hl hw).2.2]
  have hlk := callback_lookup (evaluated r)
  rw [catalogInitChecked, callback_order]
  simp only [hm, hp, miss, ↓reduceIte, Bool.false_eq_true, redrawChecked, hrej,
    hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2]
  rfl

/-- Child failure at lane `k < laneCount r` short-circuits after `delete_lines`
invalidated `UserData`, drawing only lanes `0..k-1` plus lane `k`'s prefix and
skipping cleanup, annotation and `save_state`, so the next callback misses. -/
theorem child_error_short_circuits (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (k : Nat) (source : MValue → String) (result : MValue → Option MValue)
    (hash : HashCell) (lib : Bool) (old : UserData) (r : Request)
    (hvalid : resolve r = .constants ∨ resolve r = .oscillators)
    (hk : k < laneCount r)
    (miss : sameStateExact hash old (stateArgs (callback (evaluated r))) = false)
    (hparam : old.parameters.isSome) :
    let a := evaluated r
    let args := stateArgs (callback a)
    catalogInitChecked blk legacy isInt (some k) (chars "dds") source result hash lib old a =
      [.checkMask, .validation .ok, .miss,
       .lookup "freq_div" (some a.freqDiv),
       .lookup "freq" (some a.freq),
       .lookup "num_lo" (some a.numLo),
       .lookup "n_bits" (some a.nBits),
       .lookup "latency" (some a.latency),
       .munge lib (callback a),
       .expire (invalidate old), .deleteLines,
       .draw (failingDrawing blk legacy isInt r k), .childError k] ∧
    sameStateExact hash (invalidate old) args = false := by
  dsimp only
  refine ⟨?_, delete_invalidates hash old _ hparam⟩
  have hm : strcmp (chars "dds") "dds" = true := by decide
  have hp : precheck (fun k => ⟨isEvaluatedParam k, source k, result k⟩)
      (stateArgs (callback (evaluated r))) = .ok := by
    simp [stateArgs, initDefaultsMValue, callback, evaluated, precheck, validate, cellRow,
      number, MValue.shape]
  have hlk := callback_lookup (evaluated r)
  rw [catalogInitChecked, callback_order]
  simp only [hm, hp, miss, ↓reduceIte, Bool.false_eq_true, redrawChecked]
  rcases hvalid with hc | ho
  · have ht : validateTypedArgs (callback (evaluated r)) = .constants r := by
      rw [validateTypedArgs_evaluated, hc]
    simp only [ht, hk, ↓reduceIte, hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2]
    rfl
  · have ht : validateTypedArgs (callback (evaluated r)) = .oscillators r := by
      rw [validateTypedArgs_evaluated, ho]
    simp only [ht, hk, ↓reduceIte, hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2]
    rfl

/-! ## `reuse_block` preserved omitted parameters -/

theorem reuse_preserves_omitted (template existing : List (String × String)) (h : Nat)
    (path : String) (b : Casper.Blocks.SincosFamily.Child) (k : String)
    (homit : k ∉ b.settings.map Prod.fst) :
    (Casper.Blocks.LoOscFamily.appliedParams template existing (.update h b)).bind
      (fun ps => ps.lookup k) = existing.lookup k ∧
    (Casper.Blocks.LoOscFamily.appliedParams template existing (.add path b)).bind
      (fun ps => ps.lookup k) = template.lookup k ∧
    (Casper.Blocks.LoOscFamily.appliedParams template existing (.replace h path b)).bind
      (fun ps => ps.lookup k) = template.lookup k ∧
    Casper.Blocks.LoOscFamily.appliedParams template existing .multiple = none :=
  Casper.Blocks.LoOscFamily.reuse_preserves_omitted template existing h path b k homit

theorem reuse_omitted_examples :
    let outNode := sinOutportNode 0
    let tpl := [("Port", "1")]
    let cur := [("Port", "7")]
    let loNode := loConstNode 0 "8" "0"
    let loTpl := [("n_bits", "0"), ("phase", "0"), ("Tag", "")]
    let loCur := [("n_bits", "4"), ("phase", "1"), ("Tag", "custom")]
    Casper.Blocks.LoOscFamily.appliedParams tpl cur (.update 5 outNode) = some [("Port", "7")] ∧
    Casper.Blocks.LoOscFamily.appliedParams tpl cur (.replace 5 "top/sin0" outNode) =
      some [("Port", "1")] ∧
    Casper.Blocks.LoOscFamily.appliedParams loTpl loCur (.update 6 loNode) =
      some [("n_bits", "8"), ("phase", "0"), ("Tag", "custom")] ∧
    Casper.Blocks.LoOscFamily.appliedParams loTpl loCur (.replace 6 "top/lo_const0" loNode) =
      some [("n_bits", "8"), ("phase", "0"), ("Tag", "")] := by decide

/-- CASPER-344 regression fixture contract through live `csp_latency` callback
lookup, validation, resolution and structural drawing counts. -/
theorem fixture_callback_contract :
    let oscReq : Request := ⟨4, 1, 2, 8, 3⟩
    let constReq : Request := ⟨4, 2, 4, 10, 1⟩
    validateTypedArgs (callback (evaluated oscReq)) = .oscillators oscReq ∧
    validateTypedArgs (callback (evaluated constReq)) = .constants constReq ∧
    (drawingNodes (requestedDrawing "top/dds" (fun _ => false) false oscReq)).length = 8 ∧
    (drawingWires (requestedDrawing "top/dds" (fun _ => false) false oscReq)).length = 6 ∧
    (drawingNodes (requestedDrawing "top/dds" (fun _ => false) false constReq)).length = 12 ∧
    (drawingWires (requestedDrawing "top/dds" (fun _ => false) false constReq)).length = 8 ∧
    annotationText oscReq.freq oscReq.freqDiv = "lo at -1/4" ∧
    annotationText constReq.freq constReq.freqDiv = "lo at -2/4" := by
  dsimp only
  rw [validateTypedArgs_evaluated, validateTypedArgs_evaluated]
  decide

/-- Concrete MATLAB `any(strcmp('csp_latency', varargin(1:2:end)))` cell-element
regression contracts: a nested 1×1 scalar-cell key `{'csp_latency'}` in
`varargin` is rejected by both `hasOddKey` and `getVar`, falling back to an
explicit `'latency'` key or the initializer default `latency = 2` (and
validating as `.oscillators ⟨4, 1, 2, 8, 2⟩`), in contrast to standalone
`strcmp` used by `check_mask_type`. -/
theorem nested_cell_csp_latency_fallback :
    let v1 : List MValue :=
      [cellRow [chars "csp_latency"], number .double 5, chars "latency", number .double 7]
    let v2 : List MValue :=
      [chars "freq_div", number .double 4, chars "freq", number .double 1,
       chars "num_lo", number .double 2, chars "n_bits", number .double 8,
       cellRow [chars "csp_latency"], number .double 3]
    hasOddKey "csp_latency" v1 = false ∧
    getVar "csp_latency" v1 = some nanValue ∧
    lookupLatency v1 = some (number .double 7) ∧
    hasOddKey "csp_latency" v2 = false ∧
    getVar "csp_latency" v2 = some nanValue ∧
    lookupLatency v2 = some (number .double 2) ∧
    validateTypedArgs v2 = .oscillators ⟨4, 1, 2, 8, 2⟩ ∧
    strcmp (cellRow [chars "dds"]) "dds" = true := by
  dsimp only
  have hlat : lookupLatency [chars "freq_div", number .double 4,
      chars "freq", number .double 1, chars "num_lo", number .double 2,
      chars "n_bits", number .double 8, cellRow [chars "csp_latency"], number .double 3] =
      some (number .double 2) := by
    have ho : hasOddKey "csp_latency" [chars "freq_div", number .double 4,
        chars "freq", number .double 1, chars "num_lo", number .double 2,
        chars "n_bits", number .double 8, cellRow [chars "csp_latency"], number .double 3] =
        false := rfl
    simp only [lookupLatency, ho, Bool.false_eq_true, ↓reduceIte, stateArgs, initDefaultsMValue]
    rw [Casper.Blocks.SincosFamily.recursive_defaults "latency" _ _ rfl]
    rw [getVar]
    rfl
  have hgv1 : getVar "csp_latency"
      [cellRow [chars "csp_latency"], number .double 5, chars "latency", number .double 7] =
      some nanValue := by
    rw [getVar]
    have hfv : firstValue "csp_latency"
        [cellRow [chars "csp_latency"], number .double 5, chars "latency", number .double 7] =
        none := rfl
    rw [hfv]
    have d1 : sameValues (cellRow [chars "csp_latency"]) (chars "defaults") = false := rfl
    have d2 : sameValues (chars "latency") (chars "defaults") = false := rfl
    unfold Casper.Blocks.SincosFamily.fallbackVar
    simp only [d1, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar
    simp only [d2, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar
    rfl
  have hlat1 : lookupLatency
      [cellRow [chars "csp_latency"], number .double 5, chars "latency", number .double 7] =
      some (number .double 7) := by
    have ho : hasOddKey "csp_latency"
        [cellRow [chars "csp_latency"], number .double 5, chars "latency", number .double 7] =
        false := rfl
    simp only [lookupLatency, ho, Bool.false_eq_true, ↓reduceIte]
    rw [getVar]
    rfl
  have hgv2 : getVar "csp_latency"
      [chars "freq_div", number .double 4, chars "freq", number .double 1,
       chars "num_lo", number .double 2, chars "n_bits", number .double 8,
       cellRow [chars "csp_latency"], number .double 3] =
      some nanValue := by
    rw [getVar]
    have hfv : firstValue "csp_latency"
        [chars "freq_div", number .double 4, chars "freq", number .double 1,
         chars "num_lo", number .double 2, chars "n_bits", number .double 8,
         cellRow [chars "csp_latency"], number .double 3] = none := rfl
    rw [hfv]
    have d1 : sameValues (chars "freq_div") (chars "defaults") = false := rfl
    have d2 : sameValues (chars "freq") (chars "defaults") = false := rfl
    have d3 : sameValues (chars "num_lo") (chars "defaults") = false := rfl
    have d4 : sameValues (chars "n_bits") (chars "defaults") = false := rfl
    have d5 : sameValues (cellRow [chars "csp_latency"]) (chars "defaults") = false := rfl
    unfold Casper.Blocks.SincosFamily.fallbackVar
    simp only [d1, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar
    simp only [d2, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar
    simp only [d3, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar
    simp only [d4, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar
    simp only [d5, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar
    rfl
  refine ⟨rfl, hgv1, hlat1, rfl, hgv2, hlat, ?_, rfl⟩
  have hfd : getVar "freq_div" (stateArgs [chars "freq_div", number .double 4,
      chars "freq", number .double 1, chars "num_lo", number .double 2,
      chars "n_bits", number .double 8, cellRow [chars "csp_latency"], number .double 3]) =
      some (number .double 4) := by rw [getVar]; rfl
  have hf : getVar "freq" (stateArgs [chars "freq_div", number .double 4,
      chars "freq", number .double 1, chars "num_lo", number .double 2,
      chars "n_bits", number .double 8, cellRow [chars "csp_latency"], number .double 3]) =
      some (number .double 1) := by rw [getVar]; rfl
  have hnl : getVar "num_lo" (stateArgs [chars "freq_div", number .double 4,
      chars "freq", number .double 1, chars "num_lo", number .double 2,
      chars "n_bits", number .double 8, cellRow [chars "csp_latency"], number .double 3]) =
      some (number .double 2) := by rw [getVar]; rfl
  have hnb : getVar "n_bits" (stateArgs [chars "freq_div", number .double 4,
      chars "freq", number .double 1, chars "num_lo", number .double 2,
      chars "n_bits", number .double 8, cellRow [chars "csp_latency"], number .double 3]) =
      some (number .double 8) := by rw [getVar]; rfl
  have hn2 : numericInteger (number .double 2) = some 2 := rfl
  have hn8 : numericInteger (number .double 8) = some 8 := rfl
  have hn1 : numericInteger (number .double 1) = some 1 := rfl
  have hn4 : numericInteger (number .double 4) = some 4 := rfl
  have hp2 : PowerOfTwo 2 := by decide
  have hp4 : PowerOfTwo 4 := by decide
  have hstep : counterStep ⟨4, 1, 2, 8, 0⟩ ≠ 0 := by decide
  unfold validateTypedArgs
  dsimp only
  rw [hfd, hf, hnl, hnb, hlat]
  simp only [Option.bind_some, hn2, hn8, hn1, hn4, hp2, hp4, hstep, ↓reduceIte]
  norm_num

/-- Standalone `strcmp` in `check_mask_type(blk, 'dds')` accepts a 1×1 scalar
cell `{'dds'}` identically to the character vector `'dds'`, contrasting with
cell-element comparison in `hasOddKey`. -/
theorem scalar_cell_mask_type_accepted (blk : String) (legacy : Nat → Bool) (isInt : Bool)
    (failAt : Option Nat) (probe : MValue → Probe) (hash : HashCell)
    (lib : Bool) (old : UserData) (varargin : List MValue) :
    initializeChecked blk legacy isInt failAt (cellRow [chars "dds"]) probe hash lib old varargin =
      initializeChecked blk legacy isInt failAt (chars "dds") probe hash lib old varargin := by
  rw [callback_order, callback_order]
  have h1 : strcmp (cellRow [chars "dds"]) "dds" = true := by decide
  have h2 : strcmp (chars "dds") "dds" = true := by decide
  simp only [h1, h2, ↓reduceIte]

end Casper.Dds
