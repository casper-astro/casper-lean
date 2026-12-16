/-
  The resolved `casper_library_delays/delay_srl` drawing and MATLAB frontend model.

  Source: xzackli/mlib_devel, 6989d899ee09873333fdad1b6c182869bcfa027f,
  casper_library/delay_srl_init.m and casper_library_delays.slx, SID 115.
  This is delay_srl (first FF, then SRL), not delay_slr.

  Key behaviors at 6989d899e:
  - Mask defaults are DelayLen=-1, async='off' (with saved empty subsystem and
    legacy UserData_115 hash 98542415 without a v3 snapshot).
  - Initializer fallback defaults are DelayLen=1, async='off', block_version=1.
  - Callback order: check_mask_type('delay_srl') -> get_var (first key in 1:2:end) ->
    logical-to-double + validateattributes (numeric, scalar, real, finite, integer,
    <= double(intmax('int32')) = 2147483647) -> double(DelayLen) -> same_state (v3
    cross-class isequal version 3, nonempty hash, recursive class/size/isequaln
    snapshot, plus empty evaluated mask-param check via eval_param/slResolve) ->
    munge_block -> set_param('UserData', []) -> delete_lines (invalidate_state) ->
    early return on DelayLen < 0 -> explicit in (Port 1) then en (Port 2) ->
    optional arnold terminator when DelayLen == 0 -> delay_ff (latency 1, no
    reg_retiming written) -> delay_sr (latency sprintf('%d', DelayLen-1),
    reg_retiming='on') -> out (Port 1) -> clean_blocks -> save_state.
-/
import CasperLean.Blocks.Delay
import CasperLean.Blocks.DelaySlrComplete

namespace Casper.Blocks.DelaySrl

open Casper.HW

/-- Signed 32-bit integer maximum enforced by `validateattributes(..., '<=', double(intmax('int32')))`.
Every positive accepted delay satisfies `1 ≤ D ≤ maxDelayLen < 2^53`, so binary64
conversion, `D - 1` subtraction, and `sprintf('%d', D - 1)` are exact (CASPER-418). -/
def maxDelayLen : ℕ := 2147483647

/-- The complete resolved-integer parameter domain. The defaults here are the
library mask values, not the initializer's fallback values. -/
structure Config where
  delayLen : ℤ := -1
  async : Bool := false
  deriving DecidableEq, Repr

def libraryDefault : Config := ⟨-1, false⟩
def initializerDefault : Config := ⟨1, false⟩

inductive Node | din | en | ff | sr | dout | arnold
  deriving DecidableEq, Repr

def nodeName : Node → String
  | .din => "in"
  | .en => "en"
  | .ff => "delay_ff"
  | .sr => "delay_sr"
  | .dout => "out"
  | .arnold => "arnold"

/-- The existing optional-value semantics of a native synchronous Delay.
`syncSem_eq_native` proves the bridge to the actual native runner
for every positive child latency. Current-sample presence is significant. -/
def syncSem (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  #[delaySlrPrefix L ins T]

/-- Exactly the behavior-relevant parameters explicitly written by the
initializer. `retimingSpecified` distinguishes the FF from the SRL. -/
def childParams (async : Bool) (L : ℕ) (retimingSpecified : Bool) :
    List (String × String) :=
  [("en", Prim.onOff async), ("latency", toString L)] ++
    if retimingSpecified then [("reg_retiming", "on")] else []

/-- Executable child semantics, selected by the canonical checkbox value. -/
def childSem (async : Bool) (L : ℕ) :
    Array (Array (Option TV)) → ℕ → Array (Array (Option TV)) :=
  if async then delayEnLSem L else syncSem L

/-- A source child with its explicit parameter list and existing executable
primitive semantics. `delayEnLSem` is the repository's enabled register chain;
its constituent register state and fold are proved in DelayEnableProofs. -/
def child (async : Bool) (L : ℕ) (retimingSpecified : Bool) : Prim :=
  .lib "xbsIndex_r4/Delay" (childParams async L retimingSpecified)
    (if async then 2 else 1) 1
    (childSem async L)

/-- Successful negative-length library placeholder: no input or output ports. -/
def empty : Netlist Node := Netlist.mk [] [] nodeName

/-- All nonnegative lengths, split exactly at the source's topology changes.
At 6989d899e the source explicitly requests `in` on Port 1 first and `en` on Port 2
second (CASPER-419). The `async` checkbox controls a shared clock-enable. -/
def active : ℕ → Bool → Netlist Node
  | 0, async =>
      Netlist.mk
        ([ (.din, .inport 1) ] ++
          (if async then [(.en, .inport 2), (.arnold, .sink "Terminator" [])] else []) ++
          [(.dout, .outport 1)])
        ([⟨.din, 1, .dout, 1⟩] ++
          if async then [⟨.en, 1, .arnold, 1⟩] else [])
        nodeName
  | 1, async =>
      Netlist.mk
        ([ (.din, .inport 1) ] ++
          (if async then [(.en, .inport 2)] else []) ++
          [(.ff, child async 1 false), (.dout, .outport 1)])
        ([⟨.din, 1, .ff, 1⟩, ⟨.ff, 1, .dout, 1⟩] ++
          if async then [⟨.en, 1, .ff, 2⟩] else [])
        nodeName
  | L + 2, async =>
      Netlist.mk
        ([ (.din, .inport 1) ] ++
          (if async then [(.en, .inport 2)] else []) ++
          [(.ff, child async 1 false), (.sr, child async (L + 1) true),
            (.dout, .outport 1)])
        ([⟨.din, 1, .ff, 1⟩, ⟨.ff, 1, .sr, 1⟩, ⟨.sr, 1, .dout, 1⟩] ++
          if async then [⟨.en, 1, .ff, 2⟩, ⟨.en, 1, .sr, 2⟩] else [])
        nodeName

/-- Canonical fresh drawing for an integer delay configuration.
For legal resolved configurations (`p.delayLen ≤ maxDelayLen`), `resolve`
returns `.ok (drawing p)`. -/
def drawing (p : Config) : Netlist Node :=
  if p.delayLen < 0 then empty else active p.delayLen.toNat p.async

/-- Error classes matching `validateattributes` on `DelayLen` at 6989d899e. -/
def delayLenRangeError : String :=
  "delay_srl: DelayLen exceeds intmax('int32')"

def nonintegralDelayLenError : String :=
  "delay_srl: DelayLen must be an integer"

def nonfiniteDelayLenError : String :=
  "delay_srl: DelayLen must be finite"

def nonrealDelayLenError : String :=
  "delay_srl: DelayLen must be real"

def nonscalarDelayLenError : String :=
  "delay_srl: DelayLen must be scalar"

def nonnumericDelayLenError : String :=
  "delay_srl: DelayLen must be numeric or logical"

/-- Resolved integer configuration admission at 6989d899e. Negative integers
succeed with the empty library drawing; `0 ≤ D ≤ 2147483647` succeed with
`active D async`; integers exceeding `maxDelayLen` are rejected before redraw. -/
def resolve (p : Config) : Except String (Netlist Node) :=
  if p.delayLen < 0 then .ok empty
  else if p.delayLen ≤ (maxDelayLen : ℤ) then .ok (active p.delayLen.toNat p.async)
  else .error delayLenRangeError

/-- Resolved rational adapter at 6989d899e. `validateattributes(..., {'integer', '<=', 2147483647})`
rejects every nonintegral rational (including positive fractions in `(0, 1)` and negative
fractions) and every integer above `maxDelayLen` before any redraw occurs. -/
def resolveRational (q : ℚ) (async : Bool) : Except String (Netlist Node) :=
  if q.den ≠ 1 then .error nonintegralDelayLenError
  else if (maxDelayLen : ℤ) < q.num then .error delayLenRangeError
  else if q.num < 0 then .ok empty
  else .ok (active q.num.toNat async)

/-- Resolved real-scalar classes, including special IEEE values. -/
inductive Scalar
  | finite (value : ℚ)
  | nan
  | posInf
  | negInf
  deriving DecidableEq, Repr

/-- At 6989d899e, `validateattributes(..., {'finite'})` rejects `NaN`, `+Inf`, and `-Inf`
before `same_state` or any redraw. -/
def resolveScalar (value : Scalar) (async : Bool) : Except String (Netlist Node) :=
  match value with
  | .finite q => resolveRational q async
  | .nan | .posInf | .negInf => .error nonfiniteDelayLenError

/-- One resolved numeric element with real and imaginary components. -/
structure NumericAtom where
  re : Scalar
  im : Scalar := .finite 0
  deriving DecidableEq, Repr

/-- A normalized resolved numeric array with consistent dimensions and element count. -/
structure NumericArray where
  dims : List ℕ
  values : List NumericAtom
  size_eq : values.length = dims.prod

def numericVector (values : List NumericAtom) : NumericArray :=
  ⟨[values.length], values, by simp⟩

def numericSingleton (re : Scalar) (im : Scalar := .finite 0) : NumericArray :=
  numericVector [⟨re, im⟩]

/-- Complete resolved numeric-array admission at 6989d899e.
`validateattributes` requires a scalar (`values.length = 1`), real (`im = 0`),
finite (`re = .finite q`), integer (`q.den = 1`), `≤ maxDelayLen`. -/
def resolveNumeric (a : NumericArray) (async : Bool) : Except String (Netlist Node) :=
  match a.values with
  | [⟨re, im⟩] =>
      if im ≠ .finite 0 then .error nonrealDelayLenError
      else resolveScalar re async
  | _ => .error nonscalarDelayLenError

/-! ### Exact MATLAB Value, Equality, Validation, Cache, and Redraw Frontend -/

/-- All 11 MATLAB numeric and logical array classes. -/
inductive NumericClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq, Repr

def NumericClass.className : NumericClass → String
  | .double => "double"
  | .single => "single"
  | .int8 => "int8"
  | .uint8 => "uint8"
  | .int16 => "int16"
  | .uint16 => "uint16"
  | .int32 => "int32"
  | .uint32 => "uint32"
  | .int64 => "int64"
  | .uint64 => "uint64"
  | .logical => "logical"

/-- Complex-capable numeric atom tracking MATLAB's complex storage flag (`complex(2,0)`
has `isreal = false` in `validateattributes`, while `isequal(complex(2,0), 2) = true`). -/
structure MatlabAtom where
  re : Scalar
  im : Scalar := .finite 0
  complexFlag : Bool := false
  deriving DecidableEq, Repr

def MatlabAtom.isReal (x : MatlabAtom) : Bool :=
  !x.complexFlag && x.im == .finite 0

/-- Exact MATLAB `size()` normalization: at least 2 dimensions, trailing singleton
dimensions beyond the 2nd are stripped, and empty shapes (`[0,0]`, `[1,0]`, `[0,1]`,
`[0,2,0]`) remain distinct. -/
def stripTrailingOnes : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | [a, b] => [a, b]
  | xs =>
      let trimmed := (xs.reverse.dropWhile (· == 1)).reverse
      if trimmed.length < 2 then xs.take 2 else trimmed

def normalizeDims : List ℕ → List ℕ
  | [] => [0, 0]
  | [n] => [1, n]
  | dims => stripTrailingOnes dims

/-- MATLAB `char` stores UTF-16 code units: BMP scalars occupy 1 unit, supplementary
Unicode scalars (`≥ 0x10000`) occupy a surrogate pair. -/
def utf16Char (c : Char) : List ℕ :=
  let u := c.toNat
  if u < 0x10000 then [u]
  else [0xD800 + (u - 0x10000) / 1024, 0xDC00 + (u - 0x10000) % 1024]

def utf16Units (s : String) : List ℕ :=
  s.toList.flatMap utf16Char

def decodeUtf16Char : List ℕ → ℕ
  | [u] => u
  | [hi, lo] => 0x10000 + (hi - 0xD800) * 1024 + (lo - 0xDC00)
  | _ => 0

/-- Evaluated MATLAB values participating in `get_var`, `validateattributes`, `same_state`,
`save_state`, and `strcmp`. -/
inductive MatlabValue where
  | num (cls : NumericClass) (dims : List ℕ) (vals : List MatlabAtom)
  | charArr (dims : List ℕ) (units : List ℕ)
  | strArr (dims : List ℕ) (vals : List (Option String))
  | cellArr (dims : List ℕ) (vals : List MatlabValue)
  | other (cls : String) (dims : List ℕ) (tag : String)

def numScalar (cls : NumericClass) (re : Scalar) (im : Scalar := .finite 0)
    (complexFlag : Bool := false) : MatlabValue :=
  .num cls [1, 1] [⟨re, im, complexFlag⟩]

def numDouble (z : ℤ) : MatlabValue :=
  numScalar .double (.finite z)

def boolScalar (b : Bool) : MatlabValue :=
  numScalar .logical (.finite (if b then 1 else 0))

def charVec (s : String) : MatlabValue :=
  let us := utf16Units s
  .charArr (if us.isEmpty then [0, 0] else [1, us.length]) us

def strScalar (s : String) : MatlabValue :=
  .strArr [1, 1] [some s]

def cellVec (xs : List MatlabValue) : MatlabValue :=
  .cellArr (if xs.isEmpty then [0, 0] else [1, xs.length]) xs

def matlabClass : MatlabValue → String
  | .num cls _ _ => cls.className
  | .charArr _ _ => "char"
  | .strArr _ _ => "string"
  | .cellArr _ _ => "cell"
  | .other cls _ _ => cls

def matlabSize : MatlabValue → List ℕ
  | .num _ dims _ => normalizeDims dims
  | .charArr dims _ => normalizeDims dims
  | .strArr dims _ => normalizeDims dims
  | .cellArr dims _ => normalizeDims dims
  | .other _ dims _ => normalizeDims dims

def isEmptyValue (v : MatlabValue) : Bool :=
  (matlabSize v).contains 0

/-- Exact element-level MATLAB `isequal` (`nanEq = false`) and `isequaln` (`nanEq = true`).
Real and imaginary parts are compared separately; `±Inf` match only themselves;
`NaN` matches `NaN` iff `nanEq = true`. -/
def scalarEq (nanEq : Bool) : Scalar → Scalar → Bool
  | .finite x, .finite y => decide (x = y)
  | .posInf, .posInf => true
  | .negInf, .negInf => true
  | .nan, .nan => nanEq
  | _, _ => false

def atomEq (nanEq : Bool) (a b : MatlabAtom) : Bool :=
  scalarEq nanEq a.re b.re && scalarEq nanEq a.im b.im

def atomListEq (nanEq : Bool) : List MatlabAtom → List MatlabAtom → Bool
  | [], [] => true
  | x :: xs, y :: ys => atomEq nanEq x y && atomListEq nanEq xs ys
  | _, _ => false

def strOptEq (nanEq : Bool) : Option String → Option String → Bool
  | some a, some b => a == b
  | none, none => nanEq
  | _, _ => false

def strListEq (nanEq : Bool) : List (Option String) → List (Option String) → Bool
  | [], [] => true
  | x :: xs, y :: ys => strOptEq nanEq x y && strListEq nanEq xs ys
  | _, _ => false

/-- Cross-class numeric/logical/char projection for MATLAB `isequal`/`isequaln`.
All 11 numeric/logical classes and UTF-16 `char` arrays compare by numeric value. -/
def toNumericAtoms? : MatlabValue → Option (List MatlabAtom)
  | .num _ _ vals => some vals
  | .charArr _ units => some (units.map fun u => ⟨.finite (u : ℕ), .finite 0, false⟩)
  | _ => none

mutual
  /-- Exact MATLAB `isequal` (`nanEq = false`) / `isequaln` (`nanEq = true`).
  Requires equal normalized dimensions; compares numeric, logical, and `char`
  values cross-class by UTF-16/numeric value, and recurses on cell arrays. -/
  def matlabEq (nanEq : Bool) (a b : MatlabValue) : Bool :=
    if matlabSize a != matlabSize b then false
    else match toNumericAtoms? a, toNumericAtoms? b with
      | some xs, some ys => atomListEq nanEq xs ys
      | _, _ =>
        match a, b with
        | .strArr _ xs, .strArr _ ys => strListEq nanEq xs ys
        | .cellArr _ xs, .cellArr _ ys => matlabEqList nanEq xs ys
        | .other c1 _ t1, .other c2 _ t2 => c1 == c2 && t1 == t2
        | _, _ => false

  def matlabEqList (nanEq : Bool) : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | x :: xs, y :: ys => matlabEq nanEq x y && matlabEqList nanEq xs ys
    | _, _ => false
end

def matlabIsequal (a b : MatlabValue) : Bool := matlabEq false a b
def matlabIsequaln (a b : MatlabValue) : Bool := matlabEq true a b

mutual
  /-- Exact transcription of `same_values(a, b)` in `casper_library/same_state.m`:
  requires exact class match and exact normalized size match, recurses element-by-element
  on cell arrays, and delegates leaves to `isequaln`. -/
  def sameValues (a b : MatlabValue) : Bool :=
    if matlabClass a != matlabClass b || matlabSize a != matlabSize b then false
    else match a, b with
      | .cellArr _ xs, .cellArr _ ys => sameValuesList xs ys
      | _, _ => matlabIsequaln a b

  def sameValuesList : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | x :: xs, y :: ys => sameValues x y && sameValuesList xs ys
    | _, _ => false
end

/-- IEEE-754 binary64 integer rounding (round-to-nearest-even), matching `double(DelayLen)`.
Exact on every integer with `|z| ≤ 2^53`, hence exact for all `0 ≤ DelayLen ≤ maxDelayLen`. -/
def doubleMagnitude (n : ℕ) : ℕ :=
  if n ≤ 2 ^ 53 then n
  else
    let step := 2 ^ (Nat.log2 n - 52)
    let q := n / step
    let twice := 2 * (n % step)
    if twice > step ∨ (twice = step ∧ q % 2 = 1) then (q + 1) * step else q * step

def doubleRound (z : ℤ) : ℤ :=
  if z < 0 then -(doubleMagnitude z.natAbs : ℤ) else (doubleMagnitude z.natAbs : ℤ)

/-- Exact transcription of lines 41–43 of `delay_srl_init.m`:
`if islogical(DelayLen), DelayLen = double(DelayLen); end`
`validateattributes(DelayLen, {'numeric'}, {'scalar', 'real', 'finite', 'integer', '<=', double(intmax('int32'))}, ...)`
`DelayLen = double(DelayLen);` -/
def validateDelayLen (v : MatlabValue) : Except String ℤ :=
  match v with
  | .num cls dims vals =>
      if normalizeDims dims != [1, 1] then .error nonscalarDelayLenError
      else match vals with
        | [a] =>
            if cls == .logical then
              match a.re, a.im, a.complexFlag with
              | .finite q, .finite 0, false =>
                  if q = 0 then .ok 0
                  else if q = 1 then .ok 1
                  else .error nonintegralDelayLenError
              | _, _, _ => .error nonrealDelayLenError
            else if !a.isReal then .error nonrealDelayLenError
            else match a.re with
              | .finite q =>
                  if q.den ≠ 1 then .error nonintegralDelayLenError
                  else if (maxDelayLen : ℤ) < q.num then .error delayLenRangeError
                  else .ok (doubleRound q.num)
              | .nan | .posInf | .negInf => .error nonfiniteDelayLenError
        | _ => .error nonscalarDelayLenError
  | _ => .error nonnumericDelayLenError

/-- Exact transcription of MATLAB `if strcmp(async, 'on')`:
accepts char `'on'`, nonempty all-`"on"` string arrays, and nonempty cell arrays
whose elements are all char `'on'` (including scalar cell `{'on'}`). -/
def isCharOn : MatlabValue → Bool
  | .charArr dims units => normalizeDims dims == [1, 2] && units == utf16Units "on"
  | _ => false

def strcmpOn : MatlabValue → Bool
  | .charArr dims units => normalizeDims dims == [1, 2] && units == utf16Units "on"
  | .strArr _ vals => !vals.isEmpty && vals.all (· == some "on")
  | .cellArr _ vals => !vals.isEmpty && vals.all isCharOn
  | _ => false

/-- Checkbox parameter values accepted by `xbsIndex_r4/Delay` `'en'` (scalar char/string `'on'`/`'off'`).
Cell values such as `{'on'}` pass `strcmp(async, 'on')` (and work at `DelayLen = 0`)
but fail when forwarded to `delay_ff` at `DelayLen ≥ 1`. -/
def childEnCheckbox? : MatlabValue → Option Bool
  | .charArr dims units =>
      if normalizeDims dims == [1, 2] && units == utf16Units "on" then some true
      else if normalizeDims dims == [1, 3] && units == utf16Units "off" then some false
      else none
  | .strArr dims vals =>
      if normalizeDims dims == [1, 1] then
        match vals with
        | [some "on"] => some true
        | [some "off"] => some false
        | _ => none
      else none
  | _ => none

abbrev MaskArgs := List (String × MatlabValue)

/-- Initializer fallback defaults at 6989d899e (lines 28–32 of `delay_srl_init.m`). -/
def initDefaults : MaskArgs :=
  [("DelayLen", numDouble 1), ("async", charVec "off"), ("block_version", numDouble 1)]

/-- Saved SLX library mask arguments (SID 115 in `casper_library_delays.slx`). -/
def savedMaskArgs : MaskArgs :=
  [("DelayLen", numDouble (-1)), ("async", charVec "off")]

/-- First-matching-key lookup matching fixed `casper_library/get_var.m` (`names = varargin(1:2:end)`). -/
def lookupFirstKey (name : String) : MaskArgs → Option MatlabValue
  | [] => none
  | (k, v) :: rest => if k == name then some v else lookupFirstKey name rest

def getVar (name : String) (args : MaskArgs) : MatlabValue :=
  match lookupFirstKey name args with
  | some v => v
  | none =>
      match lookupFirstKey name initDefaults with
      | some v => v
      | none => numScalar .double .nan

/-- Flat alternating-list `get_var` demonstrating that fixed `get_var.m` inspects only
odd-indexed key slots (`1:2:end`), ignoring matching strings in value slots (`2:2:end`). -/
def rawGetVar (name : String) : List MatlabValue → Option MatlabValue
  | k :: v :: rest =>
      if matlabIsequal k (charVec name) && matlabClass k == "char" then some v
      else rawGetVar name rest
  | _ => none

/-- Ordered state key passed to `same_state` and `save_state`:
`{'defaults', defaults, varargin{:}}`. -/
def stateKeyCell (args : MaskArgs) : MatlabValue :=
  let defCell := cellVec (initDefaults.flatMap fun (k, v) => [charVec k, v])
  let argCells := args.flatMap fun (k, v) => [charVec k, v]
  cellVec ([charVec "defaults", defCell] ++ argCells)

abbrev HashFn := MatlabValue → ℕ

/-- Stored block `UserData` cache record (`same_state.m`, `save_state.m`, `invalidate_state.m`). -/
structure CacheState where
  version : Option MatlabValue := none
  state : Option ℕ := none
  snapshot : Option MatlabValue := none
  parameters : Option MaskArgs := none
  persistent : Bool := false

def emptyCache : CacheState := {}

/-- Exact saved `UserData_115.mxarray` in `casper_library_delays.slx`:
legacy uint32 state `98542415`, no v3 snapshot, old defaults without `block_version`. -/
def legacyUserData115 : CacheState :=
  let oldDefaults := cellVec [charVec "DelayLen", numDouble 1, charVec "async", charVec "off"]
  { version := none
  , state := some 98542415
  , snapshot := none
  , parameters := some [("defaults", oldDefaults), ("DelayLen", numDouble (-1)), ("async", charVec "off")]
  , persistent := true }

/-- Empty evaluated mask-parameter guard in `same_state.m` (lines 43–76) using `eval_param` (`slResolve`).
In `delay_srl`, only `DelayLen` is evaluated (`DelayLen=@1;`); `async` is literal (`async=&2;`). -/
def checkEmptyEvaluated (args : MaskArgs) (delayLenParamNonEmpty : Bool)
    (evalResult : Except String MatlabValue) : Except String Unit :=
  let hasEmptyDelayLen := args.any fun (k, v) => k == "DelayLen" && isEmptyValue v
  if !hasEmptyDelayLen || !delayLenParamNonEmpty then .ok ()
  else match evalResult with
    | .error e => .error e
    | .ok v => if isEmptyValue v then .ok () else .error "casper:emptyMaskParamError"

/-- Exact v3 cache check in `casper_library/same_state.m` (lines 89–98):
requires `isequal(state_snapshot_version, 3)`, nonempty matching hash, and recursive `same_values`. -/
def sameStateCheck (hash : HashFn) (ud : CacheState) (args : MaskArgs) : Bool :=
  let key := stateKeyCell args
  match ud.version, ud.state, ud.snapshot with
  | some v, some h, some snap =>
      matlabIsequal v (numDouble 3) && h == hash key && sameValues snap key
  | _, _, _ => false

/-- Exact `casper_library/invalidate_state.m`: clears `ud.state` while preserving `ud.parameters`. -/
def invalidateState (ud : CacheState) : CacheState :=
  match ud.state, ud.parameters with
  | some _, some _ => { ud with state := none }
  | _, _ => ud

/-- Exact `casper_library/save_state.m` (standard non-separate-key call used by `delay_srl_init`). -/
def saveState (hash : HashFn) (isLibrary : Bool) (args : MaskArgs) : CacheState :=
  let key := stateKeyCell args
  let defCell := cellVec (initDefaults.flatMap fun (k, v) => [charVec k, v])
  let params := ("defaults", defCell) :: args
  if isLibrary then
    { version := none, state := none, snapshot := none, parameters := some params, persistent := true }
  else
    { version := some (numDouble 3), state := some (hash key), snapshot := some key,
      parameters := some params, persistent := true }

/-! ### Exact Diagram, `reuse_block`, Short-Circuit Child Errors, and Callback Lifecycle -/

structure DiagramBlock where
  name : String
  refblk : String
  position : List ℕ
  params : List (String × String)
  deriving DecidableEq, Repr

structure DiagramWire where
  src : String
  srcPort : ℕ
  dst : String
  dstPort : ℕ
  deriving DecidableEq, Repr

structure Diagram where
  blocks : List DiagramBlock
  wires : List DiagramWire
  deriving DecidableEq, Repr

def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def strcmpi (a b : String) : Bool :=
  a.toList.map asciiLowerChar == b.toList.map asciiLowerChar

/-- Update explicitly written parameters while preserving all omitted pre-existing parameters. -/
def mergeParams (existing updates : List (String × String)) : List (String × String) :=
  let kept := existing.filter fun (k, _) => !(updates.any fun (u, _) => u == k)
  kept ++ updates

/-- Exact `reuse_block.m` semantics (non-forced): case-insensitive `refblk` match reuses the
existing direct child and preserves omitted parameters; mismatch deletes and adds fresh. -/
def applyReuse (blocks : List DiagramBlock) (name refblk : String)
    (position : List ℕ) (updates : List (String × String)) : List DiagramBlock :=
  match blocks.find? (fun b => b.name == name) with
  | none => blocks ++ [⟨name, refblk, position, updates⟩]
  | some old =>
      let rest := blocks.filter (fun b => b.name != name)
      if strcmpi old.refblk refblk then
        rest ++ [⟨name, old.refblk, position, mergeParams old.params updates⟩]
      else
        rest ++ [⟨name, refblk, position, updates⟩]

/-- `clean_blocks` removes any block not participating in any wire of the diagram. -/
def cleanDiagram (d : Diagram) : Diagram :=
  let connected (b : DiagramBlock) : Bool :=
    d.wires.any fun w => w.src == b.name || w.dst == b.name
  ⟨d.blocks.filter connected, d.wires⟩

/-- Ordered callback edit steps recorded during `delay_srl_init` execution. -/
inductive InitStep where
  | munge
  | clearUserData
  | deleteLines
  | reuse (name : String) (refblk : String) (position : List ℕ) (params : List (String × String))
  | addLine (src : String) (srcPort : ℕ) (dst : String) (dstPort : ℕ)
  | cleanBlocks
  | saveStateStep
  deriving DecidableEq, Repr

/-- Injectable host child-creation/update failure point for short-circuit error analysis. -/
inductive ChildFault where
  | none
  | onBlock (name : String) (msg : String)
  deriving DecidableEq, Repr

inductive InitStatus where
  | maskMismatch
  | validationError (msg : String)
  | emptyParamError (msg : String)
  | cacheHit
  | childError (blockName : String) (msg : String)
  | redrawnEmpty
  | redrawnActive (delay : ℕ) (asyncOn : Bool)
  deriving DecidableEq, Repr

structure InitResult where
  status : InitStatus
  diagram : Diagram
  cache : CacheState
  trace : List InitStep

def reuseOrFail (fault : ChildFault) (st : Diagram) (tr : List InitStep)
    (name refblk : String) (pos : List ℕ) (params : List (String × String)) :
    Except (String × String × Diagram × List InitStep) (Diagram × List InitStep) :=
  match fault with
  | .onBlock bad msg =>
      if bad == name then .error (name, msg, st, tr)
      else .ok (⟨applyReuse st.blocks name refblk pos params, st.wires⟩,
                tr ++ [.reuse name refblk pos params])
  | .none =>
      .ok (⟨applyReuse st.blocks name refblk pos params, st.wires⟩,
           tr ++ [.reuse name refblk pos params])

def addWireStep (st : Diagram) (tr : List InitStep)
    (src : String) (sp : ℕ) (dst : String) (dp : ℕ) : Diagram × List InitStep :=
  (⟨st.blocks, st.wires ++ [⟨src, sp, dst, dp⟩]⟩, tr ++ [.addLine src sp dst dp])

/-- Complete faithful transcription of `casper_library/delay_srl_init.m` at 6989d899e.
Follows exact callback order, typed validation ahead of cache/redraw, `reuse_block`
omitted-parameter preservation, scalar-cell `strcmp`, and short-circuit child errors. -/
def initializeBlock (hash : HashFn) (isLibrary : Bool) (maskType : String)
    (oldDiagram : Diagram) (oldCache : CacheState) (args : MaskArgs)
    (delayLenParamNonEmpty : Bool := false)
    (evalResult : Except String MatlabValue := .ok (numDouble 0))
    (fault : ChildFault := .none) : InitResult :=
  -- 1. check_mask_type(blk, 'delay_srl')
  if maskType != "delay_srl" then
    ⟨.maskMismatch, oldDiagram, oldCache, []⟩
  else
    -- 2. get_var('DelayLen', ...) and get_var('async', ...)
    let rawDelay := getVar "DelayLen" args
    let rawAsync := getVar "async" args
    -- 3. islogical -> double, validateattributes, double(DelayLen)
    match validateDelayLen rawDelay with
    | .error msg => ⟨.validationError msg, oldDiagram, oldCache, []⟩
    | .ok delayInt =>
      -- 4. same_state(blk, 'defaults', defaults, varargin{:})
      match checkEmptyEvaluated args delayLenParamNonEmpty evalResult with
      | .error msg => ⟨.emptyParamError msg, oldDiagram, oldCache, []⟩
      | .ok () =>
        if sameStateCheck hash oldCache args then
          ⟨.cacheHit, oldDiagram, oldCache, []⟩
        else
          -- 5. munge_block, set_param(blk, 'UserData', []), delete_lines(blk)
          let tr0 : List InitStep := [.munge, .clearUserData, .deleteLines]
          let clearedDiagram : Diagram := ⟨oldDiagram.blocks, []⟩
          let clearedCache : CacheState := invalidateState emptyCache
          -- 6. Negative early return (library default)
          if delayInt < 0 then
            let cleaned := cleanDiagram clearedDiagram
            let saved := saveState hash isLibrary args
            ⟨.redrawnEmpty, cleaned, saved, tr0 ++ [.cleanBlocks, .saveStateStep]⟩
          else
            let D := delayInt.toNat
            let asyncOn := strcmpOn rawAsync
            let ffDelay := if D > 0 then 1 else 0
            let srlDelay := if D > 0 then D - 1 else 0
            -- 7. in (Port 1) FIRST
            match reuseOrFail fault clearedDiagram tr0 "in" "built-in/Inport"
                    [25, 38, 55, 52] [("Port", "1")] with
            | .error (b, m, d, tr) => ⟨.childError b m, d, clearedCache, tr⟩
            | .ok (d1, tr1) =>
              -- 8. en (Port 2) SECOND, and arnold terminator if DelayLen == 0
              let stepEn : Except (String × String × Diagram × List InitStep)
                  (Diagram × List InitStep) :=
                if asyncOn then
                  match reuseOrFail fault d1 tr1 "en" "built-in/Inport"
                          [25, 92, 55, 108] [("Port", "2")] with
                  | .error e => .error e
                  | .ok (dEn, trEn) =>
                    if D == 0 then
                      match reuseOrFail fault dEn trEn "arnold" "built-in/Terminator"
                              [80, 90, 100, 110] [] with
                      | .error e => .error e
                      | .ok (dArn, trArn) => .ok (addWireStep dArn trArn "en" 1 "arnold" 1)
                    else .ok (dEn, trEn)
                else .ok (d1, tr1)
              match stepEn with
              | .error (b, m, d, tr) => ⟨.childError b m, d, clearedCache, tr⟩
              | .ok (d2, tr2) =>
                -- 9. delay_ff if ff_delay > 0
                let stepFf : Except (String × String × Diagram × List InitStep)
                    (Diagram × List InitStep × String) :=
                  if ffDelay > 0 then
                    match childEnCheckbox? rawAsync with
                    | none => .error ("delay_ff", "delay_srl: invalid async value for delay_ff", d2, tr2)
                    | some enBool =>
                      match reuseOrFail fault d2 tr2 "delay_ff" "xbsIndex_r4/Delay"
                              [80, 22, 125, 68] [("en", Prim.onOff enBool), ("latency", "1")] with
                      | .error e => .error e
                      | .ok (dFf, trFf) =>
                        let (dFf1, trFf1) := addWireStep dFf trFf "in" 1 "delay_ff" 1
                        if asyncOn then
                          let (dFf2, trFf2) := addWireStep dFf1 trFf1 "en" 1 "delay_ff" 2
                          .ok (dFf2, trFf2, "delay_ff")
                        else .ok (dFf1, trFf1, "delay_ff")
                  else .ok (d2, tr2, "in")
                match stepFf with
                | .error (b, m, d, tr) => ⟨.childError b m, d, clearedCache, tr⟩
                | .ok (d3, tr3, prev1) =>
                  -- 10. delay_sr if srl_delay > 0
                  let stepSr : Except (String × String × Diagram × List InitStep)
                      (Diagram × List InitStep × String) :=
                    if srlDelay > 0 then
                      match childEnCheckbox? rawAsync with
                      | none => .error ("delay_sr", "delay_srl: invalid async value for delay_sr", d3, tr3)
                      | some enBool =>
                        match reuseOrFail fault d3 tr3 "delay_sr" "xbsIndex_r4/Delay"
                                [150, 22, 195, 68]
                                [("en", Prim.onOff enBool), ("latency", toString srlDelay),
                                 ("reg_retiming", "on")] with
                        | .error e => .error e
                        | .ok (dSr, trSr) =>
                          let (dSr1, trSr1) := addWireStep dSr trSr prev1 1 "delay_sr" 1
                          if asyncOn then
                            let (dSr2, trSr2) := addWireStep dSr1 trSr1 "en" 1 "delay_sr" 2
                            .ok (dSr2, trSr2, "delay_sr")
                          else .ok (dSr1, trSr1, "delay_sr")
                    else .ok (d3, tr3, prev1)
                  match stepSr with
                  | .error (b, m, d, tr) => ⟨.childError b m, d, clearedCache, tr⟩
                  | .ok (d4, tr4, prev2) =>
                    -- 11. out (Port 1), clean_blocks, save_state
                    match reuseOrFail fault d4 tr4 "out" "built-in/Outport"
                            [220, 38, 250, 52] [("Port", "1")] with
                    | .error (b, m, d, tr) => ⟨.childError b m, d, clearedCache, tr⟩
                    | .ok (d5, tr5) =>
                      let (d6, tr6) := addWireStep d5 tr5 prev2 1 "out" 1
                      let cleaned := cleanDiagram d6
                      let saved := saveState hash isLibrary args
                      ⟨.redrawnActive D asyncOn, cleaned, saved, tr6 ++ [.cleanBlocks, .saveStateStep]⟩

/-- Project a successfully initialized result to its executable `Netlist Node` when valid. -/
def InitResult.toNetlist? (r : InitResult) : Option (Netlist Node) :=
  match r.status with
  | .redrawnEmpty => some empty
  | .redrawnActive D asyncOn => some (active D asyncOn)
  | _ => none

end Casper.Blocks.DelaySrl
