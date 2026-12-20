import CasperLean.Blocks.BusConvertNumeric

/-!
# Configuration, MATLAB Mask/Cache Semantics, and Callback Lifecycle for `bus_convert`

At `xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`, `bus_convert_init.m`
was hardened across all lane validation, popup routing, and redraw cache stages:
* `CASPER-010`: all 8 lane descriptors must be nonempty vectors (`isvector`) and are
  reshaped to `1 × N` row vectors before `repmat` and complex interleaving, so column
  vectors interleave identically to row vectors and matrices are rejected upfront.
* `CASPER-083`: `type_out = 0` (`Unsigned`) is honored via `xbsIndex_r4/Convert`
  (`Unsigned`) plus `unsigned_overflow` when `of = 'on'`.
* `CASPER-177`: when both formats are signed and `of = 'on'`, `bus_convert_init.m` translates
  `quantization = 2` to `'Round  (unbiased: even values)'` and `overflow = 2` to
  `'Error'` to match the saved `convert_of` mask popups, while `convert_of_init.m`
  normalizes them back to Xilinx labels (`'Round  (unbiased: Even Values)'` and
  `'Flag as error'`). All 9 mode pairs now resolve with `of = 'on'`.
* `CASPER-332` & `CASPER-333`: upfront `ismember` checks reject invalid `type_in`
  (including `9`), `type_out`, `overflow`, and `quantization` codes at any lane before
  `bus_expand` or the convert loop.
* `CASPER-006`: `same_state.m` v3 validates `state_snapshot_version == 3`, non-empty
  `state`, `hashcell`, and typed `same_values`; `begin_bus_redraw.m` and
  `invalidate_state.m` clear `ud.state = []` before rewiring so child errors cannot
  leave a stale cache hit.
-/

namespace Casper.BusConvertFamily

private def exceptDecidableEq {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error a, .error b =>
    match decEq a b with
    | .isTrue h => .isTrue (by cases h; rfl)
    | .isFalse h => .isFalse (by intro he; cases he; exact h rfl)
  | .ok a, .ok b =>
    match decEq a b with
    | .isTrue h => .isTrue (by cases h; rfl)
    | .isFalse h => .isFalse (by intro he; cases he; exact h rfl)
  | .error _, .ok _ => .isFalse (by intro h; cases h)
  | .ok _, .error _ => .isFalse (by intro h; cases h)

local instance {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := exceptDecidableEq

structure LaneConfig where
  nIn : Nat
  nOut : Nat
  bpIn : Int
  bpOut : Int
  inputArithmetic : InputArithmetic
  /-- Live output signedness (`true` = signed `type_out = 1`, `false` = unsigned `type_out = 0`). -/
  requestedTypeOut : Bool
  quantization : Quant
  overflow : OverflowMode
  deriving DecidableEq, Repr

structure Configuration where
  lanes : List LaneConfig
  latency : Nat
  misc : Bool
  of : Bool
  complex : Bool
  deriving DecidableEq, Repr

def LaneConfig.usesConvertOf (l : LaneConfig) : Bool :=
  l.requestedTypeOut && decide (l.inputArithmetic = .signed)

def LaneConfig.Valid (c : LaneConfig) : Prop :=
  0 < c.nIn ∧ 0 < c.nOut ∧ c.bpIn ≤ (c.nIn : Int) ∧
    (c.inputArithmetic = .boolean → c.nIn = 1 ∧ c.bpIn = 0)

instance (c : LaneConfig) : Decidable c.Valid := by
  unfold LaneConfig.Valid
  infer_instance

/-- Format domain shared by both signed-destination detectors when `of = 'on'` and `type_out = 1`. -/
def ConvertOfLaneValid (l : LaneConfig) : Prop :=
  l.nIn ≤ 4096 ∧ l.nOut ≤ 4096 ∧
    0 ≤ l.bpIn ∧ l.bpIn ≤ (l.nIn : Int) ∧
    0 ≤ l.bpOut ∧ l.bpOut ≤ (l.nOut : Int)

instance (l : LaneConfig) : Decidable (ConvertOfLaneValid l) := by
  unfold ConvertOfLaneValid
  infer_instance

/-- Maximum exact integer bit offset enforced by `bus_expand_init.m:92` (`uint64(flintmax)`). -/
def maxExpandBusBits : Nat := 2 ^ 53

def Valid (c : Configuration) : Prop :=
  c.lanes ≠ [] ∧ (c.lanes.map (·.nIn)).sum ≤ maxExpandBusBits ∧
    ∀ l ∈ c.lanes, l.Valid ∧
      (c.of = true ∧ l.requestedTypeOut = true → ConvertOfLaneValid l)

instance (c : Configuration) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

/-- Coherent MATLAB 2D integer data, in column-major linear order. -/
structure RawArray where
  data : List Int
  rows : Nat
  cols : Nat
  coherent : data.length = rows * cols
  deriving DecidableEq, Repr

def RawArray.row (xs : List Int) : RawArray := ⟨xs, 1, xs.length, by simp⟩
def RawArray.column (xs : List Int) : RawArray := ⟨xs, xs.length, 1, by simp⟩
def RawArray.scalar (x : Int) : RawArray := .row [x]
def RawArray.empty : RawArray := ⟨[], 0, 0, rfl⟩

/-- MATLAB `isvector` on 2D arrays: nonempty and either `rows == 1` or `cols == 1`. -/
def RawArray.isVector (a : RawArray) : Bool :=
  !a.data.isEmpty && (a.rows == 1 || a.cols == 1)

/-- MATLAB `length` returns zero for *any* empty array, including 0-by-n arrays. -/
def RawArray.matlabLength (a : RawArray) : Nat :=
  if a.data.isEmpty then 0 else max a.rows a.cols

structure RawConfiguration where
  nBitsIn : RawArray
  binPtIn : RawArray
  typeIn : RawArray
  nBitsOut : RawArray
  binPtOut : RawArray
  typeOut : RawArray
  quantization : RawArray
  overflow : RawArray
  latency : Int
  cmplx : String
  misc : String
  of : String
  deriving DecidableEq, Repr

inductive ConfigurationError where
  | nonvectorDescriptor (parameter : String)
  | nonpositiveInputWidth (lane : Nat)
  | nonpositiveOutputWidth (lane : Nat)
  | invalidTypeIn (lane : Nat) (code : Int)
  | invalidTypeOut (lane : Nat) (code : Int)
  | invalidOverflow (lane : Nat) (code : Int)
  | invalidQuantization (lane : Nat) (code : Int)
  | inputListConflict
  | outputListConflict
  | outputNotDivisor (compo comp : Nat)
  | totalBusWidthOverflow (lane : Nat)
  | excessiveInputBinaryPoint (lane : Nat)
  | invalidBooleanFormat (lane : Nat)
  | convertOfFormatWidth (lane : Nat)
  | convertOfBinaryPoint (lane : Nat)
  | negativeLatency
  | invalidResolvedConfiguration
  deriving DecidableEq, Repr

def groupMaximum (xs : List Nat) : Nat := xs.foldr max 0

def lengthGroupConsistent (xs : List Nat) : Bool :=
  xs.all (fun x => x == 1 || x == groupMaximum xs)

theorem length_group_characterization (xs : List Nat) :
    lengthGroupConsistent xs = true ↔
      ∀ x ∈ xs, x = 1 ∨ x = groupMaximum xs := by
  simp [lengthGroupConsistent, List.all_eq_true]

def RawConfiguration.inputLengths (r : RawConfiguration) : List Nat :=
  [r.nBitsIn.data.length, r.binPtIn.data.length, r.typeIn.data.length]

def RawConfiguration.outputLengths (r : RawConfiguration) : List Nat :=
  [r.nBitsOut.data.length, r.binPtOut.data.length,
    r.typeOut.data.length, r.quantization.data.length, r.overflow.data.length]

/-- Find first 0-based index violating predicate `p`. -/
def findFirstInvalidAux (p : Int → Bool) : Nat → List Int → Option (Nat × Int)
  | _, [] => none
  | i, x :: xs => if p x then findFirstInvalidAux p (i + 1) xs else some (i, x)

def findFirstInvalid (p : Int → Bool) (xs : List Int) : Option (Nat × Int) :=
  findFirstInvalidAux p 0 xs

/-- Upfront vector/attribute/domain checks in exact `bus_convert_init.m:66-98` order. -/
def validateRawDescriptors (r : RawConfiguration) : Except ConfigurationError Unit :=
  if !r.nBitsIn.isVector then .error (.nonvectorDescriptor "n_bits_in")
  else if !r.binPtIn.isVector then .error (.nonvectorDescriptor "bin_pt_in")
  else if !r.typeIn.isVector then .error (.nonvectorDescriptor "type_in")
  else if !r.nBitsOut.isVector then .error (.nonvectorDescriptor "n_bits_out")
  else if !r.binPtOut.isVector then .error (.nonvectorDescriptor "bin_pt_out")
  else if !r.typeOut.isVector then .error (.nonvectorDescriptor "type_out")
  else if !r.overflow.isVector then .error (.nonvectorDescriptor "overflow")
  else if !r.quantization.isVector then .error (.nonvectorDescriptor "quantization")
  else match findFirstInvalid (fun x => decide (0 < x)) r.nBitsIn.data with
  | some (i, _) => .error (.nonpositiveInputWidth i)
  | none => match findFirstInvalid (fun x => decide (0 < x)) r.nBitsOut.data with
    | some (i, _) => .error (.nonpositiveOutputWidth i)
    | none => match findFirstInvalid (fun x => x == 0 || x == 1 || x == 2) r.typeIn.data with
      | some (i, code) => .error (.invalidTypeIn i code)
      | none => match findFirstInvalid (fun x => x == 0 || x == 1) r.typeOut.data with
        | some (i, code) => .error (.invalidTypeOut i code)
        | none => match findFirstInvalid (fun x => x == 0 || x == 1 || x == 2) r.overflow.data with
          | some (i, code) => .error (.invalidOverflow i code)
          | none => match findFirstInvalid (fun x => x == 0 || x == 1 || x == 2) r.quantization.data with
            | some (i, code) => .error (.invalidQuantization i code)
            | none => .ok ()

/-- Row repetition (`repmat(reshape(x, 1, []), 1, count / length)`). -/
def repeatRow (count : Nat) (xs : List Int) : List Int :=
  (List.replicate (count / xs.length) xs).flatten

/-- Complex row interleaving (`reshape([x; x], 1, 2*count)`), identical for row and column vectors. -/
def duplicateRow (xs : List Int) : List Int :=
  xs.flatMap fun x => [x, x]

def expandVector (count : Nat) (complex : Bool) (a : RawArray) : List Int :=
  let repeated := repeatRow count a.data
  if complex then duplicateRow repeated else repeated

structure ExpandedConfiguration where
  count : Nat
  nBitsIn : List Int
  binPtIn : List Int
  typeIn : List Int
  nBitsOut : List Int
  binPtOut : List Int
  typeOut : List Int
  quantization : List Int
  overflow : List Int
  deriving DecidableEq, Repr

inductive SourceExpansion where
  | empty
  | populated (e : ExpandedConfiguration)
  deriving DecidableEq, Repr

/-- Exact `bus_convert_init.m:57-166` expansion order. -/
def sourceExpand (r : RawConfiguration) : Except ConfigurationError SourceExpansion :=
  if r.nBitsIn.data.isEmpty then .ok .empty
  else match validateRawDescriptors r with
  | .error e => .error e
  | .ok () =>
    if lengthGroupConsistent r.inputLengths = false then .error .inputListConflict
    else if lengthGroupConsistent r.outputLengths = false then .error .outputListConflict
    else
      let comp := groupMaximum r.inputLengths
      let compo := groupMaximum r.outputLengths
      if comp % compo ≠ 0 then .error (.outputNotDivisor compo comp)
      else
        let complex := r.cmplx == "on"
        let total := if complex then 2 * comp else comp
        .ok (.populated
          ⟨total,
           expandVector comp complex r.nBitsIn,
           expandVector comp complex r.binPtIn,
           expandVector comp complex r.typeIn,
           expandVector comp complex r.nBitsOut,
           expandVector comp complex r.binPtOut,
           expandVector comp complex r.typeOut,
           expandVector comp complex r.quantization,
           expandVector comp complex r.overflow⟩)

theorem empty_precedes_all_validation (r : RawConfiguration)
    (h : r.nBitsIn.data = []) : sourceExpand r = .ok .empty := by
  simp [sourceExpand, h]

theorem duplicateRow_exact (xs : List Int) :
    duplicateRow xs = xs.flatMap (fun x => [x, x]) := rfl

/-- `CASPER-010` positive contract: after `reshape(..., 1, [])`, a column vector
produces the exact same complex-interleaved lane sequence as a row vector. -/
theorem column_complex_interleaving_matches_row (xs : List Int) :
    expandVector xs.length true (.column xs) = expandVector xs.length true (.row xs) ∧
    expandVector xs.length true (.column xs) = xs.flatMap (fun x => [x, x]) := by
  have h1 : expandVector xs.length true (.column xs) = expandVector xs.length true (.row xs) := rfl
  refine ⟨h1, ?_⟩
  unfold expandVector repeatRow RawArray.column duplicateRow
  cases xs with
  | nil => rfl
  | cons y ys => simp

/-- `CASPER-010` positive contract: non-vector 2D matrices (e.g. `2 × 2`) and
empty secondary descriptors are rejected upfront by `isvector`. -/
def matrixWitness : RawArray := ⟨[3, 5, 7, 9], 2, 2, rfl⟩

theorem nonvector_descriptor_rejected (r : RawConfiguration)
    (h : r.nBitsIn = matrixWitness) :
    sourceExpand r = .error (.nonvectorDescriptor "n_bits_in") := by
  simp [sourceExpand, validateRawDescriptors, h, matrixWitness, RawArray.isVector]

/-! ### Popup label mapping and normalization (`CASPER-177` fix) -/

/-- Parent quantization switch labels (`bus_convert_init.m:235-242`). -/
def parentQuantizationLabel : Quant → String
  | .truncate => "Truncate"
  | .roundAway => "Round  (unbiased: +/- Inf)"
  | .roundEven => "Round  (unbiased: Even Values)"

/-- Parent overflow switch labels (`bus_convert_init.m:243-250`). -/
def parentOverflowLabel : OverflowMode → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .error => "Error"

/-- Labels actually sent to `casper_library_misc/convert_of` (`bus_convert_init.m:263-264`). -/
def convertOfSentQuantizationLabel : Quant → String
  | .truncate => "Truncate"
  | .roundAway => "Round  (unbiased: +/- Inf)"
  | .roundEven => "Round  (unbiased: even values)"

def convertOfSentOverflowLabel : OverflowMode → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .error => "Error"

/-- Labels actually sent to `xbsIndex_r4/Convert` (`bus_convert_init.m:275-276`). -/
def vendorConvertOverflowLabel (oflow : String) : String :=
  if oflow == "Error" then "Flag as error" else oflow

/-- Pinned `convert_of` (SID 50) `quantization` popup options. -/
def convertOfQuantizationOptions : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: even values)"]

/-- Pinned `convert_of` (SID 50) `overflow` popup options. -/
def convertOfOverflowOptions : List String := ["Wrap", "Saturate", "Error"]

/-- Case-insensitive ASCII equality matching MATLAB `strcmpi` on popup labels. -/
def asciiCharLower (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def asciiEqIgnoreCase (a b : String) : Bool :=
  a.toList.map asciiCharLower == b.toList.map asciiCharLower

/-- Label normalization inside `convert_of_init.m:91-101`. -/
def convertOfNormalizedQuantization (q : String) : String :=
  if asciiEqIgnoreCase q "Round  (unbiased: Even Values)" then "Round  (unbiased: Even Values)"
  else if asciiEqIgnoreCase q "Truncate" then "Truncate"
  else q

def convertOfNormalizedOverflow (o : String) : String :=
  if asciiEqIgnoreCase o "Error" || asciiEqIgnoreCase o "Flag as error" then "Flag as error"
  else if asciiEqIgnoreCase o "Wrap" then "Wrap"
  else if asciiEqIgnoreCase o "Saturate" then "Saturate"
  else o

/-- `CASPER-177` positive contract: every mode pair emitted by `bus_convert_init.m`
to `convert_of` belongs to the pinned `convert_of` popup menu. -/
theorem convertOf_sent_labels_in_popups (q : Quant) (o : OverflowMode) :
    convertOfSentQuantizationLabel q ∈ convertOfQuantizationOptions ∧
    convertOfSentOverflowLabel o ∈ convertOfOverflowOptions := by
  cases q <;> cases o <;> decide

/-- `CASPER-177` positive contract: `convert_of_init.m` normalizes every emitted
popup label to the exact Xilinx `Convert` label used on the `conv_xbs` path. -/
theorem convertOf_normalized_labels_match_vendor (q : Quant) (o : OverflowMode) :
    convertOfNormalizedQuantization (convertOfSentQuantizationLabel q) =
      parentQuantizationLabel q ∧
    convertOfNormalizedOverflow (convertOfSentOverflowLabel o) =
      vendorConvertOverflowLabel (parentOverflowLabel o) := by
  cases q <;> cases o <;> decide

/-- Exact domain-checked mode decoding (`CASPER-333` fix: no carry from prior lane). -/
def decodeQuantization (code : Int) : Option Quant :=
  if code = 0 then some .truncate
  else if code = 1 then some .roundAway
  else if code = 2 then some .roundEven
  else none

def decodeOverflow (code : Int) : Option OverflowMode :=
  if code = 0 then some .wrap
  else if code = 1 then some .saturate
  else if code = 2 then some .error
  else none

def inputArithmeticOfCode (n : Int) : InputArithmetic :=
  if n = 0 then .unsigned else if n = 2 then .boolean else .signed

structure RawLane where
  nIn : Int
  nOut : Int
  bpIn : Int
  bpOut : Int
  typeIn : Int
  typeOut : Int
  quantization : Int
  overflow : Int
  deriving DecidableEq, Repr

def ExpandedConfiguration.rawLanes (e : ExpandedConfiguration) : List RawLane :=
  (List.range e.count).map fun i =>
    ⟨e.nBitsIn[i]!, e.nBitsOut[i]!, e.binPtIn[i]!, e.binPtOut[i]!,
      e.typeIn[i]!, e.typeOut[i]!, e.quantization[i]!, e.overflow[i]!⟩

/-- Single-pass `bus_expand_init.m:94-119` validation (width, `flintmax` running sum,
binary point ≤ width, arithmetic type, Boolean format). -/
def validateInputLane (index : Nat) (l : RawLane) : Except ConfigurationError Unit :=
  if l.nIn ≤ 0 then .error (.nonpositiveInputWidth index)
  else if (l.nIn : Int) < l.bpIn then .error (.excessiveInputBinaryPoint index)
  else if l.typeIn ≠ 0 ∧ l.typeIn ≠ 1 ∧ l.typeIn ≠ 2 then
    .error (.invalidTypeIn index l.typeIn)
  else if l.typeIn = 2 ∧ (l.nIn ≠ 1 ∨ l.bpIn ≠ 0) then
    .error (.invalidBooleanFormat index)
  else .ok ()

def validateInputLanes : Nat → Nat → List RawLane → Except ConfigurationError Unit
  | _, _, [] => .ok ()
  | i, total, l :: ls => do
      if l.nIn ≤ 0 then throw (.nonpositiveInputWidth i)
      let w := l.nIn.toNat
      if maxExpandBusBits < total + w then throw (.totalBusWidthOverflow i)
      validateInputLane i l
      validateInputLanes (i + 1) (total + w) ls

/-- Per-lane converter validation matching `bus_convert_init.m:229-290` +
`convert_of_init.m:66-77`. -/
def resolveLaneModes (ofEnabled : Bool) :
    Nat → List RawLane → Except ConfigurationError (List LaneConfig)
  | _, [] => .ok []
  | i, l :: ls => do
      if l.typeOut ≠ 0 ∧ l.typeOut ≠ 1 then
        throw (.invalidTypeOut i l.typeOut)
      let q ← match decodeQuantization l.quantization with
        | none => throw (.invalidQuantization i l.quantization)
        | some q => pure q
      let o ← match decodeOverflow l.overflow with
        | none => throw (.invalidOverflow i l.overflow)
        | some o => pure o
      if l.nOut ≤ 0 then throw (.nonpositiveOutputWidth i)
      let outSigned := l.typeOut == 1
      if ofEnabled && outSigned then
        if 4096 < l.nIn ∨ 4096 < l.nOut then throw (.convertOfFormatWidth i)
        if l.bpIn < 0 ∨ l.nIn < l.bpIn ∨ l.bpOut < 0 ∨ l.nOut < l.bpOut then
          throw (.convertOfBinaryPoint i)
      let tail ← resolveLaneModes ofEnabled (i + 1) ls
      pure (⟨l.nIn.toNat, l.nOut.toNat, l.bpIn, l.bpOut,
        inputArithmeticOfCode l.typeIn, outSigned, q, o⟩ :: tail)

def resolveLanes (ofEnabled : Bool) (ls : List RawLane) :
    Except ConfigurationError (List LaneConfig) := do
  validateInputLanes 0 0 ls
  resolveLaneModes ofEnabled 0 ls

inductive Resolution where
  | empty
  | circuit (c : Configuration)
  deriving DecidableEq, Repr

def admitConfiguration (c : Configuration) : Except ConfigurationError Resolution :=
  if Valid c then .ok (.circuit c) else .error .invalidResolvedConfiguration

def admitExpanded (r : RawConfiguration) (e : ExpandedConfiguration) :
    Except ConfigurationError Resolution :=
  match resolveLanes (r.of == "on") e.rawLanes with
  | .error er => .error er
  | .ok ls =>
    if r.latency < 0 then .error .negativeLatency
    else
      let c : Configuration := ⟨ls, r.latency.toNat, r.misc == "on", r.of == "on", r.cmplx == "on"⟩
      admitConfiguration c

def RawConfiguration.resolve (r : RawConfiguration) : Except ConfigurationError Resolution :=
  match sourceExpand r with
  | .error e => .error e
  | .ok .empty => .ok .empty
  | .ok (.populated e) => admitExpanded r e

theorem admit_configuration_valid (c d : Configuration)
    (h : admitConfiguration c = .ok (.circuit d)) : Valid d := by
  unfold admitConfiguration at h
  split at h
  next hv => cases h; exact hv
  next hv => cases h

theorem every_valid_configuration_admitted (c : Configuration) (h : Valid c) :
    admitConfiguration c = .ok (.circuit c) := by
  simp [admitConfiguration, h]

theorem admitExpanded_valid (r : RawConfiguration) (e : ExpandedConfiguration)
    (c : Configuration) (h : admitExpanded r e = .ok (.circuit c)) : Valid c := by
  unfold admitExpanded at h
  split at h
  next er he => cases h
  next ls he =>
    split at h
    next hneg => cases h
    next hnonneg => exact admit_configuration_valid _ c h

theorem RawConfiguration.resolve_valid (r : RawConfiguration) (c : Configuration)
    (h : r.resolve = .ok (.circuit c)) : Valid c := by
  unfold RawConfiguration.resolve at h
  split at h
  next er he => cases h
  next he => cases h
  next e he => exact admitExpanded_valid r e c h

/-- Coverage of every raw configuration: empty outcome, admitted circuit satisfying
`Valid`, or explicit error. -/
theorem resolve_outcome_partition (r : RawConfiguration) :
    r.resolve = .ok .empty ∨
    (∃ c, r.resolve = .ok (.circuit c) ∧ Valid c) ∨
    ∃ e, r.resolve = .error e := by
  cases h : r.resolve with
  | error e => exact Or.inr (Or.inr ⟨e, rfl⟩)
  | ok res =>
      cases res with
      | empty => exact Or.inl rfl
      | circuit c => exact Or.inr (Or.inl ⟨c, rfl, r.resolve_valid c h⟩)

def maskDefault : RawConfiguration :=
  { nBitsIn := .empty, binPtIn := .scalar 8, typeIn := .scalar 1,
    nBitsOut := .scalar 8, binPtOut := .scalar 4, typeOut := .scalar 1,
    quantization := .scalar 1, overflow := .scalar 1, latency := 2,
    cmplx := "off", misc := "on", of := "on" }

def initializerDefault : RawConfiguration :=
  { maskDefault with nBitsIn := .row [8, 8, 8] }

def publicMaskParameters : List String :=
  ["n_bits_in", "bin_pt_in", "cmplx", "n_bits_out", "bin_pt_out",
   "quantization", "overflow", "csp_latency", "of", "misc"]

def defaultLane : LaneConfig := ⟨8, 8, 8, 4, .signed, true, .roundAway, .saturate⟩

theorem public_mask_has_ten_parameters : publicMaskParameters.length = 10 ∧
    "type_in" ∉ publicMaskParameters ∧ "type_out" ∉ publicMaskParameters := by decide

theorem mask_default_empty : maskDefault.resolve = .ok .empty := by decide

theorem initializer_default_populated : initializerDefault.resolve =
    .ok (.circuit ⟨[defaultLane, defaultLane, defaultLane], 2, true, true, false⟩) := by decide

/-- Positive `CASPER-177` witnesses: `overflow = 2` and `quantization = 2` with
`of = 'on'` now resolve cleanly to circuits with `convert_of` popup translation. -/
theorem default_flag_as_error_admitted :
    ({ initializerDefault with overflow := .scalar 2 }).resolve =
      .ok (.circuit ⟨List.replicate 3 { defaultLane with overflow := .error }, 2, true, true, false⟩) := by
  decide

theorem default_even_rounding_admitted :
    ({ initializerDefault with quantization := .scalar 2 }).resolve =
      .ok (.circuit ⟨List.replicate 3 { defaultLane with quantization := .roundEven }, 2, true, true, false⟩) := by
  decide

theorem default_flag_as_error_without_convert_of :
    ({ initializerDefault with overflow := .scalar 2, of := "off" }).resolve =
      .ok (.circuit ⟨List.replicate 3 { defaultLane with overflow := .error }, 2, true, false, false⟩) := by
  decide

/-- Positive `CASPER-083` witness: `type_out = 0` resolves with `requestedTypeOut = false`
both with `of = 'on'` (`unsigned_overflow`) and `of = 'off'`. -/
theorem unsigned_type_out_resolved :
    ({ initializerDefault with typeOut := .scalar 0, of := "on" }).resolve =
      .ok (.circuit ⟨List.replicate 3 { defaultLane with requestedTypeOut := false }, 2, true, true, false⟩) ∧
    ({ initializerDefault with typeOut := .scalar 0, of := "off" }).resolve =
      .ok (.circuit ⟨List.replicate 3 { defaultLane with requestedTypeOut := false }, 2, true, false, false⟩) := by
  decide

/-- Positive `CASPER-332` witness: `type_in = 9` (discard) is rejected upfront at the
offending lane before `bus_expand` is ever invoked. -/
theorem type_in_discard_rejected_upfront :
    ({ initializerDefault with typeIn := .row [1, 9, 1] }).resolve =
      .error (.invalidTypeIn 1 9) ∧
    ({ initializerDefault with typeIn := .scalar 9 }).resolve =
      .error (.invalidTypeIn 0 9) := by decide

/-- Positive `CASPER-333` witnesses: invalid `type_out`, `overflow`, or `quantization`
codes at any lane (including later lanes after a valid first lane) are rejected upfront,
never inheriting the previous lane's mode. -/
theorem invalid_later_mode_rejected :
    ({ initializerDefault with typeOut := .row [1, 7, 1] }).resolve =
      .error (.invalidTypeOut 1 7) ∧
    ({ initializerDefault with overflow := .row [0, -7, 1] }).resolve =
      .error (.invalidOverflow 1 (-7)) ∧
    ({ initializerDefault with quantization := .row [0, 99, 1] }).resolve =
      .error (.invalidQuantization 1 99) := by decide

theorem empty_ignores_negative_latency_and_bad_modes :
    ({ maskDefault with
      latency := -3
      quantization := .scalar 42
      overflow := .empty
      binPtIn := .empty }).resolve = .ok .empty := by decide

theorem output_periodic_divisor_witness :
    ({ initializerDefault with
      nBitsIn := .row [8, 8, 8, 8, 8, 8]
      nBitsOut := .row [4, 8]
      binPtOut := .scalar 0 }).resolve =
      .ok (.circuit ⟨[⟨8, 4, 8, 0, .signed, true, .roundAway, .saturate⟩,
                      ⟨8, 8, 8, 0, .signed, true, .roundAway, .saturate⟩,
                      ⟨8, 4, 8, 0, .signed, true, .roundAway, .saturate⟩,
                      ⟨8, 8, 8, 0, .signed, true, .roundAway, .saturate⟩,
                      ⟨8, 4, 8, 0, .signed, true, .roundAway, .saturate⟩,
                      ⟨8, 8, 8, 0, .signed, true, .roundAway, .saturate⟩],
                     2, true, true, false⟩) := by decide

theorem output_nondivisor_rejected :
    ({ initializerDefault with nBitsOut := .row [4, 8] }).resolve =
      .error (.outputNotDivisor 2 3) := by decide

theorem complex_column_vector_witness :
    ({ initializerDefault with
      nBitsIn := .column [6, 10]
      binPtIn := .column [2, 4]
      nBitsOut := .column [4, 8]
      binPtOut := .column [1, 3]
      cmplx := "on" }).resolve =
      ({ initializerDefault with
        nBitsIn := .row [6, 10]
        binPtIn := .row [2, 4]
        nBitsOut := .row [4, 8]
        binPtOut := .row [1, 3]
        cmplx := "on" }).resolve := by decide

theorem empty_secondary_descriptor_rejected :
    ({ initializerDefault with binPtIn := .empty }).resolve =
      .error (.nonvectorDescriptor "bin_pt_in") := by decide

def quantizationCode : Quant → Int
  | .truncate => 0
  | .roundAway => 1
  | .roundEven => 2

def overflowCode : OverflowMode → Int
  | .wrap => 0
  | .saturate => 1
  | .error => 2

def switchName (b : Bool) : String := if b then "on" else "off"

def rawModeWitness (q : Quant) (o : OverflowMode) (outputSigned misc of complex : Bool) :
    RawConfiguration :=
  { maskDefault with
    nBitsIn := .scalar 8
    binPtIn := .scalar 0
    binPtOut := .scalar 0
    typeOut := .scalar (if outputSigned then 1 else 0)
    latency := 0
    quantization := .scalar (quantizationCode q)
    overflow := .scalar (overflowCode o)
    misc := switchName misc
    of := switchName of
    cmplx := switchName complex }

def modeWitnessLane (q : Quant) (o : OverflowMode) (outputSigned : Bool) : LaneConfig :=
  ⟨8, 8, 0, 0, .signed, outputSigned, q, o⟩

/-- Unconditional `CASPER-177` + `CASPER-083` resolution theorem: ALL 9 quantization/overflow
pairs, BOTH output signedness settings (`type_out ∈ {0, 1}`), BOTH `of` settings (`on`/`off`),
BOTH `misc` settings, and BOTH real/complex layouts resolve to admitted circuits. -/
theorem all_modes_and_interfaces_resolve (q : Quant) (o : OverflowMode)
    (outputSigned misc of complex : Bool) :
    (rawModeWitness q o outputSigned misc of complex).resolve =
      .ok (.circuit ⟨List.replicate (if complex then 2 else 1) (modeWitnessLane q o outputSigned),
        0, misc, of, complex⟩) := by
  cases q <;> cases o <;> cases outputSigned <;> cases misc <;> cases of <;> cases complex <;> decide

def productiveLane (width : Nat) (q : Quant) (o : OverflowMode) (outputSigned : Bool := true) :
    LaneConfig :=
  ⟨width + 1, width + 1, 0, 0, .signed, outputSigned, q, o⟩

def productiveConfiguration (count width latency : Nat) (q : Quant) (o : OverflowMode)
    (misc of complex : Bool) (outputSigned : Bool := true) : Configuration :=
  ⟨List.replicate (count + 1) (productiveLane width q o outputSigned), latency, misc, of, complex⟩

theorem sum_replicate_nat (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ k ih =>
      simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

theorem productive_configuration_valid (count width latency : Nat) (q : Quant)
    (o : OverflowMode) (misc of complex : Bool) (outputSigned : Bool := true)
    (hw : width < 4096) (hsum : (count + 1) * (width + 1) ≤ maxExpandBusBits) :
    Valid (productiveConfiguration count width latency q o misc of complex outputSigned) := by
  refine ⟨by simp [productiveConfiguration], ?_, ?_⟩
  · have hmap : (List.replicate (count + 1) (productiveLane width q o outputSigned)).map (·.nIn) =
        List.replicate (count + 1) (width + 1) := by
      simp [productiveLane]
    rw [productiveConfiguration, hmap, sum_replicate_nat]
    exact hsum
  · intro l hl
    have he : l = productiveLane width q o outputSigned := by
      simpa [productiveConfiguration] using hl
    subst l
    refine ⟨?_, ?_⟩
    · simp [LaneConfig.Valid, productiveLane]
      omega
    · intro _
      simp [ConvertOfLaneValid, productiveLane]
      omega

theorem arbitrary_size_configuration_witness (count width latency : Nat) (q : Quant)
    (o : OverflowMode) (misc of complex : Bool) (outputSigned : Bool := true)
    (hw : width < 4096) (hsum : (count + 1) * (width + 1) ≤ maxExpandBusBits) :
    ∃ c : Configuration, Valid c ∧ c.lanes.length = count + 1 ∧
      c.latency = latency ∧ c.misc = misc ∧ c.of = of ∧ c.complex = complex := by
  refine ⟨productiveConfiguration count width latency q o misc of complex outputSigned,
    productive_configuration_valid _ _ _ _ _ _ _ _ outputSigned hw hsum, ?_⟩
  simp [productiveConfiguration]

/-!
## MATLAB 11-Class Value Equality, Standalone vs Cell-Element `strcmp`, `get_var`,
## `same_state` v3 / `save_state` / `invalidate_state` / `begin_bus_redraw`,
## `reuse_block`, and Short-Circuit Callback Lifecycle (`CASPER-006`)
-/

/-- All 11 MATLAB numeric and logical array classes. -/
inductive NumericClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq, BEq, Repr

def allNumericClasses : List NumericClass :=
  [.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32, .int64, .uint64, .logical]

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

inductive FloatScalar where
  | finite (num : Int) (den : Nat)
  | negZero
  | posInf
  | negInf
  | nan
  deriving DecidableEq, BEq, Repr

def floatEqual (nanEq : Bool) : FloatScalar → FloatScalar → Bool
  | .nan, .nan => nanEq
  | .nan, _ | _, .nan => false
  | .posInf, .posInf => true
  | .negInf, .negInf => true
  | .posInf, _ | _, .posInf | .negInf, _ | _, .negInf => false
  | .negZero, .negZero => true
  | .negZero, .finite n d | .finite n d, .negZero => 0 < d && n == 0
  | .finite n1 d1, .finite n2 d2 => 0 < d1 && 0 < d2 && n1 * Int.ofNat d2 == n2 * Int.ofNat d1

structure ComplexScalar where
  re : FloatScalar
  im : FloatScalar := .finite 0 1
  deriving DecidableEq, BEq, Repr

def complexEqual (nanEq : Bool) (a b : ComplexScalar) : Bool :=
  floatEqual nanEq a.re b.re && floatEqual nanEq a.im b.im

inductive MatlabValue where
  | numeric (cls : NumericClass) (dims : List Nat) (elems : List ComplexScalar)
  | char (dims : List Nat) (codeUnits : List Nat)
  | cell (dims : List Nat) (elems : List MatlabValue)
  | structVal (dims : List Nat) (fields : List (String × MatlabValue))
  deriving BEq, Repr

def shapeElementCount : List Nat → Nat
  | [] => 1
  | d :: ds => d * shapeElementCount ds

def asciiToUtf16 (s : String) : List Nat :=
  s.toList.map Char.toNat

def matlabChar (s : String) : MatlabValue :=
  let units := asciiToUtf16 s
  .char [1, units.length] units

def matlabReal (cls : NumericClass) (n : Int) : MatlabValue :=
  .numeric cls [1, 1] [⟨.finite n 1, .finite 0 1⟩]

def matlabRealRow (cls : NumericClass) (xs : List Int) : MatlabValue :=
  .numeric cls [1, xs.length] (xs.map fun x => ⟨.finite x 1, .finite 0 1⟩)

def valueClass : MatlabValue → String
  | .numeric cls _ _ => cls.className
  | .char _ _ => "char"
  | .cell _ _ => "cell"
  | .structVal _ _ => "struct"

def valueDims : MatlabValue → List Nat
  | .numeric _ dims _ => dims
  | .char dims _ => dims
  | .cell dims _ => dims
  | .structVal dims _ => dims

def listAll2 {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && listAll2 p as bs
  | _, _ => false

def lookupField (fields : List (String × MatlabValue)) (name : String) : Option MatlabValue :=
  (fields.find? (fun kv => kv.1 == name)).map Prod.snd

/-- MATLAB `isequal` (`nanEq = false`) and `isequaln` (`nanEq = true`). -/
def matlabEqual (nanEq : Bool) : MatlabValue → MatlabValue → Bool
  | .numeric _ d1 e1, .numeric _ d2 e2 =>
      d1 == d2 && listAll2 (complexEqual nanEq) e1 e2
  | .char d1 u1, .char d2 u2 =>
      d1 == d2 && u1 == u2
  | .cell d1 e1, .cell d2 e2 =>
      d1 == d2 && matlabEqualList nanEq e1 e2
  | .structVal d1 f1, .structVal d2 f2 =>
      d1 == d2 && f1.length == f2.length && matlabEqualFields nanEq f1 f2
  | _, _ => false
where
  matlabEqualList (nanEq : Bool) : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | a :: as, b :: bs => matlabEqual nanEq a b && matlabEqualList nanEq as bs
    | _, _ => false
  matlabEqualFields (nanEq : Bool) : List (String × MatlabValue) → List (String × MatlabValue) → Bool
    | [], _ => true
    | (k, v) :: rest, target =>
      match lookupField target k with
      | some v' => matlabEqual nanEq v v' && matlabEqualFields nanEq rest target
      | none => false

def isequal (a b : MatlabValue) : Bool := matlabEqual false a b
def isequaln (a b : MatlabValue) : Bool := matlabEqual true a b

/-- `same_values` from `same_state.m`: exact class and shape match, recursing on cells. -/
def sameValues : MatlabValue → MatlabValue → Bool
  | .cell d1 e1, .cell d2 e2 => d1 == d2 && sameValuesList e1 e2
  | a, b => valueClass a == valueClass b && valueDims a == valueDims b && isequaln a b
where
  sameValuesList : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | a :: as, b :: bs => sameValues a b && sameValuesList as bs
    | _, _ => false

theorem matlab_equality_contracts :
    allNumericClasses.length = 11 ∧
    -- Cross-class equality under isequal/isequaln, class-distinguished by sameValues
    isequal (matlabReal .int32 1) (matlabReal .double 1) = true ∧
    isequal (matlabReal .logical 1) (matlabReal .uint8 1) = true ∧
    isequal (matlabReal .int64 8) (matlabReal .uint64 8) = true ∧
    sameValues (matlabReal .int32 1) (matlabReal .double 1) = false ∧
    sameValues (matlabReal .logical 1) (matlabReal .uint8 1) = false ∧
    -- +0 / -0 and ±∞
    isequal (.numeric .double [1, 1] [⟨.negZero, .finite 0 1⟩]) (matlabReal .double 0) = true ∧
    isequal (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) = true ∧
    isequal (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) (.numeric .double [1, 1] [⟨.negInf, .finite 0 1⟩]) = false ∧
    -- Complex imag-NaN: equal under isequaln/sameValues, unequal under isequal, real part still compared
    isequal (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) = false ∧
    isequaln (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) = true ∧
    isequaln (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 2 1, .nan⟩]) = false ∧
    -- Empty shapes distinguished by dims
    isequaln (.numeric .double [0, 0] []) (.numeric .double [0, 1] []) = false ∧
    isequaln (.numeric .double [0, 1] []) (.numeric .double [1, 0] []) = false ∧
    -- UTF-16 BMP and surrogate pairs, case-sensitive, distinct from numeric code points
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0041]) = true ∧
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0061]) = false ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE00]) = true ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE01]) = false ∧
    isequal (.char [1, 1] [65]) (matlabReal .double 65) = false ∧
    -- Nested cell class distinction in sameValues
    sameValues (.cell [1, 1] [matlabReal .double 1]) (.cell [1, 1] [matlabReal .int32 1]) = false := by
  decide

/-! ### Standalone `strcmp` vs cell-element `strcmp` in `get_var` -/

/-- Exact cell-element `strcmp(pattern, elem)` semantics (used by `get_var.m`:
`names = varargin(1:2:end); i = find(strcmp(varname, names), 1)`):
matches ONLY a row-shaped `char` array (`dims == [1, len]`, or empty char when
`pattern = ""`). NEVER unwraps cell arrays (so nested `{{'key'}}` fails) and
rejects column `char` arrays (`[2, 1]`). -/
def matlabCharEq (pattern : String) (value : MatlabValue) : Bool :=
  let target := asciiToUtf16 pattern
  match value with
  | .char dims units =>
      if target.isEmpty then units.isEmpty && shapeElementCount dims == 0
      else dims == [1, target.length] && units == target
  | _ => false

/-- Standalone `if strcmp(value, pattern)` semantics (used in `bus_convert_init.m`
for `cmplx`, `of`, `misc`, and `quant`): accepts row `char` arrays (`matlabCharEq`)
or 1×1 scalar-cell / nonempty cellstr arrays whose elements satisfy `matlabCharEq`;
rejects nested cells (`{{'on'}}`), column char arrays (`['o'; 'n']`), empty cells
(`{}`), and non-char values. -/
def matlabStrcmp (pattern : String) (value : MatlabValue) : Bool :=
  match value with
  | .char dims units => matlabCharEq pattern (.char dims units)
  | .cell dims elems =>
      !elems.isEmpty && shapeElementCount dims == elems.length &&
      elems.all (matlabCharEq pattern)
  | _ => false

/-- Odd-indexed key lookup from `get_var.m`: only odd slots (0, 2, 4, ...) participate,
using cell-element `matlabCharEq` (never unwrapping nested `{{'key'}}`), first match wins. -/
def lookupOddKey (key : String) : List MatlabValue → Option MatlabValue
  | k :: v :: rest =>
      if matlabCharEq key k then some v else lookupOddKey key rest
  | _ => none

def getVarFuel : Nat → String → List MatlabValue → Option MatlabValue
  | 0, _, _ => none
  | fuel + 1, name, args =>
      match lookupOddKey name args with
      | some v => some v
      | none =>
          match lookupOddKey "defaults" args with
          | some (.cell _ defaultArgs) => getVarFuel fuel name defaultArgs
          | _ => none

def getVar (name : String) (args : List MatlabValue) : Option MatlabValue :=
  getVarFuel (args.length + 4) name args

/-- Exact 15-entry `defaults` cell from `bus_convert_init.m:10-26`. -/
def busConvertDefaultsCell : List MatlabValue :=
  [ matlabChar "drawing_revision", matlabReal .double 6,
    matlabChar "drawing_version", matlabReal .double 2,
    matlabChar "n_bits_in", matlabRealRow .double [8, 8, 8],
    matlabChar "bin_pt_in", matlabReal .double 8,
    matlabChar "type_in", matlabReal .double 1,
    matlabChar "cmplx", matlabChar "off",
    matlabChar "n_bits_out", matlabReal .double 8,
    matlabChar "bin_pt_out", matlabReal .double 4,
    matlabChar "type_out", matlabReal .double 1,
    matlabChar "overflow", matlabReal .double 1,
    matlabChar "quantization", matlabReal .double 1,
    matlabChar "misc", matlabChar "on",
    matlabChar "csp_latency", matlabReal .double 2,
    matlabChar "of", matlabChar "on",
    matlabChar "reg_retiming", matlabChar "on" ]

def busConvertStateArgs (varargin : List MatlabValue) : List MatlabValue :=
  [ matlabChar "defaults",
    .cell [1, busConvertDefaultsCell.length] busConvertDefaultsCell ] ++ varargin

/-- Positive and negative contracts distinguishing standalone `strcmp` from
cell-element `strcmp(..., varargin(1:2:end))` in `get_var`. -/
theorem strcmp_and_get_var_contracts :
    -- Standalone strcmp: accepts row char and 1×1 scalar cell {'on'}
    matlabStrcmp "on" (matlabChar "on") = true ∧
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "on"]) = true ∧
    -- Standalone strcmp: rejects {'off'}, {}, column char ['o';'n'], nested {{'on'}}, numeric 1
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "off"]) = false ∧
    matlabStrcmp "on" (.cell [0, 0] []) = false ∧
    matlabStrcmp "on" (.char [2, 1] (asciiToUtf16 "on")) = false ∧
    matlabStrcmp "on" (.cell [1, 1] [.cell [1, 1] [matlabChar "on"]]) = false ∧
    matlabStrcmp "on" (matlabReal .double 1) = false ∧
    matlabCharEq "" (.char [0, 0] []) = true ∧
    -- Cell-element get_var: NEVER unwraps nested {{'n_bits_in'}} or {{'defaults'}}, rejects column keys
    getVar "n_bits_in" [.cell [1, 1] [matlabChar "n_bits_in"], matlabReal .double 16] = none ∧
    getVar "of" [.cell [1, 1] [matlabChar "defaults"],
                 .cell [1, busConvertDefaultsCell.length] busConvertDefaultsCell] = none ∧
    getVar "of" [.char [2, 1] (asciiToUtf16 "of"), matlabChar "off"] = none ∧
    -- Cell-element get_var: skips values in even slots; first matching key wins
    getVar "of" [matlabChar "cmplx", matlabChar "of",
                 matlabChar "defaults", .cell [1, busConvertDefaultsCell.length] busConvertDefaultsCell] =
      some (matlabChar "on") ∧
    getVar "csp_latency" [matlabChar "csp_latency", matlabReal .double 5,
                          matlabChar "csp_latency", matlabReal .double 1] =
      some (matlabReal .double 5) ∧
    -- Fallback defaults match bus_convert_init.m exact values including drawing_revision=6, drawing_version=2
    getVar "drawing_revision" (busConvertStateArgs []) = some (matlabReal .double 6) ∧
    getVar "drawing_version" (busConvertStateArgs []) = some (matlabReal .double 2) ∧
    getVar "n_bits_in" (busConvertStateArgs []) = some (matlabRealRow .double [8, 8, 8]) ∧
    getVar "reg_retiming" (busConvertStateArgs []) = some (matlabChar "on") ∧
    getVar "missing_key" (busConvertStateArgs []) = none := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Snapshot v3 `same_state` / `save_state` / `same_state_exact` / `invalidate_state` / `begin_bus_redraw` -/

structure SavedUserData where
  version : Option Nat
  stateHash : Option Nat
  snapshot : Option (List MatlabValue)
  parameters : List (String × MatlabValue)
  deriving BEq, Repr

def pairsToParams : List MatlabValue → List (String × MatlabValue)
  | .char _ units :: v :: rest =>
      (String.ofList (units.map Char.ofNat), v) :: pairsToParams rest
  | _ :: _ :: rest => pairsToParams rest
  | _ => []

def sameStateCheck (isLibrary : Bool) (ud : Option SavedUserData)
    (stateArgs : List MatlabValue) (computedHash : Nat) : Bool :=
  if isLibrary then false
  else
    match ud with
    | none => false
    | some saved =>
      saved.version == some 3 &&
      saved.stateHash == some computedHash &&
      match saved.snapshot with
      | some snap =>
          sameValues (.cell [1, snap.length] snap) (.cell [1, stateArgs.length] stateArgs)
      | none => false

def saveStateRecord (isLibrary : Bool) (stateArgs : List MatlabValue)
    (paramArgs : List MatlabValue) (computedHash : Nat) : SavedUserData :=
  if isLibrary then
    { version := none, stateHash := none, snapshot := none, parameters := pairsToParams paramArgs }
  else
    { version := some 3, stateHash := some computedHash, snapshot := some stateArgs,
      parameters := pairsToParams paramArgs }

/-- Faithful `invalidate_state.m:6` (`ud.state = []`): clears ONLY `stateHash := none`,
leaving `version`, `snapshot`, and `parameters` intact while forcing `same_state` to miss. -/
def invalidateStateRecord (ud : Option SavedUserData) : Option SavedUserData :=
  ud.map fun s => { s with stateHash := none }

/-- Faithful `save_state.m:67-78` update including the `separate_key` skip-write guard. -/
def saveStateApply (isLibrary separateKey userDataPersistent : Bool)
    (previous : Option SavedUserData) (stateArgs paramArgs : List MatlabValue)
    (computedHash : Nat) : Bool × Option SavedUserData :=
  let next := saveStateRecord isLibrary stateArgs paramArgs computedHash
  if separateKey && userDataPersistent then
    match previous with
    | some prev =>
      let sameMeta := prev.version == next.version && prev.stateHash == next.stateHash
      let sameKey := sameStateCheck isLibrary (some prev) stateArgs computedHash
      let sameParams :=
        prev.parameters.length == next.parameters.length &&
        next.parameters.all fun (name, val) =>
          match lookupField prev.parameters name with
          | some prevVal => valueClass prevVal == valueClass val && isequaln prevVal val
          | none => false
      if sameMeta && sameKey && sameParams then (false, some prev)
      else (true, some next)
    | none => (true, some next)
  else
    (true, some next)

/-- Faithful `same_state_exact.m` check (used by `bus_expand_init.m`). -/
def sameStateExactCheck (isLibrary : Bool) (ud : Option SavedUserData)
    (args : List MatlabValue) (computedHash : Nat) : Bool :=
  if !sameStateCheck isLibrary ud args computedHash then false
  else
    match ud with
    | none => false
    | some saved =>
      let expected := pairsToParams args
      saved.parameters.length == expected.length &&
      expected.all fun (name, val) =>
        match lookupField saved.parameters name with
        | some savedVal => valueClass savedVal == valueClass val && isequaln savedVal val
        | none => false

/-- Universal non-vacuous `invalidate_state.m` contract: for ANY populated `SavedUserData`,
invalidation clears `stateHash` to `none`, preserves `version`, `snapshot`, and `parameters`,
and forces `same_state` and `same_state_exact` to miss on every call. -/
theorem invalidateStateRecord_preserves_snapshot_and_misses
    (isLib : Bool) (ud : SavedUserData) (args : List MatlabValue) (h : Nat) :
    invalidateStateRecord (some ud) = some { ud with stateHash := none } ∧
    (invalidateStateRecord (some ud)).map (·.snapshot) = some ud.snapshot ∧
    (invalidateStateRecord (some ud)).map (·.parameters) = some ud.parameters ∧
    sameStateCheck isLib (invalidateStateRecord (some ud)) args h = false ∧
    sameStateExactCheck isLib (invalidateStateRecord (some ud)) args h = false := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · cases isLib <;> simp [invalidateStateRecord, sameStateCheck]
  · cases isLib <;> simp [invalidateStateRecord, sameStateExactCheck, sameStateCheck]

/-- `CASPER-006` cache lifecycle contracts (collision safety, version-2 miss, class change,
`separate_key` skip-write vs write-on-class-change, `same_state_exact`, and invalidation). -/
theorem cache_lifecycle_contracts :
    let args := busConvertStateArgs [matlabChar "n_bits_in", matlabRealRow .double [8, 8]]
    let argsOther := busConvertStateArgs [matlabChar "n_bits_in", matlabRealRow .double [16, 16]]
    let argsInt32 := busConvertStateArgs [matlabChar "n_bits_in", matlabRealRow .int32 [8, 8]]
    let paramDouble := [matlabChar "n_bits_in", matlabReal .double 8]
    let paramInt32 := [matlabChar "n_bits_in", matlabReal .int32 8]
    let saved := saveStateRecord false args args 42
    let savedSep := saveStateRecord false args paramDouble 42
    let invalidated := invalidateStateRecord (some saved)
    -- Snapshot v3 hits on identical typed args
    sameStateCheck false (some saved) args 42 = true ∧
    -- Library blocks always miss
    sameStateCheck true (some saved) args 42 = false ∧
    -- Legacy version 2 misses once to force redraw
    sameStateCheck false (some { saved with version := some 2 }) args 42 = false ∧
    -- Hash collision with different args misses (CASPER-006 fix)
    sameStateCheck false (some saved) argsOther 42 = false ∧
    -- Same numeric value with different class (int32 vs double) misses
    sameStateCheck false (some saved) argsInt32 42 = false ∧
    -- invalidate_state clears stateHash, preserves snapshot/parameters, and causes miss
    invalidated = some { saved with stateHash := none } ∧
    sameStateCheck false invalidated args 42 = false ∧
    -- same_state_exact rejects class-changed parameters even on snapshot match
    sameStateExactCheck false (some saved) args 42 = true ∧
    sameStateExactCheck false (some { saved with parameters := pairsToParams argsInt32 }) args 42 = false ∧
    -- save_state separate_key skips redundant set_param only when version/hash/key/param classes all match
    (saveStateApply false true true (some savedSep) args paramDouble 42).1 = false ∧
    (saveStateApply false true true (some savedSep) args paramInt32 42).1 = true ∧
    (saveStateApply false false true (some saved) args args 42).1 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `reuse_block` preserved omitted parameters (`reuse_block.m`) -/

structure ChildBlockState where
  parent : String
  name : String
  refBlock : String
  params : List (String × String)
  deriving DecidableEq, Repr

def upsertParam (k v : String) : List (String × String) → List (String × String)
  | [] => [(k, v)]
  | (k', v') :: rest => if k == k' then (k, v) :: rest else (k', v') :: upsertParam k v rest

def applyParamUpdates (existing updates : List (String × String)) : List (String × String) :=
  updates.foldl (fun acc kv => upsertParam kv.1 kv.2 acc) existing

inductive ReuseResult where
  | added (block : ChildBlockState)
  | reused (block : ChildBlockState)
  | replaced (block : ChildBlockState)
  | multipleHandlesError
  deriving DecidableEq, Repr

/-- Faithful `reuse_block.m` semantics: filters `find_system` candidates to direct
children (`Parent == blk`), rejects multiple handles, reuses matching `refBlock`
preserving omitted parameters, or replaces mismatched `refBlock` resetting omitted
parameters to `defaultParams` (unless `forceReuse` is set). -/
def reuseBlockApply (blk name refBlock : String) (forceReuse : Bool)
    (defaultParams updates : List (String × String))
    (candidates : List ChildBlockState) : ReuseResult :=
  let direct := candidates.filter fun b => b.parent == blk && b.name == name
  match direct with
  | [] => .added ⟨blk, name, refBlock, applyParamUpdates defaultParams updates⟩
  | [existing] =>
      if existing.refBlock == refBlock || forceReuse then
        .reused { existing with params := applyParamUpdates existing.params updates }
      else
        .replaced ⟨blk, name, refBlock, applyParamUpdates defaultParams updates⟩
  | _ :: _ :: _ => .multipleHandlesError

theorem reuse_block_contracts :
    let prev : ChildBlockState :=
      ⟨"sys/bc", "debus", "casper_library_flow_control/bus_expand",
       [("outputNum", "4"), ("mode", "divisions of arbitrary size"), ("outputWidth", "[8 8]")]⟩
    let selfBlk : ChildBlockState :=
      ⟨"sys", "debus", "built-in/SubSystem", [("Tag", "outer")]⟩
    -- Matching refBlock preserves omitted 'outputNum' while updating 'outputWidth'; ignores non-direct parent
    reuseBlockApply "sys/bc" "debus" "casper_library_flow_control/bus_expand" false
      [("outputNum", "2")] [("outputWidth", "[8 8 8]")] [selfBlk, prev] =
      .reused ⟨"sys/bc", "debus", "casper_library_flow_control/bus_expand",
               [("outputNum", "4"), ("mode", "divisions of arbitrary size"), ("outputWidth", "[8 8 8]")]⟩ ∧
    -- Mismatched refBlock replaces block, resetting omitted params to defaults
    reuseBlockApply "sys/bc" "conv_xbs1" "xbsIndex_r4/Convert" false
      [("pipeline", "off")] [("n_bits", "8")]
      [⟨"sys/bc", "conv_xbs1", "casper_library_misc/convert_of", [("csp_latency", "2")]⟩] =
      .replaced ⟨"sys/bc", "conv_xbs1", "xbsIndex_r4/Convert",
                 [("pipeline", "off"), ("n_bits", "8")]⟩ ∧
    -- Force reuse preserves omitted params even on refBlock mismatch
    reuseBlockApply "sys/bc" "conv_xbs1" "xbsIndex_r4/Convert" true
      [("pipeline", "off")] [("n_bits", "8")]
      [⟨"sys/bc", "conv_xbs1", "casper_library_misc/convert_of", [("csp_latency", "2")]⟩] =
      .reused ⟨"sys/bc", "conv_xbs1", "casper_library_misc/convert_of",
               [("csp_latency", "2"), ("n_bits", "8")]⟩ ∧
    -- Multiple direct children with same name trigger casper:MultipleBlocksForName
    reuseBlockApply "sys/bc" "debus" "casper_library_flow_control/bus_expand" false
      [] [] [prev, prev] = .multipleHandlesError := by
  decide

/-! ### Full `bus_convert_init` callback lifecycle & non-vacuous cache-clearing proofs -/

inductive ChildStep where
  | din
  | misci
  | debus
  | convertLane (index : Nat)
  | unsignedOverflow (index : Nat)
  | dmisc
  | bussify
  | ofBussify
  | dout
  | overflowOut
  | misco
  deriving DecidableEq, Repr

/-- Exact ordered list of child draw steps executed by `bus_convert_init.m:186-390`. -/
def plannedChildSteps (c : Configuration) : List ChildStep :=
  [.din] ++
  (if c.misc then [.misci] else []) ++
  [.debus] ++
  (List.range c.lanes.length).flatMap (fun i =>
    let isUnsigned := match c.lanes[i]? with
      | some l => !l.usesConvertOf
      | none => false
    [.convertLane i] ++ (if c.of && isUnsigned then [.unsignedOverflow i] else [])) ++
  (if c.misc then [.dmisc] else []) ++
  [.bussify] ++
  (if c.of then [.ofBussify] else []) ++
  [.dout] ++
  (if c.of then [.overflowOut] else []) ++
  (if c.misc then [.misco] else [])

def executeChildSteps (failStep : ChildStep → Bool) :
    List ChildStep → List ChildStep × Option ChildStep
  | [] => ([], none)
  | step :: rest =>
      if failStep step then ([], some step)
      else
        let (done, err) := executeChildSteps failStep rest
        (step :: done, err)

inductive CallbackOutcome where
  | maskMismatch
  | emptyCacheHit
  | emptyRedrawn
  | validationError (err : ConfigurationError)
  | cacheHit (c : Configuration)
  | childError (c : Configuration) (completed : List ChildStep) (failed : ChildStep)
  | redrawn (c : Configuration) (completed : List ChildStep)
  deriving DecidableEq, Repr

structure CallbackResult where
  outcome : CallbackOutcome
  userData : Option SavedUserData
  deriving BEq, Repr

/-- Faithful end-to-end `bus_convert_init.m` callback lifecycle:
1. `check_mask_type(blk, 'bus_convert')`
2. Empty shortcut: `same_state` -> `begin_bus_redraw` (clears `ud.state`) -> `clean_blocks` -> `save_state`
3. Nonempty validation (`sourceExpand` + `admitExpanded`): errors preserve prior `userData`!
4. Nonempty `same_state`: cache hit returns without redraw
5. `begin_bus_redraw`: invalidates `ud.state := none` (preserving `snapshot`/`parameters`)
6. Ordered `plannedChildSteps` with short-circuit child failure leaving `userData` invalidated
7. `clean_blocks` + `save_state`. -/
def busConvertCallback (maskType : String) (isLibrary : Bool)
    (oldUd : Option SavedUserData) (stateArgs : List MatlabValue) (computedHash : Nat)
    (r : RawConfiguration) (failStep : ChildStep → Bool) : CallbackResult :=
  if maskType ≠ "bus_convert" then
    ⟨.maskMismatch, oldUd⟩
  else if r.nBitsIn.data.isEmpty then
    if sameStateCheck isLibrary oldUd stateArgs computedHash then
      ⟨.emptyCacheHit, oldUd⟩
    else
      ⟨.emptyRedrawn, some (saveStateRecord isLibrary stateArgs stateArgs computedHash)⟩
  else
    match r.resolve with
    | .error err => ⟨.validationError err, oldUd⟩
    | .ok .empty => ⟨.emptyRedrawn, some (saveStateRecord isLibrary stateArgs stateArgs computedHash)⟩
    | .ok (.circuit c) =>
        if sameStateCheck isLibrary oldUd stateArgs computedHash then
          ⟨.cacheHit c, oldUd⟩
        else
          let cleared := invalidateStateRecord oldUd
          let (done, err) := executeChildSteps failStep (plannedChildSteps c)
          match err with
          | some failed => ⟨.childError c done failed, cleared⟩
          | none =>
              ⟨.redrawn c done, some (saveStateRecord isLibrary stateArgs stateArgs computedHash)⟩

theorem mask_check_before_cache (maskType : String) (isLib : Bool)
    (oldUd : Option SavedUserData) (args : List MatlabValue) (h : Nat)
    (r : RawConfiguration) (failStep : ChildStep → Bool)
    (hmask : maskType ≠ "bus_convert") :
    busConvertCallback maskType isLib oldUd args h r failStep = ⟨.maskMismatch, oldUd⟩ := by
  simp [busConvertCallback, hmask]

/-- Non-vacuous proof: validation errors happen BEFORE `begin_bus_redraw`, so for ANY
prior cache state `oldUd` (including a populated v3 cache), `userData` is preserved unchanged. -/
theorem validation_error_preserves_cache (isLib : Bool) (oldUd : Option SavedUserData)
    (args : List MatlabValue) (h : Nat) (r : RawConfiguration) (err : ConfigurationError)
    (failStep : ChildStep → Bool) (hne : r.nBitsIn.data.isEmpty = false)
    (herr : r.resolve = .error err) :
    busConvertCallback "bus_convert" isLib oldUd args h r failStep =
      ⟨.validationError err, oldUd⟩ := by
  simp [busConvertCallback, hne, herr]

theorem executeChildSteps_short_circuit (failStep : ChildStep → Bool)
    (prefixSteps : List ChildStep) (bad : ChildStep) (suffixSteps : List ChildStep)
    (hpre : ∀ s ∈ prefixSteps, failStep s = false) (hbad : failStep bad = true) :
    executeChildSteps failStep (prefixSteps ++ bad :: suffixSteps) = (prefixSteps, some bad) := by
  induction prefixSteps with
  | nil => simp [executeChildSteps, hbad]
  | cons s ss ih =>
      have hs : failStep s = false := hpre s (by simp)
      have hss : ∀ t ∈ ss, failStep t = false := fun t ht => hpre t (by simp [ht])
      simp [executeChildSteps, hs, ih hss]

/-- Non-vacuous cache-clearing and short-circuit proof over an ARBITRARY populated
`oldUd : SavedUserData` (never hardcoded empty): when `same_state` misses and a child
fails during redraw, `busConvertCallback` short-circuits immediately (emitting no later
blocks), clears `ud.state` to `none` while leaving `snapshot` and `parameters` intact,
and ensures `sameStateCheck` misses on the resulting `userData`. -/
theorem child_error_short_circuits_and_invalidates_cache
    (isLib : Bool) (oldUd : SavedUserData) (args : List MatlabValue) (h : Nat)
    (r : RawConfiguration) (c : Configuration) (failStep : ChildStep → Bool)
    (prefixSteps : List ChildStep) (bad : ChildStep) (suffixSteps : List ChildStep)
    (hne : r.nBitsIn.data.isEmpty = false)
    (hres : r.resolve = .ok (.circuit c))
    (hmiss : sameStateCheck isLib (some oldUd) args h = false)
    (hplan : plannedChildSteps c = prefixSteps ++ bad :: suffixSteps)
    (hpre : ∀ s ∈ prefixSteps, failStep s = false)
    (hbad : failStep bad = true) :
    let res := busConvertCallback "bus_convert" isLib (some oldUd) args h r failStep
    res.outcome = .childError c prefixSteps bad ∧
    res.userData = some { oldUd with stateHash := none } ∧
    res.userData.map (·.snapshot) = some oldUd.snapshot ∧
    res.userData.map (·.parameters) = some oldUd.parameters ∧
    sameStateCheck isLib res.userData args h = false := by
  dsimp only [busConvertCallback]
  simp only [hne, Bool.false_eq_true, ite_false, hres, hmiss, hplan,
    executeChildSteps_short_circuit failStep prefixSteps bad suffixSteps hpre hbad]
  have hinv := invalidateStateRecord_preserves_snapshot_and_misses isLib oldUd args h
  exact ⟨rfl, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1⟩

/-- Concrete populated-cache witness exercising `child_error_short_circuits_and_invalidates_cache`
starting from a live v3 `saveStateRecord` (non-empty `stateHash = some 99`, populated `snapshot`). -/
theorem populated_cache_child_error_witness :
    let prevArgs := busConvertStateArgs [matlabChar "n_bits_in", matlabRealRow .double [4, 4]]
    let newArgs := busConvertStateArgs [matlabChar "n_bits_in", matlabRealRow .double [8, 8, 8]]
    let populatedCache := saveStateRecord false prevArgs prevArgs 99
    let res := busConvertCallback "bus_convert" false (some populatedCache) newArgs 100
      initializerDefault (fun s => s == .convertLane 1)
    populatedCache.stateHash = some 99 ∧
    res.outcome = .childError
      ⟨[defaultLane, defaultLane, defaultLane], 2, true, true, false⟩
      [.din, .misci, .debus, .convertLane 0] (.convertLane 1) ∧
    res.userData = some { populatedCache with stateHash := none } ∧
    sameStateCheck false res.userData prevArgs 99 = false ∧
    sameStateCheck false res.userData newArgs 100 = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Casper.BusConvertFamily
