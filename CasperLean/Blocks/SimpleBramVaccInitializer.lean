import CasperLean.Blocks.SimpleBramVaccConfig

/-! SID 999 initialization. Inputs describe evaluated mask values, observed
child dialogs, connectivity and workspace results. Numeric scalars use the
exact integer domain of the double conversions. Cache keys retain the original
MATLAB classes. The separate-key save_state interface is unreachable here. -/

namespace Casper.SimpleBramVacc

inductive NumericClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq

/-- Normal forms for scalar parameters. Non-scalar, non-real, nonfinite and
fractional inputs fail the same validateattributes guard. -/
inductive Value where
  | number (cls : NumericClass) (n : Int)
  | logical (b : Bool)
  | text (s : String)
  | nan
  | invalid (className : String) (shape : List Nat) (payload : String)
  deriving DecidableEq

abbrev Args := List (String × Value)

def doubleValue (n : Int) := Value.number .double n

def scalar : Value → Option Int
  | .number _ n => some n
  | .logical b => some (if b then 1 else 0)
  | _ => none

/-- The mask workspace guard permits only numeric and logical values. -/
def numericEqual (v : Value) (n : Int) : Bool := decide (scalar v = some n)

theorem scalar_contract (cls : NumericClass) (m n : Int) (b : Bool)
    (s payload : String) (shape : List Nat) :
    scalar (.number cls m) = some m ∧ scalar (.logical b) = some (if b then 1 else 0) ∧
    scalar (.text s) = none ∧ scalar .nan = none ∧
    scalar (.invalid s shape payload) = none ∧
    (numericEqual (.number cls m) n = true ↔ m = n) ∧
    (numericEqual (.logical b) n = true ↔ (if b then 1 else 0) = n) ∧
    numericEqual .nan n = false := by
  simp [scalar, numericEqual]

def getValue (name : String) : Args → Value
  | [] => .nan
  | (k, v) :: xs => if k = name then v else getValue name xs

def callback (l a w b : Value) : Args :=
  [("vec_len", l), ("arith_type", a), ("n_bits", w), ("bin_pt", b)]

def extras (xs : Args) : Args :=
  xs.filter fun p => !["vec_len", "n_bits", "bin_pt", "arith_type"].contains p.1

theorem argument_contract (k name : String) (v : Value) (xs : Args) :
    getValue name [] = .nan ∧
    getValue name ((k,v) :: xs) = (if k = name then v else getValue name xs) ∧
    extras [] = [] ∧ extras ((k,v) :: xs) =
      if k = "vec_len" ∨ k = "arith_type" ∨ k = "n_bits" ∨ k = "bin_pt"
      then extras xs else (k,v) :: extras xs := by
  simp [getValue, extras, List.filter_cons, or_comm, or_left_comm]
  split <;> split <;> first | rfl | simp_all

theorem callback_contract (l a w b : Value) (tail : Args) :
    callback l a w b = [("vec_len",l), ("arith_type",a), ("n_bits",w), ("bin_pt",b)] ∧
    callback (doubleValue 8) (.text "Signed") (doubleValue 32) (doubleValue 0) =
      [("vec_len",.number .double 8), ("arith_type",.text "Signed"),
       ("n_bits",.number .double 32), ("bin_pt",.number .double 0)] ∧
    let xs := callback l a w b ++ tail
    getValue "vec_len" xs = l ∧ getValue "arith_type" xs = a ∧
    getValue "n_bits" xs = w ∧ getValue "bin_pt" xs = b ∧ extras xs = extras tail := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive Variant where
  | addr | simple | async
  deriving DecidableEq

inductive Failure where
  | maskType | vecLen | nBits | binPt | graph | vectorLength | depth | terminal
  | evaluation | emptyParam | numericBinding
  deriving DecidableEq

abbrev Children := String → Bool

def variant (has : Children) : Option Variant :=
  if has "delay_bram" && has "addr" && has "we" then some .addr
  else if has "delay_bram" && has "valid" then some .simple
  else if has "Dual Port RAM" && has "valid_in" && has "sync_out" then some .async
  else none

def managed : Variant → List String
  | .addr => ["Constant", "Adder", "delay_bram", "pulse_ext", "Counter"]
  | .simple => ["Constant", "Adder", "delay_bram", "pulse_ext"]
  | .async => ["Constant", "Adder", "Dual Port RAM", "Constant1", "spect_cnt2"]

def inputName : Variant → String
  | .addr => "Delay8"
  | .simple => "din"
  | .async => "Delay"

def graphGuard (has : Children) (l : Int) : Except Failure Variant :=
  match variant has with
  | none => .error .graph
  | some v =>
    if (managed v ++ [inputName v, "Mux"]).all has then
      match v with
      | .simple => if l < 2 + 4 then .error .vectorLength else .ok v
      | .addr => if l < 4 + 4 then .error .vectorLength else .ok v
      | .async =>
        if l ≤ 2 ∨ 1024 ≤ l then .error .depth
        else if l > 53 then .error .terminal else .ok v
    else .error .graph

theorem dispatch_contract (h : Children) :
    variant h = (if h "delay_bram" ∧ h "addr" ∧ h "we" then some .addr
      else if h "delay_bram" ∧ h "valid" then some .simple
      else if h "Dual Port RAM" ∧ h "valid_in" ∧ h "sync_out" then some .async else none) ∧
    (variant h = none → ∀ l, graphGuard h l = .error .graph) := by
  constructor
  · simp [variant, and_assoc]
  · intro he l
    simp [graphGuard, he]

theorem graph_contract (h : Children) (l : Int) :
    (variant h = some .simple → graphGuard h l =
      if h "Constant" ∧ h "Adder" ∧ h "delay_bram" ∧ h "pulse_ext" ∧ h "din" ∧ h "Mux"
      then if l ≤ 5 then .error .vectorLength else .ok .simple else .error .graph) ∧
    (variant h = some .addr → graphGuard h l =
      if h "Constant" ∧ h "Adder" ∧ h "delay_bram" ∧ h "pulse_ext" ∧ h "Counter" ∧
        h "Delay8" ∧ h "Mux"
      then if l ≤ 7 then .error .vectorLength else .ok .addr else .error .graph) ∧
    (variant h = some .async → graphGuard h l =
      if h "Constant" ∧ h "Adder" ∧ h "Dual Port RAM" ∧ h "Constant1" ∧ h "spect_cnt2" ∧
        h "Delay" ∧ h "Mux"
      then if l < 3 ∨ l > 1023 then .error .depth
        else if 54 ≤ l then .error .terminal else .ok .async else .error .graph) := by
  have h6 : l < 6 ↔ l ≤ 5 := by omega
  have h8 : l < 8 ↔ l ≤ 7 := by omega
  have ha : l ≤ 2 ∨ 1024 ≤ l ↔ l < 3 ∨ l > 1023 := by omega
  have ht : l > 53 ↔ 54 ≤ l := by omega
  refine ⟨?_, ?_, ?_⟩ <;> intro hv <;>
    simp [graphGuard, hv, managed, inputName, h6, h8, ha, ht]

structure Dimensions where
  length : Int
  width : Int
  point : Int
  deriving DecidableEq

def validate (mask : String) (xs : Args) : Except Failure Dimensions := do
  if mask ≠ "simple_bram_vacc" then throw .maskType
  let some l := scalar (getValue "vec_len" xs) | throw .vecLen
  if l ≤ 0 then throw .vecLen
  let some w := scalar (getValue "n_bits" xs) | throw .nBits
  if w ≤ 0 ∨ 4096 < w then throw .nBits
  let some b := scalar (getValue "bin_pt" xs) | throw .binPt
  if b < 0 ∨ w < b then throw .binPt
  return ⟨l,w,b⟩

theorem validation_contract (mask : String) (xs : Args) :
    validate mask xs =
      if mask = "simple_bram_vacc" then
        match scalar (getValue "vec_len" xs) with
        | none => .error .vecLen
        | some l => if 1 ≤ l then
            match scalar (getValue "n_bits" xs) with
            | none => .error .nBits
            | some w => if 1 ≤ w ∧ w ≤ 4096 then
                match scalar (getValue "bin_pt" xs) with
                | none => .error .binPt
                | some b => if 0 ≤ b ∧ b ≤ w then .ok ⟨l,w,b⟩ else .error .binPt
              else .error .nBits
          else .error .vecLen
      else .error .maskType := by
  unfold validate
  by_cases hm : mask = "simple_bram_vacc"
  · simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte]
    cases scalar (getValue "vec_len" xs) with
    | none => rfl
    | some l =>
      by_cases hl : 1 ≤ l
      · simp only [hl, show ¬ l ≤ 0 by omega, ↓reduceIte]
        cases scalar (getValue "n_bits" xs) with
        | none => rfl
        | some w =>
          by_cases hw : 1 ≤ w ∧ w ≤ 4096
          · simp only [hw, show ¬ (w ≤ 0 ∨ 4096 < w) by omega, ↓reduceIte]
            cases scalar (getValue "bin_pt" xs) with
            | none => rfl
            | some b =>
              by_cases hb : 0 ≤ b ∧ b ≤ w
              · simp only [hb, show ¬ (b < 0 ∨ w < b) by omega, ↓reduceIte]; rfl
              · simp only [hb, show b < 0 ∨ w < b by omega, ↓reduceIte]; rfl
          · simp only [hw, show w ≤ 0 ∨ 4096 < w by omega, ↓reduceIte]; rfl
      · simp only [hl, show l ≤ 0 by omega, ↓reduceIte]; rfl
  · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte]; rfl

def typePair (a : Value) : Value × Value :=
  if [Value.text "Signed", .text "Signed (2's comp)", .text "Signed  (2's comp)"].contains a
  then (.text "Signed (2's comp)", .text "Signed  (2's comp)") else (a,a)

theorem popup_contract (a : Value) :
    typePair a = if a = .text "Signed" ∨ a = .text "Signed (2's comp)" ∨
      a = .text "Signed  (2's comp)" then (.text "Signed (2's comp)", .text "Signed  (2's comp)")
      else (a,a) := by
  simp [typePair]

structure Bindings where
  length : Bool
  width : Bool
  point : Bool
  deriving DecidableEq

def bindings (ws : Args) (d : Dimensions) : Bindings :=
  ⟨numericEqual (getValue "vec_len" ws) d.length, numericEqual (getValue "n_bits" ws) d.width,
    numericEqual (getValue "bin_pt" ws) d.point⟩

theorem bindings_contract (ws : Args) (d : Dimensions) :
    ((bindings ws d).length = true ↔ scalar (getValue "vec_len" ws) = some d.length) ∧
    ((bindings ws d).width = true ↔ scalar (getValue "n_bits" ws) = some d.width) ∧
    ((bindings ws d).point = true ↔ scalar (getValue "bin_pt" ws) = some d.point) := by
  simp [bindings, numericEqual]

def stateKey (xs : Args) (p : Bindings) : Args :=
  [("block_version", doubleValue 3), ("vacc_expr_version", doubleValue 4),
   ("vacc_variant", .text "simple_bram_vacc"), ("vec_len", getValue "vec_len" xs),
   ("n_bits", getValue "n_bits" xs), ("bin_pt", getValue "bin_pt" xs),
   ("arith_type", getValue "arith_type" xs), ("vec_len_mask_bound", .logical p.length),
   ("n_bits_mask_bound", .logical p.width), ("bin_pt_mask_bound", .logical p.point)] ++ extras xs

theorem state_key_contract (xs : Args) (p : Bindings) :
    stateKey xs p = [("block_version", .number .double 3), ("vacc_expr_version", .number .double 4),
      ("vacc_variant", .text "simple_bram_vacc"), ("vec_len", getValue "vec_len" xs),
      ("n_bits", getValue "n_bits" xs), ("bin_pt", getValue "bin_pt" xs),
      ("arith_type", getValue "arith_type" xs), ("vec_len_mask_bound", .logical p.length),
      ("n_bits_mask_bound", .logical p.width), ("bin_pt_mask_bound", .logical p.point)] ++
      xs.filter (fun e => !["vec_len", "n_bits", "bin_pt", "arith_type"].contains e.1) := rfl

/-- A non-row cell, absent snapshot, or unreadable data cannot match.
Equality of typed scalar normal forms implements class, size and isequaln
on this paired row domain, including identical NaN entries. -/
structure Cache where
  version : Value
  hash : Option Nat
  row : Option Args

/-- MATLAB isequal against an integer scalar, as used by same_state.
Text represents a MATLAB char row. Exactly one UTF-16 code unit is scalar.
A supplementary Unicode character occupies two units. -/
def matlabIsequalInt (v : Value) (n : Int) : Bool :=
  match v with
  | .text s =>
    match s.toList with
    | [ch] => decide (ch.toNat < 65536 ∧ (ch.toNat : Int) = n)
    | _ => false
  | _ => numericEqual v n

theorem matlab_isequal_int_contract (v : Value) (n : Int) :
    matlabIsequalInt v n = true ↔ scalar v = some n ∨
      ∃ ch, v = .text (String.singleton ch) ∧ ch.toNat ≤ 65535 ∧ (ch.toNat : Int) = n := by
  cases v with
  | text s =>
    simp only [matlabIsequalInt, scalar, reduceCtorEq, false_or, Value.text.injEq,
      ← String.toList_inj, String.toList_singleton]
    cases s.toList with
    | nil => simp
    | cons c cs =>
      cases cs with
      | nil => simp [Nat.lt_succ_iff]
      | cons => simp
  | _ => simp [matlabIsequalInt, numericEqual]

theorem version_three_iff (v : Value) :
    matlabIsequalInt v 3 = true ↔
      scalar v = some 3 ∨ v = .text (String.singleton (Char.ofNat 3)) := by
  rw [matlab_isequal_int_contract]
  apply or_congr_right
  constructor
  · rintro ⟨ch, rfl, _, h⟩
    have hc : ch.toNat = 3 := by omega
    rw [← hc, Char.ofNat_toNat]
  · intro h
    exact ⟨Char.ofNat 3, h, by decide, by decide⟩

def sameState (old : Cache) (key : Args) (hashcell : Args → Nat) : Bool :=
  matlabIsequalInt old.version 3 && decide (old.hash = some (hashcell key)) &&
    decide (old.row = some key)

theorem cache_contract (old : Cache) (key : Args) (hashcell : Args → Nat) :
    sameState old key hashcell = true ↔
    (scalar old.version = some 3 ∨ old.version = .text (String.singleton (Char.ofNat 3))) ∧
    old.hash = some (hashcell key) ∧ old.row = some key := by
  simp [sameState, version_three_iff, and_assoc]

/-- Only code unit 3 qualifies. In particular, the digit '3' has code 51. -/
theorem char_version_contract (s : String) (key : Args) (hashcell : Args → Nat) :
    (sameState ⟨.text s, some (hashcell key), some key⟩ key hashcell = true ↔
      s = String.singleton (Char.ofNat 3)) ∧
    sameState ⟨.text (String.singleton (Char.ofNat 3)), some (hashcell key), some key⟩ key hashcell = true ∧
    sameState ⟨.text (String.singleton (Char.ofNat 4)), some (hashcell key), some key⟩ key hashcell = false ∧
    sameState ⟨.text "3", some (hashcell key), some key⟩ key hashcell = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cache_contract, scalar]
  all_goals simp only [sameState, decide_true, Bool.and_true]; decide

theorem class_only_miss (a b : NumericClass) (hne : a ≠ b) (n : Int)
    (p : Bindings) (w pt mode : Value) (hashcell : Args → Nat) (version : Value) :
    let old := stateKey (callback (.number a n) mode w pt) p
    let new := stateKey (callback (.number b n) mode w pt) p
    sameState ⟨version, some (hashcell new), some old⟩ new hashcell = false := by
  simp [sameState, stateKey, callback, getValue, hne]

/-- Result of eval_param for a nonempty evaluated mask string. An edit
uses slResolve. A literal or non-edit returns the original nonempty text. -/
inductive Edit where
  | unchecked | nonEdit | unresolved | resolvedEmpty | resolvedNonempty

def isEmptyValue : Value → Bool
  | .text s => s == ""
  | .invalid _ shape _ => shape.contains 0
  | _ => false

theorem empty_shape_contract (v : Value) :
    isEmptyValue v = true ↔ v = .text "" ∨
      ∃ cls shape payload, v = .invalid cls shape payload ∧ 0 ∈ shape := by
  cases v <;> simp [isEmptyValue, and_assoc]

def checkEmpty (value : Value) (edit : Edit) : Option Failure :=
  if isEmptyValue value then
    match edit with
    | .unchecked | .resolvedEmpty => none
    | .unresolved => some .evaluation
    | _ => some .emptyParam
  else none

def checkEmpties (edit : String → Edit) : Args → Option Failure
  | [] => none
  | (k,v) :: tail => (checkEmpty v (edit k)).or (checkEmpties edit tail)

theorem empty_contract (edit : String → Edit) (k : String) (v : Value) (xs : Args) :
    checkEmpties edit [] = none ∧
    checkEmpties edit ((k,v)::xs) =
      if isEmptyValue v = false then checkEmpties edit xs else
        match edit k with
        | .unresolved => some .evaluation
        | .nonEdit | .resolvedNonempty => some .emptyParam
        | .unchecked | .resolvedEmpty => checkEmpties edit xs := by
  constructor
  · rfl
  · cases hv : isEmptyValue v <;> cases he : edit k <;> simp [checkEmpties, checkEmpty, hv, he]

/-- Last assignment wins in the saved parameter struct, even though lookup
on the initializer argument list is first-match. -/
def parameters (key : Args) (name : String) : Option Value :=
  key.foldl (fun old p => if p.1 = name then some p.2 else old) none

def savedCache (library : Bool) (key : Args) (hashcell : Args → Nat) : Cache :=
  if library then ⟨.nan, none, none⟩ else ⟨doubleValue 3, some (hashcell key), some key⟩

theorem save_contract (key : Args) (hashcell : Args → Nat) (k name : String) (v : Value) :
    savedCache false key hashcell = ⟨.number .double 3, some (hashcell key), some key⟩ ∧
    savedCache true key hashcell = ⟨.nan, none, none⟩ ∧
    sameState (savedCache false key hashcell) key hashcell = true ∧
    sameState (savedCache true key hashcell) key hashcell = false ∧
    parameters [] name = none ∧ parameters (key ++ [(k,v)]) name =
      if k = name then some v else parameters key name := by
  simp [savedCache, sameState, matlabIsequalInt, numericEqual, scalar, doubleValue, parameters]

end Casper.SimpleBramVacc
