import CasperLean.Blocks.CmultFamilyConfig

/-!
MATLAB value/equality semantics, `same_state`/`save_state` cache lifecycle,
`reuse_block` parameter preservation, exact `cmult_init` callback order,
short-circuit child error handling, `munge_block` deferral, block annotation,
and full generated netlist graph (nodes, parameters, and wires) for `cmult`
at `6989d899ee09873333fdad1b6c182869bcfa027f`.
-/

namespace Casper.CmultFamily

/-! ### 1. MATLAB 11 numeric/logical classes, UTF-16, `±∞`, complex NaN, and empty shapes -/

/-- The 11 MATLAB numeric and logical scalar/array classes. -/
inductive NumClass where
  | double
  | single
  | int8
  | uint8
  | int16
  | uint16
  | int32
  | uint32
  | int64
  | uint64
  | logical
  deriving DecidableEq, Repr

def allNumClasses : List NumClass :=
  [.double, .single, .int8, .uint8, .int16, .uint16,
   .int32, .uint32, .int64, .uint64, .logical]

theorem allNumClasses_count : allNumClasses.length = 11 ∧ allNumClasses.Nodup := by decide

/-- Top-level MATLAB class tags returned by `class(x)`. -/
inductive ClassTag where
  | num (c : NumClass)
  | char
  | string
  | cell
  deriving DecidableEq, Repr

/-- Exact real scalar atom covering rationals (`num / (denMinus1 + 1)`), `+∞`, `-∞`, and `NaN`. -/
inductive RealAtom where
  | finite (num : Int) (denMinus1 : Nat)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

def RealAtom.ofInt (n : Int) : RealAtom := .finite n 0

/-- MATLAB `isequal` on real atoms: `NaN` is never equal to anything; `+∞ ≠ -∞`. -/
def realAtomEq : RealAtom → RealAtom → Bool
  | .finite a b, .finite c d => decide (a * (d + 1 : Int) = c * (b + 1 : Int))
  | .posInf, .posInf => true
  | .negInf, .negInf => true
  | _, _ => false

/-- MATLAB `isequaln` on real atoms: `NaN` equals `NaN`; `+∞ ≠ -∞`. -/
def realAtomEqn : RealAtom → RealAtom → Bool
  | .nan, .nan => true
  | x, y => realAtomEq x y

/-- Complex scalar atom `(re, im)`; real values have `im = .finite 0 0`. -/
structure ComplexAtom where
  re : RealAtom
  im : RealAtom
  deriving DecidableEq, Repr

def ComplexAtom.ofInt (n : Int) : ComplexAtom := ⟨.ofInt n, .ofInt 0⟩

def complexEq (a b : ComplexAtom) : Bool :=
  realAtomEq a.re b.re && realAtomEq a.im b.im

def complexEqn (a b : ComplexAtom) : Bool :=
  realAtomEqn a.re b.re && realAtomEqn a.im b.im

/-- MATLAB `char` arrays store UTF-16 code units. Supplementary Unicode scalars
encode as surrogate pairs. -/
def utf16Units (c : Char) : List Nat :=
  if c.toNat < 65536 then [c.toNat]
  else [0xd800 + (c.toNat - 65536) / 1024, 0xdc00 + (c.toNat - 65536) % 1024]

def stringUtf16 (s : String) : List Nat :=
  s.toList.flatMap utf16Units

def readUtf16 : List Nat → Nat
  | [u] => u
  | [hi, lo] => 65536 + (hi - 0xd800) * 1024 + (lo - 0xdc00)
  | _ => 0

theorem utf16_boundaries :
    utf16Units (Char.ofNat 65535) = [65535] ∧
    utf16Units (Char.ofNat 65536) = [55296, 56320] ∧
    utf16Units (Char.ofNat 1114111) = [56319, 57343] := by decide

theorem utf16_roundtrip (c : Char) : readUtf16 (utf16Units c) = c.toNat := by
  unfold utf16Units
  split
  · rfl
  · change 65536 + (55296 + (c.toNat - 65536) / 1024 - 55296) * 1024 +
      (56320 + (c.toNat - 65536) % 1024 - 56320) = c.toNat
    omega

/-- Evaluated MATLAB values with explicit class, 2D shape (distinguishing all empty
shapes `0×0`, `0×1`, `1×0`, `0×2`, ...), UTF-16 char units, string scalars, and
recursive cell arrays. -/
inductive MatlabValue where
  | numeric (cls : NumClass) (rows cols : Nat) (elems : List ComplexAtom)
  | charVec (rows cols : Nat) (units : List Nat)
  | strScalar (s : String)
  | cell (rows cols : Nat) (items : List MatlabValue)
  deriving Repr

def MatlabValue.ofInt (n : Int) (cls : NumClass := .double) : MatlabValue :=
  .numeric cls 1 1 [ComplexAtom.ofInt n]

def MatlabValue.ofBool (b : Bool) : MatlabValue :=
  .numeric .logical 1 1 [ComplexAtom.ofInt (if b then 1 else 0)]

def MatlabValue.ofChar (s : String) : MatlabValue :=
  let units := stringUtf16 s
  .charVec (if units.isEmpty then 0 else 1) units.length units

def MatlabValue.classTag : MatlabValue → ClassTag
  | .numeric c _ _ _ => .num c
  | .charVec _ _ _ => .char
  | .strScalar _ => .string
  | .cell _ _ _ => .cell

def MatlabValue.shape : MatlabValue → Nat × Nat
  | .numeric _ r c _ => (r, c)
  | .charVec r c _ => (r, c)
  | .strScalar _ => (1, 1)
  | .cell r c _ => (r, c)

def MatlabValue.isNumericOrLogical : MatlabValue → Bool
  | .numeric _ _ _ _ => true
  | _ => false

/-- Cross-class numeric/logical/char payload view used by MATLAB `isequal` and `isequaln`. -/
def numericView : MatlabValue → Option (Nat × Nat × List ComplexAtom)
  | .numeric _ r c xs => some (r, c, xs)
  | .charVec r c us => some (r, c, us.map (fun (u : Nat) => ComplexAtom.ofInt (Int.ofNat u)))
  | _ => none

def listAll2 (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => p x y && listAll2 p xs ys
  | _, _ => false

mutual
  /-- MATLAB `isequal` (`treatNanEqual = false`) and `isequaln` (`treatNanEqual = true`). -/
  def matlabEqualAux (treatNanEqual : Bool) : MatlabValue → MatlabValue → Bool
    | .strScalar a, .strScalar b => a == b
    | .cell r1 c1 xs, .cell r2 c2 ys =>
        r1 == r2 && c1 == c2 && matlabEqualList treatNanEqual xs ys
    | a, b =>
        match numericView a, numericView b with
        | some (r1, c1, xs), some (r2, c2, ys) =>
            let cmp := if treatNanEqual then complexEqn else complexEq
            r1 == r2 && c1 == c2 && listAll2 cmp xs ys
        | _, _ => false

  def matlabEqualList (treatNanEqual : Bool) : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | x :: xs, y :: ys =>
        matlabEqualAux treatNanEqual x y && matlabEqualList treatNanEqual xs ys
    | _, _ => false
end

def matlabIsequal (a b : MatlabValue) : Bool := matlabEqualAux false a b
def matlabIsequaln (a b : MatlabValue) : Bool := matlabEqualAux true a b

mutual
  /-- Exact `same_values` helper from `same_state.m:100-116`: requires identical
  MATLAB class and shape recursively inside cells, and `isequaln` at leaves. -/
  def sameValues : MatlabValue → MatlabValue → Bool
    | .cell r1 c1 xs, .cell r2 c2 ys =>
        r1 == r2 && c1 == c2 && sameValuesList xs ys
    | a, b =>
        a.classTag == b.classTag && a.shape == b.shape && matlabIsequaln a b

  def sameValuesList : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | x :: xs, y :: ys => sameValues x y && sameValuesList xs ys
    | _, _ => false
end

theorem isequal_vs_isequaln_edge_cases :
    -- ±∞
    matlabIsequal (.numeric .double 1 1 [⟨.posInf, .ofInt 0⟩])
                  (.numeric .single 1 1 [⟨.posInf, .ofInt 0⟩]) = true ∧
    matlabIsequal (.numeric .double 1 1 [⟨.posInf, .ofInt 0⟩])
                  (.numeric .double 1 1 [⟨.negInf, .ofInt 0⟩]) = false ∧
    matlabIsequaln (.numeric .double 1 1 [⟨.negInf, .ofInt 0⟩])
                   (.numeric .single 1 1 [⟨.negInf, .ofInt 0⟩]) = true ∧
    -- real NaN and imaginary NaN
    matlabIsequal (.numeric .double 1 1 [⟨.nan, .ofInt 0⟩])
                  (.numeric .double 1 1 [⟨.nan, .ofInt 0⟩]) = false ∧
    matlabIsequaln (.numeric .double 1 1 [⟨.nan, .ofInt 0⟩])
                   (.numeric .double 1 1 [⟨.nan, .ofInt 0⟩]) = true ∧
    matlabIsequal (.numeric .double 1 1 [⟨.ofInt 0, .nan⟩]) (MatlabValue.ofInt 0) = false ∧
    matlabIsequaln (.numeric .double 1 1 [⟨.ofInt 0, .nan⟩]) (MatlabValue.ofInt 0) = false ∧
    matlabIsequal (.numeric .double 1 1 [⟨.ofInt 1, .nan⟩])
                  (.numeric .double 1 1 [⟨.ofInt 1, .nan⟩]) = false ∧
    matlabIsequaln (.numeric .double 1 1 [⟨.ofInt 1, .nan⟩])
                   (.numeric .double 1 1 [⟨.ofInt 1, .nan⟩]) = true ∧
    matlabIsequaln (.numeric .double 1 1 [⟨.ofInt 1, .nan⟩])
                   (.numeric .double 1 1 [⟨.ofInt 2, .nan⟩]) = false ∧
    matlabIsequaln (.numeric .double 1 1 [⟨.nan, .ofInt 0⟩])
                   (.numeric .double 1 1 [⟨.ofInt 0, .nan⟩]) = false ∧
    -- UTF-16 char vs numeric
    matlabIsequal (MatlabValue.ofChar "A") (MatlabValue.ofInt 65) = true ∧
    matlabIsequal (MatlabValue.ofChar (String.singleton (Char.ofNat 65536)))
                  (.numeric .double 1 2 [ComplexAtom.ofInt 55296, ComplexAtom.ofInt 56320]) = true ∧
    matlabIsequal (.strScalar "A") (MatlabValue.ofChar "A") = false ∧
    -- empty shapes
    matlabIsequaln (.numeric .double 0 0 []) (.numeric .double 0 1 []) = false ∧
    matlabIsequaln (.numeric .double 0 1 []) (.numeric .double 1 0 []) = false ∧
    matlabIsequaln (MatlabValue.ofChar "") (.numeric .double 0 0 []) = true := by decide

/-- `same_values` separates every pair of distinct classes among the 11 numeric/logical
classes, even when their scalar values and shapes match. -/
theorem sameValues_separates_all_11_classes (c1 c2 : NumClass) (n : Int) (hne : c1 ≠ c2) :
    sameValues (MatlabValue.ofInt n c1) (MatlabValue.ofInt n c2) = false := by
  simp [sameValues, MatlabValue.ofInt, MatlabValue.classTag, hne]

/-- `same_values` separates `char` from numeric/logical classes and preserves distinct empty shapes,
while treating equal-class `NaN` and `1 + NaN*i` as cache hits. -/
theorem sameValues_key_properties :
    sameValues (MatlabValue.ofChar "A") (MatlabValue.ofInt 65) = false ∧
    sameValues (MatlabValue.ofChar "") (.numeric .double 0 0 []) = false ∧
    sameValues (.numeric .double 0 0 []) (.numeric .double 0 1 []) = false ∧
    sameValues (.numeric .double 0 1 []) (.numeric .double 1 0 []) = false ∧
    sameValues (.numeric .double 1 1 [⟨.nan, .ofInt 0⟩])
               (.numeric .double 1 1 [⟨.nan, .ofInt 0⟩]) = true ∧
    sameValues (.numeric .double 1 1 [⟨.ofInt 1, .nan⟩])
               (.numeric .double 1 1 [⟨.ofInt 1, .nan⟩]) = true ∧
    sameValues (.numeric .double 1 1 [⟨.ofInt 1, .nan⟩])
               (.numeric .double 1 1 [⟨.ofInt 2, .nan⟩]) = false ∧
    sameValues (.cell 1 1 [MatlabValue.ofInt 1 .double])
               (.cell 1 1 [MatlabValue.ofInt 1 .single]) = false := by decide

/-! ### 2. Scalar-cell `strcmp`, checkbox/radio normalization, `mask_integer`, and `get_var` -/

/-- Text-only match for MATLAB `char` vector or `string` scalar (case-sensitive UTF-16). -/
def isTextMatch (v : MatlabValue) (target : String) : Bool :=
  match v with
  | .charVec r c us =>
      let tu := stringUtf16 target
      r == (if tu.isEmpty then 0 else 1) && c == tu.length && us == tu
  | .strScalar s => s == target
  | _ => false

/-- MATLAB `strcmp(v, target)` for a scalar char target: accepts matching `char` vector,
matching `string` scalar, or a 1×1 scalar cell containing a matching `char`/`string`
(one level only; nested `{{'on'}}` returns `false`). -/
def matlabStrcmp (v : MatlabValue) (target : String) : Bool :=
  match v with
  | .cell 1 1 [inner] => isTextMatch inner target
  | other => isTextMatch other target

/-- MATLAB `any(strcmp(v, {t1, t2}))` used for `munge_action` in `cmult_init.m:169`. -/
def matlabAnyStrcmp2 (v : MatlabValue) (t1 t2 : String) : Bool :=
  match v with
  | .cell 1 2 [e1, e2] => isTextMatch e1 t1 || isTextMatch e2 t2
  | other => matlabStrcmp other t1 || matlabStrcmp other t2

theorem scalar_cell_strcmp_contract :
    matlabStrcmp (MatlabValue.ofChar "on") "on" = true ∧
    matlabStrcmp (.strScalar "on") "on" = true ∧
    matlabStrcmp (.cell 1 1 [MatlabValue.ofChar "on"]) "on" = true ∧
    matlabStrcmp (.cell 1 1 [.strScalar "on"]) "on" = true ∧
    matlabStrcmp (.cell 1 1 [.cell 1 1 [MatlabValue.ofChar "on"]]) "on" = false ∧
    matlabStrcmp (MatlabValue.ofChar "ON") "on" = false ∧
    matlabStrcmp (.cell 1 2 [MatlabValue.ofChar "on", MatlabValue.ofChar "off"]) "on" = false ∧
    matlabAnyStrcmp2 (MatlabValue.ofChar "dumbdown") "dumbdown" "unmask" = true ∧
    matlabAnyStrcmp2 (.cell 1 1 [MatlabValue.ofChar "unmask"]) "dumbdown" "unmask" = true ∧
    matlabAnyStrcmp2 (.cell 1 2 [MatlabValue.ofChar "dumbdown", MatlabValue.ofChar "other"])
                     "dumbdown" "unmask" = true ∧
    matlabAnyStrcmp2 (.cell 1 1 [.cell 1 1 [MatlabValue.ofChar "dumbdown"]])
                     "dumbdown" "unmask" = false := by decide

/-- `cmult_init.m:92-95`: checkbox normalization. -/
def evalFlag (v : MatlabValue) : Bool :=
  matlabStrcmp v "on" || matlabStrcmp v "1" ||
  matlabIsequal v (MatlabValue.ofInt 1) || matlabIsequal v (MatlabValue.ofBool true)

/-- `cmult_init.m:100`: `float_type` custom selection. -/
def evalCustomFloat (v : MatlabValue) : Bool :=
  matlabIsequal v (MatlabValue.ofInt 2) || matlabStrcmp v "custom"

/-- `cmult_init.m:119-120`: template zero-width test guarded by `isnumeric || islogical`. -/
def evalEmptyWidth (v : MatlabValue) : Bool :=
  v.isNumericOrLogical && matlabIsequal v (MatlabValue.ofInt 0)

/-- `casper_library/private/mask_integer.m`: accepts real finite scalar integer in any of
the 11 numeric/logical classes, converts to double (represented as `Int`), and checks
`'positive'` (`> 0`) or `'nonnegative'` (`≥ 0`) and optional `'<=', bound`. -/
def maskInteger (v : MatlabValue) (positive : Bool) (upper : Option Int := none) : Option Int :=
  match v with
  | .numeric _ 1 1 [⟨.finite num denMinus1, .finite 0 _⟩] =>
      let den : Int := (denMinus1 + 1 : Nat)
      if num % den = 0 then
        let val := num / den
        let loOk := if positive then decide (0 < val) else decide (0 ≤ val)
        let hiOk := match upper with | none => true | some u => decide (val ≤ u)
        if loOk && hiOk then some val else none
      else none
  | _ => none

theorem normalization_and_maskInteger_contract :
    evalFlag (MatlabValue.ofChar "on") = true ∧
    evalFlag (.cell 1 1 [MatlabValue.ofChar "1"]) = true ∧
    evalFlag (MatlabValue.ofInt 1 .uint8) = true ∧
    evalFlag (MatlabValue.ofBool true) = true ∧
    evalFlag (MatlabValue.ofChar "off") = false ∧
    evalFlag (MatlabValue.ofChar "0") = false ∧
    (allNumClasses.all fun c => evalEmptyWidth (MatlabValue.ofInt 0 c)) = true ∧
    evalEmptyWidth (MatlabValue.ofChar "0") = false ∧
    evalEmptyWidth (.charVec 1 1 [0]) = false ∧
    evalEmptyWidth (.numeric .double 1 1 [⟨.ofInt 0, .nan⟩]) = false ∧
    evalEmptyWidth (.numeric .double 0 0 []) = false ∧
    (allNumClasses.all fun c => maskInteger (MatlabValue.ofInt 1 c) true = some 1) = true ∧
    maskInteger (MatlabValue.ofBool false) false = some 0 ∧
    maskInteger (MatlabValue.ofBool false) true = none ∧
    maskInteger (MatlabValue.ofChar "18") true = none ∧
    maskInteger (.cell 1 1 [MatlabValue.ofInt 18]) true = none ∧
    maskInteger (.numeric .double 1 1 [⟨.ofInt 18, .ofInt 1⟩]) true = none ∧
    maskInteger (.numeric .double 1 1 [⟨.ofInt 18, .nan⟩]) true = none ∧
    maskInteger (.numeric .double 1 1 [⟨.posInf, .ofInt 0⟩]) true = none ∧
    maskInteger (.numeric .double 1 1 [⟨.nan, .ofInt 0⟩]) true = none ∧
    maskInteger (.numeric .double 1 1 [⟨.finite 3 1, .ofInt 0⟩]) true = none ∧
    maskInteger (MatlabValue.ofInt 19) false (some 18) = none ∧
    maskInteger (MatlabValue.ofInt 18) false (some 18) = some 18 := by decide

/-- `certificates/sources/cmult/get_var.m`: names-only lookup (first matching key wins),
falling back to the `'defaults'` pair if present, else `NaN`. -/
def getVarDirect (name : String) : List (String × MatlabValue) → Option MatlabValue
  | [] => none
  | (k, v) :: rest => if k == name then some v else getVarDirect name rest

def getVar (name : String) (defaults : List (String × MatlabValue))
    (args : List (String × MatlabValue)) : MatlabValue :=
  match getVarDirect name args with
  | some v => v
  | none =>
      match getVarDirect name defaults with
      | some v => v
      | none => .numeric .double 1 1 [⟨.nan, .ofInt 0⟩]

theorem getVar_first_key_wins (k : String) (v1 v2 : MatlabValue)
    (defs rest : List (String × MatlabValue)) :
    getVar k defs ((k, v1) :: (k, v2) :: rest) = v1 := by
  simp [getVar, getVarDirect]

/-- Exact 24-entry `defaults` table from `cmult_init.m:50-75`. -/
def cmultDefaults : List (String × MatlabValue) :=
  [("n_bits_a", .ofInt 18), ("bin_pt_a", .ofInt 17),
   ("n_bits_b", .ofInt 18), ("bin_pt_b", .ofInt 17),
   ("n_bits_ab", .ofInt 37), ("bin_pt_ab", .ofInt 14),
   ("quantization", .ofChar "Truncate"), ("overflow", .ofChar "Wrap"),
   ("floating_point", .ofChar "0"), ("float_type", .ofChar "single"),
   ("exp_width", .ofInt 8), ("frac_width", .ofInt 24),
   ("mult_latency", .ofInt 3), ("add_latency", .ofInt 1),
   ("conv_latency", .ofInt 1), ("in_latency", .ofInt 0),
   ("pipeline_cmult_en", .ofChar "off"), ("pipeline_latency", .ofInt 2),
   ("conjugated", .ofChar "off"), ("async", .ofChar "off"),
   ("pipelined_enable", .ofChar "on"),
   ("multiplier_implementation", .ofChar "behavioral HDL"),
   ("reg_retiming", .ofChar "on"), ("draw_version", .ofInt 4)]

theorem cmultDefaults_count : cmultDefaults.length = 24 := by decide

/-! ### 3. `reuse_block` preserved omitted parameters -/

/-- One Simulink block instance inside the `cmult` subsystem. -/
structure BlockNode where
  name : String
  refblk : String
  params : List (String × String)
  deriving DecidableEq, Repr

/-- Update parameter `k := v` in place or append if absent; omitted keys stay intact. -/
def setParamKey (k v : String) : List (String × String) → List (String × String)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: setParamKey k v rest

def applyParams (base : List (String × String)) (passed : List (String × String)) :
    List (String × String) :=
  passed.foldl (fun acc kv => setParamKey kv.1 kv.2 acc) base

/-- `certificates/sources/cmult/reuse_block.m`: on same-type reuse (or forced reuse),
only explicitly passed parameters are updated and every omitted parameter on the
existing block is preserved; on fresh add or type mismatch, `add_block` initializes
from `libDefaults` and applies `passed`. -/
def reuseBlock (existing : Option BlockNode) (name refblk : String)
    (passed libDefaults : List (String × String)) (forceReuse : Bool := false) : BlockNode :=
  match existing with
  | some blk =>
      if blk.refblk == refblk || forceReuse then
        { blk with params := applyParams blk.params passed }
      else
        { name := name, refblk := refblk, params := applyParams libDefaults passed }
  | none =>
      { name := name, refblk := refblk, params := applyParams libDefaults passed }

theorem setParamKey_other (k v q : String) (ps : List (String × String)) (hne : q ≠ k) :
    (setParamKey k v ps).lookup q = ps.lookup q := by
  induction ps with
  | nil =>
      have hqb : (q == k) = false := beq_false_of_ne hne
      simp [setParamKey, List.lookup, hqb]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases h1 : k' = k
      · subst h1
        have hqb : (q == k') = false := beq_false_of_ne hne
        simp [setParamKey, List.lookup, hqb]
      · have hkb : (k' == k) = false := beq_false_of_ne h1
        by_cases h2 : q = k'
        · subst h2
          simp [setParamKey, hkb, List.lookup]
        · have hqb : (q == k') = false := beq_false_of_ne h2
          simp [setParamKey, hkb, List.lookup, hqb, ih]

theorem setParamKey_self (k v : String) (ps : List (String × String)) :
    (setParamKey k v ps).lookup k = some v := by
  induction ps with
  | nil => simp [setParamKey]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      by_cases h1 : k' = k
      · subst h1
        simp [setParamKey]
      · have hkb : (k' == k) = false := beq_false_of_ne h1
        have hbk : (k == k') = false := beq_false_of_ne (Ne.symm h1)
        simp [setParamKey, hkb, List.lookup, hbk, ih]

theorem applyParams_preserves_omitted (base passed : List (String × String)) (q : String)
    (hmiss : ∀ kv ∈ passed, kv.1 ≠ q) :
    (applyParams base passed).lookup q = base.lookup q := by
  induction passed generalizing base with
  | nil => rfl
  | cons hd tl ih =>
      simp only [applyParams, List.foldl_cons] at *
      have hhd : q ≠ hd.1 := Ne.symm (hmiss hd (by simp))
      have htl : ∀ kv ∈ tl, kv.1 ≠ q := fun kv hkv => hmiss kv (by simp [hkv])
      rw [ih (setParamKey hd.1 hd.2 base) htl, setParamKey_other hd.1 hd.2 q base hhd]

theorem reuseBlock_preserves_omitted (blk : BlockNode) (name refblk q : String)
    (passed libDefaults : List (String × String)) (forceReuse : Bool)
    (hsame : blk.refblk = refblk ∨ forceReuse = true)
    (hmiss : ∀ kv ∈ passed, kv.1 ≠ q) :
    (reuseBlock (some blk) name refblk passed libDefaults forceReuse).params.lookup q =
      blk.params.lookup q := by
  have hc : (blk.refblk == refblk || forceReuse) = true := by
    rcases hsame with h | h <;> simp [h]
  simp only [reuseBlock, hc, ite_true]
  exact applyParams_preserves_omitted blk.params passed q hmiss

theorem reuseBlock_replaces_mismatched_type (blk : BlockNode) (name refblk : String)
    (passed libDefaults : List (String × String)) (hdiff : blk.refblk ≠ refblk) :
    reuseBlock (some blk) name refblk passed libDefaults false =
      { name := name, refblk := refblk, params := applyParams libDefaults passed } := by
  simp [reuseBlock, beq_iff_eq, hdiff]

/-! ### 4. Full generated netlist graph: topology, routing, parameters, and annotation -/

structure Wire where
  srcBlock : String
  srcPort : Nat
  dstBlock : String
  dstPort : Nat
  deriving DecidableEq, Repr

structure GeneratedGraph where
  nodes : List BlockNode
  wires : List Wire
  annotation : String
  deriving DecidableEq, Repr

def quantToken : Quant → String
  | .truncate => "Truncate"
  | .roundAway => "Round  (unbiased: +/- Inf)"
  | .roundEven => "Round  (unbiased: Even Values)"

def overflowToken : Overflow → String
  | .wrap => "Wrap"
  | .saturate => "Saturate"
  | .flagError => "Flag as error"

def mat2strRep4 (n : Int) : String :=
  let s := toString n
  s!"[{s} {s} {s} {s}]"

/-- Exact `AttributesFormatString` from `cmult_init.m:601-612` (and `""` on empty template). -/
def formatAnnotation (p : Params) : String :=
  if sourceFront p == .empty then ""
  else
    let latencyUnit := if p.commonCE then " enabled clocks" else ""
    if p.floatingPoint then
      let ew := if p.floatType = 2 then p.expWidth else 8
      let fw := if p.floatType = 2 then p.fracWidth else 24
      let w := ew + fw
      s!"{w}-bit float ({ew} exponent, {fw} fraction)\nLatency={p.dataClockDelay}{latencyUnit}"
    else
      s!"{p.nBitsA}_{p.binPtA} * {p.nBitsB}_{p.binPtB} ==> {p.nBitsAb}_{p.binPtAb}\n" ++
      s!"{quantToken p.quantization}, {overflowToken p.overflow}\n" ++
      s!"Latency={p.dataClockDelay}{latencyUnit}"

/-- Complete literal node and wire graph generated by `cmult_init.m:180-612`. -/
def expectedGraph (p : Params) : GeneratedGraph :=
  if sourceFront p == .empty then
    { nodes := [], wires := [], annotation := "" }
  else
    let arithEn := if p.commonCE then "on" else "off"
    let useBeh := if p.multiplierImplementation == "behavioral HDL" then "on" else "off"
    let useEmb := if p.multiplierImplementation == "embedded multiplier core" then "on" else "off"
    let prodValidLat := p.inputDelay + p.mulDelay + p.extraDelay
    let fw := if p.floatType = 2 then p.fracWidth else 24
    let sumWidth := p.nBitsA + p.nBitsB + 1
    let sumBinPt := p.binPtA + p.binPtB
    let prodSrc0 := if p.extraDelay > 0 then "pipeline0" else "rere"
    let prodSrc1 := if p.extraDelay > 0 then "pipeline1" else "imim"
    let prodSrc2 := if p.extraDelay > 0 then "pipeline2" else "imre"
    let prodSrc3 := if p.extraDelay > 0 then "pipeline3" else "reim"
    let validAfterProd : String :=
      if p.hasDvalid && prodValidLat > 0 then "valid_products" else "en_bool"
    let validAfterSum : String :=
      if p.hasDvalid && p.addDelay > 0 then "valid_sum" else validAfterProd
    let validFinal : String :=
      if p.hasDvalid && !p.floatingPoint && p.convertDelay > 0 then "den" else validAfterSum
    let hasFlagGuard := p.hasDvalid && !p.floatingPoint && p.overflow == .flagError
    let convReSrc := if hasFlagGuard then "valid_mux1" else "addsub_re"
    let convImSrc := if hasFlagGuard then "valid_mux2" else "addsub_im"
    let pipeNode (name : String) : BlockNode :=
      if p.commonCE then
        ⟨name, "xbsIndex_r4/Delay",
         [("ShowName", "off"), ("reg_retiming", "off"),
          ("en", "on"), ("latency", toString p.extraDelay)]⟩
      else
        ⟨name, "casper_library_delays/pipeline",
         [("ShowName", "off"), ("csp_latency", toString p.extraDelay)]⟩
    let nodes : List BlockNode :=
      [⟨"a", "built-in/Inport", [("Port", "1")]⟩,
       ⟨"b", "built-in/Inport", [("Port", "2")]⟩] ++
      (if p.async then
        [⟨"en", "built-in/Inport", [("Port", "3")]⟩,
         ⟨"en_bool", "xbsIndex_r4/Slice",
          [("boolean_output", "on"), ("nbits", "1"),
           ("mode", "Lower Bit Location + Width"), ("base0", "LSB of Input"), ("bit0", "0")]⟩]
       else []) ++
      [⟨"a_replicate", "casper_library_bus/bus_replicate",
        [("replication", "2"), ("csp_latency", toString p.inputDelay), ("misc", "off")]⟩,
       ⟨"b_replicate", "casper_library_bus/bus_replicate",
        [("replication", "2"), ("csp_latency", toString p.inputDelay), ("misc", "off")]⟩,
       ⟨"a_expand", "casper_library_flow_control/bus_expand",
        [("mode", "divisions of equal size"), ("outputNum", "4"),
         ("outputWidth", mat2strRep4 p.effectiveWidthA),
         ("outputBinaryPt", mat2strRep4 p.pointA),
         ("outputArithmeticType", "[1 1 1 1]")]⟩,
       ⟨"b_expand", "casper_library_flow_control/bus_expand",
        [("mode", "divisions of equal size"), ("outputNum", "4"),
         ("outputWidth", mat2strRep4 p.effectiveWidthB),
         ("outputBinaryPt", mat2strRep4 p.pointB),
         ("outputArithmeticType", "[1 1 1 1]")]⟩] ++
      (if p.floatingPoint then
        let reintp (name : String) : BlockNode :=
          ⟨name, "xbsIndex_r4/Reinterpret",
           [("force_arith_type", "on"), ("arith_type", "Floating-point"),
            ("force_bin_pt", "on"), ("bin_pt", toString fw)]⟩
        [reintp "reintp_aexp1", reintp "reintp_bexp1",
         reintp "reintp_aexp2", reintp "reintp_bexp2",
         reintp "reintp_aexp3", reintp "reintp_bexp3",
         reintp "reintp_aexp4", reintp "reintp_bexp4"]
       else []) ++
      (["rere", "imim", "imre", "reim"].map fun m =>
        ⟨m, "xbsIndex_r4/Mult",
         [("use_behavioral_HDL", useBeh), ("use_embedded", useEmb),
          ("en", arithEn), ("latency", toString p.mulDelay), ("precision", "Full")]⟩) ++
      (if p.extraDelay > 0 then
        [pipeNode "pipeline0", pipeNode "pipeline1", pipeNode "pipeline2", pipeNode "pipeline3"]
       else []) ++
      [⟨"addsub_re", "xbsIndex_r4/AddSub",
        [("en", arithEn), ("use_behavioral_HDL", "on"), ("pipelined", "on"),
         ("latency", toString p.addDelay), ("use_rpm", "on"), ("precision", "Full"),
         ("mode", if p.conjugated then "Addition" else "Subtraction")]⟩,
       ⟨"addsub_im", "xbsIndex_r4/AddSub",
        [("en", arithEn), ("use_behavioral_HDL", "on"), ("pipelined", "on"),
         ("latency", toString p.addDelay), ("use_rpm", "on"), ("precision", "Full"),
         ("mode", if p.conjugated then "Subtraction" else "Addition")]⟩] ++
      (if p.hasDvalid && prodValidLat > 0 then
        [⟨"valid_products", "xbsIndex_r4/Delay",
          [("en", "off"), ("latency", toString prodValidLat), ("reg_retiming", "on")]⟩]
       else []) ++
      (if p.hasDvalid && p.addDelay > 0 then
        [⟨"valid_sum", "xbsIndex_r4/Delay",
          [("en", "off"), ("latency", toString p.addDelay), ("reg_retiming", "on")]⟩]
       else []) ++
      (if p.floatingPoint then
        [⟨"reintp_a", "xbsIndex_r4/Reinterpret",
          [("force_arith_type", "on"), ("arith_type", "Unsigned"),
           ("force_bin_pt", "on"), ("bin_pt", "0")]⟩,
         ⟨"reintp_b", "xbsIndex_r4/Reinterpret",
          [("force_arith_type", "on"), ("arith_type", "Unsigned"),
           ("force_bin_pt", "on"), ("bin_pt", "0")]⟩]
       else
        (if hasFlagGuard then
          [⟨"invalid_sum", "xbsIndex_r4/Constant",
            [("arith_type", "Signed (2's comp)"), ("const", "0"),
             ("n_bits", toString sumWidth), ("bin_pt", toString sumBinPt)]⟩,
           ⟨"valid_mux1", "xbsIndex_r4/Mux",
            [("inputs", "2"), ("en", "off"), ("latency", "0"), ("precision", "Full")]⟩,
           ⟨"valid_mux2", "xbsIndex_r4/Mux",
            [("inputs", "2"), ("en", "off"), ("latency", "0"), ("precision", "Full")]⟩]
         else []) ++
        [⟨"convert_re", "xbsIndex_r4/Convert",
          [("en", arithEn), ("n_bits", toString p.nBitsAb), ("bin_pt", toString p.binPtAb),
           ("quantization", quantToken p.quantization), ("overflow", overflowToken p.overflow),
           ("pipeline", "on"), ("latency", toString p.convertDelay)]⟩,
         ⟨"convert_im", "xbsIndex_r4/Convert",
          [("en", arithEn), ("n_bits", toString p.nBitsAb), ("bin_pt", toString p.binPtAb),
           ("quantization", quantToken p.quantization), ("overflow", overflowToken p.overflow),
           ("pipeline", "on"), ("latency", toString p.convertDelay)]⟩] ++
        (if p.hasDvalid && p.convertDelay > 0 then
          [⟨"den", "xbsIndex_r4/Delay",
            [("en", "off"), ("latency", toString p.convertDelay), ("reg_retiming", "on")]⟩]
         else [])) ++
      [⟨"ri_to_c", "casper_library_misc/ri_to_c", [("LinkStatus", "inactive")]⟩,
       ⟨"ab", "built-in/Outport", [("Port", "1")]⟩] ++
      (if p.hasDvalid then [⟨"dvalid", "built-in/Outport", [("Port", "2")]⟩] else [])
    let wires : List Wire :=
      (if p.async then [⟨"en", 1, "en_bool", 1⟩] else []) ++
      [⟨"a", 1, "a_replicate", 1⟩, ⟨"b", 1, "b_replicate", 1⟩,
       ⟨"a_replicate", 1, "a_expand", 1⟩, ⟨"b_replicate", 1, "b_expand", 1⟩] ++
      (if p.floatingPoint then
        [⟨"a_expand", 1, "reintp_aexp1", 1⟩, ⟨"b_expand", 1, "reintp_bexp1", 1⟩,
         ⟨"reintp_aexp1", 1, "rere", 1⟩, ⟨"reintp_bexp1", 1, "rere", 2⟩,
         ⟨"a_expand", 2, "reintp_aexp2", 1⟩, ⟨"b_expand", 2, "reintp_bexp2", 1⟩,
         ⟨"reintp_aexp2", 1, "imim", 1⟩, ⟨"reintp_bexp2", 1, "imim", 2⟩,
         ⟨"a_expand", 3, "reintp_aexp3", 1⟩, ⟨"b_expand", 3, "reintp_bexp3", 1⟩,
         ⟨"a_expand", 4, "reintp_aexp4", 1⟩, ⟨"b_expand", 4, "reintp_bexp4", 1⟩,
         ⟨"reintp_aexp4", 1, "imre", 1⟩, ⟨"reintp_bexp3", 1, "imre", 2⟩,
         ⟨"reintp_aexp3", 1, "reim", 1⟩, ⟨"reintp_bexp4", 1, "reim", 2⟩]
       else
        [⟨"a_expand", 1, "rere", 1⟩, ⟨"b_expand", 1, "rere", 2⟩,
         ⟨"a_expand", 2, "imim", 1⟩, ⟨"b_expand", 2, "imim", 2⟩,
         ⟨"a_expand", 4, "imre", 1⟩, ⟨"b_expand", 3, "imre", 2⟩,
         ⟨"a_expand", 3, "reim", 1⟩, ⟨"b_expand", 4, "reim", 2⟩]) ++
      (if p.commonCE then
        [⟨"en_bool", 1, "rere", 3⟩, ⟨"en_bool", 1, "imim", 3⟩,
         ⟨"en_bool", 1, "imre", 3⟩, ⟨"en_bool", 1, "reim", 3⟩]
       else []) ++
      (if p.extraDelay > 0 then
        (if p.commonCE then
          [⟨"en_bool", 1, "pipeline0", 2⟩, ⟨"en_bool", 1, "pipeline1", 2⟩,
           ⟨"en_bool", 1, "pipeline2", 2⟩, ⟨"en_bool", 1, "pipeline3", 2⟩]
         else []) ++
        [⟨"rere", 1, "pipeline0", 1⟩, ⟨"imim", 1, "pipeline1", 1⟩,
         ⟨"imre", 1, "pipeline2", 1⟩, ⟨"reim", 1, "pipeline3", 1⟩]
       else []) ++
      [⟨prodSrc0, 1, "addsub_re", 1⟩, ⟨prodSrc1, 1, "addsub_re", 2⟩,
       ⟨prodSrc2, 1, "addsub_im", 1⟩, ⟨prodSrc3, 1, "addsub_im", 2⟩] ++
      (if p.commonCE then
        [⟨"en_bool", 1, "addsub_re", 3⟩, ⟨"en_bool", 1, "addsub_im", 3⟩]
       else []) ++
      (if p.hasDvalid && prodValidLat > 0 then [⟨"en_bool", 1, "valid_products", 1⟩] else []) ++
      (if p.hasDvalid && p.addDelay > 0 then [⟨validAfterProd, 1, "valid_sum", 1⟩] else []) ++
      (if p.floatingPoint then
        [⟨"addsub_re", 1, "reintp_a", 1⟩, ⟨"addsub_im", 1, "reintp_b", 1⟩,
         ⟨"reintp_a", 1, "ri_to_c", 1⟩, ⟨"reintp_b", 1, "ri_to_c", 2⟩]
       else
        (if hasFlagGuard then
          [⟨validAfterSum, 1, "valid_mux1", 1⟩, ⟨"invalid_sum", 1, "valid_mux1", 2⟩,
           ⟨"addsub_re", 1, "valid_mux1", 3⟩,
           ⟨validAfterSum, 1, "valid_mux2", 1⟩, ⟨"invalid_sum", 1, "valid_mux2", 2⟩,
           ⟨"addsub_im", 1, "valid_mux2", 3⟩]
         else []) ++
        [⟨convReSrc, 1, "convert_re", 1⟩, ⟨convImSrc, 1, "convert_im", 1⟩] ++
        (if p.commonCE then
          [⟨"en_bool", 1, "convert_re", 2⟩, ⟨"en_bool", 1, "convert_im", 2⟩]
         else []) ++
        (if p.hasDvalid && p.convertDelay > 0 then [⟨validAfterSum, 1, "den", 1⟩] else []) ++
        [⟨"convert_re", 1, "ri_to_c", 1⟩, ⟨"convert_im", 1, "ri_to_c", 2⟩]) ++
      [⟨"ri_to_c", 1, "ab", 1⟩] ++
      (if p.hasDvalid then [⟨validFinal, 1, "dvalid", 1⟩] else [])
    { nodes := nodes, wires := wires, annotation := formatAnnotation p }

def GeneratedGraph.nodeNames (g : GeneratedGraph) : List String :=
  g.nodes.map BlockNode.name

def GeneratedGraph.findNode (g : GeneratedGraph) (name : String) : Option BlockNode :=
  g.nodes.find? (fun n => n.name == name)

/-- Exact list of node names generated by `expectedGraph p` (independent of parameter formatting). -/
def expectedNodeNames (p : Params) : List String :=
  if sourceFront p == .empty then []
  else
    let prodValidLat := p.inputDelay + p.mulDelay + p.extraDelay
    let hasFlagGuard := p.hasDvalid && !p.floatingPoint && p.overflow == .flagError
    ["a", "b"] ++
    (if p.async then ["en", "en_bool"] else []) ++
    ["a_replicate", "b_replicate", "a_expand", "b_expand"] ++
    (if p.floatingPoint then
      ["reintp_aexp1", "reintp_bexp1", "reintp_aexp2", "reintp_bexp2",
       "reintp_aexp3", "reintp_bexp3", "reintp_aexp4", "reintp_bexp4"]
     else []) ++
    ["rere", "imim", "imre", "reim"] ++
    (if p.extraDelay > 0 then ["pipeline0", "pipeline1", "pipeline2", "pipeline3"] else []) ++
    ["addsub_re", "addsub_im"] ++
    (if p.hasDvalid && prodValidLat > 0 then ["valid_products"] else []) ++
    (if p.hasDvalid && p.addDelay > 0 then ["valid_sum"] else []) ++
    (if p.floatingPoint then ["reintp_a", "reintp_b"]
     else
      (if hasFlagGuard then ["invalid_sum", "valid_mux1", "valid_mux2"] else []) ++
      ["convert_re", "convert_im"] ++
      (if p.hasDvalid && p.convertDelay > 0 then ["den"] else [])) ++
    ["ri_to_c", "ab"] ++
    (if p.hasDvalid then ["dvalid"] else [])

private theorem map_ite_eq {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a b : List α) :
    List.map f (if c then a else b) = if c then List.map f a else List.map f b := by
  split <;> rfl

theorem expectedGraph_nodeNames_eq (p : Params) :
    (expectedGraph p).nodeNames = expectedNodeNames p := by
  unfold expectedGraph GeneratedGraph.nodeNames expectedNodeNames
  split
  · rfl
  · cases p.commonCE <;> simp [map_ite_eq]

/-- Every wire's source and destination blocks exist in `expectedGraph p` (direct
compilation-failure topology contract: emptying nodes/wires or dropping any block fails). -/
theorem graph_wires_well_formed (p : Params) :
    ∀ w ∈ (expectedGraph p).wires,
      w.srcBlock ∈ (expectedGraph p).nodeNames ∧ w.dstBlock ∈ (expectedGraph p).nodeNames := by
  rw [expectedGraph_nodeNames_eq]
  unfold expectedGraph expectedNodeNames
  split
  · intro w hw; cases hw
  · intro w hw
    dsimp only at hw ⊢
    simp only [List.mem_append] at hw ⊢
    rcases hw with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
    · split at h1 <;> simp_all
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl <;> simp
    · split at h3
      · rename_i hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hf]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · split at h4
      · rename_i hc
        have ha : p.async = true := by simp [Params.commonCE] at hc; exact hc.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl <;> simp [ha]
      · cases h4
    · split at h5
      · rename_i hx
        simp only [List.mem_append] at h5
        rcases h5 with h5a | h5b
        · split at h5a
          · rename_i hc
            have ha : p.async = true := by simp [Params.commonCE] at hc; exact hc.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h5a
            rcases h5a with rfl | rfl | rfl | rfl <;> simp [ha, hx]
          · cases h5a
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5b
          rcases h5b with rfl | rfl | rfl | rfl <;> simp [hx]
      · cases h5
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
      rcases h6 with rfl | rfl | rfl | rfl <;>
        (by_cases hx : p.extraDelay > 0 <;> simp [hx])
    · split at h7
      · rename_i hc
        have ha : p.async = true := by simp [Params.commonCE] at hc; exact hc.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h7
        rcases h7 with rfl | rfl <;> simp [ha]
      · cases h7
    · split at h8
      · rename_i hpv
        have ha : p.async = true := by simp [Params.hasDvalid] at hpv; exact hpv.1.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h8
        subst h8; simp [ha, hpv]
      · cases h8
    · split at h9
      · rename_i hadd
        have ⟨hv, haddPos⟩ : p.hasDvalid = true ∧ p.addDelay > 0 := by simpa using hadd
        have ha : p.async = true := by simp [Params.hasDvalid] at hv; exact hv.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h9
        subst h9
        by_cases hpv : p.inputDelay + p.mulDelay + p.extraDelay > 0 <;>
          simp [ha, hv, haddPos, hpv]
      · cases h9
    · split at h10
      · rename_i hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h10
        rcases h10 with rfl | rfl | rfl | rfl <;> simp [hf]
      · rename_i hf
        simp only [List.mem_append] at h10
        rcases h10 with (((h10a | h10b) | h10c) | h10d) | h10e
        · split at h10a
          · rename_i hfg
            have ⟨⟨hv, hfl⟩, hov⟩ : (p.hasDvalid = true ∧ p.floatingPoint = false) ∧ p.overflow = .flagError := by
              simpa using hfg
            have ha : p.async = true := by simp [Params.hasDvalid] at hv; exact hv.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h10a
            rcases h10a with rfl | rfl | rfl | rfl | rfl | rfl
            · by_cases hadd : p.addDelay > 0 <;>
                by_cases hpv : p.inputDelay + p.mulDelay + p.extraDelay > 0 <;>
                simp [ha, hv, hfl, hov, hadd, hpv]
            · simp [hv, hfl, hov]
            · simp [hv, hfl, hov]
            · by_cases hadd : p.addDelay > 0 <;>
                by_cases hpv : p.inputDelay + p.mulDelay + p.extraDelay > 0 <;>
                simp [ha, hv, hfl, hov, hadd, hpv]
            · simp [hv, hfl, hov]
            · simp [hv, hfl, hov]
          · cases h10a
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10b
          rcases h10b with rfl | rfl <;>
            (cases hv : p.hasDvalid <;> cases hov : p.overflow <;> simp_all)
        · split at h10c
          · rename_i hc
            have ha : p.async = true := by simp [Params.commonCE] at hc; exact hc.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h10c
            rcases h10c with rfl | rfl <;> simp [ha, hf]
          · cases h10c
        · split at h10d
          · rename_i hdv
            have ⟨hv, hconvPos⟩ : p.hasDvalid = true ∧ p.convertDelay > 0 := by simpa using hdv
            have ha : p.async = true := by simp [Params.hasDvalid] at hv; exact hv.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h10d
            subst h10d
            by_cases hadd : p.addDelay > 0 <;>
              by_cases hpv : p.inputDelay + p.mulDelay + p.extraDelay > 0 <;>
              simp [ha, hv, hf, hconvPos, hadd, hpv]
          · cases h10d
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10e
          rcases h10e with rfl | rfl <;> simp [hf]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
      subst h11; simp
    · split at h12
      · rename_i hv
        have ha : p.async = true := by simp [Params.hasDvalid] at hv; exact hv.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
        subst h12
        cases hf : p.floatingPoint <;>
          by_cases hconv : p.convertDelay > 0 <;>
          by_cases hadd : p.addDelay > 0 <;>
          by_cases hpv : p.inputDelay + p.mulDelay + p.extraDelay > 0 <;>
          simp [ha, hv, hconv, hadd, hpv]
      · cases h12

/-- Fixed CASPER-259 graph contract: EVERY `xbsIndex_r4/Delay` node in `expectedGraph p`
uses the vendor parameter `"latency"` and NEVER `"csp_latency"`. -/
theorem graph_delay_param_spelling (p : Params) :
    ∀ n ∈ (expectedGraph p).nodes, n.refblk = "xbsIndex_r4/Delay" →
      (n.params.lookup "latency").isSome = true ∧ n.params.lookup "csp_latency" = none := by
  unfold expectedGraph
  split
  · intro n hn; cases hn
  · intro n hn href
    dsimp only at hn
    simp only [List.mem_append] at hn
    rcases hn with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> simp at href
    · split at h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> simp at href
      · cases h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl | rfl <;> simp at href
    · split at h4
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at href
      · cases h4
    · simp only [List.mem_map] at h5
      rcases h5 with ⟨_, _, rfl⟩; simp at href
    · split at h6
      · cases hc : p.commonCE <;>
        · simp only [hc, ite_true, ite_false, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
            or_false] at h6
          rcases h6 with rfl | rfl | rfl | rfl <;> simp [List.lookup] at href ⊢
      · cases h6
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h7
      rcases h7 with rfl | rfl <;> simp at href
    · split at h8
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h8
        subst h8; simp [List.lookup]
      · cases h8
    · split at h9
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h9
        subst h9; simp [List.lookup]
      · cases h9
    · split at h10
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10
        rcases h10 with rfl | rfl <;> simp at href
      · simp only [List.mem_append] at h10
        rcases h10 with (h10a | h10b) | h10c
        · split at h10a
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10a
            rcases h10a with rfl | rfl | rfl <;> simp at href
          · cases h10a
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10b
          rcases h10b with rfl | rfl <;> simp at href
        · split at h10c
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10c
            subst h10c; simp [List.lookup]
          · cases h10c
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
      rcases h11 with rfl | rfl <;> simp at href
    · split at h12
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
        subst h12; simp at href
      · cases h12

/-- Fixed CASPER-095 graph contract: every `Mult`, `AddSub`, and `Convert` node receives
`en = "on"` iff `p.commonCE = true` (and `en = "off"` in both sync and `pipelined_valid` modes). -/
theorem graph_arithmetic_en_contract (p : Params) :
    ∀ n ∈ (expectedGraph p).nodes,
      n.refblk ∈ ["xbsIndex_r4/Mult", "xbsIndex_r4/AddSub", "xbsIndex_r4/Convert"] →
      n.params.lookup "en" = some (if p.commonCE then "on" else "off") := by
  unfold expectedGraph
  split
  · intro n hn; cases hn
  · intro n hn href
    dsimp only at hn
    simp only [List.mem_append] at hn
    rcases hn with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> simp at href
    · split at h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> simp at href
      · cases h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl | rfl <;> simp at href
    · split at h4
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at href
      · cases h4
    · simp only [List.mem_map] at h5
      rcases h5 with ⟨_, _, rfl⟩; simp [List.lookup]
    · split at h6
      · cases hc : p.commonCE <;>
        · simp only [hc, ite_true, ite_false, Bool.false_eq_true, List.mem_cons, List.not_mem_nil,
            or_false] at h6
          rcases h6 with rfl | rfl | rfl | rfl <;> simp at href
      · cases h6
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h7
      rcases h7 with rfl | rfl <;> simp [List.lookup]
    · split at h8
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h8
        subst h8; simp at href
      · cases h8
    · split at h9
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h9
        subst h9; simp at href
      · cases h9
    · split at h10
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10
        rcases h10 with rfl | rfl <;> simp at href
      · simp only [List.mem_append] at h10
        rcases h10 with (h10a | h10b) | h10c
        · split at h10a
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10a
            rcases h10a with rfl | rfl | rfl <;> simp at href
          · cases h10a
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10b
          rcases h10b with rfl | rfl <;> simp [List.lookup]
        · split at h10c
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10c
            subst h10c; simp at href
          · cases h10c
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
      rcases h11 with rfl | rfl <;> simp at href
    · split at h12
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
        subst h12; simp at href
      · cases h12

/-- Fixed CASPER-093 graph contract: embedded product pipelines (`pipeline0..3`) use
enabled `xbsIndex_r4/Delay` (`en = on`, `latency = extraDelay`, wired from `en_bool/1`)
under `common_ce`, and `casper_library_delays/pipeline` (`csp_latency = extraDelay`) otherwise. -/
theorem graph_embedded_pipeline_contract (p : Params) (hne : sourceFront p ≠ .empty)
    (hx : p.extraDelay > 0) :
    (p.commonCE = true →
      ⟨"pipeline0", "xbsIndex_r4/Delay",
        [("ShowName", "off"), ("reg_retiming", "off"), ("en", "on"),
         ("latency", toString p.extraDelay)]⟩ ∈ (expectedGraph p).nodes ∧
      ⟨"en_bool", 1, "pipeline0", 2⟩ ∈ (expectedGraph p).wires ∧
      ⟨"rere", 1, "pipeline0", 1⟩ ∈ (expectedGraph p).wires ∧
      ⟨"pipeline0", 1, "addsub_re", 1⟩ ∈ (expectedGraph p).wires) ∧
    (p.commonCE = false →
      ⟨"pipeline0", "casper_library_delays/pipeline",
        [("ShowName", "off"), ("csp_latency", toString p.extraDelay)]⟩ ∈ (expectedGraph p).nodes ∧
      ⟨"rere", 1, "pipeline0", 1⟩ ∈ (expectedGraph p).wires ∧
      ⟨"pipeline0", 1, "addsub_re", 1⟩ ∈ (expectedGraph p).wires) := by
  have hne' : (sourceFront p == .empty) = false := by simp [hne]
  constructor
  · intro hc
    simp [expectedGraph, hne', hx, hc]
  · intro hc
    simp [expectedGraph, hne', hx, hc]

/-- Fixed CASPER-095 invalid-sum overflow guard routing contract: `invalid_sum`,
`valid_mux1`, and `valid_mux2` are instantiated and spliced into `convert_re`/`convert_im`
exactly when `pipelined_valid && !floatingPoint && overflow = .flagError`. -/
theorem graph_flag_error_mux_contract (p : Params) (hne : sourceFront p ≠ .empty) :
    ("invalid_sum" ∈ (expectedGraph p).nodeNames ↔
      p.hasDvalid = true ∧ p.floatingPoint = false ∧ p.overflow = .flagError) ∧
    (p.hasDvalid = true → p.floatingPoint = false → p.overflow = .flagError →
      ⟨"invalid_sum", 1, "valid_mux1", 2⟩ ∈ (expectedGraph p).wires ∧
      ⟨"addsub_re", 1, "valid_mux1", 3⟩ ∈ (expectedGraph p).wires ∧
      ⟨"valid_mux1", 1, "convert_re", 1⟩ ∈ (expectedGraph p).wires ∧
      ⟨"invalid_sum", 1, "valid_mux2", 2⟩ ∈ (expectedGraph p).wires ∧
      ⟨"addsub_im", 1, "valid_mux2", 3⟩ ∈ (expectedGraph p).wires ∧
      ⟨"valid_mux2", 1, "convert_im", 1⟩ ∈ (expectedGraph p).wires) := by
  have hne' : (sourceFront p == .empty) = false := by simp [hne]
  constructor
  · constructor
    · intro hmem
      unfold expectedGraph GeneratedGraph.nodeNames at hmem
      simp only [hne', Bool.false_eq_true, ite_false, List.map_append, List.mem_append] at hmem
      rcases hmem with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
      · simp at h1
      · split at h2 <;> simp at h2
      · simp at h3
      · split at h4 <;> simp at h4
      · simp at h5
      · split at h6
        · cases hc : p.commonCE <;> simp [hc] at h6
        · simp at h6
      · simp at h7
      · split at h8 <;> simp at h8
      · split at h9 <;> simp at h9
      · split at h10
        · simp at h10
        · simp only [List.map_append, List.mem_append] at h10
          rcases h10 with (h10a | h10b) | h10c
          · split at h10a
            · rename_i hfg
              simp_all
            · simp at h10a
          · simp at h10b
          · split at h10c <;> simp at h10c
      · simp at h11
      · split at h12 <;> simp at h12
    · rintro ⟨hv, hf, ho⟩
      simp [expectedGraph, GeneratedGraph.nodeNames, hne', hv, hf, ho]
  · intro hv hf ho
    simp [expectedGraph, hne', hv, hf, ho]

/-- Fixed CASPER-094 / CASPER-093 / CASPER-259 valid-chain routing contract:
in `pipelined_valid` mode, `dvalid` exists and is driven by the exact end of the
`en_bool -> valid_products -> valid_sum -> den` chain, whose total delay is `p.dataClockDelay`. -/
theorem graph_valid_chain_contract (p : Params) (hne : sourceFront p ≠ .empty)
    (ha : p.async = true) (hp : p.pipelinedEnable = true) :
    let pv := p.inputDelay + p.mulDelay + p.extraDelay
    "dvalid" ∈ (expectedGraph p).nodeNames ∧
    (0 < pv →
      ⟨"valid_products", "xbsIndex_r4/Delay",
        [("en", "off"), ("latency", toString pv), ("reg_retiming", "on")]⟩ ∈ (expectedGraph p).nodes ∧
      ⟨"en_bool", 1, "valid_products", 1⟩ ∈ (expectedGraph p).wires) ∧
    (0 < p.addDelay →
      ⟨"valid_sum", "xbsIndex_r4/Delay",
        [("en", "off"), ("latency", toString p.addDelay), ("reg_retiming", "on")]⟩ ∈ (expectedGraph p).nodes) ∧
    (p.floatingPoint = false → 0 < p.convertDelay →
      ⟨"den", "xbsIndex_r4/Delay",
        [("en", "off"), ("latency", toString p.convertDelay), ("reg_retiming", "on")]⟩ ∈ (expectedGraph p).nodes ∧
      ⟨"den", 1, "dvalid", 1⟩ ∈ (expectedGraph p).wires) ∧
    (p.floatingPoint = true → "den" ∉ (expectedGraph p).nodeNames) ∧
    pv + p.addDelay + p.convertDelay = p.dataClockDelay := by
  have hne' : (sourceFront p == .empty) = false := by simp [hne]
  have hv : p.hasDvalid = true := by simp [Params.hasDvalid, ha, hp]
  have hc : p.commonCE = false := by simp [Params.commonCE, ha, hp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [expectedGraph, GeneratedGraph.nodeNames, hne', hv]
  · intro hpv
    simp [expectedGraph, hne', hv, hpv]
  · intro hadd
    simp [expectedGraph, hne', hv, hadd]
  · intro hf hconv
    simp [expectedGraph, hne', hv, hf, hconv]
  · intro hf hmem
    unfold expectedGraph GeneratedGraph.nodeNames at hmem
    simp only [hne', Bool.false_eq_true, ite_false, hv, hc, hf, ha, ite_true, List.map_append,
      List.mem_append] at hmem
    rcases hmem with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12
    · simp at h1
    · simp at h2
    · simp at h3
    · simp at h4
    · simp at h5
    · split at h6 <;> simp at h6
    · simp at h7
    · split at h8 <;> simp at h8
    · split at h9 <;> simp at h9
    · simp at h10
    · simp at h11
    · simp at h12
  · simp [Params.dataClockDelay]

/-- Fixed CASPER-394 / output packing graph contract: `addsub_re` and `addsub_im` modes,
`ri_to_c` `LinkStatus = "inactive"`, and `ri_to_c/1 -> ab/1`. -/
theorem graph_conjugation_and_output_contract (p : Params) (hne : sourceFront p ≠ .empty) :
    ⟨"ri_to_c", "casper_library_misc/ri_to_c", [("LinkStatus", "inactive")]⟩ ∈ (expectedGraph p).nodes ∧
    ⟨"ri_to_c", 1, "ab", 1⟩ ∈ (expectedGraph p).wires ∧
    (∃ n ∈ (expectedGraph p).nodes, n.name = "addsub_re" ∧
      n.params.lookup "mode" = some (if p.conjugated then "Addition" else "Subtraction")) ∧
    (∃ n ∈ (expectedGraph p).nodes, n.name = "addsub_im" ∧
      n.params.lookup "mode" = some (if p.conjugated then "Subtraction" else "Addition")) := by
  have hne' : (sourceFront p == .empty) = false := by simp [hne]
  refine ⟨by simp [expectedGraph, hne'], by simp [expectedGraph, hne'], ?_, ?_⟩
  · refine ⟨⟨"addsub_re", "xbsIndex_r4/AddSub",
      [("en", if p.commonCE then "on" else "off"), ("use_behavioral_HDL", "on"),
       ("pipelined", "on"), ("latency", toString p.addDelay), ("use_rpm", "on"),
       ("precision", "Full"), ("mode", if p.conjugated then "Addition" else "Subtraction")]⟩,
      by simp [expectedGraph, hne'], rfl, by simp [List.lookup]⟩
  · refine ⟨⟨"addsub_im", "xbsIndex_r4/AddSub",
      [("en", if p.commonCE then "on" else "off"), ("use_behavioral_HDL", "on"),
       ("pipelined", "on"), ("latency", toString p.addDelay), ("use_rpm", "on"),
       ("precision", "Full"), ("mode", if p.conjugated then "Subtraction" else "Addition")]⟩,
      by simp [expectedGraph, hne'], rfl, by simp [List.lookup]⟩

/-- Fixed CASPER-392 annotation contract: empty templates clear `AttributesFormatString`,
nonempty fixed/floating blocks report `Latency={p.dataClockDelay}` with `" enabled clocks"`
iff `p.commonCE = true`. -/
theorem empty_template_clears_annotation (p : Params) (he : sourceFront p = .empty) :
    formatAnnotation p = "" := by
  simp [formatAnnotation, he]

theorem annotation_contract (p : Params) (hne : sourceFront p ≠ .empty) :
    let latencyUnit := if p.commonCE then " enabled clocks" else ""
    (p.floatingPoint = true →
      let ew := if p.floatType = 2 then p.expWidth else 8
      let fw := if p.floatType = 2 then p.fracWidth else 24
      formatAnnotation p =
        s!"{ew + fw}-bit float ({ew} exponent, {fw} fraction)\nLatency={p.dataClockDelay}{latencyUnit}") ∧
    (p.floatingPoint = false →
      formatAnnotation p =
        s!"{p.nBitsA}_{p.binPtA} * {p.nBitsB}_{p.binPtB} ==> {p.nBitsAb}_{p.binPtAb}\n" ++
        s!"{quantToken p.quantization}, {overflowToken p.overflow}\n" ++
        s!"Latency={p.dataClockDelay}{latencyUnit}") := by
  have hne' : (sourceFront p == .empty) = false := by simp [hne]
  constructor
  · intro hf; simp [formatAnnotation, hne', hf]
  · intro hf; simp [formatAnnotation, hne', hf]

theorem annotation_witnesses :
    formatAnnotation maskDefaults = "" ∧
    formatAnnotation fallbackDefaults =
      "18_17 * 18_17 ==> 37_14\nTruncate, Wrap\nLatency=5" ∧
    formatAnnotation { fallbackDefaults with async := true, pipelinedEnable := false } =
      "18_17 * 18_17 ==> 37_14\nTruncate, Wrap\nLatency=5 enabled clocks" ∧
    formatAnnotation { fallbackDefaults with floatingPoint := true, async := true } =
      "32-bit float (8 exponent, 24 fraction)\nLatency=4" := by decide

/-! ### 5. Exact callback order, cache lifecycle, `munge_block` deferral, and child error short-circuit -/

/-- Cached `UserData` state written by `save_state.m` and checked by `same_state.m`. -/
structure CacheState where
  version : Option Nat
  stateHash : Option Nat
  snapshot : Option (List (String × MatlabValue))
  isLibrary : Bool

/-- Mutable subsystem drawing state before/after `cmult_init`. -/
structure DrawingState where
  nodes : List BlockNode
  wires : List Wire
  annotation : String
  linkDetached : Bool
  appliedMunge : Option MatlabValue
  cache : CacheState

/-- `same_state.m:90-116`: hits iff version is 3, `state` hash matches, and every
snapshot entry matches under `sameValues` (same class, same shape, `isequaln`). -/
def sameStateKey (args : List (String × MatlabValue)) : List (String × MatlabValue) :=
  ("defaults", .cell 1 (2 * cmultDefaults.length)
    (cmultDefaults.flatMap fun kv => [MatlabValue.ofChar kv.1, kv.2])) :: args

def sameStateHit (hashFn : List (String × MatlabValue) → Nat)
    (cache : CacheState) (args : List (String × MatlabValue)) : Bool :=
  let key := sameStateKey args
  match cache.version, cache.stateHash, cache.snapshot with
  | some 3, some h, some snap =>
      h == hashFn key &&
      listAll2 (fun a b => a.1 == b.1 && sameValues a.2 b.2) snap key
  | _, _, _ => false

def saveState (hashFn : List (String × MatlabValue) → Nat)
    (cache : CacheState) (args : List (String × MatlabValue)) : CacheState :=
  if cache.isLibrary then
    { cache with version := none, stateHash := none, snapshot := none }
  else
    let key := sameStateKey args
    { cache with version := some 3, stateHash := some (hashFn key), snapshot := some key }

def invalidateCache (cache : CacheState) : CacheState :=
  { cache with stateHash := none }

/-- `bus_expand_init.m:92-122`: `flintmax = 2^53`, so 4 equal slices require `4 * width ≤ 2^53`. -/
def busExpandWidthLimit : Int := 2 ^ 51

/-- Child failure point along `cmult_init.m`'s construction sequence. -/
inductive ChildError where
  | busExpandAOverflow
  | busExpandBOverflow
  | unknownImplAtRere
  | childException (blockName : String)
  deriving DecidableEq, Repr

def firstChildError (p : Params) (externalFail : Option String) : Option ChildError :=
  if p.effectiveWidthA > busExpandWidthLimit then some .busExpandAOverflow
  else if p.effectiveWidthB > busExpandWidthLimit then some .busExpandBOverflow
  else if !decide p.knownImplementation then some .unknownImplAtRere
  else externalFail.map .childException

inductive CallbackOutcome where
  | validationError (paramName : String) (state : DrawingState)
  | cacheHit (state : DrawingState)
  | childError (err : ChildError) (state : DrawingState)
  | drawnEmpty (state : DrawingState)
  | drawn (state : DrawingState)

/-- Exact `cmult_init.m` callback lifecycle:
1. Validate all active parameters (`sourceFront p`); on failure, preserve `state` untouched.
2. Check `same_state`; on hit, preserve `state` untouched.
3. Detach link (`munge_block(blk)`), invalidate `UserData.state`, clear lines.
4. Empty template: clean blocks, clear annotation, defer `munge_action`, `save_state`.
5. Nonempty construction: short-circuit immediately on any child error without updating
   annotation, applying `munge_action`, or calling `save_state` (leaving cache invalidated).
6. Success: install `expectedGraph p`, set `annotation`, apply deferred `munge_action`
   when `any(strcmp(munge_action, {'dumbdown', 'unmask'}))`, and call `save_state`. -/
def runCallback (hashFn : List (String × MatlabValue) → Nat)
    (state : DrawingState) (p : Params)
    (rawArgs : List (String × MatlabValue))
    (externalFail : Option String := none) : CallbackOutcome :=
  match sourceFront p with
  | .invalid name => .validationError name state
  | .empty =>
      if sameStateHit hashFn state.cache rawArgs then
        .cacheHit state
      else
        let mungeAction := getVar "munge" [] rawArgs
        let applyMunge := matlabAnyStrcmp2 mungeAction "dumbdown" "unmask"
        let cleared : DrawingState :=
          { state with
            nodes := [], wires := [], annotation := "", linkDetached := true,
            appliedMunge := if applyMunge then some mungeAction else state.appliedMunge,
            cache := saveState hashFn (invalidateCache state.cache) rawArgs }
        .drawnEmpty cleared
  | .construct =>
      if sameStateHit hashFn state.cache rawArgs then
        .cacheHit state
      else
        let mungeAction := getVar "munge" [] rawArgs
        let applyMunge := matlabAnyStrcmp2 mungeAction "dumbdown" "unmask"
        let started : DrawingState :=
          { state with
            wires := [], linkDetached := true,
            cache := invalidateCache state.cache }
        match firstChildError p externalFail with
        | some err => .childError err started
        | none =>
            let g := expectedGraph p
            let finished : DrawingState :=
              { nodes := g.nodes, wires := g.wires, annotation := g.annotation,
                linkDetached := true,
                appliedMunge := if applyMunge then some mungeAction else state.appliedMunge,
                cache := saveState hashFn started.cache rawArgs }
            .drawn finished

/-- Fixed CASPER-258 contract: any invalid parameter aborts BEFORE `same_state`,
`munge_block`, cache invalidation, or `delete_lines`, preserving the prior drawing byte-for-byte. -/
theorem callback_invalid_preserves_drawing (hashFn : List (String × MatlabValue) → Nat)
    (state : DrawingState) (p : Params) (rawArgs : List (String × MatlabValue))
    (externalFail : Option String) (name : String) (hinv : sourceFront p = .invalid name) :
    runCallback hashFn state p rawArgs externalFail = .validationError name state := by
  simp [runCallback, hinv]

/-- Cache hit after successful validation returns without modifying the drawing or cache. -/
theorem callback_hit_preserves_drawing (hashFn : List (String × MatlabValue) → Nat)
    (state : DrawingState) (p : Params) (rawArgs : List (String × MatlabValue))
    (externalFail : Option String)
    (hvalid : sourceFront p = .empty ∨ sourceFront p = .construct)
    (hhit : sameStateHit hashFn state.cache rawArgs = true) :
    runCallback hashFn state p rawArgs externalFail = .cacheHit state := by
  rcases hvalid with h | h <;> simp [runCallback, h, hhit]

/-- Short-circuit child error contract: a child error aborts immediately, leaves
`annotation` and `appliedMunge` untouched, invalidates `cache.stateHash = none`
so a subsequent identical call cannot falsely cache-hit, and does not save state. -/
theorem callback_child_error_short_circuits (hashFn : List (String × MatlabValue) → Nat)
    (state : DrawingState) (p : Params) (rawArgs : List (String × MatlabValue))
    (externalFail : Option String) (err : ChildError)
    (hcons : sourceFront p = .construct)
    (hmiss : sameStateHit hashFn state.cache rawArgs = false)
    (herr : firstChildError p externalFail = some err) :
    ∃ s', runCallback hashFn state p rawArgs externalFail = .childError err s' ∧
      s'.annotation = state.annotation ∧
      s'.appliedMunge = state.appliedMunge ∧
      s'.cache.stateHash = none ∧
      sameStateHit hashFn s'.cache rawArgs = false := by
  refine ⟨{ state with wires := [], linkDetached := true, cache := invalidateCache state.cache }, ?_,
    rfl, rfl, rfl, ?_⟩
  · simp [runCallback, hcons, hmiss, herr]
  · simp [sameStateHit, invalidateCache]

/-- Fixed CASPER-393 contract: `'munge'` with `'dumbdown'` or `'unmask'` (as char,
string scalar, or scalar cell) is deferred until redraw succeeds on both empty and
constructed drawings, and is never applied on validation error or child error. -/
theorem munge_deferred_until_success (hashFn : List (String × MatlabValue) → Nat)
    (state : DrawingState) (p : Params) (rawArgs : List (String × MatlabValue))
    (hcons : sourceFront p = .construct)
    (hmiss : sameStateHit hashFn state.cache rawArgs = false)
    (hok : firstChildError p none = none)
    (hmunge : matlabAnyStrcmp2 (getVar "munge" [] rawArgs) "dumbdown" "unmask" = true) :
    ∃ s', runCallback hashFn state p rawArgs none = .drawn s' ∧
      s'.appliedMunge = some (getVar "munge" [] rawArgs) ∧
      s'.linkDetached = true ∧
      s'.annotation = formatAnnotation p := by
  refine ⟨{ nodes := (expectedGraph p).nodes, wires := (expectedGraph p).wires,
            annotation := (expectedGraph p).annotation, linkDetached := true,
            appliedMunge := some (getVar "munge" [] rawArgs),
            cache := saveState hashFn (invalidateCache state.cache) rawArgs }, ?_, rfl, rfl, ?_⟩
  · simp [runCallback, hcons, hmiss, hok, hmunge]
  · simp [expectedGraph, hcons]

theorem munge_not_applied_on_other_value (hashFn : List (String × MatlabValue) → Nat)
    (state : DrawingState) (p : Params) (rawArgs : List (String × MatlabValue))
    (hcons : sourceFront p = .construct)
    (hmiss : sameStateHit hashFn state.cache rawArgs = false)
    (hok : firstChildError p none = none)
    (hno : matlabAnyStrcmp2 (getVar "munge" [] rawArgs) "dumbdown" "unmask" = false) :
    ∃ s', runCallback hashFn state p rawArgs none = .drawn s' ∧
      s'.appliedMunge = state.appliedMunge ∧
      s'.linkDetached = true := by
  refine ⟨{ nodes := (expectedGraph p).nodes, wires := (expectedGraph p).wires,
            annotation := (expectedGraph p).annotation, linkDetached := true,
            appliedMunge := state.appliedMunge,
            cache := saveState hashFn (invalidateCache state.cache) rawArgs }, ?_, rfl, rfl⟩
  simp [runCallback, hcons, hmiss, hok, hno]

/-- Library blocks never populate a cache hit; non-library blocks hit only on exact
`sameValues` snapshot match (and miss on hash collision or class/shape drift). -/
theorem cache_library_never_hits (hashFn : List (String × MatlabValue) → Nat)
    (cache : CacheState) (a b : List (String × MatlabValue)) (hlib : cache.isLibrary = true) :
    sameStateHit hashFn (saveState hashFn cache a) b = false := by
  simp [saveState, hlib, sameStateHit]

theorem cache_invalidated_never_hits (hashFn : List (String × MatlabValue) → Nat)
    (cache : CacheState) (a : List (String × MatlabValue)) :
    sameStateHit hashFn (invalidateCache cache) a = false := by
  simp [invalidateCache, sameStateHit]

theorem cache_class_drift_misses (hashFn : List (String × MatlabValue) → Nat)
    (cache : CacheState) (k : String) (c1 c2 : NumClass) (n : Int) (hne : c1 ≠ c2) :
    sameStateHit hashFn (saveState hashFn cache [(k, MatlabValue.ofInt n c1)])
      [(k, MatlabValue.ofInt n c2)] = false := by
  cases hlib : cache.isLibrary
  · simp [saveState, hlib, sameStateHit, sameStateKey, listAll2,
      sameValues_separates_all_11_classes c1 c2 n hne]
  · simp [saveState, hlib, sameStateHit]

end Casper.CmultFamily
