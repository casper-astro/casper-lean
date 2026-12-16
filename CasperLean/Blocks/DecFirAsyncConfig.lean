import CasperLean.Blocks.FirColAsyncProperties

/-! Evaluated decimator arguments, validation order and exact group selection. -/

namespace CasperLean.DecFirAsync

open CasperLean.FirTapAsync
open CasperLean.FirColAsync

structure Tags extends ColumnTags where
  outputWidth : String := "double"
  outputPoint : String := "double"
  conv : String := "double"
  shift : String := "double"
  /-- True for an explicitly sized 1×0 or 0×1 empty. Plain [] is 0×0. -/
  orientedEmpty : Bool := false
  deriving DecidableEq, Repr

structure Params where
  nInputs : Int
  coefficients : List Fixed
  outputWidth : Int
  outputBinPt : Int
  quantization : String
  addLatency : Int
  multLatency : Int
  convLatency : Int
  coeffBitWidth : Int
  coeffBinPt : Int
  lshift : Int
  absorbAdders : String
  adderImplementation : String
  asyncSetting : String
  busSetting : String
  inputWidth : Int
  inputBinPt : Int
  inputType : String
  tags : Tags := {}
  evaluated : Bool := true
  countOK : Bool := true
  widthOK : Bool := true
  realOK : Bool := true
  pointOK : Bool := true
  vectorOK : Bool := true
  emptyChecks : Bool := true
  deriving DecidableEq, Repr

/-- Checked-in generated library mask, not the initializer fallback values. -/
def maskDefaults (resolvedTenth : Fixed) : Params :=
  ⟨0, [resolvedTenth], 8, 7, "Round  (unbiased: +/- Inf)", 1, 2, 2,
    25, 24, 1, "on", "DSP48", "off", "off", 0, 0, "Signed", {}, true, true, true, true, true, true, true⟩

def fallbackDefaults (resolvedTenth : Fixed) : Params :=
  { maskDefaults resolvedTenth with
    nInputs := 1
    inputWidth := 16
    inputType := "Unsigned" }

/-- Missing handles are represented by none. Port strings are compared literally. -/
structure Resolution where
  dvPort : Option String := none
  ofPort : Option String := none
  deriving DecidableEq, Repr

def validFirst (r : Resolution) (asyncOps : Bool) : Bool :=
  asyncOps && r.dvPort == some "3" && r.ofPort == some "4"

inductive Menu where
  | truncate | away | even
  deriving DecidableEq, Repr

def Menu.label : Menu → String
  | .truncate => "Truncate"
  | .away => "Round  (unbiased: +/- Inf)"
  | .even => "Round  (unbiased: Even Values)"

def Menu.mode : Menu → Quantization
  | .truncate => .truncate
  | .away => .nearestAway
  | .even => .nearestEven

def menuSpace (c : Char) : Bool := c.toNat == 32 || (9 ≤ c.toNat && c.toNat ≤ 13)

def collapseSpaces : List Char → Bool → Bool → List Char
  | [], _, _ => []
  | c :: cs, seen, pending =>
    if menuSpace c then collapseSpaces cs seen seen
    else (if pending then [' '] else []) ++ c.toLower :: collapseSpaces cs true false

def menuKey (s : String) : String := String.ofList (collapseSpaces s.toList false false)

def parseMenu (s : String) : Option Menu :=
  if s = "Round  (unbiased: +/- Inf)" then some .away else
  match menuKey s with
  | "truncate" => some .truncate
  | "round (unbiased: +/- inf)" => some .away
  | "round (unbiased: even values)" => some .even
  | _ => none

theorem popup_contract :
    parseMenu " TrUnCaTe " = some .truncate ∧ parseMenu "Round (unbiased: +/- Inf)" = some .away ∧
    parseMenu "  round\t(unbiased:   EVEN values)  " = some .even ∧ parseMenu "nearest" = none ∧
    Menu.truncate.mode = .truncate ∧ Menu.away.mode = .nearestAway ∧ Menu.even.mode = .nearestEven ∧
    Menu.truncate.label = "Truncate" ∧ Menu.away.label = "Round  (unbiased: +/- Inf)" ∧
    Menu.even.label = "Round  (unbiased: Even Values)" := by decide

def childClass (s : String) : String := if s = "int64" ∨ s = "uint64" then s else "double"

def fixedValueEq (a b : Fixed) : Bool := cacheDyadic a == cacheDyadic b

def symmetric (xs : List Fixed) : Bool :=
  xs.map cacheDyadic == xs.reverse.map cacheDyadic

def sourceColumnCount (p : Params) : Nat := p.coefficients.length / p.nInputs.toNat

def foldedFor (p : Params) : Bool :=
  p.coefficients.length % 2 == 0 && sourceColumnCount p % 2 == 0 && symmetric p.coefficients

def resolvedColumnCount (p : Params) : Nat :=
  if foldedFor p then sourceColumnCount p / 2 else sourceColumnCount p

theorem exact_symmetry (p : Params) :
    foldedFor p = true ↔ p.coefficients.length % 2 = 0 ∧ sourceColumnCount p % 2 = 0 ∧
      p.coefficients.map (fun x => (x.code : Rat) * 2 ^ (-x.point)) =
        p.coefficients.reverse.map (fun x => (x.code : Rat) * 2 ^ (-x.point)) := by
  simp only [foldedFor, symmetric, Bool.and_eq_true, beq_iff_eq, cache_vector_iff, and_assoc]

theorem no_decimal_tolerance :
    symmetric [⟨0,0⟩, ⟨1,60⟩] = false ∧ symmetric [⟨1,0⟩, ⟨2,1⟩] = true := by decide

structure Config where
  nInputs : Nat
  coefficients : List Fixed
  coeffClass : String
  validFirst : Bool
  menu : Menu
  folded : Bool
  columnCount : Nat
  addLatency : Nat
  multLatency : Nat
  convLatency : Nat
  coeffFormat : WordFormat
  outputFormat : WordFormat
  /-- The child callback receives the signed mask value even on the scalar path. -/
  inputWidth : Int
  inputFormat : WordFormat
  lshift : Nat
  asyncOps : Bool
  busInput : Bool
  absorbAdders : String
  adderImplementation : String
  quantizationRequested : String
  policies : ColumnPolicies
  columnPolicy : Nat → ColumnPolicies
  outerSumPolicy : TreeSite → SumPolicies

def makeConfig (p : Params) (r : Resolution) (policies : ColumnPolicies) : Config :=
  { nInputs := p.nInputs.toNat
    coefficients := p.coefficients
    coeffClass := childClass p.tags.coeff
    validFirst := validFirst r (p.asyncSetting == "on")
    menu := (parseMenu p.quantization).getD .truncate
    folded := foldedFor p
    columnCount := resolvedColumnCount p
    addLatency := p.addLatency.toNat
    multLatency := p.multLatency.toNat
    convLatency := p.convLatency.toNat
    coeffFormat := ⟨p.coeffBitWidth.toNat, p.coeffBinPt, true⟩
    outputFormat := ⟨p.outputWidth.toNat, p.outputBinPt, true⟩
    inputWidth := p.inputWidth
    inputFormat := ⟨p.inputWidth.toNat, p.inputBinPt, p.inputType == "Signed"⟩
    lshift := p.lshift.toNat
    asyncOps := p.asyncSetting == "on"
    busInput := p.busSetting == "on"
    absorbAdders := p.absorbAdders
    adderImplementation := p.adderImplementation
    quantizationRequested := p.quantization
    policies := policies
    columnPolicy := fun _ => policies
    outerSumPolicy := policies.sum }

theorem forwarded_input_width (p : Params) (r : Resolution) (q : ColumnPolicies) :
    (makeConfig p r q).inputWidth = p.inputWidth ∧
    (makeConfig p r q).inputFormat.width = p.inputWidth.toNat := ⟨rfl, rfl⟩

inductive Error where
  | evaluation | wrongMask | invalidCount | invalidWidth | nonReal | wideWidth | widePoint
  | emptyOrMatrix | nonintegralColumnCount | emptyParameter | unsupportedMenu
  | nonPositiveOutputWidth | nonPositiveBusWidth | busBinaryPointTooLarge | excessiveBusWidth
  | negativeAdderLatency | negativeMultiplierLatency | negativeConvertLatency | negativeShift | treeRange
  deriving DecidableEq, Repr

inductive Resolved where
  | empty
  | active (config : Config)

def wide (p : Params) : Bool :=
  if p.tags.coeff = "int64" ∨ p.tags.coeff = "uint64" then
    p.coefficients.any fun x => needsWords (columnFactor p.tags.coeff x)
  else false

def preflight (m : String) (p : Params) : Option Error :=
  if !p.evaluated then some .evaluation
  else if m ≠ "dec_fir_async" then some .wrongMask
  else if !p.countOK || p.nInputs < 0 then some .invalidCount
  else if p.nInputs = 0 then none
  else if !p.widthOK || p.coeffBitWidth ≤ 0 then some .invalidWidth
  else if !p.realOK then some .nonReal
  else if wide p && p.coeffBitWidth > 4096 then some .wideWidth
  else if wide p && !p.pointOK then some .widePoint
  else if !p.vectorOK || p.coefficients.isEmpty then some .emptyOrMatrix
  else if (p.coefficients.length : Int) % p.nInputs ≠ 0 then some .nonintegralColumnCount
  else none

theorem preflight_partition (m : String) (p : Params) :
    preflight m p =
    if !p.evaluated then some .evaluation
    else if m ≠ "dec_fir_async" then some .wrongMask
    else if !p.countOK || p.nInputs < 0 then some .invalidCount
    else if p.nInputs = 0 then none
    else if !p.widthOK || p.coeffBitWidth ≤ 0 then some .invalidWidth
    else if !p.realOK then some .nonReal
    else if wide p && p.coeffBitWidth > 4096 then some .wideWidth
    else if wide p && !p.pointOK then some .widePoint
    else if !p.vectorOK || p.coefficients.isEmpty then some .emptyOrMatrix
    else if (p.coefficients.length : Int) % p.nInputs ≠ 0 then some .nonintegralColumnCount
    else none := rfl

def drawError (p : Params) : Option Error :=
  if (parseMenu p.quantization).isNone then some .unsupportedMenu
  else if p.addLatency < 0 then some .negativeAdderLatency
  else if resolvedColumnCount p > 9007199254740992 ∨ p.addLatency > 9007199254740992 ∨
      p.nInputs > 9007199254740992 then some .treeRange
  else if p.busSetting = "on" ∧ p.inputWidth ≤ 0 then some .nonPositiveBusWidth
  else if p.busSetting = "on" ∧ p.inputWidth < p.inputBinPt then some .busBinaryPointTooLarge
  else if p.busSetting = "on" ∧ 2 * p.nInputs * p.inputWidth > 9007199254740992 then some .excessiveBusWidth
  else if p.multLatency < 0 then some .negativeMultiplierLatency
  else if p.convLatency < 0 then some .negativeConvertLatency
  else if p.lshift < 0 then some .negativeShift
  else if p.outputWidth ≤ 0 then some .nonPositiveOutputWidth
  else none

theorem drawError_partition (p : Params) :
    drawError p =
    if (parseMenu p.quantization).isNone then some .unsupportedMenu
    else if p.addLatency < 0 then some .negativeAdderLatency
    else if resolvedColumnCount p > 9007199254740992 ∨ p.addLatency > 9007199254740992 ∨
        p.nInputs > 9007199254740992 then some .treeRange
    else if p.busSetting = "on" ∧ p.inputWidth ≤ 0 then some .nonPositiveBusWidth
    else if p.busSetting = "on" ∧ p.inputWidth < p.inputBinPt then some .busBinaryPointTooLarge
    else if p.busSetting = "on" ∧ 2 * p.nInputs * p.inputWidth > 9007199254740992 then some .excessiveBusWidth
    else if p.multLatency < 0 then some .negativeMultiplierLatency
    else if p.convLatency < 0 then some .negativeConvertLatency
    else if p.lshift < 0 then some .negativeShift
    else if p.outputWidth ≤ 0 then some .nonPositiveOutputWidth
    else none := rfl

def resolve (maskType : String) (p : Params) (r : Resolution) (policies : ColumnPolicies) :
    Except Error Resolved :=
  match preflight maskType p with
  | some e => .error e
  | none =>
    if !p.emptyChecks then .error .emptyParameter
    else if p.nInputs = 0 then .ok .empty
    else match drawError p with
      | some e => .error e
      | none => .ok (.active (makeConfig p r policies))

/-- Independent resolved vendor policies for every column and outer-tree
node. The simpler `resolve` is the uniform-policy convenience entry. -/
def resolvePolicies (maskType : String) (p : Params) (r : Resolution)
    (columns : Nat → ColumnPolicies) (outer : TreeSite → SumPolicies) :
    Except Error Resolved :=
  match resolve maskType p r (columns 0) with
  | .error e => .error e
  | .ok .empty => .ok .empty
  | .ok (.active c) => .ok (.active { c with columnPolicy := columns, outerSumPolicy := outer })

theorem resolution_partition (m : String) (p : Params) (r : Resolution) (q : ColumnPolicies) :
    resolve m p r q = match preflight m p with
      | some e => .error e
      | none => if p.emptyChecks = false then .error .emptyParameter
        else if p.nInputs = 0 then .ok .empty
        else match drawError p with
          | some e => .error e
          | none => .ok (.active (makeConfig p r q)) := by simp [resolve]

def coefficientGroup (c : Config) (j : Nat) : List Fixed :=
  ((c.coefficients.drop (j * c.nInputs)).take c.nInputs).reverse

def columnConfig (c : Config) (j : Nat) : ColumnConfig :=
  { coefficients := coefficientGroup c j
    addLatency := c.addLatency
    multLatency := c.multLatency
    coeffFormat := c.coeffFormat
    coeffClass := c.coeffClass
    requestedAdd := some c.addLatency
    asyncOps := c.asyncOps
    busInput := c.busInput
    doubled := c.folded
    inputFormat := c.inputFormat
    firstStageHdl := c.absorbAdders
    adderImplementation := c.adderImplementation
    policies := c.columnPolicy j }

def outerTreeConfig (c : Config) : ColumnConfig :=
  { columnConfig c 0 with
    policies := { (columnConfig c 0).policies with sum := c.outerSumPolicy } }

theorem column_policy_is_independent (c : Config) (j : Nat) :
    (columnConfig c j).policies = c.columnPolicy j := rfl

theorem outer_sum_policy_is_independent (c : Config) :
    (outerTreeConfig c).policies.sum = c.outerSumPolicy := rfl

def outerFirstStageHdl (c : Config) : String :=
  if c.nInputs = 1 then c.absorbAdders else "off"

def syncInputLatency (c : Config) : Nat :=
  c.multLatency + (makeTree c.nInputs).height * c.addLatency +
    if c.folded then c.addLatency else 0

def outerTreeLatency (c : Config) : Nat :=
  (makeTree c.columnCount).height * c.addLatency

def arithmeticLatency (c : Config) : Nat := syncInputLatency c + outerTreeLatency c

def nominalLatency (c : Config) : Nat := arithmeticLatency c + c.convLatency

/-- The source literal `ceil(log2(n))`, computed by ceiling-halving. It is `0`
for `n ≤ 1`; `size_le_pow_ceilLog2` and `pow_pred_ceilLog2_lt` show that it is
the least `s` with `n ≤ 2 ^ s` for every `1 < n`. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else ceilLog2 ((n + 1) / 2) + 1
termination_by n
decreasing_by omega

theorem ceilLog2_small (n : Nat) (h : n ≤ 1) : ceilLog2 n = 0 := by
  rw [ceilLog2]
  simp [h]

theorem ceilLog2_step (n : Nat) (h : 1 < n) :
    ceilLog2 n = ceilLog2 ((n + 1) / 2) + 1 := by
  rw [ceilLog2]
  simp [show ¬ n ≤ 1 by omega]

theorem ceilLog2_pos (n : Nat) (h : 1 < n) : 0 < ceilLog2 n := by
  rw [ceilLog2_step n h]
  omega

theorem size_le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn : n ≤ 1
      · rw [ceilLog2_small n hn]
        simpa using hn
      · have hn' : 1 < n := by omega
        have hm : (n + 1) / 2 < n := by omega
        have hi := ih ((n + 1) / 2) hm
        rw [ceilLog2_step n hn', Nat.pow_succ]
        omega

theorem pow_pred_ceilLog2_lt (n : Nat) (hn : 1 < n) :
    2 ^ (ceilLog2 n - 1) < n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      have hm : (n + 1) / 2 < n := by omega
      rw [ceilLog2_step n hn, Nat.add_sub_cancel]
      by_cases hs : (n + 1) / 2 ≤ 1
      · rw [ceilLog2_small _ hs]
        simpa using hn
      · have hs' : 1 < (n + 1) / 2 := by omega
        have hi := ih ((n + 1) / 2) hm hs'
        have hp := ceilLog2_pos ((n + 1) / 2) hs'
        have he : ceilLog2 ((n + 1) / 2) =
            (ceilLog2 ((n + 1) / 2) - 1) + 1 := by omega
        rw [he, Nat.pow_succ]
        omega

theorem ceilLog2_le_self (n : Nat) : ceilLog2 n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn : n ≤ 1
      · rw [ceilLog2_small n hn]
        omega
      · have hm : (n + 1) / 2 < n := by omega
        have hi := ih ((n + 1) / 2) hm
        rw [ceilLog2_step n (by omega)]
        omega

theorem pairRound_length_eq (stage index : Nat) (xs : List ReductionTree) :
    (pairRound stage index xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] => simp [pairRound]
  | [a] => simp [pairRound]
  | a :: b :: rest =>
      have ih := pairRound_length_eq stage (index + 1) rest
      simp only [pairRound, List.length_cons]
      omega
termination_by xs.length

/-- Each nonterminal adjacent-pair round is one ceiling-halving step, so a
uniform forest reaches level `k + ceilLog2 xs.length` given enough fuel. -/
theorem reduceForest_uniform_ceilLog2 (fuel stage k : Nat) (xs : List ReductionTree)
    (h : ∀ x ∈ xs, UniformTree k x) (hfuel : ceilLog2 xs.length ≤ fuel) :
    ∀ x ∈ reduceForest fuel stage xs, UniformTree (k + ceilLog2 xs.length) x := by
  induction fuel generalizing stage k xs with
  | zero =>
      have h0 : ceilLog2 xs.length = 0 := by omega
      rw [h0, Nat.add_zero]
      simpa [reduceForest] using h
  | succ fuel ih =>
      by_cases hs : xs.length ≤ 1
      · rw [ceilLog2_small _ hs, Nat.add_zero]
        simpa [reduceForest, hs] using h
      · have hstep := ceilLog2_step xs.length (by omega)
        have hlen := pairRound_length_eq stage 0 xs
        have hrec := ih (stage + 1) (k + 1) (pairRound stage 0 xs)
          (pairRound_uniform stage 0 k xs h) (by rw [hlen]; omega)
        rw [hlen] at hrec
        have hlevel : k + 1 + ceilLog2 ((xs.length + 1) / 2) =
            k + ceilLog2 xs.length := by omega
        rw [hlevel] at hrec
        simpa [reduceForest, hs] using hrec

/-- The generated pairwise tree has exactly the source's `ceil(log2(n))`
rounds (`adder_tree_init.m` stages; `dec_fir_async_init.m` sync delay). -/
theorem makeTree_height_eq_ceilLog2 (n : Nat) :
    (makeTree n).height = ceilLog2 n := by
  by_cases hn : n = 0
  · subst hn
    rw [ceilLog2_small 0 (by decide)]
    decide
  · obtain ⟨tree, hf, _⟩ := generatedForest_singleton n (by omega)
    have hm : makeTree n = tree := by simp [makeTree, generatedTree, hf]
    have hu := reduceForest_uniform_ceilLog2 n 0 0
      ((List.range n).map ReductionTree.leaf) (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact .leaf i)
      (by rw [List.length_map, List.length_range]; exact ceilLog2_le_self n)
    have ht := hu tree (by
      change tree ∈ generatedForest n
      simp [hf])
    rw [List.length_map, List.length_range, Nat.zero_add] at ht
    rw [hm, ht.height_eq]

/-- The parent's sync-input latency is the source literal with
`ceil(log2(n_inputs))*add_latency`. -/
theorem syncInputLatency_ceilLog2 (c : Config) :
    syncInputLatency c = c.multLatency + ceilLog2 c.nInputs * c.addLatency +
      if c.folded then c.addLatency else 0 := by
  unfold syncInputLatency
  rw [makeTree_height_eq_ceilLog2]

/-- The outer adder tree's sync delay is `stages*latency` with
`stages = ceil(log2(num_fir_col))`. -/
theorem outerTreeLatency_ceilLog2 (c : Config) :
    outerTreeLatency c = ceilLog2 c.columnCount * c.addLatency := by
  unfold outerTreeLatency
  rw [makeTree_height_eq_ceilLog2]



theorem active_resolution_checks (m : String) (p : Params) (r : Resolution)
    (q : ColumnPolicies) (c : Config) (h : resolve m p r q = .ok (.active c)) :
    0 < p.nInputs ∧ p.coefficients ≠ [] ∧ (p.coefficients.length : Int) % p.nInputs = 0 ∧
    0 < p.coeffBitWidth ∧ drawError p = none ∧ c = makeConfig p r q := by
  rw [resolution_partition] at h
  split at h <;> try contradiction
  next hv =>
    split at h <;> try contradiction
    split at h
    · cases h
    split at h <;> try contradiction
    next hd =>
      cases h
      rw [preflight_partition] at hv
      repeat first | split at hv | contradiction
      all_goals simp_all only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        List.isEmpty_iff, not_or, and_true]
      all_goals
        have hvec : ¬p.vectorOK = false ∧ ¬p.coefficients = [] := by assumption
        exact ⟨by omega, hvec.2, by omega, by omega⟩

theorem resolved_menu (p : Params) (r : Resolution) (q : ColumnPolicies)
    (c : Config) (h : resolve "dec_fir_async" p r q = .ok (.active c)) :
    parseMenu p.quantization = some c.menu := by
  obtain ⟨_, _, _, _, hd, rfl⟩ := active_resolution_checks _ _ _ _ _ h
  cases hm : parseMenu p.quantization with
  | none => simp [drawError, hm] at hd
  | some v => simp [makeConfig, hm]

theorem column_coefficients_follow_source (c : Config) (j : Nat) :
    (columnConfig c j).coefficients =
      ((c.coefficients.drop (j * c.nInputs)).take c.nInputs).reverse := rfl

theorem column_size_of_available_group (c : Config) (j : Nat)
    (h : j * c.nInputs + c.nInputs ≤ c.coefficients.length) :
    (columnConfig c j).size = c.nInputs := by
  simp only [ColumnConfig.size, columnConfig, coefficientGroup,
    List.length_reverse, List.length_take, List.length_drop]
  omega

theorem column_modes_forwarded (c : Config) (j : Nat) :
    (columnConfig c j).asyncOps = c.asyncOps ∧
    (columnConfig c j).busInput = c.busInput ∧
    (columnConfig c j).doubled = c.folded := ⟨rfl, rfl, rfl⟩

def witnessParams (n groups : Nat) (asynchronous bus : Bool) (a m v : Nat) : Params :=
  { nInputs := n
    coefficients := List.replicate (n * groups) ⟨1, 0⟩
    outputWidth := 16, outputBinPt := 0
    quantization := "Round  (unbiased: +/- Inf)"
    addLatency := a, multLatency := m, convLatency := v
    coeffBitWidth := 8, coeffBinPt := 0, lshift := 0
    absorbAdders := "off", adderImplementation := "Fabric"
    asyncSetting := if asynchronous then "on" else "off"
    busSetting := if bus then "on" else "off"
    inputWidth := 8, inputBinPt := 0, inputType := "Signed" }

def witnessResolution (_n _groups : Nat) : Resolution := {}

def witnessConfig (n groups : Nat) (asynchronous bus : Bool) (a m v : Nat) : Config :=
  makeConfig (witnessParams n groups asynchronous bus a m v)
    (witnessResolution n groups) exactColumnPolicies

theorem legal_positive_configurations (n groups : Nat) (hn : 0 < n)
    (hg : 0 < groups) (asynchronous bus : Bool) (a m v : Nat)
    (hr : drawError (witnessParams n groups asynchronous bus a m v) = none) :
    resolve "dec_fir_async" (witnessParams n groups asynchronous bus a m v)
      (witnessResolution n groups) exactColumnPolicies =
      .ok (.active (witnessConfig n groups asynchronous bus a m v)) := by
  have hnz : n ≠ 0 := by omega
  have hprod : n * groups ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hn hg)
  rw [resolution_partition, hr]
  simp [preflight, wide, witnessParams, witnessConfig, hnz, hprod, Int.natCast_mul, show ¬ (n : Int) < 0 by omega]

theorem positive_quotient_of_exact_multiple (m n : Nat)
    (hm : 0 < m) (hr : m % n = 0) : 0 < m / n := by
  have h := Nat.mod_add_div m n
  cases hq : m / n with
  | zero =>
      simp only [hr, hq, Nat.mul_zero, Nat.zero_add] at h
      omega
  | succ q => exact Nat.zero_lt_succ q

theorem active_resolution_positive_lanes (maskType : String) (p : Params)
    (r : Resolution) (policies : ColumnPolicies) (c : Config)
    (h : resolve maskType p r policies = .ok (.active c)) :
    0 < c.nInputs := by
  have hc := active_resolution_checks maskType p r policies c h
  rcases hc with ⟨hn, _, _, _, _, heq⟩
  rw [heq]
  simp only [makeConfig]
  omega

theorem active_resolution_positive_columns (maskType : String) (p : Params)
    (r : Resolution) (policies : ColumnPolicies) (c : Config)
    (h : resolve maskType p r policies = .ok (.active c)) :
    0 < c.columnCount := by
  have hc := active_resolution_checks maskType p r policies c h
  rcases hc with ⟨hn, hcoeff, hmod, _, _, heq⟩
  have hncast : (p.nInputs.toNat : Int) = p.nInputs := by omega
  have hmodnat : p.coefficients.length % p.nInputs.toNat = 0 := by
    apply Int.ofNat.inj
    change (p.coefficients.length : Int) % (p.nInputs.toNat : Int) = 0
    rw [hncast]
    exact hmod
  have hm : 0 < p.coefficients.length := by
    cases hh : p.coefficients <;> simp_all
  have hg : 0 < sourceColumnCount p :=
    positive_quotient_of_exact_multiple _ _ hm hmodnat
  rw [heq]
  simp only [makeConfig, resolvedColumnCount]
  split
  next hf =>
    exact positive_quotient_of_exact_multiple _ _ hg
      ((exact_symmetry p).mp hf).2.1
  next => exact hg

theorem active_resolution_complete_groups (maskType : String) (p : Params)
    (r : Resolution) (policies : ColumnPolicies) (c : Config)
    (h : resolve maskType p r policies = .ok (.active c)) (j : Nat)
    (hj : j < c.columnCount) :
    j * c.nInputs + c.nInputs ≤ c.coefficients.length := by
  have hc := active_resolution_checks maskType p r policies c h
  rcases hc with ⟨hn, _, hmod, _, _, heq⟩
  have hncast : (p.nInputs.toNat : Int) = p.nInputs := by omega
  have hmodnat : p.coefficients.length % p.nInputs.toNat = 0 := by
    apply Int.ofNat.inj
    change (p.coefficients.length : Int) % (p.nInputs.toNat : Int) = 0
    rw [hncast]
    exact hmod
  have hdiv := Nat.mod_add_div p.coefficients.length p.nInputs.toNat
  rw [hmodnat, Nat.zero_add] at hdiv
  have hbound : resolvedColumnCount p ≤ sourceColumnCount p := by
    unfold resolvedColumnCount
    split
    · exact Nat.div_le_self _ _
    · exact Nat.le_refl _
  rw [heq] at hj ⊢
  dsimp only [makeConfig] at hj ⊢
  have hi : j + 1 ≤ sourceColumnCount p := by omega
  calc
    j * p.nInputs.toNat + p.nInputs.toNat = (j + 1) * p.nInputs.toNat := by
      simp [Nat.add_mul]
    _ ≤ sourceColumnCount p * p.nInputs.toNat := Nat.mul_le_mul_right _ hi
    _ = p.coefficients.length := by
      rw [Nat.mul_comm]
      exact hdiv

theorem singleton_negative_add_rejected :
    drawError { witnessParams 1 1 false false 0 0 0 with addLatency := -7 } =
      some .negativeAdderLatency := by decide

end CasperLean.DecFirAsync
