import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
/- Composition, arbitrary histories, timing and useful-operation contracts. -/
import CasperLean.Blocks.CrossMultiplierModel

namespace Casper.Blocks.CrossMultiplier

open Casper.HW

theorem delay_correct (d : Nat) (s : Stream) (t : Nat) :
    delayRun d s t = delaySpec d s t := by
  rw [delayRun, ← Cmult4BitHdlConj.register_finite_state_contract]
  cases h : s t <;> simp [Cmult4BitHdlConj.registered, delaySpec, h]

theorem expand_correct (c : Config) (s : Stream) (k t : Nat) :
    expandRun c s k t = expandSpec c s k t := by
  cases h : s t with
  | none => simp [expandRun, expandSpec, h]
  | some v =>
    by_cases hw : 2*c.inputWidth*k+2*c.inputWidth ≤ v.ty.w
    · have hz : 0 ≤ (v.ty.w : Int) - (2*c.inputWidth*k : Nat) - (2*c.inputWidth : Nat) := by omega
      have hn : ((v.ty.w : Int) - (2*c.inputWidth*k : Nat) - (2*c.inputWidth : Nat)).toNat =
          v.ty.w-2*c.inputWidth*k-2*c.inputWidth := by omega
      have hn' : ((v.ty.w : Int) + -(2*(c.inputWidth : Int)*(k : Int)) -
          2*(c.inputWidth : Int)).toNat = v.ty.w-2*c.inputWidth*k-2*c.inputWidth := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, sub_eq_add_neg] using hn
      have hi : 2*(c.inputWidth : Int)+2*(c.inputWidth : Int)*(k : Int) ≤ (v.ty.w : Int) := by
        exact_mod_cast (show 2*c.inputWidth+2*c.inputWidth*k ≤ v.ty.w by omega)
      have hp : 0 ≤ 2*(c.inputWidth : Int)*(k : Int) := by positivity
      simp [expandRun, expandSpec, h, Prim.evalComb, hw, hi, hp, hn', Prim.sliceTy]
    · have hi : (v.ty.w : Int) < 2*(c.inputWidth : Int)+2*(c.inputWidth : Int)*(k : Int) := by
        exact_mod_cast (show v.ty.w < 2*c.inputWidth+2*c.inputWidth*k by omega)
      simp [expandRun, expandSpec, h, Prim.evalComb, hw, hi]

theorem split_correct (c : Config) (s : Stream) (imag : Bool) (t : Nat) :
    splitRun c s imag t = splitSpec c s imag t := by
  have h := cToRi_complete_sample c.inputWidth c.inputPoint t t #[tracePrefix t s] (Nat.le_refl t)
  cases imag
  · simpa [splitRun, splitSpec, sample, CToRiSample, tracePrefix,
      show t < t+1 by omega] using h.1
  · simpa [splitRun, splitSpec, sample, CToRiSample, tracePrefix,
      show t < t+1 by omega] using h.2

theorem component_correct (c : Config) (inp : Inputs) (i k : Nat) (imag : Bool) :
    componentRun c inp i k imag = componentSpec c inp i k imag := by
  have he : expandRun c (inp (i+2)) k = expandSpec c (inp (i+2)) k := by
    funext t; exact expand_correct c _ k t
  funext t
  simp only [componentRun, componentSpec, split_correct, he]

theorem multiplier_inputs_correct (c : Config) (inp : Inputs) (i j k : Nat) :
    multiplierInputsRun c inp i j k = multiplierInputsSpec c inp i j k := by
  have hd (x : Stream) : delayRun 1 x = delaySpec 1 x := by
    funext t; exact delay_correct 1 x t
  simp only [multiplierInputsRun, multiplierInputsSpec, component_correct, hd]

theorem multiply_correct (c : Config) (inp : Inputs) (i j k : Nat) (imag : Bool) (t : Nat) :
    multiplyRun c inp i j k imag t = multiplySpec c inp i j k imag t := by
  simp only [multiplyRun, Cmult4BitHdlConj.complete_contract, multiplier_inputs_correct,
    Cmult4BitHdlConj.specification, multiplySpec]
  cases imag <;> rfl

theorem convert_correct (c : Config) (s : Stream) (t : Nat) :
    convertRun c s t = convertSpec c s t := by
  unfold convertRun
  rw [Casper.ConvertOfFamily.Optional.generated_run_spec]
  have ht : t < t+1 := by omega
  have hs : t-c.convLatency < t+1 := by omega
  have hi : 2*(c.inputWidth : Int)+1 ≠ 0 := by omega
  by_cases hz : c.outputWidth = 0
  · simp [sample, Casper.ConvertOfFamily.Optional.specTrace, Casper.ConvertOfFamily.Empty,
      Config.convertConfig, convertSpec, hz]
  · simp [sample, Casper.ConvertOfFamily.Optional.specTrace, Casper.ConvertOfFamily.Empty,
      Config.convertConfig, convertSpec, hz, hi, Casper.ConvertOfFamily.Optional.trace,
      Casper.ConvertOfFamily.Optional.dataOutput, Casper.ConvertOfFamily.Optional.registerTV,
      Casper.ConvertOfFamily.Optional.inputAt, tracePrefix, ht, hs, delaySpec]

theorem combine_correct (r i : Stream) (t : Nat) :
    combineRun r i t = combineSpec r i t := by
  have h := riToC_complete_sample t t #[tracePrefix t r, tracePrefix t i] (Nat.le_refl t)
  simpa [combineRun, combineSpec, sample, RiToCSample, tracePrefix,
    show t < t+1 by omega] using h

theorem lane_correct (c : Config) (inp : Inputs) (i j k : Nat) :
    laneRun c inp i j k = laneSpec c inp i j k := by
  have hm (b : Bool) : multiplyRun c inp i j k b = multiplySpec c inp i j k b := by
    funext t; exact multiply_correct c inp i j k b t
  have hc (s : Stream) : convertRun c s = convertSpec c s := by
    funext t; exact convert_correct c s t
  funext t
  simp only [laneRun, laneSpec, combine_correct, hc, hm]

theorem concat_arithmetic (values : List TV) (hn : 2 ≤ values.length) :
    (Prim.concat values.length).evalComb (values.map unsignedWord) =
      some ⟨{w := (values.map (·.ty.w)).sum},
        Casper.concat (values.map fun v => (v.bits,v.ty.w))⟩ := by
  simp [Prim.evalComb, Prim.concatOk, unsignedWord, List.map_map, Function.comp_def, hn]
  simpa [List.foldl_map, unsignedWord] using
    bc_foldl_concat (values.map fun v => (v.bits,v.ty.w)) 0

theorem pack_correct (xs : List (Option TV)) : packRun xs = packSpec xs := by
  cases h : xs.mapM id with
  | none => simp [packRun, packSpec, h]
  | some vs =>
    cases vs with
    | nil => simp [packRun, packSpec, h]
    | cons v vs =>
      cases vs with
      | nil => simp [packRun, packSpec, h, unsignedWord, Casper.concat]
      | cons w ws =>
        simpa [packRun, packSpec, h] using concat_arithmetic (v::w::ws) (by simp)

theorem pair_correct (c : Config) (inp : Inputs) (i j t : Nat) :
    pairRun c inp i j t = pairSpec c inp i j t := by
  simp only [pairRun, pairSpec, pack_correct, lane_correct]

/-- Principal complete contract: all optional histories, all represented configurations,
every time, every public output, and exact pair labels. No child-correctness premise. -/
theorem complete_contract (c : Config) (inp : Inputs) (t : Nat) :
    execute c inp t = specification c inp t := by
  simp only [execute, specification, delay_correct, pair_correct]

theorem prefix_contract (c : Config) (inp : Inputs) (n : Nat) :
    runPrefix c inp n = (List.range n).map (specification c inp) := by
  unfold runPrefix
  apply List.map_congr_left
  intro t _
  exact complete_contract c inp t

theorem prefix_length (c : Config) (inp : Inputs) (n : Nat) :
    (runPrefix c inp n).length = n := by simp [runPrefix]

theorem prefix_consistency (c : Config) (inp : Inputs) (n m : Nat) (h : n ≤ m) :
    (runPrefix c inp m).take n = runPrefix c inp n := by
  simp [runPrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem output_pair_identity (c : Config) (inp : Inputs) (t : Nat) :
    ((execute c inp t).2.map (·.1)) = pairs c.streams := by
  simp [execute, List.map_map, Function.comp_def]

theorem output_count (c : Config) (inp : Inputs) (t : Nat) :
    (execute c inp t).2.length = (pairs c.streams).length := by simp [execute]

theorem complete_output_count (c : Config) (inp : Inputs) (t : Nat) :
    (execute c inp t).2.length = c.streams*(c.streams+1)/2 := by
  rw [output_count, pairs_length, pairCount_formula]

theorem output_pair_unique (c : Config) (inp : Inputs) (t : Nat) :
    ((execute c inp t).2.map (·.1)).Nodup := by
  rw [output_pair_identity]
  exact pairs_unique c.streams

theorem every_source_pair (c : Config) (inp : Inputs) (i j t : Nat)
    (h : PairInRange c.streams i j) :
    ((i,j),pairRun c inp i j t) ∈ (execute c inp t).2 := by
  exact List.mem_map.mpr ⟨(i,j),(pairs_membership c.streams i j).2 h,rfl⟩

/-- Public sync has the same declared total pipeline length as every mature data path. -/
theorem sync_contract (c : Config) (inp : Inputs) (t : Nat) :
    (execute c inp t).1 = delaySpec c.latency (inp 1) t := by
  exact delay_correct _ _ _

theorem sync_only_contract (d : Nat) (inp : Inputs) (t : Nat) :
    executeResolution (.syncOnly d) inp t = (delaySpec d (inp 1) t, []) := by
  simp [executeResolution, delay_correct]

theorem register_state_shape (d : Nat) (s : Stream) (t : Nat) :
    (Cmult4BitHdlConj.finiteState d s t).length = d :=
  Cmult4BitHdlConj.finiteState_size d s t

theorem register_initial (d : Nat) (s : Stream) (i : Nat) :
    (Cmult4BitHdlConj.finiteState d s 0).getD i none = none :=
  Cmult4BitHdlConj.finiteState_initial d s i

theorem register_step (d : Nat) (s : Stream) (t : Nat) (hd : 0 < d) :
    (Cmult4BitHdlConj.finiteState d s (t+1)).getD 0 none = s t ∧
    ∀ i, i+1 < d → (Cmult4BitHdlConj.finiteState d s (t+1)).getD (i+1) none =
      (Cmult4BitHdlConj.finiteState d s t).getD i none := by
  exact ⟨Cmult4BitHdlConj.finiteState_shift_head d s t hd,
    fun i hi => Cmult4BitHdlConj.finiteState_shift_tail d s t i hi⟩

theorem delay_absent_current (d : Nat) (s : Stream) (t : Nat) (h : s t = none) :
    delayRun d s t = none := by simp [delay_correct, delaySpec, h]

theorem delay_delivery (d : Nat) (s : Nat → TV) (t : Nat) :
    delayRun d (fun u => some (s u)) (t+d) = some (s t) := by
  simp [delay_correct, delaySpec]

theorem delay_startup (d : Nat) (s : Stream) (t : Nat) (h : t < d) :
    delayRun d s t = (s t).map (fun v => (⟨v.ty,0⟩ : TV)) := by
  rw [delay_correct]
  cases hs : s t <;> simp [delaySpec, hs, show ¬d ≤ t by omega]

/-- Event identity is a clock and pair/lane index, never inferred from payload equality. -/
def origin (c : Config) (t : Nat) : Option Nat :=
  if c.latency ≤ t then some (t-c.latency) else none

theorem origin_iff (c : Config) (t s : Nat) :
    origin c t = some s ↔ t = s+c.latency := by
  unfold origin
  by_cases h : c.latency ≤ t
  · simp only [h, ↓reduceIte, Option.some.injEq]
    omega
  · simp [h]
    omega

theorem no_loss (c : Config) (s : Nat) : origin c (s+c.latency) = some s :=
  (origin_iff c _ _).2 rfl

theorem no_duplication (c : Config) (t u s : Nat)
    (ht : origin c t = some s) (hu : origin c u = some s) : t = u := by
  rw [(origin_iff c t s).1 ht, (origin_iff c u s).1 hu]

theorem no_reordering (c : Config) (t u s r : Nat)
    (ht : origin c t = some s) (hu : origin c u = some r) : t < u ↔ s < r := by
  rw [(origin_iff c t s).1 ht, (origin_iff c u r).1 hu]
  omega

theorem delay_prefix_congr (d t : Nat) (x y : Stream)
    (h : ∀ u, u ≤ t → x u = y u) : delaySpec d x t = delaySpec d y t := by
  unfold delaySpec
  rw [h t (Nat.le_refl t)]
  cases y t with
  | none => rfl
  | some v =>
    split_ifs
    · exact h (t-d) (Nat.sub_le t d)
    · rfl

theorem component_prefix_congr (c : Config) (x y : Inputs) (i k : Nat) (imag : Bool)
    (t : Nat) (h : x (i+2) t = y (i+2) t) :
    componentSpec c x i k imag t = componentSpec c y i k imag t := by
  simp only [componentSpec, splitSpec, expandSpec, h]

theorem multiply_prefix_congr (c : Config) (x y : Inputs) (i j k : Nat) (imag : Bool)
    (t : Nat) (hi : ∀ u, u ≤ t → x (i+2) u = y (i+2) u)
    (hj : ∀ u, u ≤ t → x (j+2) u = y (j+2) u) :
    multiplySpec c x i j k imag t = multiplySpec c y i j k imag t := by
  apply Cmult4BitHdlConj.component_prefix
  intro q s hs
  cases q <;>
    simp only [Cmult4BitHdlConj.InputPort.number, multiplierInputsSpec, fourInputs] <;>
    apply delay_prefix_congr <;> intro u hu <;> apply component_prefix_congr
  · exact hi u (Nat.le_trans hu hs)
  · exact hi u (Nat.le_trans hu hs)
  · exact hj u (Nat.le_trans hu hs)
  · exact hj u (Nat.le_trans hu hs)

theorem convert_prefix_congr (c : Config) (x y : Stream) (t : Nat)
    (h : ∀ u, u ≤ t → x u = y u) : convertSpec c x t = convertSpec c y t := by
  unfold convertSpec
  split_ifs
  · rfl
  · apply delay_prefix_congr
    intro u hu
    rw [h u hu]

theorem lane_prefix_congr (c : Config) (x y : Inputs) (i j k t : Nat)
    (hi : ∀ u, u ≤ t → x (i+2) u = y (i+2) u)
    (hj : ∀ u, u ≤ t → x (j+2) u = y (j+2) u) :
    laneSpec c x i j k t = laneSpec c y i j k t := by
  have hc (imag : Bool) : convertSpec c (multiplySpec c x i j k imag) t =
      convertSpec c (multiplySpec c y i j k imag) t := by
    apply convert_prefix_congr
    intro u hu
    exact multiply_prefix_congr c x y i j k imag u
      (fun v hv => hi v (Nat.le_trans hv hu)) (fun v hv => hj v (Nat.le_trans hv hu))
  simp only [laneSpec, combineSpec, hc false, hc true]

theorem pair_prefix_congr (c : Config) (x y : Inputs) (i j t : Nat)
    (hi : ∀ u, u ≤ t → x (i+2) u = y (i+2) u)
    (hj : ∀ u, u ≤ t → x (j+2) u = y (j+2) u) :
    pairSpec c x i j t = pairSpec c y i j t := by
  unfold pairSpec
  congr 1
  apply List.map_congr_left
  intro k _
  exact lane_prefix_congr c x y i j k t hi hj

/-- No future event or nonexistent control/sideband port affects the result.
The hypotheses constrain only the actual source public input ports through t. -/
theorem causal_interface (c : Config) (x y : Inputs) (t : Nat)
    (hsync : ∀ u, u ≤ t → x 1 u = y 1 u)
    (hdata : ∀ i, i < c.streams → ∀ u, u ≤ t → x (i+2) u = y (i+2) u) :
    execute c x t = execute c y t := by
  rw [complete_contract, complete_contract]
  apply Prod.ext
  · exact delay_prefix_congr c.latency t (x 1) (y 1) hsync
  · apply List.map_congr_left
    intro p hp
    have h := (pairs_membership c.streams p.1 p.2).1 hp
    have hi : p.1 < c.streams := by exact Nat.lt_of_le_of_lt h.1 h.2
    exact congrArg (fun z => (p,z))
      (pair_prefix_congr c x y p.1 p.2 t (hdata _ hi) (hdata _ h.2))

end Casper.Blocks.CrossMultiplier

namespace Casper.Blocks.CrossMultiplier.Mask

open Casper.ConvertOfFamily.Mask

/-- All eleven MATLAB numeric and logical classes handled by `same_values` and `isequaln`. -/
def allClasses : List Class :=
  [.double, .single, .int8, .uint8, .int16, .uint16,
   .int32, .uint32, .int64, .uint64, .logical]

def positive (v : Value) : Option Int := (integer v).filter (0 < ·)

/-- Widening `double(...)` on scalar finite real integer values, covering all
ten numeric classes and logical (unlike `validateattributes({'numeric'})`, which
rejects `logical`). -/
def doubleScalar : Value → Option Int
  | .numeric _ [1,1] false [(.finite x, .finite y)] =>
    if y = 0 ∧ x.den = 1 then some x.num else none
  | _ => none

/-- MATLAB `strcmp(v, target)` for scalar char-row or 1×1 scalar-cell-of-char-row
operands (used by `bus_expand_init` and `convert_of_init`). -/
def strcmpText : Value → String → Bool
  | .cell [1,1] [u], t => rowText u == some t
  | v, t => rowText v == some t

def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Case-insensitive `strcmpi(v, target)` with the same scalar-cell rule. -/
def strcmpiText : Value → String → Bool
  | .cell [1,1] [u], t =>
      (rowText u).map (fun s => s.toList.map asciiLowerChar) == some (t.toList.map asciiLowerChar)
  | v, t =>
      (rowText v).map (fun s => s.toList.map asciiLowerChar) == some (t.toList.map asciiLowerChar)

theorem all_eleven_classes_exact :
    allClasses.length = 11 ∧ allClasses.Nodup ∧ (∀ k : Class, k ∈ allClasses) ∧
    ∀ k l : Class,
      isequaln (.numeric k [1,1] false [real 5]) (.numeric l [1,1] false [real 5]) = true ∧
      (sameValues (.numeric k [1,1] false [real 5]) (.numeric l [1,1] false [real 5]) = true ↔ k = l) := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · intro k
    cases k <;> decide
  · intro k l
    have h := numeric_equality k l [1,1] [1,1] [real 5] [real 5] false false
    exact ⟨h.1.mpr ⟨rfl, rfl⟩, by simpa using h.2⟩

theorem signed_infinities_distinct :
    let posInf : Value := .numeric .double [1,1] false [(.infinity false, .finite 0)]
    let negInf : Value := .numeric .double [1,1] false [(.infinity true, .finite 0)]
    isequal posInf posInf = true ∧ isequal negInf negInf = true ∧
    isequal posInf negInf = false ∧ isequaln posInf negInf = false ∧
    sameValues posInf negInf = false ∧
    integer posInf = none ∧ integer negInf = none ∧
    doubleScalar posInf = none ∧ doubleScalar negInf = none := by
  simp only [isequal, isequaln, sameValues, encode, tag, integer, doubleScalar]
  decide +kernel

theorem imaginary_nan_handling :
    let imagNan3 : Value := .numeric .double [1,1] true [(.finite 3, .nan)]
    let imagNan4 : Value := .numeric .double [1,1] true [(.finite 4, .nan)]
    let realNan0 : Value := .numeric .double [1,1] true [(.nan, .finite 0)]
    let imagNan0 : Value := .numeric .double [1,1] true [(.finite 0, .nan)]
    isequal imagNan3 imagNan3 = false ∧
    isequaln imagNan3 imagNan3 = true ∧
    sameValues imagNan3 imagNan3 = true ∧
    isequaln imagNan3 imagNan4 = false ∧
    isequaln realNan0 imagNan0 = false ∧
    integer imagNan3 = none ∧ doubleScalar imagNan3 = none := by
  simp only [isequal, isequaln, sameValues, encode, tag, integer, doubleScalar]
  decide +kernel

theorem empty_shapes_exact (e : Casper.ConvertOfFamily.Mask.Env) (name : String)
    (hbad : e.badEmpty name = true) :
    isequaln (.text "") (.numeric .double [0,0] false []) = true ∧
    isequaln (.text "") (.numeric .double [0,2] false []) = false ∧
    isequaln (.text "") (.numeric .double [2,0] false []) = false ∧
    isequaln (.numeric .double [0,2] false []) (.numeric .double [2,0] false []) = false ∧
    sameValues (.text "") (.numeric .double [0,0] false []) = false ∧
    guardFailed e [(name, .numeric .double [0,0] false [])] = true ∧
    guardFailed e [(name, .numeric .double [0,2] false [])] = true ∧
    guardFailed e [(name, .numeric .double [2,0] false [])] = true := by
  refine ⟨by simp [isequaln, encode, Value.size, utf16],
    by simp [isequaln, encode, Value.size],
    by simp [isequaln, encode, Value.size],
    by simp [isequaln, encode],
    by simp [sameValues, encode, tag], ?_, ?_, ?_⟩
  · exact (numeric_guard e name .double [0,0] false []).mpr ⟨by decide, hbad⟩
  · exact (numeric_guard e name .double [0,2] false []).mpr ⟨by decide, hbad⟩
  · exact (numeric_guard e name .double [2,0] false []).mpr ⟨by decide, hbad⟩

theorem utf16_code_units_exact (s : String) :
    utf16 "A𝄞" = [65, 55348, 56606] ∧
    rowText (asChars s) = some s ∧
    isequal (.text s) (asChars s) = true ∧
    isequaln (.text s) (asChars s) = true ∧
    sameValues (.text s) (asChars s) = true ∧
    rowText (.chars [1,1] [55296]) = none ∧
    rowText (.chars [1,1] [56320]) = none ∧
    rowText (.chars [1,2] [55296, 65]) = none := by
  have hc := chars_comparison s
  have hm := malformed_rows
  exact ⟨by decide +kernel, rowText_chars s,
    hc.1, hc.2.1, hc.2.2, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩

theorem scalar_cell_strcmp_exact (s : String) :
    strcmpText (.text s) s = true ∧
    strcmpText (asChars s) s = true ∧
    strcmpText (.cell [1,1] [.text s]) s = true ∧
    strcmpText (.cell [1,1] [asChars s]) s = true ∧
    strcmpText (.cell [1,1] [.cell [1,1] [.text s]]) s = false ∧
    strcmpText (.cell [0,0] []) s = false ∧
    strcmpText (.cell [1,2] [.text s, .text s]) s = false ∧
    strcmpText (num 1) s = false ∧
    strcmpiText (.cell [1,1] [.text "tRUNCaTE"]) "Truncate" = true ∧
    getVar "streams" (.cell [1,2] [.cell [1,1] [.text "streams"], num 2]) = missing := by
  refine ⟨by simp [strcmpText, rowText_text],
    by rw [show strcmpText (asChars s) s = (rowText (asChars s) == some s) from rfl, rowText_chars]; simp,
    by simp [strcmpText, rowText_text],
    by simp [strcmpText, rowText_chars],
    by simp [strcmpText, rowText],
    by simp [strcmpText, rowText],
    by simp [strcmpText, rowText],
    by simp [strcmpText, num, rowText],
    by simp only [strcmpiText, rowText_text]; decide,
    by simp [recursion_exact, scan, rowText]⟩

/-- Exact `defaults = {'drawing_version', 1}` in `cross_multiplier_init.m` at `6989d899e`. -/
def defaults : Args := [("drawing_version", num 1)]

def read (a : Args) (k : String) : Value :=
  getVar k (pack (("defaults", pack defaults) :: a))

/-- Raw evaluated values forwarded by SID71's mask callback in exact order. -/
structure Raw where
  streams : Value
  aggregation : Value
  bitWidthIn : Value
  binaryPointIn : Value
  bitWidthOut : Value
  binaryPointOut : Value
  multLatency : Value
  addLatency : Value
  overflow : Value
  quantisation : Value
  convLatency : Value

def load (a : Args) : Raw :=
  ⟨read a "streams", read a "aggregation", read a "bit_width_in", read a "binary_point_in",
   read a "bit_width_out", read a "binary_point_out", read a "mult_latency", read a "add_latency",
   read a "overflow", read a "quantisation", read a "conv_latency"⟩

def callback (r : Raw) : Args :=
  [("streams", r.streams), ("aggregation", r.aggregation),
   ("bit_width_in", r.bitWidthIn), ("binary_point_in", r.binaryPointIn),
   ("bit_width_out", r.bitWidthOut), ("binary_point_out", r.binaryPointOut),
   ("mult_latency", r.multLatency), ("add_latency", r.addLatency),
   ("overflow", r.overflow), ("quantisation", r.quantisation),
   ("conv_latency", r.convLatency)]

def saved : Raw :=
  ⟨num 0, num 2, num 4, num 3, num 9, num 6, num 2, num 1,
   .text "Wrap", .text "Truncate", num 0⟩

def stateKey (a : Args) : Args := ("defaults", pack defaults) :: a

private theorem scan_args_cons (k q key : String) (v : Value) (rest : Args) :
    scan k ((serialize ((key, v) :: rest)).map fun x => (x, getVar q x)) =
      if key = k then some (v, getVar q v)
      else scan k ((serialize rest).map fun x => (x, getVar q x)) := by
  simp [serialize, scan_exact]

private theorem scan_args_nil (k q : String) :
    scan k ((serialize []).map fun x => (x, getVar q x)) = none := rfl

theorem callback_order_exact (r : Raw) :
    callback r =
      [("streams", r.streams), ("aggregation", r.aggregation),
       ("bit_width_in", r.bitWidthIn), ("binary_point_in", r.binaryPointIn),
       ("bit_width_out", r.bitWidthOut), ("binary_point_out", r.binaryPointOut),
       ("mult_latency", r.multLatency), ("add_latency", r.addLatency),
       ("overflow", r.overflow), ("quantisation", r.quantisation),
       ("conv_latency", r.convLatency)] ∧
    (callback r).map Prod.fst = maskParameterNames ∧
    load (callback r) = r := by
  refine ⟨rfl, rfl, ?_⟩
  cases r
  simp +decide only [load, read, pack, callback, recursion_exact, scan_args_cons, ↓reduceIte]

theorem defaults_exact :
    defaults = [("drawing_version", num 1)] ∧
    read [] "drawing_version" = num 1 ∧
    load [] = ⟨missing, missing, missing, missing, missing, missing,
               missing, missing, missing, missing, missing⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · simp +decide only [read, pack, defaults, recursion_exact, scan_args_cons, scan_args_nil,
      Option.map_some, Option.getD_some, ↓reduceIte]
  · simp +decide only [load, read, pack, defaults, recursion_exact, scan_args_cons, scan_args_nil,
      Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, ↓reduceIte]

theorem double_widening_exact (k : Class) (z : Int) (hk : k ≠ .logical) :
    doubleScalar (.numeric k [1,1] false [real z]) = some z ∧
    integer (.numeric k [1,1] false [real z]) = some z ∧
    doubleScalar (.numeric .logical [1,1] false [real 1]) = some 1 ∧
    integer (.numeric .logical [1,1] false [real 1]) = none ∧
    doubleScalar (.numeric .double [1,1] false [(.finite (3 / 2), .finite 0)]) = none ∧
    doubleScalar (.numeric .double [1,1] false [(.finite 1, .finite 1)]) = none := by
  refine ⟨by simp [doubleScalar, real], by simp [integer, real, hk],
    by simp [doubleScalar, real], by simp [integer, real],
    by simp only [doubleScalar]; decide +kernel,
    by simp [doubleScalar]⟩

/-- `reuse_block.m` parameter update semantics: `.reuse` applies `updates` on
top of `existing`, preserving every omitted parameter; `.create` and `.replace`
apply `updates` on top of fresh library defaults `refDefaults`. -/
def reuseParams (action : Action) (existing refDefaults : String → String)
    (updates : List (String × String)) (k : String) : String :=
  match action with
  | .reuse _ => (updates.reverse.lookup k).getD (existing k)
  | .create | .replace _ => (updates.reverse.lookup k).getD (refDefaults k)
  | .conflict => existing k

theorem reuse_preserves_omitted (id : Nat) (existing refDefaults : String → String)
    (updates : List (String × String)) (k : String)
    (h : k ∉ updates.map Prod.fst) :
    reuseParams (.reuse id) existing refDefaults updates k = existing k := by
  have hl : updates.reverse.lookup k = none := by
    simp at h
    simp [List.lookup_eq_none_iff]
    rintro _ v hh rfl
    exact h v hh
  simp [reuseParams, hl]

theorem reuse_updates_explicit (id : Nat) (existing refDefaults : String → String)
    (updates : List (String × String)) (k v : String) :
    reuseParams (.reuse id) existing refDefaults (updates ++ [(k, v)]) k = v := by
  simp [reuseParams]

theorem create_or_replace_uses_ref_defaults (id : Nat) (existing refDefaults : String → String)
    (updates : List (String × String)) (k : String)
    (h : k ∉ updates.map Prod.fst) :
    reuseParams .create existing refDefaults updates k = refDefaults k ∧
    reuseParams (.replace id) existing refDefaults updates k = refDefaults k := by
  have hl : updates.reverse.lookup k = none := by
    simp at h
    simp [List.lookup_eq_none_iff]
    rintro _ v hh rfl
    exact h v hh
  simp [reuseParams, hl]

theorem reuse_direct_children_exact (p n r : String) (xs : List (String × Nat))
    (src : Nat → String) (f : Bool) :
    reuse p n r xs src f =
      (p ++ "/" ++ n.replace "/" "//", match handles p xs with
        | [] => .create
        | [i] => if (src i |>.replace "\n" " " |>.toLower) = r.toLower ∨ f then .reuse i else .replace i
        | _ => .conflict) ∧
    (∀ i, i ∈ handles p xs ↔ (p, i) ∈ xs) :=
  ⟨reuse_exact p n r xs src f, (handles_exact p xs).2.2⟩

/-- `same_state_exact.m` (used by `bus_expand_init.m`): first checks `same_state`,
then checks that `saved.parameters` has the same field count and every key
matches in both MATLAB class and `isequaln`. -/
def sameStateExact (hash : Hash) (s : Cache) (a : Args) : Bool :=
  hit hash s a &&
  decide ((s.parameters.map Prod.fst).dedup.length = a.length) &&
  a.all fun (k, v) =>
    match fields s k with
    | some prev => decide (tag prev = tag v) && isequaln prev v
    | none => false

theorem same_state_exact_contract (hash : Hash) (s : Cache) (a : Args) :
    sameStateExact hash s a = true ↔
      hit hash s a = true ∧
      (s.parameters.map Prod.fst).dedup.length = a.length ∧
      ∀ p ∈ a, ∃ prev, fields s p.1 = some prev ∧ tag prev = tag p.2 ∧ isequaln prev p.2 = true := by
  simp only [sameStateExact, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  constructor
  · rintro ⟨hh, hl, ha⟩
    refine ⟨hh, hl, fun p hp => ?_⟩
    have h := ha p hp
    cases hf : fields s p.1 with
    | none => simp [hf] at h
    | some prev =>
      simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨prev, rfl, h.1, h.2⟩
  · rintro ⟨hh, hl, ha⟩
    refine ⟨hh, hl, fun p hp => ?_⟩
    rcases ha p hp with ⟨prev, hf, ht, he⟩
    simp [hf, ht, he]

inductive ChildStep | checkMask | readArgs | validate | cacheCheck | draw | clean | save
  deriving DecidableEq, Repr

inductive BusExpandError | wrongMask | invalidOutputNum | invalidOutputWidth | busWidthOverflow
  deriving DecidableEq, Repr

inductive ChildResult (E : Type)
  | error (e : E) (steps : List ChildStep)
  | cached (steps : List ChildStep)
  | redrawn (steps : List ChildStep)
  deriving DecidableEq, Repr

/-- Exact `bus_expand_init.m` equal-division validation wired ahead of
`same_state_exact` and redraw (when called from `cross_multiplier_init.m`). -/
def busExpandInit (maskOk cacheHit : Bool) (outputNum outputWidth : Value) :
    ChildResult BusExpandError :=
  if !maskOk then .error .wrongMask [.checkMask]
  else match positive outputNum with
  | none => .error .invalidOutputNum [.checkMask, .readArgs, .validate]
  | some n =>
    match positive outputWidth with
    | none => .error .invalidOutputWidth [.checkMask, .readArgs, .validate]
    | some w =>
      if w > (maxBusBits : Int) ∨ n * w > (maxBusBits : Int) then
        .error .busWidthOverflow [.checkMask, .readArgs, .validate]
      else if cacheHit then .cached [.checkMask, .readArgs, .validate, .cacheCheck]
      else .redrawn [.checkMask, .readArgs, .validate, .cacheCheck, .draw, .clean, .save]

inductive BusCreateError | wrongMask | invalidInputNum
  deriving DecidableEq, Repr

/-- Exact `bus_create_init.m` validation wired ahead of `same_state` and redraw. -/
def busCreateInit (maskOk cacheHit : Bool) (inputNum : Value) :
    ChildResult BusCreateError :=
  if !maskOk then .error .wrongMask [.checkMask]
  else match natural inputNum with
  | none => .error .invalidInputNum [.checkMask, .readArgs, .validate]
  | some _ =>
    if cacheHit then .cached [.checkMask, .readArgs, .validate, .cacheCheck]
    else .redrawn [.checkMask, .readArgs, .validate, .cacheCheck, .draw, .clean, .save]

theorem bus_expand_validation_before_cache (cacheHit : Bool) (n w : Value) :
    (positive n = none →
      busExpandInit true cacheHit n w =
        .error .invalidOutputNum [.checkMask, .readArgs, .validate]) ∧
    (∀ nv, positive n = some nv → positive w = none →
      busExpandInit true cacheHit n w =
        .error .invalidOutputWidth [.checkMask, .readArgs, .validate]) ∧
    (∀ nv wv, positive n = some nv → positive w = some wv →
      (wv > (maxBusBits : Int) ∨ nv * wv > (maxBusBits : Int)) →
      busExpandInit true cacheHit n w =
        .error .busWidthOverflow [.checkMask, .readArgs, .validate]) := by
  refine ⟨fun hn => by simp [busExpandInit, hn],
    fun nv hn hw => by simp [busExpandInit, hn, hw],
    fun nv wv hn hw hb => by simp [busExpandInit, hn, hw, hb]⟩

theorem bus_create_validation_before_cache (cacheHit : Bool) (n : Value)
    (h : natural n = none) :
    busCreateInit true cacheHit n =
      .error .invalidInputNum [.checkMask, .readArgs, .validate] := by
  simp [busCreateInit, h]

theorem convert_of_validation_before_cache (e : Casper.ConvertOfFamily.Mask.Env)
    (s : Cache) (a : Args) (err : Casper.ConvertOfFamily.ConfigClass)
    (hm : e.mask = "convert_of")
    (hf : validate (Casper.ConvertOfFamily.Mask.load a) = .reject err) :
    Casper.ConvertOfFamily.Mask.init e s a =
      ⟨.invalid err, s, [.checkMask, .readArgs, .validateFormat]⟩ :=
  validation_before_cache e s a err hm hf

inductive ParentEvent
  | same | checkMask | munge | deleteLines | readArgs | drawSync
  | unpack | pack | convert | wireConvert | drawData | clean | save
  deriving DecidableEq, Repr

inductive ParentStatus
  | emptyError
  | cached
  | wrongMask
  | invalidStream
  | unpackError (err : BusExpandError)
  | packError (err : BusCreateError)
  | convertError (err : Casper.ConvertOfFamily.ConfigClass)
  | missingChildPort
  | redrawnSync
  | redrawnData
  deriving DecidableEq, Repr

structure ParentEnv where
  mask : String
  hash : Hash
  library : Bool
  badEmpty : String → Bool

structure ParentResult where
  status : ParentStatus
  cache : Cache
  events : List ParentEvent

def parentGuardFailed (e : ParentEnv) (a : Args) : Bool :=
  a.any fun p => p.2.size.contains 0 && e.badEmpty p.1

/-- Convert-child raw arguments produced by `cross_multiplier_init.m` lines 159--162:
`bit_width_in` and `binary_point_in` are already `double`-widened before `tostring`;
`bit_width_out`, `binary_point_out`, `overflow`, `quantisation`, and `conv_latency`
preserve their MATLAB value/class through `tostring`. -/
def convertChildRaw (wIn bpIn : Int) (r : Raw) : Casper.ConvertOfFamily.Mask.Raw :=
  ⟨num (2*wIn + 1), num (2*bpIn), r.quantisation, r.overflow,
   r.bitWidthOut, r.binaryPointOut, r.convLatency⟩

/-- Exact `cross_multiplier_init.m` control flow at `6989d899e`, including
`same_state` with `defaults = {'drawing_version', 1}`, `double(...)` widening,
and short-circuit child errors across `unpack0` (`bus_expand`), `pack0_0`
(`bus_create`), and `cvrt0_0_0_real` (`convert_of`). -/
def init (e : ParentEnv) (s : Cache) (a : Args) : ParentResult :=
  let k := stateKey a
  if parentGuardFailed e k then ⟨.emptyError, s, [.same]⟩
  else if hit e.hash s k then ⟨.cached, s, [.same]⟩
  else if e.mask ≠ "cross_multiplier" then ⟨.wrongMask, s, [.same, .checkMask]⟩
  else
    let r := load a
    let prefixEvents := [.same, .checkMask, .munge, .deleteLines, .readArgs, .drawSync]
    match doubleScalar r.streams with
    | none => ⟨.invalidStream, s, prefixEvents⟩
    | some streams =>
      if streams ≤ 0 then
        ⟨.redrawnSync, save e.hash e.library k k, prefixEvents ++ [.clean, .save]⟩
      else
        let aggVal := match doubleScalar r.aggregation with
          | some n => num n
          | none => missing
        let widthVal := match doubleScalar r.bitWidthIn with
          | some w => num (2*w)
          | none => missing
        match busExpandInit true false aggVal widthVal with
        | .error err _ => ⟨.unpackError err, s, prefixEvents ++ [.unpack]⟩
        | _ =>
          match busCreateInit true false aggVal with
          | .error err _ => ⟨.packError err, s, prefixEvents ++ [.unpack, .pack]⟩
          | _ =>
            let wIn := (doubleScalar r.bitWidthIn).getD 0
            let bpInVal : Value := match doubleScalar r.binaryPointIn with
              | some b => num (2*b)
              | none => missing
            let convRaw : Casper.ConvertOfFamily.Mask.Raw :=
              ⟨num (2*wIn + 1), bpInVal, r.quantisation, r.overflow,
               r.bitWidthOut, r.binaryPointOut, r.convLatency⟩
            match validate convRaw with
            | .reject err =>
              ⟨.convertError err, s, prefixEvents ++ [.unpack, .pack, .convert]⟩
            | .empty =>
              ⟨.missingChildPort, s, prefixEvents ++ [.unpack, .pack, .convert, .wireConvert]⟩
            | .draw _ _ _ _ =>
              ⟨.redrawnData, save e.hash e.library k k,
               prefixEvents ++ [.unpack, .pack, .convert, .wireConvert, .drawData, .clean, .save]⟩

theorem parent_cache_hit_and_version (e : ParentEnv) (s : Cache) (a : Args)
    (hg : parentGuardFailed e (stateKey a) = false) :
    (hit e.hash s (stateKey a) = true → init e s a = ⟨.cached, s, [.same]⟩) ∧
    (isequal s.version (num 3) = false → hit e.hash s (stateKey a) = false) ∧
    (encode true s.snapshot ≠ encode true (pack (stateKey a)) → hit e.hash s (stateKey a) = false) := by
  refine ⟨fun hh => by simp [init, hg, hh],
    fun hv => by simp [hit, hv],
    fun hs => by simp [hit, sameValues, hs]⟩

theorem parent_wrong_mask (e : ParentEnv) (s : Cache) (a : Args)
    (hg : parentGuardFailed e (stateKey a) = false)
    (hh : hit e.hash s (stateKey a) = false)
    (hm : e.mask ≠ "cross_multiplier") :
    init e s a = ⟨.wrongMask, s, [.same, .checkMask]⟩ := by
  simp [init, hg, hh, hm]

theorem parent_sync_only_redraw (e : ParentEnv) (s : Cache) (r : Raw) (z : Int)
    (hg : parentGuardFailed e (stateKey (callback r)) = false)
    (hh : hit e.hash s (stateKey (callback r)) = false)
    (hm : e.mask = "cross_multiplier")
    (hs : doubleScalar r.streams = some z) (hz : z ≤ 0) :
    init e s (callback r) =
      ⟨.redrawnSync, save e.hash e.library (stateKey (callback r)) (stateKey (callback r)),
       [.same, .checkMask, .munge, .deleteLines, .readArgs, .drawSync, .clean, .save]⟩ := by
  simp [init, hg, hh, hm, (callback_order_exact r).2.2, hs, hz]

/-- Short-circuit child error at `unpack0` (`bus_expand_init`): parent aborts
immediately without calling `bus_create`, `convert_of`, `clean_blocks`, or
`save_state`, leaving the parent cache untouched. -/
theorem parent_short_circuit_unpack (e : ParentEnv) (s : Cache) (r : Raw) (z : Int)
    (err : BusExpandError)
    (hg : parentGuardFailed e (stateKey (callback r)) = false)
    (hh : hit e.hash s (stateKey (callback r)) = false)
    (hm : e.mask = "cross_multiplier")
    (hs : doubleScalar r.streams = some z) (hz : 0 < z)
    (hu : busExpandInit true false
      (match doubleScalar r.aggregation with | some n => num n | none => missing)
      (match doubleScalar r.bitWidthIn with | some w => num (2*w) | none => missing) =
      .error err [.checkMask, .readArgs, .validate]) :
    init e s (callback r) =
      ⟨.unpackError err, s,
       [.same, .checkMask, .munge, .deleteLines, .readArgs, .drawSync, .unpack]⟩ ∧
    ParentEvent.pack ∉ (init e s (callback r)).events ∧
    ParentEvent.convert ∉ (init e s (callback r)).events ∧
    ParentEvent.save ∉ (init e s (callback r)).events := by
  have hle : ¬ z ≤ 0 := by omega
  have heq : init e s (callback r) =
      ⟨.unpackError err, s,
       [.same, .checkMask, .munge, .deleteLines, .readArgs, .drawSync, .unpack]⟩ := by
    simp [init, hg, hh, hm, (callback_order_exact r).2.2, hs, hle, hu]
  refine ⟨heq, ?_, ?_, ?_⟩ <;> (rw [heq]; simp only; decide)

/-- Short-circuit child error at `cvrt0_0_0_real` (`convert_of_init`): when
`unpack0` and `pack0_0` succeed and `convert_of_init` rejects a format or typed
parameter (such as `bit_width_out = logical(1)` or `bit_width_out = -1` or
`2*bit_width_in+1 > 4096`), parent aborts before `wireConvert`, `clean_blocks`,
and `save_state`. -/
theorem parent_short_circuit_convert (e : ParentEnv) (s : Cache) (r : Raw)
    (st ag wi bp : Int) (err : Casper.ConvertOfFamily.ConfigClass)
    (hg : parentGuardFailed e (stateKey (callback r)) = false)
    (hh : hit e.hash s (stateKey (callback r)) = false)
    (hm : e.mask = "cross_multiplier")
    (hst : doubleScalar r.streams = some st) (hsp : 0 < st)
    (hag : doubleScalar r.aggregation = some ag) (hap : 0 < ag)
    (hwi : doubleScalar r.bitWidthIn = some wi) (hwp : 0 < wi)
    (hbus : 2 * wi * ag ≤ (maxBusBits : Int))
    (hbp : doubleScalar r.binaryPointIn = some bp)
    (hc : validate (convertChildRaw wi bp r) = .reject err) :
    init e s (callback r) =
      ⟨.convertError err, s,
       [.same, .checkMask, .munge, .deleteLines, .readArgs, .drawSync, .unpack, .pack, .convert]⟩ ∧
    ParentEvent.clean ∉ (init e s (callback r)).events ∧
    ParentEvent.save ∉ (init e s (callback r)).events := by
  have h1 : ¬ st ≤ 0 := by omega
  have h2 : positive (num ag) = some ag := by simp [positive, integer_value, Option.filter, hap]
  have h3 : positive (num (2*wi)) = some (2*wi) := by
    simp [positive, integer_value, Option.filter, show (0 : Int) < 2*wi by omega]
  have h4 : ¬ ((2*wi : Int) > (maxBusBits : Int) ∨ ag * (2*wi) > (maxBusBits : Int)) := by
    have : ag * (2*wi) = 2*wi*ag := by ring
    have : 2*wi ≤ 2*wi*ag := by nlinarith
    omega
  have h5 : natural (num ag) = some ag := natural_value ag (by omega)
  have heq : init e s (callback r) =
      ⟨.convertError err, s,
       [.same, .checkMask, .munge, .deleteLines, .readArgs, .drawSync, .unpack, .pack, .convert]⟩ := by
    simp [init, hg, hh, hm, (callback_order_exact r).2.2, hst, h1, hag, hwi, hbp,
      busExpandInit, h2, h3, h4, busCreateInit, h5, convertChildRaw] at hc ⊢
    simp [hc]
  refine ⟨heq, ?_, ?_⟩ <;> (rw [heq]; simp only; decide)

/-- Short-circuit cleared conversion (`bit_width_out = 0`): `convert_of` clears
its subsystem and parent fails at `add_line` without `clean_blocks` or `save_state`. -/
theorem parent_short_circuit_cleared_convert (e : ParentEnv) (s : Cache) (r : Raw)
    (st ag wi bp : Int)
    (hg : parentGuardFailed e (stateKey (callback r)) = false)
    (hh : hit e.hash s (stateKey (callback r)) = false)
    (hm : e.mask = "cross_multiplier")
    (hst : doubleScalar r.streams = some st) (hsp : 0 < st)
    (hag : doubleScalar r.aggregation = some ag) (hap : 0 < ag)
    (hwi : doubleScalar r.bitWidthIn = some wi) (hwp : 0 < wi)
    (hbus : 2 * wi * ag ≤ (maxBusBits : Int))
    (hbp : doubleScalar r.binaryPointIn = some bp)
    (hwo : natural r.bitWidthOut = some 0) :
    init e s (callback r) =
      ⟨.missingChildPort, s,
       [.same, .checkMask, .munge, .deleteLines, .readArgs, .drawSync, .unpack, .pack, .convert, .wireConvert]⟩ ∧
    ParentEvent.save ∉ (init e s (callback r)).events := by
  have h1 : ¬ st ≤ 0 := by omega
  have h2 : positive (num ag) = some ag := by simp [positive, integer_value, Option.filter, hap]
  have h3 : positive (num (2*wi)) = some (2*wi) := by
    simp [positive, integer_value, Option.filter, show (0 : Int) < 2*wi by omega]
  have h4 : ¬ ((2*wi : Int) > (maxBusBits : Int) ∨ ag * (2*wi) > (maxBusBits : Int)) := by
    have : ag * (2*wi) = 2*wi*ag := by ring
    have : 2*wi ≤ 2*wi*ag := by nlinarith
    omega
  have h5 : natural (num ag) = some ag := natural_value ag (by omega)
  have h6 : natural (num (2*wi + 1)) = some (2*wi + 1) := natural_value (2*wi + 1) (by omega)
  have hval : validate (convertChildRaw wi bp r) = .empty := by
    simp [validate, convertChildRaw, h6, hwo]
  have heq : init e s (callback r) =
      ⟨.missingChildPort, s,
       [.same, .checkMask, .munge, .deleteLines, .readArgs, .drawSync, .unpack, .pack, .convert, .wireConvert]⟩ := by
    simp [init, hg, hh, hm, (callback_order_exact r).2.2, hst, h1, hag, hwi, hbp,
      busExpandInit, h2, h3, h4, busCreateInit, h5, convertChildRaw] at hval ⊢
    simp [hval]
  refine ⟨heq, ?_⟩
  rw [heq]; simp only; decide

def rawParameters (p : Parameters) : Raw :=
  ⟨num p.streams, num p.aggregation, num p.inputWidth, num p.inputPoint,
   num p.outputWidth, num p.outputPoint, num p.multLatency, num p.addLatency,
   .text p.overflow.sourceToken, .text p.quantization.sourceToken, num p.convLatency⟩

theorem parent_productive_redraw (e : ParentEnv) (s : Cache) (p : Parameters)
    (hp : Active p)
    (hg : parentGuardFailed e (stateKey (callback (rawParameters p))) = false)
    (hh : hit e.hash s (stateKey (callback (rawParameters p))) = false)
    (hm : e.mask = "cross_multiplier") :
    init e s (callback (rawParameters p)) =
      ⟨.redrawnData,
       save e.hash e.library (stateKey (callback (rawParameters p))) (stateKey (callback (rawParameters p))),
       [.same, .checkMask, .munge, .deleteLines, .readArgs, .drawSync,
        .unpack, .pack, .convert, .wireConvert, .drawData, .clean, .save]⟩ := by
  rcases hp with ⟨hst, hag, hwi, hwo, _, _, _, hv⟩
  rcases hv with ⟨_, _, hbus, _, hwi4, hwo4, hbi0, hbi1, hbo0, hbo1⟩
  have hba : (p.aggregation.toNat : Int) = p.aggregation := Int.toNat_of_nonneg (by omega)
  have hbi : (p.inputWidth.toNat : Int) = p.inputWidth := Int.toNat_of_nonneg (by omega)
  have hbus' : 2 * p.inputWidth * p.aggregation ≤ (maxBusBits : Int) := by
    have : ((2 * p.inputWidth.toNat * p.aggregation.toNat : Nat) : Int) ≤ (maxBusBits : Int) :=
      Int.ofNat_le.mpr hbus
    simpa [Parameters.toConfig, hbi, hba, Int.mul_assoc] using this
  have hwi4' : 2 * p.inputWidth + 1 ≤ 4096 := by simp only [Parameters.toConfig] at hwi4; omega
  have hwo4' : p.outputWidth ≤ 4096 := by simp only [Parameters.toConfig] at hwo4; omega
  have hbi0' : 0 ≤ p.inputPoint := hbi0
  have hbo0' : 0 ≤ p.outputPoint := hbo0
  have hbi1' : p.inputPoint ≤ p.inputWidth := by simp only [Parameters.toConfig] at hbi1; omega
  have hbo1' : p.outputPoint ≤ p.outputWidth := by simp only [Parameters.toConfig] at hbo1; omega
  have hds (z : Int) : doubleScalar (num z) = some z := by simp [doubleScalar, num, real]
  have hpos (z : Int) (hz : 0 < z) : positive (num z) = some z := by
    simp [positive, integer_value, Option.filter, hz]
  have hnat (z : Int) (hz : 0 ≤ z) : natural (num z) = some z := natural_value z hz
  have h4 : ¬ ((2*p.inputWidth : Int) > (maxBusBits : Int) ∨ p.aggregation * (2*p.inputWidth) > (maxBusBits : Int)) := by
    have : p.aggregation * (2*p.inputWidth) = 2*p.inputWidth*p.aggregation := by ring
    have : 2*p.inputWidth ≤ 2*p.inputWidth*p.aggregation := by nlinarith
    omega
  have hval : validate
      ⟨num (2*p.inputWidth + 1), num (2*p.inputPoint),
       .text p.quantization.sourceToken, .text p.overflow.sourceToken,
       num p.outputWidth, num p.outputPoint, num p.convLatency⟩ =
      .draw (2*p.inputWidth + 1) (2*p.inputPoint) p.outputWidth p.outputPoint := by
    simp only [validate,
      hnat (2*p.inputWidth + 1) (by omega), hnat p.outputWidth (by omega),
      hnat (2*p.inputPoint) (by omega), hnat p.outputPoint (by omega),
      Option.filter, show ¬((2*p.inputWidth + 1 : Int) = 0 ∨ p.outputWidth = 0) by omega,
      show ¬((2*p.inputWidth + 1 : Int) > 4096 ∨ p.outputWidth > 4096) by omega,
      show 2*p.inputPoint ≤ 2*p.inputWidth + 1 by omega, hbo1', ↓reduceIte, decide_true]
  simp only [init, hg, hh, hm, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
    (callback_order_exact _).2.2]
  simp only [rawParameters, hds, show ¬ p.streams ≤ 0 by omega, ↓reduceIte,
    busExpandInit, Bool.not_true, Bool.false_eq_true, hpos _ hag,
    hpos _ (show (0 : Int) < 2*p.inputWidth by omega), h4,
    busCreateInit, hnat p.aggregation (by omega), Option.getD_some, hval]
  rfl

end Casper.Blocks.CrossMultiplier.Mask

namespace Casper.Blocks.CrossMultiplier
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  bus (Fin c.streams) (packed (2 * c.inputWidth * c.aggregation))

/-- One packed bus per upper-triangular pair in source order. -/
def outputs (c : Config) : Ports :=
  bus (Fin (pairs c.streams).length) (packed (2 * c.outputWidth * c.aggregation))

def encode (c : Config) (x : Casper.Simulink.Stream (inputs c)) : Inputs
  | 0, _ => none
  | 1, t => some ⟨flagTy, (x t).sync.toNat⟩
  | i + 2, t => if h : i < c.streams then some ((x t).tv ⟨i, h⟩) else none

def decode (c : Config) (y : Option HW.TV × List ((Nat × Nat) × Option HW.TV)) :
    PortFrame (outputs c) :=
  ⟨fun i => Bridge.unpack ((outputs c).ty i) (y.2[i.val]?.bind Prod.snd),
    y.1.any (·.bits == 1)⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (execute c (encode c x) t)⟩

theorem spec (c : Config) :
    Spec (block c) (fun x t => decode c (specification c (encode c x) t)) :=
  fun x => funext fun t => congrArg (decode c) (complete_contract c (encode c x) t)

theorem sync (c : Config) : SyncContract (block c) c.latency := by
  refine ⟨rfl, rfl, fun x => funext fun t => ?_⟩
  change (execute c (encode c x) t).1.any (·.bits == 1) = _
  rw [sync_contract]
  by_cases h : c.latency ≤ t
  · cases he : (x (t - c.latency)).sync <;>
      simp [delaySpec, encode, shift, pulses, h, he]
  · simp [delaySpec, encode, shift, h]

end Simulink
end Casper.Blocks.CrossMultiplier
