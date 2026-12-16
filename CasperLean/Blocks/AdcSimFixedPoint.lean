import CasperLean.Blocks.AdcSimNumeric

/-!
Exact affine-lattice interpretation of adc_sim_quantize's fixed-point branch.
The stored-index interval and positive slope describe a legal real fixed-point
type. Conversion executes nearest rounding (half ties upward) and saturation.
The source's high-word and wrapping floor/ceiling probes are evaluated, not
replaced by an assumed cast-back identity. IEEE/MATLAB object representation
and code generation remain outside this rational value interpretation.
-/
namespace Casper.Blocks.AdcSim.FixedPoint

def binaryScale (exponent : Int) : Rat :=
  if 0 ≤ exponent then (2 ^ exponent.toNat : Nat)
  else 1 / (2 ^ (-exponent).toNat : Nat)

structure LaneType where
  step : Rat
  bias : Rat
  lowerIndex : Int
  upperIndex : Int
  slopeAdjustmentFactor : Rat
  binaryExponent : Int
  stepPositive : 0 < step
  indexOrder : lowerIndex ≤ upperIndex
  slopeEquation : step = slopeAdjustmentFactor * binaryScale binaryExponent

def value (lane : LaneType) (index : Int) : Rat :=
  lane.bias + lane.step * index

def lower (lane : LaneType) : Rat := value lane lane.lowerIndex
def upper (lane : LaneType) : Rat := value lane lane.upperIndex

def clipIndex (lo hi index : Int) : Int := max lo (min hi index)

theorem clipIndex_bounds (lo hi index : Int) (ordered : lo ≤ hi) :
    lo ≤ clipIndex lo hi index ∧ clipIndex lo hi index ≤ hi := by
  simp only [clipIndex]
  omega

theorem clipIndex_fixed (lo hi index : Int) (hlo : lo ≤ index) (hhi : index ≤ hi) :
    clipIndex lo hi index = index := by
  simp only [clipIndex]
  omega

theorem nearest_integer (index : Int) : Numeric.nearest (index : Rat) = index := by
  unfold Numeric.nearest
  have lo : index ≤ ((index : Rat) + 1 / 2).floor := Rat.le_floor_iff.mpr (by grind)
  have hi : ((index : Rat) + 1 / 2).floor < index + 1 :=
    Rat.floor_lt_iff.mpr (by rw [Rat.intCast_add]; grind)
  omega

/-- Numeric interpretation of fi(value, lane_type, Nearest, Saturate). -/
def cast (lane : LaneType) (input : Rat) : Rat :=
  value lane (clipIndex lane.lowerIndex lane.upperIndex
    (Numeric.nearest ((input - lane.bias) / lane.step)))

theorem value_monotone (lane : LaneType) (a b : Int) (h : a ≤ b) :
    value lane a ≤ value lane b := by
  have hi : (a : Rat) ≤ (b : Rat) := Rat.intCast_le_intCast.mpr h
  have hs : (0 : Rat) ≤ lane.step := Rat.le_of_lt lane.stepPositive
  exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left hi hs)

theorem value_bounds (lane : LaneType) (index : Int)
    (hlo : lane.lowerIndex ≤ index) (hhi : index ≤ lane.upperIndex) :
    lower lane ≤ value lane index ∧ value lane index ≤ upper lane :=
  ⟨value_monotone lane _ _ hlo, value_monotone lane _ _ hhi⟩

theorem cast_bounds (lane : LaneType) (input : Rat) :
    lower lane ≤ cast lane input ∧ cast lane input ≤ upper lane := by
  obtain ⟨lo, hi⟩ := clipIndex_bounds lane.lowerIndex lane.upperIndex
    (Numeric.nearest ((input - lane.bias) / lane.step)) lane.indexOrder
  exact value_bounds lane _ lo hi

theorem cast_represented (lane : LaneType) (index : Int)
    (hlo : lane.lowerIndex ≤ index) (hhi : index ≤ lane.upperIndex) :
    cast lane (value lane index) = value lane index := by
  have cancel : (value lane index - lane.bias) / lane.step = (index : Rat) := by
    have numerator : value lane index - lane.bias = (index : Rat) * lane.step := by
      unfold value
      grind
    rw [numerator, Rat.mul_div_cancel (Rat.ne_of_gt lane.stepPositive)]
  simp only [cast, cancel, nearest_integer, clipIndex_fixed _ _ _ hlo hhi]

def adcCode (width : Nat) (input : Rat) : Int :=
  Numeric.nearest (Numeric.clamp (Numeric.adcRail width) input)

theorem adcCode_bounds (width : Nat) (input : Rat) :
    0 ≤ adcCode width input ∧ adcCode width input ≤ (Numeric.adcRail width : Int) :=
  Numeric.nearest_integer_bounds _ _

theorem clamp_monotone (rail : Nat) (a b : Rat) (h : a ≤ b) :
    Numeric.clamp rail a ≤ Numeric.clamp rail b := by
  have hr : (0 : Rat) ≤ (rail : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  unfold Numeric.clamp
  grind

theorem adcCode_monotone (width : Nat) (a b : Rat) (h : a ≤ b) :
    adcCode width a ≤ adcCode width b := by
  have hc := clamp_monotone (Numeric.adcRail width) a b h
  apply Rat.le_floor_iff.mpr
  have hf := Rat.floor_le (Numeric.clamp (Numeric.adcRail width) a + 1 / 2)
  change ((Numeric.clamp (Numeric.adcRail width) a + 1 / 2).floor : Rat) ≤ _
  grind

def radix (width : Nat) : Int := (2 ^ width : Nat)

theorem radix_large (width : Nat) (positive : 0 < width) : 2 ≤ radix width := by
  have hp : 1 < 2 ^ width := Nat.one_lt_pow (by omega) (by decide)
  unfold radix
  omega

theorem code_below_radix (width : Nat) (_positive : 0 < width) (input : Rat) :
    0 ≤ adcCode width input ∧ adcCode width input < radix width := by
  have hb := adcCode_bounds width input
  have hp := Nat.two_pow_pos width
  unfold Numeric.adcRail radix at *
  omega

/-- Signed two-bit high word with binary point -width: floor then saturate. -/
def highWord (base : Int) (input : Rat) : Int :=
  clipIndex (-2) 1 (input / (base : Rat)).floor

/-- The low floor and ceiling words both wrap modulo the ADC radix. -/
def Probe (base : Int) (projected : Rat) (code : Int) : Prop :=
  highWord base projected = 0 ∧ projected.floor % base = code ∧ projected.ceil % base = code

instance probeDecidable (base : Int) (projected : Rat) (code : Int) :
    Decidable (Probe base projected code) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem highWord_zero_range (base : Int) (positive : 0 < base) (projected : Rat)
    (zero : highWord base projected = 0) :
    0 ≤ projected ∧ projected < (base : Rat) := by
  have floorZero : (projected / (base : Rat)).floor = 0 := by
    unfold highWord clipIndex at zero
    omega
  have denominator : (0 : Rat) < (base : Rat) := Rat.intCast_lt_intCast.mpr positive
  have lowQuotient : (0 : Rat) ≤ projected / (base : Rat) :=
    Rat.le_floor_iff.mp (show (0 : Int) ≤ (projected / (base : Rat)).floor by omega)
  have highQuotient : projected / (base : Rat) < (1 : Rat) :=
    Rat.floor_lt_iff.mp (show (projected / (base : Rat)).floor < (1 : Int) by omega)
  constructor
  · by_cases hn : projected < 0
    · have hq : projected / (base : Rat) < 0 := (Rat.div_lt_iff denominator).mpr (by simpa using hn)
      grind
    · exact Rat.not_lt.mp hn
  · have hi := (Rat.div_lt_iff denominator).mp highQuotient
    simpa using hi

/-- Soundness of the actual three probes. Width zero would be unsound because
floor 0 and ceiling 1 both wrap to zero; positive ADC widths give radix >=2. -/
theorem probe_exact (base : Int) (large : 2 ≤ base) (projected : Rat) (code : Int)
    (passed : Probe base projected code) : projected = (code : Rat) := by
  obtain ⟨hlo, hhi⟩ := highWord_zero_range base (by omega) projected passed.1
  have floorLo : (0 : Int) ≤ projected.floor := Rat.le_floor_iff.mpr (by simpa using hlo)
  have floorHi : projected.floor < base := Rat.floor_lt_iff.mpr hhi
  have floorCode : projected.floor = code := by
    simpa only [Int.emod_eq_of_lt floorLo floorHi] using passed.2.1
  have floorCeil : projected.floor ≤ projected.ceil :=
    Rat.intCast_le_intCast.mp (Rat.le_trans (Rat.floor_le projected) Rat.le_ceil)
  have ceilStep : projected.ceil ≤ projected.floor + 1 :=
    Rat.ceil_le_iff.mpr (Rat.le_of_lt (Rat.lt_floor_add_one projected))
  have ceilHi : projected.ceil ≤ base := Rat.ceil_le_iff.mpr (Rat.le_of_lt hhi)
  have ceilCode : projected.ceil = code := by
    by_cases inside : projected.ceil < base
    · simpa only [Int.emod_eq_of_lt (by omega : 0 ≤ projected.ceil) inside] using passed.2.2
    · have edge : projected.ceil = base := by omega
      have wrapped := passed.2.2
      rw [edge, Int.emod_self] at wrapped
      omega
  apply Rat.le_antisymm
  · have h := (Rat.le_ceil : projected ≤ (projected.ceil : Rat))
    simpa only [ceilCode] using h
  · have h := Rat.floor_le projected
    simpa only [floorCode] using h

/-- These integral tests are equivalent to the source's fix equality tests.
The quotient-integral test resolves rem(bias, step)=0 on a positive slope. -/
def wholeGrid (lane : LaneType) : Bool :=
  decide (lane.step = (lane.step.floor : Rat) ∧ lane.bias = (lane.bias.floor : Rat))

def unitAligned (lane : LaneType) : Bool :=
  decide (lane.slopeAdjustmentFactor = 1 ∧ lane.step ≤ 1 ∧
    lane.bias / lane.step = ((lane.bias / lane.step).floor : Rat))

def endpointProbes (width : Nat) (lane : LaneType) : Bool :=
  decide (Probe (radix width) (cast lane (adcCode width (lower lane))) (adcCode width (lower lane)) ∧
    Probe (radix width) (cast lane (adcCode width (upper lane))) (adcCode width (upper lane)))

/-- Literal control order of lane_holds_codes: classify the grid, then test
both projected endpoint codes with high, wrapped floor and wrapped ceiling. -/
def laneHoldsCodes (width : Nat) (lane : LaneType) : Bool :=
  (wholeGrid lane || unitAligned lane) && endpointProbes width lane

def quantize (width : Nat) (lane : LaneType) (raw : Rat) : Rat :=
  let code := adcCode width raw
  if laneHoldsCodes width lane then cast lane code else code

theorem value_le_iff (lane : LaneType) (a b : Int) :
    value lane a ≤ value lane b ↔ a ≤ b := by
  constructor
  · intro ordered
    by_cases h : a ≤ b
    · exact h
    · have reverse : b < a := by omega
      have numeric : (b : Rat) < (a : Rat) := Rat.intCast_lt_intCast.mpr reverse
      have scaled := (Rat.mul_lt_mul_left lane.stepPositive).mpr numeric
      unfold value at ordered
      grind
  · exact value_monotone lane a b

theorem endpoint_codes_exact (width : Nat) (positive : 0 < width) (lane : LaneType)
    (passed : endpointProbes width lane = true) :
    cast lane (adcCode width (lower lane)) = (adcCode width (lower lane) : Rat) ∧
    cast lane (adcCode width (upper lane)) = (adcCode width (upper lane) : Rat) := by
  have tests : Probe (radix width) (cast lane (adcCode width (lower lane))) (adcCode width (lower lane)) ∧
      Probe (radix width) (cast lane (adcCode width (upper lane))) (adcCode width (upper lane)) :=
    of_decide_eq_true passed
  exact ⟨probe_exact _ (radix_large width positive) _ _ tests.1,
    probe_exact _ (radix_large width positive) _ _ tests.2⟩

theorem whole_grid_integral (lane : LaneType) (whole : wholeGrid lane = true) (index : Int) :
    ∃ integer : Int, value lane index = (integer : Rat) := by
  have grid : lane.step = (lane.step.floor : Rat) ∧ lane.bias = (lane.bias.floor : Rat) :=
    of_decide_eq_true whole
  refine ⟨lane.bias.floor + lane.step.floor * index, ?_⟩
  rw [Rat.intCast_add, Rat.intCast_mul]
  exact (congrArg (fun a : Rat => a + lane.step * (index : Rat)) grid.2).trans
    (congrArg (fun b : Rat => (lane.bias.floor : Rat) + b * (index : Rat)) grid.1)

theorem adcCode_integer (width : Nat) (integer : Int) :
    adcCode width (integer : Rat) = clipIndex 0 (Numeric.adcRail width : Int) integer := by
  have railPositive : (0 : Rat) ≤ (Numeric.adcRail width : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  by_cases low : (integer : Rat) < 0
  · have lowInt : integer < 0 := Rat.intCast_lt_intCast.mp (by simpa using low)
    simp only [adcCode, Numeric.clamp, low, ↓reduceIte]
    have nearestZero := nearest_integer 0
    change Numeric.nearest 0 = _ at nearestZero ⊢
    rw [nearestZero]
    unfold clipIndex
    omega
  · by_cases high : (Numeric.adcRail width : Rat) < (integer : Rat)
    · have highInt : (Numeric.adcRail width : Int) < integer := Rat.intCast_lt_intCast.mp high
      simp only [adcCode, Numeric.clamp, low, high, ↓reduceIte]
      have nearestRail := nearest_integer (Numeric.adcRail width : Int)
      change Numeric.nearest (Numeric.adcRail width : Rat) = _ at nearestRail
      rw [nearestRail]
      unfold clipIndex
      omega
    · have loInt : 0 ≤ integer := Rat.intCast_le_intCast.mp (by simpa using Rat.not_lt.mp low)
      have hiInt : integer ≤ (Numeric.adcRail width : Int) := Rat.intCast_le_intCast.mp (Rat.not_lt.mp high)
      simp only [adcCode, Numeric.clamp, low, high, ↓reduceIte, nearest_integer,
        clipIndex_fixed _ _ _ loInt hiInt]

/-- On a whole-code grid, an interior quantized sample is the original lane
value. A clipped sample equals an endpoint code already checked by the probes. -/
theorem whole_grid_cast_preserves (width : Nat) (positive : 0 < width) (lane : LaneType)
    (whole : wholeGrid lane = true) (passed : endpointProbes width lane = true)
    (index : Int) (hlo : lane.lowerIndex ≤ index) (hhi : index ≤ lane.upperIndex) :
    cast lane (adcCode width (value lane index)) = (adcCode width (value lane index) : Rat) := by
  obtain ⟨integer, raw⟩ := whole_grid_integral lane whole index
  obtain ⟨rawLo, rawHi⟩ := value_bounds lane index hlo hhi
  have monotoneLo := adcCode_monotone width (lower lane) (value lane index) rawLo
  have monotoneHi := adcCode_monotone width (value lane index) (upper lane) rawHi
  have lowBounds := adcCode_bounds width (lower lane)
  have highBounds := adcCode_bounds width (upper lane)
  have endpoints := endpoint_codes_exact width positive lane passed
  have code : adcCode width (value lane index) = clipIndex 0 (Numeric.adcRail width : Int) integer := by
    rw [raw, adcCode_integer]
  by_cases below : integer < 0
  · have zero : adcCode width (value lane index) = 0 := by
      rw [code]
      unfold clipIndex
      omega
    have lowZero : adcCode width (lower lane) = 0 := by omega
    rw [zero, ← lowZero]
    exact endpoints.1
  · by_cases above : (Numeric.adcRail width : Int) < integer
    · have rail : adcCode width (value lane index) = (Numeric.adcRail width : Int) := by
        rw [code]
        unfold clipIndex
        omega
      have highRail : adcCode width (upper lane) = (Numeric.adcRail width : Int) := by omega
      rw [rail, ← highRail]
      exact endpoints.2
    · have unchanged : adcCode width (value lane index) = integer := by
        rw [code]
        exact clipIndex_fixed _ _ _ (by omega) (by omega)
      rw [unchanged, ← raw]
      exact cast_represented lane index hlo hhi

/-- A unit-aligned binary slope no larger than one has a positive integral
reciprocal. This follows from the actual slope metadata, not a code identity. -/
theorem unit_integer_reciprocal (lane : LaneType) (unitGrid : unitAligned lane = true) :
    ∃ denominator : Int, 0 < denominator ∧ lane.step * (denominator : Rat) = 1 := by
  have grid : lane.slopeAdjustmentFactor = 1 ∧ lane.step ≤ 1 ∧
      lane.bias / lane.step = ((lane.bias / lane.step).floor : Rat) := of_decide_eq_true unitGrid
  by_cases nonnegative : 0 ≤ lane.binaryExponent
  · have step : lane.step = (2 ^ lane.binaryExponent.toNat : Nat) := by
      simpa only [binaryScale, nonnegative, ↓reduceIte, grid.1, Rat.one_mul] using lane.slopeEquation
    have atLeast : (1 : Rat) ≤ lane.step := by
      rw [step]
      exact Rat.natCast_le_natCast.mpr (Nat.one_le_pow _ 2 (by decide))
    have one : lane.step = 1 := Rat.le_antisymm grid.2.1 atLeast
    exact ⟨1, by decide, by change lane.step * (1 : Rat) = 1; rw [one, Rat.mul_one]⟩
  · have step : lane.step = 1 / (2 ^ (-lane.binaryExponent).toNat : Nat) := by
      simpa only [binaryScale, nonnegative, ↓reduceIte, grid.1, Rat.one_mul] using lane.slopeEquation
    have positiveDen : (0 : Rat) < (2 ^ (-lane.binaryExponent).toNat : Nat) :=
      Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos _)
    refine ⟨(2 ^ (-lane.binaryExponent).toNat : Nat), by have := Nat.two_pow_pos (-lane.binaryExponent).toNat; omega, ?_⟩
    change lane.step * (2 ^ (-lane.binaryExponent).toNat : Nat) = 1
    rw [step, Rat.div_mul_cancel (Rat.ne_of_gt positiveDen)]

/-- Every integer is on a unit-aligned lane's infinite affine lattice. Finite
stored-index rails are checked separately below. -/
theorem unit_integer_on_grid (lane : LaneType) (unitGrid : unitAligned lane = true) (code : Int) :
    ∃ index : Int, value lane index = (code : Rat) := by
  have grid : lane.slopeAdjustmentFactor = 1 ∧ lane.step ≤ 1 ∧
      lane.bias / lane.step = ((lane.bias / lane.step).floor : Rat) := of_decide_eq_true unitGrid
  obtain ⟨denominator, _, inverse⟩ := unit_integer_reciprocal lane unitGrid
  have biasIndex : lane.step * ((lane.bias / lane.step).floor : Rat) = lane.bias := by
    rw [← grid.2.2, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt lane.stepPositive)]
  refine ⟨code * denominator - (lane.bias / lane.step).floor, ?_⟩
  unfold value
  rw [Rat.intCast_sub, Rat.intCast_mul]
  grind

/-- Endpoint probes certify that all monotone quantized codes fit within the
lane rails; unit alignment supplies exact lattice representability. -/
theorem unit_grid_cast_preserves (width : Nat) (positive : 0 < width) (lane : LaneType)
    (unitGrid : unitAligned lane = true) (passed : endpointProbes width lane = true)
    (index : Int) (hlo : lane.lowerIndex ≤ index) (hhi : index ≤ lane.upperIndex) :
    cast lane (adcCode width (value lane index)) = (adcCode width (value lane index) : Rat) := by
  obtain ⟨rawLo, rawHi⟩ := value_bounds lane index hlo hhi
  have monotoneLo := adcCode_monotone width (lower lane) (value lane index) rawLo
  have monotoneHi := adcCode_monotone width (value lane index) (upper lane) rawHi
  obtain ⟨exactLo, exactHi⟩ := endpoint_codes_exact width positive lane passed
  have loBounds := cast_bounds lane (adcCode width (lower lane))
  have hiBounds := cast_bounds lane (adcCode width (upper lane))
  rw [exactLo] at loBounds
  rw [exactHi] at hiBounds
  have codeLo : lower lane ≤ (adcCode width (value lane index) : Rat) :=
    Rat.le_trans loBounds.1 (Rat.intCast_le_intCast.mpr monotoneLo)
  have codeHi : (adcCode width (value lane index) : Rat) ≤ upper lane :=
    Rat.le_trans (Rat.intCast_le_intCast.mpr monotoneHi) hiBounds.2
  obtain ⟨stored, represented⟩ := unit_integer_on_grid lane unitGrid (adcCode width (value lane index))
  rw [← represented] at codeLo codeHi ⊢
  exact cast_represented lane stored ((value_le_iff lane _ _).mp codeLo) ((value_le_iff lane _ _).mp codeHi)

/-- The optional cast-back preserves the ADC intermediate for every legal lane
sample. Neither branch assumes the produced value or projection is correct. -/
theorem quantize_preserves_code (width : Nat) (positive : 0 < width) (lane : LaneType)
    (index : Int) (hlo : lane.lowerIndex ≤ index) (hhi : index ≤ lane.upperIndex) :
    quantize width lane (value lane index) = (adcCode width (value lane index) : Rat) := by
  unfold quantize
  split
  · rename_i accepted
    have guard : (wholeGrid lane = true ∨ unitAligned lane = true) ∧ endpointProbes width lane = true := by
      simpa only [laneHoldsCodes, Bool.and_eq_true, Bool.or_eq_true] using accepted
    rcases guard.1 with whole | unitGrid
    · exact whole_grid_cast_preserves width positive lane whole guard.2 index hlo hhi
    · exact unit_grid_cast_preserves width positive lane unitGrid guard.2 index hlo hhi
  · rfl

theorem final_integer_contract (width : Nat) (positive : 0 < width) (lane : LaneType)
    (index : Int) (hlo : lane.lowerIndex ≤ index) (hhi : index ≤ lane.upperIndex) :
    ∃ code : Int, 0 ≤ code ∧ code < radix width ∧
      quantize width lane (value lane index) = (code : Rat) := by
  obtain ⟨lo, hi⟩ := code_below_radix width positive (value lane index)
  exact ⟨_, lo, hi, quantize_preserves_code width positive lane index hlo hhi⟩

/-- MATLAB fix truncates toward zero; rem uses that truncated quotient. -/
def truncate (input : Rat) : Int := if input < 0 then input.ceil else input.floor

def remainder (input step : Rat) : Rat := input - step * (truncate (input / step) : Rat)

theorem truncate_integer (integer : Int) : truncate (integer : Rat) = integer := by
  unfold truncate
  split <;> simp only [Rat.floor_intCast, Rat.ceil_intCast]

theorem integral_floor_iff_truncate (input : Rat) :
    input = (input.floor : Rat) ↔ input = (truncate input : Rat) := by
  constructor
  · intro h
    have truncated : truncate input = input.floor :=
      (congrArg truncate h).trans (truncate_integer _)
    exact h.trans (congrArg (fun i : Int => (i : Rat)) truncated.symm)
  · intro h
    have floored : input.floor = truncate input :=
      (congrArg Rat.floor h).trans (Rat.floor_intCast _)
    exact h.trans (congrArg (fun i : Int => (i : Rat)) floored.symm)

theorem remainder_zero_iff (input step : Rat) (positive : 0 < step) :
    remainder input step = 0 ↔ input / step = ((input / step).floor : Rat) := by
  rw [integral_floor_iff_truncate]
  constructor
  · intro zero
    have multiple : input = (truncate (input / step) : Rat) * step := by
      unfold remainder at zero
      grind
    rw [multiple, Rat.mul_div_cancel (Rat.ne_of_gt positive)]
    rw [truncate_integer]
  · intro integral
    have canceled := Rat.div_mul_cancel (a := input) (Rat.ne_of_gt positive)
    unfold remainder
    grind

/-- The unsigned fixed-point intermediate rounds before saturating. -/
def sourceAdcCode (width : Nat) (input : Rat) : Int :=
  clipIndex 0 (Numeric.adcRail width : Int) (Numeric.nearest input)

/-- Integral rails make round-then-saturate equal clamp-then-round, including
negative inputs and half ties. This connects the public numeric adapter to fi. -/
theorem adc_intermediate_source_equivalence (width : Nat) (input : Rat) :
    sourceAdcCode width input = adcCode width input := by
  by_cases below : input < 0
  · have rounded : Numeric.nearest input < (1 : Int) := by
      apply Rat.floor_lt_iff.mpr
      change input + 1 / 2 < (1 : Rat)
      grind
    have clipped : clipIndex 0 (Numeric.adcRail width : Int) (Numeric.nearest input) = 0 := by
      unfold clipIndex
      omega
    simp only [sourceAdcCode, clipped, adcCode, Numeric.clamp, below, ↓reduceIte]
    exact (nearest_integer 0).symm
  · by_cases above : (Numeric.adcRail width : Rat) < input
    · have rounded : (Numeric.adcRail width : Int) ≤ Numeric.nearest input := by
        apply Rat.le_floor_iff.mpr
        change (Numeric.adcRail width : Rat) ≤ input + 1 / 2
        grind
      have clipped : clipIndex 0 (Numeric.adcRail width : Int) (Numeric.nearest input) =
          (Numeric.adcRail width : Int) := by
        unfold clipIndex
        omega
      simp only [sourceAdcCode, clipped, adcCode, Numeric.clamp, below, above, ↓reduceIte]
      exact (nearest_integer (Numeric.adcRail width : Int)).symm
    · have bounds := Numeric.nearest_integer_bounds (Numeric.adcRail width) input
      simp only [Numeric.clamp, below, above, ↓reduceIte] at bounds
      simp only [sourceAdcCode, adcCode, Numeric.clamp, below, above, ↓reduceIte,
        clipIndex_fixed _ _ _ bounds.1 bounds.2]

/-- Literal predicates of lane_holds_codes, before equivalent integral tests. -/
def sourceWholeGrid (lane : LaneType) : Bool :=
  decide (lane.step = (truncate lane.step : Rat) ∧ lane.bias = (truncate lane.bias : Rat))

def sourceUnitAligned (lane : LaneType) : Bool :=
  decide (lane.slopeAdjustmentFactor = 1 ∧ lane.step ≤ 1 ∧ remainder lane.bias lane.step = 0)

def sourceEndpointProbes (width : Nat) (lane : LaneType) : Bool :=
  decide (Probe (radix width) (cast lane (sourceAdcCode width (lower lane))) (sourceAdcCode width (lower lane)) ∧
    Probe (radix width) (cast lane (sourceAdcCode width (upper lane))) (sourceAdcCode width (upper lane)))

def sourceLaneHoldsCodes (width : Nat) (lane : LaneType) : Bool :=
  (sourceWholeGrid lane || sourceUnitAligned lane) && sourceEndpointProbes width lane

theorem whole_guard_source_equivalence (lane : LaneType) : wholeGrid lane = sourceWholeGrid lane := by
  simp only [wholeGrid, sourceWholeGrid, integral_floor_iff_truncate]

theorem unit_guard_source_equivalence (lane : LaneType) : unitAligned lane = sourceUnitAligned lane := by
  simp only [unitAligned, sourceUnitAligned, remainder_zero_iff _ _ lane.stepPositive]

theorem endpoint_source_equivalence (width : Nat) (lane : LaneType) :
    endpointProbes width lane = sourceEndpointProbes width lane := by
  simp only [endpointProbes, sourceEndpointProbes, adc_intermediate_source_equivalence]

theorem guard_source_equivalence (width : Nat) (lane : LaneType) :
    laneHoldsCodes width lane = sourceLaneHoldsCodes width lane := by
  simp only [laneHoldsCodes, sourceLaneHoldsCodes, whole_guard_source_equivalence,
    unit_guard_source_equivalence, endpoint_source_equivalence]

def sourceQuantize (width : Nat) (lane : LaneType) (raw : Rat) : Rat :=
  let code := sourceAdcCode width raw
  if sourceLaneHoldsCodes width lane then cast lane code else code

theorem source_quantize_contract (width : Nat) (lane : LaneType) (raw : Rat) :
    sourceQuantize width lane raw = quantize width lane raw := by
  simp only [sourceQuantize, quantize, guard_source_equivalence, adc_intermediate_source_equivalence]

theorem source_final_integer_contract (width : Nat) (positive : 0 < width) (lane : LaneType)
    (index : Int) (hlo : lane.lowerIndex ≤ index) (hhi : index ≤ lane.upperIndex) :
    ∃ code : Int, 0 ≤ code ∧ code < radix width ∧
      sourceQuantize width lane (value lane index) = (code : Rat) := by
  rw [source_quantize_contract]
  exact final_integer_contract width positive lane index hlo hhi

/-- The source regression's unsigned 12-bit lane with slope three. -/
def wholeLane : LaneType :=
  { step := 3, bias := 0, lowerIndex := 0, upperIndex := 4095,
    slopeAdjustmentFactor := 3 / 2, binaryExponent := 1,
    stepPositive := by decide +kernel, indexOrder := by decide,
    slopeEquation := by decide +kernel }

/-- A unit-aligned fractional lane wide enough to retain every 8-bit code. -/
def unitLane : LaneType :=
  { step := 1 / 8, bias := 0, lowerIndex := 0, upperIndex := 4095,
    slopeAdjustmentFactor := 1, binaryExponent := -3,
    stepPositive := by decide +kernel, indexOrder := by decide,
    slopeEquation := by decide +kernel }

/-- Although unit-aligned, this lane cannot represent the clipped top code.
Its lower rail is 255.25, whose floor and wrapping ceiling probes disagree. -/
def biasedFractionLane : LaneType :=
  { step := 1 / 4, bias := 1021 / 4, lowerIndex := 0, upperIndex := 3,
    slopeAdjustmentFactor := 1, binaryExponent := -2,
    stepPositive := by decide +kernel, indexOrder := by decide,
    slopeEquation := by decide +kernel }

/-- Slope 0.75 is neither a whole-code grid nor a unit-aligned binary grid. -/
def nonalignedLane : LaneType :=
  { step := 3 / 4, bias := 0, lowerIndex := 0, upperIndex := 255,
    slopeAdjustmentFactor := 3 / 2, binaryExponent := -1,
    stepPositive := by decide +kernel, indexOrder := by decide,
    slopeEquation := by decide +kernel }

theorem whole_grid_nonvacuous :
    sourceWholeGrid wholeLane = true ∧ sourceLaneHoldsCodes 8 wholeLane = true ∧
    sourceQuantize 8 wholeLane (value wholeLane 100) = 255 := by
  decide +kernel

theorem unit_grid_nonvacuous :
    sourceUnitAligned unitLane = true ∧ sourceLaneHoldsCodes 8 unitLane = true ∧
    sourceQuantize 8 unitLane (value unitLane 60) = 8 := by
  decide +kernel

theorem biased_endpoint_fallback :
    sourceUnitAligned biasedFractionLane = true ∧
    sourceEndpointProbes 8 biasedFractionLane = false ∧
    sourceLaneHoldsCodes 8 biasedFractionLane = false ∧
    sourceQuantize 8 biasedFractionLane (value biasedFractionLane 0) = 255 := by
  decide +kernel

theorem nonaligned_grid_fallback :
    sourceWholeGrid nonalignedLane = false ∧ sourceUnitAligned nonalignedLane = false ∧
    sourceLaneHoldsCodes 8 nonalignedLane = false ∧
    sourceQuantize 8 nonalignedLane (value nonalignedLane 1) = 1 := by
  decide +kernel

end Casper.Blocks.AdcSim.FixedPoint
