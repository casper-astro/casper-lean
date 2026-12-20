import CasperLean.Core.Ports
import CasperLean.Blocks.PfbFirRealConfig
import CasperLean.Blocks.PfbFirRealSource
import CasperLean.Blocks.PfbFirRealNumeric
import CasperLean.Blocks.PfbFirRealClocks
import CasperLean.Blocks.PfbFirRouting
import CasperLean.Blocks.FirstTapDelay

/-!
# Complete represented real PFB FIR circuit

The executable composition contains the actual finite BRAM rings (`T ≥ 2`),
coefficient counter/ROM pipelines, recursive bit concatenation and LSB slices,
full signed multipliers, wrapping adjacent-pair tree (`T ≥ 2`) or 0-stage
singleton bypass (`T = 1`, `CASPER-220`), and final converter registers with
independent `conv_latency` (`CASPER-409`) and growth-aware rounding (`CASPER-065`).
The independent contract identifies input clocks, encoded ROM indices, exact
integer sums and interval/tie rounding. No child refinement is assumed.

Physical input widths remain independent of the mask's binary-point metadata.
All clocks accept data; optional origins are ghost identities, not valid ports.
The primitive interpretation has zero startup words and countdown sync reload.
This is a represented circuit, not a claim about Netlist.run or vendor execution.
-/
namespace Casper.PfbFirReal

open CasperLean.LastTap

abbrev Pol (c : Config) := Fin c.pols
abbrev Lane (c : Config) := Fin c.lanes

structure Coefficients (c : Config) where
  idealDenominator : Nat
  denominator_positive : 0 < idealDenominator
  idealNumerator : Nat → Int
  encoded : Nat → BitVec c.coeffBits

def coefficientIndex (c : Config) (lane tap phase : Nat) : Nat :=
  tap * c.samples + phase * c.lanes + lane

/-- One-based `cs` of `pfb_coeff_gen_calc.m` line 52 for one-based ROM `a`
and zero-based input `nput`: `cs = (a-1)*2^PFBSize + 1 + nput`. -/
def matlabCoeffStart (c : Config) (a nput : Nat) : Nat :=
  (a - 1) * 2 ^ c.raw.pfbSize.toNat + 1 + nput

/-- One-based `ce` of line 53: `ce = (a-1)*2^PFBSize + 2^PFBSize`. -/
def matlabCoeffEnd (c : Config) (a : Nat) : Nat :=
  (a - 1) * 2 ^ c.raw.pfbSize.toNat + 2 ^ c.raw.pfbSize.toNat

/-- `coefficientIndex` is the zero-based form of the `q`-th (zero-based) element
of the MATLAB range `cs : 2^n_inputs : ce` for ROM `a = tap+1`. -/
theorem coefficientIndex_matlab (c : Config) (lane tap phase : Nat) :
    coefficientIndex c lane tap phase =
      matlabCoeffStart c (tap + 1) lane + phase * 2 ^ c.raw.nInputs.toNat - 1 := by
  simp only [coefficientIndex, matlabCoeffStart, Config.samples, Config.lanes,
    Nat.add_sub_cancel]
  omega

theorem coefficient_offset_lt (c : Config) {lane phase : Nat}
    (hl : lane < c.lanes) (hp : phase < c.phases) :
    phase * c.lanes + lane < c.samples := by
  have h := Nat.mul_le_mul_right c.lanes (show phase + 1 ≤ c.phases by omega)
  rw [c.samples_partition]
  simp only [Nat.add_mul, Nat.one_mul] at h
  omega

/-- Every selected one-based MATLAB index lies in `[cs, ce]`, so the source
colon range has an element for each coefficient phase. -/
theorem coefficientIndex_matlab_range (c : Config) {lane tap phase : Nat}
    (hl : lane < c.lanes) (hp : phase < c.phases) :
    matlabCoeffStart c (tap + 1) lane ≤ coefficientIndex c lane tap phase + 1 ∧
    coefficientIndex c lane tap phase + 1 ≤ matlabCoeffEnd c (tap + 1) := by
  have h := coefficient_offset_lt c hl hp
  simp only [coefficientIndex, matlabCoeffStart, matlabCoeffEnd, Nat.add_sub_cancel]
  simp only [Config.samples] at h ⊢
  omega

theorem coefficientIndex_lt (c : Config) {lane tap phase : Nat}
    (hl : lane < c.lanes) (hp : phase < c.phases) (ht : tap < c.taps) :
    coefficientIndex c lane tap phase < c.taps * c.samples := by
  have h1 := coefficient_offset_lt c hl hp
  have h2 := Nat.mul_le_mul_right c.samples (show tap + 1 ≤ c.taps by omega)
  simp only [Nat.add_mul, Nat.one_mul] at h2
  unfold coefficientIndex
  omega

theorem coefficientIndex_decompose (c : Config) {lane tap phase : Nat}
    (hl : lane < c.lanes) (hp : phase < c.phases) :
    coefficientIndex c lane tap phase / c.samples = tap ∧
    coefficientIndex c lane tap phase % c.samples / c.lanes = phase ∧
    coefficientIndex c lane tap phase % c.samples % c.lanes = lane := by
  have hL := c.lanes_positive
  have hin := coefficient_offset_lt c hl hp
  have hN : 0 < c.samples := by omega
  have e : coefficientIndex c lane tap phase = (phase * c.lanes + lane) + c.samples * tap := by
    unfold coefficientIndex
    rw [Nat.mul_comm c.samples tap]
    omega
  have ex : phase * c.lanes + lane = lane + c.lanes * phase := by
    rw [Nat.mul_comm c.lanes phase]
    omega
  have hmod : coefficientIndex c lane tap phase % c.samples = phase * c.lanes + lane := by
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hin]
  refine ⟨?_, ?_, ?_⟩
  · rw [e, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hin, Nat.zero_add]
  · rw [hmod, ex, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hl, Nat.zero_add]
  · rw [hmod, ex, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

/-- Distinct (lane, tap, phase) triples address distinct coefficient entries. -/
theorem coefficientIndex_injective (c : Config) {lane₁ tap₁ phase₁ lane₂ tap₂ phase₂ : Nat}
    (hl₁ : lane₁ < c.lanes) (hp₁ : phase₁ < c.phases)
    (hl₂ : lane₂ < c.lanes) (hp₂ : phase₂ < c.phases)
    (h : coefficientIndex c lane₁ tap₁ phase₁ = coefficientIndex c lane₂ tap₂ phase₂) :
    lane₁ = lane₂ ∧ tap₁ = tap₂ ∧ phase₁ = phase₂ := by
  have d₁ := coefficientIndex_decompose c (tap := tap₁) hl₁ hp₁
  have d₂ := coefficientIndex_decompose c (tap := tap₂) hl₂ hp₂
  rw [h] at d₁
  exact ⟨d₁.2.2.symm.trans d₂.2.2, d₁.1.symm.trans d₂.1, d₁.2.1.symm.trans d₂.2.1⟩

def coefficientROM (c : Config) (coeff : Coefficients c) (lane tap phase : Nat) :
    BitVec c.coeffBits := coeff.encoded (coefficientIndex c lane tap phase)

def sumAbs : Nat → (Nat → Int) → Nat
  | 0, _ => 0
  | n+1, f => (f 0).natAbs + sumAbs n (fun j => f (j+1))

def maxFirst : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => max (f 0) (maxFirst n (fun j => f (j+1)))

def maximumGainNumerator (c : Config) (coeff : Coefficients c) : Nat :=
  maxFirst c.samples (fun phase => sumAbs c.taps
    (fun tap => coeff.idealNumerator (tap*c.samples+phase)))

def gainCeiling (c : Config) (coeff : Coefficients c) : Nat :=
  (maximumGainNumerator c coeff + coeff.idealDenominator - 1) / coeff.idealDenominator

/-- Actual nonnegative result resolved from the parent's floating callback.
The finite-word contract does not assume that it bounds either coefficient
table or equals an exact-rational re-evaluation of the callback. -/
def bitGrowth (c : Config) (_coeff : Coefficients c) : Nat := c.growth

/-- Exact rational diagnostic: max(0,ceil(log2(ideal row-sum gain))). -/
def idealBitGrowth (c : Config) (coeff : Coefficients c) : Nat :=
  Tree.ceilDepth (gainCeiling c coeff)

theorem growth_minimal (c : Config) (coeff : Coefficients c) :
    gainCeiling c coeff ≤ 2 ^ idealBitGrowth c coeff ∧
      ∀ k, gainCeiling c coeff ≤ 2 ^ k → idealBitGrowth c coeff ≤ k :=
  Tree.ceilDepth_minimum _

theorem gain_headroom_and_minimum (c : Config) (coeff : Coefficients c) :
    maximumGainNumerator c coeff ≤ coeff.idealDenominator * 2 ^ idealBitGrowth c coeff ∧
    ∀ k, maximumGainNumerator c coeff ≤ coeff.idealDenominator * 2 ^ k → idealBitGrowth c coeff ≤ k :=
  Casper.PfbFir.Numeric.ratio_growth_minimum _ _ coeff.denominator_positive

theorem resolved_gain_headroom (c : Config) (coeff : Coefficients c)
    (headroom : idealBitGrowth c coeff ≤ bitGrowth c coeff) :
    maximumGainNumerator c coeff ≤ coeff.idealDenominator * 2 ^ bitGrowth c coeff :=
  (Casper.PfbFir.Numeric.ratio_growth_le_iff _ _ _ coeff.denominator_positive).1 headroom

/-- Serial source data-delay children, executed as register arrays. -/
def dataCascade (front spacing : Nat) (zero : α) (input : Nat → α) : Nat → Nat → α
  | 0 => Pipeline.delay front zero input
  | n+1 => Pipeline.delay spacing zero (dataCascade front spacing zero input n)

theorem dataCascade_delay (front spacing stages : Nat) (zero : α) (input : Nat → α) :
    dataCascade front spacing zero input stages =
      Pipeline.delay (front + stages*spacing) zero input := by
  induction stages with
  | zero => simp [dataCascade]
  | succ stages ih =>
    funext t
    simp only [dataCascade, ih, Pipeline.delay_add]
    congr 1
    simp only [Nat.add_mul, Nat.one_mul]
    omega

theorem dataCascade_closed (front spacing stages : Nat) (zero : α)
    (input : Nat → α) (t : Nat) :
    dataCascade front spacing zero input stages t =
      if front + stages*spacing ≤ t then input (t-(front+stages*spacing)) else zero := by
  rw [dataCascade_delay, Pipeline.delay_eq]

theorem dataCascade_state_transition (d : Nat) (x : Nat → α) (t : Nat) :
    Pipeline.states d x (t+1) = Pipeline.shift (Pipeline.states d x t) (x t) := rfl

/-- Actual accepted read-before-write ring-memory child, including the BRAM
output pipeline, rather than an unexplained FIR-delay hypothesis. -/
def memoryCascade (c : Config) (zero : α) (input : Nat → α) : Nat → Nat → α
  | 0 => Pipeline.delay c.front zero input
  | n+1 => Casper.FirstTap.BramDelay.physical (c.spacing-c.bram) c.bram zero
      (memoryCascade c zero input n)

theorem memory_child_delay (c : Config) (hmulti : 2 ≤ c.taps) (zero : α) (input : Nat → α) :
    Casper.FirstTap.BramDelay.physical (c.spacing-c.bram) c.bram zero input =
      Pipeline.delay c.spacing zero input := by
  funext t
  rw [Casper.FirstTap.BramDelay.physical_closed, Pipeline.delay_eq]
  have h := c.memory_domain hmulti
  have e : c.spacing-c.bram+c.bram = c.spacing := by omega
  rw [e]

theorem memoryCascade_eq (c : Config) (hmulti : 2 ≤ c.taps) (zero : α)
    (input : Nat → α) (stages : Nat) :
    memoryCascade c zero input stages = dataCascade c.front c.spacing zero input stages := by
  induction stages with
  | zero => rfl
  | succ stages ih => simp only [memoryCascade, dataCascade, ih, memory_child_delay c hmulti]

/-- Stage-bounded equivalence holds for EVERY `Config`, including `T = 1`
(where `stage = 0` uses only the front delay and instantiates no `delay_bram`). -/
theorem memoryCascade_eq_stage (c : Config) (zero : α) (input : Nat → α)
    (stage : Nat) (inside : stage < c.taps) :
    memoryCascade c zero input stage = dataCascade c.front c.spacing zero input stage := by
  cases stage with
  | zero => rfl
  | succ s => exact memoryCascade_eq c (by omega) zero input (s + 1)

structure Input (c : Config) (width : Pol c → Lane c → Nat) where
  data : (p : Pol c) → (lane : Lane c) → Nat → BitVec (width p lane)
  sync : Nat → Bool

/-- State of each nonterminal data-delay child, driven by its preceding stage. -/
def memoryState (c : Config) (zero : α) (input : Nat → α) (stage t : Nat) :
    Casper.FirstTap.BramDelay.State (c.spacing - c.bram) c.bram α :=
  Casper.FirstTap.BramDelay.stateAfter (c.spacing - c.bram) c.bram
    (memoryCascade c zero input stage) t

theorem memory_state_initial (c : Config) (zero : α) (input : Nat → α) (stage : Nat) :
    memoryState c zero input stage 0 =
      Casper.FirstTap.BramDelay.initialState (c.spacing - c.bram) c.bram :=
  Casper.FirstTap.BramDelay.stateAfter_zero _ _ _

theorem memory_state_transition (c : Config) (zero : α) (input : Nat → α) (stage t : Nat) :
    memoryState c zero input stage (t + 1) =
      Casper.FirstTap.BramDelay.transition (c.spacing - c.bram) c.bram
        (memoryState c zero input stage t) (memoryCascade c zero input stage t) :=
  Casper.FirstTap.BramDelay.stateAfter_succ _ _ _ _

theorem memory_pointer (c : Config) (zero : α) (input : Nat → α) (stage t : Nat) :
    (memoryState c zero input stage t).pointer = t % (c.spacing - c.bram) := rfl

/-- Vendor word-width domain; the mathematical execution is also total at zero. -/
def WidthLegal (c : Config) (width : Pol c → Lane c → Nat) : Prop :=
  ∀ p lane, 0 < width p lane

def coeffAt (c : Config) (coeff : Coefficients c) (sync : Nat → Bool)
    (lane tap t : Nat) : BitVec c.coeffBits :=
  Casper.PfbFir.Clock.coeffWord 0 c.bram c.fan c.phases
    (coefficientROM c coeff lane tap) sync t

structure FrontOutput (c : Config) (width : Nat) where
  data : BitVec width
  sync : Bool
  coefficients : Nat → BitVec c.coeffBits

/-- The shared polarization receives an explicit Delay; other lanes receive
the same data delay within a coefficient generator. Each lane retains identity. -/
def executeFront (c : Config) (coeff : Coefficients c) (polarization lane : Nat)
    (input : Nat → BitVec width) (sync : Nat → Bool) (t : Nat) : FrontOutput c width :=
  if polarization = 1 ∧ c.sharing then
    ⟨Pipeline.delay c.front 0 input t,
      Casper.PfbFir.Clock.coefficientSync c.bram c.fan sync t,
      fun tap => coeffAt c coeff sync lane tap t⟩
  else
    ⟨Pipeline.delay (Casper.PfbFir.Clock.coefficientLatency c.bram c.fan) 0 input t,
      Casper.PfbFir.Clock.coefficientSync c.bram c.fan sync t,
      fun tap => coeffAt c coeff sync lane tap t⟩

theorem front_topology_refines (c : Config) (coeff : Coefficients c)
    (polarization lane : Nat) (input : Nat → BitVec width) (sync : Nat → Bool) (t : Nat) :
    (executeFront c coeff polarization lane input sync t).data =
      Pipeline.delay c.front 0 input t ∧
    (executeFront c coeff polarization lane input sync t).sync =
      Casper.PfbFir.Clock.coefficientSync c.bram c.fan sync t ∧
    (executeFront c coeff polarization lane input sync t).coefficients =
      (fun tap => coeffAt c coeff sync lane tap t) := by
  unfold executeFront
  split <;> simp [Config.front, Casper.PfbFir.Clock.coefficientLatency]

/-- ROM1 is the high word. Every real tap consumes one low word and forwards
the remaining high bits combinationally; coefficients do not traverse RAM. -/
def coefficientStageWord (c : Config) (coeff : Coefficients c) (sync : Nat → Bool)
    (lane stage t : Nat) : BitVec c.coeffBits :=
  (Casper.PfbFir.Routing.packLowWords
    ((Casper.PfbFir.Routing.productBus c.taps
      (fun tap => coeffAt c coeff sync lane tap t)).drop stage)).extractLsb' 0 c.coeffBits

theorem coefficientStageWord_eq (c : Config) (coeff : Coefficients c) (sync : Nat → Bool)
    (lane stage t : Nat) (inside : stage < c.taps) :
    coefficientStageWord c coeff sync lane stage t =
      coeffAt c coeff sync lane (c.taps - 1 - stage) t :=
  Casper.PfbFir.Routing.coefficient_consumption c.taps _ stage inside

/-- Products go directly to separate adder inputs in physical stage order.
The real parent has no cumulative product bus and no product-stage reversal. -/
def treeProduct (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (p : Pol c) (lane : Lane c) (stage t : Nat) : Int :=
  Pipeline.delay c.mult 0 (fun s =>
    (fullProduct (memoryCascade c 0 (x.data p lane) stage s)
      (coefficientStageWord c coeff x.sync lane.val stage s)).toInt) t

/-- Direct signed decoding; the declared mask input width never slices data. -/
def inputCode (word : BitVec width) : Int :=
  word.toInt

theorem inputCode_eq (word : BitVec width) : inputCode word = word.toInt := by
  rfl

/-- A plausible mask-width truncator changes the represented real data word. -/
theorem physical_width_not_truncated :
    inputCode (BitVec.ofNat 4 8) = -8 ∧
      ((BitVec.ofNat 4 8).extractLsb' 0 2).toInt = 0 := by decide

/-- Independent multiplier-output specification. The data clock depends on
the physical stage; every coefficient is drawn from the common current phase. -/
def productSpec (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (p : Pol c) (lane : Lane c) (stage t : Nat) : Int :=
  if c.mult ≤ t then
    (if c.front + stage * c.spacing ≤ t - c.mult then
      inputCode (x.data p lane (t - c.mult - (c.front + stage * c.spacing)))
    else 0) *
    (Casper.PfbFir.Clock.coefficientSpec 0 c.bram c.fan c.phases
      (coefficientROM c coeff lane.val (c.taps - 1 - stage)) x.sync (t - c.mult)).toInt
  else 0

theorem treeProduct_correct (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (stage t : Nat) (inside : stage < c.taps) :
    treeProduct c coeff width x p lane stage t = productSpec c coeff width x p lane stage t := by
  simp only [treeProduct, Pipeline.delay_eq, productSpec]
  split
  · rw [fullProduct_toInt, memoryCascade_eq_stage c 0 _ stage inside, dataCascade_closed,
      coefficientStageWord_eq c coeff x.sync lane.val stage (t - c.mult) inside,
      coeffAt, Casper.PfbFir.Clock.coeffWord_contract]
    split
    · rw [inputCode_eq]
    · simp
  · rfl

def outputData (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (t : Nat) : BitVec c.outputBits :=
  Numeric.component c.adderBits c.taps c.add c.conv c.outputBits c.quantization
    c.outputShift (treeProduct c coeff width x p lane) t

def valueSpec (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (t : Nat) : BitVec c.outputBits :=
  if c.tail ≤ t then
    Casper.PfbFir.Numeric.convert c.quantization c.outputBits c.outputShift
      (Casper.PfbFir.Numeric.treeResult c.adderBits c.taps
        (Tree.sumFirst c.taps (fun stage => productSpec c coeff width x p lane stage (t - c.tail))))
  else 0

theorem outputData_correct (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c) (t : Nat) :
    outputData c coeff width x p lane t = valueSpec c coeff width x p lane t := by
  rw [outputData, Numeric.component_correct_pos _ _ _ _ _ c.taps_pos]
  simp only [valueSpec, Config.tail, Config.depth]
  by_cases started : Tree.ceilDepth c.taps * c.add + c.conv ≤ t
  · simp only [started, ↓reduceIte]
    apply congrArg (fun z => Casper.PfbFir.Numeric.convert c.quantization c.outputBits
      c.outputShift (Casper.PfbFir.Numeric.treeResult c.adderBits c.taps z))
    apply Tree.sumFirst_congr
    intro stage inside
    exact treeProduct_correct c coeff width x p lane stage _ inside
  · simp only [started, ↓reduceIte]

/-- End-to-end `CASPER-065` soundness: for every resolved configuration whose
raw rounding string parses to `mode`, `outputData` agrees identically with
conversion using `mode` (forced truncation at `outputShift ≤ 0` never drops
fractional bits). -/
theorem outputData_matches_user_rounding (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (t : Nat) (mode : Quantization) (hm : parseQuantization c.raw.quantization = some mode) :
    outputData c coeff width x p lane t =
      if c.tail ≤ t then
        Casper.PfbFir.Numeric.convert mode c.outputBits c.outputShift
          (Casper.PfbFir.Numeric.treeResult c.adderBits c.taps
            (Tree.sumFirst c.taps (fun stage => productSpec c coeff width x p lane stage (t - c.tail))))
      else 0 := by
  rw [outputData_correct]
  unfold valueSpec
  split
  · have hshift : c.outputShift = Numeric.scaleShiftInt c.productBP c.growth c.outputBits := by
      rw [c.output_shift_metadata]
      rfl
    have hq : c.quantization = Numeric.selectedQuantizationInt mode c.productBP c.growth c.outputBits := by
      unfold Config.quantization Numeric.selectedQuantizationInt
      rw [hshift]
      by_cases hs : Numeric.scaleShiftInt c.productBP c.growth c.outputBits ≤ 0
      · simp [hs]
      · simp [hs, hm]
    rw [hq, hshift]
    exact Numeric.selected_quantization_convert_eq mode c.productBP c.growth c.outputBits _
  · rfl

/-- Independent, exact numerical relation. The interval/tie relation uniquely
determines the result, including signed wrap (`T ≥ 2`), un-wrapped singleton
(`T = 1`), and all rounding modes. -/
def NumericalContract (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (t : Nat) (word : BitVec c.outputBits) : Prop :=
  if c.tail ≤ t then
    Casper.PfbFir.Numeric.Converted c.quantization c.outputBits c.outputShift
      (Casper.PfbFir.Numeric.treeResult c.adderBits c.taps
        (Tree.sumFirst c.taps (fun stage => productSpec c coeff width x p lane stage (t - c.tail)))) word
  else word = 0

theorem outputData_numerical (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c) (t : Nat) :
    NumericalContract c coeff width x p lane t (outputData c coeff width x p lane t) := by
  rw [outputData_correct]
  unfold NumericalContract valueSpec
  split
  · exact Casper.PfbFir.Numeric.convert_refines _ _ _ _
  · rfl

theorem numerical_contract_unique (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c) (t : Nat)
    (a b : BitVec c.outputBits)
    (ha : NumericalContract c coeff width x p lane t a)
    (hb : NumericalContract c coeff width x p lane t b) : a = b := by
  unfold NumericalContract at ha hb
  split at ha
  · rename_i h
    simp only [h, ↓reduceIte] at hb
    exact Casper.PfbFir.Numeric.converted_unique ha hb
  · rename_i h
    simp only [h, ↓reduceIte] at hb
    exact ha.trans hb.symm

def pathLatency (c : Config) (stage : Nat) : Nat :=
  c.front + stage * c.spacing + c.mult + c.tail

/-- Identity tags execute the same memory and register paths as their words. -/
def originCircuit (c : Config) (stage t : Nat) : Option Nat :=
  Pipeline.delay c.tail none (Pipeline.delay c.mult none
    (memoryCascade c none (fun s => some s) stage)) t

theorem origin_closed (c : Config) (stage t : Nat) (inside : stage < c.taps) :
    originCircuit c stage t =
      if pathLatency c stage ≤ t then some (t - pathLatency c stage) else none := by
  rw [originCircuit, memoryCascade_eq_stage c none _ stage inside, dataCascade_delay,
    Pipeline.delay_add, Pipeline.delay_add, Pipeline.delay_eq]
  have e : c.tail + c.mult + (c.front + stage * c.spacing) = pathLatency c stage := by
    unfold pathLatency
    omega
  rw [e]

structure Output (c : Config) where
  data : Pol c → Lane c → BitVec c.outputBits
  syncOut : Bool
  origins : Fin c.taps → Option Nat
  signed : Bool
  binaryPoint : Int

def runCircuit (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (t : Nat) : Output c :=
  ⟨fun p lane => outputData c coeff width x p lane t,
    Clock.syncOut c.bram c.fan c.spacing c.taps c.mult c.add c.conv x.sync t,
    fun stage => originCircuit c stage.val t, true, (c.outputBits : Int) - 1⟩

/-- Every `pfb_fir_real` output word lies in `[-(2^(W-1)), 2^(W-1)-1]` (`W = c.outputBits`). -/
theorem outputData_saturation_bounds (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c) (t : Nat) :
    -(2 : Int) ^ (c.outputBits - 1) ≤ ((runCircuit c coeff width x t).data p lane).toInt ∧
    ((runCircuit c coeff width x t).data p lane).toInt ≤ (2 : Int) ^ (c.outputBits - 1) - 1 :=
  Numeric.component_saturation_bounds c.adderBits c.taps c.add c.conv c.outputBits
    c.taps_pos c.output_positive c.quantization c.outputShift
    (treeProduct c coeff width x p lane) t

/-- Positive `+full_scale` saturation for `pfb_fir_real`: post-scale rounding reaching
`+2^(W-1)` clamps to `+2^(W-1) - 1` rather than wrapping to `-2^(W-1)`. -/
theorem outputData_positive_full_scale_saturates (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (t : Nat) (hfilled : c.tail ≤ t)
    (hover : (2 : Int) ^ (c.outputBits - 1) ≤
      CasperLean.LastTap.rescale c.quantization c.outputShift
        (Casper.PfbFir.Numeric.treeResult c.adderBits c.taps
          (Tree.sumFirst c.taps (fun stage => productSpec c coeff width x p lane stage (t - c.tail))))) :
    ((runCircuit c coeff width x t).data p lane).toInt = (2 : Int) ^ (c.outputBits - 1) - 1 := by
  change (outputData c coeff width x p lane t).toInt = _
  rw [outputData_correct]
  simp only [valueSpec, hfilled, ↓reduceIte]
  exact Casper.PfbFir.Numeric.convert_positive_full_scale_saturates _ c.output_positive _ _ hover

/-- All physical outputs, metadata, exact contribution identities and arbitrary
sync histories for every connected configuration (`T = 1` and `T ≥ 2`). No input
history, output behavior, child correctness, coefficient headroom or correspondence
equality is assumed. -/
theorem complete_contract (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (t : Nat) :
    (∀ p lane, NumericalContract c coeff width x p lane t ((runCircuit c coeff width x t).data p lane)) ∧
    (∀ stage : Fin c.taps, (runCircuit c coeff width x t).origins stage =
      if pathLatency c stage.val ≤ t then some (t - pathLatency c stage.val) else none) ∧
    ((runCircuit c coeff width x t).syncOut = true ↔
      Clock.SyncSpec c.bram c.fan c.spacing c.taps c.mult c.add c.conv x.sync t) ∧
    (runCircuit c coeff width x t).signed = true ∧
    (runCircuit c coeff width x t).binaryPoint = (c.outputBits : Int) - 1 := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · intro p lane
    exact outputData_numerical c coeff width x p lane t
  · intro stage
    exact origin_closed c stage.val t stage.isLt
  · exact Clock.syncOut_contract _ _ _ _ _ _ _ _ _

/-- Positive `CASPER-220` end-to-end singleton contract (`T = 1`): exact
un-wrapped full product converted with `conv` latency (independent of `add`),
and pure sync delay `front + mult + conv` without any `delay_bram` or `sync_delay`. -/
theorem complete_singleton_contract (c : Config) (h1 : c.taps = 1)
    (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (t : Nat) :
    (∀ p lane, (runCircuit c coeff width x t).data p lane =
      if c.conv ≤ t then
        Casper.PfbFir.Numeric.convert c.quantization c.outputBits c.outputShift
          (productSpec c coeff width x p lane 0 (t - c.conv))
      else 0) ∧
    (runCircuit c coeff width x t).syncOut =
      Pipeline.delay (c.mult + c.conv + Clock.coefficientLatency c.bram c.fan) false x.sync t := by
  have htail : c.tail = c.conv := by
    simp [Config.tail, Config.depth, h1, Tree.ceilDepth_small 1 (by decide)]
  refine ⟨?_, ?_⟩
  · intro p lane
    change outputData c coeff width x p lane t = _
    rw [outputData_correct]
    unfold valueSpec
    simp [htail, h1, Casper.PfbFir.Numeric.treeResult, Tree.sumFirst]
  · change Clock.syncOut c.bram c.fan c.spacing c.taps c.mult c.add c.conv x.sync t = _
    rw [h1]
    exact Clock.syncOut_singleton c.bram c.fan c.spacing c.mult c.add c.conv x.sync t

theorem event_identity_exact (c : Config) (stage t event : Nat) (inside : stage < c.taps) :
    originCircuit c stage t = some event ↔ t = event + pathLatency c stage := by
  rw [origin_closed c stage t inside]
  by_cases h : pathLatency c stage ≤ t
  · simp only [h, ↓reduceIte, Option.some.injEq]
    omega
  · simp [h]
    omega

theorem every_path_progress (c : Config) (stage : Fin c.taps) (event : Nat) :
    originCircuit c stage.val (event + pathLatency c stage.val) = some event :=
  (event_identity_exact c stage.val _ event stage.isLt).2 rfl

theorem no_path_duplication (c : Config) (stage a b event : Nat) (inside : stage < c.taps)
    (ha : originCircuit c stage a = some event)
    (hb : originCircuit c stage b = some event) : a = b := by
  exact ((event_identity_exact c stage a event inside).1 ha).trans
    ((event_identity_exact c stage b event inside).1 hb).symm

theorem path_order (c : Config) (stage a b : Nat) :
    a + pathLatency c stage < b + pathLatency c stage ↔ a < b := by omega

theorem adjacent_latency (c : Config) (stage : Nat) :
    pathLatency c (stage + 1) = pathLatency c stage + c.spacing := by
  simp only [pathLatency, Nat.add_mul, Nat.one_mul]
  omega

theorem oldest_latency (c : Config) : pathLatency c (c.taps - 1) = c.latency := rfl

theorem every_configuration_productive (c : Config) :
    ∀ event, ∀ stage : Fin c.taps, ∃ t, originCircuit c stage.val t = some event := by
  intro event stage
  exact ⟨event + pathLatency c stage.val, every_path_progress c stage event⟩

def run (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (clocks : Nat) : List (Output c) :=
  (List.range clocks).map (runCircuit c coeff width x)

theorem run_length (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (clocks : Nat) : (run c coeff width x clocks).length = clocks := by
  simp [run]

theorem finite_prefix_consistency (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (a b : Nat) (h : a ≤ b) :
    (run c coeff width x b).take a = run c coeff width x a := by
  simp [run, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-- Every physical data output is zero before even the first tap's contribution
can arrive. This bound is independent of sync history and coefficient contents;
the oldest tap's path has the additional `(taps - 1) * spacing` latency. -/
theorem output_before_first_path (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (t : Nat) (early : t < c.front + c.mult + c.tail) :
    (runCircuit c coeff width x t).data p lane = 0 := by
  change outputData c coeff width x p lane t = 0
  rw [outputData_correct]
  unfold valueSpec
  by_cases tailFilled : c.tail ≤ t
  · simp only [tailFilled, ↓reduceIte]
    have each (stage : Nat) :
        productSpec c coeff width x p lane stage (t - c.tail) = 0 := by
      unfold productSpec
      by_cases multFilled : c.mult ≤ t - c.tail
      · have beforeData : ¬ c.front + stage * c.spacing ≤ t - c.tail - c.mult := by
          omega
        simp only [multFilled, beforeData, ↓reduceIte, Int.zero_mul]
      · simp only [multFilled, ↓reduceIte]
    have productsZero : Tree.sumFirst c.taps
        (fun stage => productSpec c coeff width x p lane stage (t - c.tail)) = 0 := by
      calc
        _ = Tree.sumFirst c.taps (fun _ => 0) := by
          apply Tree.sumFirst_congr
          intro stage _
          exact each stage
        _ = 0 := Tree.sumFirst_zero _
    simp [productsZero, Casper.PfbFir.Numeric.treeResult]
  · simp [tailFilled]

end Casper.PfbFirReal

namespace Casper.PfbFirReal
namespace Simulink
open Casper.Simulink

def inputs (c : Config) (width : Pol c → Lane c → Nat) : Ports :=
  ⟨Grid c.pols c.lanes, fun i => packed (width i.1 i.2), true⟩

def outputs (c : Config) : Ports :=
  bus (Grid c.pols c.lanes) (signedTy c.outputBits ((c.outputBits : Int) - 1))

def encode (c : Config) (width : Pol c → Lane c → Nat)
    (x : Stream (inputs c width)) : Input c width :=
  ⟨fun p lane t => (x t).data (p, lane), pulses x⟩

def block (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat) :
    SimulinkBlock (inputs c width) (outputs c) :=
  ⟨fun x t =>
    let y := runCircuit c coeff width (encode c width x) t
    ⟨fun i => y.data i.1 i.2, y.syncOut⟩⟩

theorem spec (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Stream (inputs c width)) (t : Nat) :
    (∀ p lane, NumericalContract c coeff width (encode c width x) p lane t
      (((block c coeff width).run x t).data (p, lane))) ∧
    (((block c coeff width).run x t).sync = true ↔
      Clock.SyncSpec c.bram c.fan c.spacing c.taps c.mult c.add c.conv (pulses x) t) := by
  have h := complete_contract c coeff width (encode c width x) t
  exact ⟨h.1, h.2.2.1⟩

/-- A singleton bypasses the retriggerable countdown chain. -/
theorem sync (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (h : c.taps = 1) : SyncContract (block c coeff width)
      (c.mult + c.conv + Clock.coefficientLatency c.bram c.fan) := by
  refine ⟨rfl, rfl, fun x => funext fun t => ?_⟩
  change Clock.syncOut c.bram c.fan c.spacing c.taps c.mult c.add c.conv (pulses x) t = _
  rw [h, Clock.syncOut_singleton, CasperLean.LastTap.Pipeline.delay_eq]
  rfl

end Simulink
end Casper.PfbFirReal
