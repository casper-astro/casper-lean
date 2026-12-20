import CasperLean.Core.Ports
import CasperLean.Blocks.PfbFirConfig
import CasperLean.Blocks.PfbFirClocks
import CasperLean.Blocks.PfbFirNumeric
import CasperLean.Blocks.FirstTapDelay
import CasperLean.Blocks.PfbFirSource
import CasperLean.Blocks.PfbFirRouting

/-! Executable composition of the resolved `pfb_fir` register circuit at
`mlib_devel@1525e02316c693758db9f4fd3199e1c9e7c61bb2`, unified over
both singleton (`T = 1`, CASPER-220) and multi-tap (`T ≥ 2`) configurations,
and over both automatic (`BitWidthOut = 0`, CASPER-281) and explicit output
widths, with growth-aware conversion quantization (CASPER-065).
The independent public specification directly names source clocks, coefficient
addresses, signed integers, and interval-based quantization. -/
namespace Casper.PfbFir

open CasperLean.LastTap

abbrev Pol (c : Config) := Fin c.pols
abbrev Lane (c : Config) := Fin c.lanes

/-- Exact ideal coefficient entries, the encoded ROM image, and the resolved
nonnegative parent growth are independent inputs. MATLAB floating reduction,
window evaluation and ROM conversion are external bridges; every resolved
growth and every pair of tables are covered without a headroom premise.
Only coefficient indices below samples*taps are used. -/
structure Coefficients (c : Config) where
  idealDenominator : Nat
  denominator_positive : 0 < idealDenominator
  idealNumerator : Nat → Int
  encoded : Nat → BitVec c.coeffBits
  resolvedGrowth : Nat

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
of the MATLAB range `cs : 2^n_inputs : ce` (line 54) for ROM `a = tap+1`. -/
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
colon range has an element for each of the D phases. -/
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
def bitGrowth (c : Config) (coeff : Coefficients c) : Nat := coeff.resolvedGrowth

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
  Numeric.ratio_growth_minimum _ _ coeff.denominator_positive

theorem resolved_gain_headroom (c : Config) (coeff : Coefficients c)
    (headroom : idealBitGrowth c coeff ≤ bitGrowth c coeff) :
    maximumGainNumerator c coeff ≤ coeff.idealDenominator * 2 ^ bitGrowth c coeff :=
  (Numeric.ratio_growth_le_iff _ _ _ coeff.denominator_positive).1 headroom

def adderBits (c : Config) (coeff : Coefficients c) : Nat :=
  Numeric.adderWidth c.productBP (bitGrowth c coeff)

/-- Resolved runtime output component width (CASPER-281): equals `adderBits`
when `raw.bitWidthOut = 0` and `raw.bitWidthOut.toNat` otherwise. -/
def outputBits (c : Config) (coeff : Coefficients c) : Nat :=
  c.effectiveOutputBits (bitGrowth c coeff)

def outputShift (c : Config) (coeff : Coefficients c) : Int :=
  Numeric.scaleShift c.productBP (bitGrowth c coeff) (outputBits c coeff)

/-- Growth-aware conversion quantization (CASPER-065). -/
def outputQuantization (c : Config) (coeff : Coefficients c) : Quantization :=
  Numeric.selectedQuantization c.quantization c.productBP (bitGrowth c coeff) (outputBits c coeff)

theorem outputBits_pos (c : Config) (coeff : Coefficients c) : 0 < outputBits c coeff :=
  c.effectiveOutputBits_pos (bitGrowth c coeff)

theorem auto_width_runtime_exact (c : Config) (coeff : Coefficients c)
    (hauto : c.raw.bitWidthOut = 0) :
    outputBits c coeff = adderBits c coeff ∧
    outputShift c coeff = 0 ∧
    outputQuantization c coeff = .truncate := by
  have hb : outputBits c coeff = adderBits c coeff := by
    simp [outputBits, adderBits, Numeric.adderWidth, c.effectiveOutputBits_auto _ hauto]
  refine ⟨hb, ?_, ?_⟩
  · rw [outputShift, hb, adderBits]
    exact (Numeric.auto_width_zero_shift c.quantization c.productBP (bitGrowth c coeff)).1
  · rw [outputQuantization, hb, adderBits]
    exact (Numeric.auto_width_zero_shift c.quantization c.productBP (bitGrowth c coeff)).2

structure Input (c : Config) (width : Pol c → Lane c → Nat) where
  data : (p : Pol c) → (lane : Lane c) → Nat → BitVec (width p lane)
  sync : Nat → Bool

/-- Source slice admissibility: each fixed-width component slice fits inside
its physical input. The executable semantics remains total for every width;
that mathematical extension is not a vendor acceptance claim. The intended
nonoverlapping complex port has width B+B, while fitting end slices may overlap
when B ≤ width < B+B. -/
def WidthLegal (c : Config) (width : Pol c → Lane c → Nat) : Prop :=
  ∀ p lane, c.inputBits ≤ width p lane

theorem intended_complex_width_legal (c : Config) :
    WidthLegal c (fun _ _ => c.inputBits+c.inputBits) := by
  intro p lane
  change c.inputBits ≤ c.inputBits + c.inputBits
  omega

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
output pipeline. Stage 0 uses only the front-end delay (no `delay_bram`), which
is the sole stage executed for `T = 1`. -/
def memoryCascade (c : Config) (zero : α) (input : Nat → α) : Nat → Nat → α
  | 0 => Pipeline.delay c.front zero input
  | n+1 => Casper.FirstTap.BramDelay.physical (c.phases-c.bram) c.bram zero
      (memoryCascade c zero input n)

theorem memory_child_delay (c : Config) (hmulti : 2 ≤ c.taps) (zero : α) (input : Nat → α) :
    Casper.FirstTap.BramDelay.physical (c.phases-c.bram) c.bram zero input =
      Pipeline.delay c.phases zero input := by
  funext t
  rw [Casper.FirstTap.BramDelay.physical_closed, Pipeline.delay_eq]
  have h := c.memory_domain hmulti
  have e : c.phases-c.bram+c.bram = c.phases := by omega
  rw [e]

theorem memoryCascade_eq (c : Config) (hmulti : 2 ≤ c.taps) (zero : α)
    (input : Nat → α) (stages : Nat) :
    memoryCascade c zero input stages = dataCascade c.front c.phases zero input stages := by
  induction stages with
  | zero => rfl
  | succ stages ih => simp only [memoryCascade, dataCascade, ih, memory_child_delay c hmulti]

theorem memoryCascade_stage_eq (c : Config) (zero : α) (input : Nat → α)
    (stage : Nat) (inside : stage < c.taps) :
    memoryCascade c zero input stage = dataCascade c.front c.phases zero input stage := by
  cases stage with
  | zero => rfl
  | succ k => exact memoryCascade_eq c (by omega) zero input (k + 1)

def coeffAt (c : Config) (coeff : Coefficients c) (sync : Nat → Bool)
    (lane tap t : Nat) : BitVec c.coeffBits :=
  Clock.coeffWord 0 c.bram c.fan c.phases (coefficientROM c coeff lane tap) sync t

structure FrontOutput (c : Config) (width : Nat) where
  data : BitVec width
  sync : Bool
  coefficients : Nat → BitVec c.coeffBits

/-- The two generated front-end topologies. A coefficient generator carries
data and sync through matching pipelines; a shared lane uses an explicit data
Delay with evaluated numeric latency and references polarization one's
coefficients and common sync. -/
def executeFront (c : Config) (coeff : Coefficients c) (polarization lane : Nat)
    (input : Nat → BitVec width) (sync : Nat → Bool) (t : Nat) : FrontOutput c width :=
  if Source.usesSharedDelay c polarization then
    ⟨Pipeline.delay c.front 0 input t, Clock.coefficientSync c.bram c.fan sync t,
      fun tap => coeffAt c coeff sync lane tap t⟩
  else
    ⟨Pipeline.delay (Clock.coefficientLatency c.bram c.fan) 0 input t,
      Clock.coefficientSync c.bram c.fan sync t,
      fun tap => coeffAt c coeff sync lane tap t⟩

theorem front_topology_refines (c : Config) (coeff : Coefficients c)
    (polarization lane : Nat) (input : Nat → BitVec width) (sync : Nat → Bool) (t : Nat) :
    (executeFront c coeff polarization lane input sync t).data =
      Pipeline.delay c.front 0 input t ∧
    (executeFront c coeff polarization lane input sync t).sync =
      Clock.coefficientSync c.bram c.fan sync t ∧
    (executeFront c coeff polarization lane input sync t).coefficients =
      (fun tap => coeffAt c coeff sync lane tap t) := by
  unfold executeFront
  split <;> simp [Config.front, Clock.coefficientLatency, Nat.add_comm, Nat.add_assoc]

theorem front_polarization_invariant (c : Config) (coeff : Coefficients c)
    (p q lane : Nat) (input : Nat → BitVec width) (sync : Nat → Bool) (t : Nat) :
    executeFront c coeff p lane input sync t = executeFront c coeff q lane input sync t := by
  simp [executeFront, Config.front, Clock.coefficientLatency, Nat.add_comm, Nat.add_assoc]

theorem source_numeric_bridge (c : Config) (coeff : Coefficients c) :
    (Source.numericOverrides c (bitGrowth c coeff)).adderBits = adderBits c coeff ∧
    (Source.numericOverrides c (bitGrowth c coeff)).outputBits = outputBits c coeff ∧
    (Source.numericOverrides c (bitGrowth c coeff)).quantization = outputQuantization c coeff ∧
    (Source.numericOverrides c (bitGrowth c coeff)).convertLatency = c.add := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def componentInput (c : Config) (imag : Bool) (word : BitVec width) : BitVec c.inputBits :=
  if imag then (unpackEnds c.inputBits word).im else (unpackEnds c.inputBits word).re

/-- Actual low-word coefficient slice after the preceding stages removed
their low words. For `T = 1` (`stage = 0`), this is the single direct ROM word. -/
def coefficientStageWord (c : Config) (coeff : Coefficients c) (sync : Nat → Bool)
    (lane stage t : Nat) : BitVec c.coeffBits :=
  (Routing.packLowWords
    ((Routing.productBus c.taps (fun tap => coeffAt c coeff sync lane tap t)).drop stage)).extractLsb'
      0 c.coeffBits

theorem coefficientStageWord_eq (c : Config) (coeff : Coefficients c) (sync : Nat → Bool)
    (lane stage t : Nat) (inside : stage < c.taps) :
    coefficientStageWord c coeff sync lane stage t =
      coeffAt c coeff sync lane (c.taps-1-stage) t :=
  Routing.coefficient_consumption c.taps _ stage inside

/-- Physical-stage multiplication executes its data-memory cascade and its
low coefficient slice before the multiplier pipeline. -/
def physicalProduct (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (p : Pol c) (lane : Lane c) (imag : Bool) (stage t : Nat) : Int :=
  Pipeline.delay c.mult 0 (fun s =>
    (fullProduct
      (componentInput c imag (memoryCascade c 0 (x.data p lane) stage s))
      (coefficientStageWord c coeff x.sync lane.val stage s)).toInt) t

/-- Each physical tap prepends its product. The tree reads the resulting
list, so slot reversal is derived from executable bus construction. -/
def treeProduct (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (p : Pol c) (lane : Lane c) (imag : Bool) (slot t : Nat) : Int :=
  Routing.productSlot c.taps
    (fun stage => physicalProduct c coeff width x p lane imag stage t) 0 slot

theorem treeProduct_physical_stage (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (imag : Bool) (slot t : Nat) (inside : slot < c.taps) :
    treeProduct c coeff width x p lane imag slot t =
      physicalProduct c coeff width x p lane imag (c.taps-1-slot) t :=
  Routing.productSlot_in_range c.taps _ 0 slot inside

/-- Raw-bit independent signed decoding of a public input component. -/
def inputCode (c : Config) (imag : Bool) (word : BitVec width) : Int :=
  if imag then (word.toNat : Int).bmod (2^c.inputBits)
  else ((word.toNat >>> (width-c.inputBits)) : Int).bmod (2^c.inputBits)

theorem componentInput_exact (c : Config) (imag : Bool) (word : BitVec width) :
    (componentInput c imag word).toInt = inputCode c imag word := by
  cases imag
  · exact (unpackEnds_toInt c.inputBits word).1
  · exact (unpackEnds_toInt c.inputBits word).2

/-- Independent product contract at the multiplier-output clock. All slots
read a common coefficient phase; data origins are separated by phases clocks. -/
def productSpec (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (p : Pol c) (lane : Lane c) (imag : Bool) (slot t : Nat) : Int :=
  if c.mult ≤ t then
    (if c.front + (c.taps-1-slot)*c.phases ≤ t-c.mult then
      inputCode c imag (x.data p lane (t-c.mult-(c.front+(c.taps-1-slot)*c.phases)))
    else 0) *
    (Clock.coefficientSpec 0 c.bram c.fan c.phases
      (coefficientROM c coeff lane.val slot) x.sync (t-c.mult)).toInt
  else 0

theorem treeProduct_correct (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (imag : Bool) (slot t : Nat) (inside : slot < c.taps) :
    treeProduct c coeff width x p lane imag slot t =
      productSpec c coeff width x p lane imag slot t := by
  rw [treeProduct_physical_stage c coeff width x p lane imag slot t inside]
  simp only [physicalProduct, Pipeline.delay_eq, productSpec]
  split
  · rw [fullProduct_toInt, componentInput_exact,
      memoryCascade_stage_eq c 0 (x.data p lane) (c.taps-1-slot)
        (Routing.reversed_stage_in_range _ _ inside),
      dataCascade_closed]
    rw [coefficientStageWord_eq c coeff x.sync lane.val (c.taps-1-slot) (t-c.mult)
      (Routing.reversed_stage_in_range _ _ inside)]
    rw [Routing.reversed_stage_involution c.taps slot inside]
    rw [coeffAt, Clock.coeffWord_contract]
    split
    · rfl
    · cases imag <;> simp [inputCode]
  · rfl

def outputComponent (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (imag : Bool) (t : Nat) : BitVec (outputBits c coeff) :=
  Numeric.component (adderBits c coeff) c.taps c.add (outputBits c coeff)
    (outputQuantization c coeff) (outputShift c coeff) (treeProduct c coeff width x p lane imag) t

def componentSpec (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (imag : Bool) (t : Nat) : BitVec (outputBits c coeff) :=
  if c.tail ≤ t then Numeric.convert (outputQuantization c coeff) (outputBits c coeff)
    (outputShift c coeff)
    (Numeric.treeResult (adderBits c coeff) c.taps
      (Tree.sumFirst c.taps (fun slot => productSpec c coeff width x p lane imag slot (t-c.tail))))
  else 0

theorem component_correct (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (imag : Bool) (t : Nat) :
    outputComponent c coeff width x p lane imag t = componentSpec c coeff width x p lane imag t := by
  rw [outputComponent, Numeric.component_correct_pos _ _ _ _ c.positive.1]
  simp only [componentSpec, Config.tail, Config.depth]
  by_cases filled : Tree.ceilDepth c.taps * c.add + c.add ≤ t
  · simp only [filled, ↓reduceIte]
    apply congrArg (fun z => Numeric.convert (outputQuantization c coeff) (outputBits c coeff)
      (outputShift c coeff) (Numeric.treeResult (adderBits c coeff) c.taps z))
    apply Tree.sumFirst_congr
    intro slot inside
    exact treeProduct_correct c coeff width x p lane imag slot _ inside
  · simp only [filled, ↓reduceIte]

/-- Positive CASPER-065 runtime equivalence: output components always equal
conversion under the user's selected rounding mode `c.quantization`. -/
theorem componentSpec_matches_user_rounding (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (imag : Bool) (t : Nat) :
    componentSpec c coeff width x p lane imag t =
      if c.tail ≤ t then
        Numeric.convert c.quantization (outputBits c coeff) (outputShift c coeff)
          (Numeric.treeResult (adderBits c coeff) c.taps
            (Tree.sumFirst c.taps (fun slot => productSpec c coeff width x p lane imag slot (t-c.tail))))
      else 0 := by
  unfold componentSpec outputQuantization outputShift
  split
  · exact Numeric.selected_quantization_convert_eq c.quantization c.productBP
      (bitGrowth c coeff) (outputBits c coeff) _
  · rfl

def pathLatency (c : Config) (slot : Nat) : Nat :=
  c.front + (c.taps-1-slot)*c.phases + c.mult + c.tail

def originCircuit (c : Config) (slot t : Nat) : Option Nat :=
  Pipeline.delay c.tail none (Pipeline.delay c.mult none
    (dataCascade c.front c.phases none (fun s => some s) (c.taps-1-slot))) t

theorem origin_closed (c : Config) (slot t : Nat) :
    originCircuit c slot t = if pathLatency c slot ≤ t then some (t-pathLatency c slot) else none := by
  rw [originCircuit, dataCascade_delay, Pipeline.delay_add, Pipeline.delay_add, Pipeline.delay_eq]
  have e : c.tail + c.mult + (c.front+(c.taps-1-slot)*c.phases) = pathLatency c slot := by
    unfold pathLatency
    omega
  rw [e]

structure Output (c : Config) (outBits : Nat) where
  data : Pol c → Lane c → BitVec (outBits + outBits)
  syncOut : Bool
  /-- Ghost identities are exposed only for the T physical product paths.
  The total Nat-indexed originCircuit helper is not an extra physical port. -/
  origins : Fin c.taps → Option Nat
  signed : Bool
  binaryPoint : Int

def runCircuit (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (t : Nat) :
    Output c (outputBits c coeff) :=
  ⟨fun p lane => pack ⟨outputComponent c coeff width x p lane false t,
    outputComponent c coeff width x p lane true t⟩,
   Clock.syncOut c.bram c.fan c.phases c.taps c.mult c.add x.sync t,
   fun slot => originCircuit c slot.val t, false, 0⟩

/-- Independent relation: arithmetic is constrained by interval/tie conditions,
not by executing conversion. Covers both `T = 1` (unwrapped full product) and
`T ≥ 2` (wrapped adder-tree sum). -/
def NumericalContract (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (imag : Bool) (t : Nat) (word : BitVec (outputBits c coeff)) : Prop :=
  if c.tail ≤ t then Numeric.Converted (outputQuantization c coeff) (outputBits c coeff)
    (outputShift c coeff)
    (Numeric.treeResult (adderBits c coeff) c.taps
      (Tree.sumFirst c.taps (fun slot => productSpec c coeff width x p lane imag slot (t-c.tail)))) word
  else word = 0

theorem component_numerical (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (imag : Bool) (t : Nat) :
    NumericalContract c coeff width x p lane imag t (outputComponent c coeff width x p lane imag t) := by
  rw [component_correct]
  unfold NumericalContract componentSpec
  split
  · exact Numeric.convert_refines _ _ _ _
  · rfl

/-- Every `pfb_fir` output component word lies in the signed saturating range
`[-(2^(W-1)), 2^(W-1)-1]` where `W = outputBits c coeff`. -/
theorem outputComponent_saturation_bounds (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (imag : Bool) (t : Nat) :
    -(2 : Int) ^ (outputBits c coeff - 1) ≤ (outputComponent c coeff width x p lane imag t).toInt ∧
    (outputComponent c coeff width x p lane imag t).toInt ≤ (2 : Int) ^ (outputBits c coeff - 1) - 1 := by
  rw [component_correct]
  unfold componentSpec
  split
  · exact Numeric.convert_saturation_bounds _ (outputBits_pos c coeff) _ _
  · have hp : 0 < (2 : Int) ^ (outputBits c coeff - 1) := Int.pow_pos (by decide)
    have hz : (0 : BitVec (outputBits c coeff)).toInt = 0 := by simp
    rw [hz]
    omega

/-- When post-scale rounding reaches or exceeds `+2^(W-1)` (such as `+1.0` after
unbiased rounding), `outputComponent` saturates to `+2^(W-1) - 1` instead of wrapping. -/
theorem outputComponent_positive_full_scale_saturates (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (p : Pol c) (lane : Lane c)
    (imag : Bool) (t : Nat) (hfilled : c.tail ≤ t)
    (hover : (2 : Int) ^ (outputBits c coeff - 1) ≤
      CasperLean.LastTap.rescale (outputQuantization c coeff) (outputShift c coeff)
        (Numeric.treeResult (adderBits c coeff) c.taps
          (Tree.sumFirst c.taps (fun slot => productSpec c coeff width x p lane imag slot (t - c.tail))))) :
    (outputComponent c coeff width x p lane imag t).toInt =
      (2 : Int) ^ (outputBits c coeff - 1) - 1 := by
  rw [component_correct]
  simp only [componentSpec, hfilled, ↓reduceIte]
  exact Numeric.convert_positive_full_scale_saturates _ (outputBits_pos c coeff) _ _ hover

theorem complete_data_contract (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (t : Nat) :
    (∀ p lane,
      NumericalContract c coeff width x p lane false t
        (unpack ((runCircuit c coeff width x t).data p lane)).re ∧
      NumericalContract c coeff width x p lane true t
        (unpack ((runCircuit c coeff width x t).data p lane)).im) ∧
    (∀ slot : Fin c.taps, (runCircuit c coeff width x t).origins slot =
      if pathLatency c slot.val ≤ t then some (t-pathLatency c slot.val) else none) ∧
    (runCircuit c coeff width x t).signed = false ∧
    (runCircuit c coeff width x t).binaryPoint = 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro p lane
    simp only [runCircuit, unpack_pack]
    exact ⟨component_numerical c coeff width x p lane false t,
      component_numerical c coeff width x p lane true t⟩
  · intro slot
    exact origin_closed c slot.val t

theorem complete_control_contract (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (t : Nat) :
    (runCircuit c coeff width x t).syncOut = true ↔
      Clock.SyncSpec c.bram c.fan c.phases c.taps c.mult c.add x.sync t :=
  Clock.syncOut_contract _ _ _ _ _ _ _ _

/-- Principal conjunction: all physical outputs, metadata, input identities, and
arbitrary-history sync behavior, for every supported configuration (`T = 1` and
`T ≥ 2`, automatic and explicit output width) and every clock. -/
theorem complete_contract (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (t : Nat) :
    (∀ p lane,
      NumericalContract c coeff width x p lane false t
        (unpack ((runCircuit c coeff width x t).data p lane)).re ∧
      NumericalContract c coeff width x p lane true t
        (unpack ((runCircuit c coeff width x t).data p lane)).im) ∧
    (∀ slot : Fin c.taps, (runCircuit c coeff width x t).origins slot =
      if pathLatency c slot.val ≤ t then some (t-pathLatency c slot.val) else none) ∧
    (runCircuit c coeff width x t).signed = false ∧
    (runCircuit c coeff width x t).binaryPoint = 0 ∧
    ((runCircuit c coeff width x t).syncOut = true ↔
      Clock.SyncSpec c.bram c.fan c.phases c.taps c.mult c.add x.sync t) := by
  have h := complete_data_contract c coeff width x t
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, complete_control_contract c coeff width x t⟩

/-- Specialized singleton (`T = 1`, CASPER-220) end-to-end contract: exact
unwrapped single-tap `Mult -> Scale -> Convert` data and pure `singleton_sync`
delay. -/
theorem complete_singleton_contract (c : Config) (h1 : c.taps = 1)
    (coeff : Coefficients c) (width : Pol c → Lane c → Nat) (x : Input c width) (t : Nat) :
    (∀ p lane imag,
      outputComponent c coeff width x p lane imag t =
        if c.add ≤ t then
          Numeric.convert (outputQuantization c coeff) (outputBits c coeff) (outputShift c coeff)
            (productSpec c coeff width x p lane imag 0 (t - c.add))
        else 0) ∧
    (runCircuit c coeff width x t).syncOut =
      Pipeline.delay (c.mult + c.add + Clock.coefficientLatency c.bram c.fan) false x.sync t := by
  constructor
  · intro p lane imag
    rw [component_correct]
    have htail : c.tail = c.add := by
      simp only [Config.tail, Config.depth, h1]
      rw [Tree.ceilDepth_small 1 (by decide)]
      simp
    simp [componentSpec, htail, h1, Numeric.treeResult, Tree.sumFirst]
  · simp only [runCircuit, h1]
    exact Clock.syncOut_singleton c.bram c.fan c.phases c.mult c.add x.sync t

theorem event_identity_exact (c : Config) (slot t event : Nat) :
    originCircuit c slot t = some event ↔ t = event + pathLatency c slot := by
  rw [origin_closed]
  split <;> simp_all <;> omega

theorem every_path_progress (c : Config) (slot event : Nat) :
    originCircuit c slot (event+pathLatency c slot) = some event :=
  (event_identity_exact c slot _ event).2 rfl

theorem every_physical_path_progress (c : Config) (slot : Fin c.taps) (event : Nat) :
    originCircuit c slot.val (event+pathLatency c slot.val) = some event :=
  every_path_progress c slot.val event

theorem no_path_duplication (c : Config) (slot first second event : Nat)
    (h₁ : originCircuit c slot first = some event)
    (h₂ : originCircuit c slot second = some event) : first = second := by
  rw [event_identity_exact] at h₁ h₂
  omega

theorem path_order (c : Config) (slot a b : Nat) :
    a + pathLatency c slot < b + pathLatency c slot ↔ a < b := by omega

theorem adjacent_origins (c : Config) (slot : Nat) (h : slot+1 < c.taps) :
    pathLatency c slot = pathLatency c (slot+1) + c.phases := by
  have e : c.taps-1-slot = c.taps-1-(slot+1)+1 := by omega
  simp only [pathLatency, e, Nat.add_mul, Nat.one_mul]
  omega

theorem oldest_latency (c : Config) : pathLatency c 0 = c.latency := by
  simp [pathLatency, Config.latency, Config.arithmeticLatency, Nat.add_assoc]

theorem every_configuration_productive (c : Config) :
    ∀ slot event, ∃ tick, originCircuit c slot tick = some event := by
  intro slot event
  exact ⟨event+pathLatency c slot, every_path_progress c slot event⟩

def run (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (clocks : Nat) : List (Output c (outputBits c coeff)) :=
  (List.range clocks).map (runCircuit c coeff width x)

theorem run_length (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (clocks : Nat) : (run c coeff width x clocks).length = clocks := by
  simp [run]

theorem finite_prefix_consistency (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (a b : Nat) (h : a ≤ b) :
    (run c coeff width x b).take a = run c coeff width x a := by
  simp [run, ← List.map_take, List.take_range, Nat.min_eq_left h]

end Casper.PfbFir

namespace Casper.PfbFir
namespace Simulink
open Casper.Simulink

def inputs (c : Config) (width : Pol c → Lane c → Nat) : Ports :=
  ⟨Grid c.pols c.lanes, fun i => packed (width i.1 i.2), true⟩

def outputs (c : Config) (coeff : Coefficients c) : Ports :=
  bus (Grid c.pols c.lanes) (packed (outputBits c coeff + outputBits c coeff))

def encode (c : Config) (width : Pol c → Lane c → Nat)
    (x : Stream (inputs c width)) : Input c width :=
  ⟨fun p lane t => (x t).data (p, lane), pulses x⟩

def block (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat) :
    SimulinkBlock (inputs c width) (outputs c coeff) :=
  ⟨fun x t =>
    let y := runCircuit c coeff width (encode c width x) t
    ⟨fun i => y.data i.1 i.2, y.syncOut⟩⟩

theorem spec (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Stream (inputs c width)) (t : Nat) :
    (∀ p lane, NumericalContract c coeff width (encode c width x) p lane false t
      (CasperLean.LastTap.unpack (((block c coeff width).run x t).data (p, lane))).re ∧
      NumericalContract c coeff width (encode c width x) p lane true t
        (CasperLean.LastTap.unpack (((block c coeff width).run x t).data (p, lane))).im) ∧
    (((block c coeff width).run x t).sync = true ↔
      Clock.SyncSpec c.bram c.fan c.phases c.taps c.mult c.add (pulses x) t) := by
  have h := complete_contract c coeff width (encode c width x) t
  exact ⟨h.1, h.2.2.2.2⟩

/-- A singleton bypasses the retriggerable countdown chain. -/
theorem sync (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (h : c.taps = 1) : SyncContract (block c coeff width)
      (c.mult + c.add + Clock.coefficientLatency c.bram c.fan) := by
  refine ⟨rfl, rfl, fun x => funext fun t => ?_⟩
  change Clock.syncOut c.bram c.fan c.phases c.taps c.mult c.add (pulses x) t = _
  rw [h, Clock.syncOut_singleton, CasperLean.LastTap.Pipeline.delay_eq]
  rfl

end Simulink
end Casper.PfbFir
