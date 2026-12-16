import CasperLean.Blocks.PfbFirReal

/-!
# Histories, serial identity, and useful operation of the real PFB FIR

Cross-history equality is proved from equality of physical data and sync
prefixes. The productive family below supplies actual nonzero input words and
a sparse coefficient ROM; it does not assume a product, output, or refinement.
It covers every rounding choice, both polarization counts, coefficient sharing,
both coefficient memories, arbitrary supported tap counts (`T = 1` singleton
and `T ≥ 2` multi-tap), positive serial block counts up to `flintmax`, and
independent nonnegative arithmetic latencies.
-/

namespace Casper.PfbFirReal

open CasperLean.LastTap

theorem productSpec_prefix (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x y : Input c width) (p : Pol c) (lane : Lane c)
    (stage t : Nat)
    (sameData : ∀ k, k ≤ t → x.data p lane k = y.data p lane k)
    (sameSync : ∀ k, k ≤ t → x.sync k = y.sync k) :
    productSpec c coeff width x p lane stage t = productSpec c coeff width y p lane stage t := by
  have sameCoeff :
      Casper.PfbFir.Clock.coefficientSpec 0 c.bram c.fan c.phases
        (coefficientROM c coeff lane.val (c.taps - 1 - stage)) x.sync (t - c.mult) =
      Casper.PfbFir.Clock.coefficientSpec 0 c.bram c.fan c.phases
        (coefficientROM c coeff lane.val (c.taps - 1 - stage)) y.sync (t - c.mult) := by
    rw [← Casper.PfbFir.Clock.coeffWord_contract,
      ← Casper.PfbFir.Clock.coeffWord_contract]
    apply Casper.PfbFir.Clock.coeffWord_prefix
    intro k hk
    exact sameSync k (by omega)
  unfold productSpec
  by_cases started : c.mult ≤ t
  · simp only [started, ↓reduceIte, sameCoeff]
    by_cases present : c.front + stage * c.spacing ≤ t - c.mult
    · simp only [present, ↓reduceIte]
      rw [sameData _ (by omega)]
    · simp only [present, ↓reduceIte]
  · simp only [started, ↓reduceIte]

theorem valueSpec_prefix (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x y : Input c width) (p : Pol c) (lane : Lane c)
    (t : Nat)
    (sameData : ∀ k, k ≤ t → x.data p lane k = y.data p lane k)
    (sameSync : ∀ k, k ≤ t → x.sync k = y.sync k) :
    valueSpec c coeff width x p lane t = valueSpec c coeff width y p lane t := by
  unfold valueSpec
  split
  · apply congrArg (fun z => Casper.PfbFir.Numeric.convert c.quantization c.outputBits
      c.outputShift (Casper.PfbFir.Numeric.treeResult c.adderBits c.taps z))
    apply Tree.sumFirst_congr
    intro stage _
    exact productSpec_prefix c coeff width x y p lane stage _
      (fun k hk => sameData k (by omega)) (fun k hk => sameSync k (by omega))
  · rfl

/-- Arbitrary finite prefixes of two independently supplied histories determine
the same complete output, including sync and ghost event identities. -/
theorem runCircuit_prefix (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x y : Input c width) (t : Nat)
    (sameData : ∀ p lane k, k ≤ t → x.data p lane k = y.data p lane k)
    (sameSync : ∀ k, k ≤ t → x.sync k = y.sync k) :
    runCircuit c coeff width x t = runCircuit c coeff width y t := by
  unfold runCircuit
  congr 1
  · funext p lane
    rw [outputData_correct, outputData_correct]
    exact valueSpec_prefix c coeff width x y p lane t (sameData p lane) sameSync
  · exact Clock.syncOut_prefix _ _ _ _ _ _ _ _ _ _ sameSync

def zeroInput (c : Config) (width : Pol c → Lane c → Nat)
    (sync : Nat → Bool) : Input c width :=
  ⟨fun _ _ _ => 0, sync⟩

theorem productSpec_zero (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (sync : Nat → Bool)
    (p : Pol c) (lane : Lane c) (stage t : Nat) :
    productSpec c coeff width (zeroInput c width sync) p lane stage t = 0 := by
  simp [productSpec, zeroInput, inputCode]

/-- Zero data remains a physical zero word for every coefficient/reset history,
not merely an absent event-provenance tag. -/
theorem zero_input_output (c : Config) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (sync : Nat → Bool)
    (p : Pol c) (lane : Lane c) (t : Nat) :
    (runCircuit c coeff width (zeroInput c width sync) t).data p lane = 0 := by
  change outputData c coeff width (zeroInput c width sync) p lane t = 0
  rw [outputData_correct]
  simp [valueSpec, productSpec_zero, Casper.PfbFir.Numeric.treeResult]

def serialPolarization (c : Config) (event : Nat) : Nat :=
  (event / c.phases) % c.raw.nPolBlocks.toNat

/-- The source memory stride is a complete rotation through all serial
polarization blocks, so contribution identities retain their polarization. -/
theorem serial_polarization_stride (c : Config) (event stage : Nat) :
    serialPolarization c (event + stage * c.spacing) = serialPolarization c event := by
  have stride : event + stage * c.spacing =
      event + c.phases * (c.raw.nPolBlocks.toNat * stage) := by
    rw [c.spacing_eq]
    simp [Nat.mul_assoc, Nat.mul_comm]
  unfold serialPolarization
  rw [stride, Nat.add_mul_div_left _ _ c.phases_positive, Nat.add_mul_mod_self_left]

theorem serial_polarization_bound (c : Config) (event : Nat) :
    serialPolarization c event < c.raw.nPolBlocks.toNat :=
  Nat.mod_lt _ c.serial_blocks_positive

/-- A coefficient image with exactly one nonzero bank, the last ROM bank.
That bank reaches physical tap zero because the source consumes low words first.
Every phase and lane in that bank has ideal coefficient 1/2 and encoded code 1.
All other banks are exactly zero. -/
def unitCoefficientImage (c : Config) : Coefficients c where
  idealDenominator := 2
  denominator_positive := by decide
  idealNumerator := fun index => if index / c.samples = c.taps - 1 then 1 else 0
  encoded := fun index =>
    if index / c.samples = c.taps - 1 then BitVec.ofNat c.coeffBits 1 else 0

theorem unit_coefficient_rom (c : Config) (lane : Lane c) (tap phase : Nat)
    (phasePresent : phase < c.phases) :
    coefficientROM c (unitCoefficientImage c) lane.val tap phase =
      if tap = c.taps - 1 then BitVec.ofNat c.coeffBits 1 else 0 := by
  have bank := (coefficientIndex_decompose c (tap := tap) lane.isLt phasePresent).1
  simp only [coefficientROM, unitCoefficientImage, bank]

theorem unit_coefficient_stage (c : Config) (coeffWidth : c.coeffBits = 2)
    (sync : Nat → Bool) (lane : Lane c) (stage t : Nat)
    (inside : stage < c.taps) (filled : c.front ≤ t) :
    (Casper.PfbFir.Clock.coefficientSpec 0 c.bram c.fan c.phases
      (coefficientROM c (unitCoefficientImage c) lane.val (c.taps - 1 - stage)) sync t).toInt =
      if stage = 0 then 1 else 0 := by
  have bramFilled : c.bram + 1 ≤ t := by
    have front : c.front = c.bram + c.fan + 1 := rfl
    omega
  have frontFilled : Casper.PfbFir.Clock.coefficientLatency c.bram c.fan ≤ t := filled
  simp only [Casper.PfbFir.Clock.coefficientSpec, bramFilled, frontFilled, ↓reduceIte]
  rw [unit_coefficient_rom c lane _ _ (Nat.mod_lt _ c.phases_positive)]
  have bank : c.taps - 1 - stage = c.taps - 1 ↔ stage = 0 := by
    have one := c.taps_pos
    omega
  simp only [bank]
  split
  · have oneCode := congrArg (fun n => (BitVec.ofNat n 1).toInt) coeffWidth
    exact oneCode.trans (show (BitVec.ofNat 2 1).toInt = 1 from rfl)
  · simp

def nonzeroInput (c : Config) (sync : Nat → Bool) : Input c (fun _ _ => 2) :=
  ⟨fun _ _ _ => BitVec.ofInt 2 (-2), sync⟩

theorem nonzero_input_width_legal (c : Config) : WidthLegal c (fun _ _ => 2) := by
  intro _ _
  change 0 < 2
  decide

theorem nonzero_product_spec (c : Config) (coeffWidth : c.coeffBits = 2)
    (sync : Nat → Bool) (p : Pol c) (lane : Lane c) (stage t : Nat)
    (inside : stage < c.taps) (filled : c.front + c.mult ≤ t) :
    productSpec c (unitCoefficientImage c) (fun _ _ => 2) (nonzeroInput c sync)
      p lane stage t = if stage = 0 then -2 else 0 := by
  have multFilled : c.mult ≤ t := by omega
  have frontFilled : c.front ≤ t - c.mult := by omega
  unfold productSpec
  simp only [multFilled, ↓reduceIte, nonzeroInput]
  rw [unit_coefficient_stage c coeffWidth sync lane stage _ inside frontFilled]
  by_cases first : stage = 0
  · subst stage
    simp only [Nat.zero_mul, Nat.add_zero, frontFilled, ↓reduceIte,
      Int.mul_one]
    rfl
  · simp [first]

theorem exact_negative_half (mode : Quantization) :
    (Casper.PfbFir.Numeric.convert mode 2 1 (Casper.PfbFir.Numeric.wrap 3 (-2))).toInt = -1 := by
  cases mode <;> decide

theorem exact_negative_half_unwrapped (mode : Quantization) :
    (Casper.PfbFir.Numeric.convert mode 2 1 (-2)).toInt = -1 := by
  cases mode <;> decide

/-- Actual nonzero complete-circuit output from explicit words and ROM entries,
for every history of sync and every clock after the first physical path fills
(both `T = 1` singleton and `T ≥ 2` multi-tap). -/
theorem nonzero_output_general (c : Config)
    (coeffWidth : c.coeffBits = 2) (adderWidth : c.adderBits = 3)
    (outputWidth : c.outputBits = 2) (scale : c.outputShift = 1)
    (sync : Nat → Bool) (p : Pol c) (lane : Lane c) (t : Nat)
    (filled : c.front + c.mult + c.tail ≤ t) :
    ((runCircuit c (unitCoefficientImage c) (fun _ _ => 2) (nonzeroInput c sync) t).data
      p lane).toInt = -1 := by
  change (outputData c (unitCoefficientImage c) (fun _ _ => 2)
    (nonzeroInput c sync) p lane t).toInt = -1
  rw [outputData_correct]
  have tailFilled : c.tail ≤ t := by omega
  unfold valueSpec
  simp only [tailFilled, ↓reduceIte]
  have sum : Tree.sumFirst c.taps (fun stage =>
      productSpec c (unitCoefficientImage c) (fun _ _ => 2) (nonzeroInput c sync)
        p lane stage (t - c.tail)) = -2 := by
    calc
      _ = Tree.sumFirst c.taps (fun stage => if stage = 0 then -2 else 0) := by
        apply Tree.sumFirst_congr
        intro stage inside
        exact nonzero_product_spec c coeffWidth sync p lane stage _ inside (by omega)
      _ = -2 := Numeric.sum_first_only c.taps (by have h := c.taps_pos; omega) (-2)
  rw [sum, adderWidth, outputWidth, scale]
  unfold Casper.PfbFir.Numeric.treeResult
  split
  · exact exact_negative_half c.quantization
  · exact exact_negative_half_unwrapped c.quantization

structure ProductiveChoices where
  extraTaps : Nat
  extraSerialBlocks : Nat
  serialBound : extraSerialBlocks < 2 ^ 51 := by decide
  rounding : Quantization
  biplex : Bool
  shared : Bool
  distributedMemory : Bool
  addLatency : Nat
  multLatency : Nat
  convLatency : Nat

def productiveRaw (w : ProductiveChoices) : RawConfig :=
  { maskDefaults with
    pfbSize := 2
    nInputs := 0
    taps := (w.extraTaps + 2 : Nat)
    nPolBlocks := (w.extraSerialBlocks + 1 : Nat)
    bitWidthIn := 2
    bitWidthOut := 2
    coeffBitWidth := 2
    addLatency := w.addLatency
    multLatency := w.multLatency
    bramLatency := 1
    fanLatency := some 0
    convLatency := w.convLatency
    makeBiplex := if w.biplex then "on" else "off"
    coeffsShare := if w.shared then "on" else "off"
    coeffDistMem := if w.distributedMemory then "on" else "off"
    quantization := quantizationName w.rounding }

private theorem replicate_two_select_ok (n : Nat) :
    (selectMultipliers (normalizeMultipliers n [.finite 2 1])).isOk = true := by
  have hnorm : normalizeMultipliers n [.finite 2 1] = List.replicate n (.finite 2 1) := rfl
  have hall : ∀ x ∈ List.replicate n (Casper.PfbFir.MultValue.finite 2 1),
      Casper.PfbFir.MultValue.invalid x = false := by
    intro x hx
    rw [List.mem_replicate] at hx
    rw [hx.2]
    rfl
  have hok := (Casper.PfbFir.selectMultipliers_ok_iff (List.replicate n (.finite 2 1))
    ((List.replicate n (.finite 2 1)).map Casper.PfbFir.MultValue.implementation)).2 ⟨hall, rfl⟩
  unfold selectMultipliers
  rw [hnorm, hok]
  rfl

theorem productive_raw_legal (w : ProductiveChoices) : (productiveRaw w).Legal 0 := by
  have hb := w.serialBound
  have htoNat : (((w.extraTaps + 2 : Nat) : Int)).toNat = w.extraTaps + 2 := Int.toNat_natCast _
  have hspec : (selectMultipliers
      (normalizeMultipliers (((w.extraTaps + 2 : Nat) : Int)).toNat [.finite 2 1])).isOk = true := by
    rw [htoNat]
    exact replicate_two_select_ok (w.extraTaps + 2)
  simp only [productiveRaw, maskDefaults, RawConfig.Legal, roundingRepresented, rawPhases, rawSpacing,
    rawAdderBits, rawOutputBits, rawProductBP, flintmax, Casper.PfbFir.parse_quantizationName,
    Option.isSome_some, or_true, hspec]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, ⟨0, rfl, by omega⟩, ?_, by omega, by omega, trivial, trivial⟩
  intro _
  refine ⟨by omega, by omega, ?_, ?_⟩
  · change ((4 * (w.extraSerialBlocks + 1) : Nat) : Int) ≤ 2 ^ 53
    omega
  · change (1 : Int) + 1 < ((4 * (w.extraSerialBlocks + 1) : Nat) : Int)
    omega

def productiveConfig (w : ProductiveChoices) : Config :=
  ⟨productiveRaw w, 0, productive_raw_legal w⟩

theorem productive_configuration_resolves (w : ProductiveChoices) :
    resolve (productiveRaw w) 0 = some (productiveConfig w) :=
  resolve_config (productiveConfig w)

theorem productive_rounding (w : ProductiveChoices) :
    (productiveConfig w).quantization = w.rounding := by
  simp [Config.quantization, Config.outputShift, Config.adderBits, Config.outputBits,
    rawAdderBits, rawOutputBits, rawProductBP, productiveConfig, productiveRaw,
    Casper.PfbFir.parse_quantizationName]

theorem productive_modes (w : ProductiveChoices) :
    (productiveConfig w).taps = w.extraTaps + 2 ∧
    (productiveConfig w).raw.nPolBlocks = (w.extraSerialBlocks + 1 : Nat) ∧
    (productiveConfig w).pols = (if w.biplex then 2 else 1) ∧
    (productiveConfig w).sharing = (w.biplex && w.shared) ∧
    ((productiveConfig w).raw.coeffDistMem = "on" ↔ w.distributedMemory = true) := by
  cases hb : w.biplex <;> cases hs : w.shared <;> cases hm : w.distributedMemory <;>
    simp [productiveConfig, productiveRaw, Config.taps, Config.pols, Config.sharing,
      hb, hs, hm] <;> omega

/-- Parameterized nonzero witness over all meaningful public classes. No
output-contract assumption is supplied, and arbitrary resync is retained. -/
theorem nonzero_productive_witness (w : ProductiveChoices) (sync : Nat → Bool)
    (p : Pol (productiveConfig w)) (lane : Lane (productiveConfig w)) (event : Nat) :
    ((runCircuit (productiveConfig w) (unitCoefficientImage (productiveConfig w))
      (fun _ _ => 2) (nonzeroInput (productiveConfig w) sync)
      (event + (productiveConfig w).front + (productiveConfig w).mult +
        (productiveConfig w).tail)).data p lane).toInt = -1 := by
  apply nonzero_output_general (productiveConfig w) rfl rfl rfl rfl
  omega

theorem nonzero_productive_word (w : ProductiveChoices) (sync : Nat → Bool)
    (p : Pol (productiveConfig w)) (lane : Lane (productiveConfig w)) (event : Nat) :
    (runCircuit (productiveConfig w) (unitCoefficientImage (productiveConfig w))
      (fun _ _ => 2) (nonzeroInput (productiveConfig w) sync)
      (event + (productiveConfig w).front + (productiveConfig w).mult +
        (productiveConfig w).tail)).data p lane ≠ 0 := by
  intro zero
  have value := nonzero_productive_witness w sync p lane event
  rw [zero] at value
  simp at value

/-- Positive `CASPER-220` + `CASPER-409` singleton witness: `T = 1` with
automatic `BitWidthOut = 0` (`outputBits = 3`), arbitrary `addLatency`,
`multLatency`, `convLatency`, `extraSerialBlocks`, and all rounding/biplex/
sharing/memory modes produces exact nonzero output `-2` and exact sync delivery
at clock `front + mult + conv` (independent of `addLatency`). -/
def singletonAutoRaw (w : ProductiveChoices) : RawConfig :=
  { productiveRaw w with taps := 1, bitWidthOut := 0 }

theorem singleton_auto_raw_legal (w : ProductiveChoices) : (singletonAutoRaw w).Legal 0 := by
  have hmult := replicate_two_select_ok 1
  simp only [singletonAutoRaw, productiveRaw, maskDefaults, RawConfig.Legal, roundingRepresented,
    rawAdderBits, rawOutputBits, rawProductBP, Casper.PfbFir.parse_quantizationName,
    Option.isSome_some, or_true, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, ⟨0, rfl, by omega⟩, ?_, by omega, by omega, trivial, ?_⟩
  · intro h2; omega
  · simpa using hmult

def singletonAutoConfig (w : ProductiveChoices) : Config :=
  ⟨singletonAutoRaw w, 0, singleton_auto_raw_legal w⟩

theorem singleton_auto_width_nonzero_witness (w : ProductiveChoices)
    (p : Pol (singletonAutoConfig w)) (lane : Lane (singletonAutoConfig w)) :
    (singletonAutoConfig w).outputBits = 3 ∧
    (singletonAutoConfig w).tail = w.convLatency ∧
    ((runCircuit (singletonAutoConfig w) (unitCoefficientImage (singletonAutoConfig w))
      (fun _ _ => 2) (nonzeroInput (singletonAutoConfig w) (fun t => t == 0))
      (2 + w.multLatency + w.convLatency)).data p lane).toInt = -2 ∧
    (runCircuit (singletonAutoConfig w) (unitCoefficientImage (singletonAutoConfig w))
      (fun _ _ => 2) (nonzeroInput (singletonAutoConfig w) (fun t => t == 0))
      (2 + w.multLatency + w.convLatency)).syncOut = true := by
  have htail : (singletonAutoConfig w).tail = w.convLatency := by
    simp [Config.tail, Config.depth, Config.taps, Config.conv, singletonAutoConfig,
      singletonAutoRaw, productiveRaw, Tree.ceilDepth_small 1 (by decide)]
  have hfront : (singletonAutoConfig w).front = 2 := by
    simp [Config.front, Config.bram, Config.fan, singletonAutoConfig, singletonAutoRaw, productiveRaw]
  have hmult : (singletonAutoConfig w).mult = w.multLatency := by
    simp [Config.mult, singletonAutoConfig, singletonAutoRaw, productiveRaw]
  have hconv : (singletonAutoConfig w).conv = w.convLatency := by
    simp [Config.conv, singletonAutoConfig, singletonAutoRaw, productiveRaw]
  have ht1 : (singletonAutoConfig w).taps = 1 := rfl
  have hsc := complete_singleton_contract (singletonAutoConfig w) ht1
    (unitCoefficientImage (singletonAutoConfig w)) (fun _ _ => 2)
    (nonzeroInput (singletonAutoConfig w) (fun t => t == 0)) (2 + w.multLatency + w.convLatency)
  refine ⟨rfl, htail, ?_, ?_⟩
  · rw [hsc.1 p lane]
    have hge : (singletonAutoConfig w).conv ≤ 2 + w.multLatency + w.convLatency := by omega
    simp only [hge, ↓reduceIte]
    have hsub : 2 + w.multLatency + w.convLatency - (singletonAutoConfig w).conv =
        2 + w.multLatency := by omega
    rw [hsub]
    have hprod : productSpec (singletonAutoConfig w) (unitCoefficientImage (singletonAutoConfig w))
        (fun _ _ => 2) (nonzeroInput (singletonAutoConfig w) (fun t => t == 0))
        p lane 0 (2 + w.multLatency) = -2 := by
      have hp := nonzero_product_spec (singletonAutoConfig w) rfl (fun t => t == 0)
        p lane 0 (2 + w.multLatency) (by omega) (by omega)
      simpa using hp
    rw [hprod]
    have hq : (singletonAutoConfig w).quantization = .truncate :=
      (singletonAutoConfig w).automatic_width_forces_truncation rfl
    have hsh : (singletonAutoConfig w).outputShift = 0 := rfl
    rw [hq, hsh]
    change (Casper.PfbFir.Numeric.convert .truncate 3 0 (-2)).toInt = -2
    decide
  · rw [hsc.2]
    have hlat : (singletonAutoConfig w).mult + (singletonAutoConfig w).conv +
        Clock.coefficientLatency (singletonAutoConfig w).bram (singletonAutoConfig w).fan =
        2 + w.multLatency + w.convLatency := by
      have hbr : (singletonAutoConfig w).bram = 1 := rfl
      have hfa : (singletonAutoConfig w).fan = 0 := rfl
      have hcl : Clock.coefficientLatency 1 0 = 2 := rfl
      rw [hmult, hconv, hbr, hfa, hcl]
      omega
    rw [hlat, Pipeline.delay_eq]
    simp [nonzeroInput]

/- Constructive nonzero witnesses for every resolved configuration. -/

/-- One nonzero coefficient bank, encoded as the signed word -1 at every
phase. The rational table records that word's exact fixed-point value.
The already-resolved growth remains an independent model input, as in the
complete contract; no floating callback or vendor ROM conversion is asserted. -/
def universalCoefficientImage (c : Config) : Coefficients c where
  idealDenominator := 2 ^ (c.coeffBits - 1)
  denominator_positive := Nat.two_pow_pos _
  idealNumerator := fun index => if index / c.samples = c.taps - 1 then -1 else 0
  encoded := fun index =>
    if index / c.samples = c.taps - 1 then BitVec.ofInt c.coeffBits (-1) else 0

theorem signed_negative_one (width : Nat) (positive : 0 < width) :
    (BitVec.ofInt width (-1)).toInt = -1 := by
  have powerPositive : 0 < (2 : Int) ^ (width - 1) := Int.pow_pos (by decide)
  exact BitVec.toInt_ofInt_eq_self positive (by omega) (by omega)

theorem universal_coefficient_rom (c : Config) (lane : Lane c) (tap phase : Nat)
    (phasePresent : phase < c.phases) :
    coefficientROM c (universalCoefficientImage c) lane.val tap phase =
      if tap = c.taps - 1 then BitVec.ofInt c.coeffBits (-1) else 0 := by
  have bank := (coefficientIndex_decompose c (tap := tap) lane.isLt phasePresent).1
  simp only [coefficientROM, universalCoefficientImage, bank]

theorem universal_coefficient_stage (c : Config) (sync : Nat → Bool)
    (lane : Lane c) (stage t : Nat) (inside : stage < c.taps) (filled : c.front ≤ t) :
    (Casper.PfbFir.Clock.coefficientSpec 0 c.bram c.fan c.phases
      (coefficientROM c (universalCoefficientImage c) lane.val (c.taps - 1 - stage)) sync t).toInt =
      if stage = 0 then -1 else 0 := by
  have bramFilled : c.bram + 1 ≤ t := by
    have front : c.front = c.bram + c.fan + 1 := rfl
    omega
  have frontFilled : Casper.PfbFir.Clock.coefficientLatency c.bram c.fan ≤ t := filled
  simp only [Casper.PfbFir.Clock.coefficientSpec, bramFilled, frontFilled, ↓reduceIte]
  rw [universal_coefficient_rom c lane _ _ (Nat.mod_lt _ c.phases_positive)]
  have bank : c.taps - 1 - stage = c.taps - 1 ↔ stage = 0 := by
    have one := c.taps_pos
    omega
  simp only [bank]
  split
  · exact signed_negative_one c.coeffBits c.coeff_positive
  · simp

/-- An actual input word wide enough to encode the positive magnitude of the
adder's signed minimum. Physical width is independent of mask metadata. -/
def universalInputWord (c : Config) : BitVec (c.adderBits + 1) :=
  BitVec.ofInt (c.adderBits + 1) ((2 : Int) ^ (c.adderBits - 1))

theorem universal_input_code (c : Config) :
    (universalInputWord c).toInt = (2 : Int) ^ (c.adderBits - 1) := by
  have exponent : c.adderBits - 1 + 1 = c.adderBits := by
    have positive := c.adder_positive
    omega
  have powers : (2 : Int) ^ c.adderBits = (2 : Int) ^ (c.adderBits - 1) * 2 := by
    calc
      _ = (2 : Int) ^ (c.adderBits - 1 + 1) :=
        congrArg (fun n => (2 : Int) ^ n) exponent.symm
      _ = _ := by rw [Int.pow_add]; rfl
  have positive : 0 < (2 : Int) ^ (c.adderBits - 1) := Int.pow_pos (by decide)
  unfold universalInputWord
  apply BitVec.toInt_ofInt_eq_self (by omega)
  · simp only [Nat.add_sub_cancel]
    rw [powers]
    omega
  · simp only [Nat.add_sub_cancel]
    rw [powers]
    omega

def universalInput (c : Config) (sync : Nat → Bool) :
    Input c (fun _ _ => c.adderBits + 1) :=
  ⟨fun _ _ _ => universalInputWord c, sync⟩

theorem universal_input_width_legal (c : Config) :
    WidthLegal c (fun _ _ => c.adderBits + 1) := by
  intro _ _
  change 0 < c.adderBits + 1
  omega

theorem universal_product_spec (c : Config) (sync : Nat → Bool)
    (p : Pol c) (lane : Lane c) (stage t : Nat)
    (inside : stage < c.taps) (filled : c.front + c.mult ≤ t) :
    productSpec c (universalCoefficientImage c) (fun _ _ => c.adderBits + 1)
      (universalInput c sync) p lane stage t =
      if stage = 0 then -(2 : Int) ^ (c.adderBits - 1) else 0 := by
  have multFilled : c.mult ≤ t := by omega
  have frontFilled : c.front ≤ t - c.mult := by omega
  unfold productSpec
  simp only [multFilled, ↓reduceIte, universalInput]
  rw [universal_coefficient_stage c sync lane stage _ inside frontFilled]
  by_cases first : stage = 0
  · subst stage
    simp only [Nat.zero_mul, Nat.add_zero, frontFilled, ↓reduceIte,
      inputCode, universal_input_code]
    omega
  · simp [first]

/-- Every resolved configuration (`T = 1` and `T ≥ 2`) has actual input/ROM
witnesses that produce a nonzero output at every post-fill clock, including
automatic width, one phase, one coefficient bit, and signed binary-point
metadata. The construction is existential over physical input widths and ROM
data; it makes no such claim for a fixed zero ROM or a fixed narrow physical
input type. -/
theorem every_configuration_nonzero_value (c : Config) (sync : Nat → Bool)
    (p : Pol c) (lane : Lane c) (t : Nat)
    (filled : c.front + c.mult + c.tail ≤ t) :
    ((runCircuit c (universalCoefficientImage c) (fun _ _ => c.adderBits + 1)
      (universalInput c sync) t).data p lane).toInt =
      -(2 : Int) ^ (c.outputBits - 1) := by
  change (outputData c (universalCoefficientImage c) (fun _ _ => c.adderBits + 1)
    (universalInput c sync) p lane t).toInt = _
  rw [outputData_correct]
  have tailFilled : c.tail ≤ t := by omega
  unfold valueSpec
  simp only [tailFilled, ↓reduceIte]
  have sum : Tree.sumFirst c.taps (fun stage =>
      productSpec c (universalCoefficientImage c) (fun _ _ => c.adderBits + 1)
        (universalInput c sync) p lane stage (t - c.tail)) =
      -(2 : Int) ^ (c.adderBits - 1) := by
    calc
      _ = Tree.sumFirst c.taps
          (fun stage => if stage = 0 then -(2 : Int) ^ (c.adderBits - 1) else 0) := by
        apply Tree.sumFirst_congr
        intro stage inside
        exact universal_product_spec c sync p lane stage _ inside (by omega)
      _ = _ := Numeric.sum_first_only c.taps (by have h := c.taps_pos; omega) _
  rw [sum]
  have positive : 0 < (2 : Int) ^ (c.adderBits - 1) := Int.pow_pos (by decide)
  have htree : Casper.PfbFir.Numeric.treeResult c.adderBits c.taps (-(2 : Int) ^ (c.adderBits - 1)) =
      -(2 : Int) ^ (c.adderBits - 1) := by
    unfold Casper.PfbFir.Numeric.treeResult
    split
    · exact Casper.PfbFir.Numeric.wrap_of_bounds c.adderBits c.adder_positive _
        (Int.le_refl _) (by omega)
    · rfl
  rw [htree]
  exact Casper.PfbFir.Numeric.convert_signed_minimum c.quantization c.adderBits c.outputBits
    c.adder_positive c.output_positive

theorem every_configuration_nonzero_word (c : Config) (sync : Nat → Bool)
    (p : Pol c) (lane : Lane c) (t : Nat)
    (filled : c.front + c.mult + c.tail ≤ t) :
    (runCircuit c (universalCoefficientImage c) (fun _ _ => c.adderBits + 1)
      (universalInput c sync) t).data p lane ≠ 0 := by
  intro zero
  have value := every_configuration_nonzero_value c sync p lane t filled
  rw [zero] at value
  have positive : 0 < (2 : Int) ^ (c.outputBits - 1) := Int.pow_pos (by decide)
  have zeroCode : (0 : BitVec c.outputBits).toInt = 0 := by simp
  rw [zeroCode] at value
  omega

theorem every_configuration_has_nonzero_input (c : Config) :
    ∃ (width : Pol c → Lane c → Nat) (coeff : Coefficients c) (x : Input c width),
      WidthLegal c width ∧ ∀ p lane t, c.front + c.mult + c.tail ≤ t →
        (runCircuit c coeff width x t).data p lane ≠ 0 := by
  refine ⟨(fun _ _ => c.adderBits + 1), universalCoefficientImage c,
    universalInput c (fun _ => false), universal_input_width_legal c, ?_⟩
  intro p lane t filled
  exact every_configuration_nonzero_word c (fun _ => false) p lane t filled

end Casper.PfbFirReal
