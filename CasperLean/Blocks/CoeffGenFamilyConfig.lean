import CasperLean.Blocks.CosinFamilyConfig
import CasperLean.Blocks.FeedbackOscConfig

/-!
Resolved source construction, MATLAB value/cache/callback semantics, and
structural topology for the exact catalog entry
`casper_library_ffts_twiddle_coeff_gen/coeff_gen`, repository
`https://github.com/xzackli/mlib_devel`, branch `refs/heads/m2025a`,
commit `6989d899ee09873333fdad1b6c182869bcfa027f`.

Every public integer parameter remains signed. `AdapterError` names boundaries
of the resolved mathematical domain, not invented MATLAB error messages.
`SourceError` models every explicit `error(...)` guard in `coeff_gen_timing.m`,
`coeff_gen_init.m`, and `doubles2unsigned.m`. The two accepted child resolvers
(`Casper.Blocks.CosinFamily` and `Casper.FeedbackOsc`) retain their separate
source and adapter outcomes.
-/

namespace Casper.CoeffGenFamily

structure Parameters where
  fftSize : Int := 6
  coeffs : List Int := [4]
  coeffBitWidth : Int := 18
  stepPeriod : Int := 0
  async : Bool := false
  misc : Bool := false
  bramLatency : Int := 2
  multLatency : Int := 2
  addLatency : Int := 1
  convLatency : Int := 2
  coeffsBitLimit : Int := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  coeffGeneration : Bool := true
  calBits : Int := 1
  floating : Bool := false
  floatSelection : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  rotationBits : Int := 25
  quantization : Casper.FeedbackOsc.Rounding := .nearestEven
  regRetiming : Bool := true
  deriving DecidableEq, Repr

def initializerDefaults : Parameters := {}

/-- The saved SID 2 mask is empty with FFTSize=0; the fallback is FFTSize=6. -/
def libraryDefaults : Parameters := { fftSize := 0 }

def drawingVersion : Nat := 8
def initVersion : Nat := 4
def vmcParameterVersion : Nat := 3

def selectedFormat (p : Parameters) : Casper.Blocks.CosinFamily.Format :=
  Casper.Blocks.CosinFamily.selectFormat p.floating p.floatSelection

def effectiveWidth (p : Parameters) : Int :=
  if p.floating then if p.floatSelection = 2 then p.expWidth + p.fracWidth else 32
  else p.coeffBitWidth

def oscillatorCoeffBitWidth (p : Parameters) : Int := p.coeffBitWidth

def resolvedExpWidth (p : Parameters) : Int :=
  if p.floating && p.floatSelection == 2 then p.expWidth else 8

def resolvedFracWidth (p : Parameters) : Int :=
  if p.floating && p.floatSelection == 2 then p.fracWidth else 24

/-- Exact dyadic rational powers, retaining negative source exponents. -/
def powTwo (z : Int) : Rat :=
  if z < 0 then 1 / ((2 : Rat) ^ (-z).toNat) else (2 : Rat) ^ z.toNat

def isPowerTwo (n : Nat) : Bool := n != 0 && 2 ^ Nat.log2 n == n

/-- The reduced numerator and denominator determine the exact integral log2. -/
def exactLogTwo (q : Rat) : Option Int :=
  if q ≤ 0 then none
  else if isPowerTwo q.num.toNat && isPowerTwo q.den then
    some ((Nat.log2 q.num.toNat : Int) - (Nat.log2 q.den : Int))
  else none

def floorRat (q : Rat) : Int := q.num / (q.den : Int)

/-- Scalar helper `bit_reverse.m`: lower `bits` bits, reverse their order. -/
def reverseBits : Nat → Nat → Nat
  | 0, _ => 0
  | bits + 1, n => (n % 2) * 2 ^ bits + reverseBits bits (n / 2)

def reversedCoeffs (p : Parameters) : List Int :=
  p.coeffs.map fun n => (reverseBits (p.fftSize - 1).toNat n.toNat : Int)

def coefficientAt (xs : List Int) (i : Nat) : Int := (xs[i]?).getD 0

/-- CASPER-056 fix (`coeff_gen_timing.m:28-29,37-38`): `steps = diff(xs);
all(steps == steps(1))` checks every adjacent difference, including the final
coefficient. -/
def sourceInOrder (xs : List Int) : Bool :=
  (List.range (xs.length - 2)).all fun i =>
    coefficientAt xs (i + 2) - coefficientAt xs (i + 1) ==
      coefficientAt xs (i + 1) - coefficientAt xs i

structure Analysis where
  vlen : Nat
  inOrder : Bool
  bitReversed : Bool
  phaseIndices : List Int
  firstCoeff : Int
  phaseOffset : Int
  phaseStep : Int
  phaseFraction : Rat
  phaseMultiple : Rat
  multipleBits : Option Int
  deriving DecidableEq, Repr

/-- Exact coefficient geometry computed by `coeff_gen_timing.m:12-49` and
`coeff_gen_init.m:143-148`. -/
def analyze (p : Parameters) : Analysis :=
  let vlen := p.coeffs.length
  let br := reversedCoeffs p
  let ordered := decide (2 < vlen) && sourceInOrder p.coeffs
  let bitRev := decide (2 < vlen) && !ordered && sourceInOrder br
  let firstC := coefficientAt p.coeffs 0
  let offset := coefficientAt br 0
  let xs := if ordered then p.coeffs else br
  let step := coefficientAt xs 1 - coefficientAt xs 0
  let logStep := exactLogTwo (step : Rat)
  let multBits : Option Int :=
    if vlen ≤ 2 then none
    else match logStep with
      | none => none
      | some k =>
          if ordered then some (1 + k)
          else some (p.fftSize - (Nat.log2 vlen : Int) - k)
  { vlen := vlen
    inOrder := ordered
    bitReversed := bitRev
    phaseIndices := br
    firstCoeff := firstC
    phaseOffset := offset
    phaseStep := step
    phaseFraction := (offset : Rat) / powTwo p.fftSize
    phaseMultiple := (offset : Rat) / (vlen : Rat)
    multipleBits := multBits }

inductive SourceError where
  | emptyCoefficientVector
  | invalidCounterParameters
  | orderedNonzeroInitialPhase
  | unsupportedCoefficientOrder
  | phaseNotMultipleOfLength
  | invalidPhaseStride
  | invalidOscillatorBramLatency
  | wideStaticConstantAbove64
  | wideExplicitRomAbove64
  deriving DecidableEq, Repr

/-- Explicit validation order for `vlen > 2` in `coeff_gen_timing.m:27-48`. -/
def validateSource (a : Analysis) : Option SourceError :=
  if a.vlen ≤ 2 then none
  else if a.inOrder then
    if a.firstCoeff != 0 then some .orderedNonzeroInitialPhase
    else if a.phaseStep ≤ 0 ∨ a.multipleBits = none then some .invalidPhaseStride
    else none
  else if !a.bitReversed then some .unsupportedCoefficientOrder
  else if a.phaseMultiple.den != 1 then some .phaseNotMultipleOfLength
  else if a.phaseStep ≤ 0 ∨ a.multipleBits = none then some .invalidPhaseStride
  else none

/-- Declarative priority-sensitive validation contract for `vlen > 2`,
independent of the nested conditional implementation in `validateSource`. -/
def ValidationSpecification (a : Analysis) (r : Option SourceError) : Prop :=
  if a.vlen ≤ 2 then r = none
  else
    let ordErr := a.inOrder = true ∧ a.firstCoeff ≠ 0
    let unrecErr := a.inOrder = false ∧ a.bitReversed = false
    let multErr := a.inOrder = false ∧ a.bitReversed = true ∧ a.phaseMultiple.den ≠ 1
    let strideErr := a.phaseStep ≤ 0 ∨ a.multipleBits = none
    match r with
    | some .orderedNonzeroInitialPhase => ordErr
    | some .unsupportedCoefficientOrder => unrecErr
    | some .phaseNotMultipleOfLength => multErr
    | some .invalidPhaseStride =>
        (a.inOrder = true ∧ a.firstCoeff = 0 ∧ strideErr) ∨
        (a.inOrder = false ∧ a.bitReversed = true ∧ a.phaseMultiple.den = 1 ∧ strideErr)
    | none =>
        (a.inOrder = true ∧ a.firstCoeff = 0 ∧ ¬strideErr) ∨
        (a.inOrder = false ∧ a.bitReversed = true ∧ a.phaseMultiple.den = 1 ∧ ¬strideErr)
    | _ => False

/-- Exact lookup latency formula from `coeff_gen_timing.m:55`. -/
def expectedLookupLatency (p : Parameters) : Nat :=
  p.addLatency.toNat + p.convLatency.toNat + p.bramLatency.toNat + 2 +
    (if p.floating then p.convLatency.toNat else 0)

def waveAt (quadrant : Int) : Casper.Blocks.CosinFamily.Wave :=
  if quadrant % 4 = 0 then .cos
  else if quadrant % 4 = 1 then .negSin
  else if quadrant % 4 = 2 then .negCos
  else .sin

structure StoragePlan where
  quadrant : Int
  residualPhase : Rat
  derivable : Bool
  canPack : Bool
  initialVolume : Rat
  sharedVolume : Rat
  initialNBrams : Rat
  sharedNBrams : Rat
  decimatedVolume : Rat
  decimatedNBrams : Rat
  initialStore : Int
  useBram : Bool
  expandedStore : Int
  expandedVolume : Rat
  expandedNBrams : Rat
  packed : Bool
  store : Int
  volume : Rat
  nBrams : Rat
  explicitTable : Bool
  deriving DecidableEq, Repr

/-- Final optimizer stage: shared-BRAM repacking and explicit-table guard
(`coeff_gen_init.m:375-383`). -/
def storagePlanAssemble (p : Parameters) (multipleBits : Int) (quadrant : Int)
    (phase : Rat) (derivable canPack sharing : Bool)
    (v0 v1 n0 n1 v2 n2 : Rat) (s0 : Int) (bram : Bool) (s1 : Int) (v3 n3 : Rat) :
    StoragePlan :=
  let repack := sharing && bram && canPack && decide (n3 ≤ 1 / 2)
  let packed := !sharing || repack
  { quadrant := quadrant, residualPhase := phase, derivable := derivable,
    canPack := canPack, initialVolume := v0, sharedVolume := v1,
    initialNBrams := n0, sharedNBrams := n1,
    decimatedVolume := v2, decimatedNBrams := n2,
    initialStore := s0, useBram := bram, expandedStore := s1,
    expandedVolume := v3, expandedNBrams := n3,
    packed := packed, store := s1,
    volume := if repack then v3 * 2 else v3,
    nBrams := if repack then n3 * 2 else n3,
    explicitTable := packed && decide (2 * effectiveWidth p > 64) && decide (s1 = multipleBits) }

/-- Memory-threshold (`bram_latency > 0 && coeffs_volume > 2^coeffs_bit_limit`)
and BRAM expansion stage (`coeff_gen_init.m:352-369`). -/
def storagePlanFromDecimated (p : Parameters) (multipleBits : Int) (quadrant : Int)
    (phase : Rat) (derivable canPack sharing : Bool) (v0 v1 n0 n1 : Rat) (s0 : Int)
    (v2 n2 : Rat) : StoragePlan :=
  let bram := decide (0 < p.bramLatency) && decide (powTwo p.coeffsBitLimit < v2)
  let expand := bram && derivable && p.coeffDecimation && decide (n2 < 1)
  let s1 := if expand then
      if n2 ≤ 1 / 4 then multipleBits else if n2 ≤ 1 / 2 then max 1 multipleBits else 2
    else s0
  storagePlanAssemble p multipleBits quadrant phase derivable canPack sharing
    v0 v1 n0 n1 v2 n2 s0 bram s1
    (if expand then v2 * powTwo (s0 - s1) else v2)
    (if expand then n2 * powTwo (s0 - s1) else n2)

/-- Decimation stage after coefficient sharing (`coeff_gen_init.m:341-347`).
Uses updated `n1` (`sharedNBrams`) when decimation does not run (CASPER-331). -/
def storagePlanFromShared (p : Parameters) (tableBits : Nat) (multipleBits : Int)
    (quadrant : Int) (phase : Rat) (derivable canPack sharing : Bool)
    (v0 n0 v1 n1 : Rat) : StoragePlan :=
  let decimate := derivable && p.coeffDecimation && decide (6 < tableBits)
  let v2 := if decimate then v1 / powTwo (2 - multipleBits) else v1
  storagePlanFromDecimated p multipleBits quadrant phase derivable canPack sharing
    v0 v1 n0 n1 (if decimate then 2 else multipleBits) v2
    (if decimate then v2 / 18432 else n1)

/-- Source-ordered lookup storage optimizer (`coeff_gen_init.m:237-383`).
CASPER-331 fix: sharing immediately updates `n_brams = coeffs_volume / 18432`. -/
def storagePlan (p : Parameters) (a : Analysis) (tableBits : Nat)
    (multipleBits : Int) : StoragePlan :=
  let quadrant := floorRat (a.phaseFraction * 4)
  let phase := a.phaseFraction - (quadrant : Rat) / 4
  let derivable := phase == 0 && decide (multipleBits ≤ 2)
  let canPack := !p.floating && decide (effectiveWidth p * 2 ≤ 36)
  let v0 : Rat := (p.coeffs.length : Rat) * 2 * (effectiveWidth p : Rat)
  let n0 := v0 / 18432
  let sharing := derivable && p.coeffSharing
  let v1 := if sharing then v0 / 2 else v0
  let n1 := if sharing then v1 / 18432 else n0
  storagePlanFromShared p tableBits multipleBits quadrant phase derivable canPack sharing
    v0 n0 v1 n1

def cosinRaw (p : Parameters) (tableBits : Nat)
    (multipleBits : Int) (s : StoragePlan) : Casper.Blocks.CosinFamily.RawConfig :=
  { output0 := waveAt s.quadrant, output1 := some (waveAt (s.quadrant + 1)),
    indepTheta := false,
    phaseNumerator := s.residualPhase.num, phaseDenominator := s.residualPhase.den,
    fraction := multipleBits, store := s.store, tableBits := tableBits,
    width := effectiveWidth p, binaryPoint := effectiveWidth p - 1,
    bramLatency := p.bramLatency, addLatency := p.addLatency,
    muxLatency := 1, negLatency := 0, convLatency := p.convLatency,
    packed := s.packed, misc := p.misc || p.async,
    memory := if s.useBram then .block else .distributed,
    format := selectedFormat p,
    expWidth := resolvedExpWidth p, fracWidth := resolvedFracWidth p }

/-- Oscillator child parameters (`coeff_gen_init.m:479-527`). Uses the fixed
internal width `osc_coeff_bit_width` (`p.coeffBitWidth`), `cal_bits = max(1, cal_bits)`,
`pipeline_delay_bits` from `feedback_osc_timing`, and `bram_latency > 0`. -/
def oscillatorParameters (p : Parameters) (a : Analysis) (tableBits : Nat)
    (multipleBits : Int) (pipelineDelayBits : Nat) : Casper.FeedbackOsc.Parameters :=
  let cal := max 1 p.calBits
  let oscVol : Rat := powTwo ((pipelineDelayBits : Int) + cal) * (oscillatorCoeffBitWidth p : Rat) * 2
  { nBits := oscillatorCoeffBitWidth p, rotationBits := p.rotationBits,
    phaseInitial := a.phaseFraction,
    phaseStepBits := multipleBits + (tableBits : Int), phaseStepsBits := tableBits,
    refBits := cal,
    bramLatency := p.bramLatency, multLatency := p.multLatency,
    addLatency := p.addLatency, convLatency := p.convLatency,
    memory := if 0 < p.bramLatency ∧ powTwo p.coeffsBitLimit < oscVol
      then .blockRam else .distributed,
    quantization := p.quantization }

/-- Probe parameters passed to `feedback_osc_timing` in `coeff_gen_timing.m:57-62`. -/
def oscillatorProbeParameters (p : Parameters) (tableBits : Nat) :
    Casper.FeedbackOsc.Parameters :=
  { nBits := oscillatorCoeffBitWidth p, rotationBits := p.rotationBits,
    phaseInitial := 0, phaseStepBits := tableBits, phaseStepsBits := tableBits,
    refBits := max 1 p.calBits,
    bramLatency := p.bramLatency, multLatency := p.multLatency,
    addLatency := p.addLatency, convLatency := p.convLatency,
    memory := .distributed, quantization := p.quantization }

inductive OscillatorFeasibility where
  | logDomainBoundary
  | invalidBramLatency
  | feasible (timing : Casper.FeedbackOsc.TimingChoice)
  | fallbackToLookup
  deriving DecidableEq, Repr

/-- Exact `feedback_osc_timing` preflight inside `coeff_gen_timing.m:56-73`
(CASPER-185 fix). When `fits` holds at `bram_latency = 0` but `bram_latency`
exceeds `working_cycle - mux_latency`, raises `InvalidBramLatency` before
rewiring. Other misfits fall back cleanly to lookup. -/
def checkOscillatorFeasibility (p : Parameters) (tableBits : Nat) :
    OscillatorFeasibility :=
  let probe := oscillatorProbeParameters p tableBits
  match Casper.FeedbackOsc.chooseTiming probe with
  | .logDomainBoundary => .logDomainBoundary
  | .tooManyReferences => .fallbackToLookup
  | .chosen t =>
      let fitsBase :=
        decide (0 < p.coeffBitWidth) && decide (p.coeffBitWidth ≤ 32) &&
        decide (0 < p.rotationBits) && decide (0 ≤ (t.wcl : Int) - (t.muxLatency : Int))
      if !fitsBase then .fallbackToLookup
      else if p.bramLatency > (t.wcl : Int) - (t.muxLatency : Int) then .invalidBramLatency
      else .feasible t

structure StaticConfig where
  source : Parameters
  width : Nat
  widthPositive : 0 < width
  format : Casper.Blocks.CosinFamily.Format
  expWidth : Nat
  fracWidth : Nat
  floatDomain : format = .fixed ∨ (0 < expWidth ∧ 0 < fracWidth)
  wideSplit : Bool
  fftSize : Int
  phaseIndex : Nat
  deriving Repr

inductive LookupMode where
  | cosin
      (plan : StoragePlan)
      (childRaw : Casper.Blocks.CosinFamily.RawConfig)
      (child : Casper.Blocks.CosinFamily.Config)
      (childReady : Casper.Blocks.CosinFamily.resolveRaw childRaw = .active child)
  | explicit
      (plan : Option StoragePlan)
      (useBram : Bool)
      (canPack : Bool)
      (wideSplit : Bool)
      (format : Casper.Blocks.CosinFamily.Format)
      (width : Nat)
      (widthPositive : 0 < width)
      (expWidth : Nat)
      (fracWidth : Nat)
      (floatDomain : format = .fixed ∨ (0 < expWidth ∧ 0 < fracWidth))
      (bramLatency : Nat)
      (addressDelay : Nat)
  deriving Repr

structure LookupConfig where
  source : Parameters
  tableBits : Nat
  multipleBits : Option Int
  stepPeriod : Nat
  reverseAddress : Bool
  analysis : Analysis
  mode : LookupMode
  modeSource :
    match mode with
    | .cosin plan childRaw _ _ =>
        ∃ mb, multipleBits = some mb ∧
          plan = storagePlan source analysis tableBits mb ∧
          childRaw = cosinRaw source tableBits mb plan
    | .explicit _ _ _ _ format width _ expW fracW _ bramL addrD =>
        format = selectedFormat source ∧
        width = (effectiveWidth source).toNat ∧
        expW = (resolvedExpWidth source).toNat ∧
        fracW = (resolvedFracWidth source).toNat ∧
        bramL = source.bramLatency.toNat ∧
        addrD = source.addLatency.toNat + source.convLatency.toNat + 2 +
          (if source.floating then source.convLatency.toNat else 0)
  deriving Repr

def LookupConfig.outputFormat (c : LookupConfig) : Casper.Blocks.CosinFamily.Format :=
  match c.mode with
  | .cosin _ _ child _ => child.format
  | .explicit _ _ _ _ fmt _ _ _ _ _ _ _ => fmt

def LookupConfig.outputWidth (c : LookupConfig) : Nat :=
  match c.mode with
  | .cosin _ _ child _ =>
      if child.format = .fixed then child.width
      else Casper.Blocks.CosinFamily.resolvedExpWidth child +
        Casper.Blocks.CosinFamily.resolvedFracWidth child
  | .explicit _ _ _ _ _ w _ _ _ _ _ _ => w

def lookupLatency (c : LookupConfig) : Nat :=
  match c.mode with
  | .cosin _ _ child _ => Casper.Blocks.CosinFamily.totalLatency child
  | .explicit _ _ _ _ _ _ _ _ _ _ bramL addrD => addrD + bramL

structure OscConfig where
  source : Parameters
  stepPeriod : Nat
  analysis : Analysis
  pipelineDelayBits : Nat
  childParameters : Casper.FeedbackOsc.Parameters
  child : Casper.FeedbackOsc.Effective
  childReady : Casper.FeedbackOsc.resolveConfig childParameters = .ready child
  outputFormat : Casper.Blocks.CosinFamily.Format
  outputWidth : Nat
  outputExpWidth : Nat
  outputFracWidth : Nat
  outputFloatDomain : outputFormat = .fixed ∨ (0 < outputExpWidth ∧ 0 < outputFracWidth)
  outputWidthEq : outputFormat ≠ .fixed → outputWidth = outputExpWidth + outputFracWidth
  extraConvertLatency : Nat
  extraConvertLatencyZero : outputFormat = .fixed → extraConvertLatency = 0
  deriving Repr

inductive Config where
  | constant (config : StaticConfig)
  | lookup (config : LookupConfig)
  | oscillator (config : OscConfig)
  deriving Repr

def Config.source : Config → Parameters
  | .constant c => c.source
  | .lookup c => c.source
  | .oscillator c => c.source

inductive AdapterError where
  | negativeBitgetOperand
  | nonpositiveStaticWidth
  | nonpositiveFloatingWidths
  | negativeLatency
  | nonpositiveLogarithmArgument
  | phaseQuadrantOutsideTable
  deriving DecidableEq, Repr

inductive Resolution where
  | empty
  | adapterError (reason : AdapterError)
  | sourceError (reason : SourceError)
  | childCosin (result : Casper.Blocks.CosinFamily.RawResolution)
  | childOsc (result : Casper.FeedbackOsc.ConfigResult)
  | ready (config : Config)
  deriving Repr

def resolveExplicitLookup (p : Parameters) (a : Analysis) (tableBits : Nat)
    (multipleBits : Option Int) (plan : Option StoragePlan) : Resolution :=
  if hfl : p.floating ∧ p.floatSelection = 2 ∧ (p.expWidth ≤ 0 ∨ p.fracWidth ≤ 0) then
    .adapterError .nonpositiveFloatingWidths
  else if hw : effectiveWidth p ≤ 0 then
    .adapterError .nonpositiveStaticWidth
  else if hlat : p.bramLatency < 0 ∨ p.addLatency < 0 ∨ p.convLatency < 0 then
    .adapterError .negativeLatency
  else if !p.floating ∧ 64 < effectiveWidth p then
    .sourceError .wideExplicitRomAbove64
  else
    let fmt := selectedFormat p
    let w := (effectiveWidth p).toNat
    let ew := (resolvedExpWidth p).toNat
    let fw := (resolvedFracWidth p).toNat
    let canPack := !p.floating && decide (2 * effectiveWidth p ≤ 36)
    let wideSplit := !p.floating && decide (53 < effectiveWidth p)
    let vol : Rat := match plan with
      | some s => s.volume
      | none => (p.coeffs.length : Rat) * 2 * (effectiveWidth p : Rat)
    let useBram := decide (0 < p.bramLatency) && decide (powTwo p.coeffsBitLimit < vol)
    let bramL := p.bramLatency.toNat
    let addrD := p.addLatency.toNat + p.convLatency.toNat + 2 +
      (if p.floating then p.convLatency.toNat else 0)
    have hfd : fmt = .fixed ∨ (0 < ew ∧ 0 < fw) := by
      cases hf : p.floating with
      | false =>
        left
        simp [fmt, selectedFormat, Casper.Blocks.CosinFamily.selectFormat, hf]
      | true =>
        right
        by_cases hs : p.floatSelection = 2
        · have hne : ¬(p.expWidth ≤ 0 ∨ p.fracWidth ≤ 0) := fun h => hfl ⟨hf, hs, h⟩
          simp only [ew, fw, resolvedExpWidth, resolvedFracWidth, hf, hs, beq_self_eq_true,
            Bool.and_self, ↓reduceIte]
          omega
        · simp [ew, fw, resolvedExpWidth, resolvedFracWidth, hf, hs]
    .ready (.lookup
      { source := p, tableBits := tableBits, multipleBits := multipleBits,
        stepPeriod := p.stepPeriod.toNat, reverseAddress := false, analysis := a,
        mode := .explicit plan useBram canPack wideSplit fmt w (by omega) ew fw hfd bramL addrD,
        modeSource := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ })

def resolveLookup (p : Parameters) (a : Analysis) (tableBits : Nat)
    (multipleBits : Int) : Resolution :=
  let s := storagePlan p a tableBits multipleBits
  if s.quadrant < 0 ∨ 4 ≤ s.quadrant then .adapterError .phaseQuadrantOutsideTable
  else if s.explicitTable then
    resolveExplicitLookup p a tableBits (some multipleBits) (some s)
  else
    let raw := cosinRaw p tableBits multipleBits s
    match hr : Casper.Blocks.CosinFamily.resolveRaw raw with
    | .active c => .ready (.lookup
        { source := p, tableBits := tableBits, multipleBits := some multipleBits,
          stepPeriod := p.stepPeriod.toNat,
          reverseAddress := a.inOrder, analysis := a,
          mode := .cosin s raw c hr,
          modeSource := ⟨multipleBits, rfl, rfl, rfl⟩ })
    | other => .childCosin other

def resolveOscillator (p : Parameters) (a : Analysis) (tableBits : Nat)
    (multipleBits : Int) (pipelineDelayBits : Nat) : Resolution :=
  if hfl : p.floating ∧ p.floatSelection = 2 ∧ (p.expWidth ≤ 0 ∨ p.fracWidth ≤ 0) then
    .adapterError .nonpositiveFloatingWidths
  else
    let params := oscillatorParameters p a tableBits multipleBits pipelineDelayBits
    match hr : Casper.FeedbackOsc.resolveConfig params with
    | .ready c =>
        let fmt := selectedFormat p
        let ow := (effectiveWidth p).toNat
        let ew := (resolvedExpWidth p).toNat
        let fw := (resolvedFracWidth p).toNat
        have hfd : fmt = .fixed ∨ (0 < ew ∧ 0 < fw) := by
          cases hf : p.floating with
          | false =>
            left
            simp [fmt, selectedFormat, Casper.Blocks.CosinFamily.selectFormat, hf]
          | true =>
            right
            by_cases hs : p.floatSelection = 2
            · have hne : ¬(p.expWidth ≤ 0 ∨ p.fracWidth ≤ 0) := fun h => hfl ⟨hf, hs, h⟩
              simp only [ew, fw, resolvedExpWidth, resolvedFracWidth, hf, hs, beq_self_eq_true,
                Bool.and_self, ↓reduceIte]
              omega
            · simp [ew, fw, resolvedExpWidth, resolvedFracWidth, hf, hs]
        have hweq : fmt ≠ .fixed → ow = ew + fw := by
          intro hnf
          cases hf : p.floating with
          | false =>
            exfalso; apply hnf
            simp [fmt, selectedFormat, Casper.Blocks.CosinFamily.selectFormat, hf]
          | true =>
            by_cases hs : p.floatSelection = 2
            · have hne : ¬(p.expWidth ≤ 0 ∨ p.fracWidth ≤ 0) := fun h => hfl ⟨hf, hs, h⟩
              simp only [ow, ew, fw, effectiveWidth, resolvedExpWidth, resolvedFracWidth,
                hf, hs, ↓reduceIte, beq_self_eq_true, Bool.and_self]
              omega
            · simp [ow, ew, fw, effectiveWidth, resolvedExpWidth, resolvedFracWidth, hf, hs]
        .ready (.oscillator
          { source := p, stepPeriod := p.stepPeriod.toNat, analysis := a,
            pipelineDelayBits := pipelineDelayBits,
            childParameters := params, child := c, childReady := hr,
            outputFormat := fmt, outputWidth := ow,
            outputExpWidth := ew, outputFracWidth := fw,
            outputFloatDomain := hfd, outputWidthEq := hweq,
            extraConvertLatency := if p.floating then p.convLatency.toNat else 0,
            extraConvertLatencyZero := by
              intro hfx
              cases hf : p.floating with
              | false => rfl
              | true =>
                by_cases hs : p.floatSelection = 2 <;>
                  simp [fmt, selectedFormat, Casper.Blocks.CosinFamily.selectFormat, hf, hs] at hfx })
    | other => .childOsc other

/-- Dynamic resolution following `coeff_gen_timing.m:21-74` and
`coeff_gen_init.m:213-638` in exact source order. -/
def resolveDynamic (p : Parameters) : Resolution :=
  if !(isPowerTwo p.coeffs.length) ∨ p.stepPeriod < 0 then
    .sourceError .invalidCounterParameters
  else
    let a := analyze p
    let tableBits := Nat.log2 p.coeffs.length
    if p.coeffs.length = 2 then
      resolveExplicitLookup p a tableBits none none
    else
      match validateSource a with
      | some e => .sourceError e
      | none =>
          let multipleBits := a.multipleBits.getD 0
          if !a.inOrder && p.coeffGeneration then
            match checkOscillatorFeasibility p tableBits with
            | .logDomainBoundary => .adapterError .nonpositiveLogarithmArgument
            | .invalidBramLatency => .sourceError .invalidOscillatorBramLatency
            | .feasible t => resolveOscillator p a tableBits multipleBits t.wclBits
            | .fallbackToLookup => resolveLookup p a tableBits multipleBits
          else
            resolveLookup p a tableBits multipleBits

/-- Resolved-domain adapter. `FFTSize = 0` empty template is first; empty
`Coeffs` is an explicit `SourceError`; singleton branch supports fixed, wide
fixed split (`53 < w ≤ 64`), and floating-point (`Single`/`Custom`) formats. -/
def resolve (p : Parameters) : Resolution :=
  if p.fftSize = 0 then .empty
  else if p.coeffs.isEmpty then .sourceError .emptyCoefficientVector
  else if 1 < p.fftSize ∧ p.coeffs.any (fun n => decide (n < 0)) then
    .adapterError .negativeBitgetOperand
  else if p.coeffs.length = 1 then
    if hfl : p.floating ∧ p.floatSelection = 2 ∧ (p.expWidth ≤ 0 ∨ p.fracWidth ≤ 0) then
      .adapterError .nonpositiveFloatingWidths
    else if hw : effectiveWidth p ≤ 0 then
      .adapterError .nonpositiveStaticWidth
    else if !p.floating ∧ 64 < effectiveWidth p then
      .sourceError .wideStaticConstantAbove64
    else
      let fmt := selectedFormat p
      let w := (effectiveWidth p).toNat
      let ew := (resolvedExpWidth p).toNat
      let fw := (resolvedFracWidth p).toNat
      have hfd : fmt = .fixed ∨ (0 < ew ∧ 0 < fw) := by
        cases hf : p.floating with
        | false =>
          left
          simp [fmt, selectedFormat, Casper.Blocks.CosinFamily.selectFormat, hf]
        | true =>
          right
          by_cases hs : p.floatSelection = 2
          · have hne : ¬(p.expWidth ≤ 0 ∨ p.fracWidth ≤ 0) := fun h => hfl ⟨hf, hs, h⟩
            simp only [ew, fw, resolvedExpWidth, resolvedFracWidth, hf, hs, beq_self_eq_true,
              Bool.and_self, ↓reduceIte]
            omega
          · simp [ew, fw, resolvedExpWidth, resolvedFracWidth, hf, hs]
      .ready (.constant
        { source := p, width := w, widthPositive := by omega,
          format := fmt, expWidth := ew, fracWidth := fw, floatDomain := hfd,
          wideSplit := !p.floating && decide (53 < effectiveWidth p),
          fftSize := p.fftSize,
          phaseIndex := reverseBits (p.fftSize - 1).toNat (coefficientAt p.coeffs 0).toNat })
  else resolveDynamic p

def inputPorts (p : Parameters) : List String :=
  if p.fftSize = 0 then [] else
    ["rst"] ++ (if p.async then ["en"] else []) ++ (if p.misc then ["misci"] else [])

def outputPorts (p : Parameters) : List String :=
  if p.fftSize = 0 then [] else
    ["w"] ++ (if p.async then ["dvalid"] else []) ++ (if p.misc then ["misco"] else [])

def phaseFormatSpecifier : String := "%.17g"
def oscillatorWidthExpression : String := "num2str(osc_coeff_bit_width)"
def oscillatorRotationExpression : String := "n_bits_rotation"
def periodCounterImplementationProperty : String := "implementation"

/-! ### Core construction theorems -/

theorem library_empty : resolve libraryDefaults = .empty := by rfl

theorem empty_first (p : Parameters) (h : p.fftSize = 0) : resolve p = .empty := by
  simp [resolve, h]

theorem empty_ports (p : Parameters) (h : p.fftSize = 0) :
    inputPorts p = [] ∧ outputPorts p = [] := by
  simp [inputPorts, outputPorts, h]

theorem fixed_width_preserved (p : Parameters) (h : p.floating = false) :
    effectiveWidth p = p.coeffBitWidth := by simp [effectiveWidth, h]

theorem single_width (p : Parameters) (hf : p.floating = true)
    (hs : p.floatSelection ≠ 2) : effectiveWidth p = 32 := by
  simp [effectiveWidth, hf, hs]

theorem custom_width (p : Parameters) (hf : p.floating = true)
    (hs : p.floatSelection = 2) : effectiveWidth p = p.expWidth + p.fracWidth := by
  simp [effectiveWidth, hf, hs]

/-- CASPER-052 & CASPER-053: singleton branch resolves for fixed (`1..64`, with
wide split above 53), single floating, and custom floating formats, bypassing
dynamic-only parameters. -/
theorem singleton_ready (p : Parameters) (index : Int)
    (hf : p.fftSize ≠ 0) (hc : p.coeffs = [index])
    (hbit : p.fftSize ≤ 1 ∨ 0 ≤ index) (hw : 0 < effectiveWidth p)
    (hfl : p.floating = true → p.floatSelection = 2 → 0 < p.expWidth ∧ 0 < p.fracWidth)
    (hmax : p.floating = false → effectiveWidth p ≤ 64) :
    ∃ c, resolve p = .ready (.constant c) ∧
      c.width = (effectiveWidth p).toNat ∧
      c.format = selectedFormat p ∧
      c.wideSplit = (!p.floating && decide (53 < effectiveWidth p)) ∧
      c.fftSize = p.fftSize ∧
      c.phaseIndex = reverseBits (p.fftSize - 1).toNat index.toNat := by
  have hnw : ¬ effectiveWidth p ≤ 0 := by omega
  have hnfl : ¬ (p.floating = true ∧ p.floatSelection = 2 ∧ (p.expWidth ≤ 0 ∨ p.fracWidth ≤ 0)) := by
    rintro ⟨h1, h2, h3⟩
    have := hfl h1 h2
    omega
  have hnmax : ¬ (p.floating = false ∧ 64 < effectiveWidth p) := by
    rintro ⟨h1, h2⟩
    have := hmax h1
    omega
  by_cases hfb : 1 < p.fftSize
  · have hn : ¬ index < 0 := by omega
    simp [resolve, hf, hc, hfb, hn, hnw, hnfl, hnmax, coefficientAt]
  · simp [resolve, hf, hc, hfb, hnw, hnfl, hnmax, coefficientAt]

theorem negative_fft_singleton_is_represented :
    ∃ c, resolve { fftSize := -2, coeffs := [-9] } = .ready (.constant c) ∧
      c.phaseIndex = 0 := by
  simp [resolve, effectiveWidth, coefficientAt, reverseBits]

theorem fft_one_negative_index_is_represented :
    ∃ c, resolve { fftSize := 1, coeffs := [-9] } = .ready (.constant c) ∧
      c.phaseIndex = 0 := by
  simp [resolve, effectiveWidth, coefficientAt, reverseBits]

theorem source_first_error (a : Analysis) (hv : 2 < a.vlen) (ho : a.inOrder = true)
    (hp : a.firstCoeff ≠ 0) :
    validateSource a = some .orderedNonzeroInitialPhase := by
  have hnv : ¬ a.vlen ≤ 2 := by omega
  simp [validateSource, hnv, ho, hp]

theorem source_validation_contract (a : Analysis) :
    ValidationSpecification a (validateSource a) := by
  by_cases hv : a.vlen ≤ 2
  · simp [ValidationSpecification, validateSource, hv]
  · cases ho : a.inOrder <;> cases hb : a.bitReversed <;>
      by_cases hf : a.firstCoeff = 0 <;> by_cases hd : a.phaseMultiple.den = 1 <;>
      by_cases hs : a.phaseStep ≤ 0 <;> cases hm : a.multipleBits <;>
      simp [ValidationSpecification, validateSource, hv, ho, hb, hf, hd, hs, hm]

/-- CASPER-056 positive contract: `sourceInOrder xs` holds iff every adjacent
pair of differences matches, including the final element. -/
theorem source_in_order_iff_all_adjacent_diffs (xs : List Int) :
    sourceInOrder xs = true ↔
      ∀ i, i + 2 < xs.length →
        coefficientAt xs (i + 2) - coefficientAt xs (i + 1) =
          coefficientAt xs (i + 1) - coefficientAt xs i := by
  simp only [sourceInOrder, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h i hi
    exact h i (by omega)
  · intro h i hi
    exact h i (by omega)

/-- CASPER-331 positive contract: sharing immediately halves `n_brams`, and a
small table without decimation retains the updated `sharedNBrams`. -/
theorem sharing_updates_n_brams (p : Parameters) (a : Analysis)
    (tableBits : Nat) (multipleBits : Int) :
    let s := storagePlan p a tableBits multipleBits
    s.sharedNBrams = s.sharedVolume / 18432 ∧
    (tableBits ≤ 6 → s.decimatedNBrams = s.sharedNBrams) := by
  dsimp only
  constructor
  · unfold storagePlan storagePlanFromShared storagePlanFromDecimated storagePlanAssemble
    by_cases hs : (a.phaseFraction - (floorRat (a.phaseFraction * 4) : Rat) / 4 == 0 &&
        decide (multipleBits ≤ 2) && p.coeffSharing) = true <;> simp [hs]
  · intro ht
    have hnot : ¬ 6 < tableBits := by omega
    simp [storagePlan, storagePlanFromShared, storagePlanFromDecimated,
      storagePlanAssemble, hnot]

theorem memory_threshold_is_strict (p : Parameters) (a : Analysis)
    (tableBits : Nat) (multipleBits : Int) :
    (storagePlan p a tableBits multipleBits).useBram =
      (decide (0 < p.bramLatency) &&
        decide (powTwo p.coeffsBitLimit <
          (storagePlan p a tableBits multipleBits).decimatedVolume)) := by
  rfl

theorem zero_bram_latency_forces_distributed (p : Parameters) (a : Analysis)
    (tableBits : Nat) (multipleBits : Int) (hz : p.bramLatency ≤ 0) :
    (storagePlan p a tableBits multipleBits).useBram = false := by
  have hnot : ¬ 0 < p.bramLatency := by omega
  simp [memory_threshold_is_strict, hnot]

theorem oscillator_inherited_width (p : Parameters) (a : Analysis) (t : Nat)
    (m : Int) (d : Nat) :
    (oscillatorParameters p a t m d).nBits = p.coeffBitWidth ∧
      oscillatorWidthExpression = "num2str(osc_coeff_bit_width)" ∧
      oscillatorRotationExpression = "n_bits_rotation" := ⟨rfl, rfl, rfl⟩

/-- CASPER-348 positive contract: StepPeriod Counter uses `implementation`. -/
theorem period_counter_implementation_spelling :
    periodCounterImplementationProperty = "implementation" := rfl

theorem phase_formatting_full_precision :
    phaseFormatSpecifier = "%.17g" := rfl

/-- CASPER-185 positive contract: whenever `checkOscillatorFeasibility` returns
`.feasible t` and latencies/rotation are in `FeedbackOsc`'s primitive domain,
`Casper.FeedbackOsc.resolveConfig` is guaranteed to succeed with `.ready`. -/
theorem oscillator_timing_matches_child (p : Parameters) (a : Analysis)
    (tableBits : Nat) (multipleBits : Int) (t : Casper.FeedbackOsc.TimingChoice)
    (hf : checkOscillatorFeasibility p tableBits = .feasible t)
    (hb : 0 ≤ p.bramLatency) (hm : 0 ≤ p.multLatency) (ha : 0 ≤ t.addLatency)
    (hc : 0 ≤ p.convLatency) (hrot : 4 * p.rotationBits ≤ 9007199254740992) :
    ∃ e, Casper.FeedbackOsc.resolveConfig
      (oscillatorParameters p a tableBits multipleBits t.wclBits) = .ready e ∧
      e.timing = t := by
  unfold checkOscillatorFeasibility at hf
  cases hct : Casper.FeedbackOsc.chooseTiming (oscillatorProbeParameters p tableBits) with
  | logDomainBoundary => simp [hct] at hf
  | tooManyReferences => simp [hct] at hf
  | chosen t' =>
    simp only [hct] at hf
    split at hf
    · contradiction
    · split at hf
      · contradiction
      · cases hf
        rename_i hfits hbram
        have hfb : 0 < p.coeffBitWidth ∧ p.coeffBitWidth ≤ 32 ∧
            0 < p.rotationBits ∧ 0 ≤ (t.wcl : Int) - (t.muxLatency : Int) := by
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
            not_or] at hfits
          omega
        have hchoose : Casper.FeedbackOsc.chooseTiming
            (oscillatorParameters p a tableBits multipleBits t.wclBits) = .chosen t := by
          have hfl : Casper.FeedbackOsc.fullLoopLatency
              (oscillatorParameters p a tableBits multipleBits t.wclBits) =
              Casper.FeedbackOsc.fullLoopLatency (oscillatorProbeParameters p tableBits) := rfl
          have hcl2 : Casper.FeedbackOsc.compressedLoopLatency
              (oscillatorParameters p a tableBits multipleBits t.wclBits) =
              Casper.FeedbackOsc.compressedLoopLatency (oscillatorProbeParameters p tableBits) := rfl
          have hfp (tc : Casper.FeedbackOsc.TimingChoice) :
              Casper.FeedbackOsc.fitsPeriod
                (oscillatorParameters p a tableBits multipleBits t.wclBits) tc ↔
              Casper.FeedbackOsc.fitsPeriod (oscillatorProbeParameters p tableBits) tc := by
            simp [Casper.FeedbackOsc.fitsPeriod, Casper.FeedbackOsc.clampedReferences,
              oscillatorParameters, oscillatorProbeParameters]
          have hspec := Casper.FeedbackOsc.timing_configuration_contract
            (oscillatorProbeParameters p tableBits)
          rw [hct] at hspec
          rcases hspec with ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, h4, rfl⟩
          · exact Casper.FeedbackOsc.full_timing_selected _ (by rw [hfl]; exact h1)
              ((hfp _).mpr h2)
          · exact Casper.FeedbackOsc.compressed_timing_selected _ (by rw [hfl]; exact h1)
              (fun h => h2 ((hfp _).mp h)) (by rw [hcl2]; exact h3) ((hfp _).mpr h4)
        have hdom : Casper.FeedbackOsc.PrimitiveDomain
            (oscillatorParameters p a tableBits multipleBits t.wclBits) t := by
          unfold Casper.FeedbackOsc.PrimitiveDomain
          simp only [oscillatorParameters, oscillatorCoeffBitWidth]
          omega
        exact ⟨Casper.FeedbackOsc.effective
          (oscillatorParameters p a tableBits multipleBits t.wclBits) t,
          Casper.FeedbackOsc.productive_configuration _ t hchoose hdom, rfl⟩

theorem lookup_child_shape (c : LookupConfig) (plan : StoragePlan)
    (raw : Casper.Blocks.CosinFamily.RawConfig) (child : Casper.Blocks.CosinFamily.Config)
    (hr : Casper.Blocks.CosinFamily.resolveRaw raw = .active child)
    (hm : c.mode = .cosin plan raw child hr) :
    child.indepTheta = false ∧
    child.misc = (c.source.misc || c.source.async) ∧
    child.tableBits = c.tableBits ∧
    child.width = (effectiveWidth c.source).toNat ∧
    child.muxLatency = 1 ∧ child.negLatency = 0 := by
  have hms := c.modeSource
  rw [hm] at hms
  rcases hms with ⟨mb, _, _, hraw⟩
  rcases (Casper.Blocks.CosinFamily.resolveRaw_active_characterization raw child).mp hr with
    ⟨_, he⟩
  rw [he, hraw]
  simp [Casper.Blocks.CosinFamily.adapt, Casper.Blocks.CosinFamily.rawActiveConfig, cosinRaw]

theorem lookup_latency_exact (c : LookupConfig) :
    lookupLatency c = expectedLookupLatency c.source := by
  cases hm : c.mode with
  | cosin plan raw child hr =>
    have hms := c.modeSource
    rw [hm] at hms
    rcases hms with ⟨mb, _, _, hraw⟩
    rcases (Casper.Blocks.CosinFamily.resolveRaw_active_characterization raw child).mp hr with
      ⟨_, he⟩
    simp only [lookupLatency, expectedLookupLatency, hm]
    rw [he, hraw]
    cases hf : c.source.floating with
    | false =>
      simp [Casper.Blocks.CosinFamily.totalLatency, Casper.Blocks.CosinFamily.addressLatency,
        Casper.Blocks.CosinFamily.outputConvertLatency, Casper.Blocks.CosinFamily.finalLatency,
        Casper.Blocks.CosinFamily.adapt, Casper.Blocks.CosinFamily.rawActiveConfig,
        cosinRaw, selectedFormat, Casper.Blocks.CosinFamily.selectFormat, hf]
      omega
    | true =>
      by_cases hs : c.source.floatSelection = 2 <;>
      · simp [Casper.Blocks.CosinFamily.totalLatency, Casper.Blocks.CosinFamily.addressLatency,
          Casper.Blocks.CosinFamily.outputConvertLatency, Casper.Blocks.CosinFamily.finalLatency,
          Casper.Blocks.CosinFamily.adapt, Casper.Blocks.CosinFamily.rawActiveConfig,
          cosinRaw, selectedFormat, Casper.Blocks.CosinFamily.selectFormat, hf, hs]
        omega
  | explicit plan useBram canPack wideSplit fmt w hw ew fw hfd bramL addrD =>
    have hms := c.modeSource
    rw [hm] at hms
    rcases hms with ⟨_, _, _, _, hbl, had⟩
    simp only [lookupLatency, expectedLookupLatency, hm, hbl, had]
    omega

theorem oscillator_child_is_validated (c : OscConfig) :
    Casper.FeedbackOsc.resolveConfig c.childParameters = .ready c.child := c.childReady

theorem oscillator_ready_parameters (c : OscConfig) :
    c.child.parameters = c.childParameters :=
  Casper.FeedbackOsc.ready_parameters_preserved c.childParameters c.child c.childReady

/-- Exhaustive constructor coverage including all source/adapter/child faults;
no successful branch is erased by a bare natural-number parameter type. -/
theorem resolve_exhaustive (p : Parameters) :
    resolve p = .empty ∨
    (∃ e, resolve p = .adapterError e) ∨
    (∃ e, resolve p = .sourceError e) ∨
    (∃ r, resolve p = .childCosin r) ∨
    (∃ r, resolve p = .childOsc r) ∨
    (∃ c, resolve p = .ready (.constant c)) ∨
    (∃ c, resolve p = .ready (.lookup c)) ∨
    (∃ c, resolve p = .ready (.oscillator c)) := by
  cases h : resolve p with
  | empty => exact Or.inl rfl
  | adapterError e => exact Or.inr (Or.inl ⟨e, rfl⟩)
  | sourceError e => exact Or.inr (Or.inr (Or.inl ⟨e, rfl⟩))
  | childCosin r => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩)))
  | childOsc r => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))))
  | ready c =>
    cases c with
    | constant c => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))))
    | lookup c => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))))
    | oscillator c => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl⟩))))))

/-! ### MATLAB 11-class values, UTF-16 `char`, `±∞`, `imag-NaN`, `strcmp`/`get_var`, cache v3, `reuse_block`, and callback topology -/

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
  | dimension :: rest => dimension * shapeElementCount rest

def asciiToUtf16 (s : String) : List Nat :=
  s.toList.map Char.toNat

def asciiLowerUnit (u : Nat) : Nat :=
  if 65 ≤ u ∧ u ≤ 90 then u + 32 else u

def matlabChar (s : String) : MatlabValue :=
  let units := asciiToUtf16 s
  .char [1, units.length] units

def matlabReal (cls : NumericClass) (n : Int) : MatlabValue :=
  .numeric cls [1, 1] [⟨.finite n 1, .finite 0 1⟩]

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

/-- `same_values` from `same_state.m`: requires exact class and shape match,
recursing on cells and delegating leaves to `isequaln`. -/
def sameValues : MatlabValue → MatlabValue → Bool
  | .cell d1 e1, .cell d2 e2 => d1 == d2 && sameValuesList e1 e2
  | a, b => valueClass a == valueClass b && valueDims a == valueDims b && isequaln a b
where
  sameValuesList : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | a :: as, b :: bs => sameValues a b && sameValuesList as bs
    | _, _ => false

/-- Cell-element `strcmp(pattern, elem)` as used inside `get_var.m`
(`names = varargin(1:2:end); find(strcmp(varname, names), 1)`): matches only a
row-shaped UTF-16 `char` vector (`dims == [1, len]`, or empty char for empty
pattern) and NEVER unwraps nested cell arrays such as `{{'FFTSize'}}`. -/
def matlabCharEq (pattern : String) (value : MatlabValue) : Bool :=
  let target := asciiToUtf16 pattern
  match value with
  | .char dims units =>
      if target.isEmpty then units.isEmpty && shapeElementCount dims == 0
      else dims == [1, target.length] && units == target
  | _ => false

/-- Case-insensitive row-char match (`strcmpi` on a char element, never unwrapping cells). -/
def matlabCharEqI (pattern : String) (value : MatlabValue) : Bool :=
  let target := (asciiToUtf16 pattern).map asciiLowerUnit
  match value with
  | .char dims units =>
      if target.isEmpty then units.isEmpty && shapeElementCount dims == 0
      else dims == [1, target.length] && units.map asciiLowerUnit == target
  | _ => false

/-- Standalone MATLAB `strcmp(pattern, value)` in `if strcmp(...)` context:
matches a row-shaped `char` (`matlabCharEq`) or a 1×1 scalar-cell / nonempty
cellstr whose elements satisfy `matlabCharEq`; rejects column char (`[2, 1]`),
nested cells (`{{'on'}}`), empty cells (`{}`), and non-char values. -/
def matlabStrcmp (pattern : String) (value : MatlabValue) : Bool :=
  match value with
  | .char dims units => matlabCharEq pattern (.char dims units)
  | .cell dims elems =>
      !elems.isEmpty && shapeElementCount dims == elems.length &&
      elems.all (matlabCharEq pattern)
  | _ => false

/-- Standalone `any(strcmpi(value, targets))` as used in `coeff_gen_init.m:110,112`
for `floating_point` (`{'on', '1'}`) and `float_type` (`{'custom', '2'}`). -/
def matlabAnyStrcmpi (value : MatlabValue) (targets : List String) : Bool :=
  match value with
  | .char dims units =>
      targets.any fun pat => matlabCharEqI pat (.char dims units)
  | .cell dims elems =>
      dims == [1, 1] &&
      match elems with
      | [elem] => targets.any fun pat => matlabCharEqI pat elem
      | _ => false
  | _ => false

/-- Exact `coeff_gen_init.m:108-115` floating-point token resolution supporting
both evaluated mask values (`1`/`2`) and dialog tokens (`'on'`/`'1'`/`'custom'`/`'2'`). -/
def resolveFloatTokens (fpVal ftVal : MatlabValue) : Bool × Bool :=
  let fpOn := isequal fpVal (matlabReal .double 1) || matlabAnyStrcmpi fpVal ["on", "1"]
  let custom := fpOn && (isequal ftVal (matlabReal .double 2) || matlabAnyStrcmpi ftVal ["custom", "2"])
  (fpOn, custom)

/-- Odd-indexed key lookup from `get_var.m` (`names = varargin(1:2:end)`):
only odd positions (0, 2, 4, ...) participate, using `matlabCharEq` (never
unwrapping nested scalar cells), first matching key wins. -/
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

/-- Exact `defaults` cell from `coeff_gen_init.m:39-64`. -/
def coeffGenDefaultsCell : List MatlabValue :=
  [ matlabChar "drawing_version", matlabReal .double 7,
    matlabChar "FFTSize", matlabReal .double 6,
    matlabChar "Coeffs", matlabReal .double 4,
    matlabChar "coeff_bit_width", matlabReal .double 18,
    matlabChar "StepPeriod", matlabReal .double 0,
    matlabChar "async", matlabChar "off",
    matlabChar "misc", matlabChar "off",
    matlabChar "bram_latency", matlabReal .double 2,
    matlabChar "mult_latency", matlabReal .double 2,
    matlabChar "add_latency", matlabReal .double 1,
    matlabChar "conv_latency", matlabReal .double 2,
    matlabChar "coeffs_bit_limit", matlabReal .double 8,
    matlabChar "coeff_sharing", matlabChar "on",
    matlabChar "coeff_decimation", matlabChar "on",
    matlabChar "coeff_generation", matlabChar "on",
    matlabChar "cal_bits", matlabReal .double 1,
    matlabChar "floating_point", matlabChar "off",
    matlabChar "float_type", matlabChar "single",
    matlabChar "exp_width", matlabReal .double 8,
    matlabChar "frac_width", matlabReal .double 24,
    matlabChar "n_bits_rotation", matlabReal .double 25,
    matlabChar "quantization", matlabChar "Round  (unbiased: Even Values)",
    matlabChar "reg_retiming", matlabChar "on",
    matlabChar "init_version", matlabReal .double 4 ]

/-- Exact `state_args` cell from `coeff_gen_init.m:65`. -/
def coeffGenStateArgs (varargin : List MatlabValue) : List MatlabValue :=
  [ matlabChar "defaults", .cell [1, coeffGenDefaultsCell.length] coeffGenDefaultsCell,
    matlabChar "vmc_parameter_version", matlabReal .double 3 ] ++ varargin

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

/-- Exact model of `casper_library/invalidate_state.m:6` (`ud.state = []`):
clears only `stateHash` while keeping `snapshot` and `parameters` intact so
long mask values remain in `UserData.parameters` and `same_state` misses. -/
def invalidateStateRecord (ud : Option SavedUserData) : Option SavedUserData :=
  ud.map fun s => { s with stateHash := none }

/-- Exact `save_state.m:67-78` update including the `separate_key` skip guard. -/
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

/-- Non-vacuous cache-invalidation theorem quantified over ALL `oldCache : SavedUserData`:
`invalidateStateRecord` clears `stateHash`, preserves `snapshot` and `parameters`,
and forces `sameStateCheck` to miss for EVERY `isLibrary`, `args`, and `hash`. -/
theorem invalidate_state_always_misses (oldCache : SavedUserData)
    (isLibrary : Bool) (args : List MatlabValue) (hash : Nat) :
    let inv := invalidateStateRecord (some oldCache)
    sameStateCheck isLibrary inv args hash = false ∧
    inv = some { oldCache with stateHash := none } := by
  cases isLibrary <;> simp [invalidateStateRecord, sameStateCheck]

/-! ### `reuse_block` preserved omitted parameters -/

structure BlockRecord where
  name : String
  source : String
  linkStatus : String := "resolved"
  params : List (String × String) := []
  deriving DecidableEq, BEq, Repr

def setParamOne (params : List (String × String)) (k v : String) : List (String × String) :=
  match params with
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k' == k then (k, v) :: rest else (k', v') :: setParamOne rest k v

def applyParamUpdates (params updates : List (String × String)) : List (String × String) :=
  updates.foldl (fun acc (k, v) => setParamOne acc k v) params

def getParamStr (params : List (String × String)) (k : String) : Option String :=
  (params.find? (fun kv => kv.1 == k)).map Prod.snd

/-- `reuse_block.m`: matching `refblk` (or forced reuse) updates only the
explicitly passed parameters via `set_param`, preserving all omitted parameters;
otherwise replaces with `libDefaults` + `updates`. -/
def reuseBlock (existing : Option BlockRecord) (name refblk : String)
    (libDefaults updates : List (String × String)) (forceReuse : Bool := false) : BlockRecord :=
  match existing with
  | some blk =>
      if blk.source == refblk || forceReuse then
        { blk with params := applyParamUpdates blk.params updates }
      else
        { name := name, source := refblk, linkStatus := "resolved",
          params := applyParamUpdates libDefaults updates }
  | none =>
      { name := name, source := refblk, linkStatus := "resolved",
        params := applyParamUpdates libDefaults updates }

/-! ### Full generated drawing topology, wires, and short-circuit callback lifecycle -/

/-- Exact `(blockName, refBlock)` inventory emitted by `coeff_gen_init.m` for
every ready `Config`. -/
def generatedNodes (c : Config) : List (String × String) :=
  let p := c.source
  let ports : List (String × String) :=
    [ ("rst", "built-in/inport"),
      ("ri_to_c", "casper_library_misc/ri_to_c"),
      ("w", "built-in/outport") ] ++
    (if p.async then [("en", "built-in/inport"), ("dvalid", "built-in/outport")] else []) ++
    (if p.misc then [("misci", "built-in/inport"), ("misco", "built-in/outport")] else [])
  let sidebandSlices : List (String × String) :=
    if p.async && p.misc then [("Slice1", "xbsIndex_r4/Slice"), ("Slice2", "xbsIndex_r4/Slice")]
    else []
  let branch : List (String × String) :=
    match c with
    | .constant sc =>
      [ ("Terminator", "built-in/Terminator") ] ++
      (if sc.wideSplit then
        [ ("real", "xbsIndex_r4/Concat"),
          ("real_part1", "xbsIndex_r4/Constant"),
          ("real_part2", "xbsIndex_r4/Constant"),
          ("imaginary", "xbsIndex_r4/Concat"),
          ("imaginary_part1", "xbsIndex_r4/Constant"),
          ("imaginary_part2", "xbsIndex_r4/Constant") ]
      else
        [ ("real", "xbsIndex_r4/Constant"),
          ("imaginary", "xbsIndex_r4/Constant") ])
    | .lookup lc =>
      [ ("Counter", "xbsIndex_r4/Counter"),
        ("Slice", "xbsIndex_r4/Slice") ] ++
      (if p.async && p.misc then [("Concat", "xbsIndex_r4/Concat")] else []) ++
      (match lc.mode with
      | .explicit _ _ canPack wideSplit fmt _ _ _ _ _ _ _ =>
        [ ("lookup_address", "xbsIndex_r4/Delay") ] ++
        (if fmt == .fixed && canPack then
          [ ("packed_coefficients", "xbsIndex_r4/ROM") ]
        else if fmt == .fixed && wideSplit then
          [ ("coefficient_rom1_low", "xbsIndex_r4/ROM"),
            ("coefficient_rom1_high", "xbsIndex_r4/ROM"),
            ("coefficient_rom1", "xbsIndex_r4/Concat"),
            ("coefficient_rom2_low", "xbsIndex_r4/ROM"),
            ("coefficient_rom2_high", "xbsIndex_r4/ROM"),
            ("coefficient_rom2", "xbsIndex_r4/Concat") ]
        else if fmt != .fixed then
          [ ("lookup_din", "xbsIndex_r4/Constant"),
            ("lookup_we", "xbsIndex_r4/Constant"),
            ("coefficient_rom1", "xbsIndex_r4/Single Port RAM"),
            ("coefficient_rom2", "xbsIndex_r4/Single Port RAM") ]
        else
          [ ("coefficient_rom1", "xbsIndex_r4/ROM"),
            ("coefficient_rom2", "xbsIndex_r4/ROM") ]) ++
        (if p.async || p.misc then [("lookup_misc_delay", "xbsIndex_r4/Delay")] else [])
      | .cosin _ _ _ _ =>
        (if lc.reverseAddress then [("bit_reverse", "casper_library_misc/bit_reverse")] else []) ++
        [ ("cosin", "casper_library_downconverter/cosin") ]) ++
      sidebandSlices
    | .oscillator oc =>
      (if p.async && p.misc then [("Concat", "xbsIndex_r4/Concat")] else []) ++
      [ ("feedback_osc", "casper_library_downconverter/feedback_osc") ] ++
      (if oc.stepPeriod ≠ 0 then
        [ ("counter", "xbsIndex_r4/Counter"),
          ("relational", "xbsIndex_r4/Relational") ] ++
        (if p.async then [("concat1", "xbsIndex_r4/Concat")] else []) ++
        [ ("constant", "xbsIndex_r4/Constant") ]
      else
        if !p.async then [("en", "xbsIndex_r4/Constant")] else []) ++
      [ ("t0", "built-in/Terminator"),
        ("t1", "built-in/Terminator") ] ++
      (if p.floating then
        [ ("osc_float1", "xbsIndex_r4/Convert"),
          ("osc_float2", "xbsIndex_r4/Convert") ] ++
        (if 0 < oc.extraConvertLatency && (p.async || p.misc) then
          [("osc_misc_delay", "xbsIndex_r4/Delay")]
        else [])
      else []) ++
      (if !p.async && !p.misc then [("t2", "built-in/Terminator")] else sidebandSlices)
  ports ++ branch

/-- Exact `(srcPort, dstPort)` wire inventory emitted by `coeff_gen_init.m` for
every ready `Config`. -/
def generatedWires (c : Config) : List (String × String) :=
  let p := c.source
  let sidebandOut (src : String) : List (String × String) :=
    if p.async && p.misc then
      [ (src, "Slice1/1"), ("Slice1/1", "dvalid/1"),
        (src, "Slice2/1"), ("Slice2/1", "misco/1") ]
    else if p.async then [(src, "dvalid/1")]
    else if p.misc then [(src, "misco/1")]
    else []
  match c with
  | .constant sc =>
    [ ("rst/1", "Terminator/1") ] ++
    (if sc.wideSplit then
      [ ("real_part1/1", "real/1"), ("real_part2/1", "real/2"), ("real/1", "ri_to_c/1"),
        ("imaginary_part1/1", "imaginary/1"), ("imaginary_part2/1", "imaginary/2"),
        ("imaginary/1", "ri_to_c/2") ]
    else
      [ ("real/1", "ri_to_c/1"), ("imaginary/1", "ri_to_c/2") ]) ++
    (if p.misc then [("misci/1", "misco/1")] else []) ++
    (if p.async then [("en/1", "dvalid/1")] else []) ++
    [ ("ri_to_c/1", "w/1") ]
  | .lookup lc =>
    let miscIn : Option String :=
      if p.async && p.misc then some "Concat/1"
      else if p.async then some "en/1"
      else if p.misc then some "misci/1"
      else none
    let common : List (String × String) :=
      [ ("rst/1", "Counter/1") ] ++
      (if p.async then [("en/1", "Counter/2")] else []) ++
      [ ("Counter/1", "Slice/1") ] ++
      (if p.async && p.misc then [("en/1", "Concat/1"), ("misci/1", "Concat/2")] else [])
    match lc.mode with
    | .explicit _ _ canPack wideSplit fmt _ _ _ _ _ _ _ =>
      let romWires : List (String × String) :=
        [ ("Slice/1", "lookup_address/1") ] ++
        (if fmt == .fixed && canPack then
          [ ("lookup_address/1", "packed_coefficients/1"),
            ("packed_coefficients/1", "w/1") ]
        else if fmt == .fixed && wideSplit then
          [ ("lookup_address/1", "coefficient_rom1_low/1"),
            ("lookup_address/1", "coefficient_rom1_high/1"),
            ("coefficient_rom1_high/1", "coefficient_rom1/1"),
            ("coefficient_rom1_low/1", "coefficient_rom1/2"),
            ("coefficient_rom1/1", "ri_to_c/1"),
            ("lookup_address/1", "coefficient_rom2_low/1"),
            ("lookup_address/1", "coefficient_rom2_high/1"),
            ("coefficient_rom2_high/1", "coefficient_rom2/1"),
            ("coefficient_rom2_low/1", "coefficient_rom2/2"),
            ("coefficient_rom2/1", "ri_to_c/2"),
            ("ri_to_c/1", "w/1") ]
        else if fmt != .fixed then
          [ ("lookup_address/1", "coefficient_rom1/1"),
            ("lookup_din/1", "coefficient_rom1/2"),
            ("lookup_we/1", "coefficient_rom1/3"),
            ("coefficient_rom1/1", "ri_to_c/1"),
            ("lookup_address/1", "coefficient_rom2/1"),
            ("lookup_din/1", "coefficient_rom2/2"),
            ("lookup_we/1", "coefficient_rom2/3"),
            ("coefficient_rom2/1", "ri_to_c/2"),
            ("ri_to_c/1", "w/1") ]
        else
          [ ("lookup_address/1", "coefficient_rom1/1"),
            ("coefficient_rom1/1", "ri_to_c/1"),
            ("lookup_address/1", "coefficient_rom2/1"),
            ("coefficient_rom2/1", "ri_to_c/2"),
            ("ri_to_c/1", "w/1") ])
      let miscWires : List (String × String) :=
        match miscIn with
        | some src => [(src, "lookup_misc_delay/1")] ++ sidebandOut "lookup_misc_delay/1"
        | none => []
      common ++ romWires ++ miscWires
    | .cosin _ _ _ _ =>
      let addrWires : List (String × String) :=
        if lc.reverseAddress then
          [ ("Slice/1", "bit_reverse/1"), ("bit_reverse/1", "cosin/1") ]
        else [("Slice/1", "cosin/1")]
      let miscInWire : List (String × String) :=
        match miscIn with
        | some src => [(src, "cosin/2")]
        | none => []
      common ++ addrWires ++
        [ ("cosin/1", "ri_to_c/1"), ("cosin/2", "ri_to_c/2") ] ++
        miscInWire ++ sidebandOut "cosin/3" ++ [ ("ri_to_c/1", "w/1") ]
  | .oscillator oc =>
    let concatWires : List (String × String) :=
      if p.async && p.misc then [("en/1", "Concat/1"), ("misci/1", "Concat/2")] else []
    let gateWires : List (String × String) :=
      if oc.stepPeriod ≠ 0 then
        [ ("rst/1", "counter/1") ] ++
        (if p.async then
          [ ("en/1", "counter/2"), ("counter/1", "concat1/1"),
            ("en/1", "concat1/2"), ("concat1/1", "relational/1") ]
        else [("counter/1", "relational/1")]) ++
        [ ("constant/1", "relational/2"), ("relational/1", "feedback_osc/2") ]
      else [("en/1", "feedback_osc/2")]
    let dataWires : List (String × String) :=
      if p.floating then
        [ ("feedback_osc/2", "osc_float1/1"), ("osc_float1/1", "ri_to_c/1"),
          ("feedback_osc/3", "osc_float2/1"), ("osc_float2/1", "ri_to_c/2") ]
      else
        [ ("feedback_osc/2", "ri_to_c/1"), ("feedback_osc/3", "ri_to_c/2") ]
    let hasDelay := p.floating && 0 < oc.extraConvertLatency && (p.async || p.misc)
    let oscMiscSrc := if hasDelay then "osc_misc_delay/1" else "feedback_osc/5"
    let miscDelayWire := if hasDelay then [("feedback_osc/5", "osc_misc_delay/1")] else []
    let miscRouteWires : List (String × String) :=
      if p.async && p.misc then
        [("Concat/1", "feedback_osc/3")] ++ sidebandOut oscMiscSrc
      else if p.async then
        [("en/1", "feedback_osc/3")] ++ sidebandOut oscMiscSrc
      else if p.misc then
        [("misci/1", "feedback_osc/3")] ++ sidebandOut oscMiscSrc
      else
        [("rst/1", "feedback_osc/3"), (oscMiscSrc, "t2/1")]
    concatWires ++ gateWires ++
      [ ("rst/1", "feedback_osc/1"),
        ("feedback_osc/1", "t0/1"),
        ("feedback_osc/4", "t1/1") ] ++
      dataWires ++ miscDelayWire ++ miscRouteWires ++ [ ("ri_to_c/1", "w/1") ]

inductive CallbackStep where
  | checkMaskType
  | sameStateHit
  | getVar
  | preflightTiming
  | mungeBlock
  | invalidateAndDeleteLines
  | runChild (name : String)
  | cleanBlocks
  | setFormatString (fmt : String)
  | saveState
  deriving DecidableEq, BEq, Repr

structure CallbackResult where
  ok : Bool
  failedChild : Option String
  trace : List CallbackStep
  cache : Option SavedUserData
  formatString : Option String
  deriving BEq, Repr

def runChildrenShortCircuit (childError : String → Bool) :
    List (String × String) → List CallbackStep → (Bool × Option String × List CallbackStep)
  | [], acc => (true, none, acc)
  | (name, _) :: rest, acc =>
      let acc' := acc ++ [.runChild name]
      if childError name then (false, some name, acc')
      else runChildrenShortCircuit childError rest acc'

/-- Exact callback lifecycle of `coeff_gen_init.m` at `6989d899ee09873333fdad1b6c182869bcfa027f`,
taking an arbitrary prior `oldCache : Option SavedUserData`:
1. `check_mask_type` and `same_state` run first (cache hit returns without modifying drawing or cache).
2. `get_var` reads parameters; `FFTSize == 0` empties and saves state (`AttributesFormatString = ""`).
3. `coeff_gen_timing` validates BEFORE `munge_block` / `delete_lines` (preflight errors never touch
   the drawing or invalidate `oldCache`).
4. On valid cache miss, `munge_block` and `delete_lines` (which calls `invalidate_state`, clearing
   only `stateHash` while preserving `snapshot` and `parameters`) run before child callbacks.
5. Child callbacks execute in emission order and SHORT-CIRCUIT on the first error, skipping
   remaining children, `clean_blocks`, `AttributesFormatString`, and `save_state` (leaving the
   cache invalidated). -/
def runCoeffGenCallback (p : Parameters) (isLibrary : Bool)
    (oldCache : Option SavedUserData) (stateArgs : List MatlabValue)
    (computedHash : Nat) (childError : String → Bool) : CallbackResult :=
  if sameStateCheck isLibrary oldCache stateArgs computedHash then
    { ok := true, failedChild := none, trace := [.checkMaskType, .sameStateHit],
      cache := oldCache, formatString := none }
  else if p.fftSize = 0 then
    let inv := invalidateStateRecord oldCache
    let saved := some (saveStateRecord isLibrary stateArgs stateArgs computedHash)
    let _ := inv
    { ok := true, failedChild := none,
      trace := [.checkMaskType, .getVar, .mungeBlock, .invalidateAndDeleteLines,
        .cleanBlocks, .setFormatString "", .saveState],
      cache := saved, formatString := some "" }
  else
    let afterPre : List CallbackStep := [.checkMaskType, .getVar, .preflightTiming]
    match resolve p with
    | .ready c =>
      let inv := invalidateStateRecord oldCache
      let beforeChildren := afterPre ++ [.mungeBlock, .invalidateAndDeleteLines]
      let (ok, failed, afterChildren) :=
        runChildrenShortCircuit childError (generatedNodes c) beforeChildren
      if ok then
        let fmt := toString p.coeffs.length ++ " @ (" ++
          toString (effectiveWidth p) ++ "," ++ toString (effectiveWidth p - 1) ++ ")"
        let saved := some (saveStateRecord isLibrary stateArgs stateArgs computedHash)
        { ok := true, failedChild := none,
          trace := afterChildren ++ [.cleanBlocks, .setFormatString fmt, .saveState],
          cache := saved, formatString := some fmt }
      else
        { ok := false, failedChild := failed, trace := afterChildren,
          cache := inv, formatString := none }
    | _ =>
      { ok := false, failedChild := none, trace := afterPre,
        cache := oldCache, formatString := none }

/-- Non-vacuous universal cache-preservation theorem: a preflight timing failure
on a cache miss NEVER runs `delete_lines` or alters an arbitrary prior
`oldCache : SavedUserData`. -/
theorem preflight_error_preserves_cache (p : Parameters) (oldCache : SavedUserData)
    (stateArgs : List MatlabValue) (computedHash : Nat) (childError : String → Bool)
    (hmiss : sameStateCheck false (some oldCache) stateArgs computedHash = false)
    (hne : p.fftSize ≠ 0)
    (herr : ∀ c, resolve p ≠ .ready c) :
    let res := runCoeffGenCallback p false (some oldCache) stateArgs computedHash childError
    res.ok = false ∧
    res.cache = some oldCache ∧
    res.trace = [.checkMaskType, .getVar, .preflightTiming] := by
  dsimp only [runCoeffGenCallback]
  rw [hmiss]
  simp only [Bool.false_eq_true, ↓reduceIte, hne]
  cases hr : resolve p with
  | ready c => exact False.elim (herr c hr)
  | empty | adapterError _ | sourceError _ | childCosin _ | childOsc _ =>
    simp

/-- Non-vacuous universal cache-clearing theorem: for ANY ready config `c` and
ANY prior populated `oldCache : SavedUserData`, if a child fails during rewiring
then `invalidate_state` clears `stateHash` while keeping `snapshot` and
`parameters` intact, `save_state` is skipped, and `sameStateCheck` misses on the
resulting cache for every subsequent call. -/
theorem child_error_invalidates_prior_cache (p : Parameters) (c : Config)
    (oldCache : SavedUserData) (stateArgs : List MatlabValue) (computedHash : Nat)
    (childError : String → Bool)
    (hmiss : sameStateCheck false (some oldCache) stateArgs computedHash = false)
    (hne : p.fftSize ≠ 0) (hres : resolve p = .ready c)
    (hfail : (runChildrenShortCircuit childError (generatedNodes c)
      [.checkMaskType, .getVar, .preflightTiming, .mungeBlock, .invalidateAndDeleteLines]).1 = false) :
    let res := runCoeffGenCallback p false (some oldCache) stateArgs computedHash childError
    res.ok = false ∧
    res.cache = some { oldCache with stateHash := none } ∧
    (∀ isLib args h, sameStateCheck isLib res.cache args h = false) := by
  dsimp only [runCoeffGenCallback]
  rw [hmiss]
  simp only [Bool.false_eq_true, ↓reduceIte, hne, hres, List.cons_append, List.nil_append, hfail]
  refine ⟨trivial, rfl, fun isLib args h => (invalidate_state_always_misses oldCache isLib args h).1⟩

end Casper.CoeffGenFamily
