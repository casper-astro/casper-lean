import CasperLean.Blocks.PfbFirConfig
import CasperLean.Blocks.PfbFirNumeric

/-! Source-facing descriptors and MATLAB mask/callback/helper model for `pfb_fir`
at `mlib_devel@1525e02316c693758db9f4fd3199e1c9e7c61bb2`.
The descriptor exposes exact node, parameter, and wire inventories for empty
(`T = 0`), singleton (`T = 1`), and multi-tap (`T ≥ 2`) builds plus `pfb_coeff_gen`
and `sync_delay`. `Casper.PfbFir.Mask` models MATLAB values, `isequal`/`isequaln`,
scalar-cell `strcmp`, `get_var`, `same_state`/`save_state`/`delete_lines`,
`reuse_block`, `window.py` fallback, `xilinx_counter_explicit_period`,
`validate_delay_bram`, `adder_tree_init`, and `pfb_fir_init` callback order. -/
namespace Casper.PfbFir.Source

def sourceRevision : String := "1525e02316c693758db9f4fd3199e1c9e7c61bb2"
def catalogEntry : String := "casper_library_pfbs/pfb_fir"
def sourceLibrary : String := "casper_library/casper_library_pfbs.slx"
def sourceInitializer : String := "casper_library/pfb_fir_init.m"

structure Lane (c : Config) where
  polarization : Fin c.pols
  number : Fin c.lanes
  deriving DecidableEq, Repr

inductive Direction where
  | input | output
  deriving DecidableEq, Repr

def publicPortCount (c : Config) : Nat := 1 + c.pols * c.lanes

def dataPort (c : Config) (lane : Lane c) : Nat :=
  2 + lane.polarization.val * c.lanes + lane.number.val

def dataName (direction : Direction) (polarization lane : Nat) : String :=
  "pol" ++ toString (polarization + 1) ++
    (match direction with | .input => "_in" | .output => "_out") ++
    toString (lane + 1)

def syncPort : Nat := 1

theorem public_port_order (c : Config) (lane : Lane c) :
    dataPort c lane = 1 + lane.polarization.val * c.lanes + (lane.number.val + 1) := by
  simp only [dataPort]
  omega

theorem data_port_after_sync (c : Config) (lane : Lane c) :
    syncPort < dataPort c lane := by
  simp only [syncPort, dataPort]
  omega

theorem data_port_within_interface (c : Config) (lane : Lane c) :
    dataPort c lane ≤ publicPortCount c := by
  have hp := lane.polarization.isLt
  have hn := lane.number.isLt
  rcases c.pols_cases with h | h
  · have e : lane.polarization.val = 0 := by omega
    simp only [dataPort, publicPortCount, h, e, Nat.zero_mul, Nat.one_mul]
    omega
  · have e : lane.polarization.val = 0 ∨ lane.polarization.val = 1 := by omega
    rcases e with e | e
    · simp only [dataPort, publicPortCount, h, e, Nat.zero_mul, Nat.two_mul]
      omega
    · simp only [dataPort, publicPortCount, h, e, Nat.one_mul, Nat.two_mul]
      omega

theorem data_port_injective (c : Config) (a b : Lane c)
    (h : dataPort c a = dataPort c b) : a = b := by
  have ha := a.polarization.isLt
  have hb := b.polarization.isLt
  have hna := a.number.isLt
  have hnb := b.number.isLt
  have hp : a.polarization.val = b.polarization.val := by
    rcases c.pols_cases with hpol | hpol
    · omega
    · have ea : a.polarization.val = 0 ∨ a.polarization.val = 1 := by omega
      have eb : b.polarization.val = 0 ∨ b.polarization.val = 1 := by omega
      rcases ea with ea | ea <;> rcases eb with eb | eb <;>
        simp only [dataPort, ea, eb, Nat.zero_mul, Nat.one_mul] at h <;> omega
  have hn : a.number.val = b.number.val := by
    simp only [dataPort, hp] at h
    omega
  cases a with
  | mk ap an =>
    cases b with
    | mk bp bn =>
      have ep : ap = bp := Fin.ext hp
      have en : an = bn := Fin.ext hn
      cases ep
      cases en
      rfl

inductive FrontKind where
  | coefficientGenerator | alignmentDelay
  deriving DecidableEq, Repr

def usesSharedDelay (c : Config) (polarization : Nat) : Bool :=
  c.shared && polarization == 1

def frontKind (c : Config) (polarization : Nat) : FrontKind :=
  if usesSharedDelay c polarization then .alignmentDelay else .coefficientGenerator

def coefficientOwner (c : Config) (polarization : Nat) : Nat :=
  if usesSharedDelay c polarization then 0 else polarization

def coefficientGeneratorCount (c : Config) : Nat :=
  if c.shared then c.lanes else c.pols * c.lanes

def alignmentDelayCount (c : Config) : Nat :=
  if c.shared then c.lanes else 0

/-- Fixed shared-polarization delay parameter (`pfb_fir_init.m:202-203`,
CASPER-366): evaluated numeric string `tostring(double(bram_latency)+1+fan_latency)`
instead of the mask-workspace expression `'bram_latency+1+fan_latency'`. -/
def alignmentDelayLatency (c : Config) : String :=
  toString (c.bram + 1 + c.fan)

theorem shared_has_two_polarizations (c : Config) (h : c.shared = true) : c.pols = 2 := by
  have hpair : c.raw.makeBiplex = "on" ∧ c.raw.coeffsShare = "on" := by
    simpa [Config.shared] using h
  simp [Config.pols, hpair.1]

theorem front_counts (c : Config) :
    coefficientGeneratorCount c + alignmentDelayCount c = c.pols * c.lanes := by
  by_cases hs : c.shared = true
  · have hp := shared_has_two_polarizations c hs
    simp [coefficientGeneratorCount, alignmentDelayCount, hs, hp, Nat.two_mul]
  · simp [coefficientGeneratorCount, alignmentDelayCount, hs]

theorem first_polarization_has_coefficients (c : Config) :
    frontKind c 0 = .coefficientGenerator ∧ coefficientOwner c 0 = 0 := by
  simp [frontKind, coefficientOwner, usesSharedDelay]

/-- Restated CASPER-366 contract: shared polarization 2 builds an alignment
delay reusing polarization 1's coefficients, with latency explicitly evaluated
from the resolved arguments (`tostring(double(bram_latency)+1+fan_latency)`). -/
theorem shared_second_polarization (c : Config) (h : c.shared = true) :
    frontKind c 1 = .alignmentDelay ∧ coefficientOwner c 1 = 0 ∧
    alignmentDelayLatency c = toString (c.bram + 1 + c.fan) := by
  simp [frontKind, coefficientOwner, usesSharedDelay, alignmentDelayLatency, h]

theorem unshared_coefficient_owner (c : Config) (h : c.shared = false) (p : Nat) :
    frontKind c p = .coefficientGenerator ∧ coefficientOwner c p = p := by
  simp [frontKind, coefficientOwner, usesSharedDelay, h]

structure CoefficientParameters where
  pfbSize : Int
  inputExponent : Int
  lane : Nat
  taps : Nat
  coefficientBits : Nat
  romDepth : Nat
  romLatency : Nat
  fanLatency : Nat
  distributed : Bool
  windowType : String
  fwidth : String
  debugMode : Bool
  deriving DecidableEq, Repr

def coefficientParameters (c : Config) (lane : Nat) : CoefficientParameters :=
  ⟨c.raw.pfbSize, c.raw.nInputs, lane, c.taps, c.coeffBits, c.phases,
    c.bram, c.fan, c.raw.coeffDistMem == "on", c.raw.windowType, c.raw.fwidth, false⟩

def multiplierHints (c : Config) : List MultImplementation :=
  match selectMultipliers (normalizeMultipliers c.taps c.raw.multSpec) with
  | .ok ys => ys
  | .invalidStage _ => []

theorem multiplierHints_length (c : Config) : (multiplierHints c).length = c.taps := by
  obtain ⟨ys, hok, hlen⟩ := c.multipliers_valid
  simp [multiplierHints, hok, hlen]

def multiplierFlags : MultImplementation → Bool × Bool
  | .core => (false, false)
  | .embedded => (false, true)
  | .hdl => (true, false)

def onOff (b : Bool) : String := if b then "on" else "off"

/-- Explicit parameters of a tap stage. For `T = 1`, `.singleton` uses inline
`Mult`/`Scale`/`Convert` blocks with no `delay_bram`; for `T ≥ 2`, `.first`
receives explicit `first_tap` parameters directly from `reuse_block`, `.middle`
receives explicit `tap` parameters, and `.last` receives `LastTapParameters`. -/
structure TapParameters where
  kind : TapKind
  dataBits : Nat
  coefficientBits : Nat
  coefficientFraction : Nat
  multiplierLatency : Nat
  dataDelay : Nat
  memoryLatency : Nat
  useHdl : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

def tapParameters (c : Config) (stage : Nat) : TapParameters :=
  let flags := multiplierFlags ((multiplierHints c).getD stage .hdl)
  ⟨tapKind c.taps stage, c.inputBits, c.coeffBits, c.coeffBits - 1,
    c.mult, c.phases, c.bram, flags.1, flags.2⟩

/-- Fixed `last_tap` mask parameters (`pfb_fir_init.m:158-165, 304-312`,
CASPER-281): `BitWidthOut = 0` is resolved to `adder_n_bits_out = growth + 1 +
productBP` and passed both in `reuse_block` and in `last_tap_args`. -/
structure LastTapParameters where
  totalTaps : Int
  bitWidthIn : Int
  bitWidthOut : Int
  coeffBitWidth : Int
  addLatency : Int
  multLatency : Int
  quantization : String
  useHdl : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

def lastTapRawParameters (r : RawConfig) (computedWidth : Nat) : LastTapParameters :=
  let hints := match selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec) with
    | .ok ys => ys
    | .invalidStage _ => []
  let flags := multiplierFlags (hints.getD (r.taps.toNat - 1) .hdl)
  let resolvedWidth := (outputWidthFlow r.bitWidthOut computedWidth).2
  ⟨r.taps, r.bitWidthIn, resolvedWidth, r.coeffBitWidth, r.addLatency, r.multLatency,
    r.quantization, flags.1, flags.2⟩

def lastTapParameters (c : Config) (growth : Nat) : LastTapParameters :=
  lastTapRawParameters c.raw (Numeric.adderWidth c.productBP growth)

theorem last_tap_forwards_raw (r : RawConfig) (computedWidth : Nat) :
    (lastTapRawParameters r computedWidth).totalTaps = r.taps ∧
    (lastTapRawParameters r computedWidth).bitWidthIn = r.bitWidthIn ∧
    (lastTapRawParameters r computedWidth).bitWidthOut =
      (outputWidthFlow r.bitWidthOut computedWidth).2 ∧
    (lastTapRawParameters r computedWidth).bitWidthOut =
      (if r.bitWidthOut = 0 then (computedWidth : Int) else r.bitWidthOut) ∧
    (lastTapRawParameters r computedWidth).coeffBitWidth = r.coeffBitWidth ∧
    (lastTapRawParameters r computedWidth).addLatency = r.addLatency ∧
    (lastTapRawParameters r computedWidth).multLatency = r.multLatency ∧
    (lastTapRawParameters r computedWidth).quantization = r.quantization := by
  simp [lastTapRawParameters, outputWidthFlow]

/-- Positive CASPER-281 contract: when `BitWidthOut == 0`, `last_tap` receives
the resolved full-precision output width `computedWidth` (never `0`). -/
theorem last_tap_auto_width_resolved (r : RawConfig) (computedWidth : Nat)
    (h : r.bitWidthOut = 0) :
    (lastTapRawParameters r computedWidth).bitWidthOut = (computedWidth : Int) := by
  simp [lastTapRawParameters, outputWidthFlow, h]

theorem last_tap_parameters (c : Config) (growth : Nat) :
    (lastTapParameters c growth).totalTaps.toNat = c.taps ∧
    (lastTapParameters c growth).bitWidthIn.toNat = c.inputBits ∧
    (lastTapParameters c growth).bitWidthOut.toNat = c.effectiveOutputBits growth ∧
    (lastTapParameters c growth).coeffBitWidth.toNat = c.coeffBits ∧
    (lastTapParameters c growth).addLatency.toNat = c.add ∧
    (lastTapParameters c growth).multLatency.toNat = c.mult ∧
    parseQuantization (lastTapParameters c growth).quantization = some c.quantization ∧
    ((lastTapParameters c growth).useHdl, (lastTapParameters c growth).useEmbedded) =
      multiplierFlags ((multiplierHints c).getD (c.taps - 1) .hdl) := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩
  · simp only [lastTapParameters, lastTapRawParameters, outputWidthFlow,
      Config.effectiveOutputBits, Numeric.adderWidth]
    by_cases hz : c.raw.bitWidthOut = 0
    · simp only [hz, ↓reduceIte]; omega
    · simp [hz]
  · simp [lastTapParameters, lastTapRawParameters, Config.quantization, hq]

theorem coefficient_parameters (c : Config) (lane : Nat) :
    (coefficientParameters c lane).lane = lane ∧
    (coefficientParameters c lane).romDepth = c.phases ∧
    (coefficientParameters c lane).romLatency + 1 +
      (coefficientParameters c lane).fanLatency = c.front ∧
    (coefficientParameters c lane).debugMode = false := by
  simp [coefficientParameters, Config.front]

theorem tap_parameters (c : Config) (stage : Nat) :
    (tapParameters c stage).kind = tapKind c.taps stage ∧
    (tapParameters c stage).dataBits = c.inputBits ∧
    (tapParameters c stage).coefficientBits = c.coeffBits ∧
    (tapParameters c stage).coefficientFraction = c.coeffBits - 1 ∧
    (tapParameters c stage).multiplierLatency = c.mult ∧
    (tapParameters c stage).dataDelay = c.phases ∧
    (tapParameters c stage).memoryLatency = c.bram := by
  simp [tapParameters]

theorem first_stage_kind (taps : Nat) (h : 2 ≤ taps) : tapKind taps 0 = .first := by
  simp [tapKind, show taps ≠ 1 by omega]

theorem final_stage_kind (c : Config) (h : 2 ≤ c.taps) :
    (tapParameters c (c.taps - 1)).kind = .last :=
  useful_last_tap c h

theorem last_stage_iff (taps stage : Nat) :
    tapKind taps stage = .last ↔ taps ≠ 1 ∧ stage ≠ 0 ∧ stage + 1 = taps := by
  by_cases h1 : taps = 1
  · simp [tapKind, h1]
  · by_cases hzero : stage = 0
    · simp [tapKind, h1, hzero]
    · by_cases hlast : stage + 1 = taps <;> simp [tapKind, h1, hzero, hlast]

/-- Symbolic node identities covering both `T = 1` singleton datapaths
(CASPER-220) and `T ≥ 2` multi-tap chains. -/
inductive Node where
  | syncInput | syncOutput
  | dataInput (polarization lane : Nat)
  | dataOutput (polarization lane : Nat)
  | front (polarization lane : Nat)
  | tap (polarization lane stage : Nat)
  | singletonCoeff (polarization lane : Nat)
  | singletonSplit (polarization lane : Nat)
  | singletonPack (polarization lane : Nat)
  | singletonProduct (polarization lane component : Nat)
  | singletonScale (polarization lane component : Nat)
  | singletonConvert (polarization lane component : Nat)
  | singletonSync
  deriving DecidableEq, Repr

structure Endpoint where
  node : Node
  port : Nat
  deriving DecidableEq, Repr

structure Wire where
  source : Endpoint
  target : Endpoint
  deriving DecidableEq, Repr

def frontWires (c : Config) (p lane : Nat) : List Wire :=
  [⟨⟨.dataInput p lane, 1⟩, ⟨.front p lane, 1⟩⟩] ++
    if usesSharedDelay c p then [] else [⟨⟨.syncInput, 1⟩, ⟨.front p lane, 2⟩⟩]

def firstWires (c : Config) (p lane : Nat) : List Wire :=
  [⟨⟨.front p lane, 1⟩, ⟨.tap p lane 0, 1⟩⟩,
   ⟨⟨.front 0 0, 2⟩, ⟨.tap p lane 0, 2⟩⟩,
   ⟨⟨.front (coefficientOwner c p) lane, 3⟩, ⟨.tap p lane 0, 3⟩⟩]

def adjacentWires (p lane stage : Nat) : List Wire :=
  (List.range 4).map fun port =>
    ⟨⟨.tap p lane stage, port + 1⟩, ⟨.tap p lane (stage + 1), port + 1⟩⟩

def outputWire (c : Config) (p lane : Nat) : Wire :=
  if c.taps = 1 then ⟨⟨.singletonPack p lane, 1⟩, ⟨.dataOutput p lane, 1⟩⟩
  else ⟨⟨.tap p lane (c.taps - 1), 1⟩, ⟨.dataOutput p lane, 1⟩⟩

def syncOutputWires (c : Config) : List Wire :=
  if c.taps = 1 then
    [⟨⟨.front 0 0, 2⟩, ⟨.singletonSync, 1⟩⟩,
     ⟨⟨.singletonSync, 1⟩, ⟨.syncOutput, 1⟩⟩]
  else
    [⟨⟨.tap 0 0 (c.taps - 1), 2⟩, ⟨.syncOutput, 1⟩⟩]

def syncOutputWire (c : Config) : Wire :=
  if c.taps = 1 then ⟨⟨.singletonSync, 1⟩, ⟨.syncOutput, 1⟩⟩
  else ⟨⟨.tap 0 0 (c.taps - 1), 2⟩, ⟨.syncOutput, 1⟩⟩

def singletonLaneWires (c : Config) (p lane : Nat) : List Wire :=
  [⟨⟨.front (coefficientOwner c p) lane, 3⟩, ⟨.singletonCoeff p lane, 1⟩⟩,
   ⟨⟨.front p lane, 1⟩, ⟨.singletonSplit p lane, 1⟩⟩] ++
  ([1, 2].flatMap fun k =>
    [⟨⟨.singletonSplit p lane, k⟩, ⟨.singletonProduct p lane k, 1⟩⟩,
     ⟨⟨.singletonCoeff p lane, 1⟩, ⟨.singletonProduct p lane k, 2⟩⟩,
     ⟨⟨.singletonProduct p lane k, 1⟩, ⟨.singletonScale p lane k, 1⟩⟩,
     ⟨⟨.singletonScale p lane k, 1⟩, ⟨.singletonConvert p lane k, 1⟩⟩,
     ⟨⟨.singletonConvert p lane k, 1⟩, ⟨.singletonPack p lane, k⟩⟩]) ++
  [outputWire c p lane]

def laneWires (c : Config) (p lane : Nat) : List Wire :=
  frontWires c p lane ++
    if c.taps = 1 then singletonLaneWires c p lane
    else firstWires c p lane ++
      ((List.range (c.taps - 1)).flatMap (adjacentWires p lane)) ++ [outputWire c p lane]

def singletonLaneNodes (p lane : Nat) : List Node :=
  [.singletonCoeff p lane, .singletonSplit p lane, .singletonPack p lane,
   .singletonProduct p lane 1, .singletonScale p lane 1, .singletonConvert p lane 1,
   .singletonProduct p lane 2, .singletonScale p lane 2, .singletonConvert p lane 2]

def laneNodes (c : Config) (p lane : Nat) : List Node :=
  [.dataInput p lane, .front p lane, .dataOutput p lane] ++
    if c.taps = 1 then singletonLaneNodes p lane
    else (List.range c.taps).map fun stage => .tap p lane stage

def graphNodes (c : Config) : List Node :=
  [.syncInput, .syncOutput] ++
    (if c.taps = 1 then [.singletonSync] else []) ++
    (List.range c.pols).flatMap fun p => (List.range c.lanes).flatMap (laneNodes c p)

def graphWires (c : Config) : List Wire :=
  syncOutputWires c ++
    (List.range c.pols).flatMap fun p => (List.range c.lanes).flatMap (laneWires c p)

theorem four_wire_interface (p lane stage : Nat) :
    adjacentWires p lane stage =
      [⟨⟨.tap p lane stage, 1⟩, ⟨.tap p lane (stage + 1), 1⟩⟩,
       ⟨⟨.tap p lane stage, 2⟩, ⟨.tap p lane (stage + 1), 2⟩⟩,
       ⟨⟨.tap p lane stage, 3⟩, ⟨.tap p lane (stage + 1), 3⟩⟩,
       ⟨⟨.tap p lane stage, 4⟩, ⟨.tap p lane (stage + 1), 4⟩⟩] := rfl

theorem adjacent_wire_count (p lane stage : Nat) : (adjacentWires p lane stage).length = 4 := by
  simp [adjacentWires]

theorem common_first_sync (c : Config) (p lane : Nat) :
    ⟨⟨.front 0 0, 2⟩, ⟨.tap p lane 0, 2⟩⟩ ∈ firstWires c p lane := by
  simp [firstWires]

theorem shared_coefficient_wire (c : Config) (h : c.shared = true) (lane : Nat) :
    ⟨⟨.front 0 lane, 3⟩, ⟨.tap 1 lane 0, 3⟩⟩ ∈ firstWires c 1 lane := by
  simp [firstWires, coefficientOwner, usesSharedDelay, h]

theorem designated_sync_source (c : Config) :
    (c.taps = 1 → (syncOutputWire c).source = ⟨.singletonSync, 1⟩ ∧
      (syncOutputWire c).target = ⟨.syncOutput, 1⟩) ∧
    (2 ≤ c.taps → (syncOutputWire c).source = ⟨.tap 0 0 (c.taps - 1), 2⟩ ∧
      (syncOutputWire c).target = ⟨.syncOutput, 1⟩) := by
  constructor
  · intro h1; simp [syncOutputWire, h1]
  · intro h2; simp [syncOutputWire, show c.taps ≠ 1 by omega]

theorem final_data_source (c : Config) (p lane : Nat) :
    (c.taps = 1 → (outputWire c p lane).source = ⟨.singletonPack p lane, 1⟩ ∧
      (outputWire c p lane).target = ⟨.dataOutput p lane, 1⟩) ∧
    (2 ≤ c.taps → (outputWire c p lane).source = ⟨.tap p lane (c.taps - 1), 1⟩ ∧
      (outputWire c p lane).target = ⟨.dataOutput p lane, 1⟩) := by
  constructor
  · intro h1; simp [outputWire, h1]
  · intro h2; simp [outputWire, show c.taps ≠ 1 by omega]

theorem singleton_topology_connected (c : Config) (h1 : c.taps = 1) (p lane : Nat) :
    .singletonSync ∈ graphNodes c ∧
    ⟨⟨.front 0 0, 2⟩, ⟨.singletonSync, 1⟩⟩ ∈ syncOutputWires c ∧
    ⟨⟨.singletonSync, 1⟩, ⟨.syncOutput, 1⟩⟩ ∈ syncOutputWires c ∧
    ⟨⟨.singletonPack p lane, 1⟩, ⟨.dataOutput p lane, 1⟩⟩ ∈ singletonLaneWires c p lane := by
  simp [graphNodes, syncOutputWires, singletonLaneWires, outputWire, h1]

/-- Exact block/parameter/wire records for direct compilation-failure source
contracts (modeled block parameters across root, singleton, multi-tap, and
`pfb_coeff_gen` children). -/
structure BlockNode where
  name : String
  source : String
  params : List (String × String)
  deriving DecidableEq, Repr

structure BlockNetwork where
  nodes : List BlockNode
  wires : List (String × Nat × String × Nat)
  deriving DecidableEq, Repr

/-- `TotalTaps == 0` early cleanup (`pfb_fir_init.m:85-92`): empty graph and
cleared `AttributesFormatString`. -/
def emptyCleanupNetwork : BlockNetwork := ⟨[], []⟩
def emptyAttributesFormat : String := ""

theorem empty_cleanup_exact :
    emptyCleanupNetwork = ⟨[], []⟩ ∧ emptyAttributesFormat = "" := ⟨rfl, rfl⟩

/-- `first_tap`'s 16-option legacy popup (omits `userwindow`). -/
def firstTapWindowOptions : List String :=
  ["bartlett", "barthannwin", "blackman", "blackmanharris", "bohamwin",
   "chebwin", "flattopwin", "gausswin", "hamming", "hann", "kaiser",
   "nuttallwin", "parzenwin", "rectwin", "tukeywin", "triang"]

/-- `pfb_fir`'s 17-option popup (adds `userwindow`). -/
def pfbFirWindowOptions : List String :=
  firstTapWindowOptions ++ ["userwindow"]

def firstTapWindowParam (w : String) : List (String × String) :=
  if w ∈ firstTapWindowOptions then [("WindowType", w)] else []

/-- Exact root front-end block node (`pfb_fir_init.m:197-215`): either
`xbsIndex_r4/Delay` with evaluated latency (CASPER-366) or `pfb_coeff_gen`. -/
def frontBlockNode (c : Config) (p lane : Nat) : BlockNode :=
  let inName := dataName .input p lane
  if usesSharedDelay c p then
    ⟨inName ++ "_delay", "xbsIndex_r4/Delay",
      [("latency", alignmentDelayLatency c)]⟩
  else
    ⟨inName ++ "_coeffs", "casper_library_pfbs/pfb_coeff_gen",
      [("nput", toString lane), ("CoeffDistMem", c.raw.coeffDistMem)]⟩

/-- Exact singleton (`T = 1`) lane block nodes (`pfb_fir_init.m:228-268`,
CASPER-220, CASPER-065, CASPER-281). -/
def singletonLaneBlockNodes (c : Config) (growth p lane : Nat) : List BlockNode :=
  let inName := dataName .input p lane
  let flags := multiplierFlags ((multiplierHints c).getD 0 .hdl)
  let outW := c.effectiveOutputBits growth
  let convQ := Numeric.selectedQuantization c.quantization c.productBP growth outW
  [⟨inName ++ "_coeff", "xbsIndex_r4/Reinterpret",
      [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
       ("force_bin_pt", "on"), ("bin_pt", toString (c.coeffBits - 1))]⟩,
   ⟨inName ++ "_split", "casper_library_misc/c_to_ri",
      [("n_bits", toString c.inputBits), ("bin_pt", toString (c.inputBits - 1))]⟩,
   ⟨inName ++ "_pack", "casper_library_misc/ri_to_c", []⟩] ++
  ([1, 2].flatMap fun k =>
    let s := toString k
    [⟨inName ++ "_product" ++ s, "xbsIndex_r4/Mult",
        [("precision", "Full"), ("latency", toString c.mult), ("en", "off"),
         ("use_behavioral_HDL", onOff flags.1), ("use_embedded", onOff flags.2)]⟩,
     ⟨inName ++ "_scale" ++ s, "xbsIndex_r4/Scale",
        [("scale_factor", toString (-(growth : Int)))]⟩,
     ⟨inName ++ "_convert" ++ s, "xbsIndex_r4/Convert",
        [("arith_type", "Signed  (2's comp)"), ("n_bits", toString outW),
         ("bin_pt", toString (outW - 1)), ("quantization", quantizationName convQ),
         ("overflow", "Saturate"), ("latency", toString c.add), ("pipeline", "on")]⟩])

def singletonSyncBlockNode (c : Config) : BlockNode :=
  ⟨"singleton_sync", "xbsIndex_r4/Delay", [("latency", toString (c.mult + c.add))]⟩

/-- Exact `first_tap`, intermediate `tap`, and `last_tap` block nodes
(`pfb_fir_init.m:280-375`). -/
def firstTapBlockNode (c : Config) (p lane : Nat) : BlockNode :=
  let inName := dataName .input p lane
  let flags := multiplierFlags ((multiplierHints c).getD 0 .hdl)
  ⟨inName ++ "_first_tap", "casper_library_pfbs/first_tap",
    [("PFBSize", toString c.raw.pfbSize), ("n_inputs", toString c.raw.nInputs),
     ("TotalTaps", toString c.taps), ("CoeffBitWidth", toString c.coeffBits),
     ("BitWidthIn", toString c.inputBits), ("fwidth", c.raw.fwidth),
     ("mult_latency", toString c.mult), ("bram_latency", toString c.bram),
     ("use_hdl", onOff flags.1), ("use_embedded", onOff flags.2)] ++
     firstTapWindowParam c.raw.windowType⟩

def middleTapBlockNode (c : Config) (p lane stage : Nat) : BlockNode :=
  let inName := dataName .input p lane
  let flags := multiplierFlags ((multiplierHints c).getD stage .hdl)
  ⟨inName ++ "_tap" ++ toString (stage + 1), "casper_library_pfbs/tap",
    [("use_hdl", onOff flags.1), ("use_embedded", onOff flags.2),
     ("mult_latency", toString c.mult), ("coeff_width", toString c.coeffBits),
     ("coeff_frac_width", toString (c.coeffBits - 1)), ("delay", toString c.phases),
     ("data_width", toString c.inputBits), ("bram_latency", toString c.bram)]⟩

def lastTapBlockNode (c : Config) (growth p lane : Nat) : BlockNode :=
  let inName := dataName .input p lane
  let flags := multiplierFlags ((multiplierHints c).getD (c.taps - 1) .hdl)
  ⟨inName ++ "_last_tap", "casper_library_pfbs/last_tap",
    [("BitWidthOut", toString (c.effectiveOutputBits growth)),
     ("use_hdl", onOff flags.1), ("use_embedded", onOff flags.2)]⟩

/-- Exact `pfb_coeff_gen` child network (`pfb_coeff_gen_init.m:77-170`,
CASPER-220, CASPER-353): omits `Concat` when `T = 1`, sets `Counter`
`explicit_period` from `xilinx_counter_explicit_period()` with `period = "1"`,
and casts latency expressions via `double(...)`. -/
def coeffGenNetwork (c : Config) (periodMode : String) : BlockNetwork :=
  let addrBits := toString (c.raw.pfbSize - c.raw.nInputs)
  let memMode := if c.raw.coeffDistMem = "on" then "Distributed memory" else "Block RAM"
  let staticNodes : List BlockNode :=
    [⟨"din", "built-in/inport", [("Port", "1")]⟩,
     ⟨"sync", "built-in/inport", [("Port", "2")]⟩,
     ⟨"dout", "built-in/outport", [("Port", "1")]⟩,
     ⟨"sync_out", "built-in/outport", [("Port", "2")]⟩,
     ⟨"coeff", "built-in/outport", [("Port", "3")]⟩,
     ⟨"Delay", "xbsIndex_r4/Delay", [("latency", "double(bram_latency)+1+double(fan_latency)")]⟩,
     ⟨"Counter", "xbsIndex_r4/Counter",
       [("cnt_type", "Free Running"), ("arith_type", "Unsigned"),
        ("n_bits", addrBits), ("rst", "on"),
        ("explicit_period", periodMode), ("period", "1")]⟩,
     ⟨"Delay1", "xbsIndex_r4/Delay", [("latency", "double(bram_latency)+1+double(fan_latency)")]⟩] ++
    (if 1 < c.taps then
      [⟨"Concat", "xbsIndex_r4/Concat", [("num_inputs", toString c.taps)]⟩]
     else []) ++
    [⟨"Register", "xbsIndex_r4/Register", []⟩]
  let dynNodes : List BlockNode :=
    (List.range c.taps).flatMap fun j =>
      let idx := toString (j + 1)
      [⟨"fan_delay" ++ idx, "xbsIndex_r4/Delay", [("latency", "double(fan_latency)")]⟩,
       ⟨"ROM" ++ idx, "xbsIndex_r4/ROM",
         [("depth", toString c.phases), ("arith_type", "Signed  (2's comp)"),
          ("n_bits", toString c.coeffBits), ("bin_pt", toString (c.coeffBits - 1)),
          ("latency", "double(bram_latency)"), ("use_rpm", "on"),
          ("distributed_mem", memMode)]⟩,
       ⟨"Reinterpret" ++ idx, "xbsIndex_r4/Reinterpret",
         [("force_arith_type", "on"), ("force_bin_pt", "on"),
          ("arith_type", "Unsigned"), ("bin_pt", "0")]⟩]
  let staticWires : List (String × Nat × String × Nat) :=
    [("din", 1, "Delay1", 1), ("Delay1", 1, "dout", 1),
     ("sync", 1, "Counter", 1), ("sync", 1, "Delay", 1), ("Delay", 1, "sync_out", 1)] ++
    (if 1 < c.taps then [("Concat", 1, "Register", 1)] else []) ++
    [("Register", 1, "coeff", 1)]
  let dynWires : List (String × Nat × String × Nat) :=
    (List.range c.taps).flatMap fun j =>
      let idx := toString (j + 1)
      [("Counter", 1, "fan_delay" ++ idx, 1),
       ("fan_delay" ++ idx, 1, "ROM" ++ idx, 1),
       ("ROM" ++ idx, 1, "Reinterpret" ++ idx, 1),
       if c.taps = 1 then ("Reinterpret" ++ idx, 1, "Register", 1)
       else ("Reinterpret" ++ idx, 1, "Concat", j + 1)]
  ⟨staticNodes ++ dynNodes, staticWires ++ dynWires⟩

theorem coeffGen_counter_contract (c : Config) (periodMode : String) :
    ⟨"Counter", "xbsIndex_r4/Counter",
      [("cnt_type", "Free Running"), ("arith_type", "Unsigned"),
       ("n_bits", toString (c.raw.pfbSize - c.raw.nInputs)), ("rst", "on"),
       ("explicit_period", periodMode), ("period", "1")]⟩ ∈
      (coeffGenNetwork c periodMode).nodes := by
  simp [coeffGenNetwork]

theorem coeffGen_singleton_omits_concat (c : Config) (h1 : c.taps = 1) (periodMode : String) :
    (∀ b ∈ (coeffGenNetwork c periodMode).nodes, b.name ≠ "Concat") ∧
    ("Reinterpret1", 1, "Register", 1) ∈ (coeffGenNetwork c periodMode).wires := by
  have h1s : Nat.repr 1 = "1" := rfl
  simp only [coeffGenNetwork, h1, Nat.lt_irrefl, ↓reduceIte, List.range_one, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, toString, h1s]
  constructor
  · intro b hb
    rcases hb with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl) | rfl | rfl | rfl) <;>
      (simp only; decide)
  · simp

theorem coeffGen_multi_tap_has_concat (c : Config) (h2 : 2 ≤ c.taps) (periodMode : String) :
    ⟨"Concat", "xbsIndex_r4/Concat", [("num_inputs", toString c.taps)]⟩ ∈
      (coeffGenNetwork c periodMode).nodes ∧
    ("Concat", 1, "Register", 1) ∈ (coeffGenNetwork c periodMode).wires := by
  simp [coeffGenNetwork, show 1 < c.taps by omega]

theorem shared_delay_block_exact (c : Config) (h : c.shared = true) (lane : Nat) :
    frontBlockNode c 1 lane =
      ⟨dataName .input 1 lane ++ "_delay", "xbsIndex_r4/Delay",
        [("latency", toString (c.bram + 1 + c.fan))]⟩ := by
  simp [frontBlockNode, usesSharedDelay, alignmentDelayLatency, h]

theorem singleton_block_inventory_exact (c : Config) (growth p lane : Nat) :
    (singletonLaneBlockNodes c growth p lane).map BlockNode.name =
      [dataName .input p lane ++ "_coeff",
       dataName .input p lane ++ "_split",
       dataName .input p lane ++ "_pack",
       dataName .input p lane ++ "_product1",
       dataName .input p lane ++ "_scale1",
       dataName .input p lane ++ "_convert1",
       dataName .input p lane ++ "_product2",
       dataName .input p lane ++ "_scale2",
       dataName .input p lane ++ "_convert2"] ∧
    singletonSyncBlockNode c =
      ⟨"singleton_sync", "xbsIndex_r4/Delay", [("latency", toString (c.mult + c.add))]⟩ := by
  have h1s : Nat.repr 1 = "1" := rfl
  have h2s : Nat.repr 2 = "2" := rfl
  simp [singletonLaneBlockNodes, singletonSyncBlockNode, toString, h1s, h2s, String.append_assoc]

theorem first_tap_window_guard :
    firstTapWindowParam "hamming" = [("WindowType", "hamming")] ∧
    firstTapWindowParam "bohamwin" = [("WindowType", "bohamwin")] ∧
    firstTapWindowParam "userwindow" = [] ∧
    firstTapWindowParam "custom_fn" = [] := by decide

structure NumericOverrides where
  signed : Bool
  adderBits : Nat
  adderFraction : Nat
  adderWrap : Bool
  scale : Int
  outputBits : Nat
  outputFraction : Nat
  outputWrap : Bool
  quantization : Quantization
  convertLatency : Nat
  deriving DecidableEq, Repr

/-- Fixed parent overrides (`pfb_fir_init.m:143-156, 326-345`, CASPER-065,
CASPER-281): uses resolved `effectiveOutputBits` and growth-aware
`selectedQuantization`. -/
def numericOverrides (c : Config) (growth : Nat) : NumericOverrides :=
  let outW := c.effectiveOutputBits growth
  ⟨true, growth + 1 + c.productBP, c.productBP, true, -(growth : Int),
    outW, outW - 1, false,
    Numeric.selectedQuantization c.quantization c.productBP growth outW, c.add⟩

theorem parent_numeric_overrides (c : Config) (growth : Nat) :
    (numericOverrides c growth).adderBits = growth + 1 + c.productBP ∧
    (numericOverrides c growth).adderFraction = c.productBP ∧
    (numericOverrides c growth).adderWrap = true ∧
    (numericOverrides c growth).scale = -(growth : Int) ∧
    (numericOverrides c growth).outputBits = c.effectiveOutputBits growth ∧
    (numericOverrides c growth).outputFraction = c.effectiveOutputBits growth - 1 ∧
    (numericOverrides c growth).outputWrap = false ∧
    (numericOverrides c growth).quantization =
      Numeric.selectedQuantization c.quantization c.productBP growth (c.effectiveOutputBits growth) ∧
    (numericOverrides c growth).convertLatency = c.add := by
  simp [numericOverrides]

theorem singleton_convert_saturate (c : Config) (growth p lane : Nat) :
    ∀ b ∈ singletonLaneBlockNodes c growth p lane,
      b.source = "xbsIndex_r4/Convert" → ("overflow", "Saturate") ∈ b.params := by
  have h1s : Nat.repr 1 = "1" := rfl
  have h2s : Nat.repr 2 = "2" := rfl
  intro b hb hsrc
  simp only [singletonLaneBlockNodes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with (rfl | rfl | rfl) | ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;>
    simp_all

theorem parent_forces_truncation (c : Config) (growth : Nat)
    (h : Numeric.scaleShift c.productBP growth (c.effectiveOutputBits growth) ≤ 0) :
    (numericOverrides c growth).quantization = .truncate := by
  have hle := (Numeric.selected_quantization_nonpos_shift_iff
    c.productBP growth (c.effectiveOutputBits growth)).2 h
  simp [numericOverrides, Numeric.selectedQuantization, hle]

theorem parent_preserves_selected_rounding (c : Config) (growth : Nat)
    (h : 0 < Numeric.scaleShift c.productBP growth (c.effectiveOutputBits growth)) :
    (numericOverrides c growth).quantization = c.quantization := by
  simp only [numericOverrides]
  exact Numeric.selected_quantization_preserves_rounding
    c.quantization c.productBP growth (c.effectiveOutputBits growth) h

theorem default_source_ports :
    publicPortCount defaultConfig = 3 ∧
    coefficientGeneratorCount defaultConfig = 2 ∧
    alignmentDelayCount defaultConfig = 0 := by decide

end Casper.PfbFir.Source

namespace Casper.PfbFir.Mask

/-! Exact MATLAB value, equality, scalar-cell `strcmp`, `get_var`, `same_state`,
`save_state`, `delete_lines`/`invalidate_state`, `reuse_block`, window fallback
(`CASPER-187`/`CASPER-192`), `xilinx_counter_explicit_period` (`CASPER-353`),
`validate_delay_bram` (`CASPER-336`), `adder_tree_init`, and `pfb_fir_init`
callback semantics. -/

/-- All 11 numeric/logical classes plus `char`. -/
inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32
  | int64 | uint64 | logical | char
  deriving DecidableEq, Repr

def className : Class → String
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
  | .char => "char"

def isNumericClass : Class → Bool
  | .double | .single | .int8 | .uint8 | .int16 | .uint16
  | .int32 | .uint32 | .int64 | .uint64 => true
  | .logical | .char => false

def isNumericOrLogicalClass : Class → Bool
  | .char => false
  | _ => true

inductive Part where
  | finite (q : Rat)
  | nan | posInf | negInf
  deriving DecidableEq, Repr

structure Number where
  re : Part
  im : Part := .finite 0
  deriving DecidableEq, Repr

inductive Value where
  | array (cls : Class) (shape : List Nat) (complexStorage : Bool) (data : List Number)
  | cell (shape : List Nat) (data : List Value)
  deriving Repr

/-- Exact UTF-16 code-unit encoding for MATLAB `char` arrays (BMP single unit
and supplementary plane surrogate pair). -/
def units (c : Char) : List Nat :=
  let n := c.toNat
  if n < 65536 then [n]
  else [0xd800 + (n - 65536) / 1024, 0xdc00 + (n - 65536) % 1024]

def integer (i : Int) : Number := ⟨.finite i, .finite 0⟩
def scalar (c : Class) (i : Int) : Value := .array c [1, 1] false [integer i]
def num (i : Int) : Value := scalar .double i
def flag (b : Bool) : Value := scalar .logical (if b then 1 else 0)
def text (s : String) : Value :=
  let u := s.toList.flatMap units
  .array .char (if u.isEmpty then [0, 0] else [1, u.length]) false
    (u.map fun (n : Nat) => integer n)
def row (vs : List Value) : Value := .cell [1, vs.length] vs
def emptyDefaults : Value := .cell [0, 0] []
def missing : Value := .array .double [1, 1] false [⟨.nan, .finite 0⟩]

inductive Token where
  | leaf (cls : Option Class) (shape : List Nat) (data : List Number)
  | frame (shape : List Nat) (arity : Nat)
  deriving DecidableEq, Repr

def tokens (strict : Bool) : Value → List Token
  | .array c dims _ xs => [.leaf (if strict then some c else none) dims xs]
  | .cell dims xs => .frame dims xs.length :: xs.flatMap (tokens strict)

def noNaN : Token → Bool
  | .frame .. => true
  | .leaf _ _ xs => xs.all fun x => decide (x.re ≠ .nan ∧ x.im ≠ .nan)

def isequaln (a b : Value) : Bool := decide (tokens false a = tokens false b)
def isequal (a b : Value) : Bool := isequaln a b && (tokens false a).all noNaN
def sameValues (a b : Value) : Bool := decide (tokens true a = tokens true b)

/-- Unwrap a scalar `char` value or a `1×1` scalar cell containing a `char`
value, matching MATLAB `strcmp` scalar-cell semantics. -/
def asCharUnits : Value → Option (List Nat)
  | .array .char dims _ xs =>
    if dims = [0, 0] ∨ (dims.length = 2 ∧ dims[0]? = some 1 ∧ dims[1]? = some xs.length) then
      xs.mapM fun x =>
        match x with
        | ⟨.finite q, .finite 0⟩ =>
          if q.den = 1 ∧ 0 ≤ q.num then some q.num.toNat else none
        | _ => none
    else none
  | _ => none

def asScalarStrcmpUnits : Value → Option (List Nat)
  | v@(.array .char ..) => asCharUnits v
  | .cell [1, 1] [inner] => asCharUnits inner
  | _ => none

/-- Exact MATLAB `strcmp` on scalar char arrays and scalar 1×1 cellstr values.
Numeric arrays (even uint16 matching UTF-16 codes), non-scalar cells, empty
cells, and non-char scalar cells return `false`. -/
def matlabStrcmp (a b : Value) : Bool :=
  match asScalarStrcmpUnits a, asScalarStrcmpUnits b with
  | some ua, some ub => ua == ub
  | _, _ => false

theorem all_twelve_classes :
    [Class.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32,
     .int64, .uint64, .logical, .char].map className =
      ["double", "single", "int8", "uint8", "int16", "uint16", "int32", "uint32",
       "int64", "uint64", "logical", "char"] ∧
    ([Class.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32,
      .int64, .uint64, .logical].all isNumericOrLogicalClass) = true ∧
    isNumericOrLogicalClass .char = false := by decide

theorem numeric_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    isequaln (.array a s r x) (.array b t i y) = true ↔ s = t ∧ x = y := by
  simp [isequaln, tokens]

theorem ordinary_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    isequal (.array a s r x) (.array b t i y) = true ↔
      s = t ∧ x = y ∧ ∀ v ∈ x, v.re ≠ .nan ∧ v.im ≠ .nan := by
  simp [isequal, isequaln, tokens, noNaN, and_assoc]

theorem typed_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    sameValues (.array a s r x) (.array b t i y) = true ↔ a = b ∧ s = t ∧ x = y := by
  simp [sameValues, tokens]

theorem infinities_distinct :
    let pos : Value := .array .double [1, 1] false [⟨.posInf, .finite 0⟩]
    let neg : Value := .array .double [1, 1] false [⟨.negInf, .finite 0⟩]
    isequal pos pos = true ∧ isequal neg neg = true ∧
    isequal pos neg = false ∧ isequaln pos neg = false := by
  simp only [isequal, isequaln, tokens]
  decide

theorem imaginary_nan_rules :
    let imNan : Value := .array .double [1, 1] true [⟨.finite 1, .nan⟩]
    let realOne : Value := num 1
    isequal imNan imNan = false ∧ isequaln imNan imNan = true ∧
    isequaln imNan realOne = false ∧ sameValues imNan imNan = true := by
  simp only [isequal, isequaln, sameValues, num, scalar, integer, tokens]
  decide

theorem empty_shapes_distinct :
    isequal (.array .double [0, 0] false []) (.array .double [0, 2] false []) = false ∧
    isequal (.array .double [0, 2] false []) (.array .double [2, 0] false []) = false ∧
    isequaln (.array .double [0, 0] false []) (.array .uint8 [0, 0] false []) = true ∧
    sameValues (.array .double [0, 0] false []) (.array .uint8 [0, 0] false []) = false ∧
    sameValues (.cell [0, 2] []) (.cell [2, 0] []) = false := by
  simp only [isequal, isequaln, sameValues, tokens, List.flatMap_nil]
  decide

theorem utf16_and_strcmp_rules :
    isequal (text "𝄞") (.array .uint16 [1, 2] false [integer 55348, integer 56606]) = true ∧
    isequal (text "A") (scalar .uint8 65) = true ∧
    matlabStrcmp (text "A") (scalar .uint8 65) = false ∧
    matlabStrcmp (text "on") (.cell [1, 1] [text "on"]) = true ∧
    matlabStrcmp (.cell [1, 1] [text "on"]) (text "on") = true ∧
    matlabStrcmp (.cell [1, 1] [text "on"]) (.cell [1, 1] [text "on"]) = true ∧
    matlabStrcmp (text "on") (.cell [1, 2] [text "on", text "on"]) = false ∧
    matlabStrcmp (text "on") (.cell [1, 1] [num 1]) = false := by
  simp only [isequal, isequaln, matlabStrcmp, asScalarStrcmpUnits, asCharUnits,
    text, scalar, num, tokens, integer]
  decide

/-! ### `get_var`, `same_state`, `save_state`, `delete_lines`, `reuse_block` -/

/-- Element-level `strcmp` inside `strcmp(varname, varargin(1:2:end))` and
`strcmp(last_tap_args(1:2:end), 'BitWidthOut')`: when MATLAB compares a char
vector against a cell array of argument keys, each element is tested directly as
a char vector and nested `1×1` cells are NEVER unwrapped
(`strcmp('k', { {'k'} }) = false`, whereas standalone two-argument
`strcmp('on', {'on'}) = true` is modeled by `matlabStrcmp`). -/
def cellElemStrcmp (name : String) (v : Value) : Bool :=
  match asCharUnits v, asCharUnits (text name) with
  | some a, some b => a == b
  | _, _ => false

/-- Exact `get_var.m` odd-index first-key lookup (`names = varargin(1:2:end);
i = find(strcmp(varname, names), 1)`) with recursive `defaults` cell traversal
(`get_var(varname, varargin{2*i}{:})`). -/
def scanDirect (name : String) : List Value → Option Value
  | k :: v :: rest => if cellElemStrcmp name k then some v else scanDirect name rest
  | _ => none

def scanDefaults (name : String) : List Value → Option Value
  | k :: v :: rest =>
    if cellElemStrcmp "defaults" k then
      match v with
      | .cell _ xs => some ((scanDirect name xs).getD ((scanDefaults name xs).getD missing))
      | _ => some missing
    else scanDefaults name rest
  | _ => none

def getVarRaw (name : String) (args : List Value) : Value :=
  (scanDirect name args).getD ((scanDefaults name args).getD missing)

private theorem scanDefaults_cons (name : String) (k v : Value) (rest : List Value) :
    scanDefaults name (k :: v :: rest) =
      if cellElemStrcmp "defaults" k then
        match v with
        | .cell _ xs => some ((scanDirect name xs).getD ((scanDefaults name xs).getD missing))
        | _ => some missing
      else scanDefaults name rest := by
  cases v <;> rw [scanDefaults] <;> simp

/-- `scanDefaults` recurses into `getVarRaw name xs` for arbitrarily nested
`'defaults'` cells, matching `get_var.m:39-41` (`get_var(varname, varargin{2*i}{:})`). -/
theorem scanDefaults_recursive (name : String) (k : Value) (sh : List Nat)
    (xs rest : List Value) (h : cellElemStrcmp "defaults" k = true) :
    scanDefaults name (k :: .cell sh xs :: rest) = some (getVarRaw name xs) := by
  rw [scanDefaults_cons, h]
  rfl

theorem get_var_odd_index_first_key :
    isequal (getVarRaw "k" [text "x", text "k", text "defaults", row [text "k", num 0],
      text "k", num 7, text "k", num 9]) (num 7) = true ∧
    isequal (getVarRaw "k" [text "x", text "defaults",
      text "defaults", row [text "k", num 4]]) (num 4) = true ∧
    isequal (getVarRaw "k" [text "defaults",
      row [text "defaults", row [text "defaults", row [text "k", num 42]]]]) (num 42) = true ∧
    isequaln (getVarRaw "absent" [text "defaults", emptyDefaults]) missing = true := by
  have hkx : cellElemStrcmp "k" (text "x") = false := by decide
  have hkd : cellElemStrcmp "k" (text "defaults") = false := by decide
  have hkk : cellElemStrcmp "k" (text "k") = true := by decide
  have hdx : cellElemStrcmp "defaults" (text "x") = false := by decide
  have hdd : cellElemStrcmp "defaults" (text "defaults") = true := by decide
  have had : cellElemStrcmp "absent" (text "defaults") = false := by decide
  simp only [getVarRaw, scanDirect, scanDefaults_cons, scanDefaults, row, emptyDefaults,
    hkx, hkd, hkk, hdx, hdd, had,
    ↓reduceIte, Bool.false_eq_true, Option.getD_some, Option.getD_none,
    isequal, isequaln, num, scalar, missing, integer, tokens]
  decide

/-- True MATLAB semantics for `strcmp(name, varargin(1:2:end))`: nested `1×1`
scalar-cell keys `{ {'k'}, 5 }` are NOT unwrapped by `get_var` (returning `NaN`)
or by `updateFirstBitWidthOut`, whereas standalone two-argument
`strcmp('on', {'on'})` still returns `true`. -/
theorem get_var_nested_cell_key_not_unwrapped :
    isequaln (getVarRaw "k" [.cell [1, 1] [text "k"], num 5]) missing = true ∧
    isequaln (getVarRaw "k" [.cell [1, 1] [text "defaults"], row [text "k", num 8]]) missing = true ∧
    isequaln (getVarRaw "k" [text "defaults", row [.cell [1, 1] [text "k"], num 8]]) missing = true ∧
    matlabStrcmp (text "on") (.cell [1, 1] [text "on"]) = true := by
  have hck : cellElemStrcmp "k" (.cell [1, 1] [text "k"]) = false := by decide
  have hcd : cellElemStrcmp "k" (.cell [1, 1] [text "defaults"]) = false := by decide
  have hdc : cellElemStrcmp "defaults" (.cell [1, 1] [text "k"]) = false := by decide
  have hdd_cell : cellElemStrcmp "defaults" (.cell [1, 1] [text "defaults"]) = false := by decide
  have hkd : cellElemStrcmp "k" (text "defaults") = false := by decide
  have hdd : cellElemStrcmp "defaults" (text "defaults") = true := by decide
  simp only [getVarRaw, scanDirect, scanDefaults_cons, scanDefaults, row,
    hck, hcd, hdc, hdd_cell, hkd, hdd,
    ↓reduceIte, Bool.false_eq_true, Option.getD_some, Option.getD_none]
  simp only [matlabStrcmp, asScalarStrcmpUnits, asCharUnits,
    isequaln, text, missing, tokens]
  decide

/-- Cache record for `same_state.m` / `save_state.m` / `invalidate_state.m`. -/
structure Cache where
  version : Option Value := none
  state : Option Nat := none
  snapshot : Option Value := none
  parameters : List (String × Value) := []
  deriving Repr

def sameState (cache : Cache) (hash : Nat) (key : Value) : Bool :=
  cache.version.any (fun v => isequal v (num 3)) &&
    cache.state == some hash && cache.snapshot.any (fun v => sameValues v key)

def saveState (library : Bool) (hash : Nat) (key : Value)
    (params : List (String × Value)) : Cache :=
  if library then { parameters := params.reverse }
  else ⟨some (num 3), some hash, some key, params.reverse⟩

/-- `invalidate_state.m` called by `delete_lines.m` before deleting the first
line: clears `UserData.state` while preserving `UserData.parameters`. -/
def invalidateState (cache : Cache) : Cache :=
  { cache with state := none }

theorem same_state_v3_contract (cache : Cache) (h : Nat) (key : Value) :
    sameState cache h key = true ↔
      (∃ v, cache.version = some v ∧ isequal v (num 3) = true) ∧
      cache.state = some h ∧
      ∃ v, cache.snapshot = some v ∧ tokens true v = tokens true key := by
  rcases cache with ⟨_ | v, s, _ | x, p⟩ <;> simp [sameState, sameValues, and_assoc]

theorem invalidate_state_blocks_stale_hit (cache : Cache) (h : Nat) (key : Value) :
    sameState (invalidateState cache) h key = false ∧
    (invalidateState cache).parameters = cache.parameters := by
  simp [invalidateState, sameState]

theorem save_state_roundtrip (h : Nat) (key : Value) (p : List (String × Value)) :
    sameState (saveState false h key p) h key = true ∧
    sameState (saveState true h key p) h key = false := by
  have hv : isequal (num 3) (num 3) = true := by
    simp only [isequal, isequaln, num, scalar, integer, tokens]
    decide
  simp [saveState, sameState, sameValues, hv]

/-- ASCII case-insensitive comparison matching MATLAB `strcmpi` on block paths
and enum options (`reuse_block.m:131`, `xilinx_counter_explicit_period.m:19`). -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def asciiEqIgnoreCase (a b : String) : Bool :=
  a.toList.map asciiLowerChar == b.toList.map asciiLowerChar

private theorem asciiEqIgnoreCase_refl (s : String) : asciiEqIgnoreCase s s = true := by
  simp [asciiEqIgnoreCase]

/-- Exact `reuse_block.m`: filters direct children (`Parent == blk`), deduplicates
handles via `unique`, matches source case-insensitively (`strcmpi(source, refblk)`),
and on reuse updates ONLY explicitly supplied parameters while preserving every
omitted parameter untouched. -/
structure BlockState where
  parent : String
  name : String
  handle : Nat
  source : String
  params : List (String × String)
  deriving DecidableEq, Repr

def applyParamUpdate (existing : List (String × String)) (kv : String × String) :
    List (String × String) :=
  if existing.any (fun p => p.1 == kv.1) then
    existing.map (fun p => if p.1 == kv.1 then kv else p)
  else existing ++ [kv]

def applyParamUpdates (existing : List (String × String)) :
    List (String × String) → List (String × String)
  | [] => existing
  | kv :: rest => applyParamUpdates (applyParamUpdate existing kv) rest

def lookupParam (params : List (String × String)) (key : String) : Option String :=
  (params.find? fun p => p.1 == key).map Prod.snd

inductive ReuseOutcome where
  | created (path : String) (params : List (String × String))
  | reused (handle : Nat) (params : List (String × String))
  | replaced (oldHandle : Nat) (path : String) (params : List (String × String))
  | errorMultiple
  deriving DecidableEq, Repr

def reuseBlock (blk name refBlk : String) (hits : List BlockState)
    (forced : Bool) (updates : List (String × String)) : ReuseOutcome :=
  let direct := hits.filter fun b => b.parent == blk && b.name == name
  let handles := (direct.map BlockState.handle).eraseDups
  let childPath := blk ++ "/" ++ name.replace "/" "//"
  match handles with
  | [] => .created childPath updates
  | [h] =>
    match direct.find? (fun b => b.handle == h) with
    | some b =>
      if asciiEqIgnoreCase b.source refBlk || forced then
        .reused h (applyParamUpdates b.params updates)
      else
        .replaced h childPath updates
    | none => .created childPath updates
  | _ => .errorMultiple

private theorem applyParamUpdates_preserves_other (existing updates : List (String × String))
    (key : String) (habsent : ∀ kv ∈ updates, kv.1 ≠ key) :
    lookupParam (applyParamUpdates existing updates) key = lookupParam existing key := by
  induction updates generalizing existing with
  | nil => rfl
  | cons kv rest ih =>
    simp only [applyParamUpdates]
    have hkv : kv.1 ≠ key := habsent kv (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.1 ≠ key := fun p hp => habsent p (List.mem_cons_of_mem _ hp)
    rw [ih _ hrest]
    unfold lookupParam applyParamUpdate
    split
    · have hfind : ∀ xs : List (String × String),
          (xs.map (fun p => if p.1 == kv.1 then kv else p)).find? (fun p => p.1 == key) =
            xs.find? (fun p => p.1 == key) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.map_cons, List.find?_cons]
          by_cases heq : x.1 == kv.1
          · have hneq : (kv.1 == key) = false := beq_eq_false_iff_ne.mpr hkv
            have hxneq : (x.1 == key) = false := by
              have hxe : x.1 = kv.1 := beq_iff_eq.mp heq
              rw [hxe]; exact hneq
            simp only [heq, ↓reduceIte, hneq, hxneq, ihx]
          · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            cases hx : x.1 == key
            · exact ihx
            · rfl
      rw [hfind]
    · have hfind_app : ∀ xs : List (String × String),
          (xs ++ [kv]).find? (fun p => p.1 == key) = xs.find? (fun p => p.1 == key) := by
        intro xs
        induction xs with
        | nil =>
          simp [beq_eq_false_iff_ne.mpr hkv]
        | cons x xs ihx =>
          simp only [List.cons_append, List.find?_cons]
          cases x.1 == key <;> simp [ihx]
      rw [hfind_app]

/-- Positive `reuse_block` contract: reusing a compatible block preserves every
omitted parameter value untouched, and replacing a mismatched block resets to
the freshly supplied parameters. -/
theorem reuse_preserves_omitted_params (blk name refBlk : String) (b : BlockState)
    (forced : Bool) (updates : List (String × String)) (key : String)
    (hp : b.parent = blk) (hn : b.name = name) (hs : b.source = refBlk)
    (habsent : ∀ kv ∈ updates, kv.1 ≠ key) :
    reuseBlock blk name refBlk [b] forced updates =
      .reused b.handle (applyParamUpdates b.params updates) ∧
    lookupParam (applyParamUpdates b.params updates) key = lookupParam b.params key := by
  refine ⟨?_, applyParamUpdates_preserves_other b.params updates key habsent⟩
  have he : [b.handle].eraseDups = [b.handle] := rfl
  simp [reuseBlock, hp, hn, he, hs, asciiEqIgnoreCase_refl]

/-- `reuse_block.m:131` uses `strcmpi(source, refblk)`: differing ASCII case
reuses the existing block instead of replacing it. -/
theorem reuse_case_insensitive_source :
    reuseBlock "m/pfb" "pol2_in1_delay" "xbsIndex_r4/Delay"
      [{ parent := "m/pfb", name := "pol2_in1_delay", handle := 7,
         source := "XBSINDEX_R4/DELAY", params := [("latency", "4")] }] false [] =
      .reused 7 [("latency", "4")] := by decide

/-! ### CASPER-187 & CASPER-192: Window canonicalization and Python fallback -/

def canonicalWindowName (w : String) : String :=
  if w = "bohamwin" then "bohmanwin" else w

/-- Exact `_WINDOWS` dictionary keys of `casper_library/python/window.py` at
`6989d899e` (CASPER-192). -/
def pythonStockWindows : List String :=
  ["bartlett", "barthannwin", "blackman", "blackmanharris", "bohamwin",
   "bohmanwin", "chebwin", "flattopwin", "gausswin", "hamming", "hann",
   "hanning", "kaiser", "nuttallwin", "parzenwin", "rectwin", "tukeywin", "triang"]

inductive PythonWindowResult where
  | empty
  | singletonOne
  | stock (name : String) (length : Nat)
  | customCallable (name : String) (length : Nat)
  | errorNotFound (name : String)
  deriving DecidableEq, Repr

def pythonWindowDispatch (w : String) (n : Int) (hasCallableGlobal : Bool) : PythonWindowResult :=
  if w ∈ pythonStockWindows then
    if n < 1 then .empty
    else if n = 1 then .singletonOne
    else .stock w n.toNat
  else if hasCallableGlobal then .customCallable w n.toNat
  else .errorNotFound w

/-- Positive CASPER-187 & CASPER-192 contract: `bohamwin` canonicalizes to
`bohmanwin`, and EVERY one of the 16 advertised stock windows in `pfb_fir`'s
mask menu is present in `window.py`'s `_WINDOWS` both directly and after
canonicalization, producing exact lengths for `N < 1`, `N = 1`, and `N ≥ 2`. -/
theorem all_advertised_stock_windows_supported :
    canonicalWindowName "bohamwin" = "bohmanwin" ∧
    (∀ w ∈ Source.firstTapWindowOptions,
      w ∈ pythonStockWindows ∧ canonicalWindowName w ∈ pythonStockWindows) ∧
    Source.pfbFirWindowOptions = Source.firstTapWindowOptions ++ ["userwindow"] ∧
    pythonWindowDispatch "bohamwin" 0 false = .empty ∧
    pythonWindowDispatch "bohamwin" 1 false = .singletonOne ∧
    pythonWindowDispatch "bohmanwin" 64 false = .stock "bohmanwin" 64 ∧
    pythonWindowDispatch "userwindow" 64 true = .customCallable "userwindow" 64 ∧
    pythonWindowDispatch "unknown_win" 64 false = .errorNotFound "unknown_win" := by
  decide

/-! ### CASPER-353: `xilinx_counter_explicit_period` -/

def xilinxCounterExplicitPeriod (enumValues : List String) (defaultValue : String) : String :=
  if enumValues.any (fun s => asciiEqIgnoreCase s "explicit") ||
      !(defaultValue == "on" || defaultValue == "off") then
    "Explicit"
  else
    "on"

theorem counter_explicit_period_dispatch :
    xilinxCounterExplicitPeriod ["Explicit", "Inherited"] "Explicit" = "Explicit" ∧
    xilinxCounterExplicitPeriod [] "on" = "on" ∧
    xilinxCounterExplicitPeriod [] "off" = "on" ∧
    xilinxCounterExplicitPeriod [] "Explicit" = "Explicit" := by decide

/-! ### CASPER-336: `validate_delay_bram` wired ahead of cache/redraw -/

def flintmax : Int := 2 ^ 53

/-- Exact `delay_bram_address_count.m:7-11`: returns `0` whenever
`bram_latency < 1 || address_count < 2`. -/
def delayBramAddressCount (depth latency : Int) : Int :=
  if latency < 1 || depth ≤ latency + 1 then 0 else depth - latency

theorem delay_bram_address_count_zero_latency :
    delayBramAddressCount 4 0 = 0 ∧
    delayBramAddressCount 4 (-1) = 0 ∧
    delayBramAddressCount 4 3 = 0 ∧
    delayBramAddressCount 4 2 = 2 ∧
    delayBramAddressCount 4 1 = 3 := by decide

inductive BramValidationError where
  | invalidDelayLen
  | invalidBramLatency
  | delayTooSmall (depth latency : Int)
  deriving DecidableEq, Repr

inductive BramValidationResult where
  | ok (depth latency : Int)
  | error (err : BramValidationError)
  deriving DecidableEq, Repr

/-- Exact `validate_delay_bram.m`: checks `DelayLen` first (`0 ≤ d ≤ flintmax`),
returns early on `DelayLen == 0` (skipping `bram_latency`), then checks
`bram_latency` (`1 ≤ l ≤ flintmax`), then requires `address_count > 0`
(`depth > latency + 1`). -/
def validateDelayBram (depthIsValidInt : Bool) (depth : Int)
    (latencyIsValidInt : Bool) (latency : Int) : BramValidationResult :=
  if !depthIsValidInt || depth < 0 || flintmax < depth then
    .error .invalidDelayLen
  else if depth = 0 then
    .ok 0 latency
  else if !latencyIsValidInt || latency ≤ 0 || flintmax < latency then
    .error .invalidBramLatency
  else if delayBramAddressCount depth latency = 0 then
    .error (.delayTooSmall depth latency)
  else
    .ok depth latency

inductive BramInitResult where
  | validationError (err : BramValidationError)
  | cacheHit
  | redraw (depth latency : Int)
  deriving DecidableEq, Repr

/-- `delay_bram_init.m` runs `validate_delay_bram` BEFORE `same_state` cache hit. -/
def delayBramInit (depthValid : Bool) (depth : Int)
    (latValid : Bool) (latency : Int) (cacheMatches : Bool) : BramInitResult :=
  match validateDelayBram depthValid depth latValid latency with
  | .error e => .validationError e
  | .ok d l => if cacheMatches then .cacheHit else .redraw d l

theorem delay_bram_validation_before_cache (depthValid : Bool) (depth : Int)
    (latValid : Bool) (latency : Int) (e : BramValidationError)
    (h : validateDelayBram depthValid depth latValid latency = .error e)
    (cacheMatches : Bool) :
    delayBramInit depthValid depth latValid latency cacheMatches = .validationError e := by
  simp [delayBramInit, h]

theorem delay_bram_zero_skips_latency (latency : Int) (latValid : Bool) :
    validateDelayBram true 0 latValid latency = .ok 0 latency := by
  simp [validateDelayBram, flintmax]

theorem delay_bram_rejects_zero_latency_and_small_depth :
    validateDelayBram true 4 true 0 = .error .invalidBramLatency ∧
    validateDelayBram true 4 true 3 = .error (.delayTooSmall 4 3) ∧
    validateDelayBram true (flintmax + 1) true 1 = .error .invalidDelayLen ∧
    validateDelayBram true 4 true 1 = .ok 4 1 := by decide

/-! ### `adder_tree_init` typed validation ahead of cache/redraw -/

inductive AdderTreeInitResult where
  | invalidNInputs
  | invalidLatency
  | cacheHit
  | redraw (stages totalLatency : Nat)
  deriving DecidableEq, Repr

def adderTreeInit (nValid : Bool) (nInputs : Int) (latValid : Bool) (latency : Int)
    (cacheMatches : Bool) : AdderTreeInitResult :=
  if !nValid || nInputs ≤ 0 || flintmax < nInputs then .invalidNInputs
  else if !latValid || latency < 0 || flintmax < latency then .invalidLatency
  else if cacheMatches then .cacheHit
  else
    let stages := CasperLean.LastTap.Tree.ceilDepth nInputs.toNat
    .redraw stages (stages * latency.toNat)

theorem adder_tree_validation_before_cache (nValid : Bool) (nInputs : Int)
    (latValid : Bool) (latency : Int) (cacheMatches : Bool)
    (hbad : nInputs ≤ 0 ∨ flintmax < nInputs) :
    adderTreeInit nValid nInputs latValid latency cacheMatches = .invalidNInputs := by
  unfold adderTreeInit
  rcases hbad with h1 | h2
  · simp [h1]
  · simp [h2]

/-! ### `pfb_fir_init` exact callback order, `last_tap_args`, and short-circuit child errors -/

/-- Exact `last_tap_args` single-pair BitWidthOut update (`pfb_fir_init.m:159-165`,
CASPER-281): uses `find(strcmp(last_tap_args(1:2:end), 'BitWidthOut'), 1)`
(char-only element comparison via `cellElemStrcmp`, never unwrapping nested
`1×1` cells), replacing the first `'BitWidthOut'` pair or appending one. -/
def updateFirstBitWidthOut (resolved : Value) : List Value → List Value
  | [] => [text "BitWidthOut", resolved]
  | k :: v :: rest =>
    if cellElemStrcmp "BitWidthOut" k then k :: resolved :: rest
    else k :: v :: updateFirstBitWidthOut resolved rest
  | [k] => [k, text "BitWidthOut", resolved]

theorem last_tap_args_resolves_bitWidthOut :
    isequal (getVarRaw "BitWidthOut"
      (updateFirstBitWidthOut (num 26) [text "BitWidthOut", num 0, text "BitWidthOut", num 99]))
      (num 26) = true ∧
    isequal (getVarRaw "BitWidthOut"
      (updateFirstBitWidthOut (num 26) [text "PFBSize", num 5]))
      (num 26) = true ∧
    updateFirstBitWidthOut (num 26) [.cell [1, 1] [text "BitWidthOut"], num 0] =
      [.cell [1, 1] [text "BitWidthOut"], num 0, text "BitWidthOut", num 26] := by
  have hbb : cellElemStrcmp "BitWidthOut" (text "BitWidthOut") = true := by decide
  have hbp : cellElemStrcmp "BitWidthOut" (text "PFBSize") = false := by decide
  have hbc : cellElemStrcmp "BitWidthOut" (.cell [1, 1] [text "BitWidthOut"]) = false := by decide
  simp only [updateFirstBitWidthOut, getVarRaw, scanDirect, hbb, hbp, hbc,
    ↓reduceIte, Bool.false_eq_true, Option.getD_some,
    isequal, isequaln, num, scalar, integer, tokens]
  decide

def isCustomWindow (taps : Int) (windowVal : Value) : Bool :=
  decide (0 < taps) && matlabStrcmp windowVal (text "userwindow")

inductive PfbFirCallbackOutcome where
  | cacheHit (cache : Cache)
  | maskTypeError (cache : Cache)
  | emptyCleanup (cache : Cache)
  | multiplierError (stage : Nat) (cache : Cache)
  | childError (reason : String) (cache : Cache)
  | redrawn (taps : Int) (resolvedBitWidthOut : Int) (convQuant : Quantization) (cache : Cache)
  deriving Repr

/-- Exact `pfb_fir_init.m` callback order:
1. Read `TotalTaps` & `WindowType`, compute `custom_window`.
2. Unless `custom_window`, check `same_state` -> early return on cache hit.
3. `check_mask_type` -> fail if wrong mask type.
4. `TotalTaps == 0` -> `delete_lines` (invalidates cache), `clean_blocks`, clear
   `AttributesFormatString`, `save_state`, return BEFORE `multiplier_specification`.
5. `multiplier_specification` -> throw `casper:InvalidMultiplierSpecification`
   before `delete_lines` if any normalized stage is outside `{0, 1, 2}`.
6. Compute `bit_growth`, resolve `BitWidthOut == 0`, compute `conv_quant`.
7. `delete_lines` -> `invalidate_state` clears `cache.state` BEFORE building
   children; any child error short-circuits immediately with `cache.state = none`
   and NEVER calls `save_state`.
8. On success, `save_state` writes version 3 snapshot with original `varargin`. -/
def pfbFirCallback (r : RawConfig) (windowVal : Value) (growth : Nat)
    (cache : Cache) (hash : Nat) (key : Value) (savedParams : List (String × Value))
    (maskOK library : Bool) (childFailure : Option String) : PfbFirCallbackOutcome :=
  let custom := isCustomWindow r.taps windowVal
  if !custom && sameState cache hash key then
    .cacheHit cache
  else if !maskOK then
    .maskTypeError cache
  else if r.taps = 0 then
    .emptyCleanup (saveState library hash key savedParams)
  else
    match selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec) with
    | .invalidStage stage => .multiplierError stage cache
    | .ok _ =>
      let prodBP := r.bitWidthIn.toNat + r.coeffBitWidth.toNat - 2
      let adderOut := Numeric.adderWidth prodBP growth
      let resolvedOut : Int := if r.bitWidthOut = 0 then (adderOut : Int) else r.bitWidthOut
      let q := (parseQuantization r.quantization).getD .truncate
      let convQ := Numeric.selectedQuantization q prodBP growth resolvedOut.toNat
      let invalidated := invalidateState cache
      match childFailure with
      | some err => .childError err invalidated
      | none => .redrawn r.taps resolvedOut convQ (saveState library hash key savedParams)

theorem custom_window_bypasses_cache (r : RawConfig) (ht : 0 < r.taps)
    (cache : Cache) (h : Nat) (key : Value) (p : List (String × Value))
    (maskOK library : Bool) (cf : Option String) :
    pfbFirCallback r (text "userwindow") 0 cache h key p maskOK library cf ≠ .cacheHit cache := by
  have hcw : isCustomWindow r.taps (text "userwindow") = true := by
    simp [isCustomWindow, ht]
    decide
  unfold pfbFirCallback
  simp only [hcw, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

theorem zero_taps_skips_multiplier_validation (r : RawConfig) (h0 : r.taps = 0)
    (w : Value) (g : Nat) (cache : Cache) (h : Nat) (key : Value)
    (p : List (String × Value)) (library : Bool) (cf : Option String)
    (hmiss : sameState cache h key = false) :
    pfbFirCallback r w g cache h key p true library cf =
      .emptyCleanup (saveState library h key p) := by
  have hcw : isCustomWindow 0 w = false := by simp [isCustomWindow]
  simp [pfbFirCallback, h0, hcw, hmiss]

theorem child_error_short_circuits_with_invalidated_cache (r : RawConfig)
    (w : Value) (g : Nat) (cache : Cache) (h : Nat) (key : Value)
    (p : List (String × Value)) (library : Bool) (err : String)
    (hmiss : sameState cache h key = false) (hne : r.taps ≠ 0)
    (hm : ∃ ys, selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec) = .ok ys) :
    pfbFirCallback r w g cache h key p true library (some err) =
      .childError err (invalidateState cache) ∧
    sameState (invalidateState cache) h key = false := by
  rcases hm with ⟨ys, hys⟩
  have hnotHit : (!isCustomWindow r.taps w && sameState cache h key) = false := by
    simp [hmiss]
  refine ⟨?_, (invalidate_state_blocks_stale_hit cache h key).1⟩
  simp [pfbFirCallback, hnotHit, hne, hys]

theorem multiplier_error_before_invalidation (r : RawConfig)
    (w : Value) (g : Nat) (cache : Cache) (h : Nat) (key : Value)
    (p : List (String × Value)) (library : Bool) (cf : Option String) (stage : Nat)
    (hmiss : sameState cache h key = false) (hne : r.taps ≠ 0)
    (herr : selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec) = .invalidStage stage) :
    pfbFirCallback r w g cache h key p true library cf = .multiplierError stage cache := by
  have hnotHit : (!isCustomWindow r.taps w && sameState cache h key) = false := by
    simp [hmiss]
  simp [pfbFirCallback, hnotHit, hne, herr]

end Casper.PfbFir.Mask
