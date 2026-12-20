import CasperLean.Blocks.PfbFirRealConfig
import CasperLean.Blocks.PfbFirRealNumeric
import CasperLean.Blocks.PfbFirSource

/-!
# Source-facing real PFB topology and MATLAB mask/callback model

Descriptors and MATLAB mask/helper/callback model for `pfb_fir_real` at
`mlib_devel@1525e02316c693758db9f4fd3199e1c9e7c61bb2`.
Covers empty (`T = 0`), singleton (`T = 1`, `CASPER-220`), and multi-tap (`T ≥ 2`)
topologies, single `conv_latency` assignment (`CASPER-409`), evaluated shared
alignment delay (`CASPER-366`), growth-aware forced truncation (`CASPER-065`),
`pfb_coeff_gen` (`CASPER-353`), and `Casper.PfbFirReal.Mask` (`n_pol_blocks`
recovery and `eval_param` fallback for `CASPER-108`, legacy `first_tap_real`
upgrade policy, exact `pfb_fir_real_init` callback order, `validate_delay_bram`,
`window.py`, `get_var`, `same_state`/`save_state`/`delete_lines`, `reuse_block`).
-/
namespace Casper.PfbFirReal.Source

def sourceRevision : String := "1525e02316c693758db9f4fd3199e1c9e7c61bb2"
def catalogEntry : String := "casper_library_pfbs/pfb_fir_real"
def sourceLibrary : String := "casper_library/casper_library_pfbs.slx"
def sourceInitializer : String := "casper_library/pfb_fir_real_init.m"
def sourceSID : Nat := 11

abbrev BlockNode := Casper.PfbFir.Source.BlockNode
abbrev BlockNetwork := Casper.PfbFir.Source.BlockNetwork
abbrev onOff := Casper.PfbFir.Source.onOff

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
def syncPort : Nat := 1

def dataName (direction : Direction) (polarization lane : Nat) : String :=
  "pol" ++ toString (polarization + 1) ++
    (match direction with | .input => "_in" | .output => "_out") ++
    toString (lane + 1)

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

def frontKind (c : Config) (polarization : Nat) : FrontKind :=
  if usesSharedDelay c polarization then .alignmentDelay else .coefficientGenerator

def coefficientGeneratorCount (c : Config) : Nat :=
  if c.sharing then c.lanes else c.pols * c.lanes

def alignmentDelayCount (c : Config) : Nat :=
  if c.sharing then c.lanes else 0

/-- Fixed shared-polarization delay parameter (`pfb_fir_real_init.m:220-221`,
`CASPER-366`): evaluated numeric string `tostring(bram_latency+1+fan_latency)`
instead of the mask-workspace expression `'bram_latency+1+fan_latency'`. -/
def alignmentDelayLatency (c : Config) : String :=
  toString (c.bram + 1 + c.fan)

theorem shared_has_two_polarizations (c : Config) (h : c.sharing = true) : c.pols = 2 := by
  have hpair : c.raw.makeBiplex = "on" ∧ c.raw.coeffsShare = "on" := by
    simpa [Config.sharing] using h
  simp [Config.pols, hpair.1]

theorem front_counts (c : Config) :
    coefficientGeneratorCount c + alignmentDelayCount c = c.pols * c.lanes := by
  by_cases hs : c.sharing = true
  · have hp := shared_has_two_polarizations c hs
    simp [coefficientGeneratorCount, alignmentDelayCount, hs, hp, Nat.two_mul]
  · simp [coefficientGeneratorCount, alignmentDelayCount, hs]

theorem first_polarization_has_coefficients (c : Config) :
    frontKind c 0 = .coefficientGenerator ∧ coefficientOwner c 0 = 0 := by
  simp [frontKind, coefficientOwner, usesSharedDelay]

/-- Restated `CASPER-366` contract: shared polarization 2 builds an alignment
delay reusing polarization 1's coefficients, with latency explicitly evaluated
from the resolved arguments (`tostring(bram_latency+1+fan_latency)`). -/
theorem shared_second_polarization (c : Config) (h : c.sharing = true) :
    frontKind c 1 = .alignmentDelay ∧ coefficientOwner c 1 = 0 ∧
    alignmentDelayLatency c = toString (c.bram + 1 + c.fan) := by
  simp [frontKind, coefficientOwner, usesSharedDelay, alignmentDelayLatency, h]

theorem unshared_coefficient_owner (c : Config) (h : c.sharing = false) (p : Nat) :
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

theorem coefficient_parameters (c : Config) (lane : Nat) :
    (coefficientParameters c lane).lane = lane ∧
    (coefficientParameters c lane).romDepth = c.phases ∧
    (coefficientParameters c lane).romLatency + 1 +
      (coefficientParameters c lane).fanLatency = c.front ∧
    (coefficientParameters c lane).debugMode = false := by
  simp [coefficientParameters, Config.front, Nat.add_comm, Nat.add_assoc]

structure AdderParameters where
  inputs : Nat
  stages : Nat
  latencyPerStage : Nat
  firstStageHDL : Bool
  laterStageHDL : Bool
  hardwareSelection : String
  floatingPoint : Bool
  dataValidEnable : Bool
  deriving DecidableEq, Repr

/-- Parent `adder_folding` becomes child `first_stage_hdl`. The child also
retains the legacy string `adder_imp=on` branch before resolving hardware. -/
def adderParameters (c : Config) : AdderParameters :=
  ⟨c.taps, c.depth, c.add,
   if c.raw.adderImp = "on" then true else c.raw.adderFolding == "on",
   c.raw.adderImp == "Behavioral",
   if c.raw.adderImp = "Behavioral" then "Fabric" else c.raw.adderImp,
   false, false⟩

theorem adder_parameter_forwarding (c : Config) :
    (adderParameters c).inputs = c.taps ∧
    (adderParameters c).stages = CasperLean.LastTap.Tree.ceilDepth c.taps ∧
    (adderParameters c).latencyPerStage = c.add ∧
    (adderParameters c).floatingPoint = false ∧
    (adderParameters c).dataValidEnable = false := by
  simp [adderParameters, Config.depth]

theorem behavioral_adder_selection (c : Config) (h : c.raw.adderImp = "Behavioral") :
    (adderParameters c).laterStageHDL = true ∧
    (adderParameters c).hardwareSelection = "Fabric" := by
  simp [adderParameters, h]

theorem fabric_or_dsp_adder_selection (c : Config)
    (h : c.raw.adderImp = "Fabric" ∨ c.raw.adderImp = "DSP48") :
    (adderParameters c).laterStageHDL = false ∧
    (adderParameters c).hardwareSelection = c.raw.adderImp := by
  rcases h with h | h <;> simp [adderParameters, h]

abbrev TapKind := Casper.PfbFir.TapKind
abbrev tapKind := Casper.PfbFir.tapKind

def multiplierFlags : MultImplementation → Bool × Bool
  | .core => (false, false)
  | .embedded => (false, true)
  | .hdl => (true, false)

/-- `physicalDataBits` is not inferred from the binary-point mask parameter.
Reinterpret preserves the physical word, including every high bit. Singleton
and last taps have no data RAM; zero `dataDelay`/`memoryLatency` there denotes
absence of that child. -/
structure TapParameters where
  kind : TapKind
  physicalDataBits : Nat
  dataBinaryPoint : Int
  coefficientBits : Nat
  coefficientBinaryPoint : Int
  productBits : Nat
  productBinaryPoint : Int
  coefficientTailBits : Nat
  multiplierLatency : Nat
  dataDelay : Nat
  memoryLatency : Nat
  syncDelay : Nat
  useHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

def tapParameters (c : Config) (physicalWidth stage : Nat) : TapParameters :=
  let kind := tapKind c.taps stage
  let hasBram := kind == .first || kind == .middle
  { kind := kind
    physicalDataBits := physicalWidth
    dataBinaryPoint := c.inputBP
    coefficientBits := c.coeffBits
    coefficientBinaryPoint := c.coefficientBP
    productBits := physicalWidth + c.coeffBits
    productBinaryPoint := c.productBP
    coefficientTailBits := (c.taps - (stage + 1)) * c.coeffBits
    multiplierLatency := c.mult
    dataDelay := if hasBram then c.spacing else 0
    memoryLatency := if hasBram then c.bram else 0
    syncDelay := if hasBram then c.spacing else c.mult
    useHDL := (multiplierFlags ((multiplierHints c).getD stage .hdl)).1
    useEmbedded := (multiplierFlags ((multiplierHints c).getD stage .hdl)).2 }

theorem tap_parameters (c : Config) (physicalWidth stage : Nat) :
    (tapParameters c physicalWidth stage).kind = tapKind c.taps stage ∧
    (tapParameters c physicalWidth stage).physicalDataBits = physicalWidth ∧
    (tapParameters c physicalWidth stage).dataBinaryPoint = c.raw.bitWidthIn - 1 ∧
    (tapParameters c physicalWidth stage).coefficientBits = c.coeffBits ∧
    (tapParameters c physicalWidth stage).coefficientBinaryPoint = c.raw.coeffBitWidth - 1 ∧
    (tapParameters c physicalWidth stage).productBits = physicalWidth + c.coeffBits ∧
    (tapParameters c physicalWidth stage).multiplierLatency = c.mult := by
  simp [tapParameters, Config.inputBP, Config.coefficientBP]

theorem product_binary_points (c : Config) :
    c.inputBP + c.coefficientBP = c.productBP := by
  simp only [Config.inputBP, Config.coefficientBP, Config.productBP, rawProductBP]
  omega

theorem first_tap_delay (c : Config) (hmulti : 2 ≤ c.taps) (physicalWidth : Nat) :
    (tapParameters c physicalWidth 0).dataDelay = c.phases * c.raw.nPolBlocks.toNat ∧
    (tapParameters c physicalWidth 0).syncDelay = c.spacing := by
  simp [tapParameters, tapKind, Casper.PfbFir.tapKind, show c.taps ≠ 1 by omega, Config.spacing_eq]

theorem last_stage_kind (c : Config) (hmulti : 2 ≤ c.taps) :
    tapKind c.taps (c.taps - 1) = .last := by
  simp [tapKind, Casper.PfbFir.tapKind, show c.taps ≠ 1 by omega,
    show c.taps - 1 ≠ 0 by omega, show c.taps - 1 + 1 = c.taps by omega]

theorem singleton_stage_kind (c : Config) (h1 : c.taps = 1) :
    tapKind c.taps 0 = .singleton := by
  simp [tapKind, Casper.PfbFir.tapKind, h1]

theorem last_tap_latency (c : Config) (hmulti : 2 ≤ c.taps) (physicalWidth : Nat) :
    (tapParameters c physicalWidth (c.taps - 1)).dataDelay = 0 ∧
    (tapParameters c physicalWidth (c.taps - 1)).syncDelay = c.mult ∧
    (tapParameters c physicalWidth (c.taps - 1)).multiplierLatency = c.mult := by
  simp [tapParameters, last_stage_kind c hmulti]

theorem singleton_tap_latency (c : Config) (h1 : c.taps = 1) (physicalWidth : Nat) :
    (tapParameters c physicalWidth 0).kind = .singleton ∧
    (tapParameters c physicalWidth 0).dataDelay = 0 ∧
    (tapParameters c physicalWidth 0).memoryLatency = 0 ∧
    (tapParameters c physicalWidth 0).syncDelay = c.mult ∧
    (tapParameters c physicalWidth 0).multiplierLatency = c.mult := by
  simp [tapParameters, singleton_stage_kind c h1]

/-- The source Concat puts ROM1 at the MSB; every real tap peels the LSB.
Stage and ROM indices must therefore be distinguished. -/
def stageROM (c : Config) (stage : Nat) : Nat := c.taps - 1 - stage

theorem stage_rom_in_range (c : Config) (stage : Fin c.taps) : stageROM c stage.val < c.taps := by
  have h := c.taps_pos
  simp only [stageROM]
  omega

theorem stage_rom_reversed (c : Config) (stage : Fin c.taps) :
    stageROM c stage.val + stage.val + 1 = c.taps := by
  have h := stage.isLt
  simp only [stageROM]
  omega

theorem stage_rom_injective (c : Config) (a b : Fin c.taps)
    (h : stageROM c a.val = stageROM c b.val) : a = b := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [stageROM] at h
  apply Fin.ext
  omega

theorem first_last_rom_order (c : Config) :
    stageROM c 0 = c.taps - 1 ∧ stageROM c (c.taps - 1) = 0 := by
  simp [stageROM]

def coefficientIndex (c : Config) (lane stage phase : Nat) : Nat :=
  stageROM c stage * c.samples + phase * c.lanes + lane

/-- Tree slot equals the physical stage: root lines 392-415 do not reverse it.
Only the packed coefficient-word order is reversed. -/
def adderSlot (stage : Nat) : Nat := stage
def adderPort (stage : Nat) : Nat := stage + 2

theorem adder_stage_order (a b : Nat) : adderPort a < adderPort b ↔ a < b := by
  simp only [adderPort]
  omega

/-- Symbolic node identities covering both `T = 1` singleton datapaths
(`CASPER-220`) and `T ≥ 2` multi-tap chains. -/
inductive Node where
  | syncInput | syncOutput | finalSyncDelay | singletonSync
  | dataInput (polarization lane : Nat)
  | dataOutput (polarization lane : Nat)
  | front (polarization lane : Nat)
  | tap (polarization lane stage : Nat)
  | singletonCoeff (polarization lane : Nat)
  | singletonData (polarization lane : Nat)
  | singletonProduct (polarization lane : Nat)
  | adder (polarization lane : Nat)
  | scale (polarization lane : Nat)
  | convert (polarization lane : Nat)
  deriving DecidableEq, Repr

def nodeLibrary (c : Config) : Node → String
  | .syncInput | .dataInput _ _ => "built-in/inport"
  | .syncOutput | .dataOutput _ _ => "built-in/outport"
  | .finalSyncDelay | .singletonSync => "xbsIndex_r4/Delay"
  | .front p _ => if usesSharedDelay c p then "xbsIndex_r4/Delay"
      else "casper_library_pfbs/pfb_coeff_gen"
  | .tap _ _ stage => match tapKind c.taps stage with
      | .singleton => "xbsIndex_r4/Mult"
      | .first => "casper_library_pfbs/first_tap_real"
      | .middle => "casper_library_pfbs/tap_real"
      | .last => "casper_library_pfbs/last_tap_real"
  | .singletonCoeff _ _ | .singletonData _ _ => "xbsIndex_r4/Reinterpret"
  | .singletonProduct _ _ => "xbsIndex_r4/Mult"
  | .adder _ _ => "casper_library_misc/adder_tree"
  | .scale _ _ => "xbsIndex_r4/Scale"
  | .convert _ _ => "xbsIndex_r4/Convert"

theorem real_child_libraries (c : Config) (hmulti : 2 ≤ c.taps) (p lane : Nat) :
    nodeLibrary c (.tap p lane 0) = "casper_library_pfbs/first_tap_real" ∧
    nodeLibrary c (.tap p lane (c.taps - 1)) = "casper_library_pfbs/last_tap_real" ∧
    nodeLibrary c (.adder p lane) = "casper_library_misc/adder_tree" ∧
    nodeLibrary c (.scale p lane) = "xbsIndex_r4/Scale" ∧
    nodeLibrary c (.convert p lane) = "xbsIndex_r4/Convert" := by
  have first : tapKind c.taps 0 = .first := by
    simp [tapKind, Casper.PfbFir.tapKind, show c.taps ≠ 1 by omega]
  simp only [nodeLibrary, first, last_stage_kind c hmulti, and_self]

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

def singletonLaneWires (c : Config) (p lane : Nat) : List Wire :=
  [⟨⟨.front (coefficientOwner c p) lane, 3⟩, ⟨.singletonCoeff p lane, 1⟩⟩,
   ⟨⟨.front p lane, 1⟩, ⟨.singletonData p lane, 1⟩⟩,
   ⟨⟨.singletonData p lane, 1⟩, ⟨.singletonProduct p lane, 1⟩⟩,
   ⟨⟨.singletonCoeff p lane, 1⟩, ⟨.singletonProduct p lane, 2⟩⟩,
   ⟨⟨.singletonSync, 1⟩, ⟨.adder p lane, 1⟩⟩,
   ⟨⟨.singletonProduct p lane, 1⟩, ⟨.adder p lane, 2⟩⟩]

def adjacentWires (p lane stage : Nat) : List Wire :=
  [⟨⟨.tap p lane stage, 1⟩, ⟨.tap p lane (stage + 1), 1⟩⟩,
   ⟨⟨.tap p lane stage, 2⟩, ⟨.tap p lane (stage + 1), 2⟩⟩,
   ⟨⟨.tap p lane stage, 3⟩, ⟨.tap p lane (stage + 1), 3⟩⟩,
   ⟨⟨.tap p lane stage, 4⟩, ⟨.adder p lane, adderPort stage⟩⟩]

def chainWires (p lane : Nat) : Nat → List Wire
  | 0 => []
  | n + 1 => chainWires p lane n ++ adjacentWires p lane n

def finalWires (c : Config) (p lane : Nat) : List Wire :=
  [⟨⟨.tap p lane (c.taps - 1), 2⟩, ⟨.adder p lane, 1⟩⟩,
   ⟨⟨.tap p lane (c.taps - 1), 1⟩, ⟨.adder p lane, c.taps + 1⟩⟩]

def outputWires (p lane : Nat) : List Wire :=
  [⟨⟨.adder p lane, 2⟩, ⟨.scale p lane, 1⟩⟩,
   ⟨⟨.scale p lane, 1⟩, ⟨.convert p lane, 1⟩⟩,
   ⟨⟨.convert p lane, 1⟩, ⟨.dataOutput p lane, 1⟩⟩]

def syncWires (c : Config) : List Wire :=
  (if c.taps = 1 then [⟨⟨.front 0 0, 2⟩, ⟨.singletonSync, 1⟩⟩] else []) ++
  [⟨⟨.adder 0 0, 1⟩, ⟨.finalSyncDelay, 1⟩⟩,
   ⟨⟨.finalSyncDelay, 1⟩, ⟨.syncOutput, 1⟩⟩]

def laneWires (c : Config) (p lane : Nat) : List Wire :=
  frontWires c p lane ++
    (if c.taps = 1 then singletonLaneWires c p lane
     else firstWires c p lane ++ chainWires p lane (c.taps - 1) ++ finalWires c p lane) ++
    outputWires p lane

def singletonLaneNodes (p lane : Nat) : List Node :=
  [.singletonCoeff p lane, .singletonData p lane, .singletonProduct p lane]

def laneNodes (c : Config) (p lane : Nat) : List Node :=
  [.dataInput p lane, .front p lane, .adder p lane, .scale p lane,
   .convert p lane, .dataOutput p lane] ++
    (if c.taps = 1 then singletonLaneNodes p lane
     else (List.range c.taps).map fun stage => .tap p lane stage)

def graphNodes (c : Config) : List Node :=
  [.syncInput, .syncOutput, .finalSyncDelay] ++
    (if c.taps = 1 then [.singletonSync] else []) ++
    (List.range c.pols).flatMap fun p => (List.range c.lanes).flatMap (laneNodes c p)

def graphWires (c : Config) : List Wire :=
  syncWires c ++
    (List.range c.pols).flatMap fun p => (List.range c.lanes).flatMap (laneWires c p)

theorem three_wire_chain_and_product (p lane stage : Nat) :
    adjacentWires p lane stage =
      [⟨⟨.tap p lane stage, 1⟩, ⟨.tap p lane (stage + 1), 1⟩⟩,
       ⟨⟨.tap p lane stage, 2⟩, ⟨.tap p lane (stage + 1), 2⟩⟩,
       ⟨⟨.tap p lane stage, 3⟩, ⟨.tap p lane (stage + 1), 3⟩⟩,
       ⟨⟨.tap p lane stage, 4⟩, ⟨.adder p lane, stage + 2⟩⟩] := rfl

theorem common_first_sync (c : Config) (p lane : Nat) :
    ⟨⟨.front 0 0, 2⟩, ⟨.tap p lane 0, 2⟩⟩ ∈ firstWires c p lane := by
  simp [firstWires]

theorem shared_coefficient_wire (c : Config) (h : c.sharing = true) (lane : Nat) :
    ⟨⟨.front 0 lane, 3⟩, ⟨.tap 1 lane 0, 3⟩⟩ ∈ firstWires c 1 lane := by
  simp [firstWires, coefficientOwner, usesSharedDelay, h]

theorem final_product_tree_port (c : Config) (hmulti : 2 ≤ c.taps) (p lane : Nat) :
    ⟨⟨.tap p lane (c.taps - 1), 1⟩,
      ⟨.adder p lane, adderPort (c.taps - 1)⟩⟩ ∈ finalWires c p lane := by
  have he : adderPort (c.taps - 1) = c.taps + 1 := by
    simp only [adderPort]
    omega
  simp [finalWires, he]

theorem singleton_topology_connected (c : Config) (h1 : c.taps = 1) (p lane : Nat) :
    .singletonSync ∈ graphNodes c ∧
    ⟨⟨.front 0 0, 2⟩, ⟨.singletonSync, 1⟩⟩ ∈ syncWires c ∧
    ⟨⟨.adder 0 0, 1⟩, ⟨.finalSyncDelay, 1⟩⟩ ∈ syncWires c ∧
    ⟨⟨.finalSyncDelay, 1⟩, ⟨.syncOutput, 1⟩⟩ ∈ syncWires c ∧
    ⟨⟨.singletonSync, 1⟩, ⟨.adder p lane, 1⟩⟩ ∈ singletonLaneWires c p lane ∧
    ⟨⟨.singletonProduct p lane, 1⟩, ⟨.adder p lane, 2⟩⟩ ∈ singletonLaneWires c p lane ∧
    ⟨⟨.convert p lane, 1⟩, ⟨.dataOutput p lane, 1⟩⟩ ∈ outputWires p lane := by
  simp [graphNodes, syncWires, singletonLaneWires, outputWires, h1]

theorem chain_wire_count (p lane stages : Nat) :
    (chainWires p lane stages).length = 4 * stages := by
  induction stages with
  | zero => rfl
  | succ n ih => simp [chainWires, adjacentWires, ih, Nat.mul_add]

theorem lane_node_count (c : Config) (hmulti : 2 ≤ c.taps) (p lane : Nat) :
    (laneNodes c p lane).length = c.taps + 6 := by
  simp only [laneNodes, show c.taps ≠ 1 by omega, ↓reduceIte,
    List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

theorem singleton_lane_node_count (c : Config) (h1 : c.taps = 1) (p lane : Nat) :
    (laneNodes c p lane).length = 9 := by
  simp [laneNodes, singletonLaneNodes, h1]

theorem lane_wire_count (c : Config) (hmulti : 2 ≤ c.taps) (p lane : Nat) :
    (laneWires c p lane).length =
      4 * c.taps + (if usesSharedDelay c p then 5 else 6) := by
  simp only [laneWires, show c.taps ≠ 1 by omega, ↓reduceIte,
    List.length_append, chain_wire_count]
  by_cases hs : usesSharedDelay c p = true
  · simp [frontWires, firstWires, finalWires, outputWires, hs]
    omega
  · simp [frontWires, firstWires, finalWires, outputWires, hs]
    omega

theorem singleton_lane_wire_count (c : Config) (h1 : c.taps = 1) (p lane : Nat) :
    (laneWires c p lane).length =
      if usesSharedDelay c p then 10 else 11 := by
  simp only [laneWires, h1, ↓reduceIte]
  by_cases hs : usesSharedDelay c p = true
  · simp [frontWires, singletonLaneWires, outputWires, hs]
  · simp [frontWires, singletonLaneWires, outputWires, hs]

/-! ### Exact block/parameter/wire descriptors (`CASPER-065`, `108`, `220`, `353`, `366`, `409`) -/

/-- `TotalTaps == 0` early cleanup (`pfb_fir_real_init.m:116-122`): empty graph and
cleared `AttributesFormatString`. -/
def emptyCleanupNetwork : BlockNetwork := ⟨[], []⟩
def emptyAttributesFormat : String := ""

theorem empty_cleanup_exact :
    emptyCleanupNetwork = ⟨[], []⟩ ∧ emptyAttributesFormat = "" := ⟨rfl, rfl⟩

/-- Exact root front-end block node (`pfb_fir_real_init.m:218-236`): either
`xbsIndex_r4/Delay` with evaluated latency (`CASPER-366`) or `pfb_coeff_gen`. -/
def frontBlockNode (c : Config) (p lane : Nat) : BlockNode :=
  let inName := dataName .input p lane
  if usesSharedDelay c p then
    ⟨inName ++ "_delay", "xbsIndex_r4/Delay",
      [("latency", alignmentDelayLatency c)]⟩
  else
    ⟨inName ++ "_coeffs", "casper_library_pfbs/pfb_coeff_gen",
      [("nput", toString lane), ("CoeffDistMem", c.raw.coeffDistMem)]⟩

theorem shared_delay_block_exact (c : Config) (h : c.sharing = true) (lane : Nat) :
    frontBlockNode c 1 lane =
      ⟨dataName .input 1 lane ++ "_delay", "xbsIndex_r4/Delay",
        [("latency", toString (c.bram + 1 + c.fan))]⟩ := by
  simp [frontBlockNode, usesSharedDelay, alignmentDelayLatency, h]

/-- Exact singleton (`T = 1`) lane block nodes (`pfb_fir_real_init.m:250-275`, `CASPER-220`). -/
def singletonLaneBlockNodes (c : Config) (p lane : Nat) : List BlockNode :=
  let inName := dataName .input p lane
  let flags := multiplierFlags ((multiplierHints c).getD 0 .hdl)
  [⟨inName ++ "_coeff", "xbsIndex_r4/Reinterpret",
      [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
       ("force_bin_pt", "on"), ("bin_pt", toString (c.raw.coeffBitWidth - 1))]⟩,
   ⟨inName ++ "_data", "xbsIndex_r4/Reinterpret",
      [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
       ("force_bin_pt", "on"), ("bin_pt", toString (c.raw.bitWidthIn - 1))]⟩,
   ⟨inName ++ "_product", "xbsIndex_r4/Mult",
      [("precision", "Full"), ("latency", toString c.mult), ("en", "off"),
       ("use_behavioral_HDL", onOff flags.1), ("use_embedded", onOff flags.2)]⟩]

def singletonSyncBlockNode (c : Config) : BlockNode :=
  ⟨"singleton_sync", "xbsIndex_r4/Delay", [("latency", toString c.mult)]⟩

def delay1BlockNode (c : Config) : BlockNode :=
  ⟨"delay1", "xbsIndex_r4/Delay", [("latency", toString c.conv)]⟩

/-- Exact `convert_{p}_{n}` block node (`pfb_fir_real_init.m:348-352`,
`CASPER-065` & `CASPER-409`): single `'latency'` parameter `toString c.conv`
(no duplicate `add_latency`) and growth-aware `quantizationName c.quantization`. -/
def convertBlockNode (c : Config) (p lane : Nat) : BlockNode :=
  ⟨"convert_" ++ toString (p + 1) ++ "_" ++ toString (lane + 1), "xbsIndex_r4/Convert",
    [("arith_type", "Signed  (2's comp)"),
     ("n_bits", toString c.outputBits),
     ("bin_pt", toString (c.outputBits - 1)),
     ("quantization", quantizationName c.quantization),
     ("overflow", "Saturate"),
     ("latency", toString c.conv),
     ("pipeline", "on")]⟩

theorem convert_block_saturate (c : Config) (p lane : Nat) :
    ("overflow", "Saturate") ∈ (convertBlockNode c p lane).params := by
  simp [convertBlockNode]

theorem convert_block_single_latency (c : Config) (p lane : Nat) :
    ((convertBlockNode c p lane).params.filter (fun kv => kv.1 == "latency")) =
      [("latency", toString c.conv)] := by
  simp [convertBlockNode]

theorem singleton_block_inventory_exact (c : Config) (p lane : Nat) :
    (singletonLaneBlockNodes c p lane).map Casper.PfbFir.Source.BlockNode.name =
      [dataName .input p lane ++ "_coeff",
       dataName .input p lane ++ "_data",
       dataName .input p lane ++ "_product"] ∧
    singletonSyncBlockNode c =
      ⟨"singleton_sync", "xbsIndex_r4/Delay", [("latency", toString c.mult)]⟩ ∧
    delay1BlockNode c =
      ⟨"delay1", "xbsIndex_r4/Delay", [("latency", toString c.conv)]⟩ := by
  simp [singletonLaneBlockNodes, singletonSyncBlockNode, delay1BlockNode]

/-- Exact `first_tap_real` dimensions passed to `reuse_block` (`pfb_fir_real_init.m:126-127, 276-290`,
`CASPER-108`): omits `n_pol_blocks` only when reusing a legacy single-pol mask (`n_pol_blocks == 1`),
and passes all three dimensions otherwise. -/
def firstTapReuseDims (c : Config) (legacySinglePolReuse : Bool) : List (String × String) :=
  let base := [("PFBSize", toString c.raw.pfbSize), ("n_inputs", toString c.raw.nInputs)]
  if legacySinglePolReuse && c.raw.nPolBlocks == 1 then base
  else base ++ [("n_pol_blocks", toString c.raw.nPolBlocks)]

/-- Exact `pfb_coeff_gen` child network (`pfb_coeff_gen_init.m:77-170`,
`CASPER-220`, `CASPER-353`): omits `Concat` when `T = 1`, sets `Counter`
`explicit_period` from `xilinx_counter_explicit_period()` with `period = "1"`. -/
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

structure NumericOverrides where
  signed : Bool
  adderBits : Nat
  adderBP : Int
  adderTruncate : Bool
  adderWrap : Bool
  scale : Int
  outputBits : Nat
  outputBP : Int
  quantization : Quantization
  outputWrap : Bool
  convertLatencyAssignments : List Int
  convertLatency : Nat
  syncLatency : Nat
  deriving DecidableEq, Repr

/-- Fixed parent overrides (`pfb_fir_real_init.m:174-187, 329-352`,
`CASPER-065` & `CASPER-409`): growth-aware `c.quantization` and single
`convertLatencyAssignments = [c.raw.convLatency]` (duplicate `add_latency` removed). -/
def numericOverrides (c : Config) : NumericOverrides :=
  ⟨true, c.adderBits, c.productBP, true, true, -(c.growth : Int),
   c.outputBits, c.outputBP, c.quantization, false,
   [c.raw.convLatency], c.conv, c.conv⟩

theorem parent_numeric_overrides (c : Config) :
    (numericOverrides c).adderBits = c.adderBits ∧
    (numericOverrides c).adderBP = c.raw.bitWidthIn + c.raw.coeffBitWidth - 2 ∧
    (numericOverrides c).adderWrap = true ∧
    (numericOverrides c).scale = -(c.growth : Int) ∧
    (numericOverrides c).outputBits = c.outputBits ∧
    (numericOverrides c).outputBP = (c.outputBits : Int) - 1 ∧
    (numericOverrides c).outputWrap = false ∧
    (numericOverrides c).quantization = c.quantization ∧
    (numericOverrides c).convertLatencyAssignments = [c.raw.convLatency] ∧
    (numericOverrides c).convertLatency = c.conv ∧
    (numericOverrides c).syncLatency = c.conv := by
  simp [numericOverrides, Config.productBP, rawProductBP, Config.outputBP]

/-- Positive `CASPER-409` contract: `pfb_fir_real_init.m` assigns `'latency'`
to `Convert` exactly once, using `conv_latency` alone. -/
theorem single_convert_latency_assignment (c : Config) :
    (numericOverrides c).convertLatencyAssignments = [c.raw.convLatency] ∧
    (numericOverrides c).convertLatencyAssignments.length = 1 := ⟨rfl, rfl⟩

theorem last_convert_assignment (c : Config) :
    (numericOverrides c).convertLatencyAssignments.getLast? = some c.raw.convLatency := rfl

theorem parent_forces_truncation (c : Config) (h : c.outputShift ≤ 0) :
    (numericOverrides c).quantization = .truncate :=
  c.forced_truncation h

theorem parent_preserves_selected_rounding (c : Config) (h : 0 < c.outputShift) :
    parseQuantization c.raw.quantization = some (numericOverrides c).quantization :=
  c.selected_rounding h

theorem automatic_parent_width (c : Config) (h : c.raw.bitWidthOut = 0) :
    (numericOverrides c).outputBits = (numericOverrides c).adderBits := by
  exact c.automatic_output_width h

theorem real_public_controls :
    syncPort = 1 ∧
    sourceInitializer = "casper_library/pfb_fir_real_init.m" ∧
    catalogEntry = "casper_library_pfbs/pfb_fir_real" := ⟨rfl, rfl, rfl⟩

theorem default_source_graph :
    publicPortCount defaultConfig = 3 ∧
    coefficientGeneratorCount defaultConfig = 2 ∧
    alignmentDelayCount defaultConfig = 0 ∧
    (graphNodes defaultConfig).length = 19 ∧
    (graphWires defaultConfig).length = 30 := by decide

end Casper.PfbFirReal.Source

namespace Casper.PfbFirReal.Mask

/-! Exact MATLAB value, equality, scalar-cell vs cell-element `strcmp`, `get_var`,
`same_state`/`save_state`/`invalidate_state`, `reuse_block`, `window.py` (`CASPER-187`/
`CASPER-192`), `xilinx_counter_explicit_period` (`CASPER-353`), `validate_delay_bram`
(`CASPER-336`), `adder_tree_init`, `eval_param`, `n_pol_blocks` recovery and legacy
`first_tap_real` upgrade (`CASPER-108`), and exact `pfb_fir_real_init` callback order. -/

abbrev Class := Casper.PfbFir.Mask.Class
abbrev className := Casper.PfbFir.Mask.className
abbrev isNumericClass := Casper.PfbFir.Mask.isNumericClass
abbrev isNumericOrLogicalClass := Casper.PfbFir.Mask.isNumericOrLogicalClass
abbrev Part := Casper.PfbFir.Mask.Part
abbrev Number := Casper.PfbFir.Mask.Number
abbrev Value := Casper.PfbFir.Mask.Value
abbrev units := Casper.PfbFir.Mask.units
abbrev integer := Casper.PfbFir.Mask.integer
abbrev scalar := Casper.PfbFir.Mask.scalar
abbrev num := Casper.PfbFir.Mask.num
abbrev flag := Casper.PfbFir.Mask.flag
abbrev text := Casper.PfbFir.Mask.text
abbrev row := Casper.PfbFir.Mask.row
abbrev emptyDefaults := Casper.PfbFir.Mask.emptyDefaults
abbrev missing := Casper.PfbFir.Mask.missing
abbrev Token := Casper.PfbFir.Mask.Token
abbrev tokens := Casper.PfbFir.Mask.tokens
abbrev isequaln := Casper.PfbFir.Mask.isequaln
abbrev isequal := Casper.PfbFir.Mask.isequal
abbrev sameValues := Casper.PfbFir.Mask.sameValues
abbrev asCharUnits := Casper.PfbFir.Mask.asCharUnits
abbrev asScalarStrcmpUnits := Casper.PfbFir.Mask.asScalarStrcmpUnits
abbrev matlabStrcmp := Casper.PfbFir.Mask.matlabStrcmp
abbrev cellElemStrcmp := Casper.PfbFir.Mask.cellElemStrcmp
abbrev scanDirect := Casper.PfbFir.Mask.scanDirect
abbrev scanDefaults := Casper.PfbFir.Mask.scanDefaults
abbrev getVarRaw := Casper.PfbFir.Mask.getVarRaw
abbrev Cache := Casper.PfbFir.Mask.Cache
abbrev sameState := Casper.PfbFir.Mask.sameState
abbrev saveState := Casper.PfbFir.Mask.saveState
abbrev invalidateState := Casper.PfbFir.Mask.invalidateState
abbrev asciiEqIgnoreCase := Casper.PfbFir.Mask.asciiEqIgnoreCase
abbrev BlockState := Casper.PfbFir.Mask.BlockState
abbrev applyParamUpdates := Casper.PfbFir.Mask.applyParamUpdates
abbrev lookupParam := Casper.PfbFir.Mask.lookupParam
abbrev ReuseOutcome := Casper.PfbFir.Mask.ReuseOutcome
abbrev reuseBlock := Casper.PfbFir.Mask.reuseBlock
abbrev canonicalWindowName := Casper.PfbFir.Mask.canonicalWindowName
abbrev pythonStockWindows := Casper.PfbFir.Mask.pythonStockWindows
abbrev PythonWindowResult := Casper.PfbFir.Mask.PythonWindowResult
abbrev pythonWindowDispatch := Casper.PfbFir.Mask.pythonWindowDispatch
abbrev xilinxCounterExplicitPeriod := Casper.PfbFir.Mask.xilinxCounterExplicitPeriod
abbrev delayBramAddressCount := Casper.PfbFir.Mask.delayBramAddressCount
abbrev BramValidationError := Casper.PfbFir.Mask.BramValidationError
abbrev BramValidationResult := Casper.PfbFir.Mask.BramValidationResult
abbrev validateDelayBram := Casper.PfbFir.Mask.validateDelayBram
abbrev BramInitResult := Casper.PfbFir.Mask.BramInitResult
abbrev delayBramInit := Casper.PfbFir.Mask.delayBramInit
abbrev AdderTreeInitResult := Casper.PfbFir.Mask.AdderTreeInitResult
abbrev adderTreeInit := Casper.PfbFir.Mask.adderTreeInit
abbrev isCustomWindow := Casper.PfbFir.Mask.isCustomWindow

/-- Re-exported exact MATLAB helper & upstream fix theorems in `Casper.PfbFirReal.Mask`. -/
theorem all_twelve_classes :
    [Casper.PfbFir.Mask.Class.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32,
     .int64, .uint64, .logical, .char].map className =
      ["double", "single", "int8", "uint8", "int16", "uint16", "int32", "uint32",
       "int64", "uint64", "logical", "char"] ∧
    ([Casper.PfbFir.Mask.Class.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32,
      .int64, .uint64, .logical].all isNumericOrLogicalClass) = true ∧
    isNumericOrLogicalClass .char = false :=
  Casper.PfbFir.Mask.all_twelve_classes

theorem infinities_distinct :
    let pos : Value := .array .double [1, 1] false [⟨.posInf, .finite 0⟩]
    let neg : Value := .array .double [1, 1] false [⟨.negInf, .finite 0⟩]
    isequal pos pos = true ∧ isequal neg neg = true ∧
    isequal pos neg = false ∧ isequaln pos neg = false :=
  Casper.PfbFir.Mask.infinities_distinct

theorem imaginary_nan_rules :
    let imNan : Value := .array .double [1, 1] true [⟨.finite 1, .nan⟩]
    let realOne : Value := num 1
    isequal imNan imNan = false ∧ isequaln imNan imNan = true ∧
    isequaln imNan realOne = false ∧ sameValues imNan imNan = true :=
  Casper.PfbFir.Mask.imaginary_nan_rules

theorem empty_shapes_distinct :
    isequal (.array .double [0, 0] false []) (.array .double [0, 2] false []) = false ∧
    isequal (.array .double [0, 2] false []) (.array .double [2, 0] false []) = false ∧
    isequaln (.array .double [0, 0] false []) (.array .uint8 [0, 0] false []) = true ∧
    sameValues (.array .double [0, 0] false []) (.array .uint8 [0, 0] false []) = false ∧
    sameValues (.cell [0, 2] []) (.cell [2, 0] []) = false :=
  Casper.PfbFir.Mask.empty_shapes_distinct

theorem utf16_and_strcmp_rules :
    isequal (text "𝄞") (.array .uint16 [1, 2] false [integer 55348, integer 56606]) = true ∧
    isequal (text "A") (scalar .uint8 65) = true ∧
    matlabStrcmp (text "A") (scalar .uint8 65) = false ∧
    matlabStrcmp (text "on") (.cell [1, 1] [text "on"]) = true ∧
    matlabStrcmp (.cell [1, 1] [text "on"]) (text "on") = true ∧
    matlabStrcmp (.cell [1, 1] [text "on"]) (.cell [1, 1] [text "on"]) = true ∧
    matlabStrcmp (text "on") (.cell [1, 2] [text "on", text "on"]) = false ∧
    matlabStrcmp (text "on") (.cell [1, 1] [num 1]) = false :=
  Casper.PfbFir.Mask.utf16_and_strcmp_rules

theorem get_var_odd_index_first_key :
    isequal (getVarRaw "k" [text "x", text "k", text "defaults", row [text "k", num 0],
      text "k", num 7, text "k", num 9]) (num 7) = true ∧
    isequal (getVarRaw "k" [text "x", text "defaults",
      text "defaults", row [text "k", num 4]]) (num 4) = true ∧
    isequal (getVarRaw "k" [text "defaults",
      row [text "defaults", row [text "defaults", row [text "k", num 42]]]]) (num 42) = true ∧
    isequaln (getVarRaw "absent" [text "defaults", emptyDefaults]) missing = true :=
  Casper.PfbFir.Mask.get_var_odd_index_first_key

theorem get_var_nested_cell_key_not_unwrapped :
    isequaln (getVarRaw "k" [.cell [1, 1] [text "k"], num 5]) missing = true ∧
    isequaln (getVarRaw "k" [.cell [1, 1] [text "defaults"], row [text "k", num 8]]) missing = true ∧
    isequaln (getVarRaw "k" [text "defaults", row [.cell [1, 1] [text "k"], num 8]]) missing = true ∧
    matlabStrcmp (text "on") (.cell [1, 1] [text "on"]) = true :=
  Casper.PfbFir.Mask.get_var_nested_cell_key_not_unwrapped

theorem scanDefaults_recursive (name : String) (k : Value) (sh : List Nat)
    (xs rest : List Value) (h : cellElemStrcmp "defaults" k = true) :
    scanDefaults name (k :: .cell sh xs :: rest) = some (getVarRaw name xs) :=
  Casper.PfbFir.Mask.scanDefaults_recursive name k sh xs rest h

theorem same_state_v3_contract (cache : Cache) (h : Nat) (key : Value) :
    sameState cache h key = true ↔
      (∃ v, cache.version = some v ∧ isequal v (num 3) = true) ∧
      cache.state = some h ∧
      ∃ v, cache.snapshot = some v ∧ tokens true v = tokens true key :=
  Casper.PfbFir.Mask.same_state_v3_contract cache h key

theorem invalidate_state_blocks_stale_hit (cache : Cache) (h : Nat) (key : Value) :
    sameState (invalidateState cache) h key = false ∧
    (invalidateState cache).parameters = cache.parameters :=
  Casper.PfbFir.Mask.invalidate_state_blocks_stale_hit cache h key

theorem save_state_roundtrip (h : Nat) (key : Value) (p : List (String × Value)) :
    sameState (saveState false h key p) h key = true ∧
    sameState (saveState true h key p) h key = false :=
  Casper.PfbFir.Mask.save_state_roundtrip h key p

theorem reuse_preserves_omitted_params (blk name refBlk : String) (b : BlockState)
    (forced : Bool) (updates : List (String × String)) (key : String)
    (hp : b.parent = blk) (hn : b.name = name) (hs : b.source = refBlk)
    (habsent : ∀ kv ∈ updates, kv.1 ≠ key) :
    reuseBlock blk name refBlk [b] forced updates =
      .reused b.handle (applyParamUpdates b.params updates) ∧
    lookupParam (applyParamUpdates b.params updates) key = lookupParam b.params key :=
  Casper.PfbFir.Mask.reuse_preserves_omitted_params blk name refBlk b forced updates key hp hn hs habsent

theorem reuse_case_insensitive_source :
    reuseBlock "m/pfb" "pol2_in1_delay" "xbsIndex_r4/Delay"
      [{ parent := "m/pfb", name := "pol2_in1_delay", handle := 7,
         source := "XBSINDEX_R4/DELAY", params := [("latency", "4")] }] false [] =
      .reused 7 [("latency", "4")] :=
  Casper.PfbFir.Mask.reuse_case_insensitive_source

theorem all_advertised_stock_windows_supported :
    canonicalWindowName "bohamwin" = "bohmanwin" ∧
    (∀ w ∈ Casper.PfbFir.Source.firstTapWindowOptions,
      w ∈ pythonStockWindows ∧ canonicalWindowName w ∈ pythonStockWindows) ∧
    Casper.PfbFir.Source.pfbFirWindowOptions = Casper.PfbFir.Source.firstTapWindowOptions ++ ["userwindow"] ∧
    pythonWindowDispatch "bohamwin" 0 false = .empty ∧
    pythonWindowDispatch "bohamwin" 1 false = .singletonOne ∧
    pythonWindowDispatch "bohmanwin" 64 false = .stock "bohmanwin" 64 ∧
    pythonWindowDispatch "userwindow" 64 true = .customCallable "userwindow" 64 ∧
    pythonWindowDispatch "unknown_win" 64 false = .errorNotFound "unknown_win" :=
  Casper.PfbFir.Mask.all_advertised_stock_windows_supported

theorem counter_explicit_period_dispatch :
    xilinxCounterExplicitPeriod ["Explicit", "Inherited"] "Explicit" = "Explicit" ∧
    xilinxCounterExplicitPeriod [] "on" = "on" ∧
    xilinxCounterExplicitPeriod [] "off" = "on" ∧
    xilinxCounterExplicitPeriod [] "Explicit" = "Explicit" :=
  Casper.PfbFir.Mask.counter_explicit_period_dispatch

theorem delay_bram_address_count_zero_latency :
    delayBramAddressCount 4 0 = 0 ∧
    delayBramAddressCount 4 (-1) = 0 ∧
    delayBramAddressCount 4 3 = 0 ∧
    delayBramAddressCount 4 2 = 2 ∧
    delayBramAddressCount 4 1 = 3 :=
  Casper.PfbFir.Mask.delay_bram_address_count_zero_latency

theorem delay_bram_validation_before_cache (depthValid : Bool) (depth : Int)
    (latValid : Bool) (latency : Int) (e : BramValidationError)
    (h : validateDelayBram depthValid depth latValid latency = .error e)
    (cacheMatches : Bool) :
    delayBramInit depthValid depth latValid latency cacheMatches = .validationError e :=
  Casper.PfbFir.Mask.delay_bram_validation_before_cache depthValid depth latValid latency e h cacheMatches

theorem delay_bram_zero_skips_latency (latency : Int) (latValid : Bool) :
    validateDelayBram true 0 latValid latency = .ok 0 latency :=
  Casper.PfbFir.Mask.delay_bram_zero_skips_latency latency latValid

theorem delay_bram_rejects_zero_latency_and_small_depth :
    validateDelayBram true 4 true 0 = .error .invalidBramLatency ∧
    validateDelayBram true 4 true 3 = .error (.delayTooSmall 4 3) ∧
    validateDelayBram true (Casper.PfbFir.Mask.flintmax + 1) true 1 = .error .invalidDelayLen ∧
    validateDelayBram true 4 true 1 = .ok 4 1 :=
  Casper.PfbFir.Mask.delay_bram_rejects_zero_latency_and_small_depth

theorem adder_tree_validation_before_cache (nValid : Bool) (nInputs : Int)
    (latValid : Bool) (latency : Int) (cacheMatches : Bool)
    (hbad : nInputs ≤ 0 ∨ Casper.PfbFir.Mask.flintmax < nInputs) :
    adderTreeInit nValid nInputs latValid latency cacheMatches = .invalidNInputs :=
  Casper.PfbFir.Mask.adder_tree_validation_before_cache nValid nInputs latValid latency cacheMatches hbad

/-! ### `CASPER-108`: `eval_param`, `n_pol_blocks` recovery, validation, and legacy `first_tap_real` -/

/-- Exact `xps_library/eval_param.m`: returns `param_str` untouched when empty,
not marked evaluated (`@idx` in `MaskVariables`), or not an `'edit'` style;
otherwise resolves via `slResolve` or errors when unresolved. -/
inductive EvalParamOutcome where
  | ok (val : Value)
  | unresolvedError
  deriving Repr

def evalParam (paramStr : String) (isEvaluated : Bool) (style : String)
    (resolved : Option Value) : EvalParamOutcome :=
  if paramStr.isEmpty || !isEvaluated || style != "edit" then
    .ok (text paramStr)
  else
    match resolved with
    | some v => .ok v
    | none => .unresolvedError

theorem eval_param_rules :
    (match evalParam "" true "edit" none with | .ok v => isequal v (text "") | _ => false) = true ∧
    (match evalParam "hamming" false "edit" none with | .ok v => isequal v (text "hamming") | _ => false) = true ∧
    (match evalParam "hamming" true "popup" none with | .ok v => isequal v (text "hamming") | _ => false) = true ∧
    (match evalParam "4" true "edit" (some (num 4)) with | .ok v => isequal v (num 4) | _ => false) = true ∧
    (match evalParam "missing_var" true "edit" none with | .unresolvedError => true | _ => false) = true := by
  have h1 : ("".isEmpty || !true || "edit" != "edit") = true := by decide
  have h2 : ("hamming".isEmpty || !false || "edit" != "edit") = true := by decide
  have h3 : ("hamming".isEmpty || !true || "popup" != "edit") = true := by decide
  have h4 : ("4".isEmpty || !true || "edit" != "edit") = false := by decide
  have h5 : ("missing_var".isEmpty || !true || "edit" != "edit") = false := by decide
  simp only [evalParam, h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte]
  simp only [Casper.PfbFir.Mask.isequal, Casper.PfbFir.Mask.isequaln,
    Casper.PfbFir.Mask.text, Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar,
    Casper.PfbFir.Mask.integer, Casper.PfbFir.Mask.tokens]
  decide

/-- Exact `validateattributes(x, {'numeric'}, {'scalar', 'real', 'finite', 'integer', 'positive'})`
used by `pfb_fir_real_init.m:83-84` and `first_tap_real_init.m:45-46` (`CASPER-108`).
Rejects `logical`, `char`, non-scalar shapes, complex storage, `NaN`/`±Inf`,
non-integers, and values `≤ 0`. -/
def isValidPositiveNumericInt : Value → Bool
  | .array cls [1, 1] false [⟨.finite q, .finite 0⟩] =>
    isNumericClass cls && decide (q.den = 1 ∧ 0 < q.num)
  | _ => false

/-- Check whether key `name` appears at an odd (0-based even) index of `varargin`,
matching `any(strcmp(varargin(1:2:end), name))` (char-only element comparison
via `cellElemStrcmp`; nested `1×1` cells are NEVER unwrapped). -/
def hasExplicitKey (name : String) : List Value → Bool
  | [] => false
  | [k] => cellElemStrcmp name k
  | k :: _ :: rest => cellElemStrcmp name k || hasExplicitKey name rest

/-- Exact `pfb_fir_real_init.m:68-84` (`CASPER-108`) recovery:
1. If `'n_pol_blocks'` is absent from `varargin(1:2:end)` AND `DialogParameters`
   has field `'n_pol_blocks'`:
   - Lookup first matching entry in `MaskWSVariables`.
   - If absent, call `eval_param(blk, 'n_pol_blocks')`.
   - Append `{'n_pol_blocks', recovered}` to `varargin`.
2. Resolve `n_pol_blocks = get_var('n_pol_blocks', 'defaults', defaults, varargin{:})`
   and validate via `isValidPositiveNumericInt` BEFORE `same_state`. -/
inductive NPolRecoveryResult where
  | ok (effectiveArgs : List Value) (nPolValue : Value)
  | evalParamError
  | invalidNPolBlocks (badValue : Value)
  deriving Repr

def recoverNPolBlocks (varargin : List Value) (defaults : List Value)
    (hasDialogParam : Bool) (maskWS : List (String × Value))
    (evalFallback : EvalParamOutcome) : NPolRecoveryResult :=
  let withRecovery : Option (List Value) :=
    if !hasExplicitKey "n_pol_blocks" varargin && hasDialogParam then
      match maskWS.find? (fun e => e.1 == "n_pol_blocks") with
      | some (_, v) => some (varargin ++ [text "n_pol_blocks", v])
      | none =>
        match evalFallback with
        | .ok v => some (varargin ++ [text "n_pol_blocks", v])
        | .unresolvedError => none
    else
      some varargin
  match withRecovery with
  | none => .evalParamError
  | some eff =>
    let val := getVarRaw "n_pol_blocks" ([text "defaults", row defaults] ++ eff)
    if isValidPositiveNumericInt val then .ok eff val
    else .invalidNPolBlocks val

theorem recover_n_pol_blocks_from_mask_ws :
    (match recoverNPolBlocks [text "PFBSize", num 5] [text "n_pol_blocks", num 1]
        true [("n_pol_blocks", num 4)] .unresolvedError with
      | .ok eff v =>
        isequal v (num 4) &&
        isequal (getVarRaw "n_pol_blocks" eff) (num 4)
      | _ => false) = true := by
  have hd : cellElemStrcmp "n_pol_blocks" (text "defaults") = false := by decide
  have h1 : cellElemStrcmp "n_pol_blocks" (text "PFBSize") = false := by decide
  have h2 : cellElemStrcmp "n_pol_blocks" (text "n_pol_blocks") = true := by decide
  have heq : ("n_pol_blocks" == "n_pol_blocks") = true := rfl
  have hv : isValidPositiveNumericInt (num 4) = true := by
    simp only [isValidPositiveNumericInt, Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar,
      Casper.PfbFir.Mask.integer]
    decide
  simp only [recoverNPolBlocks, hasExplicitKey, hd, h1, List.find?, heq,
    Bool.false_or, Bool.not_false, Bool.and_self, ↓reduceIte,
    List.cons_append, List.nil_append,
    Casper.PfbFir.Mask.getVarRaw, Casper.PfbFir.Mask.scanDirect, h2,
    Bool.false_eq_true, Option.getD_some, hv]
  simp only [Casper.PfbFir.Mask.isequal, Casper.PfbFir.Mask.isequaln,
    Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar, Casper.PfbFir.Mask.integer,
    Casper.PfbFir.Mask.tokens]
  decide

theorem recover_n_pol_blocks_eval_param_fallback :
    (match recoverNPolBlocks [text "PFBSize", num 5] [text "n_pol_blocks", num 1]
        true [] (evalParam "8" true "edit" (some (num 8))) with
      | .ok eff v =>
        isequal v (num 8) &&
        isequal (getVarRaw "n_pol_blocks" eff) (num 8)
      | _ => false) = true ∧
    (match recoverNPolBlocks [text "PFBSize", num 5] [text "n_pol_blocks", num 1]
        true [] (evalParam "bad_sym" true "edit" none) with
      | .evalParamError => true
      | _ => false) = true := by
  have hd : cellElemStrcmp "n_pol_blocks" (text "defaults") = false := by decide
  have h1 : cellElemStrcmp "n_pol_blocks" (text "PFBSize") = false := by decide
  have h2 : cellElemStrcmp "n_pol_blocks" (text "n_pol_blocks") = true := by decide
  have he1 : ("8".isEmpty || !true || "edit" != "edit") = false := by decide
  have he2 : ("bad_sym".isEmpty || !true || "edit" != "edit") = false := by decide
  have hv : isValidPositiveNumericInt (num 8) = true := by
    simp only [isValidPositiveNumericInt, Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar,
      Casper.PfbFir.Mask.integer]
    decide
  simp only [recoverNPolBlocks, hasExplicitKey, evalParam, hd, h1, he1, he2, List.find?,
    Bool.false_or, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
    List.cons_append, List.nil_append,
    Casper.PfbFir.Mask.getVarRaw, Casper.PfbFir.Mask.scanDirect, h2,
    Option.getD_some, hv]
  simp only [Casper.PfbFir.Mask.isequal, Casper.PfbFir.Mask.isequaln,
    Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar, Casper.PfbFir.Mask.integer,
    Casper.PfbFir.Mask.tokens]
  decide

theorem explicit_n_pol_blocks_precedence :
    (match recoverNPolBlocks [text "n_pol_blocks", num 3] [text "n_pol_blocks", num 1]
        true [("n_pol_blocks", num 9)] .unresolvedError with
      | .ok _ v => isequal v (num 3)
      | _ => false) = true := by
  have hd : cellElemStrcmp "n_pol_blocks" (text "defaults") = false := by decide
  have h2 : cellElemStrcmp "n_pol_blocks" (text "n_pol_blocks") = true := by decide
  have hv : isValidPositiveNumericInt (num 3) = true := by
    simp only [isValidPositiveNumericInt, Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar,
      Casper.PfbFir.Mask.integer]
    decide
  simp only [recoverNPolBlocks, hasExplicitKey, hd, h2, Bool.true_or, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
    Casper.PfbFir.Mask.getVarRaw, Casper.PfbFir.Mask.scanDirect, Option.getD_some, hv]
  simp only [Casper.PfbFir.Mask.isequal, Casper.PfbFir.Mask.isequaln,
    Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar, Casper.PfbFir.Mask.integer,
    Casper.PfbFir.Mask.tokens]
  decide

/-- Exact `pfb_fir_real_init.m:82` argument-order semantics (`get_var('n_pol_blocks', 'defaults', defaults, varargin{:})`):
1. Local `defaults` takes precedence over a caller-supplied `'defaults'` pair in `varargin`
   (via `find(strcmp('defaults', names), 1)`).
2. Local `defaults` survives odd-length `varargin` without shifting `'defaults'` into an even value slot.
3. An explicit `'n_pol_blocks'` in `varargin` still overrides local `defaults`. -/
theorem recover_n_pol_blocks_defaults_precedence_and_odd_varargin :
    (match recoverNPolBlocks [text "defaults", row [text "n_pol_blocks", num 7]]
        [text "n_pol_blocks", num 1] false [] .unresolvedError with
      | .ok _ v => isequal v (num 1)
      | _ => false) = true ∧
    (match recoverNPolBlocks [text "dangling_key"]
        [text "n_pol_blocks", num 1] false [] .unresolvedError with
      | .ok _ v => isequal v (num 1)
      | _ => false) = true ∧
    (match recoverNPolBlocks [text "n_pol_blocks", num 3]
        [text "n_pol_blocks", num 1] false [] .unresolvedError with
      | .ok _ v => isequal v (num 3)
      | _ => false) = true := by
  have hd : cellElemStrcmp "n_pol_blocks" (text "defaults") = false := by decide
  have hdd : cellElemStrcmp "defaults" (text "defaults") = true := by decide
  have hdk : cellElemStrcmp "n_pol_blocks" (text "dangling_key") = false := by decide
  have h2 : cellElemStrcmp "n_pol_blocks" (text "n_pol_blocks") = true := by decide
  have hv1 : isValidPositiveNumericInt (num 1) = true := by
    simp only [isValidPositiveNumericInt, Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar,
      Casper.PfbFir.Mask.integer]
    decide
  have hv3 : isValidPositiveNumericInt (num 3) = true := by
    simp only [isValidPositiveNumericInt, Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar,
      Casper.PfbFir.Mask.integer]
    decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [recoverNPolBlocks, hasExplicitKey, hd, hdd, h2,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append,
      Casper.PfbFir.Mask.getVarRaw, Casper.PfbFir.Mask.scanDirect,
      Casper.PfbFir.Mask.scanDefaults, Casper.PfbFir.Mask.row,
      Option.getD_none, Option.getD_some, hv1]
    simp only [Casper.PfbFir.Mask.isequal, Casper.PfbFir.Mask.isequaln,
      Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar, Casper.PfbFir.Mask.integer,
      Casper.PfbFir.Mask.tokens]
    decide
  · simp only [recoverNPolBlocks, hasExplicitKey, hd, hdd, hdk, h2,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append,
      Casper.PfbFir.Mask.getVarRaw, Casper.PfbFir.Mask.scanDirect,
      Casper.PfbFir.Mask.scanDefaults, Casper.PfbFir.Mask.row,
      Option.getD_none, Option.getD_some, hv1]
    simp only [Casper.PfbFir.Mask.isequal, Casper.PfbFir.Mask.isequaln,
      Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar, Casper.PfbFir.Mask.integer,
      Casper.PfbFir.Mask.tokens]
    decide
  · simp only [recoverNPolBlocks, hasExplicitKey, hd, h2,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append,
      Casper.PfbFir.Mask.getVarRaw, Casper.PfbFir.Mask.scanDirect,
      Option.getD_some, hv3]
    simp only [Casper.PfbFir.Mask.isequal, Casper.PfbFir.Mask.isequaln,
      Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar, Casper.PfbFir.Mask.integer,
      Casper.PfbFir.Mask.tokens]
    decide

/-- True MATLAB `strcmp(varargin(1:2:end), 'n_pol_blocks')` semantics: a nested
`1×1` scalar-cell key `{ {'n_pol_blocks'}, 9 }` does NOT match `'n_pol_blocks'`,
so recovery still pulls the mask workspace value. -/
theorem nested_cell_n_pol_blocks_key_triggers_recovery :
    (match recoverNPolBlocks [.cell [1, 1] [text "n_pol_blocks"], num 9] [text "n_pol_blocks", num 1]
        true [("n_pol_blocks", num 4)] .unresolvedError with
      | .ok _ v => isequal v (num 4)
      | _ => false) = true := by
  have hd : cellElemStrcmp "n_pol_blocks" (text "defaults") = false := by decide
  have hc : cellElemStrcmp "n_pol_blocks" (.cell [1, 1] [text "n_pol_blocks"]) = false := by decide
  have h2 : cellElemStrcmp "n_pol_blocks" (text "n_pol_blocks") = true := by decide
  have heq : ("n_pol_blocks" == "n_pol_blocks") = true := rfl
  have hv : isValidPositiveNumericInt (num 4) = true := by
    simp only [isValidPositiveNumericInt, Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar,
      Casper.PfbFir.Mask.integer]
    decide
  simp only [recoverNPolBlocks, hasExplicitKey, hd, hc, Bool.false_or, Bool.not_false,
    Bool.and_self, ↓reduceIte, List.find?, heq, List.cons_append, List.nil_append,
    Casper.PfbFir.Mask.getVarRaw, Casper.PfbFir.Mask.scanDirect, h2,
    Bool.false_eq_true, Option.getD_some, hv]
  simp only [Casper.PfbFir.Mask.isequal, Casper.PfbFir.Mask.isequaln,
    Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar, Casper.PfbFir.Mask.integer,
    Casper.PfbFir.Mask.tokens]
  decide

/-- `validateattributes(..., {'numeric'}, {'scalar', 'real', 'finite', 'integer', 'positive'})`
rejects `logical true`, `0`, `-1`, non-integer `3/2`, `NaN`, complex `2+0i`, and `[1 2]`. -/
theorem invalid_n_pol_blocks_rejected :
    isValidPositiveNumericInt (flag true) = false ∧
    isValidPositiveNumericInt (num 0) = false ∧
    isValidPositiveNumericInt (num (-1)) = false ∧
    isValidPositiveNumericInt (.array .double [1, 1] false
      [⟨.finite { num := 3, den := 2, den_nz := by decide, reduced := by decide }, .finite 0⟩]) = false ∧
    isValidPositiveNumericInt missing = false ∧
    isValidPositiveNumericInt (.array .double [1, 1] true [integer 2]) = false ∧
    isValidPositiveNumericInt (.array .double [1, 2] false [integer 1, integer 2]) = false ∧
    isValidPositiveNumericInt (scalar .int32 4) = true := by
  simp only [isValidPositiveNumericInt,
    Casper.PfbFir.Mask.flag, Casper.PfbFir.Mask.num, Casper.PfbFir.Mask.scalar,
    Casper.PfbFir.Mask.missing, Casper.PfbFir.Mask.integer]
  decide

/-- Legacy `first_tap_real` saved-block upgrade policy (`pfb_fir_real_init.m:279-290`,
`CASPER-108`): if an existing `first_tap_real` child lacks `n_pol_blocks`, reuse
with `legacy_tap_dims` when `n_pol_blocks == 1` and delete/recreate when `> 1`. -/
inductive FirstTapUpgradeAction where
  | reuseLegacyDims
  | deleteAndRecreateFullDims
  | reuseOrCreateFullDims
  deriving DecidableEq, Repr

def firstTapRealUpgradeAction (existsChild hasNPolParam isFirstTapReal : Bool)
    (nPolBlocks : Int) : FirstTapUpgradeAction :=
  if existsChild && !hasNPolParam && isFirstTapReal then
    if nPolBlocks = 1 then .reuseLegacyDims else .deleteAndRecreateFullDims
  else .reuseOrCreateFullDims

theorem legacy_first_tap_real_upgrade_policy :
    firstTapRealUpgradeAction true false true 1 = .reuseLegacyDims ∧
    firstTapRealUpgradeAction true false true 2 = .deleteAndRecreateFullDims ∧
    firstTapRealUpgradeAction true true true 2 = .reuseOrCreateFullDims ∧
    firstTapRealUpgradeAction false false false 2 = .reuseOrCreateFullDims := by decide

/-! ### Exact `pfb_fir_real_init` callback order -/

inductive PfbFirRealCallbackOutcome where
  | maskTypeError (cache : Cache)
  | evalParamError (cache : Cache)
  | invalidNPolBlocks (cache : Cache)
  | cacheHit (cache : Cache)
  | emptyCleanup (cache : Cache)
  | multiplierError (stage : Nat) (cache : Cache)
  | childError (reason : String) (cache : Cache)
  | redrawn (taps : Int) (resolvedBitWidthOut : Int) (convQuant : Quantization) (cache : Cache)
  deriving Repr

/-- Exact `pfb_fir_real_init.m` callback order at `6989d899e`:
1. `check_mask_type(blk, 'pfb_fir_real')` FIRST (ahead of `same_state`!).
2. Recover `n_pol_blocks` (`MaskWSVariables` / `eval_param`) and validate
   `n_pol_blocks` (`validateattributes` positive scalar real finite numeric integer)
   BEFORE `same_state`.
3. Compute `custom_window = TotalTaps > 0 && strcmp(WindowType, 'userwindow')`.
4. Unless `custom_window`, check `same_state` -> early return on cache hit.
5. `TotalTaps == 0` -> `delete_lines`, `clean_blocks`, clear `AttributesFormatString`,
   `save_state`, return BEFORE `multiplier_specification`.
6. `multiplier_specification` -> throw `casper:InvalidMultiplierSpecification`
   before `delete_lines` if any normalized stage is outside `{0, 1, 2}`.
7. Compute `bit_growth`, resolve `BitWidthOut == 0`, compute `conv_quant`
   (`BitWidthOut - 1 >= adder_bin_pt_out + bit_growth`).
8. `delete_lines` -> `invalidate_state` clears `cache.state` BEFORE building
   children; any child error short-circuits immediately with `cache.state = none`
   and NEVER calls `save_state`.
9. On success, `save_state` writes version 3 snapshot. -/
def pfbFirRealCallback (r : RawConfig) (windowVal : Value) (growth : Nat)
    (nPolRecovery : NPolRecoveryResult)
    (cache : Cache) (hash : Nat) (key : Value) (savedParams : List (String × Value))
    (maskOK library : Bool) (childFailure : Option String) : PfbFirRealCallbackOutcome :=
  if !maskOK then
    .maskTypeError cache
  else
    match nPolRecovery with
    | .evalParamError => .evalParamError cache
    | .invalidNPolBlocks _ => .invalidNPolBlocks cache
    | .ok _ _ =>
      let custom := isCustomWindow r.taps windowVal
      if !custom && sameState cache hash key then
        .cacheHit cache
      else if r.taps = 0 then
        .emptyCleanup (saveState library hash key savedParams)
      else
        match selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec) with
        | .invalidStage stage => .multiplierError stage cache
        | .ok _ =>
          let prodBP := rawProductBP r
          let resolvedOut : Int := rawOutputBits r growth
          let q := (parseQuantization r.quantization).getD .truncate
          let convQ := Numeric.selectedQuantizationInt q prodBP growth resolvedOut.toNat
          let invalidated := invalidateState cache
          match childFailure with
          | some err => .childError err invalidated
          | none => .redrawn r.taps resolvedOut convQ (saveState library hash key savedParams)

theorem check_mask_type_before_cache (r : RawConfig) (w : Value) (g : Nat)
    (rec : NPolRecoveryResult) (cache : Cache) (h : Nat) (key : Value)
    (p : List (String × Value)) (library : Bool) (cf : Option String) :
    pfbFirRealCallback r w g rec cache h key p false library cf = .maskTypeError cache := by
  simp [pfbFirRealCallback]

theorem invalid_n_pol_blocks_rejected_before_cache (r : RawConfig) (w : Value) (g : Nat)
    (bad : Value) (cache : Cache) (h : Nat) (key : Value)
    (p : List (String × Value)) (library : Bool) (cf : Option String) :
    pfbFirRealCallback r w g (.invalidNPolBlocks bad) cache h key p true library cf =
      .invalidNPolBlocks cache := by
  simp [pfbFirRealCallback]

theorem custom_window_bypasses_cache (r : RawConfig) (ht : 0 < r.taps)
    (eff : List Value) (v : Value) (cache : Cache) (h : Nat) (key : Value)
    (p : List (String × Value)) (library : Bool) (cf : Option String) :
    pfbFirRealCallback r (text "userwindow") 0 (.ok eff v) cache h key p true library cf ≠
      .cacheHit cache := by
  have hcw : isCustomWindow r.taps (text "userwindow") = true := by
    simp [isCustomWindow, Casper.PfbFir.Mask.isCustomWindow, ht]
    decide
  unfold pfbFirRealCallback
  simp only [hcw, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem zero_taps_skips_multiplier_validation (r : RawConfig) (h0 : r.taps = 0)
    (w : Value) (g : Nat) (eff : List Value) (v : Value) (cache : Cache) (h : Nat) (key : Value)
    (p : List (String × Value)) (library : Bool) (cf : Option String)
    (hmiss : sameState cache h key = false) :
    pfbFirRealCallback r w g (.ok eff v) cache h key p true library cf =
      .emptyCleanup (saveState library h key p) := by
  have hcw : isCustomWindow 0 w = false := by simp [isCustomWindow, Casper.PfbFir.Mask.isCustomWindow]
  simp [pfbFirRealCallback, h0, hcw, hmiss]

theorem multiplier_error_before_invalidation (r : RawConfig)
    (w : Value) (g : Nat) (eff : List Value) (v : Value) (cache : Cache) (h : Nat) (key : Value)
    (p : List (String × Value)) (library : Bool) (cf : Option String) (stage : Nat)
    (hmiss : sameState cache h key = false) (hne : r.taps ≠ 0)
    (herr : selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec) = .invalidStage stage) :
    pfbFirRealCallback r w g (.ok eff v) cache h key p true library cf =
      .multiplierError stage cache := by
  have hnotHit : (!isCustomWindow r.taps w && sameState cache h key) = false := by
    simp [hmiss]
  simp [pfbFirRealCallback, hnotHit, hne, herr]

theorem child_error_short_circuits_with_invalidated_cache (r : RawConfig)
    (w : Value) (g : Nat) (eff : List Value) (v : Value) (cache : Cache) (h : Nat) (key : Value)
    (p : List (String × Value)) (library : Bool) (err : String)
    (hmiss : sameState cache h key = false) (hne : r.taps ≠ 0)
    (hm : ∃ ys, selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec) = .ok ys) :
    pfbFirRealCallback r w g (.ok eff v) cache h key p true library (some err) =
      .childError err (invalidateState cache) ∧
    ∀ oldH oldKey, sameState (invalidateState cache) oldH oldKey = false := by
  rcases hm with ⟨ys, hys⟩
  have hnotHit : (!isCustomWindow r.taps w && sameState cache h key) = false := by
    simp [hmiss]
  refine ⟨?_, fun oldH oldKey => (invalidate_state_blocks_stale_hit cache oldH oldKey).1⟩
  simp [pfbFirRealCallback, hnotHit, hne, hys]

end Casper.PfbFirReal.Mask
