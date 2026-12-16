import CasperLean.Blocks.CorrelationControlBlockNoise

namespace CasperLean.CorrelationControlBlock.Source

/-- Immutable archive identity. The Python source checker independently
replays the compact extraction; Lean does not parse Simulink XML. -/
def sourceRevision : String := "a56efef5066d816749dc5829c07173ad4dae4bdf"
def sourcePath : String := "casper_library/casper_library_sources.slx"
def sourceSha256 : String := "b9dd332202f30ba73e367dbaf4b1c8604fa20217b05608e8f18d12dbd49b23e4"
def catalogEntry : String := "casper_library_sources/Correlation Control Block"

structure Interface where
  inputs : List String
  outputs : List String
  maskParameters : List String
  inputWidthsInherited : Bool
  externalReset : Bool
  externalEnable : Bool
  externalReady : Bool
  deriving DecidableEq

def interface : Interface :=
  ⟨["noise_in1", "noise_in2", "noise_in3", "noise_in4",
    "noise_in5", "noise_in6", "noise_in7", "noise_in8", "corr_sel_in"],
   ["corr_noise_out1", "corr_noise_out2", "corr_noise_out3", "corr_noise_out4",
    "corr_noise_out5", "corr_noise_out6", "corr_noise_out7", "corr_noise_out8"],
   [], true, false, false, false⟩

theorem public_interface :
    interface.inputs.length = 9 ∧ interface.outputs.length = 8 ∧
    interface.inputs.Nodup ∧ interface.outputs.Nodup ∧
    interface.maskParameters = [] ∧ interface.inputWidthsInherited = true ∧
    interface.externalReset = false ∧ interface.externalEnable = false ∧
    interface.externalReady = false := by decide

structure NoiseBank where
  subsystemSid : Nat
  registerWidth : Nat
  firstTap2 : Nat
  firstTap3 : Nat
  lastTap2 : Nat
  lastTap3 : Nat
  firstInstances : Nat
  lastInstances : Nat
  firstRegisterLatency : Nat
  finalRegisterLatency : Nat
  resetConstant : Bool
  outputCenter : Int
  deriving DecidableEq

/-- The four source subtrees, including both polynomial classes and both
registered adder levels; the fourteen seed masks are internal parameters. -/
def bank (b : Fin 4) : NoiseBank :=
  match b.val with
  | 0 => ⟨146, 26, 2, 6, 4, 9, 7, 7, 1, 1, false, 105⟩
  | 1 => ⟨2648, 27, 2, 5, 3, 16, 7, 7, 1, 1, false, 105⟩
  | 2 => ⟨5220, 28, 2, 12, 3, 10, 7, 7, 1, 1, false, 105⟩
  | _ => ⟨7862, 29, 2, 9, 3, 19, 7, 7, 1, 1, false, 105⟩

def bankPolynomial (b : Fin 4) (lane : Fin 14) : Noise.Polynomial :=
  let d := bank b
  ⟨d.registerWidth, if lane.val < d.firstInstances then d.firstTap2 else d.lastTap2,
    if lane.val < d.firstInstances then d.firstTap3 else d.lastTap3⟩

/-- Source descriptors and the executable noise configuration agree for all
four banks and all fourteen child instances, including the 7/7 partition. -/
theorem polynomial_correspondence (b : Fin 4) (lane : Fin 14) :
    bankPolynomial b lane = Noise.polynomial b lane := by
  have hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by
    have h := b.isLt
    omega
  rcases hb with h | h | h | h <;> simp [bankPolynomial, bank, Noise.polynomial, h]

theorem bank_structure (b : Fin 4) :
    (bank b).registerWidth = 26 + b.val ∧
    (bank b).firstInstances + (bank b).lastInstances = 14 ∧
    (bank b).firstRegisterLatency + (bank b).finalRegisterLatency = 2 ∧
    (bank b).resetConstant = false ∧ (bank b).outputCenter = 105 := by
  have hb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 := by
    have h := b.isLt
    omega
  rcases hb with h | h | h | h <;> simp [bank, h]

/-- Literal one-based register initialization subscript in the saved graph. -/
def sourceSeedSubscript (registerIndex : Nat) : Nat := min (registerIndex + 1) 18

theorem initialization_correspondence (b : Fin 4) (lane : Fin 14)
    (seed : Noise.Seed) (i : Nat) (hi : i < (bank b).registerWidth) :
    Noise.initial (bankPolynomial b lane) seed i = seed (sourceSeedSubscript i - 1) := by
  have hs : sourceSeedSubscript i - 1 = if i < 17 then i else 17 := by
    by_cases h17 : i < 17 <;> simp [sourceSeedSubscript, h17] <;> omega
  simp [Noise.initial, bankPolynomial, hi, hs]

theorem high_seed_entries_ignored (i : Nat) (hi : 17 ≤ i) :
    sourceSeedSubscript i = 18 := by
  unfold sourceSeedSubscript
  omega

/-- A pair of public lanes, separated by four, shares each internal noise bank. -/
def noiseBankForOutput (lane : Fin 8) : Fin 4 :=
  ⟨lane.val % 4, Nat.mod_lt _ (by decide)⟩

theorem shared_noise_pairs (lane : Fin 4) :
    noiseBankForOutput ⟨lane.val, by have h := lane.isLt; omega⟩ = lane ∧
    noiseBankForOutput ⟨lane.val + 4, by have h := lane.isLt; omega⟩ = lane := by
  constructor <;> apply Fin.ext <;> simp only [noiseBankForOutput]
  · exact Nat.mod_eq_of_lt lane.isLt
  · have h := lane.isLt
    omega

structure ArithmeticStage where
  width : Nat
  binaryPoint : Nat
  signed : Bool
  latency : Nat
  enabled : Bool
  wrap : Bool
  deriving DecidableEq

def multiplier : ArithmeticStage := ⟨8, 7, true, 3, false, true⟩
def mixerAdder : ArithmeticStage := ⟨8, 7, true, 1, false, true⟩
def coefficientMux : ArithmeticStage := ⟨8, 7, true, 0, false, true⟩

/-- Constant8 permanently selects the registered pre-gain branch of Mux8..15. -/
def preGainMuxSelect : Bool := true

def firstGroupPreGain : Int := 109
def secondGroupPreGain : Int := 127

def externalCoefficients : List Int := [127, 127, 127, 127, 96, 0]
def sharedCoefficients : List Int := [127, 22, 38, 61, 104, 117]
def firstGroupEqualizers : List Int := [127, 122, 119, 111, 107, 127]
def secondGroupEqualizers : List Int := [127, 122, 119, 111, 107, 117]
def commonNoiseBypass : List Bool := [true, false, false, false, false, false]

theorem selector_tables_complete :
    externalCoefficients.length = 6 ∧ sharedCoefficients.length = 6 ∧
    firstGroupEqualizers.length = 6 ∧ secondGroupEqualizers.length = 6 ∧
    commonNoiseBypass.length = 6 ∧
    preGainMuxSelect = true ∧ firstGroupPreGain = 109 ∧ secondGroupPreGain = 127 := by
  decide

/-- Saved pipeline totals, before any claimed statistical interpretation. -/
theorem mixer_pipeline :
    multiplier.latency + multiplier.latency + mixerAdder.latency + multiplier.latency = 10 ∧
    multiplier.latency + mixerAdder.latency + multiplier.latency = 7 ∧
    coefficientMux.latency = 0 ∧ multiplier.enabled = false ∧ mixerAdder.enabled = false := by
  decide

/-- The hierarchy is represented by 8 LFSR templates, one adder template,
four wrappers, and the outer two systems; all 56 concrete instances are retained
by the source snapshot's SID maps and checked normalization. -/
def totalBlocks : Nat := 18 + 189 + 4 * 21 + 4 * 30 + 14 * (174 + 179 + 184 + 189)
def totalSystems : Nat := 2 + 4 + 4 + 4 * 14
def registerCount : Nat := 14 * (26 + 27 + 28 + 29)
def xorCount : Nat := 4 * 14 * 4 * 3
def adderCount : Nat := 8 + 4 * 15

theorem complete_hierarchy_counts :
    totalBlocks = 10575 ∧ totalSystems = 66 ∧ registerCount = 1540 ∧
    xorCount = 672 ∧ adderCount = 68 := by decide

end CasperLean.CorrelationControlBlock.Source
