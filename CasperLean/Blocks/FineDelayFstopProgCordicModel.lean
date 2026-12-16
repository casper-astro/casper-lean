import CasperLean.Blocks.FineDelayFstopProgCordicArithmetic
import CasperLean.Blocks.FineDelSubBlkContract
import CasperLean.Blocks.FringeSubBlkComplete
import CasperLean.Blocks.DatatypeConvCosContract

/-! Resolved source configuration, generated topology, and exact sync counters.
The classifier records correspondence boundaries, not invented MATLAB errors.
The sync interpreter preserves retriggering under every Boolean history. -/
namespace Casper.Blocks.FineDelayFstopProgCordic

def sourceRevision : String := "6989d899ee09873333fdad1b6c182869bcfa027f"
def sourceCatalog : String := "casper_library_delays/finedelay_fstop_prog_cordic"

structure RawConfig where
  nInput : Int
  fftLen : Int
  fftBits : Int
  thetaBits : Int
  thetaBinaryBits : Int
  stages : Int
  fftCycleBits : Int
  syncPeriod : Int
  deriving DecidableEq, Repr

def initializerDefaults : RawConfig := ⟨2, 1024, 18, 20, 17, 9, 17, 134217728⟩
def libraryDefaults : RawConfig := ⟨2, 1024, 18, 20, 17, 9, 17, 134217728⟩

inductive Resolution where
  | invalidGeometry
  | vendorResolution
  | resolvedModelDomain
  deriving DecidableEq, Repr

/-- Scalar integer projection of validate_fringe_geometry. The remaining
diagnostic distinguishes downstream format resolution from mask rejection. -/
def geometry (r : RawConfig) : Bool :=
  Casper.Blocks.FineDelSubBlk.cordicGeometry r.nInput r.fftLen r.fftCycleBits r.stages

theorem geometry_iff (r : RawConfig) :
    geometry r = true ↔ r.nInput = 2 ∧ 4 ≤ r.fftLen ∧ r.fftLen ≤ 2 ^ 53 ∧
      0 < r.fftCycleBits ∧ 0 < r.stages ∧ ∃ k : Nat, r.fftLen.toNat = 2 ^ k :=
  Casper.Blocks.FineDelSubBlk.cordic_geometry_iff _ _ _ _

def resolution (r : RawConfig) : Resolution :=
  if geometry r then
    if r.fftBits ≤ 0 ∨ r.thetaBits ≤ 0 ∨ r.thetaBinaryBits ≤ 0 ∨ r.syncPeriod < 0 then
      .vendorResolution
    else .resolvedModelDomain
  else .invalidGeometry

def laneCount (r : RawConfig) : Nat := r.nInput.toNat
def publicInputs (lanes : Nat) : Nat := if lanes = 0 then 1 else 5 + lanes
def publicOutputs (lanes : Nat) : Nat := 1 + lanes

theorem configurations_exhaustive (r : RawConfig) :
    (resolution r = .invalidGeometry ↔ geometry r = false) ∧
    (resolution r = .vendorResolution ↔ geometry r = true ∧
      (r.fftBits ≤ 0 ∨ r.thetaBits ≤ 0 ∨ r.thetaBinaryBits ≤ 0 ∨ r.syncPeriod < 0)) ∧
    (resolution r = .resolvedModelDomain ↔ geometry r = true ∧
      0 < r.fftBits ∧ 0 < r.thetaBits ∧ 0 < r.thetaBinaryBits ∧ 0 ≤ r.syncPeriod) := by
  unfold resolution
  split <;> rename_i h
  · split <;> simp [h] <;> omega
  · simp [h]

theorem invalid_geometry_rejected (r : RawConfig)
    (bad : r.nInput ≠ 2 ∨ r.fftLen < 4 ∨ 2 ^ 53 < r.fftLen ∨
      r.fftCycleBits ≤ 0 ∨ r.stages ≤ 0 ∨ ∀ k : Nat, r.fftLen.toNat ≠ 2 ^ k) :
    resolution r = .invalidGeometry := by
  rw [(configurations_exhaustive r).1, Bool.eq_false_iff, ne_eq, geometry_iff]
  rintro ⟨hl, hf, hm, hc, hs, k, hk⟩
  rcases bad with h|h|h|h|h|h
  all_goals first | omega | exact h k hk

theorem source_identity :
    sourceRevision = "6989d899ee09873333fdad1b6c182869bcfa027f" ∧
    sourceCatalog = "casper_library_delays/finedelay_fstop_prog_cordic" := ⟨rfl,rfl⟩

theorem default_configuration_partition :
    initializerDefaults = ⟨2, 1024, 18, 20, 17, 9, 17, 134217728⟩ ∧
    initializerDefaults = libraryDefaults ∧
    resolution initializerDefaults = .resolvedModelDomain := by decide

def cordicLatency (stages : Nat) : Nat := stages + 3
def syncDelays (stages : Nat) : List Nat := [7, 2, cordicLatency stages, 1, 2]
def payloadDelay (stages : Nat) : Nat := 22 + stages - 9
def phaseAddLatency : Nat := 2
def converterLatency : Nat := 1
def multiplierLatency : Nat := 2
def dataLatency (stages : Nat) : Nat := payloadDelay stages + multiplierLatency

theorem stage_latencies (s : Nat) :
    cordicLatency s = s + 3 ∧ payloadDelay s = s + 13 ∧
    phaseAddLatency = 2 ∧ converterLatency = 1 ∧ multiplierLatency = 2 ∧
    dataLatency s = s + 15 ∧ (syncDelays s).sum = s + 15 := by
  simp [cordicLatency, payloadDelay, phaseAddLatency, converterLatency, multiplierLatency,
    dataLatency, syncDelays]
  omega

theorem sync_path_alignment (s : Nat) :
    syncDelays s = [7, 2, s + 3, 1, 2] ∧
    (syncDelays s)[2]? = some (cordicLatency s) ∧
    (syncDelays s).sum = dataLatency s ∧
    7 + phaseAddLatency + cordicLatency s + converterLatency = payloadDelay s := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have h := (stage_latencies s).2.2.2.2.2
    exact h.2.trans h.1.symm
  · unfold phaseAddLatency cordicLatency converterLatency payloadDelay
    omega

theorem default_and_nondefault_latencies :
    payloadDelay 9 = 22 ∧ dataLatency 9 = 24 ∧ syncDelays 9 = [7, 2, 12, 1, 2] ∧
    dataLatency 1 = 16 ∧ dataLatency 10 = 25 := by decide

def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

/-- Child constants and full-precision inferred format are resolved data.
The CORDIC owns the theta width/point/stage count, so child configuration
functions cannot silently disagree about those fields. -/
structure Config where
  lanes : Nat
  fftLength : Nat
  fftBits : Nat
  fftCycleBits : Nat
  syncPeriod : Nat
  arithmetic : Arithmetic.Config
  fractionFormat : Casper.Blocks.FineDelSubBlk.InputFormat
  fineLow : Nat
  fineUpper : Nat
  fringeTerminal : Nat
  converterCommonWidth : Nat
  converterCommonBinaryPoint : Nat
  policies : Casper.FringeSubBlk.Policies

abbrev Config.thetaBits (c : Config) : Nat := c.arithmetic.width
abbrev Config.thetaBinaryBits (c : Config) : Int := c.arithmetic.binaryPoint
abbrev Config.stages (c : Config) : Nat := Arithmetic.stageCount c.arithmetic

def rawOfConfig (c : Config) : RawConfig :=
  ⟨c.lanes, c.fftLength, c.fftBits, c.thetaBits, c.thetaBinaryBits,
    c.stages, c.fftCycleBits, c.syncPeriod⟩

def fineConfig (c : Config) : Casper.Blocks.FineDelSubBlk.Config :=
  ⟨ceilLog2 c.fftLength, c.thetaBits, c.thetaBinaryBits,
    c.fractionFormat.bits, c.fractionFormat.signed, c.fractionFormat.binaryBits,
    c.fineLow, c.fineUpper⟩

def fringeConfig (c : Config) : Casper.FringeSubBlk.Config :=
  ⟨ceilLog2 c.fftLength - 1, c.fringeTerminal, c.thetaBits, c.thetaBinaryBits,
    c.fftCycleBits, ceilLog2 (c.syncPeriod + 1), c.syncPeriod⟩

/-- The raw fringe Counter width expression before natural-number model
conversion.  At FFT length one this is -1, whereas the total child model
uses truncated natural subtraction and therefore has width zero. -/
def sourceDerivedFringeWidth (c : Config) : Int := (ceilLog2 c.fftLength : Int) - 1

theorem singleton_fft_fringe_width_boundary (c : Config) (h : c.fftLength = 1) :
    sourceDerivedFringeWidth c = -1 ∧ (fringeConfig c).channelBits = 0 := by
  constructor
  · change (ceilLog2 c.fftLength : Int) - 1 = -1
    rw [h]
    decide
  · change ceilLog2 c.fftLength - 1 = 0
    rw [h]
    decide

theorem two_point_fft_fringe_width_boundary (c : Config) (h : c.fftLength = 2) :
    sourceDerivedFringeWidth c = 0 ∧ (fringeConfig c).channelBits = 0 := by
  constructor
  · change (ceilLog2 c.fftLength : Int) - 1 = 0
    rw [h]
    decide
  · change ceilLog2 c.fftLength - 1 = 0
    rw [h]
    decide

/-- Above the singleton boundary the signed source expression and natural
model width agree.  Width zero at length two still carries a vendor
acceptance boundary; this theorem makes no proprietary-tool legality claim. -/
theorem nonsingleton_fringe_width_agrees (c : Config) (h : 1 < c.fftLength) :
    sourceDerivedFringeWidth c = ((fringeConfig c).channelBits : Int) := by
  have hb : 1 ≤ ceilLog2 c.fftLength := by
    simp only [ceilLog2, show ¬ c.fftLength ≤ 1 by omega, ite_false]
    omega
  change (ceilLog2 c.fftLength : Int) - 1 = ((ceilLog2 c.fftLength - 1 : Nat) : Int)
  omega

def converterConfig (c : Config) : Casper.DatatypeConvCos.Config :=
  ⟨c.thetaBinaryBits.toNat, c.fftBits,
    c.converterCommonWidth, c.converterCommonBinaryPoint⟩

def cordicOutputFormat (c : Config) : Casper.DatatypeConvCos.InputFormat :=
  ⟨c.thetaBits, c.thetaBinaryBits, true⟩

/-- Model and converter-format compatibility only.  In particular the
FFT-length-one natural-width extension is included, despite its raw fringe
width expression being -1.  These input-side conditions do not establish
vendor legality or contain desired outputs, execution equivalence, or
assumed child correctness. -/
def Compatible (c : Config) : Prop :=
  0 < c.fftLength ∧ 0 < c.fftBits ∧ 0 < c.thetaBits ∧
  0 < c.thetaBinaryBits ∧ 0 < c.stages ∧
  Casper.DatatypeConvCos.Admissible (converterConfig c) ∧
  Casper.DatatypeConvCos.InputCompatible (converterConfig c) (cordicOutputFormat c)

/-- Exact integral interpretation of the fringe terminal expression on even
FFT lengths.  Odd/nonintegral raw constants have explicit resolved words;
this predicate is not silently imposed on the full arithmetic model. -/
def ExactEvenTerminal (c : Config) : Prop := c.fftLength = 2 * (c.fringeTerminal + 1)

theorem resolved_child_parameters (c : Config) :
    (fineConfig c).counterBits = ceilLog2 c.fftLength ∧
    (fineConfig c).thetaBits = c.thetaBits ∧
    (fineConfig c).thetaBinaryBits = c.thetaBinaryBits ∧
    (fringeConfig c).channelBits = ceilLog2 c.fftLength - 1 ∧
    (fringeConfig c).channelTarget = c.fringeTerminal ∧
    (fringeConfig c).thetaBits = c.thetaBits ∧
    (fringeConfig c).thetaBinaryBits = c.thetaBinaryBits ∧
    (fringeConfig c).cycleBits = c.fftCycleBits ∧
    (fringeConfig c).pulseTarget = c.syncPeriod ∧
    (converterConfig c).thetaBits = c.thetaBinaryBits.toNat ∧
    (converterConfig c).fftBits = c.fftBits := by
  simp [fineConfig, fringeConfig, converterConfig]

theorem compatible_scalar_domain (c : Config) (hc : Compatible c)
    (hg : geometry (rawOfConfig c) = true) :
    resolution (rawOfConfig c) = .resolvedModelDomain := by
  apply (configurations_exhaustive _).2.2.mpr
  refine ⟨hg, ?_, ?_, hc.2.2.2.1, Int.natCast_nonneg _⟩
  · have := hc.2.1; simp only [rawOfConfig]; omega
  · have := hc.2.2.1; simp only [rawOfConfig]; omega

/-- A parameterized resolved class at the saved 20.17 CORDIC and 18.17
payload widths.  Coefficient and threshold words remain explicit arguments;
the witness does not pretend to evaluate MATLAB transcendental expressions.
Lane and stage counts are arbitrary, and all child formats are concrete. -/
def defaultWidthConfig (lanes stages : Nat)
    (gain positiveHalfPi negativeHalfPi : BitVec 20)
    (angles : Fin stages → BitVec 20) (low upper : Nat) : Config :=
  { lanes := lanes
    fftLength := 1024
    fftBits := 18
    fftCycleBits := 17
    syncPeriod := 134217728
    arithmetic := ⟨20, 17, gain, positiveHalfPi, negativeHalfPi, List.ofFn angles⟩
    fractionFormat := ⟨20, false, 0⟩
    fineLow := low
    fineUpper := upper
    fringeTerminal := 511
    converterCommonWidth := 20
    converterCommonBinaryPoint := 17
    policies := ⟨.controlFirst, .controlFirst, .enableFirst⟩ }

theorem default_width_fields (lanes stages : Nat)
    (gain pos neg : BitVec 20) (angles : Fin stages → BitVec 20) (low upper : Nat) :
    defaultWidthConfig lanes stages gain pos neg angles low upper =
      ⟨lanes,1024,18,17,134217728,⟨20,17,gain,pos,neg,List.ofFn angles⟩,
       ⟨20,false,0⟩,low,upper,511,20,17,⟨.controlFirst,.controlFirst,.enableFirst⟩⟩ := rfl

theorem default_width_stage_count (lanes stages : Nat)
    (gain positiveHalfPi negativeHalfPi : BitVec 20)
    (angles : Fin stages → BitVec 20) (low upper : Nat) :
    (defaultWidthConfig lanes stages gain positiveHalfPi negativeHalfPi angles low upper).stages =
      stages := by
  simp [defaultWidthConfig, Config.stages, Arithmetic.stageCount]

theorem default_width_configuration_witness (lanes stages : Nat)
    (gain positiveHalfPi negativeHalfPi : BitVec 20)
    (angles : Fin stages → BitVec 20) (low upper : Nat)
    (hn : lanes = 2) (hs : 0 < stages) :
    Compatible (defaultWidthConfig lanes stages gain positiveHalfPi negativeHalfPi angles low upper) ∧
    ExactEvenTerminal (defaultWidthConfig lanes stages gain positiveHalfPi negativeHalfPi angles low upper) ∧
    (defaultWidthConfig lanes stages gain positiveHalfPi negativeHalfPi angles low upper).lanes = lanes ∧
    (defaultWidthConfig lanes stages gain positiveHalfPi negativeHalfPi angles low upper).stages = stages ∧
    resolution (rawOfConfig
      (defaultWidthConfig lanes stages gain positiveHalfPi negativeHalfPi angles low upper)) =
      .resolvedModelDomain := by
  have hst := default_width_stage_count lanes stages gain positiveHalfPi negativeHalfPi angles low upper
  have hc : Compatible
      (defaultWidthConfig lanes stages gain positiveHalfPi negativeHalfPi angles low upper) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (0 : Nat) < 1024
      decide
    · change (0 : Nat) < 18
      decide
    · change (0 : Nat) < 20
      decide
    · change (0 : Int) < 17
      decide
    · simpa only [hst] using hs
    · change Casper.DatatypeConvCos.Admissible ⟨17, 18, 20, 17⟩
      decide
    · change Casper.DatatypeConvCos.InputCompatible ⟨17, 18, 20, 17⟩ ⟨20, 17, true⟩
      unfold Casper.DatatypeConvCos.InputCompatible
      decide
  have he : ExactEvenTerminal
      (defaultWidthConfig lanes stages gain positiveHalfPi negativeHalfPi angles low upper) := by
    change 1024 = 2 * (511 + 1)
    decide
  refine ⟨hc, he, rfl, hst, compatible_scalar_domain _ hc ?_⟩
  rw [geometry_iff]
  simp only [rawOfConfig, hst]
  subst lanes
  refine ⟨rfl, ?_, ?_, ?_, by omega, 10, rfl⟩
  all_goals simp only [defaultWidthConfig]; decide

/-- Satisfiability is constructive for every positive stage count at two lanes.  The
zero finite words here witness the resolved model domain only, not a claim
that the upstream pi/atan/gain expressions evaluate to zero. -/
theorem compatible_configurations_exist (lanes stages : Nat)
    (hn : lanes = 2) (hs : 0 < stages) :
    ∃ c : Config, c.lanes = lanes ∧ c.stages = stages ∧ Compatible c ∧
      ExactEvenTerminal c ∧ resolution (rawOfConfig c) = .resolvedModelDomain := by
  let c := defaultWidthConfig lanes stages 0 0 0 (fun _ => 0) 0 0
  have h := default_width_configuration_witness lanes stages 0 0 0 (fun _ => 0) 0 0 hn hs
  exact ⟨c, h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2⟩

/-- An explicit full-precision common format with sufficient headroom for
any positive signed CORDIC input width and positive binary point.  Only
resolved converter type-inference data changes; source mask parameters,
coefficient words, threshold words and control policies are preserved. -/
def withSufficientPromotion (c : Config) : Config :=
  { c with
    converterCommonBinaryPoint := 17 + c.thetaBinaryBits.toNat
    converterCommonWidth := c.thetaBits + (17 + c.thetaBinaryBits.toNat) + 3 }

theorem sufficient_promotion_preserves_source (c : Config) :
    rawOfConfig (withSufficientPromotion c) = rawOfConfig c ∧
    (withSufficientPromotion c).arithmetic = c.arithmetic ∧
    (withSufficientPromotion c).fineLow = c.fineLow ∧
    (withSufficientPromotion c).fineUpper = c.fineUpper ∧
    (withSufficientPromotion c).fringeTerminal = c.fringeTerminal ∧
    (withSufficientPromotion c).policies = c.policies := by
  simp [withSufficientPromotion, rawOfConfig]

theorem sufficient_promotion_compatible (c : Config)
    (hf : 0 < c.fftLength) (hb : 0 < c.fftBits)
    (ht : 0 < c.thetaBits) (hp : 0 < c.thetaBinaryBits) (hs : 0 < c.stages) :
    Compatible (withSufficientPromotion c) := by
  refine ⟨hf, hb, ht, hp, hs, ?_, ?_⟩
  · change 0 < c.thetaBinaryBits.toNat ∧ 0 < c.fftBits ∧
      17 ≤ 17 + c.thetaBinaryBits.toNat ∧
      (17 + c.thetaBinaryBits.toNat) + 3 ≤
        c.thetaBits + (17 + c.thetaBinaryBits.toNat) + 3 ∧
      c.thetaBinaryBits.toNat ≤ c.thetaBits + (17 + c.thetaBinaryBits.toNat) + 3
    omega
  · change 0 < c.thetaBits ∧
      c.thetaBinaryBits ≤ ((17 + c.thetaBinaryBits.toNat : Nat) : Int) ∧
      (c.thetaBits : Int) + ((17 + c.thetaBinaryBits.toNat : Nat) : Int) -
        c.thetaBinaryBits + 0 ≤
          ((c.thetaBits + (17 + c.thetaBinaryBits.toNat) + 3 : Nat) : Int)
    omega

/-- Every positive scalar configuration has a compatible resolved common
format, preserving its exact finite coefficients and all raw parameters. -/
theorem general_compatible_witness (c : Config)
    (hf : 0 < c.fftLength) (hb : 0 < c.fftBits)
    (ht : 0 < c.thetaBits) (hp : 0 < c.thetaBinaryBits) (hs : 0 < c.stages) :
    ∃ d : Config, rawOfConfig d = rawOfConfig c ∧ d.arithmetic = c.arithmetic ∧
      Compatible d :=
  ⟨withSufficientPromotion c, (sufficient_promotion_preserves_source c).1,
    (sufficient_promotion_preserves_source c).2.1,
    sufficient_promotion_compatible c hf hb ht hp hs⟩

structure SourceNode where
  lane : Option Nat
  kind : String
  deriving DecidableEq, Repr

structure SourceEndpoint where
  node : SourceNode
  port : Nat
  deriving DecidableEq, Repr

abbrev SourceWire := SourceEndpoint × SourceEndpoint

def fixedNodes : List SourceNode :=
  [⟨none, "sync"⟩, ⟨none, "sync_delay1"⟩, ⟨none, "sync_delay2"⟩,
   ⟨none, "sync_delay3"⟩, ⟨none, "sync_delay4"⟩,
   ⟨none, "sync_delay5"⟩, ⟨none, "sync_out"⟩]

def controlNodes : List SourceNode :=
  [⟨none, "theta_fract"⟩, ⟨none, "en_theta_fs"⟩,
   ⟨none, "theta_fs"⟩, ⟨none, "fft_fs"⟩]

/-- Lane tags are zero-based; the source's processing-node suffix is lane+1.
pol_in/out correspond to pol(lane)_in/out(lane). -/
def laneNodes (lane : Nat) : List SourceNode :=
  ["Fine_del_sub_blk", "Fringe_sub_blk", "Fract_Fringe_Adder", "CORDIC_SINCOS",
   "Datatype_Conv_Cos", "Datatype_Conv_Sine", "Input_Del", "c_to_ri",
   "cmult_4bit_em", "ConvertRe", "ConvertIm", "ri_to_c", "pol_in", "out"].map
    (fun kind => ⟨some lane, kind⟩)

def accumulatedLaneNodes : Nat → List SourceNode
  | 0 => []
  | n + 1 => accumulatedLaneNodes n ++ laneNodes n

def sourceNodes (lanes : Nat) : List SourceNode :=
  fixedNodes ++ (if lanes = 0 then [] else controlNodes) ++ accumulatedLaneNodes lanes

def fixedWire (a b : String) : SourceWire := (⟨⟨none, a⟩, 1⟩, ⟨⟨none, b⟩, 1⟩)
def fixedWires : List SourceWire :=
  [fixedWire "sync" "sync_delay1", fixedWire "sync_delay1" "sync_delay2",
   fixedWire "sync_delay2" "sync_delay3", fixedWire "sync_delay3" "sync_delay4",
   fixedWire "sync_delay4" "sync_delay5", fixedWire "sync_delay5" "sync_out"]

def laneWire (lane : Nat) (a : String) (ap : Nat) (b : String) (bp : Nat) : SourceWire :=
  (⟨⟨some lane, a⟩, ap⟩, ⟨⟨some lane, b⟩, bp⟩)

def controlWire (lane : Nat) (a b : String) (bp : Nat) : SourceWire :=
  (⟨⟨none, a⟩, 1⟩, ⟨⟨some lane, b⟩, bp⟩)

def laneWires (lane : Nat) : List SourceWire :=
  [controlWire lane "sync" "Fine_del_sub_blk" 2,
   controlWire lane "theta_fract" "Fine_del_sub_blk" 1,
   controlWire lane "sync" "Fringe_sub_blk" 1,
   controlWire lane "theta_fs" "Fringe_sub_blk" 2,
   controlWire lane "en_theta_fs" "Fringe_sub_blk" 3,
   controlWire lane "fft_fs" "Fringe_sub_blk" 4,
   laneWire lane "Fine_del_sub_blk" 1 "Fract_Fringe_Adder" 1,
   laneWire lane "Fringe_sub_blk" 1 "Fract_Fringe_Adder" 2,
   laneWire lane "Fract_Fringe_Adder" 1 "CORDIC_SINCOS" 1,
   laneWire lane "CORDIC_SINCOS" 1 "Datatype_Conv_Cos" 1,
   laneWire lane "CORDIC_SINCOS" 2 "Datatype_Conv_Sine" 1,
   laneWire lane "pol_in" 1 "Input_Del" 1,
   laneWire lane "Input_Del" 1 "c_to_ri" 1,
   laneWire lane "c_to_ri" 1 "cmult_4bit_em" 1,
   laneWire lane "c_to_ri" 2 "cmult_4bit_em" 2,
   laneWire lane "Datatype_Conv_Cos" 1 "cmult_4bit_em" 3,
   laneWire lane "Datatype_Conv_Sine" 1 "cmult_4bit_em" 4,
   laneWire lane "cmult_4bit_em" 1 "ConvertRe" 1,
   laneWire lane "cmult_4bit_em" 2 "ConvertIm" 1,
   laneWire lane "ConvertRe" 1 "ri_to_c" 1,
   laneWire lane "ConvertIm" 1 "ri_to_c" 2,
   laneWire lane "ri_to_c" 1 "out" 1]

def accumulatedLaneWires : Nat → List SourceWire
  | 0 => []
  | n + 1 => accumulatedLaneWires n ++ laneWires n

def sourceWires (lanes : Nat) : List SourceWire :=
  fixedWires ++ accumulatedLaneWires lanes

theorem exact_nodes (i : Nat) :
    fixedNodes = [⟨none, "sync"⟩, ⟨none, "sync_delay1"⟩, ⟨none, "sync_delay2"⟩,
     ⟨none, "sync_delay3"⟩, ⟨none, "sync_delay4"⟩, ⟨none, "sync_delay5"⟩,
     ⟨none, "sync_out"⟩] ∧
    controlNodes = [⟨none, "theta_fract"⟩, ⟨none, "en_theta_fs"⟩,
     ⟨none, "theta_fs"⟩, ⟨none, "fft_fs"⟩] ∧
    laneNodes i = [⟨some i, "Fine_del_sub_blk"⟩, ⟨some i, "Fringe_sub_blk"⟩,
     ⟨some i, "Fract_Fringe_Adder"⟩, ⟨some i, "CORDIC_SINCOS"⟩,
     ⟨some i, "Datatype_Conv_Cos"⟩, ⟨some i, "Datatype_Conv_Sine"⟩,
     ⟨some i, "Input_Del"⟩, ⟨some i, "c_to_ri"⟩,
     ⟨some i, "cmult_4bit_em"⟩, ⟨some i, "ConvertRe"⟩,
     ⟨some i, "ConvertIm"⟩, ⟨some i, "ri_to_c"⟩,
     ⟨some i, "pol_in"⟩, ⟨some i, "out"⟩] := ⟨rfl, rfl, rfl⟩

theorem exact_wires (i : Nat) :
    fixedWires = [(⟨⟨none, "sync"⟩, 1⟩, ⟨⟨none, "sync_delay1"⟩, 1⟩),
     (⟨⟨none, "sync_delay1"⟩, 1⟩, ⟨⟨none, "sync_delay2"⟩, 1⟩),
     (⟨⟨none, "sync_delay2"⟩, 1⟩, ⟨⟨none, "sync_delay3"⟩, 1⟩),
     (⟨⟨none, "sync_delay3"⟩, 1⟩, ⟨⟨none, "sync_delay4"⟩, 1⟩),
     (⟨⟨none, "sync_delay4"⟩, 1⟩, ⟨⟨none, "sync_delay5"⟩, 1⟩),
     (⟨⟨none, "sync_delay5"⟩, 1⟩, ⟨⟨none, "sync_out"⟩, 1⟩)] ∧
    laneWires i = [(⟨⟨none, "sync"⟩, 1⟩, ⟨⟨some i, "Fine_del_sub_blk"⟩, 2⟩),
     (⟨⟨none, "theta_fract"⟩, 1⟩, ⟨⟨some i, "Fine_del_sub_blk"⟩, 1⟩),
     (⟨⟨none, "sync"⟩, 1⟩, ⟨⟨some i, "Fringe_sub_blk"⟩, 1⟩),
     (⟨⟨none, "theta_fs"⟩, 1⟩, ⟨⟨some i, "Fringe_sub_blk"⟩, 2⟩),
     (⟨⟨none, "en_theta_fs"⟩, 1⟩, ⟨⟨some i, "Fringe_sub_blk"⟩, 3⟩),
     (⟨⟨none, "fft_fs"⟩, 1⟩, ⟨⟨some i, "Fringe_sub_blk"⟩, 4⟩),
     (⟨⟨some i, "Fine_del_sub_blk"⟩, 1⟩, ⟨⟨some i, "Fract_Fringe_Adder"⟩, 1⟩),
     (⟨⟨some i, "Fringe_sub_blk"⟩, 1⟩, ⟨⟨some i, "Fract_Fringe_Adder"⟩, 2⟩),
     (⟨⟨some i, "Fract_Fringe_Adder"⟩, 1⟩, ⟨⟨some i, "CORDIC_SINCOS"⟩, 1⟩),
     (⟨⟨some i, "CORDIC_SINCOS"⟩, 1⟩, ⟨⟨some i, "Datatype_Conv_Cos"⟩, 1⟩),
     (⟨⟨some i, "CORDIC_SINCOS"⟩, 2⟩, ⟨⟨some i, "Datatype_Conv_Sine"⟩, 1⟩),
     (⟨⟨some i, "pol_in"⟩, 1⟩, ⟨⟨some i, "Input_Del"⟩, 1⟩),
     (⟨⟨some i, "Input_Del"⟩, 1⟩, ⟨⟨some i, "c_to_ri"⟩, 1⟩),
     (⟨⟨some i, "c_to_ri"⟩, 1⟩, ⟨⟨some i, "cmult_4bit_em"⟩, 1⟩),
     (⟨⟨some i, "c_to_ri"⟩, 2⟩, ⟨⟨some i, "cmult_4bit_em"⟩, 2⟩),
     (⟨⟨some i, "Datatype_Conv_Cos"⟩, 1⟩, ⟨⟨some i, "cmult_4bit_em"⟩, 3⟩),
     (⟨⟨some i, "Datatype_Conv_Sine"⟩, 1⟩, ⟨⟨some i, "cmult_4bit_em"⟩, 4⟩),
     (⟨⟨some i, "cmult_4bit_em"⟩, 1⟩, ⟨⟨some i, "ConvertRe"⟩, 1⟩),
     (⟨⟨some i, "cmult_4bit_em"⟩, 2⟩, ⟨⟨some i, "ConvertIm"⟩, 1⟩),
     (⟨⟨some i, "ConvertRe"⟩, 1⟩, ⟨⟨some i, "ri_to_c"⟩, 1⟩),
     (⟨⟨some i, "ConvertIm"⟩, 1⟩, ⟨⟨some i, "ri_to_c"⟩, 2⟩),
     (⟨⟨some i, "ri_to_c"⟩, 1⟩, ⟨⟨some i, "out"⟩, 1⟩)] := ⟨rfl, rfl⟩

theorem topology_exact (n : Nat) :
    sourceNodes n = fixedNodes ++ (if n = 0 then [] else controlNodes) ++
      (List.range n).flatMap laneNodes ∧
    sourceWires n = fixedWires ++ (List.range n).flatMap laneWires ∧
    publicInputs n = (if n = 0 then 1 else 5 + n) ∧ publicOutputs n = 1 + n := by
  have h : accumulatedLaneNodes n = (List.range n).flatMap laneNodes ∧
      accumulatedLaneWires n = (List.range n).flatMap laneWires := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      simp [accumulatedLaneNodes, accumulatedLaneWires, List.range_succ, ih.1, ih.2]
  exact ⟨by rw [sourceNodes, h.1], by rw [sourceWires, h.2], rfl, rfl⟩

theorem child_config_exact (c : Config) :
    rawOfConfig c = ⟨c.lanes, c.fftLength, c.fftBits, c.arithmetic.width,
      c.arithmetic.binaryPoint, c.arithmetic.angles.length, c.fftCycleBits, c.syncPeriod⟩ ∧
    fineConfig c = ⟨ceilLog2 c.fftLength, c.thetaBits, c.thetaBinaryBits,
      c.fractionFormat.bits, c.fractionFormat.signed, c.fractionFormat.binaryBits,
      c.fineLow, c.fineUpper⟩ ∧
    fringeConfig c = ⟨ceilLog2 c.fftLength - 1, c.fringeTerminal, c.thetaBits, c.thetaBinaryBits,
      c.fftCycleBits, ceilLog2 (c.syncPeriod + 1), c.syncPeriod⟩ ∧
    converterConfig c = ⟨c.thetaBinaryBits.toNat, c.fftBits, c.converterCommonWidth,
      c.converterCommonBinaryPoint⟩ ∧
    cordicOutputFormat c = ⟨c.thetaBits, c.thetaBinaryBits, true⟩ := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem admitted_child_counters (c : Config) (hg : geometry (rawOfConfig c) = true) :
    c.lanes = 2 ∧ 0 < c.fftCycleBits ∧ 0 < c.stages ∧
    ∃ k : Nat, c.fftLength = 2 ^ (k + 2) ∧ (fineConfig c).counterBits = k + 2 ∧
      (fringeConfig c).channelBits = k + 1 := by
  obtain ⟨hl,hf,_,hc,hs,k,hk⟩ := (geometry_iff _).mp hg
  simp only [rawOfConfig, Int.toNat_natCast] at hl hf hc hs hk
  refine ⟨by omega, by omega, by omega, ?_⟩
  match k with
  | 0 | 1 => simp at hk; omega
  | k + 2 =>
    refine ⟨k, hk, ?_, ?_⟩
    · change Casper.Blocks.FineDelSubBlk.counterBitsForLength c.fftLength = k + 2
      rw [hk, Casper.Blocks.FineDelSubBlk.counter_bits_power]
    · change Casper.Blocks.FineDelSubBlk.counterBitsForLength c.fftLength - 1 = k + 1
      rw [hk, Casper.Blocks.FineDelSubBlk.counter_bits_power]
      omega

theorem accumulated_nodes_count (n : Nat) :
    (accumulatedLaneNodes n).length = 14 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [accumulatedLaneNodes, laneNodes, ih, Nat.mul_add]

theorem accumulated_wires_count (n : Nat) :
    (accumulatedLaneWires n).length = 22 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [accumulatedLaneWires, laneWires, ih, Nat.mul_add]

theorem source_graph_shape (n : Nat) :
    (sourceNodes n).length = (if n = 0 then 7 else 11 + 14 * n) ∧
    (sourceWires n).length = 6 + 22 * n := by
  constructor
  · by_cases hn : n = 0 <;>
      simp [sourceNodes, fixedNodes, controlNodes, hn, accumulated_nodes_count] <;> omega
  · simp [sourceWires, fixedWires, accumulated_wires_count] <;> omega

theorem saved_graph_shape :
    (sourceNodes 2).length = 39 ∧ (sourceWires 2).length = 50 ∧
    publicInputs 2 = 7 ∧ publicOutputs 2 = 3 := by decide

/- Exact finite-counter semantics of the five positive sync_delay instances.
When count is nonzero the counter decrements; a current pulse loads d.
The source enable is input OR count!=0, so natural truncated subtraction at
zero implements the disabled hold exactly.  The load always has enable=true,
making the result independent of load-vs-enable policy. -/
def countdownStep (delay count : Nat) (input : Bool) : Nat :=
  if input then delay else count - 1

def countdownRun (delay : Nat) (input : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => countdownStep delay (countdownRun delay input t) (input t)

def syncDelay (delay : Nat) (input : Nat → Bool) (t : Nat) : Bool :=
  if delay = 0 then input t else decide (countdownRun delay input t = 1)

/-- A history ledger of the most recent input event, independent of the
finite counter implementation. -/
def lastPulse (input : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | t + 1 => if input t then some t else lastPulse input t

def countdownHistory (delay : Nat) (input : Nat → Bool) (t : Nat) : Nat :=
  match lastPulse input t with
  | none => 0
  | some clock => delay + clock + 1 - t

def syncDelaySpec (delay : Nat) (input : Nat → Bool) (t : Nat) : Bool :=
  if delay = 0 then input t
  else match lastPulse input t with
    | none => false
    | some clock => decide (t = clock + delay)

theorem countdown_history_contract (delay : Nat) (input : Nat → Bool) (t : Nat) :
    countdownRun delay input t = countdownHistory delay input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases hi : input t with
    | true => simp [countdownRun, countdownStep, countdownHistory, lastPulse, hi]
    | false =>
      simp only [countdownRun, countdownStep, hi, Bool.false_eq_true, ite_false, ih]
      unfold countdownHistory
      simp only [lastPulse, hi, Bool.false_eq_true, ite_false]
      cases hl : lastPulse input t with
      | none => rfl
      | some clock => simp only; omega

theorem lastPulse_before (input : Nat → Bool) (t clock : Nat)
    (h : lastPulse input t = some clock) : clock < t := by
  induction t with
  | zero => simp [lastPulse] at h
  | succ t ih =>
    cases hi : input t with
    | true => simp [lastPulse, hi] at h; omega
    | false =>
      have hp : lastPulse input t = some clock := by simpa [lastPulse, hi] using h
      have := ih hp
      omega

theorem syncDelay_contract (delay : Nat) (input : Nat → Bool) (t : Nat) :
    syncDelay delay input t = syncDelaySpec delay input t := by
  by_cases hd : delay = 0
  · simp [syncDelay, syncDelaySpec, hd]
  · simp only [syncDelay, syncDelaySpec, hd, ite_false, countdown_history_contract]
    unfold countdownHistory
    cases hl : lastPulse input t with
    | none => rfl
    | some clock =>
      have he : delay + clock + 1 - t = 1 ↔ t = clock + delay := by omega
      simp only [he]

theorem countdown_bound (delay : Nat) (input : Nat → Bool) (t : Nat) :
    countdownRun delay input t ≤ delay := by
  induction t with
  | zero => simp [countdownRun]
  | succ t ih =>
    cases hi : input t <;> simp [countdownRun, countdownStep, hi] <;> omega

def syncCounterWidth (delay : Nat) : Nat := max 2 (ceilLog2 (delay + 1))

def finiteCountdownStep (width delay count : Nat) (input : Bool) : Nat :=
  if input then delay % 2 ^ width
  else if count = 0 then 0 else (count - 1) % 2 ^ width

def finiteCountdownRun (width delay : Nat) (input : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => finiteCountdownStep width delay
      (finiteCountdownRun width delay input t) (input t)

theorem bounded_counter_step (width delay count : Nat) (input : Bool)
    (hfit : delay < 2 ^ width) (hbound : count ≤ delay) :
    finiteCountdownStep width delay count input = countdownStep delay count input := by
  cases input with
  | true => simp [finiteCountdownStep, countdownStep, Nat.mod_eq_of_lt hfit]
  | false =>
    have hc : count - 1 < 2 ^ width := by omega
    by_cases hz : count = 0 <;>
      simp [finiteCountdownStep, countdownStep, hz, Nat.mod_eq_of_lt hc]

theorem finite_counter_refinement (width delay : Nat) (input : Nat → Bool)
    (hfit : delay < 2 ^ width) (t : Nat) :
    finiteCountdownRun width delay input t = countdownRun delay input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [finiteCountdownRun, countdownRun, ih]
    exact bounded_counter_step width delay _ (input t) hfit (countdown_bound delay input t)

theorem sync_counter_fits (delay : Nat) :
    delay < 2 ^ syncCounterWidth delay := by
  by_cases hz : delay = 0
  · subst delay
    decide
  · have h : ceilLog2 (delay + 1) = delay.log2 + 1 := by
      simp [ceilLog2, hz]
    unfold syncCounterWidth
    rw [h]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))

theorem stage_sync_finite_refinement (s delay : Nat) (_h : delay ∈ syncDelays s)
    (input : Nat → Bool) (t : Nat) :
    finiteCountdownRun (syncCounterWidth delay) delay input t =
      countdownRun delay input t :=
  finite_counter_refinement _ _ _ (sync_counter_fits delay) t

theorem countdownRun_prefix (delay : Nat) (input other : Nat → Bool) (t : Nat)
    (same : ∀ k, k < t → input k = other k) :
    countdownRun delay input t = countdownRun delay other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : ∀ k, k < t → input k = other k := fun k hk => same k (by omega)
    simp only [countdownRun, ih hp, same t (by omega)]

/-- The non-strict observation horizon also covers the zero-delay source
bypass, whose output observes the current input directly. -/
theorem syncDelay_prefix (delay : Nat) (input other : Nat → Bool) (t : Nat)
    (same : ∀ k, k ≤ t → input k = other k) :
    syncDelay delay input t = syncDelay delay other t := by
  by_cases hd : delay = 0
  · simpa only [syncDelay, hd, ite_true] using same t (Nat.le_refl t)
  · simp only [syncDelay, hd, ite_false]
    rw [countdownRun_prefix delay input other t (fun k hk => same k (by omega))]

theorem syncDelay_positive_prefix (delay : Nat) (input other : Nat → Bool) (t : Nat)
    (hd : 0 < delay) (same : ∀ k, k < t → input k = other k) :
    syncDelay delay input t = syncDelay delay other t := by
  have hz : delay ≠ 0 := by omega
  simp only [syncDelay, hz, ite_false]
  rw [countdownRun_prefix delay input other t same]

def syncCascade : List Nat → (Nat → Bool) → Nat → Bool
  | [], input => input
  | d :: rest, input => syncCascade rest (syncDelay d input)

def syncCascadeSpec : List Nat → (Nat → Bool) → Nat → Bool
  | [], input => input
  | d :: rest, input => syncCascadeSpec rest (syncDelaySpec d input)

theorem syncCascade_contract (delays : List Nat) (input : Nat → Bool) :
    syncCascade delays input = syncCascadeSpec delays input := by
  induction delays generalizing input with
  | nil => rfl
  | cons d rest ih =>
    simp only [syncCascade, syncCascadeSpec]
    rw [ih]
    have h : syncDelay d input = syncDelaySpec d input :=
      funext (syncDelay_contract d input)
    rw [h]

theorem syncCascade_prefix (delays : List Nat) (input other : Nat → Bool) (t : Nat)
    (same : ∀ k, k ≤ t → input k = other k) :
    syncCascade delays input t = syncCascade delays other t := by
  induction delays generalizing input other with
  | nil => exact same t (Nat.le_refl t)
  | cons d rest ih =>
    change syncCascade rest (syncDelay d input) t = syncCascade rest (syncDelay d other) t
    apply ih
    intro k hk
    exact syncDelay_prefix d input other k (fun j hj => same j (by omega))

def syncOutput (s : Nat) (input : Nat → Bool) : Nat → Bool := syncCascade (syncDelays s) input
def syncContract (s : Nat) (input : Nat → Bool) : Nat → Bool := syncCascadeSpec (syncDelays s) input

theorem sync_full_contract (s : Nat) (input : Nat → Bool) (t : Nat) :
    syncOutput s input t = syncContract s input t :=
  congrFun (syncCascade_contract (syncDelays s) input) t

theorem sync_history_exact (s : Nat) (input : Nat → Bool) :
    syncOutput s input = syncCascadeSpec [7,2,s+3,1,2] input :=
  syncCascade_contract _ _

theorem syncOutput_prefix (s : Nat) (input other : Nat → Bool) (t : Nat)
    (same : ∀ k, k ≤ t → input k = other k) :
    syncOutput s input t = syncOutput s other t :=
  syncCascade_prefix (syncDelays s) input other t same

/-- Every actual source sync path begins with the positive seven-clock
counter, so an output at t is independent of all inputs at or after t. -/
theorem syncOutput_strict_prefix (s : Nat) (input other : Nat → Bool) (t : Nat)
    (same : ∀ k, k < t → input k = other k) :
    syncOutput s input t = syncOutput s other t := by
  change syncCascade [2, s + 3, 1, 2] (syncDelay 7 input) t =
    syncCascade [2, s + 3, 1, 2] (syncDelay 7 other) t
  apply syncCascade_prefix
  intro k hk
  apply syncDelay_positive_prefix 7 input other k (by decide)
  intro j hj
  exact same j (by omega)

def pulseAt (clock : Nat) (t : Nat) : Bool := decide (t = clock)

theorem lastPulse_singleton (clock t : Nat) :
    lastPulse (pulseAt clock) t = if clock < t then some clock else none := by
  induction t with
  | zero => simp [lastPulse]
  | succ t ih =>
    rw [lastPulse, ih]
    by_cases ht : t = clock
    · simp [pulseAt, ht]
    · have hi : pulseAt clock t = false := by simp [pulseAt, ht]
      simp only [hi, Bool.false_eq_true, ite_false]
      by_cases hc : clock < t
      · simp [hc, show clock < t + 1 by omega]
      · simp [hc, show ¬ clock < t + 1 by omega]

theorem syncDelay_singleton (delay clock t : Nat) :
    syncDelay delay (pulseAt clock) t = pulseAt (clock + delay) t := by
  rw [syncDelay_contract]
  by_cases hd : delay = 0
  · simp [syncDelaySpec, hd]
  · simp only [syncDelaySpec, hd, ite_false, lastPulse_singleton]
    by_cases hc : clock < t
    · simp [hc, pulseAt]
    · have he : t ≠ clock + delay := by omega
      simp [hc, pulseAt, he]

theorem syncCascade_singleton (delays : List Nat) (clock : Nat) :
    syncCascade delays (pulseAt clock) = pulseAt (clock + delays.sum) := by
  induction delays generalizing clock with
  | nil => simp [syncCascade]
  | cons d rest ih =>
    simp only [syncCascade]
    rw [funext (syncDelay_singleton d clock), ih]
    simp [Nat.add_assoc]

/-- Input-side isolated-pulse service gives exact production at every clock,
including startup, silence before delivery, and the final drain event. -/
theorem isolated_sync_delivery (s : Nat) (clock t : Nat) :
    syncOutput s (pulseAt clock) t = decide (t = clock + (s + 15)) := by
  change syncCascade (syncDelays s) (pulseAt clock) t = pulseAt (clock + (s + 15)) t
  rw [syncCascade_singleton, (stage_latencies s).2.2.2.2.2.2]

theorem countdown_silent (delay t : Nat) :
    countdownRun delay (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [countdownRun, countdownStep, ih]

theorem syncDelay_silent (delay : Nat) :
    syncDelay delay (fun _ => false) = (fun _ => false) := by
  funext t
  simp [syncDelay, countdown_silent]

theorem syncCascade_silent (delays : List Nat) :
    syncCascade delays (fun _ => false) = (fun _ => false) := by
  induction delays with
  | nil => rfl
  | cons d rest ih => simp [syncCascade, syncDelay_silent, ih]

theorem repeated_input_reloads (delay t : Nat) :
    countdownRun delay (fun _ => true) (t + 1) = delay := by
  simp [countdownRun, countdownStep]

theorem syncDelay_retrigger_suppression (delay : Nat) (hd : 1 < delay) :
    syncDelay delay (fun _ => true) = (fun _ => false) := by
  funext t
  have hz : delay ≠ 0 := by omega
  cases t with
  | zero => simp [syncDelay, hz, countdownRun]
  | succ t =>
    simp [syncDelay, hz, repeated_input_reloads, show delay ≠ 1 by omega]

/-- A preserved source counterexample: a pulse on every clock continually
reloads the first counter, so no sync output is produced at any clock. -/
theorem repeated_sync_is_dropped (s : Nat) (t : Nat) :
    syncOutput s (fun _ => true) t = false := by
  have h7 : syncDelay 7 (fun _ => true) = (fun _ => false) :=
    syncDelay_retrigger_suppression 7 (by decide)
  simp only [syncOutput, syncDelays, syncCascade]
  rw [h7]
  simp only [syncDelay_silent]

theorem nearby_sync_retrigger_discriminator :
    syncDelay 7 (fun t => decide (t = 0 ∨ t = 1)) 7 = false ∧
    syncDelay 7 (fun t => decide (t = 0 ∨ t = 1)) 8 = true := by decide

end Casper.Blocks.FineDelayFstopProgCordic

/-! Evaluated MATLAB mask values. Dimensions are MATLAB size vectors in
canonical form (at least two dimensions, no trailing singleton beyond two).
The adapter supplies well-formed column-major arrays and legal class values.
A real entry has imaginary component zero. Complex storage is observable to
validateattributes(...,'real'), but is immaterial to equality of entries. -/
namespace Casper.Blocks.FineDelayFstopProgCordic.Mask

inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32
  | int64 | uint64 | logical | char
  deriving DecidableEq

inductive Part where
  | finite (x : Rat)
  | nan | posInf | negInf
  deriving DecidableEq

abbrev Number := Part × Part

def real (x : Rat) : Number := (.finite x, .finite 0)

inductive Value where
  | array (cls : Class) (dims : List Nat) (complex : Bool) (entries : List Number)
  | cell (dims : List Nat) (items : Value)
  | cons (item rest : Value)
  | nil
  deriving DecidableEq

def scalar (c : Class) (x : Rat) : Value := .array c [1,1] false [real x]
def double (x : Rat) : Value := scalar .double x
def missing : Value := .array .double [1,1] false [(.nan, .finite 0)]

def units (ch : Char) : List Nat :=
  if ch.toNat < 65536 then [ch.toNat]
  else [55296 + (ch.toNat - 65536) / 1024, 56320 + (ch.toNat - 65536) % 1024]

def utf16 (s : String) : List Nat := s.toList.flatMap units

def rowShape (n : Nat) : List Nat := [if n = 0 then 0 else 1, n]
def text (s : String) : Value :=
  .array .char (rowShape (utf16 s).length) false ((utf16 s).map fun (n : Nat) => real n)

def cellRow (xs : List Value) : Value :=
  .cell (rowShape xs.length) (xs.foldr Value.cons .nil)

/-- The typed mode retains every class tag, including those of cell members. -/
def normalize (typed : Bool) : Value → Value
  | .array cls shape _ xs => .array (if typed then cls else .double) shape false xs
  | .cell shape xs => .cell shape (normalize typed xs)
  | .cons x xs => .cons (normalize typed x) (normalize typed xs)
  | .nil => .nil

def hasNaN : Value → Bool
  | .array _ _ _ xs => xs.any (fun z => z.1 == .nan || z.2 == .nan)
  | .cell _ xs => hasNaN xs
  | .cons x xs => hasNaN x || hasNaN xs
  | .nil => false

def isequaln (x y : Value) := decide (normalize false x = normalize false y)
def isequal (x y : Value) := isequaln x y && !hasNaN x && !hasNaN y
def sameValues (x y : Value) := decide (normalize true x = normalize true y)

theorem arrays_exact (a b : Class) (d e : List Nat) (p q : Bool) (x y : List Number) :
    let u := Value.array a d p x
    let v := Value.array b e q y
    (isequaln u v = true ↔ d = e ∧ x = y) ∧
    (sameValues u v = true ↔ a = b ∧ d = e ∧ x = y) ∧
    (isequal u v = true ↔ d = e ∧ x = y ∧
      (∀ z ∈ x, z.1 ≠ .nan ∧ z.2 ≠ .nan)) := by
  simp [isequaln, sameValues, normalize, isequal, hasNaN]
  grind

theorem normalized_spine (mode : Bool) (xs : List Value) :
    normalize mode (xs.foldr Value.cons .nil) =
      (xs.map (normalize mode)).foldr Value.cons .nil := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [normalize, ih]

theorem cells_exact (mode : Bool) (d e : List Nat) (xs ys : List Value) :
    normalize mode (.cell d (xs.foldr Value.cons .nil)) =
      normalize mode (.cell e (ys.foldr Value.cons .nil)) ↔
      d = e ∧ xs.map (normalize mode) = ys.map (normalize mode) := by
  have spine (us vs : List Value) :
      us.foldr Value.cons .nil = vs.foldr Value.cons .nil ↔ us = vs := by
    induction us generalizing vs with
    | nil => cases vs <;> simp
    | cons x xs ih => cases vs <;> simp [ih]
  simp only [normalize, normalized_spine, Value.cell.injEq, spine]

theorem cell_nan_iff (d : List Nat) (xs : List Value) :
    hasNaN (.cell d (xs.foldr Value.cons .nil)) = true ↔ ∃ v ∈ xs, hasNaN v = true := by
  simp only [hasNaN]
  induction xs with
  | nil => simp [hasNaN]
  | cons x xs ih => simp [hasNaN, ih]

theorem utf16_exact (s : String) (ch : Char) :
    text s = .array .char [if (utf16 s).length = 0 then 0 else 1, (utf16 s).length]
      false ((utf16 s).map (fun (n : Nat) => (.finite n, .finite 0))) ∧
    utf16 (String.singleton ch) =
      (if ch.toNat < 0x10000 then [ch.toNat] else
       [0xd800 + (ch.toNat - 0x10000) / 0x400, 0xdc00 + (ch.toNat - 0x10000) % 0x400]) := by
  exact ⟨rfl, by simp [utf16, units]⟩

theorem comparison_examples :
    utf16 "A😀Ł" = [65,55357,56832,321] ∧
    isequal (text "😀") (.array .uint16 [1,2] false [real 55357, real 56832]) = true ∧
    isequal (text "\x01") (scalar .logical 1) = true ∧
    isequal (scalar .single 3) (.array .int16 [1,1] true [real 3]) = true ∧
    isequaln (cellRow [missing]) (cellRow [missing]) = true ∧
    isequal (cellRow [missing]) (cellRow [missing]) = false ∧
    sameValues (cellRow [missing]) (cellRow [missing]) = true ∧
    sameValues (double 3) (.array .double [1,1] true [real 3]) = true ∧
    isequal (text "") (.array .uint8 [0,0] false []) = true ∧
    isequaln (text "") (.array .char [0,2] false []) = false ∧
    sameValues (.cell [0,2] .nil) (.cell [2,0] .nil) = false := by decide

/-- Well-formed name/value sequences use the defaults constructor for
each nested defaults table. The key retains the original order and duplicates. -/
inductive Args where
  | nil
  | arg (name : String) (value : Value) (rest : Args)
  | defaults (values rest : Args)

def keyItems : Args → List Value
  | .nil => []
  | .arg k v rest => text k :: v :: keyItems rest
  | .defaults values rest => text "defaults" :: cellRow (keyItems values) :: keyItems rest

def pairs : Args → List (String × Value)
  | .nil => []
  | .arg k v rest => (k,v) :: pairs rest
  | .defaults values rest => ("defaults", cellRow (keyItems values)) :: pairs rest

def direct (name : String) : Args → Option Value
  | .nil => none
  | .arg k v rest => if name == k then some v else direct name rest
  | .defaults values rest =>
    if name == "defaults" then some (cellRow (keyItems values)) else direct name rest

def getVar (name : String) : Args → Value
  | .nil => missing
  | .arg k v rest => if name == k then v else getVar name rest
  | .defaults values rest =>
    if name == "defaults" then cellRow (keyItems values)
    else (direct name rest).getD (getVar name values)

def fallback (name : String) : Args → Value
  | .nil => missing
  | .arg _ _ rest => fallback name rest
  | .defaults values _ => getVar name values

theorem direct_first (name : String) (args : Args) :
    direct name args = (pairs args).lookup name := by
  induction args with
  | nil => rfl
  | arg k v rest ih => simp [direct, pairs, List.lookup, ih] <;> grind
  | defaults values rest _ ih => simp [direct, pairs, List.lookup, ih] <;> grind

theorem lookup_full (name : String) (args : Args) :
    getVar name args = ((pairs args).lookup name).getD (fallback name args) := by
  rw [← direct_first]
  induction args with
  | nil => rfl
  | arg k v rest ih => by_cases h : name = k <;> simp [direct, fallback, getVar, h, ih]
  | defaults values rest _ _ =>
    by_cases h : name = "defaults" <;> simp [direct, fallback, getVar, h]

theorem recursive_defaults (name : String) (values rest : Args) (h : name ≠ "defaults") :
    getVar name (.defaults values rest) =
      ((pairs rest).lookup name).getD (getVar name values) := by
  simp [getVar, h, direct_first]

theorem lookup_examples (x y : Value) :
    let nested := Args.defaults (.arg "fft_len" x .nil) .nil
    getVar "fft_len" (.arg "note" (text "fft_len") (.defaults nested
      (.arg "fft_len" y (.arg "fft_len" x .nil)))) = y ∧
    getVar "fft_len" (.arg "note" (text "fft_len") (.defaults nested
      (.defaults (.arg "fft_len" y .nil) .nil))) = x ∧
    getVar "defaults" (.defaults nested .nil) = cellRow (keyItems nested) ∧
    getVar "FFT_len" nested = missing := ⟨rfl, rfl, rfl, rfl⟩

structure Saved where
  version : Option Value
  hash : Option Nat
  snapshot : Option Value
  parameters : List (String × Value)
  parametersIsStruct : Bool

abbrev Hash := Value → Nat

def sameState (hash : Hash) (old : Saved) (key : Value) : Bool :=
  old.version.any (fun v => isequal v (double 3)) &&
  old.hash == some (hash key) && old.snapshot.any (sameValues key)

theorem cache_hit_iff (hash : Hash) (old : Saved) (key : Value) :
    sameState hash old key = true ↔
      (∃ cls p, old.version = some (.array cls [1,1] p [real 3])) ∧
      old.hash = some (hash key) ∧
      ∃ saved, old.snapshot = some saved ∧ normalize true key = normalize true saved := by
  cases old with
  | mk version state snapshot parameters _ =>
    simp only [sameState, Bool.and_eq_true, beq_iff_eq, and_assoc]
    apply and_congr
    · cases version with
      | none => simp
      | some v =>
        cases v <;> simp [isequal, isequaln, normalize, double, scalar, hasNaN]
        all_goals simp [real]; grind
    · apply and_congr_right
      intro _
      cases snapshot <;> simp [sameValues]

theorem collision_rejected (hash : Hash) (old : Saved) (key : Value)
    (changed : ∀ saved, old.snapshot = some saved → normalize true key ≠ normalize true saved) :
    sameState hash old key = false := by
  rw [Bool.eq_false_iff, ne_eq, cache_hit_iff]
  rintro ⟨_, _, saved, hs, he⟩
  exact changed saved hs he

def fields : List (String × Value) → List (String × Value)
  | [] => []
  | (k,v) :: rest =>
    let tail := fields rest
    (k, (tail.lookup k).getD v) :: tail.filter (fun p => p.1 != k)

def saveState (hash : Hash) (library : Bool) (args : Args) : Saved :=
  let key := cellRow (keyItems args)
  if library then ⟨none, none, none, fields (pairs args), !(pairs args).isEmpty⟩
  else ⟨some (double 3), some (hash key), some key, fields (pairs args), !(pairs args).isEmpty⟩

theorem save_exact (hash : Hash) (args : Args) :
    let key := cellRow (keyItems args)
    (saveState hash false args).version = some (.array .double [1,1] false [real 3]) ∧
    (saveState hash false args).hash = some (hash key) ∧
    (saveState hash false args).snapshot = some key ∧
    (saveState hash false args).parameters = fields (pairs args) ∧
    (saveState hash true args).version = none ∧
    (saveState hash true args).hash = none ∧
    (saveState hash true args).snapshot = none ∧
    (saveState hash true args).parameters = fields (pairs args) ∧
    sameState hash (saveState hash false args) key = true ∧
    sameState hash (saveState hash true args) key = false := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  exact (cache_hit_iff ..).mpr ⟨⟨.double,false,rfl⟩,rfl,_,rfl,rfl⟩

theorem row_shapes (x : Value) (xs : List Value) :
    cellRow [] = .cell [0,0] .nil ∧
    cellRow (x :: xs) = .cell [1, xs.length + 1] (.cons x (xs.foldr Value.cons .nil)) :=
  ⟨rfl, rfl⟩

theorem cell_snapshot_iff (d e : List Nat) (xs ys : List Value) :
    sameValues (.cell d (xs.foldr Value.cons .nil)) (.cell e (ys.foldr Value.cons .nil)) = true ↔
      d = e ∧ xs.map (normalize true) = ys.map (normalize true) := by
  rw [sameValues, decide_eq_true_eq, cells_exact]

theorem nested_collision (h : Hash) (before after : List Value) (x y : Value)
    (diff : normalize true x ≠ normalize true y) :
    let a := Args.arg "v" (cellRow (before ++ x :: after)) .nil
    let b := Args.arg "v" (cellRow (before ++ y :: after)) .nil
    sameState h (saveState h false a) (cellRow (keyItems b)) = false := by
  apply collision_rejected
  intro saved hs he
  cases hs
  simp only [cellRow, keyItems, cells_exact, List.map_cons, List.cons.injEq] at he
  have pair := he.2.2.1
  have entries := pair.2
  simp at entries
  exact diff entries.symm

theorem duplicate_names (v w : Value) :
    getVar "stages" (.arg "stages" v (.arg "stages" w .nil)) = v ∧
    fields (pairs (.arg "stages" v (.arg "stages" w .nil))) = [("stages",w)] :=
  ⟨rfl, rfl⟩

/-- Companion helper. The parent calls same_state directly, so the
extra struct-field checks here do not affect its disposition. -/
def topClass : Value → Option Class
  | .array c _ _ _ => some c
  | _ => none

def sameStateExact (hash : Hash) (old : Saved) (args : Args) : Bool :=
  sameState hash old (cellRow (keyItems args)) &&
  old.parametersIsStruct && old.parameters.length == (pairs args).length &&
  (pairs args).all fun (k,v) => (old.parameters.lookup k).any fun w =>
    topClass w == topClass v && isequaln w v

theorem exact_helper_iff (hash : Hash) (old : Saved) (args : Args) :
    sameStateExact hash old args = true ↔
    sameState hash old (cellRow (keyItems args)) = true ∧
    old.parametersIsStruct = true ∧ old.parameters.length = (pairs args).length ∧
    ∀ k v, (k,v) ∈ pairs args → ∃ w, old.parameters.lookup k = some w ∧
      topClass w = topClass v ∧ normalize false w = normalize false v := by
  simp [sameStateExact, List.all_eq_true, Option.any_eq_true, isequaln, and_assoc]

/-- Array class tags are independent of storage, shape and entries. -/
theorem array_class_exact (a b : Class) (d e : List Nat) (p q : Bool) (x y : List Number) :
    topClass (.array a d p x) = some a ∧
    (topClass (.array a d p x) = topClass (.array b e q y) ↔ a = b) := by
  simp [topClass]

/-- A mismatched field alone rules out a companion hit, even when
the snapshot matches and isequaln would accept the two arrays. -/
theorem exact_helper_class_mismatch (h : Hash) (old : Saved) (args : Args) (k : String)
    (a b : Class) (d e : List Nat) (p q : Bool) (x y : List Number)
    (requested : (k, .array a d p x) ∈ pairs args)
    (saved : old.parameters.lookup k = some (.array b e q y)) (different : a ≠ b) :
    sameStateExact h old args = false := by
  rw [Bool.eq_false_iff, ne_eq, exact_helper_iff]
  rintro ⟨_, _, _, fieldsOK⟩
  obtain ⟨w, hw, hc, _⟩ := fieldsOK k _ requested
  rw [saved] at hw
  cases hw
  exact different ((array_class_exact a b d e p q x y).2.mp hc.symm)

theorem missing_parameters_miss (h : Hash) (old : Saved) (a : Args)
    (bad : old.parametersIsStruct = false) : sameStateExact h old a = false := by
  simp [sameStateExact, bad]

structure Inputs where
  lanes : Value
  fft : Value
  bits : Value
  theta : Value
  point : Value
  stages : Value
  cycles : Value
  period : Value

def defaults : Args :=
  .arg "n_input" (double 2) (.arg "fft_len" (double 1024)
  (.arg "fft_bits" (double 18) (.arg "theta_bits" (double 20)
  (.arg "theta_binary_bits" (double 17) (.arg "stages" (double 9)
  (.arg "fft_cycle_bits" (double 17) (.arg "sync_period" (double 134217728)
  (.arg "block_version" (double 2) .nil))))))))

def callback (m : Inputs) : Args :=
  .arg "n_input" m.lanes (.arg "fft_len" m.fft (.arg "fft_bits" m.bits
  (.arg "theta_bits" m.theta (.arg "theta_binary_bits" m.point
  (.arg "stages" m.stages (.arg "fft_cycle_bits" m.cycles
  (.arg "sync_period" m.period .nil)))))))

def arguments (a : Args) := Args.defaults defaults a
def key (a : Args) := cellRow (keyItems (arguments a))

theorem parent_parameter_struct (h : Hash) (library : Bool) (a : Args) :
    (saveState h library (arguments a)).parametersIsStruct = true := by
  cases library <;> rfl

def resolve (a : Args) : Inputs :=
  let read := fun k => getVar k (arguments a)
  ⟨read "n_input", read "fft_len", read "fft_bits", read "theta_bits",
   read "theta_binary_bits", read "stages", read "fft_cycle_bits", read "sync_period"⟩

theorem defaults_exact :
    keyItems defaults = [text "n_input", double 2, text "fft_len", double 1024,
      text "fft_bits", double 18, text "theta_bits", double 20, text "theta_binary_bits",
      double 17, text "stages", double 9, text "fft_cycle_bits", double 17,
      text "sync_period", double 134217728, text "block_version", double 2] ∧
    resolve .nil = ⟨double 2, double 1024, double 18, double 20, double 17, double 9,
      double 17, double 134217728⟩ := ⟨rfl, rfl⟩

theorem resolved_arguments (a : Args) :
    let v := fun (k : String) (n : Rat) => ((pairs a).lookup k).getD (double n)
    resolve a = ⟨v "n_input" 2, v "fft_len" 1024, v "fft_bits" 18, v "theta_bits" 20,
      v "theta_binary_bits" 17, v "stages" 9, v "fft_cycle_bits" 17, v "sync_period" 134217728⟩ ∧
    key a = cellRow (text "defaults" :: cellRow (keyItems defaults) :: keyItems a) := by
  refine ⟨?_, rfl⟩
  simp only [resolve, ← direct_first]
  rfl

theorem callback_exact (m : Inputs) :
    resolve (callback m) = m ∧
    key (callback m) = cellRow [text "defaults", cellRow (keyItems defaults),
      text "n_input", m.lanes, text "fft_len", m.fft, text "fft_bits", m.bits,
      text "theta_bits", m.theta, text "theta_binary_bits", m.point, text "stages", m.stages,
      text "fft_cycle_bits", m.cycles, text "sync_period", m.period] := ⟨rfl, rfl⟩

/-- Zero denotes failure. Logical scalars have entries 0 or 1. No flintmax
bound is imposed on the two independently positive cycle and stage inputs. -/
def magnitude : Value → Nat
  | .array cls [1,1] false [(.finite x, .finite y)] =>
    if cls != .char && x.den == 1 && y == 0 then x.num.toNat else 0
  | _ => 0

theorem magnitude_exact (v : Value) :
    0 < magnitude v ↔ ∃ c x, v = scalar c x ∧ c ≠ .char ∧ x.den = 1 ∧ 0 < x.num := by
  constructor
  · intro h
    unfold magnitude at h
    split at h
    · rename_i c x y
      split at h
      · rename_i g
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at g
        rw [g.2]
        exact ⟨c,x,rfl,g.1.1,g.1.2,by omega⟩
      · omega
    · omega
  · rintro ⟨c,x,rfl,hc,hd,hx⟩
    simp [scalar, real, magnitude, hc, hd, hx]

theorem scalar_exact (c : Class) (x : Rat) :
    scalar c x = .array c [1,1] false [(.finite x, .finite 0)] ∧
    double x = .array .double [1,1] false [(.finite x, .finite 0)] ∧
    magnitude (scalar c x) = (if c = .char ∨ x.den ≠ 1 then 0 else x.num.toNat) := by
  refine ⟨rfl, rfl, ?_⟩
  by_cases hc : c = .char <;> by_cases hd : x.den = 1 <;>
    simp [magnitude, scalar, real, hc, hd]

/-- A successful read returns the represented integer itself. -/
theorem validated_number (v : Value) (n : Nat) (hn : 0 < n) :
    magnitude v = n ↔ ∃ c x, v = scalar c x ∧ c ≠ .char ∧ x.den = 1 ∧ x.num = n := by
  constructor
  · intro h
    obtain ⟨c,x,rfl,hc,hd,hx⟩ := (magnitude_exact _).mp (h.symm ▸ hn)
    rw [(scalar_exact ..).2.2, ite_eq_right (by simp [hc,hd])] at h
    exact ⟨c,x,rfl,hc,hd,by omega⟩
  · rintro ⟨c,x,rfl,hc,hd,hx⟩
    simp [(scalar_exact ..).2.2, hc, hd, hx]

def evaluatedValues (m : Inputs) : List Value :=
  [m.lanes, m.fft, m.bits, m.theta, m.point, m.stages, m.cycles, m.period]

theorem callback_snapshot_iff (m n : Inputs) :
    sameValues (key (callback m)) (key (callback n)) = true ↔
      (evaluatedValues m).map (normalize true) = (evaluatedValues n).map (normalize true) := by
  rw [(callback_exact m).2, (callback_exact n).2]
  simp only [cellRow, cell_snapshot_iff, evaluatedValues, List.map_cons, List.cons.injEq,
    List.length_cons, List.length_nil, true_and, and_true, List.map_nil]

def valid (m : Inputs) : Bool :=
  Casper.FringeSubBlk.validateGeometry (magnitude m.lanes) (magnitude m.fft)
    (magnitude m.cycles) (some (magnitude m.stages))

def Admitted (m : Inputs) : Prop :=
  magnitude m.lanes = 2 ∧ 0 < magnitude m.cycles ∧ 0 < magnitude m.stages ∧
  4 ≤ magnitude m.fft ∧ magnitude m.fft ≤ 9007199254740992 ∧
  ∃ k : Nat, magnitude m.fft = 2 ^ k

theorem validation_iff (m : Inputs) : valid m = true ↔ Admitted m :=
  Casper.FringeSubBlk.cordic_geometry_iff _ _ _ (magnitude m.stages)

/-- Round a positive integer to the nearest binary64 significand, ties to even.
Inputs are evaluated representable MATLAB values. Only integer classes can
supply unrounded values beyond flintmax. -/
def asDouble (n : Nat) : Nat :=
  if n ≤ 2 ^ 53 then n else
    let step := 2 ^ (n.log2 - 52)
    let q := n / step
    let twice := 2 * (n % step)
    if twice < step ∨ (twice = step ∧ q % 2 = 0) then q * step else (q + 1) * step

structure Settings where
  lanes : Nat
  fft : Nat
  bits : Value
  theta : Value
  point : Value
  stages : Nat
  cycles : Nat
  period : Value

def validated (m : Inputs) : Settings :=
  ⟨asDouble (magnitude m.lanes), asDouble (magnitude m.fft), m.bits, m.theta, m.point,
   asDouble (magnitude m.stages), asDouble (magnitude m.cycles), m.period⟩

theorem validated_exact (m : Inputs) (h : Admitted m) :
    validated m = ⟨2, magnitude m.fft, m.bits, m.theta, m.point,
      asDouble (magnitude m.stages), asDouble (magnitude m.cycles), m.period⟩ := by
  have hf : magnitude m.fft ≤ 2 ^ 53 := h.2.2.2.2.1
  unfold validated
  rw [h.1, show asDouble (magnitude m.fft) = magnitude m.fft by simp [asDouble, hf]]
  rfl

theorem double_rounding (n : Nat) :
    (n ≤ 9007199254740992 → asDouble n = n) ∧
    (9007199254740992 < n →
      let step := 2 ^ (n.log2 - 52)
      let quotient := n / step
      let up := step < 2 * (n % step) ∨
        (step = 2 * (n % step) ∧ quotient % 2 = 1)
      asDouble n = (if up then quotient + 1 else quotient) * step) := by
  constructor
  · intro h
    exact ite_eq_left h
  · intro h
    unfold asDouble
    simp only [ite_eq_right (show ¬n ≤ 2^53 by omega)]
    split <;> split <;> first | rfl | omega

theorem geometry_boundaries :
    let m := resolve .nil
    valid m = true ∧ valid {m with lanes := double 1} = false ∧
    valid {m with fft := double 2} = false ∧ valid {m with fft := double 6} = false ∧
    valid {m with fft := double (2^53)} = true ∧ valid {m with fft := double (2^54)} = false ∧
    valid {m with cycles := scalar .logical 1, stages := scalar .uint64 (2^54)} = true ∧
    valid {m with cycles := double 0} = false ∧ valid {m with stages := double ⟨3,2,by decide,by decide⟩} = false ∧
    valid {m with stages := .array .double [1,1] true [real 9]} = false ∧
    valid {m with stages := text "9"} = false ∧ valid {m with fft := missing} = false ∧
    asDouble 9007199254740993 = 9007199254740992 ∧
    asDouble 9007199254740995 = 9007199254740996 := by decide

def isEmpty : Value → Bool
  | .array _ d _ _ | .cell d _ => d.contains 0
  | _ => false

/-- For evaluated parameters with a nonempty expression, the caller supplies
whether re-evaluation returned an empty value successfully. Other names
pass this check. The evaluation itself is a MATLAB environment operation. -/
structure Context where
  maskType : String
  active : List Nat
  handle : Nat
  emptyOK : String → Bool
  hash : Hash
  old : Saved
  library : Bool
  firstDelay : Option String

def checkEmpty (ctx : Context) (a : Args) : Bool :=
  (pairs (arguments a)).all fun (k,v) => !isEmpty v || ctx.emptyOK k

theorem empty_shapes (c : Class) (d : List Nat) (p : Bool) (xs : List Number) (v : Value) :
    (isEmpty (.array c d p xs) = true ↔ 0 ∈ d) ∧
    (isEmpty (.cell d v) = true ↔ 0 ∈ d) := by simp [isEmpty]

theorem empty_validation (ctx : Context) (a : Args) :
    checkEmpty ctx a = true ↔
      ∀ k v, (k,v) ∈ pairs (arguments a) → isEmpty v = true → ctx.emptyOK k = true := by
  simp [checkEmpty, List.all_eq_true]
  grind

inductive Disposition where
  | geometryError | maskMismatch | reentrant | emptyError | cachedNoop
  | redraw (settings : Settings) (warn : Bool)

def plan (ctx : Context) (a : Args) : Disposition :=
  let m := resolve a
  if !valid m then .geometryError
  else
    let params := validated m
    if ctx.maskType != "finedelay_fstop_prog_cordic" then .maskMismatch
    else if ctx.active.contains ctx.handle then .reentrant
    else if !checkEmpty ctx a then .emptyError
    else if sameState ctx.hash ctx.old (key a) then .cachedNoop
    else .redraw params (params.stages != 9 && ctx.firstDelay == some "22")

theorem validation_before_cache (ctx : Context) (a : Args) :
    plan ctx a = .geometryError ↔ ¬ Admitted (resolve a) := by
  rw [← validation_iff]
  simp [plan]
  grind

theorem mask_before_cache (ctx : Context) (a : Args) :
    plan ctx a = .maskMismatch ↔ Admitted (resolve a) ∧
      ctx.maskType ≠ "finedelay_fstop_prog_cordic" := by
  rw [← validation_iff]
  simp [plan]
  grind

theorem reentry_before_cache (ctx : Context) (a : Args) :
    plan ctx a = .reentrant ↔ Admitted (resolve a) ∧
      ctx.maskType = "finedelay_fstop_prog_cordic" ∧ ctx.handle ∈ ctx.active := by
  rw [← validation_iff]
  simp [plan]
  grind

theorem empty_before_cache (ctx : Context) (a : Args) :
    plan ctx a = .emptyError ↔ Admitted (resolve a) ∧
      ctx.maskType = "finedelay_fstop_prog_cordic" ∧ ctx.handle ∉ ctx.active ∧
      checkEmpty ctx a = false := by
  simp [plan, ← validation_iff]
  grind

def Ready (ctx : Context) (a : Args) : Prop :=
  Admitted (resolve a) ∧ ctx.maskType = "finedelay_fstop_prog_cordic" ∧
    ctx.handle ∉ ctx.active ∧ checkEmpty ctx a = true

theorem cache_path_iff (ctx : Context) (a : Args) :
    plan ctx a = .cachedNoop ↔ Ready ctx a ∧
      (∃ cls p, ctx.old.version = some (.array cls [1,1] p [real 3])) ∧
      ctx.old.hash = some (ctx.hash (key a)) ∧
      ∃ saved, ctx.old.snapshot = some saved ∧ normalize true (key a) = normalize true saved := by
  rw [← cache_hit_iff]
  simp [Ready, ← validation_iff, plan]
  grind

theorem redraw_iff (ctx : Context) (a : Args) (p : Settings) (warning : Bool) :
    plan ctx a = .redraw p warning ↔ Ready ctx a ∧
      sameState ctx.hash ctx.old (key a) = false ∧
      p = validated (resolve a) ∧
      warning = decide (p.stages ≠ 9 ∧ ctx.firstDelay = some "22") := by
  simp [Ready, ← validation_iff, plan]
  grind

theorem callback_validation (ctx : Context) (m : Inputs) :
    plan ctx (callback m) = .geometryError ↔ ¬ Admitted m := by
  rw [validation_before_cache, (callback_exact m).1]

theorem legacy_redraw (ctx : Context) (a : Args) (h : Ready ctx a)
    (old : ctx.old.version = none) :
    plan ctx a = .redraw (validated (resolve a))
      (decide ((validated (resolve a)).stages ≠ 9 ∧ ctx.firstDelay = some "22")) := by
  apply (redraw_iff ..).mpr
  exact ⟨h, by simp [sameState, old], rfl, rfl⟩

end Casper.Blocks.FineDelayFstopProgCordic.Mask

/-! Behavioral arguments of the generated drawing. Layout is checked in the
MATLAB stream. Keep num2str inputs symbolic until vendor mask evaluation. -/
namespace Casper.Blocks.FineDelayFstopProgCordic

inductive Parameter where
  | literal (s : String)
  | number (n : Nat)
  | evaluated (v : Mask.Value)
  | doubleMinusOne (v : Mask.Value)
  | ones (n : Nat)

structure Block where
  node : SourceNode
  name : String
  reference : String
  parameters : List (String × Parameter)

def syncBlock (n d : Nat) : Block :=
  let name := "sync_delay" ++ toString n
  ⟨⟨none, name⟩, name, "casper_library_delays/sync_delay", [("DelayLen", .number d)]⟩

def port (name : String) (input : Bool) : Block :=
  ⟨⟨none, name⟩, name, if input then "built-in/Inport" else "built-in/Outport", []⟩

def sharedBlocks (s : Nat) : List Block :=
  [port "sync" true] ++ ((syncDelays s).zipIdx 1).map (fun (d,i) => syncBlock i d) ++
    [port "sync_out" false, port "theta_fract" true, port "en_theta_fs" true,
     port "theta_fs" true, port "fft_fs" true]

def laneBlocks (m : Mask.Settings) (i : Nat) : List Block :=
  let instanceName := fun (n : String) => n ++ toString (i+1)
  let add := fun (kind ref : String) (params : List (String × Parameter)) =>
    Block.mk ⟨some i,kind⟩ (instanceName kind) ref params
  let phase : List (String × Parameter) := [("fft_len",.number m.fft),
    ("theta_bits",.evaluated m.theta), ("theta_binary_bits",.evaluated m.point)]
  let coeff : List (String × Parameter) := [("theta_binary_bits",.evaluated m.point),
    ("fft_bits",.evaluated m.bits)]
  let convert := fun (kind : String) (idx : Nat) =>
    Block.mk ⟨some i,kind⟩ ("Convert" ++ toString idx) "xbsIndex_r4/Convert"
      [("arith_type", .literal "Signed"), ("n_bits", .literal "double(fft_bits)"),
       ("bin_pt", .literal "double(fft_bits)-1"), ("latency", .number 0), ("ShowName",.literal "off")]
  [add "Fine_del_sub_blk" "casper_library_delays/Fine_del_sub_blk" phase,
   add "Fringe_sub_blk" "casper_library_delays/Fringe_sub_blk"
     (phase ++ [("fft_cycle_bits",.number m.cycles), ("sync_period",.evaluated m.period)]),
   add "Fract_Fringe_Adder" "xbsIndex_r4/AddSub"
     [("en",.literal "off"), ("mode",.literal "Addition"), ("precision",.literal "User Defined"),
      ("arith_type",.literal "Signed"), ("n_bits",.evaluated m.theta), ("bin_pt",.evaluated m.point),
      ("quantization",.literal "Truncate"), ("overflow",.literal "Wrap"), ("latency",.number phaseAddLatency)],
   add "CORDIC_SINCOS" "xrbsMath_r4/CORDIC SINCOS"
     [("MaskSelfModifiable",.literal "on"), ("stages",.number m.stages),
      ("pe_nbits",.evaluated m.theta), ("pe_binpt",.evaluated m.point), ("pipeline_x",.ones m.stages)],
   add "Datatype_Conv_Cos" "casper_library_delays/Datatype_Conv_Cos" coeff,
   add "Datatype_Conv_Sine" "casper_library_delays/Datatype_Conv_Sine" coeff,
   add "Input_Del" "xbsIndex_r4/Delay" [("latency",.number (payloadDelay m.stages))],
   add "c_to_ri" "casper_library_misc/c_to_ri"
     [("n_bits",.evaluated m.bits), ("bin_pt",.doubleMinusOne m.bits)],
   add "cmult_4bit_em" "casper_library_multipliers/cmult_4bit_em"
     [("mult_latency",.number multiplierLatency), ("add_latency",.number 0)],
   convert "ConvertRe" ((i+1)*2), convert "ConvertIm" ((i+1)*2+1),
   add "ri_to_c" "casper_library_misc/ri_to_c" [],
   ⟨⟨some i,"pol_in"⟩, "pol" ++ toString i ++ "_in", "built-in/Inport", []⟩,
   ⟨⟨some i,"out"⟩, "out" ++ toString i, "built-in/Outport", []⟩]

theorem shared_exact (s : Nat) :
    sharedBlocks s = [
      ⟨⟨none,"sync"⟩,"sync","built-in/Inport",[]⟩,
      ⟨⟨none,"sync_delay1"⟩,"sync_delay1","casper_library_delays/sync_delay",[("DelayLen",.number 7)]⟩,
      ⟨⟨none,"sync_delay2"⟩,"sync_delay2","casper_library_delays/sync_delay",[("DelayLen",.number 2)]⟩,
      ⟨⟨none,"sync_delay3"⟩,"sync_delay3","casper_library_delays/sync_delay",[("DelayLen",.number (s+3))]⟩,
      ⟨⟨none,"sync_delay4"⟩,"sync_delay4","casper_library_delays/sync_delay",[("DelayLen",.number 1)]⟩,
      ⟨⟨none,"sync_delay5"⟩,"sync_delay5","casper_library_delays/sync_delay",[("DelayLen",.number 2)]⟩,
      ⟨⟨none,"sync_out"⟩,"sync_out","built-in/Outport",[]⟩,
      ⟨⟨none,"theta_fract"⟩,"theta_fract","built-in/Inport",[]⟩,
      ⟨⟨none,"en_theta_fs"⟩,"en_theta_fs","built-in/Inport",[]⟩,
      ⟨⟨none,"theta_fs"⟩,"theta_fs","built-in/Inport",[]⟩,
      ⟨⟨none,"fft_fs"⟩,"fft_fs","built-in/Inport",[]⟩] := rfl

theorem lane_parameters_exact (p : Mask.Settings) (j : Nat) :
    let n := toString (j+1)
    laneBlocks p j = [
      ⟨⟨some j,"Fine_del_sub_blk"⟩,"Fine_del_sub_blk" ++ n,"casper_library_delays/Fine_del_sub_blk",
        [("fft_len",.number p.fft),("theta_bits",.evaluated p.theta),("theta_binary_bits",.evaluated p.point)]⟩,
      ⟨⟨some j,"Fringe_sub_blk"⟩,"Fringe_sub_blk" ++ n,"casper_library_delays/Fringe_sub_blk",
        [("fft_len",.number p.fft),("theta_bits",.evaluated p.theta),("theta_binary_bits",.evaluated p.point),
         ("fft_cycle_bits",.number p.cycles),("sync_period",.evaluated p.period)]⟩,
      ⟨⟨some j,"Fract_Fringe_Adder"⟩,"Fract_Fringe_Adder" ++ n,"xbsIndex_r4/AddSub",
        [("en",.literal "off"),("mode",.literal "Addition"),("precision",.literal "User Defined"),
         ("arith_type",.literal "Signed"),("n_bits",.evaluated p.theta),("bin_pt",.evaluated p.point),
         ("quantization",.literal "Truncate"),("overflow",.literal "Wrap"),("latency",.number 2)]⟩,
      ⟨⟨some j,"CORDIC_SINCOS"⟩,"CORDIC_SINCOS" ++ n,"xrbsMath_r4/CORDIC SINCOS",
        [("MaskSelfModifiable",.literal "on"),("stages",.number p.stages),
         ("pe_nbits",.evaluated p.theta),("pe_binpt",.evaluated p.point),("pipeline_x",.ones p.stages)]⟩,
      ⟨⟨some j,"Datatype_Conv_Cos"⟩,"Datatype_Conv_Cos" ++ n,"casper_library_delays/Datatype_Conv_Cos",
        [("theta_binary_bits",.evaluated p.point),("fft_bits",.evaluated p.bits)]⟩,
      ⟨⟨some j,"Datatype_Conv_Sine"⟩,"Datatype_Conv_Sine" ++ n,"casper_library_delays/Datatype_Conv_Sine",
        [("theta_binary_bits",.evaluated p.point),("fft_bits",.evaluated p.bits)]⟩,
      ⟨⟨some j,"Input_Del"⟩,"Input_Del" ++ n,"xbsIndex_r4/Delay",[("latency",.number (p.stages+13))]⟩,
      ⟨⟨some j,"c_to_ri"⟩,"c_to_ri" ++ n,"casper_library_misc/c_to_ri",
        [("n_bits",.evaluated p.bits),("bin_pt",.doubleMinusOne p.bits)]⟩,
      ⟨⟨some j,"cmult_4bit_em"⟩,"cmult_4bit_em" ++ n,"casper_library_multipliers/cmult_4bit_em",
        [("mult_latency",.number 2),("add_latency",.number 0)]⟩,
      ⟨⟨some j,"ConvertRe"⟩,"Convert" ++ toString ((j+1)*2),"xbsIndex_r4/Convert",
        [("arith_type",.literal "Signed"),("n_bits",.literal "double(fft_bits)"),
         ("bin_pt",.literal "double(fft_bits)-1"),("latency",.number 0),("ShowName",.literal "off")]⟩,
      ⟨⟨some j,"ConvertIm"⟩,"Convert" ++ toString ((j+1)*2+1),"xbsIndex_r4/Convert",
        [("arith_type",.literal "Signed"),("n_bits",.literal "double(fft_bits)"),
         ("bin_pt",.literal "double(fft_bits)-1"),("latency",.number 0),("ShowName",.literal "off")]⟩,
      ⟨⟨some j,"ri_to_c"⟩,"ri_to_c" ++ n,"casper_library_misc/ri_to_c",[]⟩,
      ⟨⟨some j,"pol_in"⟩,"pol" ++ toString j ++ "_in","built-in/Inport",[]⟩,
      ⟨⟨some j,"out"⟩,"out" ++ toString j,"built-in/Outport",[]⟩] := by
  unfold laneBlocks
  simp only [(stage_latencies p.stages).2.1]
  rfl

structure Graph where
  blocks : List Block
  wires : List SourceWire

def draw (p : Mask.Settings) : Graph :=
  ⟨sharedBlocks p.stages ++ (List.range p.lanes).flatMap (laneBlocks p), sourceWires p.lanes⟩

def generated (ctx : Mask.Context) (a : Mask.Args) : Option Graph :=
  match Mask.plan ctx a with
  | .redraw p _ => some (draw p)
  | _ => none

theorem generated_exact (ctx : Mask.Context) (a : Mask.Args) :
    generated ctx a = some (draw (Mask.validated (Mask.resolve a))) ↔
    Mask.Ready ctx a ∧ Mask.sameState ctx.hash ctx.old (Mask.key a) = false := by
  unfold generated
  constructor
  · split
    · rename_i h
      have hr := (Mask.redraw_iff ..).mp h
      exact fun _ => ⟨hr.1, hr.2.1⟩
    · simp
  · rintro ⟨h, miss⟩
    rw [(Mask.redraw_iff ctx a _ _).mpr ⟨h,miss,rfl,rfl⟩]

theorem redraw_graph (ctx : Mask.Context) (a : Mask.Args) (g : Graph)
    (h : generated ctx a = some g) :
    let p := Mask.validated (Mask.resolve a)
    p.lanes = 2 ∧ g.blocks = sharedBlocks p.stages ++ (laneBlocks p 0 ++ laneBlocks p 1) ∧
    g.blocks.map Block.node = sourceNodes 2 ∧ g.wires = sourceWires 2 := by
  unfold generated at h
  split at h
  · rename_i hp
    obtain ⟨ready,_,rfl,_⟩ := (Mask.redraw_iff ..).mp hp
    have hv : (Mask.validated (Mask.resolve a)).lanes = 2 := by
      rw [Mask.validated_exact _ ready.1]
    cases h
    simp only [draw, hv]
    exact ⟨True.intro,rfl,rfl,True.intro⟩
  · contradiction

inductive Action where
  | add | update (handle : Nat) | replace (handle : Nat) | ambiguous

/-- MATLAB unique on direct-child handles after SearchDepth/Type/Name
and Parent filtering returns the distinct handles in ascending order. -/
def uniqueHandles (direct : List Nat) : List Nat :=
  direct.eraseDups.mergeSort

theorem unique_handles_exact (direct : List Nat) :
    (uniqueHandles direct).Pairwise (· < ·) ∧
    (∀ h, h ∈ uniqueHandles direct ↔ h ∈ direct) := by
  have distinct (n : Nat) (xs : List Nat) (bound : xs.length ≤ n) : xs.eraseDups.Nodup := by
    induction n generalizing xs with
    | zero => simp at bound; simp [bound]
    | succ n ih =>
      cases xs with
      | nil => simp
      | cons x xs =>
        rw [List.eraseDups_cons, List.nodup_cons]
        refine ⟨?_, ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ bound))⟩
        simp [List.mem_eraseDups]
  unfold uniqueHandles
  have hd := (List.mergeSort_perm direct.eraseDups (fun a b => decide (a ≤ b))).nodup_iff.mpr
    (distinct _ direct (Nat.le_refl _))
  have hs := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) direct.eraseDups
  exact ⟨hs.imp₂ (fun _ _ le ne => Nat.lt_of_le_of_ne (of_decide_eq_true le) ne) hd,
    fun _ => List.mem_mergeSort.trans List.mem_eraseDups⟩

def reuse (direct : List Nat) (sourceMatches forced : Bool) : Action :=
  match uniqueHandles direct with
  | [] => .add
  | [h] => if sourceMatches || forced then .update h else .replace h
  | _ => .ambiguous

def installCordic (existing : Option (Nat × String)) (direct : List Nat)
    (sourceMatches forced : Bool) : Action :=
  match existing with
  | some (h, "Xilinx CORDIC SINCOS") => .update h
  | _ => reuse direct sourceMatches forced

/-- Specify the decision using any strictly ascending enumeration of
the filtered handles. This characterizes the normalized list uniquely. -/
theorem reuse_exact (direct handles : List Nat) (m f : Bool)
    (asc : handles.Pairwise (· < ·)) (members : ∀ h, h ∈ handles ↔ h ∈ direct) :
    uniqueHandles direct = handles ∧
    reuse direct m f = match (generalizing := false) handles with
      | [] => .add
      | [h] => if m || f then .update h else .replace h
      | _ => .ambiguous := by
  obtain ⟨sorted, found⟩ := unique_handles_exact direct
  have eq : uniqueHandles direct = handles := by
    apply List.Perm.eq_of_pairwise (by intros; omega) sorted asc
    apply (List.perm_ext_iff_of_nodup (sorted.imp (fun h => Nat.ne_of_lt h))
      (asc.imp (fun h => Nat.ne_of_lt h))).mpr
    exact fun h => (found h).trans (members h).symm
  refine ⟨eq, ?_⟩
  rw [reuse, eq]

theorem duplicate_handle_decisions (h : Nat) (m f : Bool) :
    uniqueHandles [11,3,7,11,3] = [3,7,11] ∧
    reuse [h,h] m f = (if m || f then .update h else .replace h) ∧
    reuse [11,3,7,11,3] m f = .ambiguous := by
  have many := reuse_exact [11,3,7,11,3] [3,7,11] m f (by decide) (by simp; grind)
  have one := reuse_exact [h,h] [h] m f (by simp) (by simp)
  exact ⟨many.1, one.2, many.2⟩

theorem nonmatching_embedded_reuse (h : Nat) (tag : String) (direct : List Nat)
    (m f : Bool) (different : tag ≠ "Xilinx CORDIC SINCOS") :
    installCordic (some (h,tag)) direct m f = reuse direct m f := by
  unfold installCordic
  split <;> grind

theorem embedded_update (h : Nat) (direct : List Nat) (m f : Bool) :
    installCordic (some (h,"Xilinx CORDIC SINCOS")) direct m f = .update h ∧
    installCordic none direct m f = reuse direct m f ∧
    reuse [] m f = .add ∧ reuse [h] false false = .replace h ∧
    reuse [h] true f = .update h ∧ reuse [h] false true = .update h := by
  simp [installCordic, reuse, uniqueHandles, List.eraseDups_cons]

/-- A failure after the explicit clear cannot preserve a stale key. The
success branch is reached after cleanup and ordinary persistent save. -/
def userDataAfter (ctx : Mask.Context) (a : Mask.Args) (completed : Bool) : Option Mask.Saved :=
  match Mask.plan ctx a with
  | .redraw _ _ => if completed then some (Mask.saveState ctx.hash ctx.library (Mask.arguments a))
                   else none
  | _ => some ctx.old

theorem redraw_lifecycle (ctx : Mask.Context) (a : Mask.Args) (p : Mask.Settings) (warn : Bool)
    (h : Mask.plan ctx a = .redraw p warn) :
    userDataAfter ctx a false = none ∧
    userDataAfter ctx a true = some (Mask.saveState ctx.hash ctx.library (Mask.arguments a)) ∧
    Mask.sameState ctx.hash (Mask.saveState ctx.hash ctx.library (Mask.arguments a))
      (Mask.key a) = !ctx.library := by
  simp only [userDataAfter, h, Bool.false_eq_true, ↓reduceIte, true_and]
  cases ctx.library
  · exact (Mask.save_exact ctx.hash (Mask.arguments a)).2.2.2.2.2.2.2.2.1
  · rfl

theorem unchanged_on_hit (ctx : Mask.Context) (a : Mask.Args) (ok : Bool)
    (h : Mask.plan ctx a = .cachedNoop) :
    generated ctx a = none ∧ userDataAfter ctx a ok = some ctx.old := by
  simp [generated, userDataAfter, h]

end Casper.Blocks.FineDelayFstopProgCordic
