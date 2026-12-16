import CasperLean.Core.Ports
import CasperLean.Blocks.FineDelayFstopProgCordicModel
import CasperLean.Blocks.FineDelayFstopProgCordicSemantics

/-! Complete composition of the resolved child circuits, finite CORDIC and
clocked banks. The public specification below contains no call to execute,
laneRun, Pipeline.run or Arithmetic.evaluate. It uses the accepted independent
child histories and the declarative CORDIC equations. -/
namespace Casper.Blocks.FineDelayFstopProgCordic

abbrev WordPair (width : Nat) := BitVec width × BitVec width

structure Control where
  sync : Bool
  thetaFract : Nat
  enThetaFs : Bool
  thetaFs : Int
  fftFs : Casper.FringeSubBlk.Rate
  deriving DecidableEq, Repr

structure Input (c : Config) where
  control : Control
  data : Fin c.lanes → Option (WordPair c.fftBits)

structure Output (c : Config) where
  sync : Bool
  data : Fin c.lanes → Option (Pipeline.Result (WordPair c.fftBits))

def fineInput (u : Control) : Casper.Blocks.FineDelSubBlk.Input :=
  ⟨u.thetaFract, u.sync⟩

def fringeInput (u : Control) : Casper.FringeSubBlk.Input :=
  ⟨u.sync, u.thetaFs, u.enThetaFs, u.fftFs⟩

/-- Check every port independently, including the two Boolean fringe controls. -/
theorem child_input_bindings (u : Control) :
    (fineInput u).theta = u.thetaFract ∧ (fineInput u).sync = u.sync ∧
    (fringeInput u).sync = u.sync ∧ (fringeInput u).theta = u.thetaFs ∧
    (fringeInput u).enTheta = u.enThetaFs ∧ (fringeInput u).rate = u.fftFs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def phaseExecution (c : Config) (u : Nat → Control) (t : Nat) : BitVec c.thetaBits :=
  BitVec.ofInt c.thetaBits
    ((Casper.Blocks.FineDelSubBlk.traceAt (fineConfig c) (fun k => fineInput (u k)) t).value.mantissa +
      (Casper.FringeSubBlk.execute (fringeConfig c) c.policies (fun k => fringeInput (u k)) t).code)

theorem phase_execution_bindings (c : Config) (u : Nat → Control) (t : Nat) :
    phaseExecution c u t = BitVec.ofInt c.thetaBits
      ((Casper.Blocks.FineDelSubBlk.traceAt (fineConfig c)
        (fun k => ⟨(u k).thetaFract, (u k).sync⟩) t).value.mantissa +
       (Casper.FringeSubBlk.execute (fringeConfig c) c.policies
        (fun k => ⟨(u k).sync, (u k).thetaFs, (u k).enThetaFs, (u k).fftFs⟩) t).code) := rfl

/-- The two phase values are computed from independent child histories. Both
source reinterprets use the same binary point, so the parent adder wraps the
sum of their signed integer numerators without an extra scale conversion. -/
def phaseSpecification (c : Config) (u : Nat → Control) (t : Nat) : BitVec c.thetaBits :=
  BitVec.ofInt c.thetaBits
    ((Casper.Blocks.FineDelSubBlk.publicSpec (fineConfig c)
      (fun k => ⟨(u k).thetaFract, (u k).sync⟩) t).value.mantissa +
      (Casper.FringeSubBlk.specification (fringeConfig c) c.policies
        (fun k => ⟨(u k).sync, (u k).thetaFs, (u k).enThetaFs, (u k).fftFs⟩) t).code)

theorem phase_child_refinement (c : Config) (u : Nat → Control) :
    phaseExecution c u = phaseSpecification c u := by
  funext t
  unfold phaseExecution phaseSpecification
  rw [Casper.Blocks.FineDelSubBlk.output_refines_spec,
    Casper.FringeSubBlk.complete_contract]
  rfl

def promoteCordic (c : Config) (w : BitVec c.thetaBits) : Int :=
  Casper.DatatypeConvCos.promote (converterConfig c) (cordicOutputFormat c) w.toNat

/-- Both saved converter drawings have the same active primitive equations.
Their one-clock latency is represented separately by the coefficient bank. -/
def coefficientCircuit (c : Config) (p : WordPair c.thetaBits) : WordPair c.fftBits :=
  ⟨BitVec.ofNat c.fftBits
      (Casper.DatatypeConvCos.circuit (converterConfig c) (promoteCordic c p.1)).code,
   BitVec.ofNat c.fftBits
      (Casper.DatatypeConvCos.circuit (converterConfig c) (promoteCordic c p.2)).code⟩

def coefficientSpecification (c : Config) (p : WordPair c.thetaBits) : WordPair c.fftBits :=
  ⟨BitVec.ofNat c.fftBits
      (Casper.DatatypeConvCos.numericSpec (converterConfig c) (promoteCordic c p.1)).code,
   BitVec.ofNat c.fftBits
      (Casper.DatatypeConvCos.numericSpec (converterConfig c) (promoteCordic c p.2)).code⟩

theorem coefficient_refinement (c : Config) (p : WordPair c.thetaBits) :
    coefficientCircuit c p = coefficientSpecification c p := by
  simp only [coefficientCircuit, coefficientSpecification, Casper.DatatypeConvCos.circuit_eq_spec]

/-- Four full-precision source multiplier nodes. No 4-bit restriction is
invented: the saved multiplier uses Full precision and inherits operand types. -/
structure Products where
  ac : Int
  ad : Int
  bc : Int
  bd : Int
  deriving DecidableEq, Repr

def products {width : Nat} (x y : WordPair width) : Products :=
  ⟨x.1.toInt * y.1.toInt, x.1.toInt * y.2.toInt,
   x.2.toInt * y.1.toInt, x.2.toInt * y.2.toInt⟩

def combine (p : Products) : Int × Int := ⟨p.ac - p.bd, p.bc + p.ad⟩

/-- Payload and coefficient binary points are both width-1. The final
Truncate/Wrap conversion removes exactly width-1 fractional bits. -/
def truncateWrap (width : Nat) (x : Int) : BitVec width :=
  BitVec.ofInt width (x / Int.ofNat (2 ^ (width - 1)))

def multiplyCircuit {width : Nat} (x y : WordPair width) : WordPair width :=
  let p := combine (products x y)
  ⟨truncateWrap width p.1, truncateWrap width p.2⟩

def multiplySpecification {width : Nat} (x y : WordPair width) : WordPair width :=
  ⟨BitVec.ofInt width
      ((x.1.toInt * y.1.toInt - x.2.toInt * y.2.toInt) / Int.ofNat (2 ^ (width - 1))),
   BitVec.ofInt width
      ((x.1.toInt * y.2.toInt + x.2.toInt * y.1.toInt) / Int.ofNat (2 ^ (width - 1)))⟩

theorem four_product_refinement {width : Nat} (x y : WordPair width) :
    multiplyCircuit x y = multiplySpecification x y := by
  simp [multiplyCircuit, combine, products, truncateWrap, multiplySpecification, Int.add_comm]

/-- The original angle is retained as the sideband used by quadrant correction. -/
abbrev CordicCarrier (c : Arithmetic.Config) := BitVec c.width × Arithmetic.State c.width

def cordicMapPrepare (c : Arithmetic.Config) (q : CordicCarrier c) : CordicCarrier c :=
  (q.1, ⟨c.gain, 0,
    if q.1.toInt < 0 then BitVec.ofInt c.width (q.1.toInt + c.positiveHalfPi.toInt)
    else BitVec.ofInt c.width (q.1.toInt - c.positiveHalfPi.toInt)⟩)

def cordicMapSelect (c : Arithmetic.Config) (q : CordicCarrier c) : CordicCarrier c :=
  (q.1, { q.2 with z := if Arithmetic.outsideQuadrant c q.1 then q.2.z else q.1 })

def cordicCorrect (c : Arithmetic.Config) (q : CordicCarrier c) : CordicCarrier c :=
  (q.1, ⟨(Arithmetic.correctedPair c q.1 q.2).1,
    (Arithmetic.correctedPair c q.1 q.2).2, q.2.z⟩)

/-- Two mapping registers, one register per PE, and the correction register. -/
def cordicStages (c : Arithmetic.Config) : List (CordicCarrier c → CordicCarrier c) :=
  (([cordicMapPrepare c, cordicMapSelect c] ++
    (Arithmetic.stageFunctions 0 c.angles).map Pipeline.liftStage) ++ [cordicCorrect c])

def cordicPair (c : Arithmetic.Config) (q : CordicCarrier c) : WordPair c.width :=
  (q.2.x, q.2.y)

theorem quadrant_register_mapping (c : Arithmetic.Config) (z : BitVec c.width)
    (s : Arithmetic.State c.width) :
    Pipeline.foldStages [cordicMapPrepare c, cordicMapSelect c] (z, s) =
      (z, Arithmetic.initialState c z) := rfl

theorem register_sync_alignment (c : Arithmetic.Config) :
    (cordicStages c).length = Arithmetic.stageCount c + 3 ∧
    (syncDelays (Arithmetic.stageCount c))[2]? = some (cordicStages c).length := by
  change _ ∧ some (Arithmetic.stageCount c + 3) = some (cordicStages c).length
  simp [cordicStages, Arithmetic.stageFunctions_length, Arithmetic.stageCount,
    Nat.add_comm, Nat.add_left_comm]

theorem cordic_register_values (c : Arithmetic.Config) (z : BitVec c.width)
    (s : Arithmetic.State c.width) :
    cordicPair c (Pipeline.foldStages (cordicStages c) (z, s)) = Arithmetic.evaluate c z := by
  unfold cordicStages
  rw [Pipeline.foldStages_append, Pipeline.foldStages_append, quadrant_register_mapping,
    Pipeline.foldStages_lift,
    Pipeline.foldStages_eq_foldl (Arithmetic.stageFunctions 0 c.angles),
    Arithmetic.stageFunctions_fold]
  rfl

def cordicRegisterInput (c : Arithmetic.Config) (u : Nat → BitVec c.width)
    (t : Nat) : Option (CordicCarrier c) := some (u t, Arithmetic.initialState c (u t))

def cordicRegisterOutput (c : Arithmetic.Config) (u : Nat → BitVec c.width)
    (t : Nat) : Option (WordPair c.width) :=
  (Pipeline.chainOutput (cordicStages c)
    (Pipeline.chainRun (cordicStages c) (cordicRegisterInput c u) t)
    (cordicRegisterInput c u t)).map (cordicPair c)

/-- Actual per-register execution refines the atomic arithmetic after its
exact stages+3 fill, for arbitrary changing input words and every clock k. -/
theorem cordic_register_refinement (c : Arithmetic.Config) (u : Nat → BitVec c.width)
    (k : Nat) :
    cordicRegisterOutput c u (k + (Arithmetic.stageCount c + 3)) =
      some (Arithmetic.evaluate c (u k)) := by
  rw [← (register_sync_alignment c).1]
  unfold cordicRegisterOutput
  rw [Pipeline.chain_after_fill]
  simp only [cordicRegisterInput, Option.map_some, cordic_register_values]

theorem cordic_register_contract (c : Arithmetic.Config) (u : Nat → BitVec c.width)
    (k : Nat) :
    ∃ p, cordicRegisterOutput c u (k + (Arithmetic.stageCount c + 3)) = some p ∧
      Arithmetic.EvaluationContract c (u k) p :=
  ⟨Arithmetic.evaluate c (u k), cordic_register_refinement c u k,
    Arithmetic.evaluate_satisfies c (u k)⟩

def pipelineOps (c : Config) :
    Pipeline.Ops (BitVec c.thetaBits) (WordPair c.thetaBits)
      (WordPair c.fftBits) (WordPair c.fftBits) (WordPair c.fftBits) :=
  ⟨0, ⟨0, 0⟩, ⟨0, 0⟩, Arithmetic.evaluate c.arithmetic,
    coefficientCircuit c, multiplyCircuit⟩

def laneRun (c : Config) (u : Nat → Input c) (lane : Fin c.lanes) (t : Nat) :=
  Pipeline.run (pipelineOps c) c.stages lane.val
    (phaseExecution c (fun k => (u k).control)) (fun k => (u k).data lane) t

def execute (c : Config) (u : Nat → Input c) (t : Nat) : Output c :=
  ⟨syncOutput c.stages (fun k => (u k).control.sync) t,
    fun lane => Pipeline.output (laneRun c u lane t)⟩

/-- Independent arithmetic obligation at the multiply input. The two startup
cases explicitly describe this model's fill convention; no hardware valid
port or vendor register power-up claim is introduced. -/
def CordicAt (c : Config) (u : Nat → Control) (t : Nat) (p : WordPair c.thetaBits) : Prop :=
  if t < c.stages + 6 then p = ⟨0, 0⟩
  else Arithmetic.EvaluationContract c.arithmetic
    (if t < c.stages + 8 then 0 else phaseSpecification c u (t - (c.stages + 8))) p

def expectedOrigin (c : Config) (t : Nat) : Option Nat :=
  if c.stages + 8 ≤ t then some (t - (c.stages + 8)) else none

def PayloadContract (c : Config) (u : Nat → Input c) (lane : Fin c.lanes)
    (t : Nat) (out : Option (Pipeline.Result (WordPair c.fftBits))) : Prop :=
  if (c.stages + 15) ≤ t then ∃ p, CordicAt c (fun k => (u k).control) t p ∧
    out = ((u (t - (c.stages + 15))).data lane).map (fun x =>
      ⟨t - (c.stages + 15), lane.val, expectedOrigin c t,
        multiplySpecification x (coefficientSpecification c p)⟩)
  else out = none

def PublicContract (c : Config) (u : Nat → Input c) (t : Nat) (out : Output c) : Prop :=
  out.sync = syncContract c.stages (fun k => (u k).control.sync) t ∧
    ∀ lane, PayloadContract c u lane t (out.data lane)

/-- This witness is used only in the proof of the declarative specification. -/
def coefficientWitness (c : Config) (u : Nat → Control) (t : Nat) : WordPair c.thetaBits :=
  if t < c.stages + 6 then ⟨0, 0⟩ else
    Arithmetic.evaluate c.arithmetic
      (if t < c.stages + 8 then 0 else phaseSpecification c u (t - (c.stages + 8)))

theorem coefficientWitness_satisfies (c : Config) (u : Nat → Control) (t : Nat) :
    CordicAt c u t (coefficientWitness c u t) := by
  by_cases h : t < c.stages + 6
  · simp only [CordicAt, coefficientWitness, h, ↓reduceIte]
  · simp only [CordicAt, coefficientWitness, h, ↓reduceIte]
    exact Arithmetic.evaluate_satisfies _ _

theorem coefficient_wire_contract (c : Config) (u : Nat → Control) (t : Nat)
    (ht : (c.stages + 15) ≤ t) :
    Pipeline.coeffWire (pipelineOps c) c.stages (phaseExecution c u) (t - 2) =
      ⟨expectedOrigin c t, coefficientSpecification c (coefficientWitness c u t)⟩ := by
  rw [phase_child_refinement]
  have h1 : 1 ≤ t - 2 := by omega
  by_cases hc : t < c.stages + 6
  · have hdelay : ¬ c.stages + 3 ≤ t - 2 - 1 := by omega
    have horigin : ¬ c.stages + 8 ≤ t := by omega
    simp [Pipeline.coeffWire, Pipeline.cordicWire, Pipeline.delay, h1, hdelay,
      Pipeline.Stamp.map, pipelineOps, coefficientWitness, hc, expectedOrigin, horigin,
      coefficient_refinement]
  · have hdelay : c.stages + 3 ≤ t - 2 - 1 := by omega
    by_cases hp : t < c.stages + 8
    · have hphase : ¬ 2 ≤ t - 2 - 1 - (c.stages + 3) := by omega
      have horigin : ¬ c.stages + 8 ≤ t := by omega
      simp [Pipeline.coeffWire, Pipeline.cordicWire, Pipeline.phaseWire, Pipeline.delay,
        h1, hdelay, hphase, Pipeline.Stamp.map, pipelineOps,
        coefficientWitness, hc, hp, expectedOrigin, horigin]
      exact coefficient_refinement c _
    · have hphase : 2 ≤ t - 2 - 1 - (c.stages + 3) := by omega
      have horigin : c.stages + 8 ≤ t := by omega
      have hi : t - 2 - 1 - (c.stages + 3) - 2 = t - (c.stages + 8) := by omega
      simp [Pipeline.coeffWire, Pipeline.cordicWire, Pipeline.phaseWire, Pipeline.delay,
        h1, hdelay, hphase, hi, Pipeline.Stamp.map, pipelineOps,
        coefficientWitness, hc, hp, expectedOrigin, horigin]
      exact coefficient_refinement c _

theorem payload_contract (c : Config) (u : Nat → Input c) (lane : Fin c.lanes) (t : Nat) :
    PayloadContract c u lane t ((execute c u t).data lane) := by
  change PayloadContract c u lane t (Pipeline.output (laneRun c u lane t))
  unfold laneRun
  rw [Pipeline.pipeline_full_contract]
  by_cases ht : (c.stages + 15) ≤ t
  · simp only [PayloadContract, ht, ↓reduceIte]
    refine ⟨coefficientWitness c (fun k => (u k).control) t,
      coefficientWitness_satisfies c _ t, ?_⟩
    simp only [Pipeline.sampleSpec, ht, ↓reduceIte]
    rw [coefficient_wire_contract c _ t ht]
    simp only [pipelineOps, four_product_refinement]
  · simp [PayloadContract, Pipeline.sampleSpec, ht]

/-- Main complete resolved-family theorem: every configuration, lane and
clock, without a desired-output, child-correctness or fairness hypothesis. -/
theorem complete_contract (c : Config) (u : Nat → Input c) (t : Nat) :
    PublicContract c u t (execute c u t) :=
  ⟨sync_full_contract _ _ t, fun lane => payload_contract c u lane t⟩

theorem source_controls_discharged (c : Config) (u : Nat → Control) (t : Nat) :
    Casper.Blocks.FineDelSubBlk.run (fineConfig c) (fun k => fineInput (u k)) t =
      Casper.Blocks.FineDelSubBlk.historyState (fineConfig c) (fun k => fineInput (u k)) t ∧
    Casper.FringeSubBlk.Corresponds (fringeConfig c)
      (Casper.FringeSubBlk.run (fringeConfig c) c.policies (fun k => fringeInput (u k)) t)
      (Casper.FringeSubBlk.history (fringeConfig c) c.policies (fun k => fringeInput (u k)) t) :=
  ⟨Casper.Blocks.FineDelSubBlk.run_refines_history _ _ _,
   Casper.FringeSubBlk.run_corresponds _ _ _ _⟩

theorem exact_origin_after_fill (c : Config) (u : Nat → Input c) (lane : Fin c.lanes)
    (t : Nat) (hd : (c.stages + 15) ≤ t) (hp : c.stages + 8 ≤ t) :
    (execute c u t).data lane = ((u (t - (c.stages + 15))).data lane).map (fun x =>
      ⟨t - (c.stages + 15), lane.val, some (t - (c.stages + 8)),
        multiplySpecification x (coefficientSpecification c
          (Arithmetic.evaluate c.arithmetic
            (phaseSpecification c (fun k => (u k).control) (t - (c.stages + 8)))))⟩) := by
  change Pipeline.output (laneRun c u lane t) = _
  unfold laneRun
  rw [Pipeline.payload_and_phase_origins _ _ _ _ _ _ hd hp, phase_child_refinement]
  simp only [pipelineOps, four_product_refinement]
  simp only [coefficient_refinement]

theorem output_presence (c : Config) (u : Nat → Input c) (lane : Fin c.lanes) (t : Nat) :
    ((execute c u t).data lane).isSome =
      (decide ((c.stages + 15) ≤ t) && ((u (t - (c.stages + 15))).data lane).isSome) := by
  exact Pipeline.output_presence (pipelineOps c) c.stages lane.val t
    (phaseExecution c (fun k => (u k).control)) (fun k => (u k).data lane)

theorem payload_delivery (c : Config) (u : Nat → Input c) (lane : Fin c.lanes)
    (k : Nat) (x : WordPair c.fftBits) (hx : (u k).data lane = some x) :
    ∃ out, (execute c u (k + (c.stages + 15))).data lane = some out ∧
      out.clock = k ∧ out.lane = lane.val := by
  simpa only [execute, laneRun] using
    Pipeline.delivery (pipelineOps c) c.stages lane.val k
      (phaseExecution c (fun j => (u j).control)) (fun j => (u j).data lane) x hx

theorem payload_order (c : Config) (u : Nat → Input c) (lane : Fin c.lanes)
    (t₁ t₂ : Nat) (a b : Pipeline.Result (WordPair c.fftBits))
    (ha : (execute c u t₁).data lane = some a)
    (hb : (execute c u t₂).data lane = some b) (ht : t₁ < t₂) :
    a.clock < b.clock := by
  exact Pipeline.no_reordering (pipelineOps c) c.stages lane.val t₁ t₂
    (phaseExecution c (fun k => (u k).control)) (fun k => (u k).data lane) a b ha hb ht

theorem payload_no_duplication (c : Config) (u : Nat → Input c) (lane : Fin c.lanes)
    (t₁ t₂ : Nat) (a b : Pipeline.Result (WordPair c.fftBits))
    (ha : (execute c u t₁).data lane = some a)
    (hb : (execute c u t₂).data lane = some b) (h : a.clock = b.clock) : t₁ = t₂ := by
  exact Pipeline.no_duplication (pipelineOps c) c.stages lane.val t₁ t₂
    (phaseExecution c (fun k => (u k).control)) (fun k => (u k).data lane) a b ha hb h

theorem phase_prefix (c : Config) (u v : Nat → Control) (t : Nat)
    (h : ∀ k, k < t → u k = v k) : phaseExecution c u t = phaseExecution c v t := by
  have hf : ∀ k, k < t → fineInput (u k) = fineInput (v k) := by
    intro k hk
    rw [h k hk]
  have hg : ∀ k, k < t → fringeInput (u k) = fringeInput (v k) := by
    intro k hk
    rw [h k hk]
  unfold phaseExecution Casper.FringeSubBlk.execute
  rw [Casper.Blocks.FineDelSubBlk.output_causality _ _ _ t hf,
    Casper.FringeSubBlk.prefix_consistency _ _ _ _ t hg]

theorem lane_prefix (c : Config) (u v : Nat → Input c) (lane : Fin c.lanes) (t : Nat)
    (hc : ∀ k, k < t → (u k).control = (v k).control)
    (hd : ∀ k, k < t → (u k).data lane = (v k).data lane) :
    laneRun c u lane t = laneRun c v lane t := by
  apply Pipeline.run_prefix
  · intro k hk
    apply phase_prefix
    intro j hj
    exact hc j (by omega)
  · exact hd

/-- Extending any finite input prefix leaves all observations of that prefix
unchanged, including the separately retriggerable sync path. -/
theorem execute_prefix (c : Config) (u v : Nat → Input c) (t : Nat)
    (h : ∀ k, k < t → u k = v k) : execute c u t = execute c v t := by
  have hc : ∀ k, k < t → (u k).control = (v k).control := by
    intro k hk
    rw [h k hk]
  have hs : syncOutput c.stages (fun k => (u k).control.sync) t =
      syncOutput c.stages (fun k => (v k).control.sync) t := by
    apply syncOutput_strict_prefix
    intro k hk
    rw [h k hk]
  have hd : (fun lane => Pipeline.output (laneRun c u lane t)) =
      (fun lane => Pipeline.output (laneRun c v lane t)) := by
    funext lane
    apply congrArg Pipeline.output
    apply lane_prefix c u v lane t hc
    intro k hk
    rw [h k hk]
  unfold execute
  rw [hs, hd]

def pack {width : Nat} (p : WordPair width) : BitVec (2 * width) :=
  BitVec.ofNat (2 * width) (p.1.toNat * 2 ^ width + p.2.toNat)

theorem pack_code_bound {width : Nat} (p : WordPair width) :
    p.1.toNat * 2 ^ width + p.2.toNat < 2 ^ (2 * width) := by
  have hr : p.1.toNat + 1 ≤ 2 ^ width := by have := p.1.isLt; omega
  have hpow : 2 ^ (2 * width) = 2 ^ width * 2 ^ width := by
    rw [show 2 * width = width + width by omega, Nat.pow_add]
  rw [hpow]
  calc
    _ < p.1.toNat * 2 ^ width + 2 ^ width := Nat.add_lt_add_left p.2.isLt _
    _ = (p.1.toNat + 1) * 2 ^ width := by simp [Nat.add_mul]
    _ ≤ 2 ^ width * 2 ^ width := Nat.mul_le_mul_right _ hr

theorem pack_toNat {width : Nat} (p : WordPair width) :
    (pack p).toNat = p.1.toNat * 2 ^ width + p.2.toNat := by
  unfold pack
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (pack_code_bound p)

/-- High and low F-bit slices preserve inherited wider-word behavior.
When width lies between F and 2F the two source slices overlap. -/
def unpack (componentWidth inputWidth : Nat) (w : BitVec inputWidth) : WordPair componentWidth :=
  ⟨BitVec.ofNat componentWidth (w.toNat / 2 ^ (inputWidth - componentWidth)),
   BitVec.ofNat componentWidth w.toNat⟩

theorem unpack_fields (componentWidth inputWidth : Nat) (w : BitVec inputWidth) :
    (unpack componentWidth inputWidth w).1.toNat =
      (w.toNat / 2 ^ (inputWidth - componentWidth)) % 2 ^ componentWidth ∧
    (unpack componentWidth inputWidth w).2.toNat = w.toNat % 2 ^ componentWidth := by
  simp [unpack]

theorem unpack_pack {width : Nat} (p : WordPair width) :
    unpack width (2 * width) (pack p) = p := by
  have hw : 2 * width - width = width := by omega
  have hdiv : (p.1.toNat * 2 ^ width + p.2.toNat) / 2 ^ width = p.1.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos width),
      Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
  have hmod : (p.1.toNat * 2 ^ width + p.2.toNat) % 2 ^ width = p.2.toNat := by
    simp [Nat.add_mod]
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    simp only [unpack, pack_toNat, BitVec.toNat_ofNat, hw, hdiv, BitVec.toNat_mod_cancel]
  · apply BitVec.eq_of_toNat_eq
    simp only [unpack, pack_toNat, BitVec.toNat_ofNat, hmod]

theorem pack_unpack {width : Nat} (w : BitVec (2 * width)) :
    pack (unpack width (2 * width) w) = w := by
  have hw : 2 * width - width = width := by omega
  have hpow : 2 ^ (2 * width) = 2 ^ width * 2 ^ width := by
    rw [show 2 * width = width + width by omega, Nat.pow_add]
  have hd : w.toNat / 2 ^ width < 2 ^ width := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos width)).2
    rw [← hpow]
    exact w.isLt
  apply BitVec.eq_of_toNat_eq
  rw [pack_toNat]
  simp only [unpack, BitVec.toNat_ofNat, hw, Nat.mod_eq_of_lt hd]
  simpa only [Nat.mul_comm] using Nat.div_add_mod w.toNat (2 ^ width)

structure PackedInput (c : Config) (widths : Fin c.lanes → Nat) where
  control : Control
  data : (lane : Fin c.lanes) → Option (BitVec (widths lane))

def unpackInput (c : Config) (widths : Fin c.lanes → Nat)
    (u : PackedInput c widths) : Input c :=
  ⟨u.control, fun lane => (u.data lane).map (unpack c.fftBits (widths lane))⟩

def packedExecute (c : Config) (widths : Fin c.lanes → Nat)
    (u : Nat → PackedInput c widths) (t : Nat) (lane : Fin c.lanes) :
    Option (Pipeline.Result (BitVec (2 * c.fftBits))) :=
  ((execute c (fun k => unpackInput c widths (u k)) t).data lane).map
    (fun e => ⟨e.clock, e.lane, e.phaseClock, pack e.value⟩)

theorem packed_contract (c : Config) (widths : Fin c.lanes → Nat)
    (u : Nat → PackedInput c widths) (t : Nat) :
    PublicContract c (fun k => unpackInput c widths (u k)) t
      (execute c (fun k => unpackInput c widths (u k)) t) :=
  complete_contract c _ t

def PackedPayloadContract (c : Config) (widths : Fin c.lanes → Nat)
    (u : Nat → PackedInput c widths) (t : Nat) (lane : Fin c.lanes)
    (out : Option (Pipeline.Result (BitVec (2 * c.fftBits)))) : Prop :=
  if (c.stages + 15) ≤ t then ∃ p, CordicAt c (fun k => (u k).control) t p ∧
    out = ((u (t - (c.stages + 15))).data lane).map (fun w =>
      ⟨t - (c.stages + 15), lane.val, expectedOrigin c t,
        pack (multiplySpecification (unpack c.fftBits (widths lane) w)
          (coefficientSpecification c p))⟩)
  else out = none

theorem packed_output_contract (c : Config) (widths : Fin c.lanes → Nat)
    (u : Nat → PackedInput c widths) (t : Nat) (lane : Fin c.lanes) :
    PackedPayloadContract c widths u t lane (packedExecute c widths u t lane) := by
  have h := payload_contract c (fun k => unpackInput c widths (u k)) lane t
  by_cases ht : (c.stages + 15) ≤ t
  · simp only [PayloadContract, ht, ↓reduceIte] at h
    rcases h with ⟨p, hp, ho⟩
    simp only [PackedPayloadContract, ht, ↓reduceIte]
    refine ⟨p, hp, ?_⟩
    unfold packedExecute
    rw [ho]
    simp only [unpackInput, Option.map_map, Function.comp_def]
  · simp only [PayloadContract, ht, ↓reduceIte] at h
    simp only [PackedPayloadContract, ht, ↓reduceIte, packedExecute, h, Option.map_none]

theorem packed_exact_origin_after_fill (c : Config) (widths : Fin c.lanes → Nat)
    (u : Nat → PackedInput c widths) (t : Nat) (lane : Fin c.lanes)
    (hd : (c.stages + 15) ≤ t) (hp : c.stages + 8 ≤ t) :
    packedExecute c widths u t lane = ((u (t - (c.stages + 15))).data lane).map (fun w =>
      ⟨t - (c.stages + 15), lane.val, some (t - (c.stages + 8)),
        pack (multiplySpecification (unpack c.fftBits (widths lane) w)
          (coefficientSpecification c (Arithmetic.evaluate c.arithmetic
            (phaseSpecification c (fun k => (u k).control) (t - (c.stages + 8))))))⟩) := by
  unfold packedExecute
  rw [exact_origin_after_fill c (fun k => unpackInput c widths (u k)) lane t hd hp]
  simp only [unpackInput, Option.map_map, Function.comp_def]

theorem no_payload_ports_when_empty (c : Config) (hc : c.lanes = 0) :
    ¬ Nonempty (Fin c.lanes) := by
  rw [hc]
  rintro ⟨i⟩
  exact Nat.not_lt_zero i.val i.isLt

theorem sync_is_independent_of_payload (c : Config) (u v : Nat → Input c) (t : Nat)
    (h : ∀ k, (u k).control.sync = (v k).control.sync) :
    (execute c u t).sync = (execute c v t).sync := by
  have he : (fun k => (u k).control.sync) = (fun k => (v k).control.sync) := funext h
  simp only [execute, he]

theorem zero_payload_numeric {width : Nat} (coefficient : WordPair width) :
    multiplySpecification (⟨0, 0⟩ : WordPair width) coefficient = ⟨0, 0⟩ := by
  simp [multiplySpecification]

def zeroControls : Control := ⟨false, 0, false, 0, Casper.FringeSubBlk.zeroRate⟩

def productiveInput (c : Config) : Nat → Input c :=
  fun _ => ⟨zeroControls, fun _ => some ⟨0, 0⟩⟩

theorem every_configuration_productive (c : Config) (lane : Fin c.lanes) (k : Nat) :
    ∃ out, (execute c (productiveInput c) (k + (c.stages + 15))).data lane = some out ∧
      out.clock = k ∧ out.lane = lane.val :=
  payload_delivery c (productiveInput c) lane k ⟨0, 0⟩ rfl

/-- An isolated sync marks exactly the event delivered from the same input
clock. Its phase argument is the child output seven clocks after that input. -/
theorem aligned_delivery (c : Config) (u : Nat → Input c) (lane : Fin c.lanes)
    (k t : Nat) (pulse : ∀ j, (u j).control.sync = decide (j = k)) :
    (execute c u t).sync = decide (t = k + (c.stages + 15)) ∧
    (execute c u (k + (c.stages + 15))).data lane = ((u k).data lane).map (fun x =>
      ⟨k, lane.val, some (k + 7), multiplySpecification x (coefficientSpecification c
        (Arithmetic.evaluate c.arithmetic
          (phaseSpecification c (fun j => (u j).control) (k + 7))))⟩) := by
  constructor
  · have h : (fun j => (u j).control.sync) = pulseAt k := funext pulse
    change syncOutput c.stages (fun j => (u j).control.sync) t = _
    rw [h, isolated_sync_delivery]
  · rw [exact_origin_after_fill c u lane _ (by omega) (by omega), Nat.add_sub_cancel,
      show k + (c.stages + 15) - (c.stages + 8) = k + 7 by omega]

/-- Input-side correspondence for a resolved circuit. Nongeometry mask
expressions and inherited constants are supplied by the resolution adapter. -/
def Binds (p : Mask.Settings) (c : Config) : Prop :=
  c.lanes = p.lanes ∧ c.fftLength = p.fft ∧ c.fftCycleBits = p.cycles ∧ c.stages = p.stages ∧
  Mask.isequal p.bits (Mask.double c.fftBits) = true ∧
  Mask.isequal p.theta (Mask.double c.thetaBits) = true ∧
  Mask.isequal p.point (Mask.double c.thetaBinaryBits) = true ∧
  Mask.isequal p.period (Mask.double c.syncPeriod) = true ∧ ExactEvenTerminal c

theorem bound_fft_parameters (p : Mask.Settings) (c : Config) (binding : Binds p c) :
    c.fftLength = p.fft ∧ c.fftCycleBits = p.cycles ∧
    (p.fft ≠ p.cycles → c.fftLength ≠ p.cycles) :=
  ⟨binding.2.1, binding.2.2.1, fun different eq => different (binding.2.1.symm.trans eq)⟩

/-- Resolving a valid 1024-point callback with six cycle bits cannot
bind a six-point circuit, even with its terminal adjusted to match. -/
theorem fft_length_discriminator :
    let m := { Mask.resolve .nil with cycles := Mask.double 6 }
    let p := Mask.validated (Mask.resolve (Mask.callback m))
    let c := { defaultWidthConfig 2 9 0 0 0 (fun _ => 0) 0 0 with fftCycleBits := 6 }
    Mask.valid m = true ∧ p.fft = 1024 ∧ p.cycles = 6 ∧ Binds p c ∧
    ¬ Binds p { c with fftLength := 6, fringeTerminal := 2 } := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro h
  exact (by decide : (6 : Nat) ≠ 1024) h.2.1

theorem callback_execution (ctx : Mask.Context) (m : Mask.Inputs) (c : Config)
    (g : Graph) (redrawn : generated ctx (Mask.callback m) = some g)
    (binding : Binds (Mask.validated m) c) (u : Nat → Input c) (k t : Nat)
    (pulse : ∀ j, (u j).control.sync = decide (j = k)) :
    c.lanes = 2 ∧ g.blocks.map Block.node = sourceNodes c.lanes ∧
    g.wires = sourceWires c.lanes ∧
    (execute c u t).sync = decide (t = k + ((Mask.validated m).stages + 15)) ∧
    ∀ lane, ((execute c u (k + ((Mask.validated m).stages + 15))).data lane).isSome =
      ((u k).data lane).isSome := by
  have h := redraw_graph _ _ _ redrawn
  rw [(Mask.callback_exact m).1] at h
  have hl := binding.1.trans h.1
  have hs := binding.2.2.2.1
  refine ⟨hl, hl.symm ▸ h.2.2.1, hl.symm ▸ h.2.2.2, ?_, ?_⟩
  · rw [← hs]
    change syncOutput c.stages (fun j => (u j).control.sync) t = _
    rw [show (fun j => (u j).control.sync) = pulseAt k from funext pulse, isolated_sync_delivery]
  · intro lane
    rw [← hs, output_presence]
    simp

end Casper.Blocks.FineDelayFstopProgCordic

namespace Casper.Blocks.FineDelayFstopProgCordic
namespace Simulink
open Casper.Simulink

inductive Pin (n : Nat)
  | thetaFract | thetaFs | fftFs | enThetaFs | data (lane : Fin n)

variable (c : Config) (rateBits rateBP : Nat)

def inputs : Ports :=
  ⟨Pin c.lanes, (fun
    | .thetaFract => (FineDelSubBlk.Simulink.inputs (fineConfig c)).ty ()
    | .thetaFs => signedTy c.thetaBits c.thetaBinaryBits
    | .fftFs => signedTy rateBits rateBP
    | .enThetaFs => flagTy
    | .data _ => packed (2 * c.fftBits)), true⟩

def outputs : Ports := bus (Fin c.lanes) (packed (2 * c.fftBits))

def encode (x : Stream (inputs c rateBits rateBP)) (t : Nat) : Input c :=
  { control := { sync := (x t).sync
                 thetaFract := ((x t).data Pin.thetaFract).toNat
                 thetaFs := ((x t).data Pin.thetaFs).toInt
                 fftFs := ⟨((x t).data Pin.fftFs).toInt, 2 ^ rateBP - 1⟩
                 enThetaFs := ((x t).data Pin.enThetaFs).getLsbD 0 }
    data := fun i => some (unpack c.fftBits (2 * c.fftBits) ((x t).data (Pin.data i))) }

def decode (y : Output c) : PortFrame (outputs c) :=
  ⟨fun i => ((y.data i).map (fun e => pack e.value)).getD 0, y.sync⟩

def block : SimulinkBlock (inputs c rateBits rateBP) (outputs c) :=
  ⟨fun x t => decode c (execute c (encode c rateBits rateBP x) t)⟩

/-- The public relation retains the CORDIC witness and retriggerable sync history. -/
theorem spec (x : Stream (inputs c rateBits rateBP)) (t : Nat) :
    ∃ y, PublicContract c (encode c rateBits rateBP x) t y ∧
      (block c rateBits rateBP).run x t = decode c y :=
  ⟨_, complete_contract c (encode c rateBits rateBP x) t, rfl⟩

end Simulink
end Casper.Blocks.FineDelayFstopProgCordic
