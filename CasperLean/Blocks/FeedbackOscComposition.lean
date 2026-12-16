import CasperLean.Blocks.FeedbackOscClock

/-!
Compositional proof for the fixed-point, nonconjugated cmult child reached by
feedback_osc.  The represented child has its actual input, multiply, add/sub,
and converter pipeline boundaries.  Its grouped latency is proved below;
no child-correctness or output-equivalence hypothesis is required.
-/

namespace Casper.FeedbackOsc

def zeroProducts : FourProducts := ⟨0, 0, 0, 0⟩

def addProducts (p : FourProducts) : ComplexCode :=
  ⟨p.rere - p.imim, p.imre + p.reim⟩

def convertPair (nBits rBits : Nat) (mode : Rounding) (z : ComplexCode) : ComplexCode :=
  ⟨quantize nBits (rBits - 1) mode z.re,
   quantize nBits (rBits - 1) mode z.im⟩

theorem products_zero (rotation : ComplexCode) :
    products zeroCode rotation = zeroProducts := by
  simp [products, zeroCode, zeroProducts]

theorem addProducts_zero : addProducts zeroProducts = zeroCode := by rfl

theorem convertPair_zero (nBits rBits : Nat) (mode : Rounding) :
    convertPair nBits rBits mode zeroCode = zeroCode := by
  simp [convertPair, zeroCode]

theorem child_arithmetic_composition (nBits rBits : Nat) (mode : Rounding)
    (sample rotation : ComplexCode) :
    convertPair nBits rBits mode (addProducts (products sample rotation)) =
      complexMultiply nBits rBits mode sample rotation := by rfl

def pipelineStage {α β : Type} (zero : β) (latency : Nat)
    (operation : α → β) (signal : Nat → α) : Nat → β :=
  delaySpec zero latency (fun t => operation (signal t))

theorem delaySpec_map {α β : Type} (za : α) (zb : β) (d : Nat)
    (f : α → β) (hf : f za = zb) (signal : Nat → α) (t : Nat) :
    f (delaySpec za d signal t) = delaySpec zb d (fun k => f (signal k)) t := by
  unfold delaySpec
  split <;> simp_all

theorem pipelineStage_after_delay {α β : Type} (za : α) (zb : β)
    (a b : Nat) (f : α → β) (hf : f za = zb) (signal : Nat → α) :
    pipelineStage zb a f (delaySpec za b signal) =
      delaySpec zb (a + b) (fun k => f (signal k)) := by
  have hmap : (fun k => f (delaySpec za b signal k)) =
      delaySpec zb b (fun k => f (signal k)) := by
    funext k
    exact delaySpec_map za zb b f hf signal k
  unfold pipelineStage
  rw [hmap]
  funext t
  exact delaySpec_compose zb a b (fun k => f (signal k)) t

/-- The child with the source's four explicit pipeline boundaries. -/
def sourceMultiplierPipeline (c : ClockConfig) (signal : Nat → ComplexCode) :
    Nat → ComplexCode :=
  pipelineStage zeroCode c.convLatency
    (convertPair c.nBits c.rotationBits c.rounding)
    (pipelineStage zeroCode c.addLatency addProducts
      (pipelineStage zeroProducts c.multLatency (fun sample => products sample c.rotation)
        (delaySpec zeroCode 1 signal)))

theorem source_multiplier_pipeline_function (c : ClockConfig) (signal : Nat → ComplexCode) :
    sourceMultiplierPipeline c signal =
      delaySpec zeroCode c.multiplyLatency
        (fun t => complexMultiply c.nBits c.rotationBits c.rounding (signal t) c.rotation) := by
  unfold sourceMultiplierPipeline
  rw [pipelineStage_after_delay zeroCode zeroProducts c.multLatency 1
    (fun sample => products sample c.rotation) (products_zero c.rotation) signal]
  rw [pipelineStage_after_delay zeroProducts zeroCode c.addLatency (c.multLatency + 1)
    addProducts addProducts_zero (fun k => products (signal k) c.rotation)]
  rw [pipelineStage_after_delay zeroCode zeroCode c.convLatency
    (c.addLatency + (c.multLatency + 1)) (convertPair c.nBits c.rotationBits c.rounding)
    (convertPair_zero c.nBits c.rotationBits c.rounding)
    (fun k => addProducts (products (signal k) c.rotation))]
  have hlat : c.convLatency + (c.addLatency + (c.multLatency + 1)) = c.multiplyLatency := by
    unfold ClockConfig.multiplyLatency
    omega
  rw [hlat]
  rfl

theorem source_multiplier_pipeline (c : ClockConfig) (signal : Nat → ComplexCode) (t : Nat) :
    sourceMultiplierPipeline c signal t =
      delaySpec zeroCode c.multiplyLatency
        (fun k => complexMultiply c.nBits c.rotationBits c.rounding (signal k) c.rotation) t := by
  rw [source_multiplier_pipeline_function]

theorem source_multiplier_delivery (c : ClockConfig) (signal : Nat → ComplexCode) (event : Nat) :
    sourceMultiplierPipeline c signal (event + c.multiplyLatency) =
      complexMultiply c.nBits c.rotationBits c.rounding (signal event) c.rotation := by
  rw [source_multiplier_pipeline]
  exact delaySpec_delivery _ _ _ _

theorem source_multiplier_startup (c : ClockConfig) (signal : Nat → ComplexCode) (t : Nat)
    (h : t < c.multiplyLatency) : sourceMultiplierPipeline c signal t = zeroCode := by
  rw [source_multiplier_pipeline]
  exact delaySpec_startup _ _ _ _ h

theorem source_multiplier_numeric_contract (c : ClockConfig) (signal : Nat → ComplexCode)
    (event : Nat) :
    ComplexMultiplySpec c.nBits c.rotationBits c.rounding (signal event) c.rotation
      (sourceMultiplierPipeline c signal (event + c.multiplyLatency)) := by
  rw [source_multiplier_delivery]
  exact complexMultiply_contract _ _ _ _ _

end Casper.FeedbackOsc
