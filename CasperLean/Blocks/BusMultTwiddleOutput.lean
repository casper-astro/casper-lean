/- Field and startup consequences of the exact routed twiddle multiplier output. -/
import CasperLean.Blocks.BusMultTwiddleRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Every complex result occupies twice the configured component width. -/
def BusMultTwiddleCfg.outputWidths (c : BusMultTwiddleCfg) : List ℕ :=
  List.replicate c.n (2*(c.iw+c.cw+1))

theorem busMultTwiddleOutput_widths (c : BusMultTwiddleCfg) :
    busMultComplexOutputWidths c.lanes = c.outputWidths := by
  simp [BusMultTwiddleCfg.outputWidths,BusMultTwiddleCfg.lanes,
    busMultComplexOutputWidths,BusMultTwiddleCfg.lane]

/-- The selected packed output pair is the corresponding timed cmult result. -/
theorem busMultTwiddleOutput_field (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (x y : ℕ → ℕ) (t i : ℕ) (hi : i < c.n) :
    field c.outputWidths (busMultTwiddleOutput c L x y t).bits i =
      (busMultComplexLaneValue c.lanes L (fun s => replicatedBits c.n (2*c.cw) (x s)) y t i).bits := by
  rw [← busMultTwiddleOutput_widths]
  exact busMultComplexOutput_field c.lanes L _ y t i (by simpa [BusMultTwiddleCfg.lanes] using hi)

/-- All output bits are zero before the configured multiplier, adder and converter latencies elapse. -/
theorem busMultTwiddleOutput_startup (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (x y : ℕ → ℕ) (t : ℕ) (ht : t < L.total) :
    busMultTwiddleOutput c L x y t = ⟨{w := 2*c.n*(c.iw+c.cw+1)},0⟩ := by
  have h := busMultComplexOutput_startup c.lanes L (fun s => replicatedBits c.n (2*c.cw) (x s)) y t ht
  have hw : (c.outputWidths).sum = 2*c.n*(c.iw+c.cw+1) := by
    simp [BusMultTwiddleCfg.outputWidths]
    ring
  simpa [busMultTwiddleOutput,busMultTwiddleOutput_widths,hw] using h

/-- Fieldwise consequence for the certified actual drawing runner. -/
theorem busMultTwiddleDrawing_run_field (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hc : c.Valid) (ins : Array BusMultTwiddleStream)
    (T t i : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ) (ht : t ≤ T) (hi : i < c.n)
    (hwA : tyA.w = 2*c.cw) (hwB : tyB.w = 2*c.n*c.iw)
    (hfit : ∀ s ≤ T, x s < 2^(2*c.cw))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((((busMultTwiddleDrawing c L m I).run ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field c.outputWidths v.bits i) =
      some (busMultComplexLaneValue c.lanes L (fun s => replicatedBits c.n (2*c.cw) (x s)) y t i).bits := by
  rw [busMultTwiddleDrawing_run_value c L m I hc ins T t tyA tyB x y ht hwA hwB hfit hx hy]
  simp [busMultTwiddleOutput_field c L x y t i hi]

/-- Actual drawing output startup on the same finite-prefix domain. -/
theorem busMultTwiddleDrawing_run_startup (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hc : c.Valid) (ins : Array BusMultTwiddleStream)
    (T t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ) (ht : t ≤ T) (hstart : t < L.total)
    (hwA : tyA.w = 2*c.cw) (hwB : tyB.w = 2*c.n*c.iw)
    (hfit : ∀ s ≤ T, x s < 2^(2*c.cw))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((busMultTwiddleDrawing c L m I).run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := 2*c.n*(c.iw+c.cw+1)},0⟩ := by
  rw [busMultTwiddleDrawing_run_value c L m I hc ins T t tyA tyB x y ht hwA hwB hfit hx hy,
    busMultTwiddleOutput_startup c L x y t hstart]

end Casper.Blocks
