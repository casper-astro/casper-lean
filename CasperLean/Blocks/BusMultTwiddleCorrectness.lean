/- Generated scalar-coefficient bus_mult semantics used by general twiddle. -/
import CasperLean.Blocks.BusMultTwiddleGenerator
import CasperLean.Blocks.BusMultTwiddleOutput
import CasperLean.Blocks.Twiddle

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The original scalar-source mask's actual optional-stream semantics. -/
theorem busMultTwiddle_sem (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hc : c.Valid) (fuel T : ℕ) (ins : Array BusMultTwiddleStream) :
    Netlist.sem fuel (busMult (c.params L m I)) ins T = busMultTwiddleRunStreams c L m I ins T := by
  rw [busMultTwiddle_generate c L m I hc]
  exact busMultTwiddleDrawing_run c L m I ins T

/-- The `subSem` used by twiddle resolves to the original verified runner. -/
theorem busMultTwiddle_subSem (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hc : c.Valid) :
    subSem (busMult (c.params L m I)) =
      .ok (fun ins T => busMultTwiddleRunStreams c L m I ins T) := by
  rw [busMultTwiddle_generate c L m I hc]
  simp [subSem,busMultTwiddleDrawing_run,pure,Except.pure]

/-- Packed data from the actual generated scalar-coefficient graph, with a
fitted coefficient pair and arbitrary raw B bus bits on a finite input prefix. -/
theorem busMultTwiddle_sem_value (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hc : c.Valid) (fuel T t : ℕ) (ins : Array BusMultTwiddleStream)
    (tyA tyB : Ty) (x y : ℕ → ℕ) (ht : t ≤ T)
    (hwA : tyA.w = 2*c.cw) (hwB : tyB.w = 2*c.n*c.iw)
    (hfit : ∀ s ≤ T, x s < 2^(2*c.cw))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (busMult (c.params L m I)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busMultTwiddleOutput c L x y t) := by
  rw [busMultTwiddle_generate c L m I hc]
  exact busMultTwiddleDrawing_run_value c L m I hc ins T t tyA tyB x y ht hwA hwB hfit hx hy

/-- Each generated output pair is the corresponding timed complex product. -/
theorem busMultTwiddle_sem_field (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hc : c.Valid) (fuel T t i : ℕ) (ins : Array BusMultTwiddleStream)
    (tyA tyB : Ty) (x y : ℕ → ℕ) (ht : t ≤ T) (hi : i < c.n)
    (hwA : tyA.w = 2*c.cw) (hwB : tyB.w = 2*c.n*c.iw)
    (hfit : ∀ s ≤ T, x s < 2^(2*c.cw))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((Netlist.sem fuel (busMult (c.params L m I)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field c.outputWidths v.bits i) =
      some (busMultComplexLaneValue c.lanes L (fun s => replicatedBits c.n (2*c.cw) (x s)) y t i).bits := by
  rw [busMultTwiddle_generate c L m I hc]
  exact busMultTwiddleDrawing_run_field c L m I hc ins T t i tyA tyB x y ht hi hwA hwB hfit hx hy

/-- Before all active latencies elapse, the original generated bus output is zero. -/
theorem busMultTwiddle_sem_startup (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hc : c.Valid) (fuel T t : ℕ) (ins : Array BusMultTwiddleStream)
    (tyA tyB : Ty) (x y : ℕ → ℕ) (ht : t ≤ T) (hstart : t < L.total)
    (hwA : tyA.w = 2*c.cw) (hwB : tyB.w = 2*c.n*c.iw)
    (hfit : ∀ s ≤ T, x s < 2^(2*c.cw))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (busMult (c.params L m I)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := 2*c.n*(c.iw+c.cw+1)},0⟩ := by
  rw [busMultTwiddle_generate c L m I hc]
  exact busMultTwiddleDrawing_run_startup c L m I hc ins T t tyA tyB x y ht hstart hwA hwB hfit hx hy

/-- The generated misc port is delayed independently by the source latency sum. -/
theorem busMultTwiddle_sem_misc_value (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (I : BusMultImpl) (hc : c.Valid) (fuel T t : ℕ) (ins : Array BusMultTwiddleStream)
    (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busMult (c.params L true I)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L.total 0 x t⟩ := by
  rw [busMultTwiddle_generate c L true I hc]
  exact busMultTwiddleDrawing_run_misc_value c L I ins T t ty x ht hx

/-- After pipeline fill, decoding both physical components yields the exact
configured fitted real and imaginary arithmetic values. -/
theorem busMultTwiddle_sem_decoded_after (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hc : c.Valid) (fuel T t i : ℕ) (ins : Array BusMultTwiddleStream)
    (tyA tyB : Ty) (x y : ℕ → ℕ) (ht : t ≤ T) (hi : i < c.n) (hfill : L.total ≤ t)
    (hwA : tyA.w = 2*c.cw) (hwB : tyB.w = 2*c.n*c.iw)
    (hfit : ∀ s ≤ T, x s < 2^(2*c.cw))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    let cfg := c.lane.cmultCfg
    let a := fun s => replicatedBits c.n (2*c.cw) (x s)
    let ar := busMultComplexAR c.lanes (a (t-L.total)) i
    let ai := busMultComplexAI c.lanes (a (t-L.total)) i
    let br := busMultComplexBR c.lanes (y (t-L.total)) i
    let bi := busMultComplexBI c.lanes (y (t-L.total)) i
    (((Netlist.sem fuel (busMult (c.params L m I)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => let p := field c.outputWidths v.bits i
        (ofBits true cfg.wo (p / 2^cfg.wo % 2^cfg.wo),ofBits true cfg.wo (p % 2^cfg.wo))) =
      some (fit cfg.o true cfg.wo (requant cfg.q (cmReal cfg ar ai br bi) (cfg.bpa+cfg.bpb) cfg.bpo),
        fit cfg.o true cfg.wo (requant cfg.q (cmImag cfg ar ai br bi) (cfg.bpa+cfg.bpb) cfg.bpo)) := by
  dsimp only
  rw [busMultTwiddle_sem_value c L m I hc fuel T t ins tyA tyB x y ht hwA hwB hfit hx hy]
  simp only [Option.map_some,busMultTwiddleOutput_field c L x y t i hi]
  have hlane : busMultComplexAt c.lanes i = c.lane := by
    simp [busMultComplexAt,BusMultTwiddleCfg.lanes,List.getElem?_eq_getElem
      (show i < (List.replicate c.n c.lane).length by simpa using hi)]
  have hwo : 0 < c.lane.cmultCfg.wo := by simp [BusMultComplexLane.cmultCfg,BusMultTwiddleCfg.lane]
  obtain ⟨hr,hj⟩ := cmOutput_decoded c.lane.cmultCfg hwo
    (busMultComplexAR c.lanes (replicatedBits c.n (2*c.cw) (x (t-L.total))) i)
    (busMultComplexAI c.lanes (replicatedBits c.n (2*c.cw) (x (t-L.total))) i)
    (busMultComplexBR c.lanes (y (t-L.total)) i) (busMultComplexBI c.lanes (y (t-L.total)) i)
  simp only [busMultComplexLaneValue,delayed_of_le 0 _ hfill,hlane]
  rw [hr,hj]

end Casper.Blocks
