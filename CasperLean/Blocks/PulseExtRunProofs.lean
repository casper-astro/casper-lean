/- Exact public runner bridge for every resolved pulse_ext drawing. -/
import CasperLean.Blocks.PulseExtRunCycle
import CasperLean.Blocks.EdgeDetectComplete

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def perComputed (T : ℕ) (f : ℕ → Option TV) : SDRStream :=
  (sdrPast T (T+1) f).map (·.getD none)

def perFinished (w L : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  let edge := perStageEdge ins T
  #[some #[sdrInput ins T], some (perEdgeOutputs ins T),
    some (runBlockStreams ins T (pulseExtConstant w L) []),
    some #[perComputed T (pulseExtCountTrace w L edge)],
    some #[perComputed T (pulseExtOutputTrace w L edge)],
    some #[perComputed T (pulseExtOutputTrace w L edge)]]

theorem perCommit_expected (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrCommit 6 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive
      (perExpected w L (perStageEdge ins T) T (T+1)) = perFinished w L ins T := by
  simp [sdrCommit, perActive, perExpected, perStart, perFinished, perComputed,
    per_prim, perPrims, pulseExtCounter, List.range_succ]

theorem perFinished_size (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (perFinished w L ins T).size = 6 := by simp [perFinished]

theorem perFinished_complete (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    ∀ i < 6, ((perFinished w L ins T)[i]!).isSome = true := by
  intro i hi
  interval_cases i <;> simp [perFinished]

/-- The original runSchedule reaches a fully computed table, with no environmental
assumption about the feedback and no evaluator/runner equivalence hypothesis. -/
theorem perSchedule (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runSchedule (pulseExtDrawing w L) ins T = perFinished w L ins T := by
  have hc : ∀ i < (pulseExtDrawing w L).blocks.length,
      ((perFinished w L ins T)[i]!).isSome = true := by
    simpa [per_length] using perFinished_complete w L ins T
  have hs : (perFinished w L ins T).size = (pulseExtDrawing w L).blocks.length := by
    simp [perFinished_size, per_length]
  have hf := runScan_complete (pulseExtDrawing w L) ins T (perFinished w L ins T) hc
  have hr := runResidual_complete (pulseExtDrawing w L) ins T (perFinished w L ins T) hs hc
  have hres := perResidual_start w L ins T
  rw [perReplay_trace, perCommit_expected] at hres
  have hlist : List.range 8 = [0,1,2,3,4,5,6,7] := by decide
  unfold runSchedule
  simp only [List.size_toArray, per_length, hlist]
  simp [List.forIn_cons, per_scan0, per_scan1, hres, hf, hr, pure, bind, Id.run]

theorem perCollect (w L T : ℕ) (st : RunState) :
    runCollect (pulseExtDrawing w L) T st =
      #[((st[5]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect, pulseExtDrawing, pulseExtEdge, pulseExtConstant,
    pulseExtCounter, List.range_succ, List.findIdx?_cons]

/-- Exact execution equation for Netlist.run, including absent and changing-type
input words, all widths and resolved constants, and every finite horizon. -/
theorem pulseExtDrawing_run (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (pulseExtDrawing w L).run ins T =
      #[perComputed T (pulseExtOutputTrace w L (perStageEdge ins T))] := by
  rw [run_eq_schedule, perSchedule, perCollect]
  simp [perFinished]

theorem perComputed_get (T t : ℕ) (f : ℕ → Option TV) (ht : t ≤ T) :
    ((perComputed T f)[t]?).getD none = f t := by
  simp [perComputed, sdrPast, show t < T+1 by omega, ht]

@[simp] theorem perComputed_size (T : ℕ) (f : ℕ → Option TV) :
    (perComputed T f).size = T+1 := by
  simp [perComputed]

/-- Exact public model output sample through the actual optimized runner. -/
theorem pulseExtDrawing_run_sample (w L : ℕ) (ins : Array SDRStream) (T t : ℕ)
    (ht : t ≤ T) :
    (((pulseExtDrawing w L).run ins T)[0]?.bind (·[t]?)).getD none =
      pulseExtOutputTrace w L (perStageEdge ins T) t := by
  rw [pulseExtDrawing_run]
  simpa using perComputed_get T t (pulseExtOutputTrace w L (perStageEdge ins T)) ht

/-- The internal counter row has the same checked primitive transition trace. -/
theorem pulseExtDrawing_counter_sample (w L : ℕ) (ins : Array SDRStream) (T t : ℕ)
    (ht : t ≤ T) :
    (((runSchedule (pulseExtDrawing w L) ins T)[3]!).bind
      (fun ports => ports[0]?.bind (·[t]?))).getD none =
      pulseExtCountTrace w L (perStageEdge ins T) t := by
  rw [perSchedule]
  simpa [perFinished] using
    perComputed_get T t (pulseExtCountTrace w L (perStageEdge ins T)) ht

/-- Output presence as an interface shape is independent of sample presence. -/
theorem pulseExtDrawing_run_shape (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    ((pulseExtDrawing w L).run ins T).size = 1 ∧
      (((pulseExtDrawing w L).run ins T)[0]?.getD #[]).size = T+1 := by
  simp [pulseExtDrawing_run]

/-- Sampling the internal edge block is sampling its actual certified runner. -/
theorem perStageEdge_sem (ins : Array SDRStream) (T t : ℕ) :
    perStageEdge ins T t =
      ((Netlist.sem 0 (edgeDetect "Rising" "Active High") #[sdrInput ins T] T)[0]?.bind
        (·[t]?)).getD none := by
  unfold perStageEdge perEdgeOutputs
  rw [run_sample_default]
  unfold pulseExtEdge
  exact run_lib_sample ins T "casper_library_misc/edge_detect"
    [("edge", "Rising"), ("polarity", "Active High")] 1 1
    (Netlist.sem 0 (edgeDetect "Rising" "Active High")) [sdrInput ins T] 0 t (by decide)

/-- Discharged child composition for arbitrary optional words, including its
width-limited inversion, metadata equality check, and initialization. -/
theorem perStageEdge_word (ins : Array SDRStream) (T t : ℕ) (ht : t ≤ T) :
    perStageEdge ins T t =
      EdgeWordContract .rising true (fun u => (ins[0]?.bind (·[u]?)).getD none) t := by
  rw [perStageEdge_sem]
  have h := edgeDetect_word_complete .rising true 0 T t #[sdrInput ins T] ht
  simpa [EdgeKind.mask, edgePolarity, EdgeWordContract, sdrInput,
    show t < T+1 by omega, show t-1 < T+1 by omega] using h

/-- Every present Boolean history gives the exact internal rising-edge event. -/
theorem perStageEdge_bool (ins : Array SDRStream) (T t : ℕ) (x : ℕ → Bool)
    (hx : ∀ u ≤ T, (ins[0]?.bind (·[u]?)).getD none = some (edgeBit (x u)))
    (ht : t ≤ T) :
    perStageEdge ins T t =
      some (edgeBit (edgeSpec .rising true (x t) (edgePrevious x t))) := by
  rw [perStageEdge_sem]
  apply edgeDetect_sem_value .rising true 0 #[sdrInput ins T] T x ?_ t ht
  intro u hu
  simpa [sdrInput, show u < T+1 by omega] using hx u hu

end Casper.Blocks
