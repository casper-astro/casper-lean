/- Exact public runner bridge for every resolved pulse_ext drawing. -/
import CasperLean.Blocks.PulseExtRunCycle
import CasperLean.Blocks.EdgeDetectComplete

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def perComputed (T : ℕ) (f : ℕ → Option TV) : SDRStream :=
  (sdrPast T (T+1) f).map (·.getD none)

def perFinished (w L : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  let edge := perStageEdge ins T
  let act := perStageActive ins T
  #[some #[sdrInput ins T], some (perEdgeOutputs ins T),
    some (runBlockStreams ins T (pulseExtConstant w L) []),
    some #[perComputed T (pulseExtCountStepTrace w L edge act)],
    some (perOneOutputs ins T), some (perActiveOutputs ins T),
    some #[perComputed T (pulseExtRelStepTrace w L edge act)],
    some #[perComputed T (pulseExtOutputStepTrace w L edge act)],
    some #[perComputed T (pulseExtOutputStepTrace w L edge act)]]

theorem perCommit_expected (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrCommit 9 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive
      (perExpected w L (perStageEdge ins T) (perStageActive ins T) T (T+1)) =
      perFinished w L ins T := by
  simp [sdrCommit, perActive, perExpected, perStart, perFinished, perComputed,
    per_prim, perPrims, pulseExtCounter, pulseExtGate, List.range_succ]

theorem perFinished_size (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (perFinished w L ins T).size = 9 := by simp [perFinished]

theorem perFinished_complete (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    ∀ i < 9, ((perFinished w L ins T)[i]!).isSome = true := by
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
  have hlist : List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] := by decide
  unfold runSchedule
  simp only [List.size_toArray, per_length, hlist]
  simp [List.forIn_cons, per_scan0, per_scan1, hres, hf, hr, pure, bind, Id.run]

theorem perCollect (w L T : ℕ) (st : RunState) :
    runCollect (pulseExtDrawing w L) T st =
      #[((st[8]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect, pulseExtDrawing, pulseExtEdge, pulseExtConstant,
    pulseExtCounter, pulseExtOne, pulseExtActive, pulseExtGate,
    List.range_succ, List.findIdx?_cons]

theorem perOneOutputs_get (ins : Array SDRStream) (T t : ℕ) (ht : t ≤ T) :
    (((perOneOutputs ins T)[0]?.getD (Array.replicate (T+1) none))[t]?).getD none =
      some (edgeBit true) := by
  simp [perOneOutputs, runBlockStreams, pulseExtOne, Prim.stateful, Prim.latency,
    Prim.evalComb, edgeBit, show t < T+1 by omega]
  decide

theorem perStageActive_eq (ins : Array SDRStream) (T t : ℕ) (ht : t ≤ T) :
    perStageActive ins T t = pulseExtActiveTrace (perStageEdge ins T) t := by
  let oneS := (perOneOutputs ins T)[0]?.getD (Array.replicate (T+1) none)
  let edgeS := (perEdgeOutputs ins T)[0]?.getD (Array.replicate (T+1) none)
  let states : ℕ → Option TV × Array (Option TV) := fun k =>
    (pulseExtActiveTrace (perStageEdge ins T) k,
     (List.range k).toArray.map (pulseExtActiveTrace (perStageEdge ins T)))
  have h0 : pulseExtActive.initState [(oneS[0]?).getD none, (edgeS[0]?).getD none] =
      pulseExtActiveTrace (perStageEdge ins T) 0 := by
    have hone0 : (oneS[0]?).getD none = some (edgeBit true) :=
      perOneOutputs_get ins T 0 (Nat.zero_le T)
    rw [hone0]
    rfl
  have hseq := per_forIn_sequence (List.range (T+1)) states
    (fun u (acc : Option TV × Array (Option TV)) =>
      (pure (.yield (pulseExtActive.stepState acc.1
        [(oneS[u]?).getD none, (edgeS[u]?).getD none], acc.2.push acc.1)) :
        Id (ForInStep (Option TV × Array (Option TV))))) (by
      intro i hi
      have hiT : i ≤ T := by simp only [List.length_range] at hi; omega
      simp only [List.getElem_range]
      have hone : (oneS[i]?).getD none = some (edgeBit true) := perOneOutputs_get ins T i hiT
      have hedge : (edgeS[i]?).getD none = perStageEdge ins T i := rfl
      have hpush : ((List.range i).toArray.map (pulseExtActiveTrace (perStageEdge ins T))).push
          (pulseExtActiveTrace (perStageEdge ins T) i) =
          (List.range (i+1)).toArray.map (pulseExtActiveTrace (perStageEdge ins T)) := by
        apply Array.ext
        · simp
        · intro k hk1 hk2
          have hki_le : k ≤ i := by simp at hk1; omega
          by_cases hki : k < i
          · simp [Array.getElem_push, hki]
          · have hkeq : k = i := by omega
            subst hkeq
            simp [Array.getElem_push]
      simp only [states, hone, hedge, hpush, pure]
      rfl)
  have hloop : forIn (List.range (T+1)) (states 0)
      (fun u (acc : Option TV × Array (Option TV)) =>
        (pure (.yield (pulseExtActive.stepState acc.1
          [(oneS[u]?).getD none, (edgeS[u]?).getD none], acc.2.push acc.1)) :
          Id (ForInStep (Option TV × Array (Option TV))))) =
      (pure (states (T+1)) : Id (Option TV × Array (Option TV))) := by
    simpa only [List.length_range] using hseq
  unfold perStageActive perActiveOutputs
  have hrun : runBlockStreams ins T pulseExtActive [oneS, edgeS] =
      #[(states (T+1)).2] := by
    simp only [runBlockStreams, pulseExtActive, Prim.stateful, ↓reduceIte, List.map]
    change Id.run (do
      let __s ← forIn (List.range (T+1))
        ((Prim.regRE false true 0).initState [(oneS[0]?).getD none, (edgeS[0]?).getD none], #[])
        (fun u __s => (pure (.yield ((Prim.regRE false true 0).stepState __s.1
          [(oneS[u]?).getD none, (edgeS[u]?).getD none], __s.2.push __s.1)) :
          Id (ForInStep (Option TV × Array (Option TV)))))
      pure #[__s.2]) = _
    have hinit : ((Prim.regRE false true 0).initState
        [(oneS[0]?).getD none, (edgeS[0]?).getD none], (#[] : Array (Option TV))) = states 0 := by
      change (pulseExtActive.initState [(oneS[0]?).getD none, (edgeS[0]?).getD none], #[]) = _
      rw [h0]
      simp [states]
    rw [hinit]
    change Id.run (do
      let __s ← forIn (List.range (T+1)) (states 0)
        (fun u (acc : Option TV × Array (Option TV)) =>
          (pure (.yield (pulseExtActive.stepState acc.1
            [(oneS[u]?).getD none, (edgeS[u]?).getD none], acc.2.push acc.1)) :
            Id (ForInStep (Option TV × Array (Option TV)))))
      pure #[__s.2]) = _
    rw [hloop]
    rfl
  change (((runBlockStreams ins T pulseExtActive [oneS, edgeS])[0]?.getD
    (Array.replicate (T+1) none))[t]?).getD none = _
  rw [hrun]
  simp [states, show t < T+1 by omega]

theorem pulseExtCountStepTrace_congr_act (w L t : ℕ) (edge a b : ℕ → Option TV)
    (h : ∀ u < t, a u = b u) :
    pulseExtCountStepTrace w L edge a t = pulseExtCountStepTrace w L edge b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pulseExtCountStepTrace]
    rw [ih (fun u hu => h u (by omega)), h t (by omega)]

theorem pulseExtOutputStepTrace_congr_act (w L t : ℕ) (edge a b : ℕ → Option TV)
    (h : ∀ u ≤ t, a u = b u) :
    pulseExtOutputStepTrace w L edge a t = pulseExtOutputStepTrace w L edge b t := by
  unfold pulseExtOutputStepTrace
  rw [h t (le_refl t), pulseExtCountStepTrace_congr_act w L t edge a b (fun u hu => h u (by omega))]

theorem perComputed_get (T t : ℕ) (f : ℕ → Option TV) (ht : t ≤ T) :
    ((perComputed T f)[t]?).getD none = f t := by
  simp [perComputed, sdrPast, show t < T+1 by omega, ht]

@[simp] theorem perComputed_size (T : ℕ) (f : ℕ → Option TV) :
    (perComputed T f).size = T+1 := by
  simp [perComputed]

/-- Exact execution equation for Netlist.run. -/
theorem pulseExtDrawing_run (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (pulseExtDrawing w L).run ins T =
      #[perComputed T (pulseExtOutputTrace w L (perStageEdge ins T))] := by
  rw [run_eq_schedule, perSchedule, perCollect]
  have harr : perComputed T
      (pulseExtOutputStepTrace w L (perStageEdge ins T) (perStageActive ins T)) =
      perComputed T (pulseExtOutputTrace w L (perStageEdge ins T)) := by
    apply Array.ext
    · simp
    · intro t ht1 ht2
      have ht : t ≤ T := by simp at ht1; omega
      have heq : pulseExtOutputStepTrace w L (perStageEdge ins T) (perStageActive ins T) t =
          pulseExtOutputTrace w L (perStageEdge ins T) t :=
        pulseExtOutputStepTrace_congr_act w L t (perStageEdge ins T) (perStageActive ins T)
          (pulseExtActiveTrace (perStageEdge ins T))
          (fun u hu => perStageActive_eq ins T u (by omega))
      simp [perComputed, sdrPast, ht, heq]
  simp [perFinished, harr]

/-- Exact public model output sample through the actual optimized runner. -/
theorem pulseExtDrawing_run_sample (w L : ℕ) (ins : Array SDRStream) (T t : ℕ)
    (ht : t ≤ T) :
    (((pulseExtDrawing w L).run ins T)[0]?.bind (·[t]?)).getD none =
      pulseExtOutputTrace w L (perStageEdge ins T) t := by
  rw [pulseExtDrawing_run]
  simpa using perComputed_get T t (pulseExtOutputTrace w L (perStageEdge ins T)) ht

/-- The internal counter row (index 3) has the checked primitive transition trace. -/
theorem pulseExtDrawing_counter_sample (w L : ℕ) (ins : Array SDRStream) (T t : ℕ)
    (ht : t ≤ T) :
    (((runSchedule (pulseExtDrawing w L) ins T)[3]!).bind
      (fun ports => ports[0]?.bind (·[t]?))).getD none =
      pulseExtCountTrace w L (perStageEdge ins T) t := by
  rw [perSchedule]
  have hstep : (((perFinished w L ins T)[3]!).bind
      (fun ports => ports[0]?.bind (·[t]?))).getD none =
      pulseExtCountStepTrace w L (perStageEdge ins T) (perStageActive ins T) t := by
    simpa [perFinished] using
      perComputed_get T t (pulseExtCountStepTrace w L (perStageEdge ins T) (perStageActive ins T)) ht
  rw [hstep]
  exact pulseExtCountStepTrace_congr_act w L t (perStageEdge ins T) (perStageActive ins T)
    (pulseExtActiveTrace (perStageEdge ins T))
    (fun u hu => perStageActive_eq ins T u (by omega))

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
