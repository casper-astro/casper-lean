import CasperLean.Blocks.DelayBramFamilyOptional

namespace Casper.DelayBram

open Casper.Blocks Casper.HW

/-- A finite public-input prefix; absent ports and absent cycles are none. -/
def optionalPrefix (ins : Array (Array (Option TV))) (T port : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[port]?.bind (·[t]?)).getD none

/-- Independent address schedule: clock rank in synchronous mode, or the rank
of nonzero enable events in enabled mode, reduced modulo the logical ring size. -/
def optionalCounterSpec (D L : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t =>
    some ⟨{w := delayBramBitwidth D},
      (if gated then enabledCount
        (fun s => optionalHigh ((optionalPrefix ins T 1).getD s none)) t else t) % (D-L)⟩

/-- Reference RAM interface assembled from the public inputs and independently
specified counter, preserving the source's shared write/read enable wiring. -/
def optionalRamInputs (D L : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  if gated then
    #[optionalCounterSpec D L true ins T, optionalPrefix ins T 0,
      optionalPrefix ins T 1, optionalPrefix ins T 1]
  else
    #[optionalCounterSpec D L false ins T, optionalPrefix ins T 0,
      (List.range (T+1)).toArray.map fun _ => some ⟨{w := 1, bool := true}, 1⟩]

/-- RAM outputs determined by the last-write reference memory and held read
observations. The enabled workaround fixes RAM latency to one clock. -/
def optionalRamArray (D L : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (Array.range (T+1)).map
    (optionalRamSpec (2 ^ delayBramBitwidth D) (if gated then 1 else L) gated
      (optionalRamInputs D L gated ins T))

/-- Independent reference for each generated enabled stage. Every stage selects
its newest admitted optional input, so none is propagated exactly when admitted. -/
def optionalStageSpec (D L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    ℕ → Array (Option TV)
  | 0 => optionalRamArray D L true ins T
  | k+1 => (List.range (T+1)).toArray.map
      (optionalRegisterSpec #[optionalStageSpec D L ins T k, optionalPrefix ins T 1])

/-- Full independent optional output contract for configurations with a public
dout. It calls no block generator, interpreter, counter, RAM or delay primitive. -/
def optionalOutputs (D L : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  if gated then #[optionalStageSpec D L ins T (L-1)]
  else #[optionalRamArray D L false ins T]

theorem optional_sync_counter (D L T : ℕ) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) :
    delayBramCounterStream D L T = optionalCounterSpec D L false ins T := by
  have hR : D-L-1+1 = D-L := by omega
  simp [delayBramCounterStream,
    countLimitedSem_sync _ _ (delayBramSync_limit_fits D L hD),
    optionalCounterSpec, hR]

theorem optional_enabled_counter (D L T : ℕ) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) :
    delayBramEnabledCounterStream D L ins T = optionalCounterSpec D L true ins T := by
  have hR : D-L-1+1 = D-L := by omega
  rw [delayBramEnabledCounterStream,
    optional_counter_contract _ _ _ (delayBramSync_limit_fits D L hD)]
  simp [optionalCounterSpec, optionalPrefix, delayBramEnabledInputStream,
    spramInput, hR]

theorem optional_sync_ram (D L T : ℕ) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) :
    delayBramSyncRunStream D L ins T = optionalRamArray D L false ins T := by
  rw [delayBramSyncRunStream, optional_ram_contract,
    optional_sync_counter D L T hD ins]
  simp [optionalRamArray, optionalRamInputs, optionalPrefix,
    delayBramInputStream, delayBramWriteStream]

theorem optional_enabled_ram (D L T : ℕ) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) :
    delayBramEnabledRamStream D L ins T = optionalRamArray D L true ins T := by
  rw [delayBramEnabledRamStream, optional_ram_contract,
    optional_enabled_counter D L T hD ins]
  simp [optionalRamArray, optionalRamInputs, optionalPrefix, delayBramEnabledInputStream]

theorem optional_enabled_stage (D L T k : ℕ) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) :
    delayBramEnabledStageStream D L ins T k = optionalStageSpec D L ins T k := by
  induction k with
  | zero => exact optional_enabled_ram D L T hD ins
  | succ k ih =>
    rw [delayBramEnabledStageStream, optional_register_contract, ih]
    simp [optionalStageSpec, optionalPrefix, delayBramEnabledInputStream]

/-- The complete synchronous drawing's actual optimized Netlist.run refines
the independent optional-memory contract on every finite input history. -/
theorem optional_sync_run (D L : ℕ) (dsp : Bool) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (delayBramSyncDrawing D L dsp).run ins T = optionalOutputs D L false ins T := by
  rw [delayBramSyncDrawing_run, optional_sync_ram D L T hD ins]
  rfl

/-- The entire enabled generated drawing, including its RAM workaround and all
L-1 explicit stages, refines the independent optional contract for arbitrary
histories. No presence, fixed-type or canonical enable assumption is used. -/
theorem optional_enabled_run (D L : ℕ) (dsp : Bool) (hD : L+1 < D) (hL : 2 ≤ L)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (delayBramEnabledDrawing D L dsp).run ins T = optionalOutputs D L true ins T := by
  rw [delayBramEnabledDrawing_run D L dsp hL, delayBramEnabledRunStream,
    optional_enabled_stage D L T (L-1) hD ins]
  rfl

theorem optional_sync_sem (D L : ℕ) (dsp : Bool) (hD : L+1 < D)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (delayBram (delayBramSyncParams D L dsp)) ins T =
      optionalOutputs D L false ins T := by
  rw [delayBramSync_sem D L dsp hD, optional_sync_ram D L T hD ins]
  rfl

theorem optional_enabled_sem (D L : ℕ) (dsp : Bool) (hD : L+1 < D) (hL : 2 ≤ L)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (delayBram (delayBramEnabledParams D L dsp)) ins T =
      optionalOutputs D L true ins T := by
  rw [delayBramEnabled_sem D L dsp hL hD, delayBramEnabledRunStream,
    optional_enabled_stage D L T (L-1) hD ins]
  rfl

theorem optional_stage_size (D L T k : ℕ) (ins : Array (Array (Option TV))) :
    (optionalStageSpec D L ins T k).size = T+1 := by
  cases k <;> simp [optionalStageSpec, optionalRamArray]

/-- Every public-output branch produces exactly one stream of T+1 optional
samples. Data absence changes sample values, not the stream shape. -/
theorem optional_output_shape (D L T : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) :
    (optionalOutputs D L gated ins T).size = 1 ∧
      ((optionalOutputs D L gated ins T)[0]!).size = T+1 := by
  cases gated <;> simp [optionalOutputs, optionalRamArray, optional_stage_size]

theorem optional_prefix_value (ins : Array (Array (Option TV))) (T j s : ℕ)
    (hs : s ≤ T) : (optionalPrefix ins T j).getD s none = spramInput ins j s := by
  simp [optionalPrefix, spramInput_eq_sample, Array.getD_eq_getD_getElem?,
    show s < T+1 by omega]

theorem optional_count_prefix (en en' : ℕ → Bool) (t : ℕ)
    (h : ∀ s, s < t → en s = en' s) : enabledCount en t = enabledCount en' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [enabledCount, enabledCount, h t (by omega),
      ih (by intro s hs; exact h s (by omega))]

theorem optional_counter_prefix (D L horizon T T' t : ℕ) (gated : Bool)
    (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 2 horizon ins ins') (hT : horizon ≤ T)
    (hT' : horizon ≤ T') (ht : t ≤ horizon) :
    (optionalCounterSpec D L gated ins T).getD t none =
      (optionalCounterSpec D L gated ins' T').getD t none := by
  have hc := optional_count_prefix
    (fun s => optionalHigh ((optionalPrefix ins T 1).getD s none))
    (fun s => optionalHigh ((optionalPrefix ins' T' 1).getD s none)) t
    (by
      intro s hs
      rw [optional_prefix_value ins T 1 s (by omega),
        optional_prefix_value ins' T' 1 s (by omega), h 1 (by omega) s (by omega)])
  simp only [Array.getD_eq_getD_getElem?] at hc
  cases gated <;> simp [optionalCounterSpec, Array.getD_eq_getD_getElem?,
    show t < T+1 by omega, show t < T'+1 by omega, hc]

theorem optional_ram_inputs_prefix (D L horizon T T' : ℕ) (gated : Bool)
    (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 2 horizon ins ins') (hT : horizon ≤ T)
    (hT' : horizon ≤ T') :
    optionalInputsAgree 4 horizon
      (optionalRamInputs D L gated ins T) (optionalRamInputs D L gated ins' T') := by
  have hp (j s : ℕ) (hj : j < 2) (hs : s ≤ horizon) :
      (optionalPrefix ins T j).getD s none = (optionalPrefix ins' T' j).getD s none := by
    rw [optional_prefix_value ins T j s (by omega),
      optional_prefix_value ins' T' j s (by omega)]
    exact h j hj s hs
  intro j hj s hs
  cases gated with
  | false =>
    interval_cases j
    · simpa [optionalRamInputs, spramInput] using
        optional_counter_prefix D L horizon T T' s false ins ins' h hT hT' hs
    · simpa [optionalRamInputs, spramInput] using hp 0 s (by omega) hs
    · simp [optionalRamInputs, spramInput, Array.getD_eq_getD_getElem?,
        show s < T+1 by omega, show s < T'+1 by omega]
    · simp [optionalRamInputs, spramInput]
  | true =>
    interval_cases j
    · simpa [optionalRamInputs, spramInput] using
        optional_counter_prefix D L horizon T T' s true ins ins' h hT hT' hs
    · simpa [optionalRamInputs, spramInput] using hp 0 s (by omega) hs
    · simpa [optionalRamInputs, spramInput] using hp 1 s (by omega) hs
    · simpa [optionalRamInputs, spramInput] using hp 1 s (by omega) hs

theorem optional_ram_array_prefix (D L horizon T T' t : ℕ) (gated : Bool)
    (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 2 horizon ins ins') (hT : horizon ≤ T)
    (hT' : horizon ≤ T') (ht : t ≤ horizon) :
    (optionalRamArray D L gated ins T).getD t none =
      (optionalRamArray D L gated ins' T').getD t none := by
  have hr := optional_ram_prefix (2 ^ delayBramBitwidth D)
    (if gated then 1 else L) horizon t gated
    (optionalRamInputs D L gated ins T) (optionalRamInputs D L gated ins' T')
    (optional_ram_inputs_prefix D L horizon T T' gated ins ins' h hT hT') ht
  simpa [optionalRamArray, Array.getD_eq_getD_getElem?,
    show t < T+1 by omega, show t < T'+1 by omega] using hr

theorem optional_stage_prefix (D L horizon T T' k : ℕ)
    (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 2 horizon ins ins') (hT : horizon ≤ T)
    (hT' : horizon ≤ T') :
    ∀ t, t ≤ horizon → (optionalStageSpec D L ins T k).getD t none =
      (optionalStageSpec D L ins' T' k).getD t none := by
  induction k with
  | zero =>
    intro t ht
    exact optional_ram_array_prefix D L horizon T T' t true ins ins' h hT hT' ht
  | succ k ih =>
    intro t ht
    have hp : optionalInputsAgree 2 horizon
        #[optionalStageSpec D L ins T k, optionalPrefix ins T 1]
        #[optionalStageSpec D L ins' T' k, optionalPrefix ins' T' 1] := by
      intro j hj s hs
      interval_cases j
      · simpa [spramInput] using ih s hs
      · have he : (optionalPrefix ins T 1).getD s none =
            (optionalPrefix ins' T' 1).getD s none := by
          rw [optional_prefix_value ins T 1 s (by omega),
            optional_prefix_value ins' T' 1 s (by omega)]
          exact h 1 (by omega) s hs
        simpa [spramInput] using he
    have hr := optional_register_prefix horizon t
      #[optionalStageSpec D L ins T k, optionalPrefix ins T 1]
      #[optionalStageSpec D L ins' T' k, optionalPrefix ins' T' 1] hp ht
    simpa [optionalStageSpec, Array.getD_eq_getD_getElem?,
      show t < T+1 by omega, show t < T'+1 by omega] using hr

/-- Full optional-output causality and finite-horizon consistency. A prefix may
contain arbitrary missing or malformed samples; extending the run horizon or
changing future inputs cannot change any output in the common prefix. -/
theorem optional_outputs_prefix (D L horizon T T' t : ℕ) (gated : Bool)
    (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 2 horizon ins ins') (hT : horizon ≤ T)
    (hT' : horizon ≤ T') (ht : t ≤ horizon) :
    spramInput (optionalOutputs D L gated ins T) 0 t =
      spramInput (optionalOutputs D L gated ins' T') 0 t := by
  cases gated with
  | false =>
    simpa [optionalOutputs, spramInput] using
      optional_ram_array_prefix D L horizon T T' t false ins ins' h hT hT' ht
  | true =>
    simpa [optionalOutputs, spramInput] using
      optional_stage_prefix D L horizon T T' (L-1) ins ins' h hT hT' t ht

theorem optional_sync_run_prefix (D L horizon T T' t : ℕ) (dsp : Bool)
    (hD : L+1 < D) (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 2 horizon ins ins') (hT : horizon ≤ T)
    (hT' : horizon ≤ T') (ht : t ≤ horizon) :
    spramInput ((delayBramSyncDrawing D L dsp).run ins T) 0 t =
      spramInput ((delayBramSyncDrawing D L dsp).run ins' T') 0 t := by
  rw [optional_sync_run D L dsp hD ins T, optional_sync_run D L dsp hD ins' T']
  exact optional_outputs_prefix D L horizon T T' t false ins ins' h hT hT' ht

theorem optional_enabled_run_prefix (D L horizon T T' t : ℕ) (dsp : Bool)
    (hD : L+1 < D) (hL : 2 ≤ L) (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 2 horizon ins ins') (hT : horizon ≤ T)
    (hT' : horizon ≤ T') (ht : t ≤ horizon) :
    spramInput ((delayBramEnabledDrawing D L dsp).run ins T) 0 t =
      spramInput ((delayBramEnabledDrawing D L dsp).run ins' T') 0 t := by
  rw [optional_enabled_run D L dsp hD hL ins T,
    optional_enabled_run D L dsp hD hL ins' T']
  exact optional_outputs_prefix D L horizon T T' t true ins ins' h hT hT' ht

end Casper.DelayBram
