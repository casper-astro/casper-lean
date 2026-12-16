import CasperLean.Blocks.DecFirAsync

/-!
# Event identities, controls, progress, and prefix consistency

Transport carries an input-clock identity independently of the payload.
Its exact enabled-event index is proved for every stage and arbitrary history.
Repeated observations while stalled are held state, not duplicate admissions.
All-clock delivery is a productive input-side witness, not an assumption that
an output appears. The arithmetic stages advance together.
-/

namespace CasperLean.DecFirAsync

open CasperLean.FirTapAsync CasperLean.FirColAsync

theorem activeEnable_continuous (c : Config) :
    activeEnable c (fun _ => true) = (fun _ => true) := by
  funext t
  simp [activeEnable]

/-- Erasing the data leaves exactly `stage` enabled registers initialized with
no source event. The public input introduces its own unique clock. -/
theorem wire_origin_contract (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (stage t : Nat) :
    (wirePort c initial dv input stage t).origin =
      pipeOrigin stage (activeEnable c dv) t := by
  induction stage generalizing t with
  | zero => rfl
  | succ k ih =>
      let child := columnConfig c (stageColumn c k)
      change (pipeOut 1 (wireInitial initial k) (activeEnable c dv)
        (fun u => decodePort child (wirePort c initial dv input k u)) t).origin = _
      calc
        _ = pipeOut 1 (fun _ => none) (activeEnable c dv)
            (fun u => (wirePort c initial dv input k u).origin) t :=
          (pipeOut_map WireSample.origin 1 (wireInitial initial k) (activeEnable c dv)
            (fun u => decodePort child (wirePort c initial dv input k u)) t).symm
        _ = pipeOut 1 (fun _ => none) (activeEnable c dv)
            (pipeOrigin k (activeEnable c dv)) t := by
          have he : (fun u => (wirePort c initial dv input k u).origin) =
              pipeOrigin k (activeEnable c dv) := funext ih
          rw [he]
        _ = pipeOrigin (k + 1) (activeEnable c dv) t := by
          change pipeOut 1 (fun _ => none) (activeEnable c dv)
            (pipeOut k (fun _ => none) (activeEnable c dv) some) t =
              pipeOut (k + 1) (fun _ => none) (activeEnable c dv) some t
          rw [pipeOut_compose, pipeConcatInit_constant]

theorem wire_startup_iff (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (d t : Nat) :
    (wirePort c initial dv input (d + 1) t).origin = none ↔
      serviceCount (activeEnable c dv) t ≤ d := by
  rw [wire_origin_contract]
  exact pipeOrigin_startup_iff d _ t

/-- Complete event identification: admission, strict earlier input clock, and
exact difference in the input-side service counter. -/
theorem wire_event_iff (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (d t n : Nat) :
    (wirePort c initial dv input (d + 1) t).origin = some n ↔
      activeEnable c dv n = true ∧ n < t ∧
        serviceCount (activeEnable c dv) t =
          serviceCount (activeEnable c dv) n + (d + 1) := by
  rw [wire_origin_contract]
  constructor
  · exact pipeOrigin_identity d _ t n
  · intro h
    exact pipeOrigin_progress d _ n t h.1 h.2.1 h.2.2

theorem wire_input_service_progress (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (d n t : Nat)
    (ha : activeEnable c dv n = true) (ht : n < t)
    (hs : serviceCount (activeEnable c dv) t =
      serviceCount (activeEnable c dv) n + (d + 1)) :
    (wirePort c initial dv input (d + 1) t).origin = some n :=
  (wire_event_iff c initial dv input d t n).2 ⟨ha, ht, hs⟩

theorem wire_no_duplication (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (d s t n : Nat)
    (hs : (wirePort c initial dv input (d + 1) s).origin = some n)
    (ht : (wirePort c initial dv input (d + 1) t).origin = some n) :
    serviceCount (activeEnable c dv) s = serviceCount (activeEnable c dv) t := by
  rw [wire_origin_contract] at hs ht
  exact pipeOrigin_no_duplication d _ s t n hs ht

theorem wire_event_order (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (d s t n m : Nat)
    (hs : (wirePort c initial dv input (d + 1) s).origin = some n)
    (ht : (wirePort c initial dv input (d + 1) t).origin = some m)
    (hc : serviceCount (activeEnable c dv) s < serviceCount (activeEnable c dv) t) :
    n < m := by
  rw [wire_origin_contract] at hs ht
  exact pipeOrigin_order d _ s t n m hs ht hc

theorem wire_continuous_delivery (c : Config) (initial : Nat → PipeState LaneFrame)
    (input : Nat → Input) (stage n : Nat) :
    (wirePort c initial (fun _ => true) input stage (n + stage)).origin = some n := by
  rw [wire_origin_contract, activeEnable_continuous]
  cases stage with
  | zero => rfl
  | succ d => simpa [Nat.add_assoc] using pipeOrigin_always_delivery d n

theorem scalar_decode_lanes (c : Config) (j : Nat) (port : WirePort)
    (h : c.busInput = false) :
    (decodePort (columnConfig c j) port).lanes = port.lanes := by
  funext i
  simp [decodePort, columnConfig, inputPair, toColumnInput, h]

/-- Data and identity travel together on scalar wires; equal data values
cannot hide a wrong input event. This covers forward and reflected stages. -/
theorem scalar_wire_value_of_origin (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv : Nat → Bool) (input : Nat → Input) (stage t n : Nat)
    (hb : c.busInput = false)
    (ho : (wirePort c initial dv input stage t).origin = some n) :
    (wirePort c initial dv input stage t).lanes = (input n).lanes := by
  induction stage generalizing t n with
  | zero =>
      have hn : t = n := Option.some.inj ho
      subst n
      rfl
  | succ k ih =>
      let child := columnConfig c (stageColumn c k)
      let P : WireSample → Prop := fun x => ∀ n, x.origin = some n → x.lanes = (input n).lanes
      have hi : ∀ j, P (wireInitial initial k j) := by
        intro j n hn
        simp [wireInitial] at hn
      have hx : ∀ u, P (decodePort child (wirePort c initial dv input k u)) := by
        intro u n hn
        change (decodePort child (wirePort c initial dv input k u)).lanes = _
        rw [scalar_decode_lanes c (stageColumn c k) _ hb]
        exact ih u n hn
      have hp := pipeOut_preserves P 1 (wireInitial initial k) (activeEnable c dv)
        (fun u => decodePort child (wirePort c initial dv input k u)) hi hx t
      exact hp n ho

theorem scalar_wire_continuous_values (c : Config) (initial : Nat → PipeState LaneFrame)
    (input : Nat → Input) (stage n : Nat) (hb : c.busInput = false) :
    (wirePort c initial (fun _ => true) input stage (n + stage)).lanes = (input n).lanes :=
  scalar_wire_value_of_origin c initial (fun _ => true) input stage (n + stage) n hb
    (wire_continuous_delivery c initial input stage n)

theorem wire_prefix (c : Config) (initial : Nat → PipeState LaneFrame)
    (dv dv' : Nat → Bool) (input input' : Nat → Input) (stage t : Nat)
    (he : ∀ u, u < t → dv u = dv' u)
    (hx : ∀ u, u ≤ t → input u = input' u) :
    wirePort c initial dv input stage t = wirePort c initial dv' input' stage t := by
  induction stage generalizing t with
  | zero => simp only [wirePort, inputPort, hx t (Nat.le_refl _)]
  | succ k ih =>
      simp only [wirePort]
      congr 1
      apply pipeOut_prefix
      · intro u hu; simp [activeEnable, he u hu]
      · intro u hu
        rw [ih u (fun v hv => he v (by omega)) (fun v hv => hx v (by omega))]

theorem column_signals_prefix (c : Config) (initial : FamilyInitial)
    (dv dv' : Nat → Bool) (input input' : Nat → Input) (j t : Nat)
    (he : ∀ u, u < t → dv u = dv' u)
    (hx : ∀ u, u ≤ t → input u = input' u) :
    columnSignals c initial dv input j t = columnSignals c initial dv' input' j t := by
  simp only [columnSignals,
    wire_prefix c initial.transport dv dv' input input' j t he hx,
    wire_prefix c initial.transport dv dv' input input' (backwardStage c j) t he hx]

theorem columns_prefix (c : Config) (initial : FamilyInitial)
    (dv dv' : Nat → Bool) (input input' : Nat → Input) (j t : Nat)
    (he : ∀ u, u < t → dv u = dv' u)
    (hx : ∀ u, u ≤ t → input u = input' u) :
    executeColumns c initial dv input j t = executeColumns c initial dv' input' j t := by
  apply column_prefix
  · exact he
  · intro u hu
    exact column_signals_prefix c initial dv dv' input input' j u
      (fun v hv => he v (by omega)) (fun v hv => hx v (by omega))

theorem sum_prefix (c : Config) (initial : FamilyInitial)
    (dv dv' : Nat → Bool) (input input' : Nat → Input) (t : Nat)
    (he : ∀ u, u < t → dv u = dv' u)
    (hx : ∀ u, u ≤ t → input u = input' u) :
    executeSum c initial dv input t = executeSum c initial dv' input' t := by
  apply executeTree_prefix
  · intro u hu; simp [activeEnable, he u hu]
  · intro j u hu
    rw [columns_prefix c initial dv dv' input input' j u
      (fun v hv => he v (by omega)) (fun v hv => hx v (by omega))]

theorem ready_prefix (c : Config) (i : FamilyInitial) (dv dv' : Nat → Bool) (t : Nat)
    (he : ∀ u, u ≤ t → dv u = dv' u) :
    convertValid c i dv t = convertValid c i dv' t := by
  unfold convertValid
  split
  · exact he t (by omega)
  congr 1 <;> apply pipeOut_prefix
  · exact fun u hu => he u (by omega)
  · exact he
  · exact fun _ _ => rfl
  · exact he

theorem sync_prefix (c : Config) (initial : FamilyInitial)
    (dv dv' : Nat → Bool) (input input' : Nat → Input) (t : Nat)
    (he : ∀ u, u ≤ t → dv u = dv' u)
    (hx : ∀ u, u ≤ t → input u = input' u) :
    executeSync c initial dv input t = executeSync c initial dv' input' t := by
  apply pipeOut_prefix
  · exact fun _ _ => rfl
  intro u hu
  simp only [marker]
  rw [ready_prefix c initial dv dv' u (fun v hv => he v (by omega))]
  congr 1
  apply pipeOut_prefix
  · intro v hv; simp [activeEnable, he v (by omega)]
  intro v hv
  apply pipeOut_prefix
  · intro w hw; simp [activeEnable, he w (by omega)]
  · intro w hw; rw [hx w (by omega)]

/-- Extending a finite history cannot change any output already observed. -/
theorem named_output_prefix (c : Config) (p : OutputPolicies) (initial : FamilyInitial)
    (input input' : Nat → Input) (t : Nat) (hx : ∀ u, u ≤ t → input u = input' u) :
    executeNamed c p initial input t = executeNamed c p initial input' t := by
  have he : ∀ u, u < t → (input u).dv = (input' u).dv := by
    intro u hu; rw [hx u (by omega)]
  have hs := sync_prefix c initial (fun u => (input u).dv) (fun u => (input' u).dv)
    input input' t (fun u hu => by rw [hx u hu]) hx
  have hd := output_stage_prefix (outputConfig c) p initial.output
    (executeSum c initial (fun u => (input u).dv) input)
    (executeSum c initial (fun u => (input' u).dv) input') t (by
      intro u hu
      exact sum_prefix c initial _ _ input input' u
        (fun v hv => he v (by omega)) (fun v hv => hx v (by omega)))
  have hv : pipeOut c.convLatency initial.validity (fun _ => true)
      (convertValid c initial (fun u => (input u).dv)) t =
      pipeOut c.convLatency initial.validity (fun _ => true)
      (convertValid c initial (fun u => (input' u).dv)) t := by
    apply pipeOut_prefix
    · exact fun _ _ => rfl
    · intro u hu
      apply ready_prefix
      intro v hv
      rw [hx v (by omega)]
  simp only [executeNamed, hs, hd, hv]

theorem family_prefix (resolved : Resolved) (p : OutputPolicies) (initial : FamilyInitial)
    (input input' : Nat → Input) (t : Nat) (hx : ∀ u, u ≤ t → input u = input' u) :
    runFamily resolved p initial input t = runFamily resolved p initial input' t := by
  cases resolved with
  | empty => rfl
  | active c => simp only [runFamily, named_output_prefix c p initial input input' t hx]

theorem validity_exact_delivery (c : Config) (p : OutputPolicies) (i : FamilyInitial)
    (x : Nat → Input) (t : Nat) (ha : c.asyncOps = true) :
    (executeNamed c p i x (t + c.convLatency)).valid =
      some (convertValid c i (fun u => (x u).dv) t) := by
  simp only [executeNamed, ha, ↓reduceIte, output_pipe_delivery]

theorem sync_continuous_delivery (c : Config) (initial : FamilyInitial)
    (input : Nat → Input) (n : Nat) :
    executeSync c initial (fun _ => true) input (n + nominalLatency c) = (input n).sync := by
  have hv : convertValid c initial (fun _ => true) (n + arithmeticLatency c) = true := by
    unfold convertValid
    split
    · rfl
    next h =>
      rw [output_pipe_delivery]
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [hd, Nat.succ_eq_add_one, ← Nat.add_assoc, output_pipe_delivery]
      rfl
  rw [nominalLatency, ← Nat.add_assoc, executeSync, output_pipe_delivery]
  simp only [marker, activeEnable_continuous, hv, Bool.or_true, Bool.and_true, pipeOut_compose]
  exact output_pipe_delivery _ _ _ n

theorem singleton_tree_shape : makeTree 1 = .leaf 0 := by decide

theorem singleton_sum_continuous (c : Config) (initial : FamilyInitial)
    (input : Nat → Input) (n : Nat) (hc : c.columnCount = 1)
    (hn : (columnConfig c 0).size = 1) :
    executeSum c initial (fun _ => true) input
      (n + columnArithmeticLatency (columnConfig c 0)) =
      columnEventProduct (columnConfig c 0)
        (columnSignals c initial (fun _ => true) input 0 n) 0 := by
  have h := column_sum_always_delivery (columnConfig c 0) (by omega)
    (columnInitial c initial 0) (columnSignals c initial (fun _ => true) input 0) n
  simpa only [executeSum, executeColumns, hc, singleton_tree_shape, executeTree,
    columnSumLatency, hn, ReductionTree.height, Nat.zero_mul, Nat.add_zero,
    foldTree] using h

def productiveInput (_t : Nat) : Input :=
  ⟨true, true, fun _ => ⟨⟨3, 0⟩, ⟨5, 0⟩⟩, 773⟩

theorem singleton_witness_shape (asynchronous bus : Bool) (a m v : Nat) :
    (witnessConfig 1 1 asynchronous bus a m v).columnCount = 1 ∧
    (columnConfig (witnessConfig 1 1 asynchronous bus a m v) 0).size = 1 ∧
    columnArithmeticLatency (columnConfig (witnessConfig 1 1 asynchronous bus a m v) 0) = m := by
  simp [witnessConfig, makeConfig, witnessParams, witnessResolution, resolvedColumnCount,
    foldedFor, sourceColumnCount, columnConfig, coefficientGroup, ColumnConfig.size,
    columnArithmeticLatency]

theorem singleton_witness_product (initial : FamilyInitial)
    (asynchronous bus : Bool) (a m v n : Nat) :
    columnEventProduct (columnConfig (witnessConfig 1 1 asynchronous bus a m v) 0)
      (columnSignals (witnessConfig 1 1 asynchronous bus a m v) initial
        (fun _ => true) productiveInput 0 n) 0 = ⟨⟨3, 0⟩, ⟨5, 0⟩⟩ := by
  cases asynchronous <;> cases bus <;>
    simp [FirTapAsync.makeConfig, tapRequest, laneFactor, columnFactor, setting, driveFor,
      needsWords, factorValue, childClass, columnEventProduct, columnTapConfig, foldedInput, directPair, tapInput, inputPair,
      columnSignals, wirePort, inputPort, toColumnInput, productiveInput,
      columnConfig, witnessConfig, makeConfig, witnessParams, witnessResolution,
      resolvedColumnCount, foldedFor, sourceColumnCount, coefficientGroup,
      exactColumnPolicies, exactPolicies, LanePolicy.multPrecision, mulPair,
      mul, mulExact, applyPrecision, rescaleCode, overflowCode, WordFormat.lower,
      WordFormat.upper, WordFormat.modulus, powerTwo, decodeField, rawField, msbSliceOffset,
      ColumnConfig.size]

theorem singleton_witness_sum (initial : FamilyInitial)
    (asynchronous bus : Bool) (a m v n : Nat) :
    executeSum (witnessConfig 1 1 asynchronous bus a m v) initial
      (fun _ => true) productiveInput (n + m) = ⟨⟨3, 0⟩, ⟨5, 0⟩⟩ := by
  have hs := singleton_witness_shape asynchronous bus a m v
  have h := singleton_sum_continuous (witnessConfig 1 1 asynchronous bus a m v)
    initial productiveInput n hs.1 hs.2.1
  simpa only [hs.2.2, singleton_witness_product] using h

/-- A nonzero complex stream is delivered for every natural multiplier and
converter latency, both enable modes, and both internal interfaces. -/
theorem nonzero_productive_named_family (initial : FamilyInitial)
    (asynchronous bus : Bool) (a m v n : Nat) :
    let c := witnessConfig 1 1 asynchronous bus a m v;
    let p := usualOutputPolicies;
    (executeNamed c p initial productiveInput (n + m + v)).data.real.code = 3 ∧
    (executeNamed c p initial productiveInput (n + m + v)).data.imag.code = 5 := by
  let c := witnessConfig 1 1 asynchronous bus a m v
  let p := usualOutputPolicies
  have hc : outputConfig c = ⟨16, 0, 0, v, .nearestAway⟩ := rfl
  have h := output_data_delivery (outputConfig c) p initial.output
    (executeSum c initial (fun _ => true) productiveInput) (n + m)
  have hs := singleton_witness_sum initial asynchronous bus a m v n
  change executeSum c initial (fun _ => true) productiveInput (n + m) = _ at hs
  rw [hs, hc] at h
  have hr : specConvertedOutputCode ⟨16, 0, 0, v, .nearestAway⟩ p.realShiftPrecision ⟨3, 0⟩ = 3 := by
    change specConvertedOutputCode ⟨16, 0, 0, 0, .nearestAway⟩ .full ⟨3, 0⟩ = 3
    decide
  have hi : specConvertedOutputCode ⟨16, 0, 0, v, .nearestAway⟩ p.imagShiftPrecision ⟨5, 0⟩ = 5 := by
    change specConvertedOutputCode ⟨16, 0, 0, 0, .nearestAway⟩ .full ⟨5, 0⟩ = 5
    decide
  rw [hr, hi] at h
  change (executeOutput (outputConfig c) p initial.output
      (executeSum c initial (fun _ => true) productiveInput) (n + m + v)).real.code = 3 ∧
    (executeOutput (outputConfig c) p initial.output
      (executeSum c initial (fun _ => true) productiveInput) (n + m + v)).imag.code = 5
  rw [hc]
  exact ⟨congrArg Fixed.code h.1, congrArg Fixed.code h.2⟩

end CasperLean.DecFirAsync
