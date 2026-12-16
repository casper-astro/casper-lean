import CasperLean.Blocks.ReorderFamilyService
import CasperLean.Blocks.ReorderFamilyDoubleService
import CasperLean.Blocks.ReorderFamilyDelivery
import CasperLean.Blocks.ReorderFamilyOrder

/-!
Exact rational public latency and double-buffer scalars at pin 6989d899e.

At 6989d899e, `reorder_init.m` validates `map_latency`, `bram_latency`, and
`fanout_latency` individually as nonnegative integers `<= intmax('int32')`, and
validates `double_buffer` with `ismember(double_buffer, [0 1])` (after software
mode coerces `double_buffer = 1`). Fractional `double_buffer` values such as
`1/2` and non-integral `bram_latency`/`fanout_latency` pairs are therefore
rejected rather than emitting misaligned sidebands.

Nominal `n_bits` remains ignored on empty, identity, and double-buffered
branches, including fractional, NaN, and infinite `NominalWidth` inputs.
-/

namespace Casper.ReorderFamily

structure ExactScalar where
  numerator : Int
  denominator : Nat := 1
  deriving DecidableEq, Repr

def scalarInteger (value : Int) : ExactScalar := ⟨value, 1⟩

def scalarHalf : ExactScalar := ⟨1, 2⟩

def scalarValid (value : ExactScalar) : Bool := 0 < value.denominator

def scalarEqInteger (value : ExactScalar) (integer : Int) : Bool :=
  value.numerator == integer * Int.ofNat value.denominator

def scalarIsHalf (value : ExactScalar) : Bool :=
  2 * value.numerator == Int.ofNat value.denominator

def scalarUnitInterval (value : ExactScalar) : Bool :=
  0 ≤ value.numerator && value.numerator ≤ Int.ofNat value.denominator

def scalarAdd (left right : ExactScalar) : ExactScalar :=
  ⟨left.numerator * Int.ofNat right.denominator +
      right.numerator * Int.ofNat left.denominator,
    left.denominator * right.denominator⟩

def scalarAsInteger (value : ExactScalar) : Option Int :=
  if scalarValid value && value.numerator % Int.ofNat value.denominator == 0 then
    some (value.numerator / Int.ofNat value.denominator)
  else none

structure FractionalRaw where
  structural : RawConfig
  doubleBuffer : ExactScalar
  bramLatency : ExactScalar
  fanoutLatency : ExactScalar
  deriving DecidableEq, Repr

def fractionalEffectiveDouble (raw : FractionalRaw) : ExactScalar :=
  if raw.structural.softwareControlled then scalarInteger 1 else raw.doubleBuffer

/-- Only the scalar fields are replaced; map, word, lane and software fields remain source inputs. -/
def scalarProjection (raw : FractionalRaw) (db bram fan : Int) : RawConfig :=
  { raw.structural with doubleBuffer := db, bramLatency := bram, fanoutLatency := fan }

inductive FractionalBoundary where
  | invalidRationalRepresentation
  | nonintegralPackedWidth
  | nonfinitePackedWidth
  deriving DecidableEq, Repr

structure FractionalReady where
  core : Resolved
  sidebandPost : Nat
  deriving DecidableEq, Repr

inductive FractionalResolution where
  | integerOutcome (outcome : Resolution)
  | boundary (reason : FractionalBoundary)
  | ready (drawing : FractionalReady)
  deriving DecidableEq, Repr

def liftIntegerResolution : Resolution → FractionalResolution
  | .ready c => .ready ⟨c, postDelay c⟩
  | outcome => .integerOutcome outcome

/-- Ordered exact-rational resolver faithful to `reorder_init.m` at 6989d899e.
Empty map bypasses all validation. Next `map_latency`, `bram_latency`,
`fanout_latency`, `n_inputs`, power-of-two `map_length`, `software_controlled`,
and binary `double_buffer ∈ {0, 1}` are checked in source order. -/
def resolveFractional (raw : FractionalRaw) : FractionalResolution :=
  if raw.structural.map.isEmpty then .integerOutcome .empty
  else if !latencyOK raw.structural.mapLatency then .integerOutcome (.sourceError .badMapLatency)
  else if !scalarValid raw.bramLatency then .boundary .invalidRationalRepresentation
  else
    match scalarAsInteger raw.bramLatency with
    | none => .integerOutcome (.sourceError .badBramLatency)
    | some bram =>
      if !latencyOK bram then .integerOutcome (.sourceError .badBramLatency)
      else if !scalarValid raw.fanoutLatency then .boundary .invalidRationalRepresentation
      else
        match scalarAsInteger raw.fanoutLatency with
        | none => .integerOutcome (.sourceError .badFanoutLatency)
        | some fan =>
          if !latencyOK fan then .integerOutcome (.sourceError .badFanoutLatency)
          else if raw.structural.nInputs ≤ 0 then .integerOutcome (.sourceError .badInputs)
          else if 2 ^ ceilBits raw.structural.map.length ≠ raw.structural.map.length then
            .integerOutcome (.sourceError .mapLengthNotPowerTwo)
          else if raw.structural.softwareControlled then
            if raw.structural.mapLatency < 1 || 3 < raw.structural.mapLatency then
              .integerOutcome (.sourceError .softwareLatency)
            else liftIntegerResolution (resolve (scalarProjection raw 1 bram fan))
          else if !scalarValid raw.doubleBuffer then .boundary .invalidRationalRepresentation
          else if scalarEqInteger raw.doubleBuffer 0 then
            liftIntegerResolution (resolve (scalarProjection raw 0 bram fan))
          else if scalarEqInteger raw.doubleBuffer 1 then
            liftIntegerResolution (resolve (scalarProjection raw 1 bram fan))
          else .integerOutcome (.sourceError .doubleBufferOutsideRange)

inductive NominalWidth where
  | finite (value : ExactScalar)
  | nan
  | positiveInfinity
  | negativeInfinity
  deriving DecidableEq, Repr

def withProjectedWidth (raw : FractionalRaw) (width : Int) : FractionalRaw :=
  { raw with structural := { raw.structural with nBits := width } }

/-- Identity and double-buffered branches never consume `n_bits`. Non-identity
single-buffered storage requires an integral `n_bits`. -/
def resolveFractionalWidth (raw : FractionalRaw) (width : NominalWidth) : FractionalResolution :=
  match resolveFractional (withProjectedWidth raw 0) with
  | .ready drawing =>
    if drawing.core.mode == .identity || drawing.core.mode == .doubleBuffer then
      .ready drawing
    else
      match width with
      | .finite value =>
        match scalarAsInteger value with
        | some integer => resolveFractional (withProjectedWidth raw integer)
        | none => .boundary .nonintegralPackedWidth
      | .nan | .positiveInfinity | .negativeInfinity => .boundary .nonfinitePackedWidth
  | other => other

theorem fractional_empty_ignores_scalars (raw : FractionalRaw)
    (empty : raw.structural.map = []) : resolveFractional raw = .integerOutcome .empty := by
  simp [resolveFractional, empty]

theorem fractional_empty_ignores_width (raw : FractionalRaw) (width : NominalWidth)
    (empty : raw.structural.map = []) :
    resolveFractionalWidth raw width = .integerOutcome .empty := by
  simp [resolveFractionalWidth, resolveFractional, withProjectedWidth, empty]

theorem fractional_software_forces_one (raw : FractionalRaw)
    (software : raw.structural.softwareControlled = true) :
    fractionalEffectiveDouble raw = scalarInteger 1 := by
  simp [fractionalEffectiveDouble, software]

theorem liftIntegerResolution_ready_aligned (result : Resolution) (drawing : FractionalReady)
    (ready : liftIntegerResolution result = .ready drawing) :
    result = .ready drawing.core ∧ drawing.sidebandPost = postDelay drawing.core := by
  cases result with
  | ready c =>
    simp only [liftIntegerResolution] at ready
    cases ready
    exact ⟨rfl, rfl⟩
  | _ => simp [liftIntegerResolution] at ready

/-- Every ready drawing from `resolveFractional` is well-formed and has aligned
sideband latency (`sidebandPost = postDelay core`). -/
theorem fractional_ready_aligned (raw : FractionalRaw) (drawing : FractionalReady)
    (ready : resolveFractional raw = .ready drawing) :
    WellFormed drawing.core ∧ drawing.sidebandPost = postDelay drawing.core := by
  unfold resolveFractional at ready
  by_cases h1 : raw.structural.map.isEmpty = true
  · simp [h1] at ready
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at ready
  by_cases h2 : (!latencyOK raw.structural.mapLatency) = true
  · simp [h2] at ready
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at ready
  by_cases h3 : (!scalarValid raw.bramLatency) = true
  · simp [h3] at ready
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at ready
  cases hb : scalarAsInteger raw.bramLatency with
  | none => simp [hb] at ready
  | some bram =>
    simp only [hb] at ready
    by_cases h4 : (!latencyOK bram) = true
    · simp [h4] at ready
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at ready
    by_cases h5 : (!scalarValid raw.fanoutLatency) = true
    · simp [h5] at ready
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at ready
    cases hf : scalarAsInteger raw.fanoutLatency with
    | none => simp [hf] at ready
    | some fan =>
      simp only [hf] at ready
      by_cases h6 : (!latencyOK fan) = true
      · simp [h6] at ready
      simp only [h6, Bool.false_eq_true, ↓reduceIte] at ready
      by_cases h7 : raw.structural.nInputs ≤ 0
      · simp [h7] at ready
      simp only [h7, ↓reduceIte] at ready
      by_cases h8 : 2 ^ ceilBits raw.structural.map.length ≠ raw.structural.map.length
      · simp [h8] at ready
      simp only [h8, ↓reduceIte] at ready
      by_cases h9 : raw.structural.softwareControlled = true
      · simp only [h9, ↓reduceIte] at ready
        by_cases h10 : (decide (raw.structural.mapLatency < 1) || decide (3 < raw.structural.mapLatency)) = true
        · simp [h10] at ready
        simp only [h10, Bool.false_eq_true, ↓reduceIte] at ready
        obtain ⟨hres, hpost⟩ := liftIntegerResolution_ready_aligned _ _ ready
        exact ⟨(resolve_wellFormed _ _ hres).1, hpost⟩
      simp only [h9, Bool.false_eq_true, ↓reduceIte] at ready
      by_cases h11 : (!scalarValid raw.doubleBuffer) = true
      · simp [h11] at ready
      simp only [h11, Bool.false_eq_true, ↓reduceIte] at ready
      by_cases h12 : scalarEqInteger raw.doubleBuffer 0 = true
      · simp only [h12, ↓reduceIte] at ready
        obtain ⟨hres, hpost⟩ := liftIntegerResolution_ready_aligned _ _ ready
        exact ⟨(resolve_wellFormed _ _ hres).1, hpost⟩
      simp only [h12, Bool.false_eq_true, ↓reduceIte] at ready
      by_cases h13 : scalarEqInteger raw.doubleBuffer 1 = true
      · simp only [h13, ↓reduceIte] at ready
        obtain ⟨hres, hpost⟩ := liftIntegerResolution_ready_aligned _ _ ready
        exact ⟨(resolve_wellFormed _ _ hres).1, hpost⟩
      simp [h13] at ready

/-- Exhaustive classification of the exact-rational scalar resolver. -/
theorem fractional_resolution_coverage (raw : FractionalRaw) :
    (∃ outcome, resolveFractional raw = .integerOutcome outcome) ∨
    (∃ reason, resolveFractional raw = .boundary reason) ∨
    (∃ drawing, resolveFractional raw = .ready drawing ∧
      WellFormed drawing.core ∧ drawing.sidebandPost = postDelay drawing.core) := by
  cases resolved : resolveFractional raw with
  | integerOutcome outcome => exact Or.inl ⟨outcome, rfl⟩
  | boundary reason => exact Or.inr (Or.inl ⟨reason, rfl⟩)
  | ready drawing =>
    exact Or.inr (Or.inr ⟨drawing, rfl, fractional_ready_aligned raw drawing resolved⟩)

/-- Every non-binary rational `double_buffer` is rejected when `software_controlled` is off. -/
theorem fractional_double_buffer_rejected (raw : FractionalRaw) (bram fan : Int)
    (nonempty : raw.structural.map.isEmpty = false)
    (latM : latencyOK raw.structural.mapLatency = true)
    (validB : scalarValid raw.bramLatency = true)
    (intB : scalarAsInteger raw.bramLatency = some bram)
    (latB : latencyOK bram = true)
    (validF : scalarValid raw.fanoutLatency = true)
    (intF : scalarAsInteger raw.fanoutLatency = some fan)
    (latF : latencyOK fan = true)
    (posIn : 0 < raw.structural.nInputs)
    (pow2 : 2 ^ ceilBits raw.structural.map.length = raw.structural.map.length)
    (notSw : raw.structural.softwareControlled = false)
    (validDb : scalarValid raw.doubleBuffer = true)
    (notZero : scalarEqInteger raw.doubleBuffer 0 = false)
    (notOne : scalarEqInteger raw.doubleBuffer 1 = false) :
    resolveFractional raw = .integerOutcome (.sourceError .doubleBufferOutsideRange) := by
  unfold resolveFractional
  simp [nonempty, latM, validB, intB, latB, validF, intF, latF,
    show ¬ (raw.structural.nInputs ≤ 0) by omega,
    show ¬ (2 ^ ceilBits raw.structural.map.length ≠ raw.structural.map.length) by omega,
    notSw, validDb, notZero, notOne]

/-- Executable public sideband pipelines use the interpreter's actual history. -/
def fractionalAt (drawing : FractionalReady) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) : Output :=
  let state := stateAt drawing.core trace vendorInitial time
  let sample := actualSample drawing.core trace vendorInitial time
  { syncOut := lag false drawing.sidebandPost sample.markerPulse state.history
      (fun item => item.markerPulse),
    valid := lag false (inputDelay drawing.core + drawing.sidebandPost)
      (trace time).en state.history (fun item => item.input.en),
    data := (circuitAt drawing.core trace vendorInitial time).data,
    origin := (circuitAt drawing.core trace vendorInitial time).origin }

theorem fractional_integer_interface (drawing : FractionalReady)
    (sideband : drawing.sidebandPost = postDelay drawing.core)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData) (time : Nat) :
    fractionalAt drawing trace vendorInitial time = circuitAt drawing.core trace vendorInitial time := by
  simp only [fractionalAt, circuitAt, observe, actualSample, sideband, outputDelay]

theorem resolved_fractional_equals_circuit (raw : FractionalRaw) (drawing : FractionalReady)
    (ready : resolveFractional raw = .ready drawing)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData) (time : Nat) :
    fractionalAt drawing trace vendorInitial time = circuitAt drawing.core trace vendorInitial time :=
  fractional_integer_interface drawing (fractional_ready_aligned raw drawing ready).2
    trace vendorInitial time

theorem fractional_prefix_consistency (drawing : FractionalReady) (traceA traceB : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat)
    (inputs : ∀ k, k ≤ time → traceA k = traceB k) :
    fractionalAt drawing traceA vendorInitial time = fractionalAt drawing traceB vendorInitial time := by
  have prototype := inputs 0 (by omega)
  have states := state_prefix_consistency drawing.core traceA traceB vendorInitial time prototype
    (fun k before => inputs k (by omega))
  have samples : actualSample drawing.core traceA vendorInitial time =
      actualSample drawing.core traceB vendorInitial time := by
    unfold actualSample
    rw [prototype, inputs time (Nat.le_refl _), states]
  have outputs := circuit_prefix_consistency drawing.core traceA traceB vendorInitial time inputs
  simp only [fractionalAt]
  rw [samples, states, outputs, inputs time (Nat.le_refl _)]

structure FractionalTraceContract (drawing : FractionalReady) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (wires : WireTrace) (outputs : Nat → Output) : Prop where
  core : TraceContract drawing.core trace vendorInitial wires
  valid : ∀ time, (outputs time).valid =
    clockDelay false (inputDelay drawing.core + drawing.sidebandPost) (fun k => (trace k).en) time
  sync : ∀ time, (outputs time).syncOut =
    clockDelay false drawing.sidebandPost wires.markerPulse time
  data : ∀ time, (outputs time).data =
    (List.range drawing.core.lanes).map (sourceOutputCell drawing.core trace wires time).value
  origin : ∀ time, (outputs time).origin = (sourceOutputCell drawing.core trace wires time).origin

theorem fractional_refines_source (drawing : FractionalReady) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) :
    FractionalTraceContract drawing trace vendorInitial
      (executionWires drawing.core trace vendorInitial) (fractionalAt drawing trace vendorInitial) := by
  have core := circuit_refines_source drawing.core trace vendorInitial
  refine ⟨core, ?_, ?_, ?_, ?_⟩
  · intro time
    exact lag_actual_current drawing.core trace vendorInitial false
      (inputDelay drawing.core + drawing.sidebandPost) (trace time).en
      (fun item => item.input.en) time rfl
  · intro time
    exact lag_actual drawing.core trace vendorInitial false drawing.sidebandPost
      (fun item => item.markerPulse) time
  · exact core.outputData_eq
  · exact core.outputOrigin_eq

def halfIdentityRaw : FractionalRaw :=
  ⟨{ map := [0, 1] }, scalarHalf, scalarInteger 1, scalarInteger 0⟩

def halfDoubleRaw : FractionalRaw :=
  ⟨{ map := [1, 0] }, scalarHalf, scalarInteger 1, scalarInteger 0⟩

def halfHigherRaw : FractionalRaw :=
  ⟨{ map := [1, 2, 0, 3] }, scalarHalf, scalarInteger 1, scalarInteger 0⟩

theorem half_double_buffer_rejected :
    resolveFractional halfIdentityRaw = .integerOutcome (.sourceError .doubleBufferOutsideRange) ∧
    resolveFractional halfDoubleRaw = .integerOutcome (.sourceError .doubleBufferOutsideRange) ∧
    resolveFractional halfHigherRaw = .integerOutcome (.sourceError .doubleBufferOutsideRange) := by
  decide

def fractionalSumRaw : FractionalRaw :=
  ⟨{ map := [1, 0], doubleBuffer := 1 }, scalarInteger 1, ⟨1, 2⟩, ⟨1, 2⟩⟩

theorem fractional_latencies_rejected :
    resolveFractional fractionalSumRaw = .integerOutcome (.sourceError .badBramLatency) ∧
    resolveFractional ⟨{ map := [1, 0], doubleBuffer := 1 }, scalarInteger 1, scalarInteger 1, ⟨1, 2⟩⟩ =
      .integerOutcome (.sourceError .badFanoutLatency) := by decide

def softwareHalfRaw : FractionalRaw :=
  ⟨{ map := [1, 0], mapLatency := 2, softwareControlled := true },
    scalarHalf, scalarInteger 1, scalarInteger 0⟩

theorem software_mode_coerces_fractional_double :
    resolveFractional softwareHalfRaw =
      liftIntegerResolution (resolve (scalarProjection softwareHalfRaw 1 1 0)) := by decide

def integerDoubleRaw : FractionalRaw :=
  ⟨{ map := [1, 0], doubleBuffer := 1 }, scalarInteger 1, scalarInteger 1, scalarInteger 0⟩

def integerIdentityRaw : FractionalRaw :=
  ⟨{ map := [0, 1] }, scalarInteger 0, scalarInteger 1, scalarInteger 0⟩

def integerSingleRaw : FractionalRaw :=
  ⟨{ map := [1, 0], nBits := 0 }, scalarInteger 0, scalarInteger 1, scalarInteger 0⟩

theorem integer_double_nonfinite_width_accepted :
    resolveFractionalWidth integerDoubleRaw .nan =
      liftIntegerResolution (resolve (scalarProjection integerDoubleRaw 1 1 0)) := by decide

theorem integer_identity_any_width (width : NominalWidth) :
    resolveFractionalWidth integerIdentityRaw width =
      liftIntegerResolution (resolve (scalarProjection integerIdentityRaw 0 1 0)) := by
  have h0 : resolveFractional (withProjectedWidth integerIdentityRaw 0) =
      .ready ⟨resolveEmission (makeRawPlan (scalarProjection integerIdentityRaw 0 1 0) 1),
        postDelay (resolveEmission (makeRawPlan (scalarProjection integerIdentityRaw 0 1 0) 1))⟩ := by
    decide
  have h1 : liftIntegerResolution (resolve (scalarProjection integerIdentityRaw 0 1 0)) =
      .ready ⟨resolveEmission (makeRawPlan (scalarProjection integerIdentityRaw 0 1 0) 1),
        postDelay (resolveEmission (makeRawPlan (scalarProjection integerIdentityRaw 0 1 0) 1))⟩ := by
    decide
  unfold resolveFractionalWidth
  rw [h0, h1]
  have hm : ((resolveEmission (makeRawPlan (scalarProjection integerIdentityRaw 0 1 0) 1)).mode == .identity ||
      (resolveEmission (makeRawPlan (scalarProjection integerIdentityRaw 0 1 0) 1)).mode == .doubleBuffer) = true := by
    decide
  simp [hm]

theorem packed_noninteger_width_boundary :
    resolveFractionalWidth integerSingleRaw (.finite scalarHalf) =
      .boundary .nonintegralPackedWidth := by decide

end Casper.ReorderFamily
