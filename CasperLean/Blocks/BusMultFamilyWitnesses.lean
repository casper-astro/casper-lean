import CasperLean.Blocks.BusMultFamilySemantics
import CasperLean.Blocks.BusMultFamilyProperties

/-! Useful-operation witnesses and positive contracts for `bus_mult` at
`xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`. Finite mode
partitions supplement the universal execution/refinement theorems; the latency
family below is unbounded. -/
namespace Casper.BusMultFamily

inductive WitnessMode where
  | fixed | single | custom
  deriving DecidableEq, BEq, Repr

inductive WitnessBackend where
  | hdl | embedded | standard
  deriving DecidableEq, BEq, Repr

def WitnessBackend.sourceName : WitnessBackend → String
  | .hdl => "behavioral HDL"
  | .embedded => "embedded multiplier core"
  | .standard => "standard core"

def sourceWitness (mode : WitnessMode) (complexA complexB misc pipeline : Bool)
    (backend : WitnessBackend) : Params :=
  { realWitness with
    cmplxA := complexA, cmplxB := complexB,
    floatingPoint := mode != .fixed, floatType := if mode == .custom then 2 else 1,
    expWidth := 3, fracWidth := 4, inputVecA := 1, inputVecB := 1,
    misc := misc, pipelineCmultEn := pipeline, pipelineLatency := 2,
    multiplierImplementation := backend.sourceName }

def constructed (p : Params) : Bool :=
  match resolve p with
  | .ok (some _) => true
  | _ => false

theorem constructed_witness (p : Params) (h : constructed p = true) :
    ∃ r, resolve p = .ok (some r) := by
  cases hr : resolve p with
  | error issue => simp [constructed, hr] at h
  | ok result =>
    cases result with
    | none => simp [constructed, hr] at h
    | some r => exact ⟨r, rfl⟩

/-- All 144 combinations of numerical mode (fixed/single/custom), four
real/complex operand combinations, misc on/off, pipeline on/off, and all three
multiplier backends now construct cleanly (CASPER-247 fixed upstream). -/
theorem source_witness_partition_fixed (complexA complexB misc pipeline : Bool)
    (backend : WitnessBackend) :
    constructed (sourceWitness .fixed complexA complexB misc pipeline backend) = true := by
  cases complexA <;> cases complexB <;> cases misc <;> cases pipeline <;> cases backend <;> rfl

theorem source_witness_partition_single (complexA complexB misc pipeline : Bool)
    (backend : WitnessBackend) :
    constructed (sourceWitness .single complexA complexB misc pipeline backend) = true := by
  cases complexA <;> cases complexB <;> cases misc <;> cases pipeline <;> cases backend <;> rfl

theorem source_witness_partition_custom (complexA complexB misc pipeline : Bool)
    (backend : WitnessBackend) :
    constructed (sourceWitness .custom complexA complexB misc pipeline backend) = true := by
  cases complexA <;> cases complexB <;> cases misc <;> cases pipeline <;> cases backend <;> rfl

theorem source_witness_partition (mode : WitnessMode)
    (complexA complexB misc pipeline : Bool) (backend : WitnessBackend) :
    constructed (sourceWitness mode complexA complexB misc pipeline backend) = true := by
  cases mode
  · exact source_witness_partition_fixed complexA complexB misc pipeline backend
  · exact source_witness_partition_single complexA complexB misc pipeline backend
  · exact source_witness_partition_custom complexA complexB misc pipeline backend

theorem every_mode_backend_misc_constructs (mode : WitnessMode)
    (complexA complexB misc : Bool) (backend : WitnessBackend) :
    ∃ r, resolve (sourceWitness mode complexA complexB misc false backend) = .ok (some r) := by
  apply constructed_witness
  exact source_witness_partition mode complexA complexB misc false backend

/-- CASPER-247 positive contract: fixed mode with `misc = true` and
`pipelineCmultEn = true` succeeds across all 4 complexity modes and all 3
backends, with `miscDelay = some dataDelay`. -/
theorem fixed_pipeline_succeeds_all_modes (complexA complexB : Bool) (backend : WitnessBackend) :
    ∃ r, resolve (sourceWitness .fixed complexA complexB true true backend) = .ok (some r) ∧
      r.miscDelay = some r.dataDelay := by
  obtain ⟨r, hr⟩ := constructed_witness _
    (source_witness_partition_fixed complexA complexB true true backend)
  exact ⟨r, hr, misc_aligned_with_data _ r hr rfl⟩

def witnessComponentWidth : WitnessMode → Nat
  | .fixed => 8
  | .single => 32
  | .custom => 7

def witnessInputWidth (mode : WitnessMode) (complex : Bool) : Nat :=
  (if complex then 2 else 1) * witnessComponentWidth mode

def witnessOutputWidth (mode : WitnessMode) (complexA complexB : Bool) : Nat :=
  (if complexA || complexB then 2 else 1) *
    (match mode with | .fixed => 16 | .single => 32 | .custom => 7)

def zeroInputs (widthA widthB : Nat) : Inputs :=
  ⟨fun _ => some ⟨widthA, 0⟩, fun _ => some ⟨widthB, 0⟩, fun t => some t⟩

def zeroProbe (p : Params) (widthA widthB : Nat) : Option (Except EvalError Word) :=
  match resolve p with
  | .ok (some r) => some (busSpec r (⟨widthA, 0⟩, ⟨widthB, 0⟩))
  | _ => none

def payloadProbe (p : Params) (a b : Word) : Option (Except EvalError Word) :=
  match resolve p with
  | .ok (some r) => some (busSpec r (a, b))
  | _ => none

def quantCode : Casper.CmultFamily.Quant → Int
  | .truncate => 0
  | .roundAway => 1
  | .roundEven => 2

def overflowCode : Casper.CmultFamily.Overflow → Int
  | .wrap => 0
  | .saturate => 1
  | .flagError => 2

def fixedChoiceWitness (signedA signedB signedOut : Bool)
    (q : Casper.CmultFamily.Quant) (o : Casper.CmultFamily.Overflow) : Params :=
  { realWitness with
    typeA := .scalar (if signedA then 1 else 0),
    typeB := .scalar (if signedB then 1 else 0),
    typeOut := .scalar (if signedOut then 1 else 0),
    quantization := .scalar (quantCode q), overflow := .scalar (overflowCode o) }

/-- Every fixed signedness/quantization/overflow class has a successful source
configuration and a checked numerical zero result, including flag-as-error. -/
theorem fixed_choices_zero_productive (signedA signedB signedOut : Bool)
    (q : Casper.CmultFamily.Quant) (o : Casper.CmultFamily.Overflow) :
    zeroProbe (fixedChoiceWitness signedA signedB signedOut q o) 8 8 =
      some (.ok ⟨16, 0⟩) := by
  cases signedA <;> cases signedB <;> cases signedOut <;> cases q <;> cases o <;> rfl

theorem signed_unsigned_source_distinction :
    payloadProbe realWitness ⟨8, 255⟩ ⟨8, 2⟩ = some (.ok ⟨16, 65534⟩) ∧
    payloadProbe { realWitness with typeA := .scalar 0 } ⟨8, 255⟩ ⟨8, 2⟩ =
      some (.ok ⟨16, 510⟩) := by
  exact ⟨rfl, rfl⟩

theorem source_overflow_distinction :
    payloadProbe { realWitness with nBitsOut := .scalar 8 } ⟨8, 127⟩ ⟨8, 127⟩ =
      some (.ok ⟨8, 1⟩) ∧
    payloadProbe { realWitness with nBitsOut := .scalar 8, overflow := .scalar 1 }
      ⟨8, 127⟩ ⟨8, 127⟩ = some (.ok ⟨8, 127⟩) ∧
    payloadProbe { realWitness with nBitsOut := .scalar 8, overflow := .scalar 2 }
      ⟨8, 127⟩ ⟨8, 127⟩ = some (.error (.arithmetic 0 (.overflow 16129 8))) := by
  exact ⟨rfl, rfl, rfl⟩

theorem boolean_source_productive :
    zeroProbe { realWitness with nBitsA := .scalar 1, typeA := .scalar 2 } 1 8 =
      some (.ok ⟨16, 0⟩) := rfl

/-- Zero is an actual successful numerical payload across all 144 combinations
of numerical mode, real/complex flags, misc, pipeline, and backend. -/
theorem source_zero_probe_partition_fixed (complexA complexB misc pipeline : Bool)
    (backend : WitnessBackend) :
    zeroProbe (sourceWitness .fixed complexA complexB misc pipeline backend)
      (witnessInputWidth .fixed complexA) (witnessInputWidth .fixed complexB) =
      some (.ok ⟨witnessOutputWidth .fixed complexA complexB, 0⟩) := by
  cases complexA <;> cases complexB <;> cases misc <;> cases pipeline <;> cases backend <;> rfl

theorem source_zero_probe_partition_single (complexA complexB misc pipeline : Bool)
    (backend : WitnessBackend) :
    zeroProbe (sourceWitness .single complexA complexB misc pipeline backend)
      (witnessInputWidth .single complexA) (witnessInputWidth .single complexB) =
      some (.ok ⟨witnessOutputWidth .single complexA complexB, 0⟩) := by
  cases complexA <;> cases complexB <;> cases misc <;> cases pipeline <;> cases backend <;> rfl

theorem source_zero_probe_partition_custom (complexA complexB misc pipeline : Bool)
    (backend : WitnessBackend) :
    zeroProbe (sourceWitness .custom complexA complexB misc pipeline backend)
      (witnessInputWidth .custom complexA) (witnessInputWidth .custom complexB) =
      some (.ok ⟨witnessOutputWidth .custom complexA complexB, 0⟩) := by
  cases complexA <;> cases complexB <;> cases misc <;> cases pipeline <;> cases backend <;> rfl

theorem source_zero_probe_partition (mode : WitnessMode)
    (complexA complexB misc pipeline : Bool) (backend : WitnessBackend) :
    zeroProbe (sourceWitness mode complexA complexB misc pipeline backend)
      (witnessInputWidth mode complexA) (witnessInputWidth mode complexB) =
      some (.ok ⟨witnessOutputWidth mode complexA complexB, 0⟩) := by
  cases mode
  · exact source_zero_probe_partition_fixed complexA complexB misc pipeline backend
  · exact source_zero_probe_partition_single complexA complexB misc pipeline backend
  · exact source_zero_probe_partition_custom complexA complexB misc pipeline backend

theorem source_witness_zero_delivery (mode : WitnessMode)
    (complexA complexB misc pipeline : Bool) (backend : WitnessBackend)
    (event : Nat) :
    ∃ r, resolve (sourceWitness mode complexA complexB misc pipeline backend) = .ok (some r) ∧
      executeData r
        (zeroInputs (witnessInputWidth mode complexA) (witnessInputWidth mode complexB))
        (event + r.dataDelay) =
        some ⟨event, .ok ⟨witnessOutputWidth mode complexA complexB, 0⟩⟩ := by
  obtain ⟨r, hr⟩ := constructed_witness _
    (source_witness_partition mode complexA complexB misc pipeline backend)
  have hz := source_zero_probe_partition mode complexA complexB misc pipeline backend
  have hz' : busSpec r
      (⟨witnessInputWidth mode complexA, 0⟩, ⟨witnessInputWidth mode complexB, 0⟩) =
      .ok ⟨witnessOutputWidth mode complexA complexB, 0⟩ := by
    simpa only [zeroProbe, hr, Option.some.injEq] using hz
  refine ⟨r, hr, ?_⟩
  simpa [zeroInputs, hz'] using
    delivery r (zeroInputs (witnessInputWidth mode complexA) (witnessInputWidth mode complexB)) event

def constInputs (a b : Word) : Inputs :=
  ⟨fun _ => some a, fun _ => some b, fun t => some t⟩

theorem payload_probe_delivery (p : Params) (a b out : Word)
    (probe : payloadProbe p a b = some (.ok out)) (event : Nat) :
    ∃ r, resolve p = .ok (some r) ∧
      executeData r (constInputs a b) (event + r.dataDelay) = some ⟨event, .ok out⟩ := by
  cases hr : resolve p with
  | error issue => simp [payloadProbe, hr] at probe
  | ok result =>
    cases result with
    | none => simp [payloadProbe, hr] at probe
    | some r =>
      have hs : busSpec r (a, b) = .ok out := by
        simpa only [payloadProbe, hr, Option.some.injEq] using probe
      refine ⟨r, rfl, ?_⟩
      simpa [constInputs, hs] using delivery r (constInputs a b) event

/-- Nonzero fixed complex × complex (signed `cmult` path): (3 + 2j)(5 - 1j) = 17 + 7j. -/
theorem fixed_complex_payload :
    payloadProbe (sourceWitness .fixed true true false false .hdl)
      ⟨16, 3 * 256 + 2⟩ ⟨16, 5 * 256 + 255⟩ = some (.ok ⟨32, 17 * 65536 + 7⟩) := rfl

/-- CASPER-087 end-to-end payload witness (`typed_complex_product` vs `cmult`):
with `typeA = 0` (unsigned), `(255 + 0j) * (2 + 0j) = 510 + 0j` and `useCmult = false`;
with `typeA = 1` (signed), `(-1 + 0j) * (2 + 0j) = -2 + 0j` (`65534`) and `useCmult = true`. -/
theorem fixed_complex_unsigned_payload :
    let signedP := sourceWitness .fixed true true false false .hdl
    let unsignedP := { signedP with typeA := .scalar 0, typeB := .scalar 0, typeOut := .scalar 0 }
    payloadProbe signedP ⟨16, 255 * 256⟩ ⟨16, 2 * 256⟩ = some (.ok ⟨32, 65534 * 65536⟩) ∧
    payloadProbe unsignedP ⟨16, 255 * 256⟩ ⟨16, 2 * 256⟩ = some (.ok ⟨32, 510 * 65536⟩) ∧
    (match resolve signedP with | .ok (some r) => r.lanes.map Lane.useCmult | _ => []) = [true] ∧
    (match resolve unsignedP with | .ok (some r) => r.lanes.map Lane.useCmult | _ => []) = [false] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Nonzero mixed real × complex, in both operand orders: 3 · (5 - 1j) = 15 - 3j. -/
theorem mixed_payload :
    payloadProbe (sourceWitness .fixed false true false false .hdl)
      ⟨8, 3⟩ ⟨16, 5 * 256 + 255⟩ = some (.ok ⟨32, 15 * 65536 + 65533⟩) ∧
    payloadProbe (sourceWitness .fixed true false false false .hdl)
      ⟨16, 5 * 256 + 255⟩ ⟨8, 3⟩ = some (.ok ⟨32, 15 * 65536 + 65533⟩) := ⟨rfl, rfl⟩

/-- Nonzero IEEE single scalar: 1.5 · 2.0 = 3.0. -/
theorem floating_scalar_payload :
    payloadProbe (sourceWitness .single false false false false .hdl)
      ⟨32, 0x3FC00000⟩ ⟨32, 0x40000000⟩ = some (.ok ⟨32, 0x40400000⟩) := rfl

/-- Nonzero IEEE single complex × complex: (1 + 2j)(3 + 1j) = 1 + 7j. -/
theorem floating_complex_payload :
    payloadProbe (sourceWitness .single true true false false .hdl)
      ⟨64, 0x3F80000040000000⟩ ⟨64, 0x404000003F800000⟩ =
      some (.ok ⟨64, 0x3F80000040E00000⟩) ∧
    payloadProbe (sourceWitness .single true true false false .embedded)
      ⟨64, 0x3F80000040000000⟩ ⟨64, 0x404000003F800000⟩ =
      some (.ok ⟨64, 0x3F80000040E00000⟩) := ⟨rfl, rfl⟩

theorem nonzero_payloads_delivered (event : Nat) :
    (∃ r, resolve (sourceWitness .fixed true true false false .hdl) = .ok (some r) ∧
      executeData r (constInputs ⟨16, 3 * 256 + 2⟩ ⟨16, 5 * 256 + 255⟩) (event + r.dataDelay) =
        some ⟨event, .ok ⟨32, 17 * 65536 + 7⟩⟩) ∧
    (∃ r, resolve (sourceWitness .fixed false true false false .hdl) = .ok (some r) ∧
      executeData r (constInputs ⟨8, 3⟩ ⟨16, 5 * 256 + 255⟩) (event + r.dataDelay) =
        some ⟨event, .ok ⟨32, 15 * 65536 + 65533⟩⟩) ∧
    (∃ r, resolve (sourceWitness .single false false false false .hdl) = .ok (some r) ∧
      executeData r (constInputs ⟨32, 0x3FC00000⟩ ⟨32, 0x40000000⟩) (event + r.dataDelay) =
        some ⟨event, .ok ⟨32, 0x40400000⟩⟩) ∧
    (∃ r, resolve (sourceWitness .single true true false false .hdl) = .ok (some r) ∧
      executeData r (constInputs ⟨64, 0x3F80000040000000⟩ ⟨64, 0x404000003F800000⟩)
        (event + r.dataDelay) = some ⟨event, .ok ⟨64, 0x3F80000040E00000⟩⟩) :=
  ⟨payload_probe_delivery _ _ _ _ fixed_complex_payload event,
   payload_probe_delivery _ _ _ _ mixed_payload.1 event,
   payload_probe_delivery _ _ _ _ floating_scalar_payload event,
   payload_probe_delivery _ _ _ _ floating_complex_payload.1 event⟩

/-- Unbounded natural multiplier latency family. -/
def latencyParams (latency : Nat) : Params :=
  { realWitness with multLatency := latency, misc := false }

def latencyField : Field := ⟨0, 8, 0, 1⟩

def latencyLane : Lane :=
  ⟨0, 0, 0, latencyField, latencyField,
    { widthA := 8, widthB := 8, widthOut := 16,
      pointA := 0, pointB := 0, pointOut := 0,
      signedA := true, signedB := true, signedOut := true,
      quantization := .truncate, overflow := .wrap,
      floatFormat := ⟨8, 24⟩, mode := .fixedScalar }, false⟩

def latencyCircuit (latency : Nat) : Resolved :=
  { parameters := latencyParams latency, lanes := [latencyLane],
    fieldsA := [latencyField], fieldsB := [latencyField],
    replicationA := 1, replicationB := 1, replicaDelay := 0, inputDelay := 0,
    multDelay := latency, extraDelay := 0, addDelay := 0, convertDelay := 0,
    miscDelay := none }

theorem latency_initial (m : Nat) :
    initialSetup (latencyParams m) = initialSetup (latencyParams 0) := rfl

theorem latency_expand (m : Nat) (s : Setup) :
    expandParameters (latencyParams m) s = expandParameters (latencyParams 0) s := rfl

theorem latency_lane (m : Nat) (e : Expanded) (a b : List Field) (i : Nat) :
    buildLane (latencyParams m) e a b i = buildLane (latencyParams 0) e a b i := rfl

theorem latency_lane_list (m : Nat) (e : Expanded) (a b : List Field) (indices : List Nat) :
    buildLaneList (latencyParams m) e a b indices =
      buildLaneList (latencyParams 0) e a b indices := by
  induction indices with
  | nil => rfl
  | cons i indices ih => simp only [buildLaneList, latency_lane, ih]

theorem latency_lanes (m : Nat) (e : Expanded) (a b : List Field) :
    buildLanes (latencyParams m) e a b = buildLanes (latencyParams 0) e a b :=
  latency_lane_list m e a b _

theorem latency_family_resolves (latency : Nat) :
    resolve (latencyParams latency) = .ok (some (latencyCircuit latency)) := by
  cases latency with
  | zero => rfl
  | succ n =>
    simp only [resolve, latency_initial, latency_expand, latency_lanes]
    rfl

theorem latency_family_delay (latency : Nat) : (latencyCircuit latency).dataDelay = latency := by
  simp [latencyCircuit, Resolved.dataDelay]

theorem latency_family_zero (latency : Nat) :
    busSpec (latencyCircuit latency) (⟨8, 0⟩, ⟨8, 0⟩) = .ok ⟨16, 0⟩ := by
  have legal : ZeroFrameLegal (latencyCircuit latency) 8 8 := by
    simp [ZeroFrameLegal, latencyCircuit, latencyLane, latencyField]
  simpa [latencyCircuit, latencyLane, LaneFormat.outputWidth] using
    busSpec_zero_productive_all_modes (latencyCircuit latency) 8 8 legal

theorem latency_family_productive (latency event : Nat) :
    resolve (latencyParams latency) = .ok (some (latencyCircuit latency)) ∧
      executeData (latencyCircuit latency) (zeroInputs 8 8) (event + latency) =
        some ⟨event, .ok ⟨16, 0⟩⟩ := by
  refine ⟨latency_family_resolves latency, ?_⟩
  simpa [zeroInputs, latency_family_zero, latency_family_delay] using
    delivery (latencyCircuit latency) (zeroInputs 8 8) event

def timingProbe (p : Params) : Option (Nat × Option Nat) :=
  match resolve p with
  | .ok (some r) => some (r.dataDelay, r.miscDelay)
  | _ => none

/-- CASPER-088 & CASPER-247 positive contracts: `misc` delay equals `dataDelay`
in every mode — floating scalar HDL `(3, some 3)`, floating CC HDL `(4, some 4)`,
floating CC embedded `(6, some 6)`, and fixed CC embedded `(7, some 7)`. -/
theorem floating_misc_aligned :
    timingProbe (sourceWitness .single false false true true .hdl) = some (3, some 3) ∧
    timingProbe (sourceWitness .single true true true true .hdl) = some (4, some 4) ∧
    timingProbe (sourceWitness .single true true true true .embedded) = some (6, some 6) :=
  ⟨rfl, rfl, rfl⟩

theorem fixed_embedded_cc_pipeline_aligned :
    timingProbe (sourceWitness .fixed true true true true .embedded) = some (7, some 7) ∧
    timingProbe (sourceWitness .fixed true true true true .hdl) = some (5, some 5) ∧
    timingProbe (sourceWitness .fixed false false true true .embedded) = some (3, some 3) :=
  ⟨rfl, rfl, rfl⟩

def originProbe (p : Params) (t : Nat) : Option (Option Nat × Option (Option Nat)) :=
  match resolve p with
  | .ok (some r) =>
      some ((executeData r (zeroInputs 32 32) t).map Packet.origin,
        executeMisc r (zeroInputs 32 32) t)
  | _ => none

/-- At clock 5, BOTH data and misc report originating event 2 (no sideband skew). -/
theorem floating_misc_event_aligned :
    originProbe (sourceWitness .single false false true true .hdl) 5 =
      some (some 2, some (some 2)) := rfl

/-- CASPER-246 positive contracts: custom floating mode builds row-shaped B
widths (`1 × input_vec_b`), so multi-lane replicated custom floating circuits
construct cleanly and deliver valid results. -/
def customFloatMultiLane : Params :=
  { sourceWitness .custom false false false false .hdl with
    inputVecA := 5, inputVecB := 2, maxFanout := 1 }

theorem custom_float_b_row_vector :
    match initialSetup customFloatMultiLane with
    | .ok s => s.b.widths = Matrix.row [7, 7]
    | .error _ => False := rfl

theorem custom_float_replicated_constructs :
    ∃ r, resolve customFloatMultiLane = .ok (some r) ∧
      r.lanes.length = 5 ∧ r.replicationA = 1 ∧ r.replicationB = 3 :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem custom_float_multi_lane_delivery (event : Nat) :
    ∃ r, resolve customFloatMultiLane = .ok (some r) ∧
      executeData r (zeroInputs 35 14) (event + r.dataDelay) =
        some ⟨event, .ok ⟨35, 0⟩⟩ := by
  obtain ⟨r, hr, _, _, _⟩ := custom_float_replicated_constructs
  refine ⟨r, hr, ?_⟩
  have hz : busSpec r (⟨35, 0⟩, ⟨14, 0⟩) = .ok ⟨35, 0⟩ := by
    cases hr; rfl
  simpa [zeroInputs, hz] using delivery r (zeroInputs 35 14) event

/-- CASPER-089 positive contracts: mixed real×complex routing keeps every
complex pair intact (both halves multiply by the same logical gain `port % 4`),
allocating a second replica for port 1 (`1` and `5`) when reads exceed fanout 3. -/
def mixedPairWitness : Params :=
  { realWitness with
    nBitsA := .row [8, 8, 8, 8], nBitsB := .column [8, 8, 8, 8, 8],
    cmplxB := true, maxFanout := 3 }

def portsProbe (p : Params) : Option (List Nat × List Nat) :=
  match resolve p with
  | .ok (some r) => some (r.lanes.map Lane.portA, r.lanes.map Lane.portB)
  | _ => none

theorem mixed_pair_routing_preserved :
    portsProbe mixedPairWitness =
      some ([0, 0, 1, 1, 1, 5, 2, 2, 3, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) := rfl

theorem mixed_pair_intact_witness :
    (portsProbe mixedPairWitness).map (fun ports =>
      ports.1.map (· % 4)) = some [0, 0, 1, 1, 1, 1, 2, 2, 3, 3] := by
  rw [mixed_pair_routing_preserved]
  rfl

/-- CASPER-181 positive contracts: floating CC accepts code `2` (ties-to-even),
cycles and sanitizes invalid labels to `0`, and floating scalar ignores stale
invalid fixed-point quantization/overflow descriptors. -/
def quantProbe (p : Params) : Option (List Casper.CmultFamily.Quant) :=
  match resolve p with
  | .ok (some r) => some (r.lanes.map (fun lane => lane.format.quantization))
  | _ => none

theorem floating_cc_labels_normalized :
    quantProbe { sourceWitness .single true true false false .hdl with
      inputVecA := 2, quantization := .row [1, 2] } = some [.roundAway, .roundEven] ∧
    quantProbe { sourceWitness .single true true false false .hdl with
      quantization := .scalar 2 } = some [.roundEven] ∧
    quantProbe { sourceWitness .single true true false false .hdl with
      inputVecA := 2, quantization := .row [1, 99] } = some [.roundAway, .truncate] :=
  ⟨rfl, rfl, rfl⟩

theorem floating_scalar_ignores_invalid_quant_overflow :
    ∃ r, resolve { sourceWitness .single false false false false .hdl with
      inputVecA := 2, quantization := .row [99, -5], overflow := .row [42] } = .ok (some r) ∧
      r.lanes.map (fun l => (l.format.quantization, l.format.overflow)) =
        [(.truncate, .wrap), (.truncate, .wrap)] :=
  ⟨_, rfl, rfl⟩

/-- CASPER-248 positive contracts: floating mode overrides stale multi-element
output descriptors instead of treating their lengths as 1 before complex
expansion. -/
theorem floating_overrides_stale_output_descriptors :
    ∃ r, resolve { sourceWitness .single false true false false .hdl with
      inputVecA := 2, inputVecB := 3,
      nBitsOut := .row [8, 8, 8, 8], binPtOut := .row [1, 2], typeOut := .row [0, 1] } =
        .ok (some r) ∧
      r.lanes.length = 6 :=
  ⟨_, rfl, rfl⟩

theorem floating_mixed_multi_lane_constructs :
    ∃ r, resolve { sourceWitness .custom true false false false .hdl with
      inputVecA := 3, inputVecB := 2,
      nBitsOut := .column [10, 12], binPtOut := .row [3, 4] } = .ok (some r) ∧
      r.lanes.length = 6 ∧ r.lanes.all (fun l => l.format.outputWidth == 7) = true :=
  ⟨_, rfl, rfl, rfl⟩

/-- CASPER-333 positive contracts: invalid later-lane overflow and quantization
codes are rejected upfront rather than silently inheriting an earlier lane. -/
theorem later_invalid_overflow_rejected :
    resolve { realWitness with nBitsA := .row [8, 8], overflow := .row [1, 99] } =
      .error (.invalidSelector "overflow" 1) := rfl

theorem later_invalid_quantization_rejected :
    resolve { realWitness with nBitsA := .row [8, 8], quantization := .row [1, 3] } =
      .error (.invalidSelector "quantization" 1) := rfl

theorem boolean_input_format_error :
    resolve { realWitness with typeA := .scalar 2 } = .error (.booleanFormat "a" 0) := rfl

theorem negative_multiplier_rejected :
    resolve { realWitness with multLatency := -1 } =
      .error (.primitiveBoundary "negative multiplier latency") := rfl

theorem nonpositive_floating_count_rejected :
    resolve { sourceWitness .single false false false false .hdl with inputVecA := -1 } =
      .error .nonPositiveFloatingVector ∧
    resolve { sourceWitness .single false false false false .hdl with inputVecB := 0 } =
      .error .nonPositiveFloatingVector := ⟨rfl, rfl⟩

theorem nonintegral_output_rejected :
    resolve { realWitness with
      nBitsA := .row [8, 8, 8], nBitsOut := .row [16, 16] } =
      .error (.nonintegralReplication "output") := rfl

end Casper.BusMultFamily
