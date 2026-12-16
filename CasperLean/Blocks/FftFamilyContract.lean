import CasperLean.Core.Ports
import CasperLean.Blocks.FftDirectFamilyOrdering
import CasperLean.Blocks.FftFamilyModel
import CasperLean.Blocks.FftFamilyOverflow
import CasperLean.Blocks.FftDirectFamilyHistory
import CasperLean.Blocks.BusCreateRunProofs
import CasperLean.Blocks.BusExpandEqualRunProofs
import CasperLean.Blocks.PipelineComplete

/-!
Independent composition contract for the fft wrapper. The arithmetic clauses
are the accepted numerical child relations; the complex unscrambler clause is
its independent counter/switch/last-writer history. The final reorder clause is
the accepted transposer plus RAM wire-history relation. None of these clauses
calls this family's executor or assumes any child's required output theorem.
-/
namespace Casper.FftFamily

private theorem constant_width_sum {α : Type} (values : List α) (width : Nat) :
    (values.map fun _ => width).sum = width * values.length := by
  simp [Nat.mul_comm]

private theorem packed_width_sum (values : List Nat) (width : Nat) :
    ((values.map fun value => (value % 2 ^ width, width)).map Prod.snd).sum =
      width * values.length := by
  simpa only [List.map_map, Function.comp_def] using constant_width_sum values width

/-- The arithmetic packer is the accepted MSB-first bus concatenation of
physical input words. The physical word normalization is explicit. -/
theorem packUniform_eq_concat (width : Nat) (values : List Nat) :
    FftDirectFamily.packUniform width values =
      Casper.concat (values.map fun value => (value % 2 ^ width, width)) := by
  induction values with
  | nil => rfl
  | cons first rest ih =>
      simp only [FftDirectFamily.packUniform, List.map_cons, Casper.concat]
      rw [packed_width_sum, ih]

/-- Every ordinary top input bus is the actual accepted bus_create runner.
The generated reinterpret nodes erase tags while retaining the input bits. -/
theorem bus_create_bridge (count width fuel horizon time : Nat)
    (positive : 0 < count) (before : time ≤ horizon)
    (ins : Array TypedStream) (values : Nat → Nat)
    (present : ∀ index < count, (ins[index]?.bind (·[time]?)).getD none =
      some (⟨{w := width}, values index % 2 ^ width⟩ : HW.TV)) :
    bcuDataAt (HW.Netlist.sem fuel (Blocks.busCreate (count : Int)) ins horizon) 0 time =
      some ⟨width * count,
        FftDirectFamily.packUniform width ((List.range count).map values)⟩ := by
  have physical := Blocks.busCreate_sem_value count (by omega) fuel horizon time ins
    (fun index => ⟨{w := width}, values index % 2 ^ width⟩) before present
  have widths : ((List.range count).map fun _ => width).sum = width * count := by
    simpa only [List.length_range] using constant_width_sum (List.range count) width
  have packed : Casper.concat ((List.range count).map
      (fun index => (values index % 2 ^ width, width))) =
      FftDirectFamily.packUniform width ((List.range count).map values) := by
    rw [packUniform_eq_concat]
    simp only [List.map_map, Function.comp_def]
  simpa only [bcuDataAt, physical, Option.map_some, widths, packed]

/-- Specialize the accepted bus_create bridge to the wrapper's exact
stream-major even or odd public inputs. -/
theorem core_bus_create_bridge (p : Parameters) (input : Nat → Input)
    (second : Bool) (fuel horizon time : Nat) (ins : Array TypedStream)
    (positive : 0 < busLanes p) (before : time ≤ horizon)
    (present : ∀ index < busLanes p, (ins[index]?.bind (·[time]?)).getD none =
      some (⟨{w := inputWordWidth p},
        (input time).data (index / halfLanes p)
          (2 * (index % halfLanes p) + if second then 1 else 0) %
            2 ^ inputWordWidth p⟩ : HW.TV)) :
    bcuDataAt (HW.Netlist.sem fuel (Blocks.busCreate (busLanes p : Int)) ins horizon)
      0 time = some ⟨inputWordWidth p * busLanes p,
        if second then (coreInput p input time).pol2 else (coreInput p input time).pol1⟩ := by
  have bridge := bus_create_bridge (busLanes p) (inputWordWidth p) fuel horizon time
    positive before ins (fun index => (input time).data (index / halfLanes p)
      (2 * (index % halfLanes p) + if second then 1 else 0)) present
  cases second <;> simpa only [coreInput, busValues, Bool.false_eq_true, ite_false,
    ite_true] using bridge

/-- Equal-width expansion agrees with the adapter precisely when the whole
bus width is the requested count times the requested field width. -/
theorem sliceWire_eq_field (count width index : Nat) (word : PackedWord)
    (shape : word.width = count * width) (inside : index < count) :
    FftDirectFamily.sliceWire width index (some word) =
      some ⟨width, Casper.field (List.replicate count width) word.bits index⟩ := by
  have offset : count * width - index * width - width =
      (count - (index + 1)) * width := by
    rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.sub_sub]
  have selectedWidth : (List.replicate count width)[index]?.getD 0 = width := by
    simpa only [List.getD_eq_getElem?_getD] using
      (List.getD_replicate width (y := 0) inside)
  simp [FftDirectFamily.sliceWire, shape, Casper.field,
    selectedWidth, offset]

/-- The accepted bus_expand runner realizes every width-correct requested
slice. Width disagreements retain their separate source-boundary status. -/
theorem bus_expand_bridge (count width index fuel horizon time : Nat)
    (positiveCount : 0 < count) (positiveWidth : 0 < width)
    (inside : index < count) (before : time ≤ horizon)
    (ins : Array TypedStream) (word : HW.TV)
    (shape : word.ty.w = count * width)
    (present : (ins[0]?.bind (·[time]?)).getD none = some word) :
    bcuDataAt (HW.Netlist.sem fuel
      (Blocks.busExpand ⟨true, count, [width], [0], [0]⟩) ins horizon) index time =
      FftDirectFamily.sliceWire width index (some ⟨word.ty.w, word.bits⟩) := by
  have physical := Blocks.busExpandEqual_sem_value count width 0 false
    positiveCount positiveWidth (by omega) index fuel horizon time inside before
    ins word shape present
  simp only [Bool.false_eq_true, ite_false] at physical
  rw [sliceWire_eq_field count width index _ shape inside]
  simpa only [bcuDataAt, physical, Option.map_some]

/-- With typed present overflow words and the accepted pipeline's zero
register initialization, the wrapper's one-clock overflow history is exactly
the generated pipeline runner. Arbitrary environment initialization remains
covered by OverflowContract instead of being silently set to zero. -/
theorem overflow_pipeline_bridge (network : Network) (env : Environment network)
    (biplex : Nat → BiplexOutput) (direct : Nat → FftDirectFamily.Output)
    (bits : Nat → Nat) (zero : env.overflowInitialBits = 0)
    (types : OverflowTypesAgree network)
    (present : ∀ time, joinedOverflow (streamOverflow network.source (biplex time).overflow) (direct time).overflow =
      some ⟨overflowWidth network, bits time⟩)
    (fuel horizon time : Nat) (before : time ≤ horizon) :
    bcuDataAt (HW.Netlist.sem fuel (Blocks.pipeline 1)
      #[(List.range (horizon + 1)).toArray.map fun clock =>
        some (⟨{w := overflowWidth network}, bits clock⟩ : HW.TV)] horizon) 0 time =
      overflowTrace network env biplex direct time := by
  have physical := Blocks.pipeline_complete 1 fuel horizon time
    ({w := overflowWidth network} : HW.Ty) bits before
  unfold Blocks.PipelineContract at physical
  norm_num only [Nat.cast_one] at physical
  unfold bcuDataAt
  rw [physical]
  cases time with
  | zero => simp [overflowTrace, ButterflyDirectFamily.pipeline, overflowInitial, zero, types]
  | succ time =>
      simp [overflowTrace, ButterflyDirectFamily.pipeline, present]

structure CoreInputContract (p : Parameters) (input : Nat → Input)
    (child : Nat → Blocks.BiplexCoreFamily.Input) : Prop where
  even : ∀ time, FftDirectFamily.UniformPackingContract (inputWordWidth p)
    (busValues p (input time) false) (child time).pol1
  odd : ∀ time, FftDirectFamily.UniformPackingContract (inputWordWidth p)
    (busValues p (input time) true) (child time).pol2
  sync : ∀ time, (child time).sync = (input time).sync
  shift : ∀ time, (child time).shift = (input time).shift
  enable : ∀ time, (child time).enable = if p.async then (input time).enable else true

def specifiedBcuData (network : Network) (env : Environment network) (core : CoreTrace)
    (second : Bool) : Nat → Nat :=
  BiplexCplxUnscrambler.Storage.outputData (bcuConfig network) (bcu_config_positive network)
    (Blocks.bcuBramMap (bcuConfig network))
    (bcuType network) (completedCoreSync env core) (completedCoreEnable env core)
    (completedCoreData env core false) (completedCoreData env core true) second

def specifiedBcuSync (network : Network) (env : Environment network) (core : CoreTrace) : Nat → Bool :=
  BiplexCplxUnscrambler.Storage.outputSync (bcuConfig network) (bcu_config_positive network)
    (Blocks.bcuBramMap (bcuConfig network))
    (completedCoreSync env core) (completedCoreEnable env core)

def specifiedBcuValid (network : Network) (env : Environment network) (core : CoreTrace) : Nat → Bool :=
  BiplexCplxUnscrambler.Storage.outputValid (bcuConfig network) (Blocks.bcuBramMap (bcuConfig network)) (completedCoreEnable env core)

structure BiplexContract (network : Network) (env : Environment network) (core : CoreTrace)
    (output : Nat → BiplexOutput) : Prop where
  data : ∀ time stream lane,
    (output time).data stream lane = some
      ⟨2 * (directWidth network.source).toNat,
       specifiedBcuData network env core (decide (lane % 2 = 1)) time /
         2 ^ ((bcuType network).w -
           (stream * halfLanes network.source + lane / 2) *
             (2 * (directWidth network.source).toNat) -
           2 * (directWidth network.source).toNat) %
         2 ^ (2 * (directWidth network.source).toNat)⟩
  sync : ∀ time, (output time).sync = some (specifiedBcuSync network env core time)
  overflow : ∀ time, (output time).overflow = (core.values time).overflow
  valid : ∀ time, (output time).valid = if network.source.async then
      some (some (specifiedBcuValid network env core time)) else none

structure DirectInputContract (network : Network) (env : Environment network)
    (input : Nat → Input) (biplex : Nat → BiplexOutput)
    (child : Nat → FftDirectFamily.Input) : Prop where
  data : ∀ time stream lane, (child time).data stream lane =
    match (biplex time).data stream lane with
    | none => env.directDataCompletion time stream lane
    | some word => word.bits
  sync : ∀ time, (child time).sync =
    match (biplex time).sync with
    | none => env.directControlCompletion false time
    | some value => value
  shift : ∀ time, (child time).shift =
    (input time).shift / 2 ^ (gap network.source).toNat % 2 ^ network.source.nInputs.toNat
  enable : ∀ time, (child time).enable =
    if network.source.async then
      match (biplex time).valid.getD none with
      | none => env.directControlCompletion true time
      | some value => value
    else true

def OverflowContract (network : Network) (env : Environment network)
    (biplex : Nat → BiplexOutput) (direct : Nat → FftDirectFamily.Output)
    (overflow : Nat → Option PackedWord) : Prop :=
  overflow 0 = overflowInitial network env ∧
  ∀ time, overflow (time + 1) = specifiedOverflowJoin (streamOverflow network.source (biplex time).overflow) (direct time).overflow

structure BypassContract (direct : Nat → FftDirectFamily.Output)
    (overflow : Nat → Option PackedWord) (output : Nat → Output) : Prop where
  data : ∀ time stream lane, (output time).data stream lane = (direct time).data stream lane
  sync : ∀ time, (output time).sync = (direct time).sync
  overflow : ∀ time, (output time).overflow = overflow time
  valid : ∀ time, (output time).valid = (direct time).valid

structure ReorderedContract (p : Parameters) (reordered : Nat → FftUnscrambler.Output)
    (overflow : Nat → Option PackedWord) (output : Nat → Output) : Prop where
  data : ∀ time stream lane, (output time).data stream lane =
    ((reordered time).data[stream * lanes p + lane]?).map fun word => ⟨word.width, word.bits⟩
  sync : ∀ time, (output time).sync = some (reordered time).sync
  overflow : ∀ time, (output time).overflow = overflow time
  valid : ∀ time, (output time).valid = (reordered time).valid.map some

def FinalInputWidths (p : Parameters) (c : FftUnscrambler.CircuitConfig)
    (direct : Nat → FftDirectFamily.Output) : Prop :=
  ∀ time stream lane, stream < streams p → lane < lanes p → ∀ word,
    (direct time).data stream lane = some word → word.width = FftUnscrambler.complexWidth c

def FinalContract (network : Network) (env : Environment network)
    (direct : Nat → FftDirectFamily.Output) (overflow : Nat → Option PackedWord)
    (output : Nat → Output) : Prop :=
  match network.final with
  | .bypass _ => BypassContract direct overflow output
  | .reorder config _ _ =>
      FinalInputWidths network.source config direct ∧
      ∃ (reordered : Nat → FftUnscrambler.Output)
        (transposer : Nat → Blocks.SquareTransposer.CircuitOutput Nat config.logLanes)
        (reorder : ReorderFamily.WireTrace),
        FftUnscrambler.TraceContract config (finalInput network env direct) env.finalInitial
          transposer reorder reordered ∧
        ReorderedContract network.source reordered overflow output

def SourceContract (network : Network) : Prop :=
  network.core.source = coreParameters network.source ∧
  network.direct.source = directParameters network.source ∧
  BiplexCplxUnscrambler.resolve (bcuParameters network.source) network.bcuSyncEnable =
    .active (bcuConfig network) ∧
  FftDirectFamily.resolveSource (FftDirectFamily.activeContext network.direct.source)
    network.direct.source = .stages .ready

/-- Exact public contract: source-resolved child configurations; independent
numerical, storage and control laws at every clock; every public data/sideband;
and the source's unaligned one-clock overflow register. -/
def FamilyContract (network : Network) (env : Environment network) (input : Nat → Input)
    (output : Nat → Output) : Prop :=
  SourceContract network ∧
  ∃ (coreInputs : Nat → Blocks.BiplexCoreFamily.Input) (core : CoreTrace)
    (biplex : Nat → BiplexOutput) (directInputs : Nat → FftDirectFamily.Input)
    (direct : Nat → FftDirectFamily.Output) (overflow : Nat → Option PackedWord),
    CoreInputContract network.source input coreInputs ∧
    Blocks.BiplexCoreFamily.FamilyContract network.core env.core coreInputs core ∧
    BiplexContract network env core biplex ∧
    DirectInputContract network env input biplex directInputs ∧
    FftDirectFamily.FamilyContract network.direct env.direct directInputs direct ∧
    OverflowContract network env biplex direct overflow ∧
    FinalContract network env direct overflow output

theorem core_input_contract (p : Parameters) (input : Nat → Input) :
    CoreInputContract p input (coreInput p input) := by
  refine ⟨?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro time
    exact FftDirectFamily.uniform_packing_contract _ _
  · intro time
    exact FftDirectFamily.uniform_packing_contract _ _

theorem bcu_async (network : Network) : (bcuConfig network).async = network.source.async := by
  cases h : network.source.async <;>
    simp [bcuConfig, bcuParameters, BiplexCplxUnscrambler.normalized, h]

theorem bcu_data_contract (network : Network) (env : Environment network) (core : CoreTrace)
    (second : Bool) (time : Nat) :
    bcuDataAt (bcuRun network env core time) (if second then 1 else 0) time =
      some ⟨(bcuType network).w, specifiedBcuData network env core second time⟩ := by
  have h := BiplexCplxUnscrambler.Storage.data_contract (bcuConfig network) (bcu_config_positive network)
    (Blocks.bcuBramMap (bcuConfig network)) (bcuInputs network env core time) time (bcuType network)
    (completedCoreSync env core) (completedCoreEnable env core)
    (completedCoreData env core false) (completedCoreData env core true)
    (BiplexCplxUnscrambler.input_witness_legal _ _ _ _ _ _ _) second time (Nat.le_refl time)
  unfold bcuDataAt bcuRun
  rw [h]
  rfl

theorem bcu_sync_contract (network : Network) (env : Environment network) (core : CoreTrace)
    (time : Nat) :
    bcuControlAt (bcuRun network env core time) 2 time =
      some (specifiedBcuSync network env core time) := by
  have h := BiplexCplxUnscrambler.Storage.sync_contract (bcuConfig network) (bcu_config_positive network)
    (Blocks.bcuBramMap (bcuConfig network)) (bcuInputs network env core time) time (bcuType network)
    (completedCoreSync env core) (completedCoreEnable env core)
    (completedCoreData env core false) (completedCoreData env core true)
    (BiplexCplxUnscrambler.input_witness_legal _ _ _ _ _ _ _) time (Nat.le_refl time)
  unfold bcuControlAt bcuRun
  rw [h]
  change some (decide ((if specifiedBcuSync network env core time then 1 else 0) ≠ 0)) = _
  have decode : ∀ value : Bool, decide ((if value then (1 : Nat) else 0) ≠ 0) = value := by
    intro value
    cases value <;> rfl
  exact congrArg some (decode (specifiedBcuSync network env core time))

theorem bcu_valid_contract (network : Network) (env : Environment network) (core : CoreTrace)
    (async : network.source.async = true) (time : Nat) :
    bcuControlAt (bcuRun network env core time) 3 time =
      some (specifiedBcuValid network env core time) := by
  have ha : (bcuConfig network).async = true := (bcu_async network).trans async
  have h := BiplexCplxUnscrambler.Storage.valid_contract (bcuConfig network) (bcu_config_positive network) ha
    (Blocks.bcuBramMap (bcuConfig network)) (bcuInputs network env core time) time (bcuType network)
    (completedCoreSync env core) (completedCoreEnable env core)
    (completedCoreData env core false) (completedCoreData env core true)
    (BiplexCplxUnscrambler.input_witness_legal _ _ _ _ _ _ _) time (Nat.le_refl time)
  unfold bcuControlAt bcuRun
  rw [h]
  change some (decide ((if specifiedBcuValid network env core time then 1 else 0) ≠ 0)) = _
  have decode : ∀ value : Bool, decide ((if value then (1 : Nat) else 0) ≠ 0) = value := by
    intro value
    cases value <;> rfl
  exact congrArg some (decode (specifiedBcuValid network env core time))

theorem biplex_contract (network : Network) (env : Environment network) (core : CoreTrace) :
    BiplexContract network env core (biplexTrace network env core) := by
  constructor
  · intro time stream lane
    change FftDirectFamily.sliceWire _ _
      (bcuDataAt (bcuRun network env core time) (if lane % 2 = 1 then 1 else 0) time) = _
    have h := bcu_data_contract network env core (decide (lane % 2 = 1)) time
    have hi : (if decide (lane % 2 = 1) then 1 else 0) =
        (if lane % 2 = 1 then 1 else 0) := by
      by_cases hl : lane % 2 = 1 <;> simp [hl]
    rw [hi] at h
    rw [h]
    rfl
  · intro time
    exact bcu_sync_contract network env core time
  · intro time
    rfl
  · intro time
    change (if network.source.async then
      some (bcuControlAt (bcuRun network env core time) 3 time) else none) = _
    cases ha : network.source.async
    · rfl
    · simp only [ha, ↓reduceIte, bcu_valid_contract network env core ha]

theorem direct_input_contract (network : Network) (env : Environment network)
    (input : Nat → Input) (biplex : Nat → BiplexOutput) :
    DirectInputContract network env input biplex (directInput network env input biplex) := by
  constructor
  · intro time stream lane
    cases h : (biplex time).data stream lane <;> simp [directInput, h]
  · intro time
    cases h : (biplex time).sync <;> simp [directInput, h]
  · intro time
    rfl
  · intro time
    cases h : (biplex time).valid.getD none <;> simp [directInput, h]

theorem overflow_contract (network : Network) (env : Environment network)
    (biplex : Nat → BiplexOutput) (direct : Nat → FftDirectFamily.Output) :
    OverflowContract network env biplex direct (overflowTrace network env biplex direct) := by
  constructor
  · rfl
  · intro time
    rw [← joined_overflow_contract]
    exact ButterflyDirectFamily.pipeline_delivery 1 _ _ time

theorem source_contract (network : Network) : SourceContract network :=
  ⟨Blocks.BiplexCoreFamily.resolve_source _ _ network.coreReady,
    network.directSource,
    BiplexCplxUnscrambler.positive_resolves _ _ network.bcuPositive network.bcuLatency network.bcuFits,
    FftDirectFamily.network_source_resolution network.direct⟩

theorem direct_async (network : Network) : network.direct.source.async = network.source.async := by
  rw [network.directSource]
  rfl

theorem direct_streams (network : Network) :
    FftDirectFamily.streamCount network.direct.source = streams network.source := by
  rw [network.directSource]
  rfl

theorem direct_lanes (network : Network) :
    FftDirectFamily.laneCount network.direct.source = lanes network.source := by
  rw [network.directSource]
  rfl

/-- The finite-prefix storage runs are observations of one history.
Changing the evaluation horizon cannot change an earlier port. -/
theorem bcu_prefix_stability (network : Network) (env : Environment network) (core : CoreTrace)
    (first second time port : Nat) (ht : time ≤ first) (hu : time ≤ second)
    (hp : port < if network.source.async then 4 else 3) :
    (((bcuRun network env core first)[port]?.bind (·[time]?)).getD none) =
      (((bcuRun network env core second)[port]?.bind (·[time]?)).getD none) := by
  have h := BiplexCplxUnscrambler.Storage.prefix_consistency (bcuConfig network)
    (bcu_config_positive network) (Blocks.bcuBramMap (bcuConfig network))
    (bcuInputs network env core first) (bcuInputs network env core second) first second
    (bcuType network) (completedCoreSync env core) (completedCoreEnable env core)
    (completedCoreData env core false) (completedCoreData env core true)
    (BiplexCplxUnscrambler.input_witness_legal _ _ _ _ _ _ _)
    (BiplexCplxUnscrambler.input_witness_legal _ _ _ _ _ _ _) time ht hu
  exact h.2 port (by simpa only [bcu_async] using hp)

/-- The literal slice adapter yields the requested bits for every incoming
bus. Its accepted bus_expand bridge separately requires matching widths. -/
theorem biplex_data_present_and_bounded (network : Network) (env : Environment network)
    (core : CoreTrace) (time stream lane : Nat) :
    ∃ word, (biplexTrace network env core time).data stream lane = some word ∧
      word.width = 2 * (directWidth network.source).toNat ∧
      word.bits < 2 ^ (2 * (directWidth network.source).toNat) := by
  refine ⟨_, (biplex_contract network env core).data time stream lane, rfl, ?_⟩
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem biplex_numeric_completion_unused (network : Network) (env : Environment network)
    (input : Nat → Input) (core : CoreTrace) (time stream lane : Nat) :
    (directInput network env input (biplexTrace network env core) time).data stream lane =
      specifiedBcuData network env core (decide (lane % 2 = 1)) time /
        2 ^ ((bcuType network).w -
          (stream * halfLanes network.source + lane / 2) *
            (2 * (directWidth network.source).toNat) -
          2 * (directWidth network.source).toNat) %
        2 ^ (2 * (directWidth network.source).toNat) := by
  simp only [directInput, (biplex_contract network env core).data time stream lane,
    Option.map_some, Option.getD_some]

/-- A source shift changes the direct tail on the same physical clock, after
the literal gap-bit slice; data-path or sync latency does not retime it. -/
theorem current_shift_reaches_both_children (network : Network) (env : Environment network)
    (input : Nat → Input) (biplex : Nat → BiplexOutput) (time : Nat) :
    (coreInput network.source input time).shift = (input time).shift ∧
    (directInput network env input biplex time).shift =
      (input time).shift / 2 ^ (gap network.source).toNat % 2 ^ network.source.nInputs.toNat :=
  ⟨rfl, rfl⟩

theorem final_overflow_is_unretimed (network : Network) (env : Environment network)
    (direct : Nat → FftDirectFamily.Output) (overflow : Nat → Option PackedWord) (time : Nat) :
    (finalObservation network env direct overflow time).overflow = overflow time := by
  unfold finalObservation
  cases network.final <;> rfl

/-- Both optional-final branches expose the same one-clock OR. It combines
the actual core and direct words at one clock, not an invented common event. -/
theorem public_overflow_next_clock (network : Network) (env : Environment network)
    (input : Nat → Input) (time : Nat) :
    (execute network env input (time + 1)).overflow = specifiedOverflowJoin
      (streamOverflow network.source ((coreTrace network env input).values time).overflow)
      (directTrace network env input
        (biplexTrace network env (coreTrace network env input)) time).overflow := by
  unfold execute
  rw [final_overflow_is_unretimed]
  exact (overflow_contract network env _ _).2 time

theorem public_overflow_startup (network : Network) (env : Environment network)
    (input : Nat → Input) :
    (execute network env input 0).overflow = overflowInitial network env := by
  unfold execute
  rw [final_overflow_is_unretimed]
  rfl

def tailInput (network : Network) (env : Environment network) (input : Nat → Input) :
    Nat → FftDirectFamily.Input :=
  directInput network env input (biplexTrace network env (coreTrace network env input))

def tailOrigin (network : Network) (env : Environment network) (input : Nat → Input)
    (lane time : Nat) : Option Nat :=
  FftDirectFamily.finalFrameOrigin network.direct env.direct (tailInput network env input) lane time

def tailLatency (network : Network) (env : Environment network) (lane : Nat) : Nat :=
  FftDirectFamily.finalPathLatency network.direct env.direct lane

def tailControlLatency (network : Network) (env : Environment network) : Nat :=
  FftDirectFamily.finalControlLatency network.direct env.direct

theorem tail_event_delivery (network : Network) (env : Environment network) (input : Nat → Input)
    (lane event : Nat) (hl : lane < lanes network.source) :
    tailOrigin network env input lane (event + tailLatency network env lane) = some event :=
  FftDirectFamily.final_frame_delivery network.direct env.direct (tailInput network env input)
    lane event (by simpa only [direct_lanes] using hl)

theorem tail_event_exact_clock (network : Network) (env : Environment network) (input : Nat → Input)
    (lane time : Nat) (hl : lane < lanes network.source) :
    tailOrigin network env input lane time =
      if tailLatency network env lane ≤ time then some (time - tailLatency network env lane)
      else none :=
  FftDirectFamily.final_frame_clock_formula network.direct env.direct (tailInput network env input)
    lane time (by simpa only [direct_lanes] using hl)

theorem tail_event_no_duplication (network : Network) (env : Environment network)
    (input : Nat → Input) (lane first second event : Nat) (hl : lane < lanes network.source)
    (hfirst : tailOrigin network env input lane first = some event)
    (hsecond : tailOrigin network env input lane second = some event) : first = second :=
  FftDirectFamily.final_frame_no_duplication network.direct env.direct (tailInput network env input)
    lane first second event (by simpa only [direct_lanes] using hl) hfirst hsecond

theorem tail_event_order (network : Network) (env : Environment network)
    (input : Nat → Input) (lane first second firstEvent secondEvent : Nat)
    (hl : lane < lanes network.source)
    (hfirst : tailOrigin network env input lane first = some firstEvent)
    (hsecond : tailOrigin network env input lane second = some secondEvent) :
    first < second ↔ firstEvent < secondEvent :=
  FftDirectFamily.final_frame_order network.direct env.direct (tailInput network env input)
    lane first second firstEvent secondEvent (by simpa only [direct_lanes] using hl) hfirst hsecond

theorem tail_numeric_delivery (network : Network) (total : FftDirectFamily.TotalNetwork network.direct)
    (env : Environment network) (input : Nat → Input) (stream lane event : Nat)
    (hs : stream < streams network.source) (hl : lane < lanes network.source) :
    ∃ word,
      (directTrace network env input (biplexTrace network env (coreTrace network env input))
        (event + tailLatency network env lane)).data stream lane = some word ∧
      tailOrigin network env input lane (event + tailLatency network env lane) = some event :=
  FftDirectFamily.network_numeric_delivery network.direct total env.direct (tailInput network env input)
    stream lane event (by simpa only [direct_streams] using hs)
    (by simpa only [direct_lanes] using hl)

theorem tail_sync_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (event : Nat) :
    (directTrace network env input (biplexTrace network env (coreTrace network env input))
      (event + tailControlLatency network env)).sync =
      some (specifiedBcuSync network env (coreTrace network env input) event) := by
  have h := FftDirectFamily.final_sync_delivery network.direct env.direct
    (tailInput network env input) event
  simpa only [directTrace, tailControlLatency, tailInput, directInput, (biplex_contract network env
    (coreTrace network env input)).sync event, Option.getD_some] using h

theorem tail_valid_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (event : Nat) :
    (directTrace network env input (biplexTrace network env (coreTrace network env input))
      (event + tailControlLatency network env)).valid =
      if network.source.async then
        some (some (specifiedBcuValid network env (coreTrace network env input) event)) else none := by
  have h := FftDirectFamily.final_valid_delivery network.direct env.direct
    (tailInput network env input) event
  rw [direct_async] at h
  cases ha : network.source.async <;>
    simpa only [directTrace, tailControlLatency, tailInput, directInput, (biplex_contract network env
      (coreTrace network env input)).valid event, ha, Bool.false_eq_true, ↓reduceIte,
      Option.getD_some] using h

theorem final_config_source (network : Network) (config : FftUnscrambler.CircuitConfig)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config) :
    config.streams = streams network.source ∧
    FftUnscrambler.laneCount config = lanes network.source ∧
    config.wordWidth = 2 * (finalWidth network.source).toNat ∧
    config.async = network.source.async ∧ FftUnscrambler.ConfigCompatible config := by
  have h := FftUnscrambler.resolveCircuit_source _ _ _ config ready
  have hc := (FftUnscrambler.resolved_family_source _ _ _ config ready).2.1
  refine ⟨?_, ?_, ?_, ?_, hc⟩ <;>
    rw [h.2.2.2] <;>
    rfl

theorem execute_bypass (network : Network) (env : Environment network) (input : Nat → Input)
    (disabled : network.source.unscramble = false) (time : Nat) :
    execute network env input time = directObservation
      (directTrace network env input (biplexTrace network env (coreTrace network env input)) time)
      (overflowTrace network env (biplexTrace network env (coreTrace network env input))
        (directTrace network env input (biplexTrace network env (coreTrace network env input))) time) := by
  unfold execute finalObservation
  cases network.final with
  | bypass _ => rfl
  | reorder _ enabled _ => simp only [disabled, Bool.false_eq_true] at enabled

theorem bypass_numeric_progress (network : Network) (total : FftDirectFamily.TotalNetwork network.direct)
    (env : Environment network) (input : Nat → Input) (disabled : network.source.unscramble = false)
    (stream lane event : Nat) (hs : stream < streams network.source) (hl : lane < lanes network.source) :
    ∃ time word, event ≤ time ∧ (execute network env input time).data stream lane = some word ∧
      tailOrigin network env input lane time = some event := by
  obtain ⟨word, present, origin⟩ := tail_numeric_delivery network total env input stream lane event hs hl
  refine ⟨event + tailLatency network env lane, word, by omega, ?_, origin⟩
  rw [execute_bypass network env input disabled]
  exact present

theorem bypass_data_shape (network : Network) (env : Environment network) (input : Nat → Input)
    (disabled : network.source.unscramble = false) (time stream lane : Nat)
    (hs : stream < streams network.source) (hl : lane < lanes network.source) (word : PackedWord)
    (present : (execute network env input time).data stream lane = some word) :
    word.width = FftDirectFamily.finalWordWidth (directParameters network.source) ∧
      word.bits < 2 ^ FftDirectFamily.finalWordWidth (directParameters network.source) := by
  rw [execute_bypass network env input disabled] at present
  have h := FftDirectFamily.public_data_shape network.direct env.direct (tailInput network env input)
    time stream lane (by simpa only [direct_streams] using hs)
    (by simpa only [direct_lanes] using hl) word present
  simpa only [network.directSource] using h

/-- At the final bus creator every present direct word has the width used
by the accepted child's packMSB, for each legal stream and lane. -/
theorem direct_to_final_word_width (network : Network) (env : Environment network)
    (input : Nat → FftDirectFamily.Input) (c : FftUnscrambler.CircuitConfig)
    (enabled : network.source.unscramble = true)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok c) :
    FinalInputWidths network.source c (FftDirectFamily.execute network.direct env.direct input) := by
  intro time stream lane hs hl word present
  have shape := FftDirectFamily.public_data_shape network.direct env.direct input
    time stream lane (by simpa only [direct_streams] using hs)
    (by simpa only [direct_lanes] using hl) word present
  change word.width = c.wordWidth
  rw [shape.1, network.directSource, (final_config_source network c ready).2.2.1]
  exact network.finalWidthReady enabled

theorem final_contract (network : Network) (env : Environment network)
    (input : Nat → FftDirectFamily.Input) (overflow : Nat → Option PackedWord) :
    let direct := FftDirectFamily.execute network.direct env.direct input
    FinalContract network env direct overflow (finalObservation network env direct overflow) := by
  let direct := FftDirectFamily.execute network.direct env.direct input
  change FinalContract network env direct overflow (finalObservation network env direct overflow)
  unfold FinalContract finalObservation
  cases h : network.final with
  | bypass disabled =>
      exact ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | reorder config enabled ready =>
      refine ⟨direct_to_final_word_width network env input config enabled ready,
        FftUnscrambler.runAt config (finalInput network env direct) env.finalInitial,
        FftUnscrambler.transposerAt config (finalInput network env direct),
        ReorderFamily.executionWires config.reorder
          (FftUnscrambler.reorderInput config (finalInput network env direct)) env.finalInitial,
        FftUnscrambler.circuit_refines_source config (finalInput network env direct) env.finalInitial,
        ?_⟩
      exact ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem execute_reorder (network : Network) (env : Environment network) (input : Nat → Input)
    (config : FftUnscrambler.CircuitConfig) (enabled : network.source.unscramble = true)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config)
    (selected : network.final = .reorder config enabled ready) (time : Nat) :
    execute network env input time = reorderedObservation network.source
      (FftUnscrambler.runAt config (finalInput network env
        (directTrace network env input (biplexTrace network env (coreTrace network env input))))
        env.finalInitial time)
      (overflowTrace network env (biplexTrace network env (coreTrace network env input))
        (directTrace network env input (biplexTrace network env (coreTrace network env input))) time) := by
  simp only [execute, finalObservation, selected]

/-- The enabled final branch has its own source-declared port width and is
physically present at every clock, including RAM startup. Presence does not
assert a valid originating event or agreement with the direct child's width. -/
theorem reordered_data_shape (network : Network) (env : Environment network) (input : Nat → Input)
    (config : FftUnscrambler.CircuitConfig) (enabled : network.source.unscramble = true)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config)
    (selected : network.final = .reorder config enabled ready) (time stream lane : Nat)
    (hs : stream < streams network.source) (hl : lane < lanes network.source) :
    ∃ word, (execute network env input time).data stream lane = some word ∧
      word.width = 2 * (finalWidth network.source).toNat ∧
      word.bits < 2 ^ (2 * (finalWidth network.source).toNat) := by
  obtain ⟨hstreams, hlanes, hwidth, _, compatible⟩ := final_config_source network config ready
  let childInput := finalInput network env
    (directTrace network env input (biplexTrace network env (coreTrace network env input)))
  have indexed := FftUnscrambler.public_lane_data_index config childInput env.finalInitial
    time stream lane compatible (by simpa only [hstreams] using hs)
    (by simpa only [hlanes] using hl)
  have metadata := FftUnscrambler.debus_metadata config stream
    (((FftUnscrambler.reorderAt config childInput env.finalInitial time).data[lane]?).getD
      (FftUnscrambler.packedWord config 0))
  refine ⟨⟨(FftUnscrambler.publicLane config childInput env.finalInitial time stream lane).width,
    (FftUnscrambler.publicLane config childInput env.finalInitial time stream lane).bits⟩, ?_, ?_, ?_⟩
  · rw [execute_reorder network env input config enabled ready selected]
    change ((FftUnscrambler.runAt config childInput env.finalInitial time).data[
      stream * lanes network.source + lane]?).map _ = _
    rw [← hlanes, indexed]
    rfl
  · exact metadata.1.trans hwidth
  · simpa only [FftUnscrambler.publicLane, FftUnscrambler.complexWidth, hwidth] using metadata.2.2.2

theorem direct_valid_mode (network : Network) (env : Environment network)
    (input : Nat → Input) (time : Nat) :
    (directTrace network env input (biplexTrace network env (coreTrace network env input)) time).valid.isSome =
      network.source.async := by
  let child := network.direct.child (FftDirectFamily.stageCount network.direct.source - 1) 0
  have generated := FftDirectFamily.final_child_is_generated network.direct 0
  have groupBound : 0 < 2 ^ (FftDirectFamily.stageCount network.direct.source - 1) :=
    Nat.pow_pos (by decide)
  have childSource := FftDirectFamily.each_child_source network.direct
    (FftDirectFamily.stageCount network.direct.source - 1) 0 generated.1 groupBound
  have childAsync : child.source.async = network.source.async := by
    rw [childSource]
    exact direct_async network
  have childShape := Blocks.BiplexCoreFamily.butterfly_valid_port_shape child
    (env.direct.coefficients (FftDirectFamily.stageCount network.direct.source - 1) 0)
    (FftDirectFamily.stageInputs network.direct env.direct (tailInput network env input)
      (FftDirectFamily.stageCount network.direct.source - 1) 0) time
  change (if network.direct.source.async then
    (FftDirectFamily.stageTrace network.direct env.direct (tailInput network env input)
      (FftDirectFamily.stageCount network.direct.source - 1) 0 time).valid else none).isSome = _
  rw [direct_async]
  cases ha : network.source.async
  · rfl
  · simp only [↓reduceIte, FftDirectFamily.stageTrace_is_child_execution]
    exact childShape.trans (childAsync.trans ha)

theorem public_valid_mode (network : Network) (env : Environment network)
    (input : Nat → Input) (time : Nat) :
    (execute network env input time).valid.isSome = network.source.async := by
  cases selected : network.final with
  | bypass disabled =>
      rw [execute_bypass network env input disabled]
      exact direct_valid_mode network env input time
  | reorder config enabled ready =>
      rw [execute_reorder network env input config enabled ready selected]
      have ha := (final_config_source network config ready).2.2.2.1
      cases async : config.async <;>
        simp only [reorderedObservation, FftUnscrambler.runAt, FftUnscrambler.observe,
          async, ↓reduceIte, Option.map_none, Option.map_some, Option.isSome_none,
          Option.isSome_some] <;> exact async.symm.trans ha

theorem reordered_event_payload (network : Network) (env : Environment network)
    (input : Nat → Input) (config : FftUnscrambler.CircuitConfig)
    (enabled : network.source.unscramble = true)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config)
    (selected : network.final = .reorder config enabled ready) (time stream lane : Nat)
    (hs : stream < streams network.source) (hl : lane < lanes network.source)
    (original : FftUnscrambler.InputEvent)
    (origin : FftUnscrambler.originalEvent config
      (finalInput network env (directTrace network env input
        (biplexTrace network env (coreTrace network env input)))) env.finalInitial
      time stream lane = some original) :
    original.stream = stream ∧
    (execute network env input time).data stream lane = some
      ⟨2 * (finalWidth network.source).toNat,
       (finalInput network env (directTrace network env input
          (biplexTrace network env (coreTrace network env input)))).data
          original.clock original.stream original.lane %
            2 ^ (2 * (finalWidth network.source).toNat)⟩ := by
  obtain ⟨hstreams, hlanes, hwidth, _, compatible⟩ := final_config_source network config ready
  let childInput := finalInput network env
    (directTrace network env input (biplexTrace network env (coreTrace network env input)))
  have payload := FftUnscrambler.original_event_payload config childInput env.finalInitial
    time stream lane original compatible (by simpa only [hstreams] using hs)
    (by simpa only [compatible.lanes, hlanes] using hl) origin
  refine ⟨payload.1, ?_⟩
  rw [execute_reorder network env input config enabled ready selected]
  change ((FftUnscrambler.runAt config childInput env.finalInitial time).data[
    stream * lanes network.source + lane]?).map _ = _
  rw [← hlanes, FftUnscrambler.public_lane_data_index config childInput env.finalInitial
    time stream lane compatible (by simpa only [hstreams] using hs)
    (by simpa only [hlanes] using hl), payload.2]
  simp only [Option.map_some, FftUnscrambler.radix, FftUnscrambler.complexWidth, hwidth,
    childInput]

def publicWordWidth (p : Parameters) : Nat :=
  if p.unscramble then 2 * (finalWidth p).toNat
  else FftDirectFamily.finalWordWidth (directParameters p)

theorem public_data_shape (network : Network) (env : Environment network) (input : Nat → Input)
    (time stream lane : Nat) (hs : stream < streams network.source) (hl : lane < lanes network.source)
    (word : PackedWord) (present : (execute network env input time).data stream lane = some word) :
    word.width = publicWordWidth network.source ∧
      word.bits < 2 ^ publicWordWidth network.source := by
  cases selected : network.final with
  | bypass disabled =>
      simpa only [publicWordWidth, disabled, Bool.false_eq_true, ↓reduceIte] using
        bypass_data_shape network env input disabled time stream lane hs hl word present
  | reorder config enabled ready =>
      obtain ⟨value, observed, width, bits⟩ :=
        reordered_data_shape network env input config enabled ready selected time stream lane hs hl
      have same : value = word := Option.some.inj (observed.symm.trans present)
      subst word
      simpa only [publicWordWidth, enabled, ↓reduceIte] using And.intro width bits

theorem source_growth_width_agreement (p : Parameters) (hp : 0 < p.nInputs) :
    FinalWidthsAgree p := by
  unfold FinalWidthsAgree FftDirectFamily.finalWordWidth FftDirectFamily.finalComponentWidth
  cases growth : p.bitgrowth <;>
    simp [FftDirectFamily.stageInputWidth, FftDirectFamily.widthLimit,
      FftDirectFamily.growthEnabled, FftDirectFamily.effectiveInputWidth, FftDirectFamily.stageCount,
      directParameters, directWidth, finalWidth, gap, growth] <;> omega

theorem final_width_exact (network : Network) :
    FftDirectFamily.finalWordWidth network.direct.source = 2 * (finalWidth network.source).toNat := by
  rw [network.directSource]
  exact source_growth_width_agreement _ network.parentReady.1

theorem source_shift_slice_distinguishing_witness :
    let p : Parameters := { fftSize := 4, nInputs := 1 }
    directShift p 7 = 0 ∧ directShift p 8 = 1 ∧ directShift p 16 = 0 := by decide

def bcuValidLatency (network : Network) : Nat :=
  BiplexCplxUnscrambler.Storage.validDelay (bcuConfig network) (Blocks.bcuBramMap (bcuConfig network)) true + 2

/-- Exact accepted-core-enable to direct-tail-valid clock, for arbitrary
stall histories. This sideband theorem makes no data-alignment assertion. -/
theorem core_to_tail_valid_clock (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (event : Nat) :
    (directTrace network env input (biplexTrace network env (coreTrace network env input))
      (event + bcuValidLatency network + tailControlLatency network env)).valid =
      some (some (completedCoreEnable env (coreTrace network env input) event)) := by
  rw [tail_valid_delivery network env input (event + bcuValidLatency network)]
  simp only [async, ↓reduceIte]
  have h := BiplexCplxUnscrambler.Storage.valid_event_identity (bcuConfig network)
    ((bcu_async network).trans async) (Blocks.bcuBramMap (bcuConfig network)) (completedCoreEnable env (coreTrace network env input)) event
  simpa only [specifiedBcuValid, bcuValidLatency, Nat.add_assoc, Function.comp_apply] using
    congrArg (some ∘ some) h

theorem bypass_valid_exact_clock (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true)
    (disabled : network.source.unscramble = false) (event : Nat) :
    (execute network env input
      (event + bcuValidLatency network + tailControlLatency network env)).valid =
      some (some (completedCoreEnable env (coreTrace network env input) event)) := by
  rw [execute_bypass network env input disabled]
  exact core_to_tail_valid_clock network env input async event

theorem reordered_valid_exact_clock (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true)
    (config : FftUnscrambler.CircuitConfig) (enabled : network.source.unscramble = true)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config)
    (selected : network.final = .reorder config enabled ready) (event : Nat) :
    (execute network env input
      (event + bcuValidLatency network + tailControlLatency network env +
        (ReorderFamily.outputDelay config.reorder + config.logLanes))).valid =
      some (some (completedCoreEnable env (coreTrace network env input) event)) := by
  let direct := directTrace network env input (biplexTrace network env (coreTrace network env input))
  let time := event + bcuValidLatency network + tailControlLatency network env
  have hinput : (finalInput network env direct).enable time =
      completedCoreEnable env (coreTrace network env input) event := by
    simp only [finalInput, async, ↓reduceIte, direct, time,
      core_to_tail_valid_clock network env input async event, Option.getD_some]
  have configAsync := ((final_config_source network config ready).2.2.2.1).trans async
  have h := FftUnscrambler.asynchronous_valid_latency config (finalInput network env direct)
    env.finalInitial (time + (ReorderFamily.outputDelay config.reorder + config.logLanes)) configAsync
  have delay : ReorderFamily.clockDelay false
      (ReorderFamily.outputDelay config.reorder + config.logLanes)
      (finalInput network env direct).enable
      (time + (ReorderFamily.outputDelay config.reorder + config.logLanes)) =
      completedCoreEnable env (coreTrace network env input) event := by
    have large : ¬ time + (ReorderFamily.outputDelay config.reorder + config.logLanes) <
        ReorderFamily.outputDelay config.reorder + config.logLanes := by omega
    simpa only [ReorderFamily.clockDelay, if_neg large, Nat.add_sub_cancel] using hinput
  rw [delay] at h
  rw [execute_reorder network env input config enabled ready selected]
  change (FftUnscrambler.runAt config (finalInput network env direct) env.finalInitial
    (time + (ReorderFamily.outputDelay config.reorder + config.logLanes))).valid.map some = _
  rw [h]
  rfl

def coreFrontControlLatency (stage : Blocks.BiplexCoreFamily.StageConfig) : Nat :=
  stage.fan + stage.bram + stage.mux + (stage.fan + stage.bram)

def coreStageControlLatency (stage : Blocks.BiplexCoreFamily.StageConfig)
    (coefficients : Blocks.BiplexCoreFamily.StageCoefficients stage) : Nat :=
  coreFrontControlLatency stage + ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients +
    ButterflyDirectFamily.controlTailCycles stage.butterfly

theorem core_front_enable_delivery (stage : Blocks.BiplexCoreFamily.StageConfig)
    (input : Nat → Blocks.FftStageNFamily.Input) (async : stage.source.async = true) (event : Nat) :
    Blocks.FftStageNFamily.enableToButterfly stage input
      (event + coreFrontControlLatency stage) = (input event).enable := by
  simp only [Blocks.FftStageNFamily.enableToButterfly, Blocks.FftStageNFamily.muxEnable,
    Blocks.FftStageNFamily.frontEnable, async, ↓reduceIte,
    Blocks.FftStageNFamily.clockDelay, ButterflyDirectFamily.pipeline_compose]
  have delivery := ButterflyDirectFamily.pipeline_delivery (coreFrontControlLatency stage)
    (Blocks.FftStageNFamily.inputEnable stage input) false event
  simpa only [coreFrontControlLatency, Nat.add_assoc, Blocks.FftStageNFamily.inputEnable,
    async, ↓reduceIte] using delivery

theorem core_stage_valid_delivery (stage : Blocks.BiplexCoreFamily.StageConfig)
    (policy : Blocks.BiplexCoreFamily.StagePolicy)
    (coefficients : Blocks.BiplexCoreFamily.StageCoefficients stage)
    (input : Nat → Blocks.FftStageNFamily.Input) (async : stage.source.async = true) (event : Nat) :
    (Blocks.FftStageNFamily.execute stage policy coefficients input
      (event + coreStageControlLatency stage coefficients)).valid = some (some (input event).enable) := by
  let childInput := Blocks.FftStageNFamily.butterflyInput
    (Blocks.FftStageNFamily.executeFront stage policy input)
  let frontEvent := event + coreFrontControlLatency stage
  have childAsync := (Blocks.BiplexCoreFamily.stage_butterfly_async stage).trans async
  have front : (childInput frontEvent).enable = (input event).enable :=
    core_front_enable_delivery stage input async event
  have twiddle := ButterflyDirectFamily.twiddle_delivery_sidebands stage.butterfly
    coefficients childInput frontEvent
  have tail := ButterflyDirectFamily.sideband_delivery stage.butterfly childInput
    (ButterflyDirectFamily.executeTwiddle stage.butterfly coefficients childInput)
    (frontEvent + ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients)
  have output : (ButterflyDirectFamily.execute stage.butterfly coefficients childInput
      (frontEvent + ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients +
        ButterflyDirectFamily.controlTailCycles stage.butterfly)).valid =
      some (some (input event).enable) := by
    rw [ButterflyDirectFamily.execute, tail.2]
    simp only [twiddle.2, childAsync, ↓reduceIte, Option.getD_some, front]
  simpa only [Blocks.FftStageNFamily.execute, Blocks.FftStageNFamily.observe,
    coreStageControlLatency, childInput, frontEvent, Nat.add_assoc] using output

def coreCascadeControlLatency : {stages : List Blocks.BiplexCoreFamily.StageConfig} →
    Blocks.BiplexCoreFamily.Environment stages → Nat
  | _, .nil => 0
  | _, @Blocks.BiplexCoreFamily.Environment.cons stage _ _ coefficients tail =>
      coreStageControlLatency stage coefficients + coreCascadeControlLatency tail

/-- Local input-valid propagation through the actual recursive core. The
input-side premise is discharged by the top root event in the public law. -/
theorem core_cascade_valid_delivery {stages : List Blocks.BiplexCoreFamily.StageConfig}
    (environment : Blocks.BiplexCoreFamily.Environment stages)
    (allAsync : ∀ stage ∈ stages, stage.source.async = true)
    (shift : Nat → Nat) (previous : CoreTrace) (event : Nat) (value : Bool)
    (present : (previous.values event).valid = some (some value)) :
    ((Blocks.BiplexCoreFamily.cascade environment true shift previous).values
      (event + coreCascadeControlLatency environment)).valid = some (some value) := by
  revert allAsync previous event
  induction environment with
  | nil =>
      intro _ previous event present
      simpa only [coreCascadeControlLatency, Nat.add_zero, Blocks.BiplexCoreFamily.cascade] using present
  | @cons stage rest policy coefficients tail ih =>
      intro allAsync previous event present
      have stageAsync := allAsync stage (by simp)
      have stageValid := core_stage_valid_delivery stage policy coefficients
        (Blocks.BiplexCoreFamily.connect true shift previous.values) stageAsync event
      have delivered :
          ((Blocks.BiplexCoreFamily.executeStage stage policy coefficients true shift previous).values
            (event + coreStageControlLatency stage coefficients)).valid = some (some value) := by
        simpa only [Blocks.BiplexCoreFamily.executeStage, Blocks.BiplexCoreFamily.connect,
          ↓reduceIte, present, Option.getD_some] using stageValid
      have remaining := ih (fun next member => allAsync next (by simp [member]))
        (Blocks.BiplexCoreFamily.executeStage stage policy coefficients true shift previous)
        (event + coreStageControlLatency stage coefficients) delivered
      simpa only [Blocks.BiplexCoreFamily.cascade, coreCascadeControlLatency, Nat.add_assoc] using remaining

def coreControlLatency (network : Network) (env : Environment network) : Nat :=
  coreCascadeControlLatency
    (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)

theorem root_to_core_valid_clock (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (event : Nat) :
    ((coreTrace network env input).values (event + coreControlLatency network env)).valid =
      some (some (input event).enable) := by
  have source := Blocks.BiplexCoreFamily.resolve_source _ _ network.coreReady
  have coreAsync : network.core.source.async = true := by
    rw [source]
    exact async
  have initial : ((Blocks.BiplexCoreFamily.seedTrace network.core.source
      (coreInput network.source input)).values event).valid = some (some (input event).enable) := by
    simp only [Blocks.BiplexCoreFamily.seedTrace, Blocks.BiplexCoreFamily.seedValues,
      coreInput, coreAsync, async, ↓reduceIte]
  have result := core_cascade_valid_delivery
    (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
    (fun stage member => (network.core.stage_async stage member).trans coreAsync)
    (fun time => (coreInput network.source input time).shift)
    (Blocks.BiplexCoreFamily.seedTrace network.core.source (coreInput network.source input))
    event (input event).enable initial
  simpa only [coreTrace, Blocks.BiplexCoreFamily.execute, coreControlLatency, coreAsync] using result

theorem core_control_completion_unused_after_fill (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (event : Nat) :
    completedCoreEnable env (coreTrace network env input) (event + coreControlLatency network env) =
      (input event).enable := by
  simp only [completedCoreEnable, async, ↓reduceIte,
    root_to_core_valid_clock network env input async event, Option.getD_some]

def publicValidLatency (network : Network) (env : Environment network) : Nat :=
  coreControlLatency network env + bcuValidLatency network + tailControlLatency network env +
    match network.final with
    | .bypass _ => 0
    | .reorder config _ _ => ReorderFamily.outputDelay config.reorder + config.logLanes

/-- Every asserted or deasserted root-enable event reaches the public valid
sideband at one exact physical clock, through all actual child stages. Sync,
data, shifts, coefficients and stalls remain arbitrary; no alignment between
the delayed sideband and the memory's originating data event is inferred. -/
theorem root_valid_exact_clock (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (event : Nat) :
    (execute network env input (event + publicValidLatency network env)).valid =
      some (some (input event).enable) := by
  cases selected : network.final with
  | bypass disabled =>
      have h := bypass_valid_exact_clock network env input async disabled
        (event + coreControlLatency network env)
      rw [core_control_completion_unused_after_fill network env input async event] at h
      simpa only [publicValidLatency, selected, Nat.add_zero, Nat.add_assoc] using h
  | reorder config enabled ready =>
      have h := reordered_valid_exact_clock network env input async config enabled ready selected
        (event + coreControlLatency network env)
      rw [core_control_completion_unused_after_fill network env input async event] at h
      simpa only [publicValidLatency, selected, Nat.add_assoc] using h

theorem every_root_valid_event_is_delivered (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (event : Nat)
    (enabled : (input event).enable = true) :
    ∃ time, event ≤ time ∧ (execute network env input time).valid = some (some true) := by
  refine ⟨event + publicValidLatency network env, by omega, ?_⟩
  rw [root_valid_exact_clock network env input async event, enabled]

theorem quiet_clock (latency : Nat) (signal : Nat → Bool)
    (quiet : ∀ time, signal time = false) (time : Nat) :
    ButterflyDirectFamily.pipeline latency signal false time = false := by
  rw [ButterflyDirectFamily.pipeline_contract]
  simp [ButterflyDirectFamily.clockSpecification, quiet]

theorem quiet_wire_twiddle (async : Bool) (latency : Nat)
    (input : Nat → ButterflyDirectFamily.Input) (quiet : ∀ time, (input time).sync = false)
    (time : Nat) :
    (ButterflyDirectFamily.executeWireTwiddle async latency input time).sync.getD false = false := by
  rw [ButterflyDirectFamily.wire_twiddle_contract]
  by_cases present : latency ≤ time <;>
    simp [ButterflyDirectFamily.wireTwiddleSpecification,
      ButterflyDirectFamily.wireTwiddleObservation, present, quiet]

theorem quiet_stage_twiddle (config : TwiddleStage2.Config)
    (input : Nat → ButterflyDirectFamily.Input) (quiet : ∀ time, (input time).sync = false)
    (time : Nat) :
    (ButterflyDirectFamily.stageObservation config
      (TwiddleStage2.execute config (ButterflyDirectFamily.stageHistory config input) time)).sync.getD false = false := by
  by_cases delivered : config.total ≤ time
  · have h := ButterflyDirectFamily.stage_twiddle_delivery config input (time - config.total)
    rw [Nat.sub_add_cancel delivered] at h
    rw [h]
    exact quiet _
  · rw [ButterflyDirectFamily.stage_twiddle_startup config input time (by omega)]
    rfl

theorem quiet_general_twiddle (config : TwiddleGeneralFamily.Config)
    (data : CoeffGenFamily.ResolvedData) (input : Nat → TwiddleGeneralFamily.Input)
    (quiet : ∀ time, (input time).sync = false) (time : Nat) :
    (TwiddleGeneralFamily.execute config data input time).sync.getD false = false := by
  by_cases delivered : TwiddleGeneralFamily.totalDataLatency config data ≤ time
  · have h := TwiddleGeneralFamily.public_sideband_delivery config data input
      (time - TwiddleGeneralFamily.totalDataLatency config data)
    rw [Nat.sub_add_cancel delivered] at h
    rw [h.2.1]
    exact quiet _
  · change ((TwiddleGeneralFamily.executeSide config data input time).map
      (TwiddleGeneralFamily.unpackSync config.source)).getD false = false
    unfold TwiddleGeneralFamily.executeSide
    rw [(TwiddleGeneralFamily.multiplier_pipeline_alignment config).1]
    change ((BusMultFamily.registers
      (BusMultFamily.registers (TwiddleGeneralFamily.multiplierInputs config data input).misc
        config.multiplier.dataDelay)
      (TwiddleGeneralFamily.postMultiplierLatency config) time).map
        (TwiddleGeneralFamily.unpackSync config.source)).getD false = false
    rw [BusMultFamily.registers_compose, BusMultFamily.registers_clock]
    split
    · rename_i downstream
      have beforeCoefficient : time - (config.multiplier.dataDelay +
          TwiddleGeneralFamily.postMultiplierLatency config) <
          TwiddleGeneralFamily.coefficientLatency config data := by
        unfold TwiddleGeneralFamily.totalDataLatency at delivered
        omega
      simp only [TwiddleGeneralFamily.multiplierInputs, TwiddleGeneralFamily.routedInputs,
        TwiddleGeneralFamily.coefficient_misc_startup config data input _ beforeCoefficient,
        Option.map_some, Nat.zero_mod, Option.getD_some]
      simp [TwiddleGeneralFamily.unpackSync]
    · rfl

theorem quiet_twiddle (parameters : ButterflyDirectFamily.Parameters)
    (twiddle : ButterflyDirectFamily.TwiddleConfig)
    (data : ButterflyDirectFamily.TwiddleEnvironment twiddle)
    (input : Nat → ButterflyDirectFamily.Input) (quiet : ∀ time, (input time).sync = false)
    (time : Nat) :
    (ButterflyDirectFamily.executeTwiddleFor parameters twiddle data input time).sync.getD false = false := by
  cases twiddle with
  | passThrough => exact quiet_wire_twiddle parameters.async 0 input quiet time
  | coeffZero delay => exact quiet_wire_twiddle parameters.async delay input quiet time
  | coeffOne delay => exact quiet_wire_twiddle parameters.async delay input quiet time
  | quarterTurn c =>
      change (BusMultFamily.registers (fun t => some (input t).sync)
        (TwiddleGeneralFamily.rotationLatency c) time).getD false = false
      rw [BusMultFamily.registers_clock]
      split <;> simp [quiet]
  | stageTwo config => exact quiet_stage_twiddle config input quiet time
  | general config =>
      exact quiet_general_twiddle config data
        (ButterflyDirectFamily.generalInputs input) (fun t => quiet t) time

theorem butterfly_sync_quiet (config : ButterflyDirectFamily.Config)
    (coefficients : ButterflyDirectFamily.TwiddleEnvironment config.twiddle)
    (input : Nat → ButterflyDirectFamily.Input) (quiet : ∀ time, (input time).sync = false)
    (time : Nat) :
    (ButterflyDirectFamily.execute config coefficients input time).sync.getD false = false := by
  change (ButterflyDirectFamily.pipeline (ButterflyDirectFamily.controlTailCycles config)
    (fun t => (ButterflyDirectFamily.executeTwiddle config coefficients input t).sync)
    (some false) time).getD false = false
  rw [ButterflyDirectFamily.pipeline_contract]
  unfold ButterflyDirectFamily.clockSpecification
  split
  · exact quiet_twiddle config.source config.twiddle coefficients input quiet _
  · rfl

theorem sync_counter_quiet (depth : Nat) (sync enable : Nat → Bool)
    (quiet : ∀ time, sync time = false) (time : Nat) :
    Blocks.FftStageNFamily.syncCounter depth sync enable time = 0 := by
  induction time with
  | zero => rfl
  | succ time ih => simp [Blocks.FftStageNFamily.syncCounter, quiet, ih]

theorem core_front_sync_quiet (stage : Blocks.BiplexCoreFamily.StageConfig)
    (input : Nat → Blocks.FftStageNFamily.Input) (quiet : ∀ time, (input time).sync = false)
    (time : Nat) : Blocks.FftStageNFamily.syncToButterfly stage input time = false := by
  have frontQuiet : ∀ t, Blocks.FftStageNFamily.frontSync stage input t = false :=
    quiet_clock _ _ quiet
  have delayQuiet : ∀ t, Blocks.FftStageNFamily.syncToDelay stage input t = false :=
    quiet_clock _ _ frontQuiet
  have dueQuiet (t : Nat) : decide (Blocks.FftStageNFamily.syncCounter stage.depth
      (Blocks.FftStageNFamily.syncToDelay stage input)
      (Blocks.FftStageNFamily.muxEnable stage input) t = 1) = false := by
    rw [sync_counter_quiet _ _ _ delayQuiet]
    rfl
  simp only [Blocks.FftStageNFamily.syncToButterfly, Blocks.FftStageNFamily.asyncDue, dueQuiet, Bool.false_and]
  split
  · exact quiet_clock _ _ (fun _ => rfl) time
  · rfl

theorem core_stage_sync_quiet (stage : Blocks.BiplexCoreFamily.StageConfig)
    (policy : Blocks.BiplexCoreFamily.StagePolicy)
    (coefficients : Blocks.BiplexCoreFamily.StageCoefficients stage)
    (input : Nat → Blocks.FftStageNFamily.Input) (quiet : ∀ time, (input time).sync = false)
    (time : Nat) :
    (Blocks.FftStageNFamily.execute stage policy coefficients input time).sync.getD false = false :=
  butterfly_sync_quiet stage.butterfly coefficients
    (Blocks.FftStageNFamily.butterflyInput (Blocks.FftStageNFamily.executeFront stage policy input))
    (core_front_sync_quiet stage input quiet) time

theorem core_cascade_sync_quiet {stages : List Blocks.BiplexCoreFamily.StageConfig}
    (environment : Blocks.BiplexCoreFamily.Environment stages) (async : Bool) (shift : Nat → Nat) :
    ∀ (previous : CoreTrace), (∀ time, (previous.values time).sync.getD false = false) →
      ∀ time, ((Blocks.BiplexCoreFamily.cascade environment async shift previous).values time).sync.getD false = false := by
  induction environment with
  | nil => intro previous quiet time; exact quiet time
  | @cons stage rest policy coefficients tail ih =>
      intro previous quiet
      apply ih (Blocks.BiplexCoreFamily.executeStage stage policy coefficients async shift previous)
      exact core_stage_sync_quiet stage policy coefficients
        (Blocks.BiplexCoreFamily.connect async shift previous.values) quiet

theorem root_quiet_core_sync (network : Network) (env : Environment network)
    (input : Nat → Input) (quiet : ∀ time, (input time).sync = false) :
    ∀ time, ((coreTrace network env input).values time).sync.getD false = false :=
  core_cascade_sync_quiet
    (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
    network.core.source.async (fun t => (coreInput network.source input t).shift)
    (Blocks.BiplexCoreFamily.seedTrace network.core.source (coreInput network.source input)) quiet

theorem direct_stage_sync_quiet (network : FftDirectFamily.Network) (env : FftDirectFamily.Environment network)
    (input : Nat → FftDirectFamily.Input) (quiet : ∀ time, (input time).sync = false)
    (completion : ∀ stage group time, env.controlCompletion stage group false time = false)
    (stage group time : Nat) :
    (FftDirectFamily.stageTrace network env input stage group time).sync.getD false = false := by
  induction stage generalizing group time with
  | zero =>
      apply butterfly_sync_quiet _ _ _ ?_ time
      intro t
      exact quiet t
  | succ stage ih =>
      apply butterfly_sync_quiet _ _ _ ?_ time
      intro t
      change (FftDirectFamily.stageTrace network env input stage (group / 2) t).sync.getD
        (env.controlCompletion (stage + 1) group false t) = false
      rw [completion]
      exact ih (group / 2) t

theorem direct_sync_quiet (network : FftDirectFamily.Network) (env : FftDirectFamily.Environment network)
    (input : Nat → FftDirectFamily.Input) (quiet : ∀ time, (input time).sync = false)
    (completion : ∀ stage group time, env.controlCompletion stage group false time = false)
    (time : Nat) : (FftDirectFamily.execute network env input time).sync.getD false = false :=
  direct_stage_sync_quiet network env input quiet completion _ 0 time

def QuietCompletions (network : Network) (env : Environment network) : Prop :=
  (∀ time, env.coreControlCompletion false time = false) ∧
  (∀ time, env.directControlCompletion false time = false) ∧
  (∀ stage group time, env.direct.controlCompletion stage group false time = false)

/-- Resolving the unset synchronous constant to false really disables the
final child's admissions. Its physical startup words must not be advertised
as delivered FFT input events. -/
theorem false_final_constant_has_no_events (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = false)
    (constant : network.finalSyncEnable = false) (config : FftUnscrambler.CircuitConfig)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config)
    (time stream lane : Nat) :
    FftUnscrambler.originalEvent config
      (finalInput network env (directTrace network env input
        (biplexTrace network env (coreTrace network env input)))) env.finalInitial
      time stream lane = none := by
  have source := FftUnscrambler.resolveCircuit_source _ _ _ config ready
  have configAsync : config.async = false :=
    ((final_config_source network config ready).2.2.2.1).trans async
  have configConstant : config.synchronousEnable = false := by
    rw [source.2.2.2]
    exact constant
  exact FftUnscrambler.synchronous_false_constant_no_events config _ env.finalInitial
    configAsync configConstant time stream lane

/-- All supported resolved configurations, all primitive/coefficient policies,
all completion/initial-memory choices, all payload histories, and every clock.
No correct-child-output, step-refinement or eventual-output assumption occurs. -/
theorem full_contract (network : Network) (env : Environment network) (input : Nat → Input) :
    FamilyContract network env input (execute network env input) := by
  refine ⟨source_contract network,
    coreInput network.source input, coreTrace network env input,
    biplexTrace network env (coreTrace network env input),
    directInput network env input (biplexTrace network env (coreTrace network env input)),
    directTrace network env input (biplexTrace network env (coreTrace network env input)),
    overflowTrace network env (biplexTrace network env (coreTrace network env input))
      (directTrace network env input (biplexTrace network env (coreTrace network env input))),
    core_input_contract network.source input,
    Blocks.BiplexCoreFamily.family_contract network.core env.core (coreInput network.source input),
    biplex_contract network env (coreTrace network env input),
    direct_input_contract network env input _,
    FftDirectFamily.family_contract network.direct env.direct _,
    overflow_contract network env _ _, final_contract network env (tailInput network env input) _⟩

/-- Reference inventory and routes. The independent table is in source
port order with an entry for each of the two wrapper bus parities. -/
def requiredNodes (p : Parameters) : List DrawNode :=
  [DrawNode.sync,DrawNode.shift,DrawNode.syncOut,DrawNode.flag,DrawNode.biplex,DrawNode.direct,DrawNode.slice,DrawNode.join,
   DrawNode.localSync,DrawNode.localShift,DrawNode.localSyncOut,DrawNode.localFlag,DrawNode.ingress 0,DrawNode.ingress 1,DrawNode.core,DrawNode.bcu,DrawNode.split 0,DrawNode.split 1] ++
  (List.range (streams p * lanes p)).flatMap (fun n => [DrawNode.input n,DrawNode.output n,DrawNode.localIn n,DrawNode.localOut n]) ++
  (if p.async then [DrawNode.enable,DrawNode.valid,DrawNode.localEn,DrawNode.localValid] else []) ++
  (if p.unscramble then [DrawNode.final] else []) ++
  (if halfLanes p = 1 then [] else [DrawNode.expand,DrawNode.pack] ++ (List.range (streams p)).map DrawNode.reduce)

def requiredWires (p : Parameters) : List DrawWire :=
  let d := streams p * lanes p
  let h := halfLanes p
  let arithmetic : List DrawWire :=
    [(DrawNode.sync,1,DrawNode.biplex,1),(DrawNode.shift,1,DrawNode.biplex,2),(DrawNode.biplex,1,DrawNode.direct,1),
     (DrawNode.shift,1,DrawNode.slice,1),(DrawNode.slice,1,DrawNode.direct,2),(DrawNode.direct,d+2,DrawNode.join,1),(DrawNode.join,1,DrawNode.flag,1),
     (DrawNode.localSync,1,DrawNode.core,1),(DrawNode.localShift,1,DrawNode.core,2),(DrawNode.ingress 0,1,DrawNode.core,3),(DrawNode.ingress 1,1,DrawNode.core,4),
     (DrawNode.core,1,DrawNode.bcu,3),(DrawNode.core,2,DrawNode.bcu,1),(DrawNode.core,3,DrawNode.bcu,2),(DrawNode.core,4,DrawNode.localFlag,1),
     (DrawNode.bcu,3,DrawNode.localSyncOut,1),(DrawNode.bcu,1,DrawNode.split 0,1),(DrawNode.bcu,2,DrawNode.split 1,1)]
  let samples : List DrawWire := (List.range d).flatMap fun k =>
    [(DrawNode.input k,1,DrawNode.biplex,k+3),(DrawNode.biplex,k+2,DrawNode.direct,k+3),
     (DrawNode.localIn k,1,DrawNode.ingress (k%2),k/2+1),(DrawNode.split (k%2),k/2+1,DrawNode.localOut k,1)] ++
    if p.unscramble then [(DrawNode.direct,k+2,DrawNode.final,k+2),(DrawNode.final,k+2,DrawNode.output k,1)]
    else [(DrawNode.direct,k+2,DrawNode.output k,1)]
  let flags : List DrawWire :=
    if h = 1 then [(DrawNode.biplex,d+2,DrawNode.join,2)]
    else [(DrawNode.biplex,d+2,DrawNode.expand,1),(DrawNode.pack,1,DrawNode.join,2)] ++
      (List.range (streams p)).flatMap fun i =>
        ((List.range h).map fun j => (DrawNode.expand,i*h+j+1,DrawNode.reduce i,j+1)) ++ [(DrawNode.reduce i,1,DrawNode.pack,i+1)]
  let enables : List DrawWire :=
    if p.async then
      [(DrawNode.enable,1,DrawNode.biplex,d+3),(DrawNode.biplex,d+3,DrawNode.direct,d+3),
       (DrawNode.localEn,1,DrawNode.core,5),(DrawNode.core,5,DrawNode.bcu,4),(DrawNode.bcu,4,DrawNode.localValid,1)] ++
      if p.unscramble then [(DrawNode.direct,d+3,DrawNode.final,d+2),(DrawNode.final,d+2,DrawNode.valid,1)]
      else [(DrawNode.direct,d+3,DrawNode.valid,1)]
    else []
  arithmetic ++
    (if p.unscramble then [(DrawNode.direct,1,DrawNode.final,1),(DrawNode.final,1,DrawNode.syncOut,1)] else [(DrawNode.direct,1,DrawNode.syncOut,1)]) ++
    samples ++ flags ++ enables

theorem generated_graph_complete (p : Parameters) :
    generatedNodes p = requiredNodes p ∧ generatedWires p = requiredWires p := by
  exact ⟨rfl, rfl⟩

theorem grouped_source_coordinates (p : Parameters) (s k : Nat)
    (hs : s < streams p) (hk : k < halfLanes p) (wide : halfLanes p ≠ 1) :
    s * halfLanes p + k < busLanes p ∧
    (DrawNode.expand,s*halfLanes p+k+1,DrawNode.reduce s,k+1) ∈ generatedWires p ∧
    (DrawNode.reduce s,1,DrawNode.pack,s+1) ∈ generatedWires p := by
  have hb : s * halfLanes p + k < (s+1) * halfLanes p := by rw [Nat.succ_mul]; omega
  refine ⟨Nat.lt_of_lt_of_le hb (Nat.mul_le_mul_right _ hs), ?_, ?_⟩
  · apply List.mem_append_left
    apply List.mem_append_right
    unfold generatedFlags
    rw [if_neg wide]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨s, List.mem_range.mpr hs, List.mem_append_left _ (List.mem_map.mpr
      ⟨k, List.mem_range.mpr hk, rfl⟩)⟩
  · apply List.mem_append_left
    apply List.mem_append_right
    unfold generatedFlags
    rw [if_neg wide]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨s, List.mem_range.mpr hs, List.mem_append_right _ (by simp)⟩

theorem public_driver (p : Parameters) (i : Nat) (hi : i < dataPorts p) :
    ((if p.unscramble then DrawNode.final else .direct),i+2,DrawNode.output i,1) ∈
      generatedWires p := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  cases mode : p.unscramble <;> simp [generatedData, mode]

/-- This key models the resolved arguments. Decimal conversion and hashing
are external operations. Both raw lists participate before normalization. -/
def selectorKey (p : Parameters) : FftDirectFamily.SelectorKey :=
  ⟨3, 2, p.multSpec, p.shiftSchedule⟩

def cacheMatch (p : Parameters) (old : FftDirectFamily.SelectorKey)
    (hashMatch otherFieldsMatch : Bool) : Bool :=
  hashMatch && otherFieldsMatch && decide (old = selectorKey p)

theorem cache_match_exact (p : Parameters) (old : FftDirectFamily.SelectorKey)
    (hashMatch otherFieldsMatch : Bool) :
    cacheMatch p old hashMatch otherFieldsMatch = true ↔
      (hashMatch = true ∧ otherFieldsMatch = true) ∧
      old.snapshotVersion = 3 ∧ old.drawVersion = 2 ∧
      old.multipliers = p.multSpec ∧ old.shifts = p.shiftSchedule := by
  cases old
  simp [cacheMatch, selectorKey]

theorem selectors_force_redraw (p : Parameters) (ready : FreshReady p)
    (old : FftDirectFamily.SelectorKey) (hashMatch otherFieldsMatch : Bool)
    (changed : old.snapshotVersion ≠ 3 ∨ old.drawVersion ≠ 2 ∨
      old.multipliers ≠ p.multSpec ∨ old.shifts ≠ p.shiftSchedule) :
    callback { activeContext p with
      cacheHit := cacheMatch p old hashMatch otherFieldsMatch } p = .redraw (.planned (requestedPlan p)) := by
  have miss : cacheMatch p old hashMatch otherFieldsMatch ≠ true := by
    intro hit
    obtain ⟨_, hs, hd, hm, hh⟩ := (cache_match_exact p old hashMatch otherFieldsMatch).mp hit
    simp [hs, hd, hm, hh] at changed
  have hf : p.fftSize ≠ 0 := (lt_trans ready.1 ready.2.1).ne'
  simp [callback, activeContext, hf, miss, fresh_plan_of_ready p ready]

/-- Separate local states allow a cache hit at one child while another
redraws. In particular, a retained biplex keeps both of its descendants. -/
inductive ChildRequest
  | biplex (request : Parameters)
  | core (request : Blocks.BiplexCoreFamily.Parameters)
  | complex (request : BiplexCplxUnscrambler.RawParameters)
  | direct (request : FftDirectFamily.Parameters)
  | final (request : FftUnscrambler.Parameters)

def childRequests (p : Parameters) : List ChildRequest :=
  [.biplex p, .core (coreParameters p), .complex (bcuParameters p), .direct (directParameters p)] ++
    if p.unscramble then [.final (unscramblerParameters p)] else []

def editContext (parentHit : Bool) (wrapper localState : ButterflyDirectFamily.EditorState)
    (child : ChildRequest) : ButterflyDirectFamily.EditorState :=
  let w := { wrapper with parentHit := parentHit }
  match child with
  | .biplex _ => w
  | .core _ | .complex _ =>
    { localState with
      parentHit := ButterflyDirectFamily.retained w
      childPresent := w.childPresent && (w.libraryMatch || w.forceReuse) && localState.childPresent }
  | .direct _ | .final _ => { localState with parentHit := parentHit }

def editChildren (p : Parameters) (parentHit : Bool) (wrapper : ButterflyDirectFamily.EditorState)
    (state : ChildRequest → ButterflyDirectFamily.EditorState)
    (previous : ChildRequest → ChildRequest) : List ChildRequest :=
  (childRequests p).map fun c =>
    ButterflyDirectFamily.applyChildEdit (editContext parentHit wrapper (state c) c) (previous c) c c

theorem independent_child_edits (p : Parameters) (parentHit : Bool)
    (wrapper : ButterflyDirectFamily.EditorState) (state : ChildRequest → ButterflyDirectFamily.EditorState)
    (previous : ChildRequest → ChildRequest) :
    editChildren p parentHit wrapper state previous =
      (childRequests p).map fun c =>
        if ButterflyDirectFamily.retained (editContext parentHit wrapper (state c) c)
        then previous c else c := by
  unfold editChildren
  apply List.map_congr_left
  intro c _
  rw [ButterflyDirectFamily.cache_paths]
  simp

theorem parent_hit_preserves_children (p : Parameters) (wrapper : ButterflyDirectFamily.EditorState)
    (state : ChildRequest → ButterflyDirectFamily.EditorState)
    (previous : ChildRequest → ChildRequest) :
    editChildren p true wrapper state previous = (childRequests p).map previous := by
  rw [independent_child_edits]
  apply List.map_congr_left
  intro c _
  cases c <;> rfl

/-- For a replaced wrapper a stored local hit belongs to the old subtree.
Only the requested descendants of the new drawing can be installed. -/
theorem fresh_wrapper_resets_children (p : Parameters)
    (w state : ButterflyDirectFamily.EditorState)
    (fresh : !w.childPresent || (!w.libraryMatch && !w.forceReuse))
    (old : ChildRequest) :
    let core := ChildRequest.core (coreParameters p)
    let complex := ChildRequest.complex (bcuParameters p)
    ButterflyDirectFamily.applyChildEdit (editContext false w state core) old core core = core ∧
      ButterflyDirectFamily.applyChildEdit (editContext false w state complex) old complex complex = complex := by
  rcases w with ⟨a,b,c,d,e⟩
  cases b <;> cases c <;> cases d <;> cases fresh <;> exact ⟨rfl, rfl⟩

/-- Rebinding starts with a recovered old zero-based linear index and stride.
Name lookup, temporary handles and the host rename transaction are external. -/
theorem retained_payload_coordinate (p : Parameters) (oldLanes s i : Nat)
    (hi : i < oldLanes) :
    FftDirectFamily.rebindPort (directParameters p) "in" oldLanes (s * oldLanes + i) =
      (if s < streams p ∧ i < lanes p then
        some (s * lanes p + i, dataPortName p "in" s i) else none) ∧
    FftDirectFamily.rebindPort (directParameters p) "out" oldLanes (s * oldLanes + i) =
      (if s < streams p ∧ i < lanes p then
        some (s * lanes p + i, dataPortName p "out" s i) else none) :=
  ⟨FftDirectFamily.retained_port_identity _ _ _ _ _ hi,
   FftDirectFamily.retained_port_identity _ _ _ _ _ hi⟩

theorem source_stream_flag (p : Parameters) (raw : PackedWord)
    (s : Nat) (bound : s < streams p) :
    let j := streams p - 1 - s
    ∃ result, streamOverflow p (some raw) = some result ∧
      (result.bits / 2 ^ j % 2 = 1 ↔
        ∃ k < halfLanes p, raw.bits / 2 ^ (j * halfLanes p + k) % 2 = 1) :=
  stream_flag_membership p raw _ (by omega)

theorem common_bcu_latency (n : Network) :
    BiplexCplxUnscrambler.Storage.validDelay (bcuConfig n) (Blocks.bcuBramMap (bcuConfig n)) false =
      BiplexCplxUnscrambler.Storage.validDelay (bcuConfig n) (Blocks.bcuBramMap (bcuConfig n)) true :=
  BiplexCplxUnscrambler.Storage.latency_alignment _ _

theorem core_initial_width (n : Network) :
    Blocks.BiplexCoreFamily.stageWidth n.core.source 0 =
      Blocks.BiplexCoreFamily.inputWidth n.core.source :=
  n.core.first_width

theorem core_memory_contract (n : Network) (stage : Blocks.BiplexCoreFamily.StageConfig)
    (member : stage ∈ n.core.stages) :
    ∃ i, i < n.core.source.fftSize.toNat ∧
      Blocks.BiplexCoreFamily.ReadyAt n.core.source i stage ∧
      (Blocks.FftStageNFamily.effectiveBram stage.source = true ↔
        1 ≤ n.core.source.bramLatency ∧
        Blocks.BiplexCoreFamily.stageGap n.core.source i > n.core.source.delaysBitLimit ∧
        n.core.source.bramLatency < (2 ^ (Blocks.BiplexCoreFamily.stageGap n.core.source i).toNat : Nat)) ∧
      (Blocks.FftStageNFamily.effectiveBram stage.source = true →
        0 < Blocks.FftStageNFamily.stageGap stage.source ∧
        (∃ width, Blocks.FftStageNFamily.selectedLayout stage.source = some width) ∧
        (Blocks.FftStageNFamily.delayDepth stage.source ≤ 131072 →
          Blocks.FftStageNFamily.dataPathWidth stage.source ≤ 7344)) := by
  obtain ⟨i, hi, ready⟩ := n.core.stage_source stage member
  exact ⟨i, hi, ready, Blocks.BiplexCoreFamily.ready_stage_bram _ _ _ ready,
    Blocks.BiplexCoreFamily.resolved_ram_layout stage⟩

theorem final_barrel_names (i j k l : Nat) :
    Blocks.SquareTransposer.muxName i j = Blocks.SquareTransposer.muxName k l ↔ i = k ∧ j = l :=
  FftUnscrambler.inherited_barrel_names_collision_free i j k l

theorem final_payload_names (p : Parameters) (stem : String) (hs : '_' ∉ stem.toList)
    (a b : Fin (streams p)) (i j : Fin (lanes p))
    (same : FftUnscrambler.payloadName (streams p) (lanes p) stem a i =
      FftUnscrambler.payloadName (streams p) (lanes p) stem b j) :
    a.val = b.val ∧ i.val = j.val :=
  FftUnscrambler.payloadName_injective _ _ stem hs _ _ _ _ a.isLt i.isLt b.isLt j.isLt same

def nestedPort (p : Parameters) (output : Bool) (s i : Nat) : String :=
  dataPortName p "pol" s i ++ (if output then "_out" else "_in")

theorem nested_port_injective (p : Parameters) (out : Bool) (s t : Fin (streams p))
    (i j : Fin (lanes p)) (same : nestedPort p out s i = nestedPort p out t j) :
    s.val = t.val ∧ i.val = j.val := by
  unfold nestedPort at same
  have eq := (String.append_left_inj _).mp same
  exact FftDirectFamily.port_label_injective (directParameters p) "pol" s t i j eq


theorem final_nonempty_map (n : Network) (cfg : FftUnscrambler.CircuitConfig)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters n.source))
      (unscramblerParameters n.source) n.finalSyncEnable = .ok cfg) :
    2 * n.source.nInputs ≤ n.source.fftSize ∧
      0 < (FftUnscrambler.sourceMap (unscramblerParameters n.source)).length := by
  have hv : FftUnscrambler.ParentValid (unscramblerParameters n.source) :=
    (FftUnscrambler.resolveCircuit_source _ _ _ _ ready).1
  exact ⟨hv.2.2.2.1, FftUnscrambler.parent_valid_ensures_nonempty_map _ hv⟩

theorem final_reorder_latency_guard (p : Parameters)
    (valid : FftUnscrambler.ParentValid (unscramblerParameters p))
    (mapOK : ReorderFamily.latencyOK
      (FftUnscrambler.reorderParameters (unscramblerParameters p)).mapLatency = true)
    (outside : p.bramLatency < 0 ∨ (2147483647 : Int) < p.bramLatency) :
    ReorderFamily.planRaw (FftUnscrambler.reorderParameters (unscramblerParameters p)) =
      .sourceError .badBramLatency := by
  have hm := FftUnscrambler.parent_valid_ensures_nonempty_map _ valid
  have present : (FftUnscrambler.reorderParameters (unscramblerParameters p)).map.isEmpty = false := by
    change (FftUnscrambler.sourceMap (unscramblerParameters p)).isEmpty = false
    cases h : FftUnscrambler.sourceMap (unscramblerParameters p) with
    | nil => rw [h] at hm; exact False.elim (Nat.not_lt_zero _ hm)
    | cons => rfl
  have bad : ReorderFamily.latencyOK
      (FftUnscrambler.reorderParameters (unscramblerParameters p)).bramLatency = false := by
    change ReorderFamily.latencyOK p.bramLatency = false
    change (decide (0 ≤ p.bramLatency) && decide (p.bramLatency ≤ (2147483647 : Int))) = false
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [ReorderFamily.planRaw, present, mapOK, bad, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_false, ite_true]

theorem core_cap_guard (p : Parameters) (hs : 0 < biplexLanes p) (hg : 2 ≤ gap p)
    (grow : p.bitgrowth = true) (small : p.maxBits < p.inputBitWidth) :
    Blocks.BiplexCoreFamily.resolve (coreParameters p) =
      .sourceFailure 0 .maxBitsBelowInput := by
  apply Blocks.BiplexCoreFamily.fixed_cap_rejected _ _ hg rfl grow small
  change ¬ ((biplexLanes p : Int) = 0 ∨ gap p = 0)
  omega

/- Each generated direct cell carries the independently established repaired
child contracts at its actual source parameters. -/
open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily

theorem direct_generated_dsp48_adders (n : Casper.FftFamily.Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount n.direct.source) (hgroup : group < 2 ^ stage) :
    let c := n.direct.child stage group
    c.source = FftDirectFamily.stageParameters n.direct.source stage group ∧
    ∀ (h : c.source.dsp48Adders = true),
    c.plus.implementation = "DSP48 core" ∧ c.minus.implementation = "DSP48 core" ∧
    c.plus.latency = 2 ∧ c.minus.latency = 2 :=
  FftDirectFamily.cell_generated_dsp48_adders n.direct stage group hstage hgroup

theorem direct_resolved_error_and_round_even (n : Casper.FftFamily.Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount n.direct.source) (hgroup : group < 2 ^ stage) :
    let c := n.direct.child stage group
    c.source = FftDirectFamily.stageParameters n.direct.source stage group ∧
    ∀ (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) (l : BusConvertFamily.LaneConfig) (hl : l ∈ cv.lanes),
    (c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error" → l.overflow = .error) ∧
    (c.source.quantization = "Round  (unbiased: Even Values)" → l.quantization = .roundEven) :=
  FftDirectFamily.cell_resolved_error_and_round_even n.direct stage group hstage hgroup

theorem direct_resolved_rounding_flag (n : Casper.FftFamily.Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount n.direct.source) (hgroup : group < 2 ^ stage) :
    let c := n.direct.child stage group
    c.source = FftDirectFamily.stageParameters n.direct.source stage group ∧
    ∀ (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) (input : ButterflyDirectFamily.PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : cv.lanes = pre ++ l :: post),
    (ButterflyDirectFamily.numericConvert cv input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (ComplexConvert.signedDecode l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut) :=
  FftDirectFamily.cell_resolved_rounding_flag n.direct stage group hstage hgroup

theorem direct_delegated_converter_popups (n : Casper.FftFamily.Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount n.direct.source) (hgroup : group < 2 ^ stage) :
    let c := n.direct.child stage group
    c.source = FftDirectFamily.stageParameters n.direct.source stage group ∧
    ∀ (v : BusConvertFamily.Configuration)
    (hv : c.converter = some v),
    v.of = true ∧ ∀ lane ∈ v.lanes,
      let q := BusConvertFamily.convertOfSentQuantizationLabel lane.quantization
      let o := BusConvertFamily.convertOfSentOverflowLabel lane.overflow
      q ∈ BusConvertFamily.convertOfQuantizationOptions ∧
      o ∈ BusConvertFamily.convertOfOverflowOptions ∧
      BusConvertFamily.convertOfNormalizedQuantization q =
        BusConvertFamily.parentQuantizationLabel lane.quantization ∧
      BusConvertFamily.convertOfNormalizedOverflow o =
        BusConvertFamily.vendorConvertOverflowLabel
          (BusConvertFamily.parentOverflowLabel lane.overflow) :=
  FftDirectFamily.cell_delegated_converter_popups n.direct stage group hstage hgroup

theorem direct_delegated_general_error (n : Casper.FftFamily.Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount n.direct.source) (hgroup : group < 2 ^ stage) :
    let c := n.direct.child stage group
    c.source = FftDirectFamily.stageParameters n.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g)
    (he : c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error"),
    g.overflowCode = 2 ∧
    (c.source.floating = true → g.multiplier.parameters.overflow = .scalar 2) ∧
    (c.source.floating = false →
      ∃ v, g.converter = some v ∧
        (converterParameters g.source g.rounding 2).resolve = .ok (.circuit v)) :=
  FftDirectFamily.cell_delegated_general_error n.direct stage group hstage hgroup

theorem direct_delegated_phase (n : Casper.FftFamily.Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount n.direct.source) (hgroup : group < 2 ^ stage) :
    let c := n.direct.child stage group
    c.source = FftDirectFamily.stageParameters n.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (bits : Nat) (multiple : Int) (pipe : Nat),
    let p := g.coefficient.source
    let phase := ((CoeffGenFamily.coefficientAt (CoeffGenFamily.reversedCoeffs p) 0 : Int) : Rat) /
      CoeffGenFamily.powTwo c.source.fftSize
    let a := CoeffGenFamily.analyze p
    let plan := CoeffGenFamily.storagePlan p a bits multiple
    let raw := CoeffGenFamily.cosinRaw p bits multiple plan
    a.phaseFraction = phase ∧
      (CoeffGenFamily.oscillatorParameters p a bits multiple pipe).phaseInitial = phase ∧
      plan.residualPhase = phase - (CoeffGenFamily.floorRat (phase * 4) : Rat) / 4 ∧
      raw.phaseNumerator = plan.residualPhase.num ∧
      raw.phaseDenominator = plan.residualPhase.den ∧
      CoeffGenFamily.phaseFormatSpecifier = "%.17g" :=
  FftDirectFamily.cell_delegated_phase n.direct stage group hstage hgroup

theorem direct_delegated_shared_memory (n : Casper.FftFamily.Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount n.direct.source) (hgroup : group < 2 ^ stage) :
    let c := n.direct.child stage group
    c.source = FftDirectFamily.stageParameters n.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (l : CoeffGenFamily.LookupConfig)
    (hl : g.coefficient = .lookup l) (plan : CoeffGenFamily.StoragePlan)
    (raw : Blocks.CosinFamily.RawConfig) (child : Blocks.CosinFamily.Config)
    (hr : Blocks.CosinFamily.resolveRaw raw = .active child)
    (hmode : l.mode = .cosin plan raw child hr),
    (∃ mb, l.multipleBits = some mb ∧ plan = CoeffGenFamily.storagePlan
      (coefficientParameters (generalParameters c.source) g.rounding) l.analysis l.tableBits mb ∧
      raw = CoeffGenFamily.cosinRaw l.source l.tableBits mb plan) ∧
    plan.sharedNBrams = plan.sharedVolume / 18432 ∧
    (l.tableBits ≤ 6 → plan.decimatedNBrams = plan.sharedNBrams) :=
  FftDirectFamily.cell_delegated_shared_memory n.direct stage group hstage hgroup

theorem direct_delegated_wide_rom (n : Casper.FftFamily.Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount n.direct.source) (hgroup : group < 2 ^ stage) :
    let c := n.direct.child stage group
    c.source = FftDirectFamily.stageParameters n.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g),
    g.coefficient.source = coefficientParameters (generalParameters c.source) g.rounding ∧
    (∀ o, g.coefficient = .oscillator o → ∀ samples address,
      FeedbackOsc.physicalTable o.child samples address =
        FeedbackOsc.quantizedPair o.childParameters.nBits.toNat
          (samples (FeedbackOsc.burstIndex o.child address)) ∧
        FeedbackOsc.CodeFits o.childParameters.nBits.toNat
          (FeedbackOsc.physicalTable o.child samples address)) ∧
    (∀ l, g.coefficient = .lookup l →
      ∀ plan raw child (hr : Blocks.CosinFamily.resolveRaw raw = .active child),
      l.mode = .cosin plan raw child hr →
      ∀ (coeffs : Blocks.CosinFamily.Coefficients) (k : Fin (Blocks.CosinFamily.lookupDepth child)),
        child.tableBits ≠ 0 → Blocks.CosinFamily.paired child = true → child.format = .fixed →
        (Blocks.CosinFamily.generate child (Blocks.CosinFamily.constructedImages child coeffs)).rom[k.val]? =
          some (Blocks.CosinFamily.quantizeFixed child.width child.binaryPoint
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child false k.val))) *
            2^child.width + Blocks.CosinFamily.quantizeFixed child.width child.binaryPoint
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child true k.val))))) :=
  FftDirectFamily.cell_delegated_wide_rom n.direct stage group hstage hgroup

theorem direct_delegated_oscillator_feasible (n : Casper.FftFamily.Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount n.direct.source) (hgroup : group < 2 ^ stage) :
    let c := n.direct.child stage group
    c.source = FftDirectFamily.stageParameters n.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (o : CoeffGenFamily.OscConfig)
    (ho : g.coefficient = .oscillator o),
    let p := coefficientParameters (generalParameters c.source) g.rounding
    let bits := Nat.log2 c.source.coeffs.length
    let a := CoeffGenFamily.analyze p
    (∃ timing, CoeffGenFamily.checkOscillatorFeasibility p bits = .feasible timing ∧
      o.pipelineDelayBits = timing.wclBits ∧
      o.childParameters = CoeffGenFamily.oscillatorParameters p a bits
        (a.multipleBits.getD 0) timing.wclBits) ∧
    FeedbackOsc.resolveConfig o.childParameters = .ready o.child ∧
    0 < o.childParameters.phaseStepsBits -
      ((o.child.timing.wclBits : Int) + FeedbackOsc.clampedReferences o.childParameters) :=
  FftDirectFamily.cell_delegated_oscillator_feasible n.direct stage group hstage hgroup

theorem direct_delegated_quarter_turn (n : Casper.FftFamily.Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount n.direct.source) (hgroup : group < 2 ^ stage) :
    let c := n.direct.child stage group
    c.source = FftDirectFamily.stageParameters n.direct.source stage group ∧
    ∀ (q : QuarterTurnConfig)
    (hq : c.twiddle = .quarterTurn q),
    let w := outputComponentWidth c.source
    c.source.floating = true ∧ c.source.coeffs = [1] ∧
    (rotationSplit q.source).widths =
      .row ((List.replicate c.source.nInputs.toNat [1, w - 1, w]).flatten) ∧
    ((c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error") → q.overflowCode = 2) ∧
    TwiddleGeneralFamily.PubliclyDriven (.quarterTurn q) :=
  FftDirectFamily.cell_delegated_quarter_turn n.direct stage group hstage hgroup

theorem core_resolved_rounding_flag (n : Casper.FftFamily.Network)
    (stage : Blocks.BiplexCoreFamily.StageConfig) (member : stage ∈ n.core.stages)
    (cv : BusConvertFamily.Configuration)
    (hc : stage.butterfly.converter = some cv) (input : ButterflyDirectFamily.PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : cv.lanes = pre ++ l :: post) :
    ∃ i, i < n.core.source.fftSize.toNat ∧
      Blocks.BiplexCoreFamily.ReadyAt n.core.source i stage ∧
    ((numericConvert cv input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (ComplexConvert.signedDecode l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut)) := by
  obtain ⟨i, hi, ready⟩ := n.core.stage_source stage member
  exact ⟨i, hi, ready, Blocks.BiplexCoreFamily.stage_resolved_rounding_flag stage cv hc input pre l post layout⟩

theorem core_generated_dsp48_adders (n : Casper.FftFamily.Network)
    (stage : Blocks.BiplexCoreFamily.StageConfig) (member : stage ∈ n.core.stages)
    (h : stage.butterfly.source.dsp48Adders = true) :
    ∃ i, i < n.core.source.fftSize.toNat ∧
      Blocks.BiplexCoreFamily.ReadyAt n.core.source i stage ∧
    (stage.butterfly.plus.implementation = "DSP48 core" ∧ stage.butterfly.minus.implementation = "DSP48 core" ∧
    stage.butterfly.plus.latency = 2 ∧ stage.butterfly.minus.latency = 2) := by
  obtain ⟨i, hi, ready⟩ := n.core.stage_source stage member
  exact ⟨i, hi, ready, Blocks.BiplexCoreFamily.stage_generated_dsp48_adders stage h⟩

theorem core_resolved_error_and_round_even (n : Casper.FftFamily.Network)
    (stage : Blocks.BiplexCoreFamily.StageConfig) (member : stage ∈ n.core.stages)
    (cv : BusConvertFamily.Configuration)
    (hc : stage.butterfly.converter = some cv) (l : BusConvertFamily.LaneConfig) (hl : l ∈ cv.lanes) :
    ∃ i, i < n.core.source.fftSize.toNat ∧
      Blocks.BiplexCoreFamily.ReadyAt n.core.source i stage ∧
    ((stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error" → l.overflow = .error) ∧
    (stage.butterfly.source.quantization = "Round  (unbiased: Even Values)" → l.quantization = .roundEven)) := by
  obtain ⟨i, hi, ready⟩ := n.core.stage_source stage member
  exact ⟨i, hi, ready, Blocks.BiplexCoreFamily.stage_resolved_error_and_round_even stage cv hc l hl⟩

theorem core_delegated_converter_popups (n : Casper.FftFamily.Network)
    (stage : Blocks.BiplexCoreFamily.StageConfig) (member : stage ∈ n.core.stages)
    (v : BusConvertFamily.Configuration)
    (hv : stage.butterfly.converter = some v) :
    ∃ i, i < n.core.source.fftSize.toNat ∧
      Blocks.BiplexCoreFamily.ReadyAt n.core.source i stage ∧
    (v.of = true ∧ ∀ lane ∈ v.lanes,
      let q := BusConvertFamily.convertOfSentQuantizationLabel lane.quantization
      let o := BusConvertFamily.convertOfSentOverflowLabel lane.overflow
      q ∈ BusConvertFamily.convertOfQuantizationOptions ∧
      o ∈ BusConvertFamily.convertOfOverflowOptions ∧
      BusConvertFamily.convertOfNormalizedQuantization q =
        BusConvertFamily.parentQuantizationLabel lane.quantization ∧
      BusConvertFamily.convertOfNormalizedOverflow o =
        BusConvertFamily.vendorConvertOverflowLabel
          (BusConvertFamily.parentOverflowLabel lane.overflow)) := by
  obtain ⟨i, hi, ready⟩ := n.core.stage_source stage member
  exact ⟨i, hi, ready, Blocks.BiplexCoreFamily.stage_delegated_converter_popups stage v hv⟩

theorem core_delegated_general_error (n : Casper.FftFamily.Network)
    (stage : Blocks.BiplexCoreFamily.StageConfig) (member : stage ∈ n.core.stages)
    (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g)
    (he : stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error") :
    ∃ i, i < n.core.source.fftSize.toNat ∧
      Blocks.BiplexCoreFamily.ReadyAt n.core.source i stage ∧
    (g.overflowCode = 2 ∧
    (stage.butterfly.source.floating = true → g.multiplier.parameters.overflow = .scalar 2) ∧
    (stage.butterfly.source.floating = false →
      ∃ v, g.converter = some v ∧
        (converterParameters g.source g.rounding 2).resolve = .ok (.circuit v))) := by
  obtain ⟨i, hi, ready⟩ := n.core.stage_source stage member
  exact ⟨i, hi, ready, Blocks.BiplexCoreFamily.stage_delegated_general_error stage g hg he⟩

theorem core_delegated_shared_memory (n : Casper.FftFamily.Network)
    (stage : Blocks.BiplexCoreFamily.StageConfig) (member : stage ∈ n.core.stages)
    (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (l : CoeffGenFamily.LookupConfig)
    (hl : g.coefficient = .lookup l) (plan : CoeffGenFamily.StoragePlan)
    (raw : Blocks.CosinFamily.RawConfig) (child : Blocks.CosinFamily.Config)
    (hr : Blocks.CosinFamily.resolveRaw raw = .active child)
    (hmode : l.mode = .cosin plan raw child hr) :
    ∃ i, i < n.core.source.fftSize.toNat ∧
      Blocks.BiplexCoreFamily.ReadyAt n.core.source i stage ∧
    ((∃ mb, l.multipleBits = some mb ∧ plan = CoeffGenFamily.storagePlan
      (coefficientParameters (generalParameters stage.butterfly.source) g.rounding) l.analysis l.tableBits mb ∧
      raw = CoeffGenFamily.cosinRaw l.source l.tableBits mb plan) ∧
    plan.sharedNBrams = plan.sharedVolume / 18432 ∧
    (l.tableBits ≤ 6 → plan.decimatedNBrams = plan.sharedNBrams)) := by
  obtain ⟨i, hi, ready⟩ := n.core.stage_source stage member
  exact ⟨i, hi, ready, Blocks.BiplexCoreFamily.stage_delegated_shared_memory stage g hg l hl plan raw child hr hmode⟩

theorem core_delegated_wide_rom (n : Casper.FftFamily.Network)
    (stage : Blocks.BiplexCoreFamily.StageConfig) (member : stage ∈ n.core.stages)
    (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) :
    ∃ i, i < n.core.source.fftSize.toNat ∧
      Blocks.BiplexCoreFamily.ReadyAt n.core.source i stage ∧
    (g.coefficient.source = coefficientParameters (generalParameters stage.butterfly.source) g.rounding ∧
    (∀ o, g.coefficient = .oscillator o → ∀ samples address,
      FeedbackOsc.physicalTable o.child samples address =
        FeedbackOsc.quantizedPair o.childParameters.nBits.toNat
          (samples (FeedbackOsc.burstIndex o.child address)) ∧
        FeedbackOsc.CodeFits o.childParameters.nBits.toNat
          (FeedbackOsc.physicalTable o.child samples address)) ∧
    (∀ l, g.coefficient = .lookup l →
      ∀ plan raw child (hr : Blocks.CosinFamily.resolveRaw raw = .active child),
      l.mode = .cosin plan raw child hr →
      ∀ (coeffs : Blocks.CosinFamily.Coefficients) (k : Fin (Blocks.CosinFamily.lookupDepth child)),
        child.tableBits ≠ 0 → Blocks.CosinFamily.paired child = true → child.format = .fixed →
        (Blocks.CosinFamily.generate child (Blocks.CosinFamily.constructedImages child coeffs)).rom[k.val]? =
          some (Blocks.CosinFamily.quantizeFixed child.width child.binaryPoint
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child false k.val))) *
            2^child.width + Blocks.CosinFamily.quantizeFixed child.width child.binaryPoint
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child true k.val)))))) := by
  obtain ⟨i, hi, ready⟩ := n.core.stage_source stage member
  exact ⟨i, hi, ready, Blocks.BiplexCoreFamily.stage_delegated_wide_rom stage g hg⟩

theorem core_delegated_quarter_turn (n : Casper.FftFamily.Network)
    (stage : Blocks.BiplexCoreFamily.StageConfig) (member : stage ∈ n.core.stages)
    (q : QuarterTurnConfig)
    (hq : stage.butterfly.twiddle = .quarterTurn q) :
    ∃ i, i < n.core.source.fftSize.toNat ∧
      Blocks.BiplexCoreFamily.ReadyAt n.core.source i stage ∧
    (let w := outputComponentWidth stage.butterfly.source
    stage.butterfly.source.floating = true ∧ stage.butterfly.source.coeffs = [1] ∧
    (rotationSplit q.source).widths =
      .row ((List.replicate stage.butterfly.source.nInputs.toNat [1, w - 1, w]).flatten) ∧
    ((stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error") → q.overflowCode = 2) ∧
    TwiddleGeneralFamily.PubliclyDriven (.quarterTurn q)) := by
  obtain ⟨i, hi, ready⟩ := n.core.stage_source stage member
  exact ⟨i, hi, ready, Blocks.BiplexCoreFamily.stage_delegated_quarter_turn stage q hq⟩

end Casper.FftFamily

namespace Casper.FftFamily
namespace Simulink
open Casper.Simulink

variable (n : Network) (env : Environment n)

def inputs : Ports :=
  join (bus (Grid (streams n.source) (lanes n.source)) (packed (inputWordWidth n.source)))
    (join (single (unsignedTy n.source.fftSize.toNat))
      (bus (PLift (n.source.async = true)) flagTy))

def outputs : Ports :=
  let w := FftDirectFamily.finalWordWidth n.direct.source
  join (bus (Grid (streams n.source) (lanes n.source)) (packed w))
    (join (single (packed (streams n.source)))
      (bus (PLift (n.source.async = true)) flagTy))

def encode (x : Casper.Simulink.Stream (inputs n)) (t : Nat) : Input :=
  { data := gridAt (m := streams n.source) (n := lanes n.source)
      (w := inputWordWidth n.source) ⟨fun j => (x t).data (.inl j), (x t).sync⟩
    sync := (x t).sync
    shift := ((x t).data (.inr (.inl ()))).toNat
    enable := if h : n.source.async then (x t).data (.inr (.inr ⟨h⟩)) != 0 else true }

def decode (y : Output) : PortFrame (outputs n) :=
  let bits := fun z : Option ButterflyDirectFamily.PackedWord => (z.map (·.bits)).getD 0
  ⟨fun i => BitVec.ofNat _ (Sum.elim
    (fun j : Grid (streams n.source) (lanes n.source) => bits (y.data j.1 j.2))
    (Sum.elim (fun _ => bits y.overflow) (fun _ => (y.valid.join.getD false).toNat)) i),
    y.sync.getD false⟩

def block : SimulinkBlock (inputs n) (outputs n) :=
  ⟨fun x => decode n ∘ execute n env (encode n x)⟩

theorem spec (x : Casper.Simulink.Stream (inputs n)) :
    ∃ y, FamilyContract n env (encode n x) y ∧ (block n env).run x = decode n ∘ y :=
  ⟨_, full_contract n env (encode n x), rfl⟩

end Simulink
end Casper.FftFamily
