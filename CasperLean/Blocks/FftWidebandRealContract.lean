import CasperLean.Core.Ports
import CasperLean.Blocks.FftDirectFamilyOrdering
import CasperLean.Blocks.FftDirectFamilyContract
import CasperLean.Blocks.BiRealUnscr4xEncoding
import CasperLean.Blocks.FftWidebandRealModel
import CasperLean.Blocks.FftWidebandRealStructure
import CasperLean.Blocks.BiRealUnscr4xProgress
import CasperLean.Blocks.BiplexCoreFamilyWitnesses

/-!
Independent composition relation. Executable child transitions, clockPipe,
expandedRealWord, execution and execute do not occur in FamilyContract. Child
arithmetic, memory, control and ordering contracts are conclusions. Wiring is
stated at its actual source clocks, including the unaligned overflow OR.
-/
namespace Casper.FftWidebandReal

/- Inspect the graph from the receiving pins. The equations give the entire
normalized inventory and edge lists, retaining multiplicity, independent of
the constructor helpers and their index arithmetic. -/
private def driver (dst : String) (pin : Nat) (src : String) (port : Nat) : Wire :=
  ⟨⟨src, port⟩, ⟨dst, pin⟩⟩

def requiredNodes (p : Parameters) : List String :=
  let k := lanesPerStream p
  let m := outputsPerStream p
  let streams := List.range (streamCount p)
  ["sync", "shift", "sync_out", "of", "in_del_sync_4x", "in_del_shift_4x",
   "fft_biplex_real_4x", "del_sync_4x", "fft_direct", "slice", "of_or"] ++
  (if effectiveUnscramble p then ["fft_direct_sync_delay", "fft_unscrambler"] else []) ++
  (if p.async then ["en", "dvalid", "in_del_en_4x", "out_del_en_4x"] ++
    (if effectiveUnscramble p then ["fft_direct_dvalid_delay"] else []) else []) ++
  (if k = 4 then [] else ["biplex_of_expand", "biplex_of_pack"] ++
    streams.flatMap (fun s => if ((s + 1) * k + 3) / 4 - s * k / 4 = 1 then []
                               else ["biplex_of_stream" ++ toString s])) ++
  streams.flatMap (fun s =>
    (List.range k).flatMap (fun n =>
      let i := toString (s * k + n)
      [FftDirectFamily.portLabel (directParameters p) "in" s n, "in_del_4x_pol" ++ i, "del_4x_pol" ++ i]) ++
    (List.range m).flatMap (fun n =>
      [FftDirectFamily.portLabel (outputPortParameters p) "out" s n, "t" ++ toString (s * m + n)] ++
      (if effectiveUnscramble p then ["del_direct" ++ toString (s * k + n + 1)] else [])))

theorem all_parent_nodes (p : Parameters) : generatedNodes p = requiredNodes p := rfl

def requiredPrivateNodes (p : Parameters) : List String :=
  let pair := fun i : Nat => "ri_to_c" ++ toString i
  let lane := fun i : Nat => "pol" ++ toString i
  ["sync", "shift", "sync_out", "of", "even_bussify", "odd_bussify", "biplex_core",
   "bi_real_unscr_4x", "pol0_debus", "pol1_debus", "pol2_debus", "pol3_debus"] ++
  (if p.async then ["en", "dvalid"] else []) ++
  (List.range (groupCount p)).flatMap (fun g => [pair (2 * g), pair (2 * g + 1)]) ++
  (List.range (inputLaneCount p)).flatMap (fun n => [lane n ++ "_in", lane n ++ "_out"])

theorem all_private_nodes (p : Parameters) : privateChildNodes p = requiredPrivateNodes p := rfl

def requiredParentWires (p : Parameters) : List Wire :=
  let streams := List.range (streamCount p)
  let k := lanesPerStream p
  let m := outputsPerStream p
  let a := inputLaneCount p + 3
  let b := outputLaneCount p + 2
  let f := "fft_biplex_real_4x"
  let d := "fft_direct"
  let u := "fft_unscrambler"
  let ordered := effectiveUnscramble p
  let sync := [driver "in_del_sync_4x" 1 "sync" 1, driver f 1 "in_del_sync_4x" 1,
    driver "del_sync_4x" 1 f 1, driver d 1 "del_sync_4x" 1] ++
    (if ordered then [driver "fft_direct_sync_delay" 1 d 1, driver u 1 "fft_direct_sync_delay" 1,
      driver "sync_out" 1 u 1] else [driver "sync_out" 1 d 1])
  let shift := [driver "in_del_shift_4x" 1 "shift" 1, driver f 2 "in_del_shift_4x" 1,
    driver "slice" 1 "in_del_shift_4x" 1, driver d 2 "slice" 1]
  let flags := (if k = 4 then [driver "of_or" 2 f (inputLaneCount p + 2)] else
    [driver "biplex_of_expand" 1 f (inputLaneCount p + 2)] ++
    streams.flatMap (fun s =>
      let first := s * k / 4
      let count := ((s + 1) * k + 3) / 4 - first
      let dst := "biplex_of_stream" ++ toString s
      if count = 1 then [driver "biplex_of_pack" (s + 1) "biplex_of_expand" (first + 1)]
      else (List.range count).map (fun j => driver dst (j + 1) "biplex_of_expand" (first + j + 1)) ++
        [driver "biplex_of_pack" (s + 1) dst 1]) ++
    [driver "of_or" 2 "biplex_of_pack" 1]) ++
    [driver "of_or" 1 d (inputLaneCount p + 2), driver "of" 1 "of_or" 1]
  let enable := if p.async then
    [driver "in_del_en_4x" 1 "en" 1, driver f a "in_del_en_4x" 1,
      driver "out_del_en_4x" 1 f a, driver d a "out_del_en_4x" 1] ++
    (if ordered then [driver "fft_direct_dvalid_delay" 1 d a, driver u b "fft_direct_dvalid_delay" 1,
       driver "dvalid" 1 u b] else [driver "dvalid" 1 d a]) else []
  sync ++ shift ++ flags ++ enable ++
    streams.flatMap (fun s => (List.range k).flatMap (fun n =>
      let i := s * k + n
      let x := "in_del_4x_pol" ++ toString i
      let y := "del_4x_pol" ++ toString i
      [driver x 1 (FftDirectFamily.portLabel (directParameters p) "in" s n) 1,
       driver f (i + 3) x 1, driver y 1 f (i + 2), driver d (i + 3) y 1])) ++
    streams.flatMap (fun s => (List.range m).flatMap (fun n =>
      let i := s * k + n
      let y := "del_direct" ++ toString (i + 1)
      let out := FftDirectFamily.portLabel (outputPortParameters p) "out" s n
      let j := s * m + n + 2
      if ordered then [driver y 1 d (i + 2), driver u j y 1, driver out 1 u j]
      else [driver out 1 d (i + 2)])) ++
    streams.flatMap (fun s => (List.range m).map (fun n =>
      driver ("t" ++ toString (s * m + n)) 1 d (s * k + n + m + 2)))

theorem all_parent_wires (p : Parameters) : generatedWires p = requiredParentWires p := rfl

def requiredPrivateWires (p : Parameters) : List Wire :=
  let b := "biplex_core"
  let u := "bi_real_unscr_4x"
  let pin := fun i : Nat => "pol" ++ toString i ++ "_in"
  let split := fun i : Nat => "pol" ++ toString i ++ "_debus"
  [driver b 1 "sync" 1, driver b 2 "shift" 1, driver b 3 "even_bussify" 1, driver b 4 "odd_bussify" 1,
   driver u 1 b 1, driver u 2 b 2, driver u 3 b 3, driver "of" 1 b 4, driver "sync_out" 1 u 1] ++
  (List.range 4).map (fun i => driver (split i) 1 u (i + 2)) ++
  (if p.async then [driver b 5 "en" 1, driver u 4 b 5, driver "dvalid" 1 u 6] else []) ++
  (List.range (groupCount p)).flatMap (fun g =>
    let x := "ri_to_c" ++ toString (2 * g)
    let y := "ri_to_c" ++ toString (2 * g + 1)
    [driver x 1 (pin (4 * g)) 1, driver x 2 (pin (4 * g + 1)) 1, driver "even_bussify" (g + 1) x 1,
     driver y 1 (pin (4 * g + 2)) 1, driver y 2 (pin (4 * g + 3)) 1, driver "odd_bussify" (g + 1) y 1]) ++
  (List.range (inputLaneCount p)).map (fun i => driver ("pol" ++ toString i ++ "_out") 1
    (split (i % 4)) (i / 4 + 1))

theorem all_private_wires (p : Parameters) : privateChildWires p = requiredPrivateWires p := rfl

def inputHistory (p : Parameters) (input : Nat → Input) (time lane : Nat) : Nat :=
  clockHistory (inputCycles p) 0
    (fun t => (input t).data (lane / lanesPerStream p) (lane % lanesPerStream p)) time

def PairContract (p : Parameters) (input : Nat → Input)
    (time group : Nat) (odd : Bool) (word : HW.TV) : Prop :=
  let base := 4 * group + if odd then 2 else 0
  Blocks.RiToCWord (boundedRealWord p (inputHistory p input time base))
    (boundedRealWord p (inputHistory p input time (base + 1))) word

structure CoreWiringContract (p : Parameters) (input : Nat → Input)
    (pairValues : Nat → Nat → Bool → HW.TV) (connected : Nat → Blocks.BiplexCoreFamily.Input) : Prop where
  pairs : ∀ time group odd, PairContract p input time group odd (pairValues time group odd)
  evenBus : ∀ time, ∃ word, Blocks.BusCreateWord
    ((List.range (groupCount p)).map fun group => pairValues time group false) word ∧
    (connected time).pol1 = word.bits
  oddBus : ∀ time, ∃ word, Blocks.BusCreateWord
    ((List.range (groupCount p)).map fun group => pairValues time group true) word ∧
    (connected time).pol2 = word.bits
  sync : ∀ time, (connected time).sync =
    clockHistory (inputCycles p) false (fun t => (input t).sync) time
  shift : ∀ time, (connected time).shift =
    clockHistory (inputCycles p) 0 (fun t => (input t).shift) time
  enable : ∀ time, (connected time).enable = if p.async then
    clockHistory (inputCycles p) false (fun t => (input t).enable) time else true

structure RealWiringContract (network : Network) (env : Environment network)
    (core : Blocks.BiplexCoreFamily.Trace) (connected : BiRealUnscr4x.Inputs) : Prop where
  even : ∀ time, connected.even time =
    ((core.values time).plus.map (·.bits)).getD (env.coreDataCompletion time false)
  odd : ∀ time, connected.odd time =
    ((core.values time).minus.map (·.bits)).getD (env.coreDataCompletion time true)
  sync : ∀ time, connected.sync time =
    (core.values time).sync.getD (env.coreControlCompletion time false)
  enable : ∀ time, connected.en time = if network.source.async then
    ((core.values time).valid.getD none).getD (env.coreControlCompletion time true) else true

def ExpansionContract (network : Network) (real : BiRealUnscr4x.Wires)
    (expanded : Nat → Nat → Option HW.TV) : Prop :=
  ∀ time lane, lane / 4 < groupCount network.source →
    expanded time lane = Blocks.busExpandFieldSample
      (Blocks.busExpandMixedLane (realOutputDivisions network.source) (lane / 4))
      (Blocks.busExpandMixedOffset (realOutputDivisions network.source) (lane / 4))
      (realOutputBus network real time (lane % 4))

structure DirectWiringContract (network : Network) (env : Environment network)
    (input : Nat → Input) (real : BiRealUnscr4x.Wires)
    (expanded : Nat → Nat → Option HW.TV) (connected : Nat → FftDirectFamily.Input) : Prop where
  data : ∀ time stream lane, (connected time).data stream lane =
    clockHistory (interstageCycles network.source) 0
      (fun t => ((expanded t (stream * lanesPerStream network.source + lane)).map (·.bits)).getD
        (env.realDataCompletion t (stream * lanesPerStream network.source + lane))) time
  sync : ∀ time, (connected time).sync =
    clockHistory (interstageCycles network.source) false (fun t => (real.outputs t).sync) time
  shift : ∀ time, (connected time).shift =
    clockHistory (inputCycles network.source) 0 (fun t => (input t).shift) time /
      2 ^ (biplexStages network.source).toNat % 2 ^ logLanes network.source
  enable : ∀ time, (connected time).enable = if network.source.async then
    clockHistory (interstageCycles network.source) false
      (fun t => (real.outputs t).valid.getD false) time else true

structure UnscramblerWiringContract (network : Network) (env : Environment network)
    (direct : Nat → FftDirectFamily.Output) (connected : FftUnscrambler.Input) : Prop where
  data : ∀ time stream lane, connected.data time stream lane =
    clockHistory (interstageCycles network.source) 0
      (fun t => ((direct t).data stream lane).map (·.bits) |>.getD
        (env.directDataCompletion t stream lane)) time
  sync : ∀ time, connected.sync time =
    clockHistory (interstageCycles network.source) false
      (fun t => (direct t).sync.getD (env.directControlCompletion t false)) time
  enable : ∀ time, connected.enable time = if network.source.async then
    clockHistory (interstageCycles network.source) false (fun t =>
      ((direct t).valid.getD none).getD (env.directControlCompletion t true)) time else true

/-- A stream uses a group exactly when their half-open intervals of
real lanes overlap. This statement uses absolute lane coordinates. -/
def contributes (p : Parameters) (s group : Nat) : Prop :=
  s * lanesPerStream p < 4 * (group + 1) ∧ 4 * group < (s + 1) * lanesPerStream p

theorem stream_flag_exact (p : Parameters) (s bits : Nat) :
    streamFlag p bits s = true ↔
      ∃ group, contributes p s group ∧ bits.testBit (groupCount p - 1 - group) = true := by
  simp only [streamFlag, List.any_eq_true, List.mem_range, groupSpan, groupFlag,
    firstGroup, endGroup, contributes]
  constructor
  · rintro ⟨k, h, bit⟩
    exact ⟨s * lanesPerStream p / 4 + k, by omega, bit⟩
  · rintro ⟨g, h, bit⟩
    refine ⟨g - s * lanesPerStream p / 4, by omega, ?_⟩
    rw [Nat.add_sub_of_le (by omega : s * lanesPerStream p / 4 ≤ g)]
    exact bit

theorem contributing_group_in_bounds (p : Parameters) (ready : ReadyForChildren p)
    (s g : Nat) (hs : s < streamCount p) (h : contributes p s g) : g < groupCount p := by
  have endBound : (s + 1) * lanesPerStream p ≤ streamCount p * lanesPerStream p := Nat.mul_le_mul_right _ hs
  have packed := input_lane_group_count p ready
  unfold inputLaneCount at packed
  unfold contributes at h
  omega

def flagSpecification (p : Parameters) (bits s : Nat) : Bool :=
  (List.range (endGroup p s)).any fun g =>
    decide (firstGroup p s ≤ g) && bits.testBit (groupCount p - 1 - g)

theorem stream_flag_specification (p : Parameters) (bits s : Nat) :
    streamFlag p bits s = flagSpecification p bits s := by
  apply Bool.eq_iff_iff.mpr
  rw [stream_flag_exact]
  simp [flagSpecification, firstGroup, endGroup, contributes]
  apply exists_congr
  intro g
  constructor
  · rintro ⟨⟨low, high⟩, bit⟩
    exact ⟨by omega, decide_eq_true (by omega), bit⟩
  · rintro ⟨high, low, bit⟩
    have hlow := of_decide_eq_true low
    exact ⟨⟨by omega, by omega⟩, bit⟩

def regroupSpecification (p : Parameters) (bits : Nat) : Nat :=
  if lanesPerStream p = 4 then bits
  else Casper.concat ((List.range (streamCount p)).map fun s => ((flagSpecification p bits s).toNat, 1))

theorem regroup_contract (p : Parameters) (bits : Nat) :
    regroup p bits = regroupSpecification p bits := by
  simp only [regroup, regroupSpecification, stream_flag_specification]

def overflowSpecification (env : Environment network)
    (core : Blocks.BiplexCoreFamily.Trace) (direct : Nat → FftDirectFamily.Output)
    (time : Nat) : Option PackedWord :=
  if time = 0 then some ⟨env.overflowWidth, 0⟩ else
    match (direct (time - 1)).overflow, (core.values (time - 1)).overflow with
    | some a, some b => some ⟨env.overflowWidth, (a.bits ||| regroupSpecification network.source b.bits) % 2 ^ env.overflowWidth⟩
    | _, _ => none

structure BypassOutputContract (p : Parameters)
    (direct : Nat → FftDirectFamily.Output) (output : Nat → Output) : Prop where
  data : ∀ time, (output time).data =
    (List.range (streamCount p)).flatMap fun stream =>
      (List.range (outputsPerStream p)).map fun lane => (direct time).data stream lane
  sync : ∀ time, (output time).sync = (direct time).sync
  valid : ∀ time, (output time).valid = if p.async then (direct time).valid else none

structure ReorderedOutputContract (child : Nat → FftUnscrambler.Output)
    (output : Nat → Output) : Prop where
  data : ∀ time, (output time).data = (child time).data.map fun word => some ⟨word.width, word.bits⟩
  sync : ∀ time, (output time).sync = some (child time).sync
  valid : ∀ time, (output time).valid = (child time).valid.map some

/-- The child packs streams MSB-first at the physical direct output stride
when its resolved slot width agrees with the width entering the registers. -/
theorem final_packed_input_correspondence (network : Network) (fits : FinalOutputFits network)
    (enabled : effectiveUnscramble network.source = true) (child : OutputUnscrambler network.source)
    (connected : FftUnscrambler.Input) (time lane : Nat) :
    FftUnscrambler.packedInput child.config connected time lane =
      FftUnscrambler.packMSB (directOutputWidth network.direct.source)
        ((List.range (streamCount network.source)).map (fun stream => connected.data time stream lane)) := by
  have config := (FftUnscrambler.resolveCircuit_source _ _ _ _ child.ready).2.2.2
  rw [FftUnscrambler.packedInput, fits enabled, config] <;> rfl

def OutputContract (network : Network) (env : Environment network)
    (core : Blocks.BiplexCoreFamily.Trace) (direct : Nat → FftDirectFamily.Output)
    (output : Nat → Output) : Prop :=
  (∀ time, (output time).overflow = overflowSpecification env core direct time) ∧
  match network.outputStage with
  | .bypass _ => BypassOutputContract network.source direct output
  | .reordered _ child =>
    ∃ (connected : FftUnscrambler.Input)
      (transposer : Nat → Blocks.SquareTransposer.CircuitOutput Nat child.config.logLanes)
      (reorder : ReorderFamily.WireTrace) (values : Nat → FftUnscrambler.Output),
      UnscramblerWiringContract network env direct connected ∧
      FftUnscrambler.TraceContract child.config connected env.outputInitial transposer reorder values ∧
      ReorderedOutputContract values output ∧
      (FinalOutputFits network → ∀ time lane,
        FftUnscrambler.packedInput child.config connected time lane =
          FftUnscrambler.packMSB (directOutputWidth network.direct.source)
            ((List.range (streamCount network.source)).map (fun stream => connected.data time stream lane)))

/-- An independent relation on every public output, with intermediate witnesses
constrained by the accepted child contracts and literal source wiring. -/
def FamilyContract (network : Network) (env : Environment network) (input : Nat → Input)
    (output : Nat → Output) : Prop :=
  ∃ (pairs : Nat → Nat → Bool → HW.TV)
    (coreConnected : Nat → Blocks.BiplexCoreFamily.Input)
    (core : Blocks.BiplexCoreFamily.Trace) (realConnected : BiRealUnscr4x.Inputs)
    (real : BiRealUnscr4x.Wires) (expanded : Nat → Nat → Option HW.TV)
    (directConnected : Nat → FftDirectFamily.Input) (direct : Nat → FftDirectFamily.Output),
    CoreWiringContract network.source input pairs coreConnected ∧
    Blocks.BiplexCoreFamily.FamilyContract network.core env.core coreConnected core ∧
    RealWiringContract network env core realConnected ∧
    BiRealUnscr4x.SourceContract network.real realConnected real ∧
    ExpansionContract network real expanded ∧
    DirectWiringContract network env input real expanded directConnected ∧
    FftDirectFamily.FamilyContract network.direct env.direct directConnected direct ∧
    OutputContract network env core direct output

theorem bounded_real_word_admissible (p : Parameters) (positive : 0 < effectiveInputWidth p)
    (bits : Nat) : Blocks.RiToCInput (boundedRealWord p bits) := by
  constructor
  · change 0 < (effectiveInputWidth p).toNat
    omega
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem real_pair_contract (p : Parameters) (positive : 0 < effectiveInputWidth p)
    (re im : Nat) :
    Blocks.RiToCWord (boundedRealWord p re) (boundedRealWord p im) (realPair p re im) :=
  Blocks.riToC_word_pack _ _ (bounded_real_word_admissible p positive re)
    (bounded_real_word_admissible p positive im)

theorem pair_history_contract (p : Parameters) (positive : 0 < effectiveInputWidth p)
    (input : Nat → Input) (time group : Nat) (odd : Bool) :
    PairContract p input time group odd (pairAt p input time group odd) := by
  simpa only [PairContract, pairAt, delayedInput, clockPipe_history, inputHistory,
    flattenInput] using real_pair_contract p positive
      (delayedInput p input time (4 * group + if odd then 2 else 0))
      (delayedInput p input time ((4 * group + if odd then 2 else 0) + 1))

theorem pair_word_admissible (p : Parameters) (positive : 0 < effectiveInputWidth p)
    (input : Nat → Input) (time group : Nat) (odd : Bool) :
    0 < (pairAt p input time group odd).ty.w ∧
      (pairAt p input time group odd).bits < 2 ^ (pairAt p input time group odd).ty.w := by
  have h := real_pair_contract p positive
    (delayedInput p input time (4 * group + if odd then 2 else 0))
    (delayedInput p input time ((4 * group + if odd then 2 else 0) + 1))
  constructor
  · change 0 < (effectiveInputWidth p).toNat + (effectiveInputWidth p).toNat
    omega
  · exact h.2.1

theorem packed_pairs_contract (p : Parameters) (positive : 0 < effectiveInputWidth p)
    (input : Nat → Input) (time : Nat) (odd : Bool) :
    ∃ word, Blocks.BusCreateWord
      ((List.range (groupCount p)).map fun group => pairAt p input time group odd) word ∧
      packedPairs p input time odd = word.bits := by
  let words := (List.range (groupCount p)).map fun group => pairAt p input time group odd
  have good : Blocks.BusCreateInputs words := by
    intro word member
    obtain ⟨group, _, same⟩ := List.mem_map.mp member
    subst word
    exact pair_word_admissible p positive input time group odd
  refine ⟨_, Blocks.busCreate_word_pack words good, ?_⟩
  simp only [packedPairs, words, List.map_map, Function.comp_def]

theorem core_wiring_contract (network : Network) (input : Nat → Input) :
    CoreWiringContract network.source input (pairAt network.source input)
      (coreInput network.source input) := by
  have positive := ready_input_width_positive network.source network.sourceReady
  constructor
  · exact pair_history_contract _ positive input
  · intro time
    exact packed_pairs_contract _ positive input time false
  · intro time
    exact packed_pairs_contract _ positive input time true
  · intro time
    exact clockPipe_history _ _ _ _
  · intro time
    exact clockPipe_history _ _ _ _
  · intro time
    simp only [coreInput, clockPipe_history]

theorem real_wiring_contract (network : Network) (env : Environment network)
    (core : Blocks.BiplexCoreFamily.Trace) :
    RealWiringContract network env core (realInput network env core) := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem real_division_valid (network : Network) :
    (realOutputDivision network.source).Valid := by
  have positive := ready_biplex_width_positive network.source network.sourceReady
  refine ⟨?_, ?_, ?_⟩
  · change 0 < (2 * biplexWidth network.source).toNat
    omega
  · change (0 : Int) ≤ ((2 * biplexWidth network.source).toNat : Int)
    omega
  · intro impossible
    cases impossible

theorem expanded_lane_contract (network : Network) (real : BiRealUnscr4x.Wires) :
    ExpansionContract network real (expandedRealWord network real) := by
  intro time lane bound
  apply Blocks.busExpand_cycle_independent
  · simpa [realOutputDivisions] using bound
  · intro division member
    have same : division = realOutputDivision network.source := (List.mem_replicate.mp member).2
    rw [same]
    exact real_division_valid network

theorem direct_wiring_contract (network : Network) (env : Environment network)
    (input : Nat → Input) (real : BiRealUnscr4x.Wires) :
    DirectWiringContract network env input real (expandedRealWord network real)
      (directInput network env input real) := by
  constructor
  · intro time stream lane
    exact clockPipe_history _ _ _ _
  · intro time
    exact clockPipe_history _ _ _ _
  · intro time
    simp only [directInput, delayedShift, clockPipe_history]
  · intro time
    simp only [directInput, clockPipe_history]

theorem unscrambler_wiring_contract (network : Network) (env : Environment network)
    (direct : Nat → FftDirectFamily.Output) :
    UnscramblerWiringContract network env direct (outputUnscramblerInput network env direct) := by
  constructor
  · intro time stream lane
    exact clockPipe_history _ _ _ _
  · intro time
    exact clockPipe_history _ _ _ _
  · intro time
    simp only [outputUnscramblerInput]
    split <;> simp only [clockPipe_history]

theorem overflow_history (network : Network) (env : Environment network)
    (core : Blocks.BiplexCoreFamily.Trace) (direct : Nat → FftDirectFamily.Output)
    (time : Nat) : overflowTrace env core direct time = overflowSpecification env core direct time := by
  cases time with
  | zero => rfl
  | succ time =>
    simp only [overflowTrace, clockPipe, overflowSpecification, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel]
    cases (direct time).overflow <;> cases (core.values time).overflow <;>
      simp [overflowWord, regroup_contract]

theorem observation_contract (network : Network) (env : Environment network)
    (core : Blocks.BiplexCoreFamily.Trace) (direct : Nat → FftDirectFamily.Output) :
    OutputContract network env core direct (observe network env core direct) := by
  constructor
  · intro time
    cases stage : network.outputStage <;>
      simp only [observe, stage, bypassObservation, reorderedObservation]
    · exact overflow_history network env core direct time
    · exact overflow_history network env core direct time
  · cases stage : network.outputStage with
    | bypass disabled =>
      simp only [observe, stage]
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    | reordered enabled child =>
      simp only [observe, stage]
      refine ⟨outputUnscramblerInput network env direct, _, _, _,
        unscrambler_wiring_contract network env direct,
        FftUnscrambler.circuit_refines_source child.config _ env.outputInitial, ?_,
        fun fits => final_packed_input_correspondence network fits enabled child _⟩
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Complete source-shaped circuit refinement, for every resolved network,
every coefficient/policy environment and arbitrary unbounded data/control
histories. No child-contract or output-service hypothesis is assumed. -/
theorem family_contract (network : Network) (env : Environment network) (input : Nat → Input) :
    FamilyContract network env input (execute network env input) := by
  refine ⟨pairAt network.source input, coreInput network.source input,
    coreTrace network env input, realInput network env (coreTrace network env input),
    realTrace network env input, expandedRealWord network (realTrace network env input),
    directInput network env input (realTrace network env input), directTrace network env input,
    core_wiring_contract network input, ?_, real_wiring_contract _ _ _, ?_,
    expanded_lane_contract _ _, direct_wiring_contract _ _ _ _, ?_, ?_⟩
  · exact Blocks.BiplexCoreFamily.family_contract network.core env.core _
  · exact BiRealUnscr4x.complete_contract network.real _
  · exact FftDirectFamily.family_contract network.direct env.direct _
  · exact observation_contract network env _ _

theorem child_source_parameters (network : Network) :
    network.core.source = coreParameters network.source ∧
    network.real.raw = realParameters network.source ∧
    network.direct.source = directParameters network.source :=
  ⟨network.coreSource, network.realSource, network.directSource⟩

theorem direct_schedule_resolved (network : Network) :
    FftDirectFamily.resolveSource (FftDirectFamily.activeContext network.direct.source)
      network.direct.source = .stages .ready := by
  exact FftDirectFamily.network_source_resolution network.direct

theorem diagnosed_direct_is_resolved (network : Network) (constant : Bool) :
    (diagnoseChildren network.source constant).direct = .stages .ready := by
  change FftDirectFamily.resolveSource
    (FftDirectFamily.activeContext (directParameters network.source))
    (directParameters network.source) = .stages .ready
  rw [← network.directSource]
  exact FftDirectFamily.network_source_resolution network.direct

theorem diagnosed_output_is_resolved (p : Parameters) (child : OutputUnscrambler p)
    (enabled : effectiveUnscramble p = true) :
    (diagnoseChildren p child.synchronousEnable).output = some (.ok child.config) := by
  simp only [diagnoseChildren, enabled, ite_true, child.ready]

theorem diagnosed_bypass_has_no_output_child (p : Parameters) (constant : Bool)
    (disabled : effectiveUnscramble p = false) :
    (diagnoseChildren p constant).output = none := by
  simp only [diagnoseChildren, disabled, Bool.false_eq_true, ite_false]

theorem run_length (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : (run network env input length).length = length :=
  finiteTrace_length _ _

theorem run_prefix (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : run network env input (length + 1) =
      run network env input length ++ [execute network env input length] := rfl

theorem public_overflow_not_retimed (network : Network) (env : Environment network)
    (input : Nat → Input) (time : Nat) :
    (execute network env input (time + 1)).overflow =
      overflowWord env (directTrace network env input time).overflow
        ((coreTrace network env input).values time).overflow := by
  cases stage : network.outputStage <;>
    simp only [execute, execution, observe, stage, bypassObservation,
      reorderedObservation, overflowTrace, clockPipe]

theorem public_overflow_lane_count (network : Network) (env : Environment network)
    (input : Nat → Input) (t : Nat) (w : PackedWord)
    (h : (execute network env input t).overflow = some w) : w.width = streamCount network.source := by
  cases t with
  | zero =>
      cases stage : network.outputStage <;>
        simp only [execute, execution, observe, stage, bypassObservation, reorderedObservation,
          overflowTrace, clockPipe, Option.some.injEq] at h <;> subst w <;> rfl
  | succ time =>
      rw [public_overflow_not_retimed] at h
      cases hd : (directTrace network env input time).overflow <;>
        cases hc : ((coreTrace network env input).values time).overflow <;>
          simp [hd, hc, overflowWord] at h
      subst w
      rfl

theorem input_pipeline_delivery (p : Parameters) (input : Nat → Input) (event lane : Nat) :
    delayedInput p input (event + inputCycles p) lane = flattenInput p input event lane :=
  clockPipe_delivery _ _ _ _

theorem direct_pipeline_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (real : BiRealUnscr4x.Wires) (event stream lane : Nat) :
    (directInput network env input real (event + interstageCycles network.source)).data stream lane =
      expandRealLane network env real event (stream * lanesPerStream network.source + lane) :=
  clockPipe_delivery _ _ _ _

theorem known_core_word_ignores_completion (network : Network) (env : Environment network)
    (core : Blocks.BiplexCoreFamily.Trace) (time : Nat) (word : PackedWord)
    (present : (core.values time).plus = some word) :
    (realInput network env core).even time = word.bits := by
  simp [realInput, completeCoreWord, present]

theorem known_expanded_word_ignores_completion (network : Network) (env : Environment network)
    (real : BiRealUnscr4x.Wires) (time lane : Nat) (word : HW.TV)
    (present : expandedRealWord network real time lane = some word) :
    expandRealLane network env real time lane = word.bits := by
  simp [expandRealLane, present]

/-- The output reorder's resolved source discharges dimensions, modes and its
input-service progress contract, not merely its executable transition. -/
theorem output_unscrambler_resolved_contract (p : Parameters) (child : OutputUnscrambler p)
    (input : FftUnscrambler.Input) (initial : Nat → ReorderFamily.LaneData) :
    child.config.reorder.raw = FftUnscrambler.reorderParameters (unscramblerParameters p) ∧
    FftUnscrambler.ConfigCompatible child.config ∧
    FftUnscrambler.UsefulModeContract child.config ∧
    FftUnscrambler.TraceContract child.config input initial
      (FftUnscrambler.transposerAt child.config input)
      (ReorderFamily.executionWires child.config.reorder
        (FftUnscrambler.reorderInput child.config input) initial)
      (FftUnscrambler.runAt child.config input initial) :=
  FftUnscrambler.resolved_family_complete _ _ _ _ _ _ child.ready


/-! ## Original coordinates and actual public ports -/

structure ScalarEvent where
  clock : Nat
  stream : Nat
  lane : Nat
  deriving DecidableEq

structure PairEvent where
  real : ScalarEvent
  imag : ScalarEvent
  deriving DecidableEq

def scalarEvent (p : Parameters) (clock flat : Nat) : ScalarEvent :=
  ⟨clock, flat / lanesPerStream p, flat % lanesPerStream p⟩

/-- A core input identity names the two original real-valued parent ports.
The initial register prefix has no original event, regardless of payload. -/
def coreInputIdentity (p : Parameters) (time group : Nat) (second : Bool) : Option PairEvent :=
  (pipeOrigin (inputCycles p) time).map fun event =>
    let base := 4 * group + if second then 2 else 0
    ⟨scalarEvent p event base, scalarEvent p event (base + 1)⟩

theorem core_input_identity_delivery (p : Parameters) (event group : Nat) (second : Bool) :
    coreInputIdentity p (event + inputCycles p) group second =
      some ⟨scalarEvent p event (4 * group + if second then 2 else 0),
        scalarEvent p event ((4 * group + if second then 2 else 0) + 1)⟩ := by
  simp [coreInputIdentity, pipe_origin_delivery]

theorem core_input_identity_payload (p : Parameters) (input : Nat → Input)
    (time group : Nat) (second : Bool) (event : PairEvent)
    (identified : coreInputIdentity p time group second = some event) :
    pairAt p input time group second = realPair p
      ((input event.real.clock).data event.real.stream event.real.lane)
      ((input event.imag.clock).data event.imag.stream event.imag.lane) := by
  obtain ⟨clock, origin, source⟩ := Option.map_eq_some_iff.mp identified
  have timing := pipe_origin_unique (inputCycles p) time clock origin
  subst event
  subst time
  simp [pairAt, delayedInput, clockPipe_delivery, scalarEvent, flattenInput]

private theorem packed_pair_widths (p : Parameters) (input : Nat → Input)
    (time : Nat) (second : Bool) :
    (((List.range (groupCount p)).map fun group => pairAt p input time group second).map
      (fun word => word.ty.w)) =
      List.replicate (groupCount p) (2 * (effectiveInputWidth p).toNat) := by
  simp [List.map_map, Function.comp_def, pairAt, realPair, boundedRealWord, Nat.two_mul]

/-- Reading an actually generated MSB-first group from the real core input
bus returns the precise adjacent-real pair at that group, for both buses.
This uses the accepted bus_create field contract, not payload equality to
guess a port or an independently invented input bus. -/
theorem core_input_packed_group (p : Parameters) (ready : ReadyForChildren p)
    (input : Nat → Input) (time group : Nat) (second : Bool)
    (bound : group < groupCount p) :
    Casper.field (List.replicate (groupCount p) (2 * (effectiveInputWidth p).toNat))
      (if second then (coreInput p input time).pol2 else (coreInput p input time).pol1) group =
      (pairAt p input time group second).bits := by
  obtain ⟨word, contract, bits⟩ := packed_pairs_contract p
    (ready_input_width_positive p ready) input time second
  have generated : group < ((List.range (groupCount p)).map fun index =>
      pairAt p input time index second).length := by
    simpa only [List.length_map, List.length_range] using bound
  have fieldCorrect := contract.2.2.1 group generated
  rw [packed_pair_widths] at fieldCorrect
  have actual : (if second then (coreInput p input time).pol2 else
      (coreInput p input time).pol1) = packedPairs p input time second := by
    cases second <;> rfl
  rw [actual, bits]
  simpa only [List.getElem_map, List.getElem_range] using fieldCorrect

/-- Each valid four-real group uses four real ports of the public drawing.
In particular the p=1/two-stream layout can cross a stream boundary without
introducing an imaginary out-of-range lane. -/
theorem core_group_input_port_bounds (p : Parameters) (ready : ReadyForChildren p)
    (group : Nat) (second : Bool) (bound : group < groupCount p) :
    (4 * group + if second then 2 else 0) < inputLaneCount p ∧
    ((4 * group + if second then 2 else 0) + 1) < inputLaneCount p := by
  have count := input_lane_group_count p ready
  cases second <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega

private theorem scalar_event_public_port (p : Parameters) (clock flat : Nat)
    (bound : flat < inputLaneCount p) :
    (scalarEvent p clock flat).stream < streamCount p ∧
      (scalarEvent p clock flat).lane < lanesPerStream p := by
  have positive : 0 < lanesPerStream p := Nat.two_pow_pos _
  constructor
  · change flat / lanesPerStream p < streamCount p
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    exact bound
  · exact Nat.mod_lt flat positive

/-- Every recorded original scalar event belongs to a generated parent port.
This range property is independent of the bit patterns of either input. -/
theorem core_input_identity_port_bounds (p : Parameters) (ready : ReadyForChildren p)
    (time group : Nat) (second : Bool) (bound : group < groupCount p)
    (event : PairEvent)
    (identified : coreInputIdentity p time group second = some event) :
    event.real.stream < streamCount p ∧ event.real.lane < lanesPerStream p ∧
      event.imag.stream < streamCount p ∧ event.imag.lane < lanesPerStream p := by
  obtain ⟨clock, origin, identity⟩ := Option.map_eq_some_iff.mp identified
  subst event
  have flatBounds := core_group_input_port_bounds p ready group second bound
  have realBounds := scalar_event_public_port p clock
    (4 * group + if second then 2 else 0) flatBounds.1
  have imagBounds := scalar_event_public_port p clock
    ((4 * group + if second then 2 else 0) + 1) flatBounds.2
  exact ⟨realBounds.1, realBounds.2, imagBounds.1, imagBounds.2⟩

/-- The actual field of the actual core input bus is the exact original
parent pair identified by the clock lineage, with all scalar port bounds.
Thus numeric packing and the ghost event identity are linked explicitly. -/
theorem core_input_packed_original (p : Parameters) (ready : ReadyForChildren p)
    (input : Nat → Input) (time group : Nat) (second : Bool)
    (bound : group < groupCount p) (event : PairEvent)
    (identified : coreInputIdentity p time group second = some event) :
    Casper.field (List.replicate (groupCount p) (2 * (effectiveInputWidth p).toNat))
      (if second then (coreInput p input time).pol2 else (coreInput p input time).pol1) group =
      (realPair p ((input event.real.clock).data event.real.stream event.real.lane)
        ((input event.imag.clock).data event.imag.stream event.imag.lane)).bits ∧
    event.real.stream < streamCount p ∧ event.real.lane < lanesPerStream p ∧
      event.imag.stream < streamCount p ∧ event.imag.lane < lanesPerStream p := by
  refine ⟨?_, core_input_identity_port_bounds p ready time group second bound event identified⟩
  rw [core_input_packed_group p ready input time group second bound,
    core_input_identity_payload p input time group second event identified]


theorem retained_data_shape (p : Parameters) (direct : FftDirectFamily.Output) :
    (retainedData p direct).length = outputLaneCount p := by
  simpa only [retainedData, outputLaneCount, List.length_range] using
    FftUnscrambler.stream_rows_length (List.range (outputsPerStream p))
      (fun stream lane => direct.data stream lane) (streamCount p)

theorem retained_data_index (p : Parameters) (direct : FftDirectFamily.Output)
    (stream lane : Nat) (hs : stream < streamCount p) (hl : lane < outputsPerStream p) :
    (retainedData p direct)[stream * outputsPerStream p + lane]? =
      some (direct.data stream lane) := by
  simpa only [retainedData, List.length_range, List.getElem?_range, hl, ite_true,
    Option.map_some] using FftUnscrambler.stream_rows_get (List.range (outputsPerStream p))
      (fun stream lane => direct.data stream lane) (streamCount p) stream lane hs
      (by simpa only [List.length_range] using hl)

theorem bypass_public_data_index (network : Network) (env : Environment network)
    (input : Nat → Input) (disabled : effectiveUnscramble network.source = false)
    (stage : network.outputStage = .bypass disabled) (time stream lane : Nat)
    (hs : stream < streamCount network.source) (hl : lane < outputsPerStream network.source) :
    (execute network env input time).data[stream * outputsPerStream network.source + lane]? =
      some ((directTrace network env input time).data stream lane) := by
  simpa only [execute, execution, observe, stage, bypassObservation] using
    retained_data_index network.source (directTrace network env input time) stream lane hs hl

/-- Resolved dimensions of the optional last child are consequences of the
source resolver, including its stream-major output geometry. -/
theorem output_child_dimensions (p : Parameters) (child : OutputUnscrambler p) :
    child.config.streams = streamCount p ∧
    child.config.logLanes = (p.nInputs - 1).toNat ∧ child.config.async = p.async := by
  have h := (FftUnscrambler.resolveCircuit_source _ _ _ _ child.ready).2.2.2
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Numerical delivery and identity through the actual direct tree -/

theorem wrapper_core_numeric_delivery (network : Network) (env : Environment network)
    (input : Nat → Input)
    (total : Blocks.BiplexCoreFamily.EndpointAdmissible network.core.stages) (event : Nat) :
    let latency := Blocks.BiplexCoreFamily.finalArithmeticLatency
      (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
    ((coreTrace network env input).values (event + latency)).plus.isSome = true ∧
      ((coreTrace network env input).values (event + latency)).minus.isSome = true :=
  Blocks.BiplexCoreFamily.public_numeric_progress network.core env.core total
    (coreInput network.source input) event

/-- With a present bus, the accepted field is exactly the direct slice when its
last requested bit fits. Both the payload and the unsigned result type agree. -/
theorem direct_field_sample_eq (d : FftDirectFamily.Parameters) (stream : Nat) (bus : PackedWord) :
    directFieldSample d stream (some bus) =
      if stream * directOutputWidth d + directOutputWidth d ≤ bus.width then
        (FftDirectFamily.sliceWire (directOutputWidth d) stream (some bus)).map directBusValue
      else none := rfl

theorem direct_output_slice_at_zero (d : FftDirectFamily.Parameters) (bits : Nat)
    (fits : DirectOutputFits d) :
    directFieldSample d 0 (some ⟨butterflyComplexWidth d, bits⟩) =
      (FftDirectFamily.sliceWire (directOutputWidth d) 0
        (some ⟨butterflyComplexWidth d, bits⟩)).map directBusValue := by
  rw [direct_field_sample_eq, ite_eq_left (show 0 * directOutputWidth d + directOutputWidth d ≤
    butterflyComplexWidth d by simpa only [DirectOutputFits, Nat.zero_mul, Nat.zero_add] using fits)]

/-- On a packed branch the offset counts all preceding requested fields.
Every overrun is absent for all bit patterns. -/
theorem direct_field_overrun (d : FftDirectFamily.Parameters) (stream : Nat)
    (bus : PackedWord) (short : bus.width < stream * directOutputWidth d + directOutputWidth d) :
    directFieldSample d stream (some bus) = none := by
  rw [direct_field_sample_eq, ite_eq_right (Nat.not_le_of_gt short)]

theorem direct_output_slice_oversized (d : FftDirectFamily.Parameters) (bits : Nat)
    (oversized : butterflyComplexWidth d < directOutputWidth d) :
    directFieldSample d 0 (some ⟨butterflyComplexWidth d, bits⟩) = none :=
  direct_field_overrun d 0 _ (by simpa only [Nat.zero_mul, Nat.zero_add] using oversized)

private theorem stream_bus_width (streams width : Int) (hs : 0 ≤ streams) :
    (streams * width).toNat = streams.toNat * width.toNat := by
  by_cases hw : 0 ≤ width
  · have eqn : ((streams.toNat * width.toNat : Nat) : Int) = streams * width := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg hs, Int.toNat_of_nonneg hw]
    exact (congrArg Int.toNat eqn).symm
  · have nonpositive := mul_nonpos_of_nonneg_of_nonpos hs (show width ≤ 0 by omega)
    rw [show width.toNat = 0 by omega, Nat.mul_zero]
    omega

private theorem final_butterfly_bus_width (d : FftDirectFamily.Network)
    (env : FftDirectFamily.Environment d) (input : Nat → FftDirectFamily.Input)
    (time bin : Nat) (bus : PackedWord) (seen : finalButterflyBus d env input time bin = some bus) :
    bus.width = FftDirectFamily.streamCount d.source * butterflyComplexWidth d.source := by
  let stage := FftDirectFamily.stageCount d.source - 1
  let index := FftDirectFamily.bitReverse (FftDirectFamily.stageCount d.source) bin
  let group := index / 2
  have generated := FftDirectFamily.final_child_is_generated d bin
  have source := FftDirectFamily.each_child_source d stage group generated.1 generated.2
  change FftDirectFamily.selectedButterflyBus index
    (FftDirectFamily.stageTrace d env input stage group time) = some bus at seen
  rw [FftDirectFamily.stageTrace_is_child_execution] at seen
  have shape := ButterflyDirectFamily.public_data_shape (d.child stage group)
    (env.coefficients stage group) (FftDirectFamily.stageInputs d env input stage group) time bus
  have width : bus.width = ButterflyDirectFamily.publicBusWidth (d.child stage group) := by
    unfold FftDirectFamily.selectedButterflyBus at seen
    split at seen
    · exact (shape.1 seen).1
    · exact (shape.2 seen).1
  have multiple : FftDirectFamily.stageMultiplicity d.source stage = 1 := by
    unfold FftDirectFamily.stageMultiplicity
    have last : FftDirectFamily.stageCount d.source - stage - 1 = 0 := by
      dsimp only [stage]
      omega
    rw [last, pow_zero]
  rw [width, ButterflyDirectFamily.publicBusWidth, source]
  let component := FftDirectFamily.stageOutputWidth d.source stage
  change (2 * (d.source.nStreams * (FftDirectFamily.stageMultiplicity d.source stage : Int)) *
    component).toNat = d.source.nStreams.toNat * (2 * component).toNat
  rw [multiple]
  simp only [Nat.cast_one, mul_one]
  rw [mul_comm (2 : Int) d.source.nStreams, mul_assoc]
  exact stream_bus_width _ _ (le_of_lt d.sourceReady.2.1)

/-- For every generated stream, compare the actual selected final butterfly bus
at the actual clock with the typed, MSB-relative field of the accepted primitive. -/
theorem direct_output_field_correspondence (d : FftDirectFamily.Network)
    (env : FftDirectFamily.Environment d) (input : Nat → FftDirectFamily.Input)
    (fits : DirectOutputFits d.source) (time stream bin : Nat)
    (bound : stream < FftDirectFamily.streamCount d.source) :
    directFieldSample d.source stream (finalButterflyBus d env input time bin) =
      ((FftDirectFamily.execute d env input time).data stream bin).map directBusValue := by
  change directFieldSample d.source stream (finalButterflyBus d env input time bin) =
    (FftDirectFamily.sliceWire (directOutputWidth d.source) stream
      (finalButterflyBus d env input time bin)).map directBusValue
  cases seen : finalButterflyBus d env input time bin with
  | none => rfl
  | some bus =>
    have within := Nat.mul_le_mul_right (directOutputWidth d.source) (Nat.succ_le_of_lt bound)
    have fieldFits : stream * directOutputWidth d.source + directOutputWidth d.source ≤ bus.width := by
      rw [final_butterfly_bus_width d env input time bin bus seen]
      exact le_trans (by simpa only [Nat.succ_mul] using within)
        (Nat.mul_le_mul_left (FftDirectFamily.streamCount d.source) fits)
    rw [direct_field_sample_eq, ite_eq_left fieldFits]

theorem wrapper_direct_numeric_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (total : FftDirectFamily.TotalNetwork network.direct)
    (sliceFit : DirectOutputFits network.direct.source)
    (stream lane event : Nat) (hs : stream < FftDirectFamily.streamCount network.direct.source)
    (hl : lane < FftDirectFamily.laneCount network.direct.source) :
    ∃ word,
      (directTrace network env input
        (event + FftDirectFamily.finalPathLatency network.direct env.direct lane)).data stream lane =
          some word ∧
      FftDirectFamily.finalFrameOrigin network.direct env.direct
        (directInput network env input (realTrace network env input)) lane
        (event + FftDirectFamily.finalPathLatency network.direct env.direct lane) = some event ∧
      directFieldSample network.direct.source stream (finalButterflyBus network.direct env.direct
        (directInput network env input (realTrace network env input))
        (event + FftDirectFamily.finalPathLatency network.direct env.direct lane) lane) =
          some (directBusValue word) := by
  obtain ⟨word, present, origin⟩ := FftDirectFamily.network_numeric_delivery network.direct total env.direct
    (directInput network env input (realTrace network env input)) stream lane event hs hl

  refine ⟨word, present, origin, ?_⟩
  exact (direct_output_field_correspondence network.direct env.direct
    (directInput network env input (realTrace network env input)) sliceFit
    (event + FftDirectFamily.finalPathLatency network.direct env.direct lane) stream lane hs).trans
    (congrArg (Option.map directBusValue) present)

/-- The retained half of each direct transform has real numerical words at
all exact production clocks permitted by the resolved arithmetic policies.
This says nothing false about alignment with the separately timed valid wire. -/
theorem bypass_public_numeric_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (total : FftDirectFamily.TotalNetwork network.direct)
    (sliceFit : DirectOutputFits network.direct.source)
    (disabled : effectiveUnscramble network.source = false)
    (stage : network.outputStage = .bypass disabled) (stream lane event : Nat)
    (hs : stream < streamCount network.source) (hl : lane < outputsPerStream network.source)
    (directLane : lane < FftDirectFamily.laneCount network.direct.source) :
    ∃ word,
      (execute network env input
        (event + interstageCycles network.source +
          FftDirectFamily.finalPathLatency network.direct env.direct lane)).data[stream * outputsPerStream network.source + lane]? = some (some word) ∧
      FftDirectFamily.finalFrameOrigin network.direct env.direct
        (directInput network env input (realTrace network env input)) lane
        (event + interstageCycles network.source +
          FftDirectFamily.finalPathLatency network.direct env.direct lane) =
            some (event + interstageCycles network.source) := by
  have directStream : stream < FftDirectFamily.streamCount network.direct.source := by
    simpa only [network.directSource, directParameters, FftDirectFamily.streamCount,
      streamCount] using hs
  obtain ⟨word, present, identity, _⟩ := wrapper_direct_numeric_delivery network env input total sliceFit
    stream lane (event + interstageCycles network.source) directStream directLane
  refine ⟨word, ?_, identity⟩
  rw [bypass_public_data_index network env input disabled stage _ stream lane hs hl, present]

/-- An admitted real-output event is connected at precisely the original
source group and child lane, before the direct tree consumes its frame. -/
theorem real_to_direct_known_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (time stream lane : Nat) (word : HW.TV)
    (known : expandedRealWord network (realTrace network env input) time
      (stream * lanesPerStream network.source + lane) = some word) :
    (directInput network env input (realTrace network env input)
      (time + interstageCycles network.source)).data stream lane = word.bits := by
  rw [direct_pipeline_delivery]
  exact known_expanded_word_ignores_completion network env _ time _ word known

theorem direct_frame_identity (network : Network) (env : Environment network)
    (input : Nat → Input) (lane time frame : Nat)
    (hl : lane < FftDirectFamily.laneCount network.direct.source)
    (identified : FftDirectFamily.finalFrameOrigin network.direct env.direct
      (directInput network env input (realTrace network env input)) lane time = some frame) :
    frame + FftDirectFamily.finalPathLatency network.direct env.direct lane = time :=
  FftDirectFamily.final_frame_identity network.direct env.direct
    (directInput network env input (realTrace network env input)) lane time frame hl identified

theorem direct_frame_no_duplication (network : Network) (env : Environment network)
    (input : Nat → Input) (lane first second frame : Nat)
    (hl : lane < FftDirectFamily.laneCount network.direct.source)
    (a : FftDirectFamily.finalFrameOrigin network.direct env.direct
      (directInput network env input (realTrace network env input)) lane first = some frame)
    (b : FftDirectFamily.finalFrameOrigin network.direct env.direct
      (directInput network env input (realTrace network env input)) lane second = some frame) :
    first = second := by
  have ha := direct_frame_identity network env input lane first frame hl a
  have hb := direct_frame_identity network env input lane second frame hl b
  omega

theorem direct_frame_order (network : Network) (env : Environment network)
    (input : Nat → Input) (lane first second firstFrame secondFrame : Nat)
    (hl : lane < FftDirectFamily.laneCount network.direct.source)
    (a : FftDirectFamily.finalFrameOrigin network.direct env.direct
      (directInput network env input (realTrace network env input)) lane first = some firstFrame)
    (b : FftDirectFamily.finalFrameOrigin network.direct env.direct
      (directInput network env input (realTrace network env input)) lane second = some secondFrame) :
    first < second ↔ firstFrame < secondFrame := by
  have ha := direct_frame_identity network env input lane first firstFrame hl a
  have hb := direct_frame_identity network env input lane second secondFrame hl b
  omega

theorem wrapper_direct_sideband_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (event : Nat) :
    (directTrace network env input
      (event + interstageCycles network.source +
        FftDirectFamily.finalControlLatency network.direct env.direct)).sync =
      some ((realTrace network env input).outputs event).sync ∧
    (directTrace network env input
      (event + interstageCycles network.source +
        FftDirectFamily.finalControlLatency network.direct env.direct)).valid =
      if network.source.async then
        some (some (((realTrace network env input).outputs event).valid.getD false)) else none := by
  constructor
  · have h := FftDirectFamily.final_sync_delivery network.direct env.direct
      (directInput network env input (realTrace network env input))
      (event + interstageCycles network.source)
    simpa only [directTrace, directInput, clockPipe_delivery] using h
  · have h := FftDirectFamily.final_valid_delivery network.direct env.direct
      (directInput network env input (realTrace network env input))
      (event + interstageCycles network.source)
    cases async : network.source.async <;>
      simpa only [directTrace, directInput, clockPipe_delivery, network.directSource,
        directParameters, async, Bool.false_eq_true, ite_true, ite_false] using h

/-! ## Full real-branch numerical ancestry -/

def privateRealIdentity (network : Network) (env : Environment network)
    (input : Nat → Input) (lane : BiRealUnscr4x.Stream) (time : Nat) :
    Option BiRealUnscr4x.Identity.PublicEvents :=
  BiRealUnscr4x.Identity.publicIdentity network.real
    (realInput network env (coreTrace network env input)) lane time

/-- The two recorded events are actual core plus/minus output events. The
accepted core lineage at each event recursively names arithmetic operands and
original packed input events; coreInputIdentity resolves their parent ports. -/
def contributingCoreLineages (network : Network) (env : Environment network)
    (input : Nat → Input) (event : BiRealUnscr4x.Identity.PublicEvents) :
    Blocks.BiplexCoreFamily.Lineage × Blocks.BiplexCoreFamily.Lineage :=
  ((coreTrace network env input).lineage event.component.pair.left.clock
      event.component.pair.left.odd,
   (coreTrace network env input).lineage event.component.pair.right.clock
      event.component.pair.right.odd)

theorem private_real_identity (network : Network) (env : Environment network)
    (input : Nat → Input) (lane : BiRealUnscr4x.Stream) (time : Nat)
    (event : BiRealUnscr4x.Identity.PublicEvents)
    (identified : privateRealIdentity network env input lane time = some event) :
    BiRealUnscr4x.Identity.Admitted network.real
      (realInput network env (coreTrace network env input)) event.component.pair ∧
    event.mirror.stream = lane ∧
    (((realTrace network env input).outputs time).data lane).value =
      BiRealUnscr4x.Identity.publicValue network.real
        (realInput network env (coreTrace network env input)) event :=
  BiRealUnscr4x.Identity.publicIdentity_correct network.real
    (realInput network env (coreTrace network env input)) lane time event identified

theorem private_real_identity_no_duplication (network : Network) (env : Environment network)
    (input : Nat → Input) (firstLane secondLane : BiRealUnscr4x.Stream)
    (first second : Nat) (event : BiRealUnscr4x.Identity.PublicEvents)
    (a : privateRealIdentity network env input firstLane first = some event)
    (b : privateRealIdentity network env input secondLane second = some event) :
    first = second ∧ firstLane = secondLane :=
  BiRealUnscr4x.Identity.publicIdentity_no_duplication network.real
    (realInput network env (coreTrace network env input)) firstLane secondLane first second event a b

theorem private_real_numerical_presence (network : Network) (env : Environment network)
    (input : Nat → Input) (lane : BiRealUnscr4x.Stream) (time : Nat) :
    ∃ bits, (((realTrace network env input).outputs time).data lane).value = .ok bits ∧
      bits < 2 ^ network.real.mirror.totalWidth :=
  (BiRealUnscr4x.productive_history network.real
    (realInput network env (coreTrace network env input)) 0).2 lane time

/-- Synchronous parent mode supplies real-unpacking service independently of
all payload, sync and shift histories. This is an input-side condition, not a
postulated output event. Asynchronous eventual service is proved below. -/
theorem synchronous_real_service (network : Network) (env : Environment network)
    (input : Nat → Input) (synchronous : network.source.async = false) :
    BiRealUnscr4x.Progress.InputService network.real
      (realInput network env (coreTrace network env input)) := by
  apply BiRealUnscr4x.Progress.continuously_enabled_service
  intro time
  simp [realInput, synchronous]

theorem synchronous_real_productive_ancestry (network : Network) (env : Environment network)
    (input : Nat → Input) (synchronous : network.source.async = false) (cutoff : Nat) :
    ∃ fill, ∀ time, fill ≤ time → ∀ lane : BiRealUnscr4x.Stream,
      ∃ event : BiRealUnscr4x.Identity.PublicEvents,
        privateRealIdentity network env input lane time = some event ∧
        BiRealUnscr4x.Progress.PairAfter cutoff event.component.pair ∧
        BiRealUnscr4x.Identity.Admitted network.real
          (realInput network env (coreTrace network env input)) event.component.pair ∧
        event.mirror.stream = lane ∧
        (((realTrace network env input).outputs time).data lane).value =
          BiRealUnscr4x.Identity.publicValue network.real
            (realInput network env (coreTrace network env input)) event :=
  BiRealUnscr4x.Progress.whole_parent_productive_contract network.real
    (realInput network env (coreTrace network env input))
    (synchronous_real_service network env input synchronous) cutoff


/-! ## Input-side service through the complete enable path -/

def coreFrontCycles (stage : Blocks.BiplexCoreFamily.StageConfig) : Nat :=
  (stage.fan + stage.bram) + stage.mux + (stage.fan + stage.bram)

def coreStageControlCycles (stage : Blocks.BiplexCoreFamily.StageConfig)
    (coefficients : Blocks.BiplexCoreFamily.StageCoefficients stage) : Nat :=
  coreFrontCycles stage + ButterflyDirectFamily.twiddleLatency stage.butterfly coefficients +
    ButterflyDirectFamily.controlTailCycles stage.butterfly

def coreControlCycles : {stages : List Blocks.BiplexCoreFamily.StageConfig} →
    Blocks.BiplexCoreFamily.Environment stages → Nat
  | _, .nil => 0
  | _, @Blocks.BiplexCoreFamily.Environment.cons stage _ _ coefficients tail =>
      coreStageControlCycles stage coefficients + coreControlCycles tail

private theorem core_front_enable_delivery (stage : Blocks.BiplexCoreFamily.StageConfig)
    (input : Nat → Blocks.FftStageNFamily.Input) (async : stage.source.async = true)
    (event : Nat) :
    Blocks.FftStageNFamily.enableToButterfly stage input (event + coreFrontCycles stage) =
      (input event).enable := by
  have clock : event + coreFrontCycles stage =
      ((event + (stage.fan + stage.bram)) + stage.mux) + (stage.fan + stage.bram) := by
    simp [coreFrontCycles, Nat.add_assoc]
  simp only [Blocks.FftStageNFamily.enableToButterfly, Blocks.FftStageNFamily.muxEnable,
    Blocks.FftStageNFamily.frontEnable, Blocks.FftStageNFamily.inputEnable,
    async, ite_true, clock]
  simp only [Blocks.FftStageNFamily.clockDelay, ButterflyDirectFamily.pipeline_delivery,
    Blocks.FftStageNFamily.inputEnable, async, ite_true]

private theorem butterfly_enable_delivery (child : ButterflyDirectFamily.Config)
    (coefficients : ButterflyDirectFamily.TwiddleEnvironment child.twiddle)
    (input : Nat → ButterflyDirectFamily.Input) (event : Nat) :
    (ButterflyDirectFamily.execute child coefficients input
      (event + ButterflyDirectFamily.twiddleLatency child coefficients +
        ButterflyDirectFamily.controlTailCycles child)).valid =
      if child.source.async then some (some (input event).enable) else none := by
  have downstream := ButterflyDirectFamily.sideband_delivery child input
    (ButterflyDirectFamily.executeTwiddle child coefficients input)
    (event + ButterflyDirectFamily.twiddleLatency child coefficients)
  have upstream := ButterflyDirectFamily.twiddle_delivery_sidebands child coefficients input event
  have h := downstream.2
  rw [upstream.2] at h
  cases async : child.source.async <;>
    simpa [ButterflyDirectFamily.execute, async] using h

private theorem core_stage_enable_delivery (stage : Blocks.BiplexCoreFamily.StageConfig)
    (policy : Blocks.BiplexCoreFamily.StagePolicy)
    (coefficients : Blocks.BiplexCoreFamily.StageCoefficients stage)
    (input : Nat → Blocks.FftStageNFamily.Input) (async : stage.source.async = true)
    (event : Nat) :
    (Blocks.FftStageNFamily.execute stage policy coefficients input
      (event + coreStageControlCycles stage coefficients)).valid =
        some (some (input event).enable) := by
  have childAsync := (Blocks.BiplexCoreFamily.stage_butterfly_async stage).trans async
  have h := butterfly_enable_delivery stage.butterfly coefficients
    (Blocks.FftStageNFamily.butterflyInput (Blocks.FftStageNFamily.executeFront stage policy input))
    (event + coreFrontCycles stage)
  rw [childAsync] at h
  simpa only [coreStageControlCycles, Nat.add_assoc, Blocks.FftStageNFamily.execute,
    Blocks.FftStageNFamily.observe, Blocks.FftStageNFamily.butterflyInput,
    Blocks.FftStageNFamily.executeFront, ite_true,
    core_front_enable_delivery stage input async event] using h

private theorem core_cascade_enable_delivery {stages : List Blocks.BiplexCoreFamily.StageConfig}
    (environment : Blocks.BiplexCoreFamily.Environment stages)
    (allAsync : ∀ stage ∈ stages, stage.source.async = true)
    (shift : Nat → Nat) (previous : Blocks.BiplexCoreFamily.Trace)
    (event : Nat) (value : Bool) (present : (previous.values event).valid = some (some value)) :
    ((Blocks.BiplexCoreFamily.cascade environment true shift previous).values
      (event + coreControlCycles environment)).valid = some (some value) := by
  induction environment generalizing previous event with
  | nil => simpa only [Blocks.BiplexCoreFamily.cascade, coreControlCycles, Nat.add_zero] using present
  | @cons stage rest policy coefficients tail ih =>
    have next := core_stage_enable_delivery stage policy coefficients
      (Blocks.BiplexCoreFamily.connect true shift previous.values)
      (allAsync stage (by simp)) event
    have nextPresent :
        ((Blocks.BiplexCoreFamily.executeStage stage policy coefficients true shift previous).values
          (event + coreStageControlCycles stage coefficients)).valid = some (some value) := by
      simpa only [Blocks.BiplexCoreFamily.executeStage, Blocks.BiplexCoreFamily.connect,
        ite_true, present, Option.getD_some] using next
    have delivered := ih (fun item member => allAsync item (List.mem_cons_of_mem stage member))
      (Blocks.BiplexCoreFamily.executeStage stage policy coefficients true shift previous)
      (event + coreStageControlCycles stage coefficients) nextPresent
    simpa only [Blocks.BiplexCoreFamily.cascade, coreControlCycles, Nat.add_assoc] using delivered

theorem wrapper_core_enable_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (event : Nat) :
    ((coreTrace network env input).values
      (event + inputCycles network.source + coreControlCycles
        (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core))).valid =
      some (some (input event).enable) := by
  have coreAsync : network.core.source.async = true := by
    simpa only [network.coreSource, coreParameters] using async
  dsimp only [coreTrace, Blocks.BiplexCoreFamily.execute]
  rw [coreAsync]
  apply core_cascade_enable_delivery
    (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
    (fun stage member => (network.core.stage_async stage member).trans coreAsync)
    (fun t => (coreInput network.source input t).shift)
    (Blocks.BiplexCoreFamily.seedTrace network.core.source (coreInput network.source input))
    (event + inputCycles network.source) (input event).enable
  simp only [Blocks.BiplexCoreFamily.seedTrace, Blocks.BiplexCoreFamily.seedValues,
    coreAsync, coreInput, async, ite_true, clockPipe_delivery]

/-- This condition mentions only the original physical enable input. Sync,
shift, coefficients and all payloads remain arbitrary. -/
def InputService (input : Nat → Input) : Prop :=
  ∃ fill, ∀ time, fill ≤ time → (input time).enable = true

theorem real_service_from_parent_input (network : Network) (env : Environment network)
    (input : Nat → Input) (service : InputService input) :
    BiRealUnscr4x.Progress.InputService network.real
      (realInput network env (coreTrace network env input)) := by
  cases async : network.source.async with
  | false => exact synchronous_real_service network env input async
  | true =>
    obtain ⟨fill, enabled⟩ := service
    let latency := inputCycles network.source + coreControlCycles
      (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
    refine ⟨fill + latency, ?_⟩
    intro time ready
    let event := time - latency
    have timeEq : event + inputCycles network.source + coreControlCycles
        (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core) = time := by
      dsimp only [event, latency] at *
      omega
    have enable := enabled event (by dsimp only [event] at *; omega)
    have actual := wrapper_core_enable_delivery network env input async event
    rw [timeEq] at actual
    simp only [BiRealUnscr4x.inputEnable, realInput, async, ite_true, actual,
      Option.getD_some, enable, ite_self]

/-- Eventual original input service proves numerical ancestry for every real
output lane at every sufficiently late clock. The two private real-child input clocks can be
made arbitrarily late. Their input values may include core data completion. -/
theorem real_productive_ancestry (network : Network) (env : Environment network)
    (input : Nat → Input) (service : InputService input) (cutoff : Nat) :
    ∃ fill, ∀ time, fill ≤ time → ∀ lane : BiRealUnscr4x.Stream,
      ∃ event : BiRealUnscr4x.Identity.PublicEvents,
        privateRealIdentity network env input lane time = some event ∧
        BiRealUnscr4x.Progress.PairAfter cutoff event.component.pair ∧
        BiRealUnscr4x.Identity.Admitted network.real
          (realInput network env (coreTrace network env input)) event.component.pair ∧
        event.mirror.stream = lane ∧
        (((realTrace network env input).outputs time).data lane).value =
          BiRealUnscr4x.Identity.publicValue network.real
            (realInput network env (coreTrace network env input)) event :=
  BiRealUnscr4x.Progress.whole_parent_productive_contract network.real
    (realInput network env (coreTrace network env input))
    (real_service_from_parent_input network env input service) cutoff


/-! ## Source-rooted core service -/

/-- At every core lineage leaf, the two scalar events name actual parent
ports, with the exact packed value and original input admission. -/
def OriginalRooted (p : Parameters) (input : Nat → Input) (group : Nat) :
    Blocks.BiplexCoreFamily.Lineage → Prop
  | .input clock second =>
      group < groupCount p ∧
      ∃ event, coreInputIdentity p clock group second = some event ∧
        (p.async = false ∨ (input event.real.clock).enable = true) ∧
        pairAt p input clock group second = realPair p
          ((input event.real.clock).data event.real.stream event.real.lane)
          ((input event.imag.clock).data event.imag.stream event.imag.lane) ∧
        Casper.field (List.replicate (groupCount p) (2 * (effectiveInputWidth p).toNat))
          (if second then (coreInput p input clock).pol2 else (coreInput p input clock).pol1) group =
          (realPair p ((input event.real.clock).data event.real.stream event.real.lane)
            ((input event.imag.clock).data event.imag.stream event.imag.lane)).bits ∧
        event.real.stream < streamCount p ∧ event.real.lane < lanesPerStream p ∧
          event.imag.stream < streamCount p ∧ event.imag.lane < lanesPerStream p
  | .startup => False
  | .absentWire _ _ => False
  | .arithmetic _ _ _ a bReal bImag =>
      OriginalRooted p input group a ∧ OriginalRooted p input group bReal ∧
        OriginalRooted p input group bImag

private theorem admitted_input_has_parent_identity (p : Parameters) (ready : ReadyForChildren p) (input : Nat → Input)
    (clock group : Nat) (groupBound : group < groupCount p) (second : Bool)
    (startup : p.async = true ∨ inputCycles p = 0)
    (admitted : Blocks.BiplexCoreFamily.RootAdmission (coreParameters p) (coreInput p input) clock) :
    OriginalRooted p input group (.input clock second) := by
  have filled : inputCycles p ≤ clock := by
    rcases startup with async | empty
    · have enabled : clockPipe (inputCycles p) false (fun t => (input t).enable) clock = true := by
        simpa only [Blocks.BiplexCoreFamily.RootAdmission, coreParameters, coreInput,
          async, Bool.true_eq_false, false_or, ite_true] using admitted
      by_contra before
      have initial := clockPipe_startup (inputCycles p) false (fun t => (input t).enable)
        clock (by omega)
      rw [initial] at enabled
      cases enabled
    · omega
  let event : PairEvent :=
    ⟨scalarEvent p (clock - inputCycles p) (4 * group + if second then 2 else 0),
      scalarEvent p (clock - inputCycles p) ((4 * group + if second then 2 else 0) + 1)⟩
  have identity : coreInputIdentity p clock group second = some event := by
    simp only [coreInputIdentity, pipeOrigin, filled, ite_true, Option.map_some, event]
  have packed := core_input_packed_original p ready input clock group second groupBound event identity
  refine ⟨groupBound, event, identity, ?_,
    core_input_identity_payload p input clock group second event identity, packed⟩
  cases async : p.async with
  | false => exact Or.inl rfl
  | true =>
    apply Or.inr
    have enabled : clockPipe (inputCycles p) false (fun t => (input t).enable) clock = true := by
      simpa only [Blocks.BiplexCoreFamily.RootAdmission, coreParameters, coreInput,
        async, Bool.true_eq_false, false_or, ite_true] using admitted
    simpa only [event, scalarEvent, clockPipe_history, clockHistory, filled, ite_true] using enabled

theorem admitted_core_lineage_has_original_ports (p : Parameters) (ready : ReadyForChildren p)
    (input : Nat → Input) (group : Nat) (groupBound : group < groupCount p)
    (lineage : Blocks.BiplexCoreFamily.Lineage)
    (startup : p.async = true ∨ inputCycles p = 0)
    (admitted : Blocks.BiplexCoreFamily.AdmittedRooted (coreParameters p)
      (coreInput p input) lineage) : OriginalRooted p input group lineage := by
  induction lineage with
  | input clock second =>
      exact admitted_input_has_parent_identity p ready input clock group groupBound second startup admitted
  | startup => exact admitted
  | absentWire _ _ => exact admitted
  | arithmetic _ _ _ a bReal bImag aProof bRealProof bImagProof =>
      exact ⟨aProof admitted.1, bRealProof admitted.2.1, bImagProof admitted.2.2⟩

/-- A recursive input-side storage/selector service certificate yields a
present numeric core result and complete admitted parent scalar ancestry.
Synchronous pipelines may also have a startup-only branch; zero input latency
is the productive synchronous class of this original-event theorem. -/
theorem core_service_original_production (network : Network) (env : Environment network)
    (input : Nat → Input) (time group : Nat) (groupBound : group < groupCount network.source)
    (second : Bool) (startup : network.source.async = true ∨ inputCycles network.source = 0)
    (service : Blocks.BiplexCoreFamily.ControlServiceTree network.core.source
      (coreInput network.source input)
      (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
      time second) :
    (Blocks.BiplexCoreFamily.selectedWord ((coreTrace network env input).values time) second).isSome = true ∧
    OriginalRooted network.source input group ((coreTrace network env input).lineage time second) := by
  have produced := Blocks.BiplexCoreFamily.public_admitted_rooted_production network.core
    env.core (coreInput network.source input) time second service
  refine ⟨produced.1, ?_⟩
  apply admitted_core_lineage_has_original_ports network.source network.sourceReady input group groupBound _ startup
  simpa only [network.coreSource, coreTrace] using produced.2

def CoreInputService (network : Network) (env : Environment network) (input : Nat → Input)
    (fromClock : Nat) : Prop :=
  ∀ time, fromClock ≤ time → ∀ second,
    Blocks.BiplexCoreFamily.ControlServiceTree network.core.source (coreInput network.source input)
      (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
      time second

/-- Complete real-child ancestry reaches admitted parent input scalar events
under an input-control service tree. The premise contains no output word,
output lineage, or desired numerical equality. -/
theorem real_original_productive_ancestry (network : Network) (env : Environment network)
    (input : Nat → Input) (service : InputService input)
    (startup : network.source.async = true ∨ inputCycles network.source = 0)
    (fromClock : Nat) (coreService : CoreInputService network env input fromClock) (group : Nat)
    (groupBound : group < groupCount network.source) :
    ∃ fill, ∀ time, fill ≤ time → ∀ lane : BiRealUnscr4x.Stream,
      ∃ event : BiRealUnscr4x.Identity.PublicEvents,
        privateRealIdentity network env input lane time = some event ∧
        OriginalRooted network.source input group
          (contributingCoreLineages network env input event).1 ∧
        OriginalRooted network.source input group
          (contributingCoreLineages network env input event).2 ∧
        (((realTrace network env input).outputs time).data lane).value =
          BiRealUnscr4x.Identity.publicValue network.real
            (realInput network env (coreTrace network env input)) event := by
  obtain ⟨fill, produced⟩ := real_productive_ancestry network env input service fromClock
  refine ⟨fill, ?_⟩
  intro time ready lane
  obtain ⟨event, identity, after, admission, stream, value⟩ := produced time ready lane
  have left := core_service_original_production network env input event.component.pair.left.clock
    group groupBound event.component.pair.left.odd startup
    (coreService _ after.1 event.component.pair.left.odd)
  have right := core_service_original_production network env input event.component.pair.right.clock
    group groupBound event.component.pair.right.odd startup
    (coreService _ after.2 event.component.pair.right.odd)
  exact ⟨event, identity, left.2, right.2, value⟩

/-! ## Optional output reordering: physical port and original event -/

theorem output_child_lane_count (p : Parameters) (child : OutputUnscrambler p) :
    FftUnscrambler.laneCount child.config = outputsPerStream p := by
  have exponent : (p.nInputs - 1).toNat = p.nInputs.toNat - 1 := by omega
  rw [FftUnscrambler.laneCount, (output_child_dimensions p child).2.1]
  simp only [Blocks.SquareTransposer.laneCount, outputsPerStream, logLanes, exponent]

theorem public_data_shape (network : Network) (env : Environment network)
    (input : Nat → Input) (time : Nat) :
    (execute network env input time).data.length = outputLaneCount network.source := by
  cases stage : network.outputStage with
  | bypass disabled =>
      simpa only [execute, execution, observe, stage, bypassObservation] using
        retained_data_shape network.source (directTrace network env input time)
  | reordered enabled child =>
      have compatible := (output_unscrambler_resolved_contract network.source child
        (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial).2.1
      have shape := FftUnscrambler.public_data_shape child.config
        (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial time compatible
      simpa only [execute, execution, observe, stage, reorderedObservation, List.length_map,
        (output_child_dimensions network.source child).1,
        output_child_lane_count network.source child, outputLaneCount] using shape

theorem reordered_public_data_index (network : Network) (env : Environment network)
    (input : Nat → Input) (finalFit : FinalOutputFits network) (enabled : effectiveUnscramble network.source = true)
    (child : OutputUnscrambler network.source)
    (stage : network.outputStage = .reordered enabled child) (time stream lane : Nat)
    (hs : stream < streamCount network.source) (hl : lane < outputsPerStream network.source) :
    (execute network env input time).data[stream * outputsPerStream network.source + lane]? =
      some (some ⟨FftUnscrambler.complexWidth child.config,
        (FftUnscrambler.publicLane child.config
          (outputUnscramblerInput network env (directTrace network env input))
          env.outputInitial time stream lane).bits⟩) := by
  have compatible := (output_unscrambler_resolved_contract network.source child
    (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial).2.1
  have streamBound : stream < child.config.streams := by
    rw [(output_child_dimensions network.source child).1]
    exact hs
  have laneBound : lane < FftUnscrambler.laneCount child.config := by
    rw [output_child_lane_count network.source child]
    exact hl
  have index := FftUnscrambler.public_lane_data_index child.config
    (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
    time stream lane compatible streamBound laneBound
  simp only [execute, execution, observe, stage, reorderedObservation, List.getElem?_map]
  rw [← output_child_lane_count network.source child, index]
  rfl

/-- The sorted public port's numerical value is the exact earlier direct-bin
word after the second interstage pipeline and final child-width crop. -/
theorem reordered_original_payload (network : Network) (env : Environment network)
    (input : Nat → Input) (finalFit : FinalOutputFits network) (enabled : effectiveUnscramble network.source = true)
    (child : OutputUnscrambler network.source)
    (stage : network.outputStage = .reordered enabled child) (time stream lane : Nat)
    (hs : stream < streamCount network.source) (hl : lane < outputsPerStream network.source)
    (event : FftUnscrambler.InputEvent)
    (identified : FftUnscrambler.originalEvent child.config
      (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
      time stream lane = some event) :
    event.stream = stream ∧
    (execute network env input time).data[stream * outputsPerStream network.source + lane]? =
      some (some ⟨FftUnscrambler.complexWidth child.config,
        clockHistory (interstageCycles network.source) 0
          (fun t => ((directTrace network env input t).data event.stream event.lane).map (·.bits)
            |>.getD (env.directDataCompletion t event.stream event.lane)) event.clock %
          2 ^ FftUnscrambler.complexWidth child.config⟩) := by
  have compatible := (output_unscrambler_resolved_contract network.source child
    (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial).2.1
  have streamBound : stream < child.config.streams := by
    rw [(output_child_dimensions network.source child).1]
    exact hs
  have laneBound : lane < child.config.reorder.lanes := by
    rw [compatible.lanes, output_child_lane_count network.source child]
    exact hl
  have payload := FftUnscrambler.original_event_payload child.config
    (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
    time stream lane event compatible streamBound laneBound identified
  refine ⟨payload.1, ?_⟩
  rw [reordered_public_data_index network env input finalFit enabled child stage time stream lane hs hl,
    payload.2]
  simp only [outputUnscramblerInput, completeDirectData, clockPipe_history, FftUnscrambler.radix]

/-- Input-side service for the last child is exposed in source input terms:
its data and controls are the actual twice-pipelined direct outputs. Modes
retain their accepted distinction instead of asserting a false permutation
under arbitrary resets. -/
theorem reordered_input_service (network : Network) (env : Environment network)
    (input : Nat → Input) (child : OutputUnscrambler network.source) :
    FftUnscrambler.UsefulModeContract child.config :=
  (output_unscrambler_resolved_contract network.source child
    (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial).2.2.1


/-! ## Quiet original synchronization reaches the last child -/

structure QuietCompletions (network : Network) (env : Environment network) : Prop where
  coreSync : ∀ time, env.coreControlCompletion time false = false
  directSync : ∀ stage group time, env.direct.controlCompletion stage group false time = false
  outputSync : ∀ time, env.directControlCompletion time false = false

private theorem general_twiddle_sync_quiet (child : TwiddleGeneralFamily.Config)
    (coefficients : CoeffGenFamily.ResolvedData) (input : Nat → ButterflyDirectFamily.Input)
    (quiet : ∀ time, (input time).sync = false) (time : Nat) :
    (TwiddleGeneralFamily.execute child coefficients
      (ButterflyDirectFamily.generalInputs input) time).sync.getD false = false := by
  simp only [TwiddleGeneralFamily.execute, TwiddleGeneralFamily.observe,
    TwiddleGeneralFamily.side_contract]
  cases choice : child.multiplier.miscDelay with
  | none => simp only [TwiddleGeneralFamily.sideSpecification, choice,
      Option.map_none, Option.getD_none]
  | some delay =>
    simp only [TwiddleGeneralFamily.sideSpecification, choice]
    by_cases elapsed : delay + TwiddleGeneralFamily.postMultiplierLatency child ≤ time
    · rw [ite_eq_left elapsed]
      by_cases before : time - (delay + TwiddleGeneralFamily.postMultiplierLatency child) <
          TwiddleGeneralFamily.coefficientLatency child coefficients
      · rw [TwiddleGeneralFamily.coefficient_misc_startup _ _ _ _ before]
        simp [TwiddleGeneralFamily.unpackSync]
      · let t := time - (delay + TwiddleGeneralFamily.postMultiplierLatency child)
        let event := t - TwiddleGeneralFamily.coefficientLatency child coefficients
        obtain ⟨_, _, misc⟩ := TwiddleGeneralFamily.coefficient_delivery child coefficients
          (ButterflyDirectFamily.generalInputs input) event
        rw [show event + TwiddleGeneralFamily.coefficientLatency child coefficients = t from
          Nat.sub_add_cancel (Nat.le_of_not_gt before)] at misc
        rw [misc]
        simp only [Option.map_some, Option.getD_some]
        rw [(TwiddleGeneralFamily.packedInput_roundtrip child.source _).2.2.1]
        exact quiet _
    · simp only [ite_eq_right elapsed, Option.map_none, Option.getD_none]

private theorem twiddle_for_sync_quiet (p : ButterflyDirectFamily.Parameters)
    (twiddle : ButterflyDirectFamily.TwiddleConfig)
    (coefficients : ButterflyDirectFamily.TwiddleEnvironment twiddle)
    (input : Nat → ButterflyDirectFamily.Input) (quiet : ∀ time, (input time).sync = false)
    (time : Nat) :
    (ButterflyDirectFamily.executeTwiddleFor p twiddle coefficients input time).sync.getD false = false := by
  cases twiddle with
  | passThrough =>
      rw [ButterflyDirectFamily.executeTwiddleFor, ButterflyDirectFamily.wire_twiddle_contract]
      simp [ButterflyDirectFamily.wireTwiddleSpecification,
        ButterflyDirectFamily.wireTwiddleObservation, quiet]
  | coeffZero delay =>
      rw [ButterflyDirectFamily.executeTwiddleFor, ButterflyDirectFamily.wire_twiddle_contract]
      unfold ButterflyDirectFamily.wireTwiddleSpecification
      split <;> simp [ButterflyDirectFamily.wireTwiddleObservation, quiet]
  | coeffOne delay =>
      rw [ButterflyDirectFamily.executeTwiddleFor, ButterflyDirectFamily.fixed_coeff_one_contract]
      unfold ButterflyDirectFamily.fixedCoeffOneSpecification ButterflyDirectFamily.wireTwiddleSpecification
      split <;> simp [ButterflyDirectFamily.wireTwiddleObservation, quiet]
  | quarterTurn child =>
      rw [ButterflyDirectFamily.executeTwiddleFor, TwiddleGeneralFamily.quarter_turn_contract]
      unfold TwiddleGeneralFamily.quarterTurnSpecification
      split <;> simp [ButterflyDirectFamily.quarterObservation, ButterflyDirectFamily.generalInputs, quiet]
  | stageTwo child =>
      change (ButterflyDirectFamily.stageObservation child
        (TwiddleStage2.execute child (ButterflyDirectFamily.stageHistory child input) time)).sync.getD false = false
      by_cases before : time < child.total
      · rw [ButterflyDirectFamily.stage_twiddle_startup child input time before]
        rfl
      · have timeEq : time - child.total + child.total = time := by omega
        have h := ButterflyDirectFamily.stage_twiddle_delivery child input (time - child.total)
        rw [timeEq] at h
        rw [h]
        simp only [Option.getD_some, quiet]
  | general child =>
      exact general_twiddle_sync_quiet child coefficients input quiet time

private theorem butterfly_sync_quiet (child : ButterflyDirectFamily.Config)
    (coefficients : ButterflyDirectFamily.TwiddleEnvironment child.twiddle)
    (input : Nat → ButterflyDirectFamily.Input) (quiet : ∀ time, (input time).sync = false)
    (time : Nat) :
    (ButterflyDirectFamily.execute child coefficients input time).sync.getD false = false := by
  change (ButterflyDirectFamily.pipeline (ButterflyDirectFamily.controlTailCycles child)
    (fun t => (ButterflyDirectFamily.executeTwiddle child coefficients input t).sync)
    (some false) time).getD false = false
  rw [ButterflyDirectFamily.pipeline_contract]
  unfold ButterflyDirectFamily.clockSpecification
  split
  · exact twiddle_for_sync_quiet child.source child.twiddle coefficients input quiet _
  · rfl

private theorem stage_sync_counter_quiet (depth : Nat) (sync enable : Nat → Bool)
    (quiet : ∀ time, sync time = false) (time : Nat) :
    Blocks.FftStageNFamily.syncCounter depth sync enable time = 0 := by
  induction time with
  | zero => rfl
  | succ time ih => simp [Blocks.FftStageNFamily.syncCounter, quiet, ih]

private theorem stage_front_sync_quiet (stage : Blocks.BiplexCoreFamily.StageConfig)
    (policy : Blocks.BiplexCoreFamily.StagePolicy) (input : Nat → Blocks.FftStageNFamily.Input)
    (quiet : ∀ time, (input time).sync = false) (time : Nat) :
    (Blocks.FftStageNFamily.butterflyInput
      (Blocks.FftStageNFamily.executeFront stage policy input) time).sync = false := by
  have delayed : ∀ t, Blocks.FftStageNFamily.syncToDelay stage input t = false := by
    intro t
    simp [Blocks.FftStageNFamily.syncToDelay, Blocks.FftStageNFamily.frontSync,
      Blocks.FftStageNFamily.clockDelay, ButterflyDirectFamily.pipeline_contract,
      ButterflyDirectFamily.clockSpecification, quiet]
  have counter := stage_sync_counter_quiet stage.depth
    (Blocks.FftStageNFamily.syncToDelay stage input) (Blocks.FftStageNFamily.muxEnable stage input) delayed
  cases async : stage.source.async <;>
    simp [Blocks.FftStageNFamily.butterflyInput, Blocks.FftStageNFamily.executeFront,
      Blocks.FftStageNFamily.syncToButterfly, Blocks.FftStageNFamily.asyncDue, async, counter, Blocks.FftStageNFamily.clockDelay,
      ButterflyDirectFamily.pipeline_contract, ButterflyDirectFamily.clockSpecification]

private theorem core_cascade_sync_quiet {stages : List Blocks.BiplexCoreFamily.StageConfig}
    (environment : Blocks.BiplexCoreFamily.Environment stages) (async : Bool) (shift : Nat → Nat)
    (previous : Blocks.BiplexCoreFamily.Trace)
    (quiet : ∀ time, (previous.values time).sync.getD false = false) :
    ∀ time, ((Blocks.BiplexCoreFamily.cascade environment async shift previous).values time).sync.getD false = false := by
  induction environment generalizing previous with
  | nil => exact quiet
  | @cons stage rest policy coefficients tail ih =>
    apply ih
    intro time
    apply butterfly_sync_quiet stage.butterfly coefficients
    intro t
    apply stage_front_sync_quiet stage policy
    intro s
    exact quiet s

theorem core_sync_quiet (network : Network) (env : Environment network) (input : Nat → Input)
    (quiet : ∀ time, (input time).sync = false) (time : Nat) :
    ((coreTrace network env input).values time).sync.getD false = false := by
  apply core_cascade_sync_quiet
  intro t
  simp [Blocks.BiplexCoreFamily.seedTrace, Blocks.BiplexCoreFamily.seedValues,
    coreInput, clockPipe_history, clockHistory, quiet]

private theorem reorder_sync_quiet (child : ReorderFamily.Resolved)
    (input : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (quiet : ∀ time, (input time).sync = false) (time : Nat) :
    (ReorderFamily.circuitAt child input initial time).syncOut = false := by
  let wires := ReorderFamily.executionWires child input initial
  have contract := ReorderFamily.circuit_refines_source child input initial
  have marker : ∀ t, wires.marker t = 0 := by
    intro t
    induction t with
    | zero => exact contract.marker_zero
    | succ t ih =>
      rw [contract.marker_succ]
      simp [ReorderFamily.clockDelay, quiet, ih, wires] at *
  have pulse : ∀ t, wires.markerPulse t = false := by
    intro t
    rw [contract.markerPulse_eq, marker t]
    rfl
  change (wires.output time).syncOut = false
  rw [contract.outputSync_eq]
  unfold ReorderFamily.clockDelay
  split
  · rfl
  · exact pulse _

private theorem real_sync_counter_quiet (depth : Nat) (sync enable : Nat → Bool)
    (quiet : ∀ time, sync time = false) (time : Nat) :
    BiRealUnscr4x.Controls.syncState depth sync enable time = 0 := by
  induction time with
  | zero => rfl
  | succ time ih => simp [BiRealUnscr4x.Controls.syncState, quiet, ih]

private theorem real_hold_quiet (depth : Nat) (enable sync : Nat → Bool)
    (quiet : ∀ time, sync time = false) (time : Nat) :
    BiRealUnscr4x.Controls.holdSpec depth false enable sync time = false := by
  cases depth with
  | zero => exact quiet time
  | succ depth =>
      change (match BiRealUnscr4x.Controls.eventAt
          (BiRealUnscr4x.Controls.enabledPrefix enable time) depth with
        | none => false
        | some clock => sync clock) = false
      cases selected : BiRealUnscr4x.Controls.eventAt
          (BiRealUnscr4x.Controls.enabledPrefix enable time) depth with
      | none => rfl
      | some clock => exact quiet clock

private theorem real_sync_quiet (child : BiRealUnscr4x.Config) (input : BiRealUnscr4x.Inputs)
    (quiet : ∀ time, input.sync time = false) (time : Nat) :
    (BiRealUnscr4x.run child input time).sync = false := by
  have frontQuiet : ∀ t, ((BiRealUnscr4x.front child input).even.output t).syncOut = false := by
    intro t
    exact reorder_sync_quiet child.even (BiRealUnscr4x.reorderInput child input false)
      (BiRealUnscr4x.zeroMemory child) quiet t
  let shifted := BiRealUnscr4x.Controls.tapSpec (BiRealUnscr4x.syncPipelineLatency child.raw).toNat
    false (fun s => ((BiRealUnscr4x.front child input).even.output s).syncOut)
  have shiftedQuiet : ∀ t, shifted t = false := by
    intro t
    simp [shifted, BiRealUnscr4x.Controls.tapSpec, frontQuiet]
  have specified : ∀ t, BiRealUnscr4x.syncSpecification child
      (BiRealUnscr4x.execute child input).front (BiRealUnscr4x.execute child input).hilberts t = false := by
    intro t
    change (if 52 < BiRealUnscr4x.halfSize child.raw then
      BiRealUnscr4x.Controls.syncCountdownSpec (BiRealUnscr4x.halfSize child.raw) shifted
        (BiRealUnscr4x.halfEnable child (BiRealUnscr4x.execute child input).hilberts) t
      else BiRealUnscr4x.Controls.holdSpec (BiRealUnscr4x.halfSize child.raw) false
        (BiRealUnscr4x.halfEnable child (BiRealUnscr4x.execute child input).hilberts) shifted t) = false
    split
    · rw [← BiRealUnscr4x.Controls.syncCountdown_correct]
      simp [BiRealUnscr4x.Controls.syncCountdown, shiftedQuiet,
        real_sync_counter_quiet _ shifted _ shiftedQuiet]
    · exact real_hold_quiet _ _ shifted shiftedQuiet t
  rw [BiRealUnscr4x.sync_timing]
  simp [BiRealUnscr4x.Controls.tapSpec, specified]

private theorem direct_stage_sync_quiet (network : FftDirectFamily.Network)
    (env : FftDirectFamily.Environment network) (input : Nat → FftDirectFamily.Input)
    (quiet : ∀ time, (input time).sync = false)
    (completion : ∀ stage group time, env.controlCompletion stage group false time = false)
    (stage group time : Nat) :
    (FftDirectFamily.stageTrace network env input stage group time).sync.getD false = false := by
  induction stage generalizing group time with
  | zero =>
      apply butterfly_sync_quiet
      intro t
      exact quiet t
  | succ stage ih =>
      apply butterfly_sync_quiet
      intro t
      simpa only [FftDirectFamily.completeWires, FftDirectFamily.internalWires, completion] using
        ih (group / 2) t

/-- Every source sync register/counter remains quiet when the original input
sync is low. Only absent-wire startup completion is fixed; no child-output
predicate is a premise. This holds in both asynchronous and synchronous modes. -/
theorem output_unscrambler_sync_quiet (network : Network) (env : Environment network)
    (input : Nat → Input) (completion : QuietCompletions network env)
    (quiet : ∀ time, (input time).sync = false) (time : Nat) :
    (outputUnscramblerInput network env (directTrace network env input)).sync time = false := by
  have realInputQuiet : ∀ t, (realInput network env (coreTrace network env input)).sync t = false := by
    intro t
    simpa only [realInput, completion.coreSync] using core_sync_quiet network env input quiet t
  have realQuiet : ∀ t, ((realTrace network env input).outputs t).sync = false :=
    real_sync_quiet network.real (realInput network env (coreTrace network env input)) realInputQuiet
  have directInputQuiet : ∀ t,
      (directInput network env input (realTrace network env input) t).sync = false := by
    intro t
    simp [directInput, clockPipe_history, clockHistory, realQuiet]
  have directQuiet : ∀ t, (directTrace network env input t).sync.getD false = false := by
    intro t
    exact direct_stage_sync_quiet network.direct env.direct
      (directInput network env input (realTrace network env input)) directInputQuiet
      completion.directSync _ _ t
  simp [outputUnscramblerInput, clockPipe_history, clockHistory,
    completion.outputSync, directQuiet]

/-- Last-child progress is discharged from original parent input synchronization
and primitive startup resolution, not assumed on a desired output history.
Order-two mode delivers each reorder input event; general mode preserves the
accepted production-only guarantee. -/
theorem synchronous_reordered_quiet_progress (network : Network) (env : Environment network)
    (input : Nat → Input) (completion : QuietCompletions network env)
    (quiet : ∀ time, (input time).sync = false) (synchronous : network.source.async = false)
    (child : OutputUnscrambler network.source) (constant : child.synchronousEnable = true) :
    let connected := outputUnscramblerInput network env (directTrace network env input)
    (child.config.reorder.mode = .inplaceTwo → ∀ event, ∃ time,
      (FftUnscrambler.reorderAt child.config connected env.outputInitial time).origin = some event ∧
      (FftUnscrambler.reorderAt child.config connected env.outputInitial time).data =
        (List.range child.config.reorder.lanes).map
          (ReorderFamily.encodeLanes child.config.reorder
            (FftUnscrambler.reorderInput child.config connected event).data) ∧
      (FftUnscrambler.reorderAt child.config connected env.outputInitial time).valid = true) ∧
    (child.config.reorder.mode = .inplaceGeneral → ∀ later,
      let time := ReorderFamily.frameLength child.config.reorder +
        ReorderFamily.outputDelay child.config.reorder + later
      ∃ event, (FftUnscrambler.reorderInput child.config connected event).en = true ∧
        (FftUnscrambler.reorderAt child.config connected env.outputInitial time).origin = some event ∧
        (FftUnscrambler.reorderAt child.config connected env.outputInitial time).data =
          (List.range child.config.reorder.lanes).map
            (ReorderFamily.encodeLanes child.config.reorder
              (FftUnscrambler.reorderInput child.config connected event).data) ∧
        (FftUnscrambler.reorderAt child.config connected env.outputInitial time).valid = true) := by
  have ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) true = .ok child.config := by
    simpa only [constant] using child.ready
  exact FftUnscrambler.resolved_synchronous_quiet_progress _ _ _ ready synchronous _
    (output_unscrambler_sync_quiet network env input completion quiet) env.outputInitial


/-- In order-two output mode, every actual input event of the final child is
delivered at a real parent output port. The service hypotheses are original
parent quiet sync and explicit startup/Constant resolution. -/
theorem synchronous_reordered_event_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (completion : QuietCompletions network env)
    (quiet : ∀ time, (input time).sync = false) (synchronous : network.source.async = false)
    (finalFit : FinalOutputFits network) (enabled : effectiveUnscramble network.source = true)
    (child : OutputUnscrambler network.source)
    (constant : child.synchronousEnable = true)
    (mode : child.config.reorder.mode = .inplaceTwo)
    (stage : network.outputStage = .reordered enabled child)
    (event stream lane : Nat) (hs : stream < streamCount network.source)
    (hl : lane < outputsPerStream network.source) :
    ∃ time outputLane, outputLane < outputsPerStream network.source ∧
      FftUnscrambler.originalEvent child.config
        (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
        time stream outputLane = some ⟨event, stream, lane⟩ ∧
      (execute network env input time).data[stream * outputsPerStream network.source + outputLane]? =
        some (some ⟨FftUnscrambler.complexWidth child.config,
          (outputUnscramblerInput network env (directTrace network env input)).data event stream lane %
            2 ^ FftUnscrambler.complexWidth child.config⟩) := by
  let connected := outputUnscramblerInput network env (directTrace network env input)
  have laneBound : lane < FftUnscrambler.laneCount child.config := by
    rw [output_child_lane_count network.source child]
    exact hl
  let sourceLane : Fin (FftUnscrambler.laneCount child.config) := ⟨lane, laneBound⟩
  let transTime := Blocks.SquareTransposer.deliveryClock child.config.logLanes
    (fun _ => true) connected.sync (fun j => j) event sourceLane
  let transLane := Blocks.SquareTransposer.deliveryLane child.config.logLanes
    (fun _ => true) connected.sync (fun j => j) event sourceLane
  have cAsync : child.config.async = false :=
    (output_child_dimensions network.source child).2.2.trans synchronous
  have always : FftUnscrambler.inputService child.config connected = fun _ => true := by
    funext t
    simp only [FftUnscrambler.inputService, cAsync, Bool.false_eq_true, ite_false]
  have transOrigin : FftUnscrambler.laneOrigin child.config connected transTime transLane.val =
      some (event, lane) := by
    unfold FftUnscrambler.laneOrigin
    rw [always, show (FftUnscrambler.laneIndex child.config transLane.val).val = transLane.val from
      Nat.mod_eq_of_lt transLane.isLt]
    exact Blocks.SquareTransposer.sourceOrigin_delivery_continuous child.config.logLanes
      child.config.async connected.sync event sourceLane
  obtain ⟨time, origin, _, valid⟩ :=
    (synchronous_reordered_quiet_progress network env input completion quiet synchronous
      child constant).1 mode transTime
  change (FftUnscrambler.reorderAt child.config connected env.outputInitial time).origin =
    some transTime at origin
  have identity : FftUnscrambler.originalEvent child.config connected env.outputInitial
      time stream transLane.val = some ⟨event, stream, lane⟩ := by
    simp only [FftUnscrambler.originalEvent, origin, Option.bind_some, transOrigin, Option.map_some]
  have targetBound : transLane.val < outputsPerStream network.source := by
    rw [← output_child_lane_count network.source child]
    exact transLane.isLt
  refine ⟨time, transLane.val, targetBound, identity, ?_⟩
  have payload := (reordered_original_payload network env input finalFit enabled child stage time
    stream transLane.val hs targetBound ⟨event, stream, lane⟩ identity).2
  simpa only [outputUnscramblerInput, clockPipe_history, completeDirectData] using payload

/-- Useful end-to-end sorted numerical delivery. Each retained direct bin's
actual word reaches a public parent port after the second source pipeline;
its frame identity gives the direct input clock, which can carry completed
real-child data. No equality of numeric and control latencies is assumed. -/
theorem synchronous_reordered_numeric_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (completion : QuietCompletions network env)
    (quiet : ∀ time, (input time).sync = false) (synchronous : network.source.async = false)
    (total : FftDirectFamily.TotalNetwork network.direct)
    (sliceFit : DirectOutputFits network.direct.source)
    (finalFit : FinalOutputFits network) (enabled : effectiveUnscramble network.source = true)
    (child : OutputUnscrambler network.source)
    (constant : child.synchronousEnable = true) (mode : child.config.reorder.mode = .inplaceTwo)
    (stage : network.outputStage = .reordered enabled child)
    (event stream lane : Nat) (hs : stream < streamCount network.source)
    (hl : lane < outputsPerStream network.source)
    (directLane : lane < FftDirectFamily.laneCount network.direct.source) :
    ∃ time outputLane word,
      outputLane < outputsPerStream network.source ∧
      (directTrace network env input
        (event + interstageCycles network.source +
          FftDirectFamily.finalPathLatency network.direct env.direct lane)).data stream lane = some word ∧
      FftDirectFamily.finalFrameOrigin network.direct env.direct
        (directInput network env input (realTrace network env input)) lane
        (event + interstageCycles network.source +
          FftDirectFamily.finalPathLatency network.direct env.direct lane) =
            some (event + interstageCycles network.source) ∧
      FftUnscrambler.originalEvent child.config
        (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
        time stream outputLane = some ⟨event + interstageCycles network.source +
          FftDirectFamily.finalPathLatency network.direct env.direct lane + interstageCycles network.source,
          stream, lane⟩ ∧
      (execute network env input time).data[stream * outputsPerStream network.source + outputLane]? =
        some (some ⟨FftUnscrambler.complexWidth child.config,
          word.bits % 2 ^ FftUnscrambler.complexWidth child.config⟩) := by
  have directStream : stream < FftDirectFamily.streamCount network.direct.source := by
    simpa only [network.directSource, directParameters, FftDirectFamily.streamCount, streamCount] using hs
  obtain ⟨word, numerical, frame, _⟩ := wrapper_direct_numeric_delivery network env input total sliceFit
    stream lane (event + interstageCycles network.source) directStream directLane
  obtain ⟨time, outputLane, targetBound, origin, payload⟩ :=
    synchronous_reordered_event_delivery network env input completion quiet synchronous finalFit enabled child
      constant mode stage (event + interstageCycles network.source +
        FftDirectFamily.finalPathLatency network.direct env.direct lane + interstageCycles network.source)
      stream lane hs hl
  refine ⟨time, outputLane, word, targetBound, numerical, frame, origin, ?_⟩
  simpa only [outputUnscramblerInput, clockPipe_delivery, completeDirectData,
    numerical, Option.map_some, Option.getD_some] using payload


/-- General permutation mode produces real enabled reorder-input words at
actual parent output ports after finite fill. It is deliberately a production
law, matching the accepted source-memory contract for this mode. -/
theorem synchronous_general_public_production (network : Network) (env : Environment network)
    (input : Nat → Input) (completion : QuietCompletions network env)
    (quiet : ∀ time, (input time).sync = false) (synchronous : network.source.async = false)
    (finalFit : FinalOutputFits network) (enabled : effectiveUnscramble network.source = true)
    (child : OutputUnscrambler network.source)
    (constant : child.synchronousEnable = true) (mode : child.config.reorder.mode = .inplaceGeneral)
    (stage : network.outputStage = .reordered enabled child) (later : Nat) :
    let connected := outputUnscramblerInput network env (directTrace network env input)
    let time := ReorderFamily.frameLength child.config.reorder +
      ReorderFamily.outputDelay child.config.reorder + later
    ∃ event, (FftUnscrambler.reorderInput child.config connected event).en = true ∧
      (FftUnscrambler.reorderAt child.config connected env.outputInitial time).origin = some event ∧
      (execute network env input time).data =
        (FftUnscrambler.decodeData child.config
          ((List.range child.config.reorder.lanes).map
            (ReorderFamily.encodeLanes child.config.reorder
              (FftUnscrambler.reorderInput child.config connected event).data))).map
          (fun word => some (⟨word.width, word.bits⟩ : PackedWord)) := by
  obtain ⟨event, admitted, origin, data, valid⟩ :=
    (synchronous_reordered_quiet_progress network env input completion quiet synchronous
      child constant).2 mode later
  refine ⟨event, admitted, origin, ?_⟩
  simp only [execute, execution, observe, stage, reorderedObservation,
    FftUnscrambler.runAt, FftUnscrambler.observe]
  rw [data]

private theorem mirror_source_fields (raw : CasperLean.MirrorSpectrumFull.RawConfig)
    (c : CasperLean.MirrorSpectrumFull.Circuit)
    (resolved : CasperLean.MirrorSpectrumFull.resolve raw = .ok (some c)) :
    c.count = raw.nInputs.toNat ∧
    c.parentWidth = (CasperLean.MirrorSpectrumFull.parentWidth raw).toNat ∧
    c.async = (raw.async == "on") := by
  unfold CasperLean.MirrorSpectrumFull.resolve at resolved
  split at resolved
  · cases resolved
  · split at resolved
    · cases resolved
    · split at resolved
      · cases resolved
      · split at resolved
        · cases resolved
        · split at resolved
          · cases resolved
          · split at resolved
            · cases resolved
            · split at resolved
              · cases resolved
              · split at resolved
                · cases resolved
                · cases resolved
                · split at resolved
                  · cases resolved
                  · dsimp only at resolved
                    split at resolved
                    · cases resolved; exact ⟨rfl, rfl, rfl⟩
                    · cases resolved

theorem real_async_source (network : Network) :
    BiRealUnscr4x.asynchronous network.real.raw = network.source.async ∧
      network.real.mirror.async = network.source.async := by
  have raw : BiRealUnscr4x.asynchronous network.real.raw = network.source.async := by
    rw [network.realSource]
    cases async : network.source.async <;>
      simp only [realParameters, BiRealUnscr4x.asynchronous, onOff, async, ite_true, ite_false] <;> rfl
  refine ⟨raw, ?_⟩
  have h := (mirror_source_fields _ _ network.real.mirrorResolved).2.2
  exact h.trans raw

/-- Exact original enable-pulse transport through core, real unpacking, the
first wrapper delay, and the direct control tree. This is intentionally a
control-clock theorem, independent of the numerical path clock. -/
theorem asynchronous_direct_enable_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (event : Nat) :
    let coreLatency := coreControlCycles
      (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
    let realClock := event + inputCycles network.source + coreLatency + BiRealUnscr4x.validLatency network.real
    (directTrace network env input
      (realClock + interstageCycles network.source +
        FftDirectFamily.finalControlLatency network.direct env.direct)).valid =
      some (some (input event).enable) := by
  let coreClock := event + inputCycles network.source + coreControlCycles
    (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
  have coreValid := wrapper_core_enable_delivery network env input async event
  have realInputEnable : BiRealUnscr4x.inputEnable network.real
      (realInput network env (coreTrace network env input)) coreClock = (input event).enable := by
    simp only [BiRealUnscr4x.inputEnable, (real_async_source network).1, async,
      realInput, coreClock, coreValid, ite_true, Option.getD_some]
  have realValid := (BiRealUnscr4x.productive_history network.real
    (realInput network env (coreTrace network env input)) coreClock).1
  simp only [(real_async_source network).2, async, ite_true, realInputEnable] at realValid
  change ((realTrace network env input).outputs
    (coreClock + BiRealUnscr4x.validLatency network.real)).valid =
      some (input event).enable at realValid
  have directValid := (wrapper_direct_sideband_delivery network env input
    (coreClock + BiRealUnscr4x.validLatency network.real)).2
  simp only [async, ite_true, realValid, Option.getD_some] at directValid
  exact directValid

/-- Every asserted original enable reaches the asynchronous sorted dvalid port
at its exact source control latency, including both wrapper register banks.
The data reorder's memory-event service is a separate, mode-specific law. -/
theorem asynchronous_reordered_valid_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true)
    (enabled : effectiveUnscramble network.source = true) (child : OutputUnscrambler network.source)
    (stage : network.outputStage = .reordered enabled child) (event : Nat)
    (admitted : (input event).enable = true) :
    let coreLatency := coreControlCycles
      (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
    let directClock := event + inputCycles network.source + coreLatency +
      BiRealUnscr4x.validLatency network.real + interstageCycles network.source +
      FftDirectFamily.finalControlLatency network.direct env.direct
    (execute network env input
      (directClock + interstageCycles network.source +
        (ReorderFamily.outputDelay child.config.reorder + child.config.logLanes))).valid =
      some (some true) := by
  let directClock := event + inputCycles network.source + coreControlCycles
    (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core) +
    BiRealUnscr4x.validLatency network.real + interstageCycles network.source +
    FftDirectFamily.finalControlLatency network.direct env.direct
  have directValid := asynchronous_direct_enable_delivery network env input async event
  have childEnable : (outputUnscramblerInput network env (directTrace network env input)).enable
      (directClock + interstageCycles network.source) = true := by
    simp only [outputUnscramblerInput, async, ite_true, clockPipe_delivery, directClock,
      directValid, Option.getD_some, admitted]
  have delivered := FftUnscrambler.asynchronous_valid_progress child.config
    (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
    (directClock + interstageCycles network.source)
    ((output_child_dimensions network.source child).2.2.trans async) childEnable
  simpa only [execute, execution, observe, stage, reorderedObservation, delivered,
    Option.map_some, directClock] using congrArg (Option.map some) delivered


/-- The identity-map output class delivers every retained event even with
arbitrary original synchronization. Synchronous mode supplies continuous
service; only the source's unset Constant value remains an explicit policy. -/
theorem synchronous_identity_event_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (synchronous : network.source.async = false)
    (finalFit : FinalOutputFits network) (enabled : effectiveUnscramble network.source = true)
    (child : OutputUnscrambler network.source)
    (constant : child.synchronousEnable = true) (mode : child.config.reorder.mode = .identity)
    (stage : network.outputStage = .reordered enabled child)
    (event stream lane : Nat) (hs : stream < streamCount network.source)
    (hl : lane < outputsPerStream network.source) :
    ∃ time outputLane, outputLane < outputsPerStream network.source ∧
      FftUnscrambler.originalEvent child.config
        (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
        time stream outputLane = some ⟨event, stream, lane⟩ ∧
      (execute network env input time).data[stream * outputsPerStream network.source + outputLane]? =
        some (some ⟨FftUnscrambler.complexWidth child.config,
          (outputUnscramblerInput network env (directTrace network env input)).data event stream lane %
            2 ^ FftUnscrambler.complexWidth child.config⟩) := by
  let connected := outputUnscramblerInput network env (directTrace network env input)
  have resolved := FftUnscrambler.resolveCircuit_source _ _ _ _ child.ready
  have compatible := (output_unscrambler_resolved_contract network.source child connected env.outputInitial).2.1
  have enabledInput : ∀ t, connected.enable t = true := by
    intro t
    simp only [connected, outputUnscramblerInput, synchronous, Bool.false_eq_true, ite_false]
  have constantValue : child.config.async = false → child.config.synchronousEnable = true := by
    intro _
    exact (congrArg FftUnscrambler.CircuitConfig.synchronousEnable resolved.2.2.2).trans constant
  have streamBound : stream < child.config.streams := by
    rw [(output_child_dimensions network.source child).1]
    exact hs
  have laneBound : lane < FftUnscrambler.laneCount child.config := by
    rw [output_child_lane_count network.source child]
    exact hl
  obtain ⟨time, outputLane, targetBound, identity, _, valid⟩ :=
    FftUnscrambler.identity_full_rate_every_input child.config _ connected env.outputInitial
      compatible resolved.2.2.1 mode enabledInput constantValue event stream ⟨lane, laneBound⟩ streamBound
  have parentBound : outputLane < outputsPerStream network.source := by
    simpa only [output_child_lane_count network.source child] using targetBound
  refine ⟨time, outputLane, parentBound, identity, ?_⟩
  have payload := (reordered_original_payload network env input finalFit enabled child stage time
    stream outputLane hs parentBound ⟨event, stream, lane⟩ identity).2
  simpa only [outputUnscramblerInput, clockPipe_history, completeDirectData] using payload

theorem synchronous_identity_numeric_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (synchronous : network.source.async = false)
    (total : FftDirectFamily.TotalNetwork network.direct)
    (sliceFit : DirectOutputFits network.direct.source)
    (finalFit : FinalOutputFits network) (enabled : effectiveUnscramble network.source = true)
    (child : OutputUnscrambler network.source)
    (constant : child.synchronousEnable = true) (mode : child.config.reorder.mode = .identity)
    (stage : network.outputStage = .reordered enabled child)
    (event stream lane : Nat) (hs : stream < streamCount network.source)
    (hl : lane < outputsPerStream network.source)
    (directLane : lane < FftDirectFamily.laneCount network.direct.source) :
    ∃ time outputLane word,
      outputLane < outputsPerStream network.source ∧
      (directTrace network env input
        (event + interstageCycles network.source +
          FftDirectFamily.finalPathLatency network.direct env.direct lane)).data stream lane = some word ∧
      FftDirectFamily.finalFrameOrigin network.direct env.direct
        (directInput network env input (realTrace network env input)) lane
        (event + interstageCycles network.source +
          FftDirectFamily.finalPathLatency network.direct env.direct lane) =
            some (event + interstageCycles network.source) ∧
      FftUnscrambler.originalEvent child.config
        (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
        time stream outputLane = some ⟨event + interstageCycles network.source +
          FftDirectFamily.finalPathLatency network.direct env.direct lane + interstageCycles network.source,
          stream, lane⟩ ∧
      (execute network env input time).data[stream * outputsPerStream network.source + outputLane]? =
        some (some ⟨FftUnscrambler.complexWidth child.config,
          word.bits % 2 ^ FftUnscrambler.complexWidth child.config⟩) := by
  have directStream : stream < FftDirectFamily.streamCount network.direct.source := by
    simpa only [network.directSource, directParameters, FftDirectFamily.streamCount, streamCount] using hs
  obtain ⟨word, numerical, frame, _⟩ := wrapper_direct_numeric_delivery network env input total sliceFit
    stream lane (event + interstageCycles network.source) directStream directLane
  obtain ⟨time, outputLane, targetBound, origin, payload⟩ :=
    synchronous_identity_event_delivery network env input synchronous finalFit enabled child
      constant mode stage (event + interstageCycles network.source +
        FftDirectFamily.finalPathLatency network.direct env.direct lane + interstageCycles network.source)
      stream lane hs hl
  refine ⟨time, outputLane, word, targetBound, numerical, frame, origin, ?_⟩
  simpa only [outputUnscramblerInput, clockPipe_delivery, completeDirectData,
    numerical, Option.map_some, Option.getD_some] using payload

end Casper.FftWidebandReal


namespace Casper.FftWidebandReal

private theorem async_eventAt_getElem (events : List Nat) (index : Nat) :
    BiRealUnscr4x.Controls.eventAt events index = events[index]? := by
  induction events generalizing index with
  | nil => cases index <;> rfl
  | cons head tail ih =>
      cases index with
      | zero => rfl
      | succ index => exact ih index

private theorem async_acceptedBefore_enabledPrefix (enable : Nat → Bool) (time : Nat) :
    Blocks.SquareTransposer.acceptedBefore enable time =
      BiRealUnscr4x.Controls.enabledPrefix enable time := by
  induction time with
  | zero => rfl
  | succ time ih =>
      rw [Blocks.SquareTransposer.acceptedBefore_succ,
        BiRealUnscr4x.Controls.enabledPrefix, ih]

private theorem async_previousClock_holdOrigin (depth : Nat) (enable : Nat → Bool)
    (time : Nat) :
    Blocks.SquareTransposer.previousClock depth enable time =
      BiRealUnscr4x.Controls.holdOrigin depth enable time := by
  cases depth with
  | zero => rfl
  | succ depth =>
      simp only [Blocks.SquareTransposer.previousClock, Nat.succ_ne_zero,
        ite_false, Nat.add_sub_cancel, BiRealUnscr4x.Controls.holdOrigin,
        async_acceptedBefore_enabledPrefix, async_eventAt_getElem]

private theorem async_previousClock_cofinal (depth : Nat) (enable : Nat → Bool)
    (service : BiRealUnscr4x.Progress.Eventually (fun time => enable time = true))
    (cutoff : Nat) :
    ∃ fill, ∀ time, fill ≤ time → ∃ event, cutoff ≤ event ∧
      Blocks.SquareTransposer.previousClock depth enable time = some event := by
  simpa only [BiRealUnscr4x.Progress.SomeEventually, BiRealUnscr4x.Progress.Eventually,
    async_previousClock_holdOrigin] using
    BiRealUnscr4x.Progress.holdOrigin_cofinal depth enable service cutoff

/-- A late transposer output selects a late input clock, even with arbitrary
counter resets. Both finite register banks are serviced by the actual enable
history; no desired transposer origin is assumed. -/
private theorem async_transposer_cofinal (n : Nat) (asynchronous : Bool)
    (enable sync : Nat → Bool)
    (service : BiRealUnscr4x.Progress.Eventually (fun time => enable time = true))
    (cutoff outputLane : Nat) :
    ∃ fill, ∀ time, fill ≤ time → ∃ event : Nat × Nat,
      cutoff ≤ event.1 ∧ event.2 < Blocks.SquareTransposer.laneCount n ∧
      Blocks.SquareTransposer.sourceOrigin n asynchronous enable sync time outputLane =
        some event := by
  have frontService : ∀ lane : Fin (Blocks.SquareTransposer.laneCount n),
      BiRealUnscr4x.Progress.Eventually (fun time => ∃ event, cutoff ≤ event ∧
        Blocks.SquareTransposer.previousClock lane.val enable time = some event) := by
    intro lane
    exact async_previousClock_cofinal lane.val enable service cutoff
  obtain ⟨frontFill, frontReady⟩ := BiRealUnscr4x.Progress.eventually_all_fin
    (Blocks.SquareTransposer.laneCount n)
    (fun lane time => ∃ event, cutoff ≤ event ∧
      Blocks.SquareTransposer.previousClock lane.val enable time = some event) frontService
  have backService : BiRealUnscr4x.Progress.Eventually (fun time =>
      Blocks.SquareTransposer.backService n asynchronous enable time = true) := by
    obtain ⟨start, after⟩ := service
    refine ⟨start + n, ?_⟩
    intro time ready
    cases asynchronous with
    | false => rfl
    | true =>
        simp only [Blocks.SquareTransposer.backService, ite_true,
          Blocks.SquareTransposer.outputService, ite_eq_right (show ¬time < n by omega)]
        exact after (time - n) (by omega)
  obtain ⟨fill, backReady⟩ := async_previousClock_cofinal
    (Blocks.SquareTransposer.laneCount n - 1 - outputLane)
    (Blocks.SquareTransposer.backService n asynchronous enable) backService (frontFill + n)
  refine ⟨fill, ?_⟩
  intro time ready
  obtain ⟨back, afterFront, backOrigin⟩ := backReady time ready
  let lane := Blocks.SquareTransposer.negResidue (Blocks.SquareTransposer.laneCount n)
    (outputLane + Blocks.SquareTransposer.negResidue (Blocks.SquareTransposer.laneCount n)
      (Blocks.SquareTransposer.epochCount enable sync (back - n)))
  have laneBound : lane < Blocks.SquareTransposer.laneCount n :=
    Blocks.SquareTransposer.negResidue_lt (Blocks.SquareTransposer.laneCount_pos n)
  obtain ⟨event, afterCutoff, frontOrigin⟩ :=
    frontReady (back - n) (by omega) ⟨lane, laneBound⟩
  refine ⟨(event, lane), afterCutoff, laneBound, ?_⟩
  simp only [Blocks.SquareTransposer.sourceOrigin, backOrigin, Option.bind_some,
    ite_eq_right (show ¬back < n by omega)]
  change (Blocks.SquareTransposer.previousClock lane enable (back - n)).map
    (fun source => (source, lane)) = some (event, lane)
  rw [frontOrigin]
  rfl

def outputEnableCycles (network : Network) (env : Environment network) : Nat :=
  inputCycles network.source + coreControlCycles
    (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core) +
  BiRealUnscr4x.validLatency network.real + interstageCycles network.source +
  FftDirectFamily.finalControlLatency network.direct env.direct + interstageCycles network.source

theorem asynchronous_output_input_enable_delivery (network : Network)
    (env : Environment network) (input : Nat → Input)
    (async : network.source.async = true) (event : Nat) :
    (outputUnscramblerInput network env (directTrace network env input)).enable
      (event + outputEnableCycles network env) = (input event).enable := by
  have directValid := asynchronous_direct_enable_delivery network env input async event
  have clock : event + outputEnableCycles network env =
      (event + inputCycles network.source + coreControlCycles
        (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core) +
        BiRealUnscr4x.validLatency network.real + interstageCycles network.source +
        FftDirectFamily.finalControlLatency network.direct env.direct) +
        interstageCycles network.source := by
    simp only [outputEnableCycles, Nat.add_assoc]
  simp only [outputUnscramblerInput, async, ite_true, clock, clockPipe_delivery,
    directValid, Option.getD_some]

/-- Eventual original input enable supplies the actual last child's enable.
All sync, payload, coefficient and shift histories remain arbitrary. -/
theorem asynchronous_output_input_service (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (service : InputService input) :
    BiRealUnscr4x.Progress.Eventually (fun time =>
      (outputUnscramblerInput network env (directTrace network env input)).enable time = true) := by
  obtain ⟨start, after⟩ := service
  refine ⟨start + outputEnableCycles network env, ?_⟩
  intro time ready
  have clock : time - outputEnableCycles network env + outputEnableCycles network env = time := by
    omega
  have delivered := asynchronous_output_input_enable_delivery network env input async
    (time - outputEnableCycles network env)
  rw [clock] at delivered
  exact delivered.trans (after _ (by omega))

private theorem async_final_reorder_service (child : FftUnscrambler.CircuitConfig)
    (input : FftUnscrambler.Input) (async : child.async = true)
    (service : BiRealUnscr4x.Progress.Eventually (fun time => input.enable time = true)) :
    BiRealUnscr4x.Progress.Eventually (fun time =>
      (FftUnscrambler.reorderInput child input time).en = true) := by
  obtain ⟨start, after⟩ := service
  refine ⟨start + child.logLanes, ?_⟩
  intro time ready
  rw [FftUnscrambler.intermediate_enable_exact]
  simp only [FftUnscrambler.intermediateEnable, FftUnscrambler.inputService, async, ite_true,
    Blocks.SquareTransposer.outputService, ite_eq_right (show ¬time < child.logLanes by omega)]
  exact after (time - child.logLanes) (by omega)

private theorem async_final_original_cofinal (child : FftUnscrambler.CircuitConfig)
    (input : FftUnscrambler.Input) (initial : Nat → ReorderFamily.LaneData)
    (async : child.async = true) (wellFormed : ReorderFamily.WellFormed child.reorder)
    (single : child.reorder.mode ≠ .doubleBuffer)
    (service : BiRealUnscr4x.Progress.Eventually (fun time => input.enable time = true))
    (cutoff : Nat) :
    ∃ fill, ∀ time, fill ≤ time → ∀ stream, ∀ lane : Fin (FftUnscrambler.laneCount child),
      ∃ event : FftUnscrambler.InputEvent,
        cutoff ≤ event.clock ∧ event.stream = stream ∧ event.lane < FftUnscrambler.laneCount child ∧
        FftUnscrambler.originalEvent child input initial time stream lane.val = some event ∧
        (FftUnscrambler.reorderAt child input initial time).valid = true := by
  have enabled : BiRealUnscr4x.Progress.Eventually (fun time =>
      FftUnscrambler.inputService child input time = true) := by
    simpa only [FftUnscrambler.inputService, async, ite_true] using service
  have lanes : ∀ lane : Fin (FftUnscrambler.laneCount child),
      BiRealUnscr4x.Progress.Eventually (fun time => ∃ event : Nat × Nat,
        cutoff ≤ event.1 ∧ event.2 < FftUnscrambler.laneCount child ∧
        FftUnscrambler.laneOrigin child input time lane.val = some event) := by
    intro lane
    have laneBound : lane.val < Blocks.SquareTransposer.laneCount child.logLanes := lane.isLt
    simpa only [BiRealUnscr4x.Progress.Eventually, FftUnscrambler.laneCount,
      FftUnscrambler.laneOrigin, FftUnscrambler.laneIndex,
      Nat.mod_eq_of_lt laneBound] using
      async_transposer_cofinal child.logLanes child.async
        (FftUnscrambler.inputService child input) input.sync enabled cutoff lane.val
  obtain ⟨laneFill, laneReady⟩ := BiRealUnscr4x.Progress.eventually_all_fin
    (FftUnscrambler.laneCount child)
    (fun lane time => ∃ event : Nat × Nat,
      cutoff ≤ event.1 ∧ event.2 < FftUnscrambler.laneCount child ∧
      FftUnscrambler.laneOrigin child input time lane.val = some event) lanes
  have reorderService := async_final_reorder_service child input async service
  obtain ⟨originFill, originReady⟩ := BiRealUnscr4x.Progress.reorder_cofinal_origin
    child.reorder wellFormed single (FftUnscrambler.reorderInput child input) initial
    reorderService laneFill
  obtain ⟨validFill, validReady⟩ := BiRealUnscr4x.Progress.reorder_valid_eventually
    child.reorder (FftUnscrambler.reorderInput child input) initial reorderService
  refine ⟨originFill + validFill, ?_⟩
  intro time ready stream lane
  obtain ⟨intermediate, late, origin⟩ := originReady time (by omega)
  obtain ⟨source, fresh, sourceBound, laneOrigin⟩ := laneReady intermediate late lane
  have produced : (FftUnscrambler.reorderAt child input initial time).origin = some intermediate := origin
  refine ⟨⟨source.1, stream, source.2⟩, fresh, rfl, sourceBound, ?_, validReady time (by omega)⟩
  simp only [FftUnscrambler.originalEvent, produced, Option.bind_some, laneOrigin, Option.map_some]

/-- Every sufficiently late asynchronous sorted output carries an identified
arbitrarily late input event of the actual final child, at its public port and
with true dvalid. This holds for identity, order-two and general single-buffer
drawings, with arbitrary sync/reset history. It asserts cofinal production;
it does not invent conservation of each event for defective reorder modes. -/
theorem asynchronous_reordered_original_production (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (service : InputService input)
    (finalFit : FinalOutputFits network) (enabled : effectiveUnscramble network.source = true)
    (child : OutputUnscrambler network.source)
    (stage : network.outputStage = .reordered enabled child) (cutoff : Nat) :
    ∃ fill, ∀ time, fill ≤ time → ∀ stream lane,
      stream < streamCount network.source → lane < outputsPerStream network.source →
      ∃ event : FftUnscrambler.InputEvent,
        cutoff ≤ event.clock ∧ event.stream = stream ∧ event.lane < outputsPerStream network.source ∧
        FftUnscrambler.originalEvent child.config
          (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
          time stream lane = some event ∧
        (execute network env input time).data[stream * outputsPerStream network.source + lane]? =
          some (some ⟨FftUnscrambler.complexWidth child.config,
            (outputUnscramblerInput network env (directTrace network env input)).data
              event.clock event.stream event.lane % 2 ^ FftUnscrambler.complexWidth child.config⟩) ∧
        (execute network env input time).valid = some (some true) := by
  have cAsync : child.config.async = true :=
    (output_child_dimensions network.source child).2.2.trans async
  have source := FftUnscrambler.resolved_family_source _ _ _ _ child.ready
  have wellFormed := ReorderFamily.resolve_wellFormed _ _ source.2.2.2
  obtain ⟨fill, produced⟩ := async_final_original_cofinal child.config
    (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
    cAsync wellFormed.1 source.2.2.1
    (asynchronous_output_input_service network env input async service) cutoff
  refine ⟨fill, ?_⟩
  intro time ready stream lane hs hl
  have bound : lane < FftUnscrambler.laneCount child.config := by
    rw [output_child_lane_count network.source child]
    exact hl
  obtain ⟨event, fresh, sameStream, sourceLane, identity, valid⟩ :=
    produced time ready stream ⟨lane, bound⟩
  refine ⟨event, fresh, sameStream, ?_, identity, ?_, ?_⟩
  · simpa only [output_child_lane_count network.source child] using sourceLane
  · have payload := (reordered_original_payload network env input finalFit enabled child stage
      time stream lane hs hl event identity).2
    simpa only [outputUnscramblerInput, clockPipe_history, completeDirectData] using payload
  · simp only [execute, execution, observe, stage, reorderedObservation,
      FftUnscrambler.runAt, FftUnscrambler.observe, cAsync, ite_true, valid, Option.map_some]

private theorem async_retained_direct_lane (network : Network) (lane : Nat)
    (bound : lane < outputsPerStream network.source) :
    lane < FftDirectFamily.laneCount network.direct.source := by
  have positive : 1 ≤ network.source.nInputs := network.sourceReady.2.1
  have exponent : network.source.nInputs.toNat = (network.source.nInputs.toNat - 1) + 1 := by omega
  have power : 2 ^ network.source.nInputs.toNat =
      2 ^ (network.source.nInputs.toNat - 1) * 2 := by
    conv_lhs => rw [exponent]
    rw [Nat.pow_succ]
  change lane < 2 ^ (logLanes network.source - 1) at bound
  simp only [FftDirectFamily.laneCount, FftDirectFamily.stageCount,
    network.directSource, directParameters]
  rw [power]
  dsimp only [logLanes] at bound
  omega

private theorem async_direct_numeric_eventually (network : Network) (env : Environment network)
    (input : Nat → Input) (total : FftDirectFamily.TotalNetwork network.direct)
    (sliceFit : DirectOutputFits network.direct.source) :
    ∃ fill, ∀ time, fill ≤ time → ∀ lane : Fin (outputsPerStream network.source),
      ∀ stream, stream < streamCount network.source → ∃ word,
        (directTrace network env input time).data stream lane.val = some word := by
  apply BiRealUnscr4x.Progress.eventually_all_fin
  intro lane
  refine ⟨FftDirectFamily.finalPathLatency network.direct env.direct lane.val, ?_⟩
  intro time ready stream hs
  have directStream : stream < FftDirectFamily.streamCount network.direct.source := by
    simpa only [network.directSource, directParameters, FftDirectFamily.streamCount,
      streamCount] using hs
  obtain ⟨word, numeric, _⟩ := wrapper_direct_numeric_delivery network env input total sliceFit stream lane.val
    (time - FftDirectFamily.finalPathLatency network.direct env.direct lane.val) directStream
    (async_retained_direct_lane network lane.val lane.isLt)
  have clock : time - FftDirectFamily.finalPathLatency network.direct env.direct lane.val +
      FftDirectFamily.finalPathLatency network.direct env.direct lane.val = time := by omega
  rw [clock] at numeric
  exact ⟨word, numeric⟩

/-- Async useful numerical operation reaches every public sorted port.
Every sufficiently late word is an actual earlier direct numerical word,
identified independently of payload equality; the completion branch is unused.
The sole traffic premise is eventual original input enable. -/
theorem asynchronous_reordered_numeric_production (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (service : InputService input)
    (total : FftDirectFamily.TotalNetwork network.direct)
    (sliceFit : DirectOutputFits network.direct.source)
    (finalFit : FinalOutputFits network) (enabled : effectiveUnscramble network.source = true)
    (child : OutputUnscrambler network.source)
    (stage : network.outputStage = .reordered enabled child) (cutoff : Nat) :
    ∃ fill, ∀ time, fill ≤ time → ∀ stream lane,
      stream < streamCount network.source → lane < outputsPerStream network.source →
      ∃ (event : FftUnscrambler.InputEvent) (word : PackedWord),
        cutoff ≤ event.clock - interstageCycles network.source ∧
        event.stream = stream ∧ event.lane < outputsPerStream network.source ∧
        FftUnscrambler.originalEvent child.config
          (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
          time stream lane = some event ∧
        (directTrace network env input (event.clock - interstageCycles network.source)).data
          event.stream event.lane = some word ∧
        (execute network env input time).data[stream * outputsPerStream network.source + lane]? =
          some (some ⟨FftUnscrambler.complexWidth child.config,
            word.bits % 2 ^ FftUnscrambler.complexWidth child.config⟩) ∧
        (execute network env input time).valid = some (some true) := by
  obtain ⟨numericFill, numerical⟩ := async_direct_numeric_eventually network env input total sliceFit
  obtain ⟨fill, produced⟩ := asynchronous_reordered_original_production network env input async service
    finalFit enabled child stage (numericFill + cutoff + interstageCycles network.source)
  refine ⟨fill, ?_⟩
  intro time ready stream lane hs hl
  obtain ⟨event, fresh, sameStream, sourceLane, identity, payload, valid⟩ :=
    produced time ready stream lane hs hl
  have sourceStream : event.stream < streamCount network.source := by
    rw [sameStream]
    exact hs
  obtain ⟨word, known⟩ := numerical (event.clock - interstageCycles network.source)
    (by omega) ⟨event.lane, sourceLane⟩ event.stream sourceStream
  refine ⟨event, word, by omega, sameStream, sourceLane, identity, known, ?_, valid⟩
  rw [payload]
  simp only [outputUnscramblerInput, clockPipe_history, clockHistory,
    ite_eq_left (show interstageCycles network.source ≤ event.clock by omega),
    completeDirectData, known, Option.map_some, Option.getD_some]

end Casper.FftWidebandReal


namespace Casper.FftWidebandReal

/-- The source does not assign the synchronous Constant value. Resolving it
to false prevents all final-child original events, so productive theorems
explicitly require true rather than silently repairing that vendor boundary. -/
theorem synchronous_false_constant_no_original_events
    (network : Network) (env : Environment network) (input : Nat → Input)
    (synchronous : network.source.async = false)
    (enabled : effectiveUnscramble network.source = true) (child : OutputUnscrambler network.source)
    (_stage : network.outputStage = .reordered enabled child)
    (constant : child.synchronousEnable = false) (time stream lane : Nat) :
    FftUnscrambler.originalEvent child.config
      (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
      time stream lane = none := by
  have resolved := FftUnscrambler.resolveCircuit_source _ _ _ _ child.ready
  have constantValue : child.config.synchronousEnable = false :=
    (congrArg FftUnscrambler.CircuitConfig.synchronousEnable resolved.2.2.2).trans constant
  exact FftUnscrambler.synchronous_false_constant_no_events child.config
    (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
    ((output_child_dimensions network.source child).2.2.trans synchronous)
    constantValue time stream lane

end Casper.FftWidebandReal


namespace Casper.FftWidebandReal

/-- The delivered field fits its real source bus and occupies exactly one
complex lane in the receiving direct entry packer. -/
def RealOutputFits (network : Network) : Prop :=
  (realOutputDivision network.source).width = FftDirectFamily.entryComponentWordWidth network.direct.source ∧
  ∀ group, group < groupCount network.source →
    Blocks.busExpandMixedOffset (realOutputDivisions network.source) group +
      (Blocks.busExpandMixedLane (realOutputDivisions network.source) group).width ≤
        network.real.mirror.totalWidth

theorem real_output_fits_of_total_width (network : Network)
    (fits : (Blocks.busExpandMixedWidths (realOutputDivisions network.source)).sum ≤
      network.real.mirror.totalWidth)
    (entry : (realOutputDivision network.source).width =
      FftDirectFamily.entryComponentWordWidth network.direct.source) : RealOutputFits network := by
  refine ⟨entry, ?_⟩
  intro group bound
  exact Nat.le_trans (Blocks.busExpand_offset_width_le (realOutputDivisions network.source) group
    (by simpa only [realOutputDivisions, List.length_replicate] using bound)) fits

private theorem real_output_division_at (network : Network) (group : Nat)
    (bound : group < groupCount network.source) :
    Blocks.busExpandMixedLane (realOutputDivisions network.source) group =
      realOutputDivision network.source := by
  simp [Blocks.busExpandMixedLane, realOutputDivisions, bound]

/-- Successful accepted real arithmetic and a fitting source division give an
actual numerical lane, with canonical unsigned metadata and bounded bits.
No desired lane value or presence condition is a premise. -/
theorem expanded_real_numerical_presence (network : Network) (env : Environment network)
    (input : Nat → Input) (fits : RealOutputFits network) (time lane : Nat)
    (bound : lane / 4 < groupCount network.source) :
    ∃ word, expandedRealWord network (realTrace network env input) time lane = some word ∧
      word.ty = (realOutputDivision network.source).ty ∧ word.bits < 2 ^ word.ty.w := by
  obtain ⟨bits, numerical, bounded⟩ := private_real_numerical_presence network env input
    ⟨lane % 4, Nat.mod_lt _ (by decide)⟩ time
  have bus : realOutputBus network (realTrace network env input) time (lane % 4) =
      some ⟨{ w := network.real.mirror.totalWidth }, bits⟩ := by
    simp only [realOutputBus, Nat.mod_mod, numerical]
  have division := real_output_division_at network (lane / 4) bound
  have kept : (Blocks.busExpandMixedLane (realOutputDivisions network.source) (lane / 4)).kind.kept = true := by
    rw [division]
    rfl
  have valid : (Blocks.busExpandMixedLane (realOutputDivisions network.source) (lane / 4)).Valid := by
    rw [division]
    exact real_division_valid network
  obtain ⟨word, present, specification⟩ := Blocks.busExpand_field_present
    (Blocks.busExpandMixedLane (realOutputDivisions network.source) (lane / 4))
    (Blocks.busExpandMixedOffset (realOutputDivisions network.source) (lane / 4))
    (⟨{ w := network.real.mirror.totalWidth }, bits⟩ : HW.TV) kept (fits.2 (lane / 4) bound)
  have metadata := Blocks.busExpand_field_metadata _ valid _ _ word specification
  refine ⟨word, ?_, ?_, metadata.2.2.2.2⟩
  · have exactSlice := expanded_lane_contract network (realTrace network env input) time lane bound
    rw [bus] at exactSlice
    exact exactSlice.trans present
  · rw [specification.1, division]

/-- Every generated direct input receives its actual expanded numerical word
after the exact source interstage delay. The real completion function is
unused on this configuration class, independently of its chosen values. -/
theorem real_to_direct_numerical_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (fits : RealOutputFits network) (time stream lane : Nat)
    (streamBound : stream < streamCount network.source)
    (laneBound : lane < lanesPerStream network.source) :
    ∃ word,
      expandedRealWord network (realTrace network env input) time
        (stream * lanesPerStream network.source + lane) = some word ∧
      (directInput network env input (realTrace network env input)
        (time + interstageCycles network.source)).data stream lane = word.bits ∧
      word.ty = (realOutputDivision network.source).ty ∧
      word.ty.w = FftDirectFamily.entryComponentWordWidth network.direct.source ∧
      word.bits < 2 ^ word.ty.w := by
  have groupBound := input_group_index_bound network.source network.sourceReady
    stream lane streamBound laneBound
  obtain ⟨word, present, metadata, bounded⟩ := expanded_real_numerical_presence
    network env input fits time (stream * lanesPerStream network.source + lane) groupBound
  exact ⟨word, present,
    real_to_direct_known_delivery network env input time stream lane word present, metadata,
    (congrArg HW.Ty.w metadata).trans fits.1, bounded⟩

/-! Child guarantees are instantiated at the resolved networks. The direct
stage and group hypotheses select only butterflies present in this drawing. -/

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_phase (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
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
  FftDirectFamily.cell_delegated_phase network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_wide_rom (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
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
  FftDirectFamily.cell_delegated_wide_rom network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_resolved_rounding_flag (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) (input : ButterflyDirectFamily.PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : cv.lanes = pre ++ l :: post),
    (ButterflyDirectFamily.numericConvert cv input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (ComplexConvert.signedDecode l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut) :=
  FftDirectFamily.cell_resolved_rounding_flag network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_general_widths (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = true) (u : ButterflyDirectFamily.Input),
    let x := ButterflyDirectFamily.generalInputs (fun _ => u) 0
    let carrier := (packedInput g.source x).bits
    let side := carrier % 2 ^ sideWidth g.source
    g.source.dataWidth = (ButterflyDirectFamily.outputBusWidth c.source).toNat ∧
    (preSplit g.source).widths = .row [ButterflyDirectFamily.outputBusWidth c.source,
      ButterflyDirectFamily.outputBusWidth c.source + 1 + if c.source.async then 1 else 0] ∧
    (postSplit g.source).widths = .row
      ([1, ButterflyDirectFamily.outputBusWidth c.source] ++ if c.source.async then [1] else []) ∧
    (carrier / 2 ^ sideWidth g.source) % 2 ^ g.source.dataWidth = u.bi % 2 ^ g.source.dataWidth ∧
    unpackAi g.source side = u.ai % 2 ^ g.source.dataWidth ∧
    unpackSync g.source side = u.sync ∧
    (c.source.async = true → unpackEnable side = u.enable) :=
  FftDirectFamily.cell_delegated_general_widths network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_fixed_banks_counted (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (hf : c.source.floating = false),
    (controlTailCycles c : Int) = effectiveAddLatency c.source +
      2 * max 0 c.source.addPipeLatency + muxLatency c.source + c.source.convLatency ∧
    controlTailCycles c = dataTailCycles c :=
  FftDirectFamily.cell_fixed_banks_counted network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_oscillator_format (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (o : CoeffGenFamily.OscConfig)
    (ho : g.coefficient = .oscillator o) (hf : c.source.floating = true)
    (data : CoeffGenFamily.ResolvedData) (input : Nat → ButterflyDirectFamily.Input) (t : Nat),
    let p := g.coefficient.source
    let u := ButterflyDirectFamily.generalInputs input
    let clk := CoeffGenFamily.oscillatorClock o data
    let raw := (CoeffGenFamily.oscillatorTrace o data g.source.miscWidth
      (coefficientInput g.source u) (t + clk.outputLatency)).coeff
    let encode := fun code => Blocks.CosinFamily.fixedToFloat clk.nBits
        ((clk.nBits : Int) - 1) o.outputExpWidth o.outputFracWidth
        (FeedbackOsc.unsigned clk.nBits code).toNat
    let out := coefficientTrace g data u (t + coefficientLatency g data)
    o.extraConvertLatency = c.source.convLatency.toNat ∧
    out.misc = some (packedInput g.source (u t)).bits ∧
    ∃ w, out.coefficient = some w ∧ w.format = CoeffGenFamily.selectedFormat p ∧
      w.binaryPoint = 0 ∧ w.componentWidth = (CoeffGenFamily.effectiveWidth p).toNat ∧
      w.realOrigin = some t ∧ w.imaginaryOrigin = some t ∧
      w.realBits = encode raw.re ∧ w.imaginaryBits = encode raw.im :=
  FftDirectFamily.cell_delegated_oscillator_format network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_stage_widths (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (s : TwiddleStage2.Config)
    (hs : c.twiddle = .stageTwo s) (hf : c.source.floating = true),
    let w := outputComponentWidth c.source
    (s.widthTail + 1 : Int) = w ∧
    (mungeArgs s.lanes (componentWidth s.raw) false).lookup "div_size" =
      some (.vector (List.replicate (2*s.lanes) w)) ∧
    (mungeArgs s.lanes (componentWidth s.raw) true).lookup "div_size" =
      some (.vector (List.replicate (2*s.lanes) w)) ∧
    (negateArgs s.raw).lookup "n_bits_in" = some (.vector (List.replicate s.lanes w)) ∧
    (negateArgs s.raw).lookup "n_vectors" = some (.scalar s.raw.nInputs) ∧
    (parentParams s.raw).lookup "bus_expand" =
      some [("mode", .text "divisions of equal size"), ("outputNum", .scalar 2),
        ("outputWidth", .scalar (w*s.raw.nInputs)), ("outputBinaryPt", .scalar 0),
        ("outputArithmeticType", .scalar 0)] :=
  FftDirectFamily.cell_delegated_stage_widths network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_converter_popups (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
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
  FftDirectFamily.cell_delegated_converter_popups network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_general_error (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g)
    (he : c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error"),
    g.overflowCode = 2 ∧
    (c.source.floating = true → g.multiplier.parameters.overflow = .scalar 2) ∧
    (c.source.floating = false →
      ∃ v, g.converter = some v ∧
        (converterParameters g.source g.rounding 2).resolve = .ok (.circuit v)) :=
  FftDirectFamily.cell_delegated_general_error network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_generated_dsp48_adders (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (h : c.source.dsp48Adders = true),
    c.plus.implementation = "DSP48 core" ∧ c.minus.implementation = "DSP48 core" ∧
    c.plus.latency = 2 ∧ c.minus.latency = 2 :=
  FftDirectFamily.cell_generated_dsp48_adders network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_resolved_error_and_round_even (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) (l : BusConvertFamily.LaneConfig) (hl : l ∈ cv.lanes),
    (c.source.overflow = "Error" ∨ c.source.overflow = "Flag as error" → l.overflow = .error) ∧
    (c.source.quantization = "Round  (unbiased: Even Values)" → l.quantization = .roundEven) :=
  FftDirectFamily.cell_resolved_error_and_round_even network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_even_selector (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = true)
    (hq : c.source.quantization = "Round  (unbiased: Even Values)"),
    let m := g.multiplier.parameters
    m.quantization = .scalar 2 ∧
    ∀ i < c.source.nInputs.toNat,
      BusMultFamily.quantToken
        ((BusMultFamily.fpCmultLabels m.quantization c.source.nInputs.toNat).linear i) =
          some .roundEven :=
  FftDirectFamily.cell_delegated_even_selector network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_post_pipeline (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g),
    (postPipelineLatency g.source : Int) = max 0 c.source.addPipeLatency ∧
    g.multiplier.miscDelay = some g.multiplier.dataDelay ∧
    postMultiplierLatency g = c.source.addPipeLatency.toNat + conversionLatency g ∧
    (0 < c.source.addPipeLatency →
      TwiddleGeneralFamily.wire .multiplier 1 .productPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g) ∧
      TwiddleGeneralFamily.wire .multiplier 2 .miscPipeline 1 ∈ TwiddleGeneralFamily.generatedWires (.general g)) :=
  FftDirectFamily.cell_delegated_post_pipeline network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_redraw (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (g : TwiddleGeneralFamily.Config)
    (hg : c.twiddle = .general g) (hf : c.source.floating = false)
    (old : BusMultFamily.Params),
    let m := redrawMultiplierParameters old g.source g.rounding g.overflowCode
    m = g.multiplier.parameters ∧ m.floatingPoint = false ∧ m.inputVecA = 1 ∧ m.inputVecB = 1 ∧
    m.pipelineCmultEn = pipelineMultEnabled g.source ∧
    m.pipelineLatency = effectiveMultPipeLatency g.source :=
  FftDirectFamily.cell_delegated_redraw network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_floating_zero_driver (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (hf : c.source.floating = true)
    (data : TwiddleEnvironment c.twiddle) (input : Nat → ButterflyDirectFamily.Input) (t : Nat),
    ⟨.zero, 1, .overflowOut, 1⟩ ∈ (compileCircuit c).wires ∧
    (ButterflyDirectFamily.execute c data input t).overflow = some ⟨c.source.nInputs.toNat, 0⟩ :=
  FftDirectFamily.cell_floating_zero_driver network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_oscillator_feasible (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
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
  FftDirectFamily.cell_delegated_oscillator_feasible network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_shared_memory (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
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
  FftDirectFamily.cell_delegated_shared_memory network.direct stage group hstage hgroup

open Casper.BusConvertFamily CoeffGenFamily TwiddleStage2 TwiddleGeneralFamily ButterflyDirectFamily in
theorem direct_cell_delegated_stage_delay (network : Network) (stage group : Nat)
    (hstage : stage < FftDirectFamily.stageCount network.direct.source) (hgroup : group < 2 ^ stage) :
    let c := network.direct.child stage group
    c.source = FftDirectFamily.stageParameters network.direct.source stage group ∧
    ∀ (s : TwiddleStage2.Config)
    (hs : c.twiddle = .stageTwo s) (input : Nat → ButterflyDirectFamily.Input) (t : Nat),
    (s.total : Int) = c.source.bramLatency +
      (c.source.multLatency + c.source.convLatency + effectiveAddLatency c.source) ∧
    (negateArgs s.raw).lookup "csp_latency" = some (.scalar (1 + c.source.convLatency)) ∧
    TwiddleStage2.execute s (stageHistory s input) (t + s.total) =
      deliveredCycle s (stageHistory s input) t :=
  FftDirectFamily.cell_delegated_stage_delay network.direct stage group hstage hgroup

theorem direct_network_final_width (n : Network) (g : Nat) (hg : g < 2 ^ (FftDirectFamily.stageCount n.direct.source - 1)) :
    ButterflyDirectFamily.publicBusWidth (n.direct.child (FftDirectFamily.stageCount n.direct.source - 1) g) =
      FftDirectFamily.streamCount n.direct.source * FftDirectFamily.finalWordWidth n.direct.source :=
  FftDirectFamily.network_final_width n.direct g hg

theorem direct_network_split_width (n : Network) (i g : Nat)
    (hi : i < FftDirectFamily.stageCount n.direct.source) (hg : g < 2 ^ i) :
    ButterflyDirectFamily.publicBusWidth (n.direct.child i g) = 2 * FftDirectFamily.intermediateHalfWidth n.direct.source i :=
  FftDirectFamily.network_split_width n.direct i g hi hg

theorem direct_source_serialization_exact (network : Network)
    (stage s : Nat) (hi : stage < FftDirectFamily.stageCount network.direct.source) (hs : s ≤ FftDirectFamily.streamCount network.direct.source) :
    Nat.ofDigitChars 10 (FftDirectFamily.widthText (FftDirectFamily.finalWordWidth network.direct.source)) 0 = FftDirectFamily.finalWordWidth network.direct.source ∧
    s * FftDirectFamily.finalWordWidth network.direct.source < 2 ^ 53 ∧
    Nat.ofDigitChars 10 (FftDirectFamily.widthText (FftDirectFamily.intermediateHalfWidth network.direct.source stage)) 0 =
      FftDirectFamily.intermediateHalfWidth network.direct.source stage ∧
    2 * FftDirectFamily.intermediateHalfWidth network.direct.source stage < 2 ^ 53 :=
  FftDirectFamily.source_serialization_exact network.direct.source network.direct.sourceReady stage s hi hs

open Casper.BiRealUnscr4x Casper.Blocks.HilbertFamily in
theorem real_front_reorder_latencies_aligned (network : Network) :
    Casper.ReorderFamily.outputDelay network.real.even = Casper.ReorderFamily.outputDelay network.real.odd :=
  BiRealUnscr4x.front_reorder_latencies_aligned network.real

open Casper.BiRealUnscr4x Casper.Blocks.HilbertFamily in
theorem real_generated_fixed_packed_contract (network : Network) (a b : Nat)
    (hm : network.real.hilbert.mode = .fixed) :
    GraphNode.hilbert0 ∈ (generatedGraph network.real).nodes ∧
    GraphNode.hilbert1 ∈ (generatedGraph network.real).nodes ∧
    generatedHilbert network.real.raw .hilbert0 = some (hilbertRaw network.real.raw) ∧
    generatedHilbert network.real.raw .hilbert1 = some (hilbertRaw network.real.raw) ∧
    FixedContract (halfRange (network.real.hilbert.width - 1))
      (fixedFrame network.real.hilbert.lanes network.real.hilbert.width a b)
      ⟨fixedBus network.real.hilbert.lanes network.real.hilbert.width (hilbertPair network.real.hilbert a b).1,
       fixedBus network.real.hilbert.lanes network.real.hilbert.width (hilbertPair network.real.hilbert a b).2⟩ :=
  BiRealUnscr4x.generated_fixed_packed_contract network.real a b hm

open Casper.BiRealUnscr4x Casper.Blocks.HilbertFamily in
theorem real_generated_floating_packed_contract (network : Network) (a b : Nat)
    (hm : network.real.hilbert.mode ≠ .fixed) :
    GraphNode.hilbert0 ∈ (generatedGraph network.real).nodes ∧
    GraphNode.hilbert1 ∈ (generatedGraph network.real).nodes ∧
    generatedHilbert network.real.raw .hilbert0 = some (hilbertRaw network.real.raw) ∧
    generatedHilbert network.real.raw .hilbert1 = some (hilbertRaw network.real.raw) ∧
    FloatingPackedContract network.real.hilbert a b (hilbertPair network.real.hilbert a b) :=
  BiRealUnscr4x.generated_floating_packed_contract network.real a b hm

open Casper.BiRealUnscr4x Casper.Blocks.HilbertFamily in
theorem real_generated_sync_data_alignment (network : Network) :
    GraphNode.d2 ∈ (generatedGraph network.real).nodes ∧
    generatedLatency network.real.raw .d2 = some
      ((childLatency network.real : Int) + 1 + if asynchronous network.real.raw then 1 else 0) :=
  BiRealUnscr4x.generated_sync_data_alignment network.real

open Casper.BiRealUnscr4x Casper.Blocks.HilbertFamily in
theorem real_parent_bram_obligation (network : Network) (hu : usesBram network.real.raw = true) :
    Casper.DelayBram.HasOutput (halfBramConfig network.real) :=
  BiRealUnscr4x.parent_bram_obligation network.real hu

open Casper.BiRealUnscr4x Casper.Blocks.HilbertFamily in
theorem real_bram_latency_forwarded (p : Parameters) :
    delayBramLatency (realParameters p) = (realParameters p).bramLatency :=
  BiRealUnscr4x.bram_latency_forwarded (realParameters p)

open Casper.BiRealUnscr4x Casper.Blocks.HilbertFamily in
theorem real_normalized_mirror_parameters (p : Parameters) :
    (mirrorRaw (realParameters p)).binPtIn = effectivePoint (realParameters p) ∧
    (mirrorRaw (realParameters p)).inputBitwidth = effectiveWidth (realParameters p) ∧
    (mirrorRaw (realParameters p)).expWidth = normalizedExp (realParameters p) ∧
    (mirrorRaw (realParameters p)).fracWidth = normalizedFrac (realParameters p) :=
  BiRealUnscr4x.normalized_mirror_parameters (realParameters p)

open Casper.Blocks Casper.Blocks.BiplexCoreFamily in
theorem core_resolved_ram_layout (network : Network) (stage : StageConfig)
    (_inGraph : stage ∈ network.core.stages)
    (h : FftStageNFamily.effectiveBram stage.source = true) :
    0 < FftStageNFamily.stageGap stage.source ∧
    (∃ width, FftStageNFamily.selectedLayout stage.source = some width) ∧
    (FftStageNFamily.delayDepth stage.source ≤ 131072 →
      FftStageNFamily.dataPathWidth stage.source ≤ 7344) :=
  Blocks.BiplexCoreFamily.resolved_ram_layout stage h

open Casper.Blocks Casper.Blocks.BiplexCoreFamily in
theorem core_resolved_float_buffers (network : Network) (stage : StageConfig)
    (h : stage ∈ network.core.stages) (hf : network.core.source.floating = true) :
    stage.source.inputBitWidth = inputWidth network.core.source ∧
    stage.source.binPtIn = 0 ∧ stage.source.bitgrowth = false ∧
    FftStageNFamily.dataPathWidth stage.source = inputWidth network.core.source * network.core.source.nInputs * 2 ∧
    stage.butterfly.source.inputBitWidth = inputWidth network.core.source :=
  Blocks.BiplexCoreFamily.resolved_float_buffers network.core stage h hf

open Casper.Blocks Casper.Blocks.BiplexCoreFamily in
theorem core_ready_stage_bram (p : Parameters) (index : Nat) (stage : StageConfig)
    (ready : ReadyAt (coreParameters p) index stage) :
    FftStageNFamily.effectiveBram stage.source = true ↔
      1 ≤ (coreParameters p).bramLatency ∧ stageGap (coreParameters p) index > (coreParameters p).delaysBitLimit ∧
        (coreParameters p).bramLatency < (2 ^ (stageGap (coreParameters p) index).toNat : Nat) :=
  Blocks.BiplexCoreFamily.ready_stage_bram (coreParameters p) index stage ready

open Casper.Blocks Casper.Blocks.BiplexCoreFamily in
theorem core_fixed_cap_rejected (p : Parameters)
    (hn : ¬ ((coreParameters p).nInputs = 0 ∨ (coreParameters p).fftSize = 0)) (hs : 2 ≤ (coreParameters p).fftSize)
    (hf : (coreParameters p).floating = false) (hg : (coreParameters p).bitgrowth = true)
    (hw : (coreParameters p).maxBits < (coreParameters p).inputBitWidth) :
    resolve (coreParameters p) = .sourceFailure 0 .maxBitsBelowInput :=
  Blocks.BiplexCoreFamily.fixed_cap_rejected (coreParameters p) hn hs hf hg hw

open Casper.FftUnscrambler in
theorem final_inherited_barrel_names_collision_free (i j k l : Nat) :
    Casper.Blocks.SquareTransposer.muxName i j =
      Casper.Blocks.SquareTransposer.muxName k l ↔ i = k ∧ j = l :=
  FftUnscrambler.inherited_barrel_names_collision_free i j k l

open Casper.FftUnscrambler in
theorem final_payloadName_injective (streams lanes : Nat) (stem : String)
    (hstem : '_' ∉ stem.toList)
    (s1 l1 s2 l2 : Nat) (hs1 : s1 < streams) (hl1 : l1 < lanes)
    (hs2 : s2 < streams) (hl2 : l2 < lanes)
    (heq : payloadName streams lanes stem s1 l1 = payloadName streams lanes stem s2 l2) :
    s1 = s2 ∧ l1 = l2 :=
  FftUnscrambler.payloadName_injective streams lanes stem hstem s1 l1 s2 l2 hs1 hl1 hs2 hl2 heq

/-- The resolved key retains the typed order/shape metadata of the argument
list, expressed as an opaque sequence. Selectors record the value after the
17-digit roundtrip on the stated finite double domain. -/
structure Snapshot where
  version : Nat
  blockVersion : Nat
  drawVersion : Nat
  request : Parameters
  argumentMetadata : List String
  selectors : List Rat × List Rat
  deriving DecidableEq

def snapshot (p : Parameters) (tags : List String) : Snapshot :=
  ⟨3, 1, 4, p, tags, p.multSpec, p.shiftSchedule⟩

def cacheHit (p : Parameters) (tags : List String) (stored : Option Snapshot)
    (liveHashEqual : Bool) : Bool :=
  liveHashEqual && decide (stored = some (snapshot p tags))

theorem only_exact_cache_hit (p : Parameters) (tags : List String) (s : Option Snapshot) (h : Bool) :
    cacheHit p tags s h = true ↔ h = true ∧ s = some (snapshot p tags) := by
  simp [cacheHit]

theorem changed_selectors_miss (p : Parameters) (tags : List String) (s : Snapshot)
    (h : Bool) (diff : s.selectors ≠ (p.multSpec, p.shiftSchedule)) :
    cacheHit p tags (some s) h = false := by
  have ne : s ≠ snapshot p tags := fun e => diff (congrArg Snapshot.selectors e)
  simp [cacheHit, ne]

theorem cached_parent_guard (p : Parameters) (tags : List String) (s : Option Snapshot) (h : Bool)
    (ready : ReadyForChildren p) :
    buildRequest { activeContext p with sameState := cacheHit p tags s h } p =
      if cacheHit p tags s h then .preserved .unchanged else .planned (requestedPlan p) := by
  cases hit : cacheHit p tags s h
  · exact ready_build_request p ready
  · rcases ready with ⟨hs, hp, hk, mult, hu, _⟩
    have hl : 0 < p.fftSize := by unfold biplexStages at hk; omega
    simp [buildRequest, activeContext, checkGeometry, Int.ne_of_gt hl,
      Int.not_le.mpr hl, Int.not_le.mpr hs, Int.not_lt.mpr hp, Int.not_lt.mpr hk,
      mult, hu]

abbrev Probe := Blocks.FftStageNFamily.ChildProbe
abbrev Edit := Blocks.FftStageNFamily.ChildAction

/-- A matching link still tests its own state. Forced reuse of a wrong
link receives a parameter update but entails no numerical guarantees. -/
def edit (q : Probe) : Edit :=
  if q.directCount = 0 then .create
  else if 1 < q.directCount then .reject
  else if !q.libraryMatch then (if q.forceReuse then .forcedStale else .replace)
  else if q.childHit then .retain else .redraw

def delegatedEdit (outer : Edit) (child : Probe) : Edit :=
  match outer with
  | .create | .replace => .create
  | .redraw => edit child
  | _ => .skip

def childEdits (p : Parameters) (parentHit : Bool) (wrapper core real direct output : Probe) :
    Edit × Edit × Edit × Edit × Edit :=
  let w : Edit := if parentHit then .skip else edit wrapper
  (w, delegatedEdit w core, delegatedEdit w real,
    if parentHit then .skip else edit direct,
    if parentHit then .skip else if effectiveUnscramble p then edit output else .clear)

theorem parent_hit_skips_all (p : Parameters) (a b c d e : Probe) :
    childEdits p true a b c d e = (.skip, .skip, .skip, .skip, .skip) := rfl

theorem independent_private_edits (p : Parameters) (w b r d u : Probe)
    (hw : edit w = .redraw) :
    childEdits p false w b r d u =
      (.redraw, edit b, edit r, edit d, if effectiveUnscramble p then edit u else .clear) := by
  simp [childEdits, hw, delegatedEdit]

theorem child_cache_paths (q : Probe) :
    delegatedEdit .create q = .create ∧ delegatedEdit .replace q = .create ∧
    delegatedEdit .retain q = .skip ∧ delegatedEdit .forcedStale q = .skip ∧
    delegatedEdit .redraw q =
      if q.directCount = 0 then .create else if 1 < q.directCount then .reject
      else if q.libraryMatch then (if q.childHit then .retain else .redraw)
      else if q.forceReuse then .forcedStale else .replace := by
  cases h : q.libraryMatch <;> simp [delegatedEdit, edit, h]

/-- A legacy block needs preparation only if the new drawing uses it.
The opaque signal payload represents the name and writable settings.
Comment modes are carried through the upgrade even for commented children. -/
abbrev SignalSettings := String × List (String × String)
abbrev Signals := String → Option SignalSettings

structure PipelineSite where
  oldLatencyField : Bool
  newLatencyField : Bool
  commentMode : String

def pipelineSites (p : Parameters) : List (String × Nat) :=
  let lanes := List.range (inputLaneCount p)
  let ins := ["in_del_sync_4x", "in_del_shift_4x"] ++
    lanes.map (fun i => "in_del_4x_pol" ++ toString i) ++
    (if p.async then ["in_del_en_4x"] else [])
  let outs := ["del_sync_4x"] ++ lanes.map (fun i => "del_4x_pol" ++ toString i) ++
    (if effectiveUnscramble p then ["fft_direct_sync_delay"] ++
      (List.range (streamCount p)).flatMap (fun s =>
        (List.range (outputsPerStream p)).map (outputDelayName p s)) else []) ++
    (if p.async then ["out_del_en_4x"] ++ (if effectiveUnscramble p then
      ["fft_direct_dvalid_delay"] else []) else [])
  ins.map (fun name => (name, inputCycles p)) ++ outs.map (fun name => (name, interstageCycles p))

def upgrade (existing : String → Option PipelineSite) (requested : String × Nat) :
    Option (String × Nat × String) := do
  let site ← existing requested.1
  if site.oldLatencyField && !site.newLatencyField then
    some (requested.1, requested.2, site.commentMode)
  else none

def prepared (p : Parameters) (old : String → Option PipelineSite) :=
  (pipelineSites p).filterMap (upgrade old)

theorem prepared_legacy_exact (p : Parameters) (old : String → Option PipelineSite)
    (name : String) (depth : Nat) (mode : String) :
    (name, depth, mode) ∈ prepared p old ↔
      (name, depth) ∈ pipelineSites p ∧
      ∃ site, old name = some site ∧ site.oldLatencyField = true ∧
        site.newLatencyField = false ∧ site.commentMode = mode := by
  rw [prepared, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n, d⟩, hm, hs⟩
    cases h : old n with
    | none => simp [upgrade, h] at hs
    | some site =>
      simp [upgrade, h] at hs
      rcases hs with ⟨hl, rfl, rfl, rfl⟩
      exact ⟨hm, site, h, hl.1, hl.2, rfl⟩
  · rintro ⟨hm, site, hs, yes, no, rfl⟩
    exact ⟨(name, depth), hm, by simp [upgrade, hs, yes, no]⟩

structure Canvas where
  valid : Option Snapshot
  pending : Option Signals
  existing : Signals
  wiring : List Wire

def savedSignals (c : Canvas) := c.pending.getD c.existing

def invalidate (c : Canvas) : Canvas :=
  ⟨none, some (savedSignals c), c.existing, []⟩

def restoreSignals (p : Parameters) (old : Signals) : Signals :=
  fun n => if n ∈ (pipelineSites p).map Prod.fst then old n else none

/-- State on unsuccessful preparation, failure after invalidating UserData,
or successful restoration. A partial drawing has no certified cache key. -/
def redraw (p : Parameters) (tags : List String) (c : Canvas)
    (prepOK restoreOK : Bool) (partialWires : List Wire) : Canvas :=
  if !prepOK then c
  else if !restoreOK then { invalidate c with wiring := partialWires }
  else ⟨some (snapshot p tags), none, restoreSignals p (savedSignals c), generatedWires p⟩

theorem preflight_failure_untouched (p : Parameters) (tags : List String) (c : Canvas)
    (done : Bool) (w : List Wire) : redraw p tags c false done w = c := rfl

theorem failed_redraw_preserves_retry (p : Parameters) (tags : List String) (c : Canvas)
    (w : List Wire) :
    let failed := redraw p tags c true false w
    failed.valid = none ∧ failed.pending = some (savedSignals c) ∧ savedSignals failed = savedSignals c :=
  ⟨rfl, rfl, rfl⟩

theorem retry_restores_old_signals (p q : Parameters) (tags : List String) (c : Canvas)
    (w : List Wire) (n : String) (used : n ∈ (pipelineSites q).map Prod.fst) :
    let final := redraw q tags (redraw p tags c true false w) true true []
    final.valid = some (snapshot q tags) ∧ final.pending = none ∧
    final.wiring = requiredParentWires q ∧ final.existing n = savedSignals c n :=
  ⟨rfl, rfl, all_parent_wires q, ite_eq_left used⟩

theorem retained_input_and_output (p : Parameters) (k s n : Nat) (hold : n < k) :
    FftDirectFamily.rebindPort (directParameters p) "in" k (s * k + n) =
      (if s < streamCount p ∧ n < lanesPerStream p then
        some (s * lanesPerStream p + n, inputName p s n) else none) ∧
    FftDirectFamily.rebindPort (outputPortParameters p) "out" k (s * k + n) =
      (if s < streamCount p ∧ n < outputsPerStream p then
        some (s * outputsPerStream p + n, outputName p s n) else none) := by
  have hw : FftDirectFamily.laneCount (outputPortParameters p) = outputsPerStream p := by
    simp [FftDirectFamily.laneCount, FftDirectFamily.stageCount, outputPortParameters,
      outputsPerStream, logLanes]
  refine ⟨FftDirectFamily.retained_port_identity _ _ _ _ _ hold, ?_⟩
  rw [FftDirectFamily.retained_port_identity _ _ _ _ _ hold, hw]
  rfl

/-- No binary64 intermediate can turn an out-of-range post-buffer delay into
an executable child. This test is at the actual reorder plan boundary. -/
theorem reorder_post_delay_guard (raw : ReorderFamily.RawConfig) (order : Nat)
    (high : (ReorderFamily.makeRawPlan raw order).sidebandDelayExpr >
      ReorderFamily.maxDelay) :
    ReorderFamily.afterOrder raw order = .sourceError .pipelineOverflow := by
  simp [ReorderFamily.afterOrder, high]

theorem floating_bus_preserved (p : Parameters) (f : p.floating = true) :
    BiRealUnscr4x.effectiveWidth (realParameters p) = effectiveInputWidth p ∧
    (realOutputDivision p).width = (2 * effectiveInputWidth p).toNat ∧
    (realOutputDivision p).width = FftDirectFamily.entryComponentWordWidth (directParameters p) ∧
    (coreParameters p).bitgrowth = false ∧ (directParameters p).bitgrowth = false := by
  by_cases custom : p.floatSelection = 2 <;>
    simp [BiRealUnscr4x.effectiveWidth, BiRealUnscr4x.normalizedExp, BiRealUnscr4x.normalizedFrac,
      FftDirectFamily.entryComponentWordWidth, FftDirectFamily.effectiveInputWidth,
      FftDirectFamily.exponentWidth, FftDirectFamily.fractionWidth, effectiveInputWidth,
      realOutputDivision, coreParameters, directParameters, realParameters, biplexWidth,
      effectiveGrowth, selectedFloatType, selectedExpWidth, selectedFracWidth, f, custom]

end Casper.FftWidebandReal

namespace Casper.FftWidebandReal
namespace Simulink
open Casper.Simulink

variable (n : Network) (env : Environment n)

def inputs : Ports :=
  join (bus (Grid (streamCount n.source) (lanesPerStream n.source)) (packed ((effectiveInputWidth n.source).toNat)))
    (join (single (unsignedTy n.source.fftSize.toNat))
      (bus (PLift (n.source.async = true)) flagTy))

def outputs : Ports :=
  let w := if effectiveUnscramble n.source then finalSlotWidth n.source
           else directOutputWidth n.direct.source
  join (bus (Grid (streamCount n.source) (outputsPerStream n.source)) (packed w))
    (join (single (packed (streamCount n.source)))
      (bus (PLift (n.source.async = true)) flagTy))

def encode (x : Casper.Simulink.Stream (inputs n)) (t : Nat) : Input :=
  { data := gridAt (m := streamCount n.source) (n := lanesPerStream n.source)
      (w := (effectiveInputWidth n.source).toNat) ⟨fun j => (x t).data (.inl j), (x t).sync⟩
    sync := (x t).sync
    shift := ((x t).data (.inr (.inl ()))).toNat
    enable := if h : n.source.async then (x t).data (.inr (.inr ⟨h⟩)) != 0 else true }

def decode (y : Output) : PortFrame (outputs n) :=
  let bits := fun z : Option ButterflyDirectFamily.PackedWord => (z.map (·.bits)).getD 0
  ⟨fun i => BitVec.ofNat _ (Sum.elim
    (fun j : Grid (streamCount n.source) (outputsPerStream n.source) => bits (y.data[j.1.val * outputsPerStream n.source + j.2.val]?.join))
    (Sum.elim (fun _ => bits y.overflow) (fun _ => (y.valid.join.getD false).toNat)) i),
    y.sync.getD false⟩

def block : SimulinkBlock (inputs n) (outputs n) :=
  ⟨fun x => decode n ∘ execute n env (encode n x)⟩

theorem spec (x : Casper.Simulink.Stream (inputs n)) :
    ∃ y, FamilyContract n env (encode n x) y ∧ (block n env).run x = decode n ∘ y :=
  ⟨_, family_contract n env (encode n x), rfl⟩

end Simulink
end Casper.FftWidebandReal
