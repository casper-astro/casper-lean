import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.FftBiplexFamilyConfig
import CasperLean.Blocks.BiplexCoreFamilyContract
import CasperLean.Blocks.BiplexCplxUnscramblerFamilyStorageAligned
import CasperLean.Blocks.BusCreateComplete
import CasperLean.Blocks.BusExpandEqualRunProofs
import CasperLean.Blocks.BusExpandComplete

/-!
The represented wrapper executes the accepted arithmetic cascade, the concrete
source-wired unscrambler, and the actual equal-width bus-expand drawings.
Its independent contract composes the accepted core relation with independent
unscrambler memory/control states and arithmetic output-field extraction.

Inputs are total complex words in public port order. Each word is normalized
modulo its declared width. An absent core value is passed to the next child as
zero, and an absent Boolean control as false, matching the explicit convention
of the accepted recursive cascade. These are Lean model conventions, not a
claim about physical startup voltages. The result is not a Netlist.run theorem
for the historical parent drawing or an unconditional ideal-DFT statement.
-/

namespace Casper.Blocks.FftBiplexFamily

open Casper.HW Casper.BiplexCplxUnscrambler

abbrev Stream := Array (Option TV)
abbrev Outputs := Array Stream
abbrev Environment (c : Config) := BiplexCoreFamily.Environment c.core.stages

/-- Flat data position s*(2*n_inputs)+n is source port 3+s*(2*n_inputs)+n. -/
structure Input where
  data : Nat → Nat
  sync : Bool := false
  shift : Nat := 0
  enable : Bool := true

def inputWidth (p : Parameters) : Nat := 2 * p.inputBitWidth.toNat
def outputWidth (p : Parameters) : Nat := 2 * (outputBits p).toNat

def observe (outputs : Outputs) (port clock : Nat) : Option TV :=
  (outputs[port]?.bind (·[clock]?)).getD none

def parityOffset (second : Bool) : Nat := if second then 1 else 0

def inputWord (p : Parameters) (input : Input) (position : Nat) : TV :=
  ⟨{ w := inputWidth p }, input.data position % 2 ^ inputWidth p⟩

def inputWords (p : Parameters) (input : Input) (second : Bool) : List TV :=
  (List.range (busCount p)).map fun lane =>
    inputWord p input (2 * lane + parityOffset second)

def packedWord (p : Parameters) (input : Input) (second : Bool) : TV :=
  ⟨{ w := ((inputWords p input second).map (·.ty.w)).sum },
    Casper.concat ((inputWords p input second).map fun word => (word.bits, word.ty.w))⟩

def coreInput (p : Parameters) (input : Nat → Input) (t : Nat) : BiplexCoreFamily.Input :=
  { pol1 := (packedWord p (input t) false).bits
    pol2 := (packedWord p (input t) true).bits
    sync := (input t).sync
    shift := (input t).shift
    enable := if p.async then (input t).enable else true }

/-- Independent packing relation: metadata, boundedness and recovery of every
input field in port order, together with the direct control wires. -/
def PackingContract (p : Parameters) (input : Nat → Input)
    (packed : Nat → BiplexCoreFamily.Input) : Prop :=
  ∀ t, (packed t).sync = (input t).sync ∧
    (packed t).shift = (input t).shift ∧
    (packed t).enable = (if p.async then (input t).enable else true) ∧
    BusCreateWord (inputWords p (input t) false)
      ⟨{ w := busCount p * inputWidth p }, (packed t).pol1⟩ ∧
    BusCreateWord (inputWords p (input t) true)
      ⟨{ w := busCount p * inputWidth p }, (packed t).pol2⟩

theorem input_words_width (p : Parameters) (input : Input) (second : Bool) :
    ((inputWords p input second).map (·.ty.w)).sum = busCount p * inputWidth p := by
  simp [inputWords, inputWord, List.map_map, Function.comp_def, List.map_const', List.sum_replicate]

theorem input_words_legal (c : Config) (input : Input) (second : Bool) :
    BusCreateInputs (inputWords c.source input second) := by
  intro value hv
  obtain ⟨lane, _, rfl⟩ := List.mem_map.mp hv
  have hi := c.input_pos
  have hp : 0 < c.source.inputBitWidth.toNat := by omega
  exact ⟨by change 0 < 2 * c.source.inputBitWidth.toNat; omega,
    Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem packing_contract (c : Config) (input : Nat → Input) :
    PackingContract c.source input (coreInput c.source input) := by
  intro t
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simpa only [coreInput, packedWord, input_words_width] using
      busCreate_word_pack (inputWords c.source (input t) false)
        (input_words_legal c (input t) false)
  · simpa only [coreInput, packedWord, input_words_width] using
      busCreate_word_pack (inputWords c.source (input t) true)
        (input_words_legal c (input t) true)

/-- Generated reinterprets erase the incoming arithmetic, BP and Boolean tags.
The represented root supplies the complex width and the same bounded raw bits. -/
def taggedInputWord (p : Parameters) (v : Input) (i : Nat) (tag : Ty) : TV :=
  ⟨{ tag with w := inputWidth p }, (inputWord p v i).bits⟩

theorem packing_tagged_bus_create_bridge (c : Config) (input : Nat → Input)
    (tag : Nat → Nat → Ty) (second : Bool) (T t : Nat) (ht : t ≤ T) :
    observe (Netlist.sem 64 (busCreate (busCount c.source))
      ((List.range (busCount c.source)).toArray.map fun lane =>
        (List.range (T+1)).toArray.map fun clock => some
          (taggedInputWord c.source (input clock) (2*lane+parityOffset second) (tag clock lane))) T) 0 t =
      some (packedWord c.source (input t) second) := by
  have hn : 0 < busCount c.source := c.busCount_positive
  have h := busCreate_sem_value (busCount c.source) hn 64 T t
    ((List.range (busCount c.source)).toArray.map fun lane =>
      (List.range (T+1)).toArray.map fun clock => some
        (taggedInputWord c.source (input clock) (2*lane+parityOffset second) (tag clock lane)))
    (fun lane => taggedInputWord c.source (input t) (2*lane+parityOffset second) (tag t lane)) ht
    (by intro lane hl; simp [hl, show t < T+1 by omega])
  simpa [taggedInputWord, inputWord, observe, packedWord, inputWords, List.map_map, Function.comp_def] using h

/-- The packing implementation is the accepted bus_create circuit at every
clock, including its one-input reinterpret branch. -/
theorem packing_bus_create_bridge (c : Config) (input : Nat → Input)
    (second : Bool) (T t : Nat) (ht : t ≤ T) :
    observe (Netlist.sem 64 (busCreate (busCount c.source))
      ((List.range (busCount c.source)).toArray.map fun lane =>
        (List.range (T+1)).toArray.map fun clock => some
          (inputWord c.source (input clock) (2*lane+parityOffset second))) T) 0 t =
      some (packedWord c.source (input t) second) :=
  packing_tagged_bus_create_bridge c input (fun _ _ => { w := 0 }) second T t ht

def coreType (c : Config) : Ty := { w := BiplexCoreFamily.lastDataWidth c.core.stages }
def coreSync (trace : BiplexCoreFamily.Trace) (t : Nat) : Bool :=
  (trace.values t).sync.getD false
def coreEnable (trace : BiplexCoreFamily.Trace) (t : Nat) : Bool :=
  ((trace.values t).valid.getD none).getD false
def coreData (trace : BiplexCoreFamily.Trace) (second : Bool) (t : Nat) : Nat :=
  BiplexCoreFamily.wordBits (BiplexCoreFamily.selectedWord (trace.values t) second)

def childInputs (c : Config) (trace : BiplexCoreFamily.Trace) (T : Nat) : Outputs :=
  Casper.BiplexCplxUnscrambler.inputWitness T (coreType c) (coreSync trace)
    (coreEnable trace) (coreData trace false) (coreData trace true)

theorem child_inputs_legal (c : Config) (trace : BiplexCoreFamily.Trace) (T : Nat) :
    Casper.BiplexCplxUnscrambler.InputPrefix (unscramblerParameters c.source)
      (childInputs c trace T) T (coreType c) (coreSync trace) (coreEnable trace)
      (coreData trace false) (coreData trace true) :=
  Casper.BiplexCplxUnscrambler.input_witness_legal _ _ _ _ _ _ _

theorem unscrambler_positive (c : Config) :
    0 < (unscramblerParameters c.source).FFTSize := by
  exact c.unscrambler_positive

def splitParameters (p : Parameters) : BusExpandP :=
  ⟨true, busCount p, [outputWidth p], [0], [0]⟩

def fullSplitParameters (p : Parameters) (s : SplitterSettings) (variablePrefix : String) : BusExpandFullP :=
  { fields := splitParameters p, toWorkspace := s.workspace, toModelAsWell := s.modelAsWell,
    variablePrefix := variablePrefix, variablePrefixValid := s.prefixValid }

/-- The full accepted child exposes the data drawing on all publicly wired
modes. A workspace-only child has no ports for the parent to connect. -/
theorem splitter_sink_contract (p : Parameters) (s : SplitterSettings) (variablePrefix : String)
    (m : BusExpandFullModel)
    (built : busExpandFull (fullSplitParameters p s variablePrefix) = .ok m)
    (ins : Outputs) (T : Nat) :
    m.publicDrawing.run ins T = (if s.hasPorts then m.fieldsDrawing.run ins T else #[]) ∧
    m.workspaceTrace ins T = (if s.workspace then m.fieldsDrawing.run ins T else #[]) := by
  rcases busExpand_full_contract (fullSplitParameters p s variablePrefix) ins T with ⟨err, bad⟩ | ⟨child, ok, _, _, fields, ports, logs⟩
  · rw [built] at bad
    contradiction
  · rw [built] at ok
    cases Except.ok.inj ok
    rw [fields]
    constructor
    · cases hw : s.workspace <;> cases hm : s.modelAsWell <;>
        simpa [fullSplitParameters, SplitterSettings.hasPorts, hw, hm] using ports
    · exact logs

/-- Each configured expander actually admits its checked unsigned lanes and
exposes their drawing. No construction or child-output premise is required. -/
theorem ready_splitter_model (c : Config) (second : Bool) (variablePrefix : String) :
    let s := if second then c.source.oddSplitter else c.source.evenSplitter
    ∃ m, busExpandFull (fullSplitParameters c.source s variablePrefix) = .ok m ∧
      ∀ (ins : Outputs) (T : Nat), m.publicDrawing.run ins T = m.fieldsDrawing.run ins T ∧
        m.workspaceTrace ins T = (if s.workspace then m.fieldsDrawing.run ins T else #[]) := by
  let s := if second then c.source.oddSplitter else c.source.evenSplitter
  have prefixes := Bool.and_eq_true_iff.mp c.splitter_prefixes
  have ports := Bool.and_eq_true_iff.mp c.splitter_ports
  have valid : s.prefixOK = true := by
    dsimp only [s]
    cases second <;> first | exact prefixes.1 | exact prefixes.2
  have publicPorts : s.hasPorts = true := by
    dsimp only [s]
    cases second <;> first | exact ports.1 | exact ports.2
  have ok : (s.workspace && !s.prefixValid) = false := by
    by_cases hw : s.workspace = true
    · have hp : s.prefixValid = true := by simpa [SplitterSettings.prefixOK, hw] using valid
      simp [hw, hp]
    · simp [Bool.eq_false_of_not_eq_true hw]
  have width : 0 < outputWidth c.source := by
    have hp := c.output_pos
    unfold outputWidth
    omega
  let lane : BusExpandCheckedLane :=
    ⟨⟨outputWidth c.source, 0, .unsigned⟩, ⟨width, by change (0 : Int) ≤ ↑(outputWidth c.source); omega,
      by intro impossible; cases impossible⟩⟩
  have normal : busExpandNormalize (splitParameters c.source) = .ok (List.replicate (busCount c.source) lane) :=
    busExpand_normalize_equal_checked _ c.busCount_positive lane
  let lanes := List.replicate (busCount c.source) lane
  let fields := (busExpandMixedDrawing (lanes.map Subtype.val)).clean
  let m : BusExpandFullModel := ⟨lanes, fields,
    if s.workspace && !s.modelAsWell then busExpandWorkspaceDrawing fields else fields,
    s.workspace, variablePrefix⟩
  have hm : busExpandFull (fullSplitParameters c.source s variablePrefix) = .ok m := by
    simp [fullSplitParameters, busExpandFull, normal, ok, m, fields, lanes, bind, pure, Except.bind, Except.pure]
  refine ⟨m, hm, ?_⟩
  intro ins T
  obtain ⟨publicRun, logs⟩ := splitter_sink_contract c.source s variablePrefix m hm ins T
  exact ⟨publicRun.trans (if_pos publicPorts), logs⟩

def splitRun (c : Config) (unscrambled : Outputs) (second : Bool) (T : Nat) : Outputs :=
  Netlist.sem 64 (busExpand (splitParameters c.source))
    #[unscrambled[parityOffset second]?.getD #[]] T

/-- Independent arithmetic meaning of the source's MSB-relative unsigned slice.
An undersized actual core word produces explicit modeled absence. -/
def splitWord (width lane : Nat) (word : TV) : Option TV :=
  if (lane+1)*width ≤ word.ty.w then
    some ⟨{ w := width }, word.bits / 2 ^ (word.ty.w-lane*width-width) % 2 ^ width⟩
  else none

theorem split_word_primitive (N width lane : Nat) (hl : lane < N) (word : TV) :
    busExpandLaneCycle (List.replicate N ⟨width, 0, false⟩) lane (some word) =
      splitWord width lane word := by
  have ho : busExpandOffset (List.replicate N ⟨width, 0, false⟩) lane = lane*width := by
    simp [busExpandOffset, busExpandWidths, List.take_replicate, List.sum_replicate,
      Nat.min_eq_left (Nat.le_of_lt hl)]
  let lo : Int := (word.ty.w : Int) + -((lane*width : Nat) : Int) - width
  have index : lo.toNat = word.ty.w-lane*width-width := by
    dsimp only [lo]
    omega
  have nonneg : 0 ≤ lo ↔ (lane+1)*width ≤ word.ty.w := by
    simp only [lo, Nat.add_mul, Nat.one_mul]
    omega
  have guard : (-((lane*width : Nat) : Int) ≤ 0 ∧ 0 ≤ lo ∧ (¬ (false = true) ∨ width = 1)) ↔
      (lane+1)*width ≤ word.ty.w :=
    ⟨fun h => nonneg.mp h.2.1, fun h => ⟨by omega, nonneg.mpr h, Or.inl (by decide)⟩⟩
  have entry : (List.replicate N (⟨width, 0, false⟩ : BusExpandLane)).getD lane ⟨0,0,false⟩ =
      ⟨width, 0, false⟩ := List.getD_replicate _ hl
  simp only [busExpandLaneCycle, Option.bind_some, entry, ho]
  change (if -((lane*width : Nat) : Int) ≤ 0 ∧ 0 ≤ lo ∧ (¬ (false = true) ∨ width = 1)
      then some (⟨{ w := width }, word.bits / 2 ^ lo.toNat % 2 ^ width⟩ : TV) else none).bind
    (fun x => (Prim.reinterpret .unsigned 0).evalComb [x]) = splitWord width lane word
  by_cases fits : (lane+1)*width ≤ word.ty.w
  · rw [if_pos (guard.mpr fits), index, splitWord, if_pos fits]
    simp [Option.bind, Prim.evalComb]
  · rw [if_neg (fun h => fits (guard.mp h)), splitWord, if_neg fits]
    rfl

theorem singleton_stream_observe (outputs : Outputs) (port t : Nat) :
    observe #[outputs[port]?.getD #[]] 0 t = observe outputs port t := by
  cases h : outputs[port]? <;> simp [observe, h]

theorem splitter_contract (c : Config) (unscrambled : Outputs)
    (second : Bool) (T t lane : Nat) (ht : t ≤ T) (hl : lane < busCount c.source)
    (word : TV) (present : observe unscrambled (parityOffset second) t = some word) :
    observe (splitRun c unscrambled second T) lane t =
      splitWord (outputWidth c.source) lane word := by
  have hw : 0 < outputWidth c.source := by
    have hp := c.output_pos
    simp only [outputWidth]
    omega
  have hb : (0 : Int) ≤ (outputWidth c.source : Int) := by omega
  let ins : Outputs := #[unscrambled[parityOffset second]?.getD #[]]
  have run : splitRun c unscrambled second T =
      busExpandLaneStreams (List.replicate (busCount c.source) ⟨outputWidth c.source, 0, false⟩) ins T :=
    busExpandEqual_sem (busCount c.source) (outputWidth c.source) 0 false c.busCount_positive hw hb 64 T ins
  rw [run]
  have hx : observe ins 0 t = some word :=
    (singleton_stream_observe _ _ _).trans present
  simp only [observe, busExpandLaneStreams, List.length_replicate,
    Array.getElem?_map, List.getElem?_toArray, List.getElem?_range,
    hl, show t < T+1 by omega, Option.map_some, Option.bind_some, Option.getD_some]
  change busExpandLaneCycle _ lane (observe ins 0 t) = _
  rw [hx]
  exact split_word_primitive _ _ _ hl word

def coreOverflow (trace : BiplexCoreFamily.Trace) (t : Nat) : Option TV :=
  (trace.values t).overflow.map fun word => ⟨{ w := word.width }, word.bits⟩

def portCount (p : Parameters) : Nat := 2 * busCount p + 2 + if p.async then 1 else 0

def selectedHalf (position : Nat) : Bool := decide (position % 2 = 1)

def publicSample (c : Config) (trace : BiplexCoreFamily.Trace)
    (unscrambled even odd : Outputs) (port t : Nat) : Option TV :=
  if port = 0 then observe unscrambled 2 t
  else if port ≤ 2*busCount c.source then
    observe (if selectedHalf (port-1) then odd else even) ((port-1)/2) t
  else if port = 2*busCount c.source+1 then coreOverflow trace t
  else if c.source.async ∧ port = 2*busCount c.source+2 then observe unscrambled 3 t
  else none

def assemble (c : Config) (trace : BiplexCoreFamily.Trace)
    (unscrambled even odd : Outputs) (T : Nat) : Outputs :=
  (List.range (portCount c.source)).toArray.map fun port =>
    (List.range (T+1)).toArray.map fun t => publicSample c trace unscrambled even odd port t

def execute (c : Config) (environment : Environment c) (input : Nat → Input) (T : Nat) : Outputs :=
  let core := BiplexCoreFamily.execute c.core environment (coreInput c.source input)
  let uns := Casper.BiplexCplxUnscrambler.Storage.run (unscramblerParameters c.source)
    c.source.storageBram (childInputs c core T) T
  assemble c core uns (splitRun c uns false T) (splitRun c uns true T) T

/-- Independent history formulas contain neither execute nor any parent/child
runner. Their RAM state and reset/enable priority are defined by the accepted
unscrambler state specification. -/
def specifiedData (c : Config) (trace : BiplexCoreFamily.Trace) (second : Bool) : Nat → Nat :=
  Casper.BiplexCplxUnscrambler.Storage.outputData (unscramblerParameters c.source)
    (unscrambler_positive c) c.source.storageBram (coreType c) (coreSync trace)
    (coreEnable trace) (coreData trace false) (coreData trace true) second

def specifiedSync (c : Config) (trace : BiplexCoreFamily.Trace) : Nat → Bool :=
  Casper.BiplexCplxUnscrambler.Storage.outputSync (unscramblerParameters c.source)
    (unscrambler_positive c) c.source.storageBram (coreSync trace) (coreEnable trace)

def specifiedValid (c : Config) (trace : BiplexCoreFamily.Trace) : Nat → Bool :=
  Casper.BiplexCplxUnscrambler.Storage.outputValid (unscramblerParameters c.source)
    c.source.storageBram (coreEnable trace)

def publicSpecification (c : Config) (trace : BiplexCoreFamily.Trace) (port t : Nat) : Option TV :=
  if port = 0 then some (syncTV (specifiedSync c trace t))
  else if port ≤ 2*busCount c.source then
    splitWord (outputWidth c.source) ((port-1)/2)
      ⟨coreType c, specifiedData c trace (selectedHalf (port-1)) t⟩
  else if port = 2*busCount c.source+1 then coreOverflow trace t
  else if c.source.async ∧ port = 2*busCount c.source+2 then
    some (syncTV (specifiedValid c trace t))
  else none

def PublicContract (c : Config) (trace : BiplexCoreFamily.Trace) (outputs : Outputs) (T : Nat) : Prop :=
  outputs.size = portCount c.source ∧
    (∀ port < portCount c.source, (outputs[port]?.getD #[]).size = T+1) ∧
    ∀ port < portCount c.source, ∀ t ≤ T,
      observe outputs port t = publicSpecification c trace port t

def FamilyContract (c : Config) (environment : Environment c)
    (input : Nat → Input) (outputs : Outputs) (T : Nat) : Prop :=
  ∃ packed trace, PackingContract c.source input packed ∧
    BiplexCoreFamily.FamilyContract c.core environment packed trace ∧
    PublicContract c trace outputs T

theorem unscrambler_data (c : Config) (trace : BiplexCoreFamily.Trace)
    (T t : Nat) (ht : t ≤ T) (second : Bool) :
    observe (Casper.BiplexCplxUnscrambler.Storage.run (unscramblerParameters c.source)
      c.source.storageBram (childInputs c trace T) T) (parityOffset second) t =
      some ⟨coreType c, specifiedData c trace second t⟩ :=
  Casper.BiplexCplxUnscrambler.Storage.data_contract _ (unscrambler_positive c)
    _ _ _ _ _ _ _ _ (child_inputs_legal c trace T) second t ht

theorem unscrambler_sync (c : Config) (trace : BiplexCoreFamily.Trace)
    (T t : Nat) (ht : t ≤ T) :
    observe (Casper.BiplexCplxUnscrambler.Storage.run (unscramblerParameters c.source)
      c.source.storageBram (childInputs c trace T) T) 2 t =
      some (syncTV (specifiedSync c trace t)) :=
  Casper.BiplexCplxUnscrambler.Storage.sync_contract _ (unscrambler_positive c)
    _ _ _ _ _ _ _ _ (child_inputs_legal c trace T) t ht

theorem unscrambler_valid (c : Config) (trace : BiplexCoreFamily.Trace)
    (ha : c.source.async = true) (T t : Nat) (ht : t ≤ T) :
    observe (Casper.BiplexCplxUnscrambler.Storage.run (unscramblerParameters c.source)
      c.source.storageBram (childInputs c trace T) T) 3 t =
      some (syncTV (specifiedValid c trace t)) := by
  exact Casper.BiplexCplxUnscrambler.Storage.valid_contract _ (unscrambler_positive c)
    (by simp [unscramblerParameters, unscramblerRaw,
      Casper.BiplexCplxUnscrambler.normalized, ha]) _ _ _ _ _ _ _ _
    (child_inputs_legal c trace T) t ht

theorem public_sample_contract (c : Config) (trace : BiplexCoreFamily.Trace)
    (T port t : Nat) (ht : t ≤ T) :
    let uns := Casper.BiplexCplxUnscrambler.Storage.run (unscramblerParameters c.source)
      c.source.storageBram (childInputs c trace T) T
    publicSample c trace uns (splitRun c uns false T) (splitRun c uns true T) port t =
      publicSpecification c trace port t := by
  dsimp only
  by_cases hz : port = 0
  · subst port
    exact unscrambler_sync c trace T t ht
  by_cases hd : port ≤ 2*busCount c.source
  · have hl : (port-1)/2 < busCount c.source := by omega
    simp only [publicSample, publicSpecification, if_neg hz, if_pos hd]
    cases hs : selectedHalf (port-1)
    · exact splitter_contract c _ false T t ((port-1)/2) ht hl _
        (unscrambler_data c trace T t ht false)
    · exact splitter_contract c _ true T t ((port-1)/2) ht hl _
        (unscrambler_data c trace T t ht true)
  by_cases ho : port = 2*busCount c.source+1
  · simp only [publicSample, publicSpecification, if_neg hz, if_neg hd, if_pos ho]
  by_cases hv : c.source.async ∧ port = 2*busCount c.source+2
  · simpa only [publicSample, publicSpecification, if_neg hz, if_neg hd, if_neg ho, if_pos hv] using
      unscrambler_valid c trace hv.1 T t ht
  · simp only [publicSample, publicSpecification, if_neg hz, if_neg hd, if_neg ho, if_neg hv]

theorem assembled_contract (c : Config) (trace : BiplexCoreFamily.Trace) (T : Nat) :
    let uns := Casper.BiplexCplxUnscrambler.Storage.run (unscramblerParameters c.source)
      c.source.storageBram (childInputs c trace T) T
    PublicContract c trace (assemble c trace uns (splitRun c uns false T)
      (splitRun c uns true T) T) T := by
  dsimp only
  refine ⟨by simp [assemble], ?_, ?_⟩
  · intro port hp
    simp [assemble, hp]
  · intro port hp t ht
    simp only [observe, assemble, Array.getElem?_map, List.getElem?_toArray,
      List.getElem?_range, hp, show t < T+1 by omega,
      Option.map_some, Option.bind_some, Option.getD_some]
    exact public_sample_contract c trace T port t ht

/-- All represented configurations, primitive policies, coefficient data and
unbounded input histories; every finite prefix satisfies the independent
contract. No desired child result or fairness premise occurs here. -/
theorem family_contract (c : Config) (environment : Environment c)
    (input : Nat → Input) (T : Nat) :
    FamilyContract c environment input (execute c environment input T) T := by
  refine ⟨coreInput c.source input,
    BiplexCoreFamily.execute c.core environment (coreInput c.source input),
    packing_contract c input,
    BiplexCoreFamily.family_contract c.core environment (coreInput c.source input), ?_⟩
  exact assembled_contract c _ T

theorem prefix_consistency (c : Config) (environment : Environment c)
    (input : Nat → Input) (T U port t : Nat) (hp : port < portCount c.source)
    (ht : t ≤ T) (hu : t ≤ U) :
    observe (execute c environment input T) port t =
      observe (execute c environment input U) port t := by
  have a := (assembled_contract c
    (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) T).2.2 port hp t ht
  have b := (assembled_contract c
    (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) U).2.2 port hp t hu
  exact a.trans b.symm

theorem overflow_direct (c : Config) (environment : Environment c)
    (input : Nat → Input) (T t : Nat) (ht : t ≤ T) :
    observe (execute c environment input T) (2*busCount c.source+1) t =
      coreOverflow (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) t := by
  have h := (assembled_contract c
    (BiplexCoreFamily.execute c.core environment (coreInput c.source input)) T).2.2
      (2*busCount c.source+1) (by unfold portCount; omega) t ht
  simpa [execute, publicSpecification, show ¬ (2*busCount c.source+1 ≤ 2*busCount c.source) by omega] using h


/-- Every stage obligation is attached to its actual index and resolved
parent parameter map. No independent arbitrary stage is substituted. -/
def InCascade (c : Config) (stage : FftStageNFamily.Config) : Prop :=
  ∃ i, i < c.source.fftSize.toNat ∧ BiplexCoreFamily.ReadyAt (coreParameters c.source) i stage

theorem stage_in_cascade (c : Config) (stage : FftStageNFamily.Config)
    (member : stage ∈ c.core.stages) : InCascade c stage := by
  have found := c.core.stage_source stage member
  rw [c.core_source] at found
  exact found

theorem stage_ram_exact (c : Config) (stage : FftStageNFamily.Config)
    (member : stage ∈ c.core.stages) :
    ∃ i, i < c.source.fftSize.toNat ∧
      (FftStageNFamily.effectiveBram stage.source = true ↔
        1 ≤ c.source.bramLatency ∧ c.source.delaysBitLimit < c.source.fftSize - (i+1 : Nat) ∧
        c.source.bramLatency < (2 ^ (c.source.fftSize - (i+1 : Nat)).toNat : Nat)) := by
  obtain ⟨i, h, ready⟩ := stage_in_cascade c stage member
  refine ⟨i, h, ?_⟩
  simpa only [BiplexCoreFamily.stageGap, BiplexCoreFamily.stageNumber, coreParameters,
    Nat.cast_add, Nat.cast_one, gt_iff_lt] using BiplexCoreFamily.ready_stage_bram _ _ _ ready

theorem fixed_initial_width (c : Config) (hf : c.source.childDefaults.floating = false) :
    BiplexCoreFamily.stageWidth (coreParameters c.source) 0 = c.source.inputBitWidth ∧
    (c.source.bitgrowth = true → c.source.inputBitWidth ≤ c.source.maxBits) := by
  have w := c.core.first_width
  have v := c.core.input_validation.1
  rw [c.core_source] at w v
  refine ⟨w.trans ?_, ?_⟩
  · simp [BiplexCoreFamily.inputWidth, coreParameters, hf]
  · intro hg
    simpa [BiplexCoreFamily.formatFailure, coreParameters, hf, hg] using v

/-- Exact MSB offsets and decimal round-trip over the upstream flintmax domain. -/
theorem exact_public_offsets (c : Config) (i : Nat) (hi : i < busCount c.source)
    (bound : busCount c.source * outputWidth c.source ≤ 2^53) :
    let w := outputWidth c.source
    busExpandOffset (List.replicate (busCount c.source) ⟨w, 0, false⟩) i = i*w ∧
    Nat.ofDigitChars 10 ((Nat.toDigits 10 (i*w)).take 17) 0 = i*w ∧
    i*w + w ≤ 2^53 := by
  have h := (Nat.mul_le_mul_right (outputWidth c.source) hi).trans bound
  rw [Nat.succ_mul] at h
  have nd : (Nat.toDigits 10 (i * outputWidth c.source)).length ≤ 17 :=
    (Nat.length_toDigits_le_iff (by decide : 1 < 10) (by decide : 0 < 17)).mpr (by omega)
  dsimp only
  rw [List.take_of_length_le nd, Nat.ofDigitChars_ten_toDigits]
  exact ⟨by simp [busExpandOffset, busExpandWidths, List.take_replicate, List.sum_replicate,
    Nat.min_eq_left (Nat.le_of_lt hi)], rfl, h⟩

def childEdit {α : Type} (parent : Bool) (child : Casper.ButterflyDirectFamily.EditorState)
    (old fresh redraw : α) : α :=
  Casper.ButterflyDirectFamily.applyChildEdit { child with parentHit := parent } old fresh redraw

theorem child_cache_paths {α : Type} (parent : Bool) (s : Casper.ButterflyDirectFamily.EditorState)
    (old fresh redraw : α) :
    childEdit parent s old fresh redraw =
      if parent || (s.childPresent && (s.libraryMatch || s.forceReuse) && s.childHit) then old
      else if !s.childPresent || (!s.libraryMatch && !s.forceReuse) then fresh else redraw :=
  Casper.ButterflyDirectFamily.cache_paths {s with parentHit := parent} old fresh redraw

theorem core_child_cache (c : Config) (s : Casper.ButterflyDirectFamily.EditorState)
    (old : BiplexCoreFamily.Parameters) :
    childEdit false s old (coreParameters { c.source with childDefaults := {} }) (coreParameters c.source) =
      if s.childPresent && (s.libraryMatch || s.forceReuse) && s.childHit then old
      else if !s.childPresent || (!s.libraryMatch && !s.forceReuse) then
        coreParameters { c.source with childDefaults := {} } else c.core.source := by
  rw [child_cache_paths, c.core_source]
  rfl

theorem unscrambler_child_cache (c : Config) (s : Casper.ButterflyDirectFamily.EditorState)
    (old : BiplexCplxUnscramblerP) :
    childEdit false s old (unscramblerParameters { c.source with syncEnableDefault := true }) c.unscrambler =
      if s.childPresent && (s.libraryMatch || s.forceReuse) && s.childHit then old
      else if !s.childPresent || (!s.libraryMatch && !s.forceReuse) then
        unscramblerParameters { c.source with syncEnableDefault := true } else c.unscrambler := by
  rw [child_cache_paths]
  rfl

theorem wrapper_resolved_ram_layout (c : Casper.Blocks.FftBiplexFamily.Config) (stage : FftStageNFamily.Config)
    (member : stage ∈ c.core.stages)
    (h : FftStageNFamily.effectiveBram stage.source = true) :
    InCascade c stage ∧ (
    0 < FftStageNFamily.stageGap stage.source ∧
    (∃ width, FftStageNFamily.selectedLayout stage.source = some width) ∧
    (FftStageNFamily.delayDepth stage.source ≤ 131072 →
      FftStageNFamily.dataPathWidth stage.source ≤ 7344)) :=
  ⟨stage_in_cascade c stage member, BiplexCoreFamily.resolved_ram_layout stage h⟩

open Casper.ButterflyDirectFamily in
theorem wrapper_stage_resolved_error_and_round_even (c : Casper.Blocks.FftBiplexFamily.Config) (stage : FftStageNFamily.Config)
    (member : stage ∈ c.core.stages) (cv : BusConvertFamily.Configuration)
    (hc : stage.butterfly.converter = some cv) (l : BusConvertFamily.LaneConfig) (hl : l ∈ cv.lanes) :
    InCascade c stage ∧ (
    (stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error" → l.overflow = .error) ∧
    (stage.butterfly.source.quantization = "Round  (unbiased: Even Values)" → l.quantization = .roundEven)) :=
  ⟨stage_in_cascade c stage member, BiplexCoreFamily.stage_resolved_error_and_round_even stage cv hc l hl⟩

open Casper.ButterflyDirectFamily in
theorem wrapper_stage_resolved_rounding_flag (c : Casper.Blocks.FftBiplexFamily.Config) (stage : FftStageNFamily.Config)
    (member : stage ∈ c.core.stages) (cv : BusConvertFamily.Configuration)
    (hc : stage.butterfly.converter = some cv) (input : Casper.ButterflyDirectFamily.PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : cv.lanes = pre ++ l :: post) :
    InCascade c stage ∧ (
    (numericConvert cv input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (ComplexConvert.signedDecode l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut)) :=
  ⟨stage_in_cascade c stage member, BiplexCoreFamily.stage_resolved_rounding_flag stage cv hc input pre l post layout⟩

open Casper.ButterflyDirectFamily in
theorem wrapper_stage_generated_dsp48_adders (c : Casper.Blocks.FftBiplexFamily.Config) (stage : FftStageNFamily.Config)
    (member : stage ∈ c.core.stages) (h : stage.butterfly.source.dsp48Adders = true) :
    InCascade c stage ∧ (
    stage.butterfly.plus.implementation = "DSP48 core" ∧ stage.butterfly.minus.implementation = "DSP48 core" ∧
    stage.butterfly.plus.latency = 2 ∧ stage.butterfly.minus.latency = 2) :=
  ⟨stage_in_cascade c stage member, BiplexCoreFamily.stage_generated_dsp48_adders stage h⟩

open Casper.ButterflyDirectFamily in
theorem wrapper_stage_delegated_converter_popups (c : Casper.Blocks.FftBiplexFamily.Config) (stage : FftStageNFamily.Config)
    (member : stage ∈ c.core.stages) (v : BusConvertFamily.Configuration)
    (hv : stage.butterfly.converter = some v) :
    InCascade c stage ∧ (
    v.of = true ∧ ∀ lane ∈ v.lanes,
      let q := BusConvertFamily.convertOfSentQuantizationLabel lane.quantization
      let o := BusConvertFamily.convertOfSentOverflowLabel lane.overflow
      q ∈ BusConvertFamily.convertOfQuantizationOptions ∧
      o ∈ BusConvertFamily.convertOfOverflowOptions ∧
      BusConvertFamily.convertOfNormalizedQuantization q =
        BusConvertFamily.parentQuantizationLabel lane.quantization ∧
      BusConvertFamily.convertOfNormalizedOverflow o =
        BusConvertFamily.vendorConvertOverflowLabel
          (BusConvertFamily.parentOverflowLabel lane.overflow)) :=
  ⟨stage_in_cascade c stage member, BiplexCoreFamily.stage_delegated_converter_popups stage v hv⟩

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_stage_delegated_general_error (c : Casper.Blocks.FftBiplexFamily.Config) (stage : FftStageNFamily.Config)
    (member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g)
    (he : stage.butterfly.source.overflow = "Error" ∨ stage.butterfly.source.overflow = "Flag as error") :
    InCascade c stage ∧ (
    g.overflowCode = 2 ∧
    (stage.butterfly.source.floating = true → g.multiplier.parameters.overflow = .scalar 2) ∧
    (stage.butterfly.source.floating = false →
      ∃ v, g.converter = some v ∧
        (converterParameters g.source g.rounding 2).resolve = .ok (.circuit v))) :=
  ⟨stage_in_cascade c stage member, BiplexCoreFamily.stage_delegated_general_error stage g hg he⟩

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_stage_delegated_shared_memory (c : Casper.Blocks.FftBiplexFamily.Config) (stage : FftStageNFamily.Config)
    (member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) (l : CoeffGenFamily.LookupConfig)
    (hl : g.coefficient = .lookup l) (plan : CoeffGenFamily.StoragePlan)
    (raw : Blocks.CosinFamily.RawConfig) (child : Blocks.CosinFamily.Config)
    (hr : Blocks.CosinFamily.resolveRaw raw = .active child)
    (hmode : l.mode = .cosin plan raw child hr) :
    InCascade c stage ∧ (
    (∃ mb, l.multipleBits = some mb ∧ plan = CoeffGenFamily.storagePlan
      (coefficientParameters (generalParameters stage.butterfly.source) g.rounding) l.analysis l.tableBits mb ∧
      raw = CoeffGenFamily.cosinRaw l.source l.tableBits mb plan) ∧
    plan.sharedNBrams = plan.sharedVolume / 18432 ∧
    (l.tableBits ≤ 6 → plan.decimatedNBrams = plan.sharedNBrams)) :=
  ⟨stage_in_cascade c stage member, BiplexCoreFamily.stage_delegated_shared_memory stage g hg l hl plan raw child hr hmode⟩

open Casper.ButterflyDirectFamily Casper.TwiddleGeneralFamily in
theorem wrapper_stage_delegated_wide_rom (c : Casper.Blocks.FftBiplexFamily.Config) (stage : FftStageNFamily.Config)
    (member : stage ∈ c.core.stages) (g : TwiddleGeneralFamily.Config)
    (hg : stage.butterfly.twiddle = .general g) :
    InCascade c stage ∧ (
    g.coefficient.source = coefficientParameters (generalParameters stage.butterfly.source) g.rounding ∧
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
            (Blocks.CosinFamily.dyadicRational (coeffs (Blocks.CosinFamily.coefficientRequest child true k.val)))))) :=
  ⟨stage_in_cascade c stage member, BiplexCoreFamily.stage_delegated_wide_rom stage g hg⟩

/-- Resolved dyadic values preserve near-integer inputs. The precision-17
text codec is a host boundary. Use the exact raw key for caching and only
then collapse values to the predicates tested by the two child branches. -/
structure Dyadic where
  numerator : Int
  exponent : Nat
  deriving DecidableEq

def selectorCode (v : Dyadic) : Int :=
  if v.numerator = 0 then 0
  else if v.numerator = 2 ^ v.exponent then 1
  else if v.numerator = 2 * 2 ^ v.exponent then 2
  else -1

def decoded (p : Parameters) (m shifts : List Dyadic) : Parameters :=
  {p with multSpec := m.map selectorCode, shiftSchedule := shifts.map selectorCode}

def precisionProbe (p : Parameters) (m shifts : List Dyadic)
    (old : Option (Snapshot × List Dyadic × List Dyadic)) (hashHit : Bool) : Bool :=
  hashHit && decide (old = some (saved (decoded p m shifts), m, shifts))

theorem precision_key_miss (p : Parameters) (m shifts : List Dyadic)
    (prior : Snapshot) (om os : List Dyadic) (hit : Bool)
    (changed : om ≠ m ∨ os ≠ shifts) :
    precisionProbe p m shifts (some (prior, om, os)) hit = false := by
  rcases changed with h | h <;> simp [precisionProbe, h]

theorem precise_shift_at_stage (p : Parameters) (m shifts : List Dyadic) (i : Nat)
    (h : p.hardcodeShifts = true) (v : Dyadic) (hv : shifts[i]? = some v) :
    BiplexCoreFamily.shiftChoice (coreParameters (decoded p m shifts)) i =
      some (decide (v.numerator = 2 ^ v.exponent)) := by
  have pos : (0 : Int) < 2 ^ v.exponent := pow_pos (by decide) _
  simp only [BiplexCoreFamily.shiftChoice, decoded, coreParameters, h, ite_true,
    List.getElem?_map, hv, Option.map_some]
  by_cases eq : v.numerator = 2 ^ v.exponent
  · simp [selectorCode, eq, ne_of_gt pos]
  · unfold selectorCode
    rw [if_neg eq]
    split_ifs <;> simp [eq]

theorem neighboring_values :
    let near : Dyadic := ⟨4503599627370497, 52⟩
    let unit : Dyadic := ⟨1, 0⟩
    let p := { initializerDefaults with hardcodeShifts := true }
    firstInvalid (decoded p [near] []) = some 0 ∧
    BiplexCoreFamily.shiftChoice (coreParameters (decoded p [unit] [unit, near])) 0 = some true ∧
    BiplexCoreFamily.shiftChoice (coreParameters (decoded p [unit] [unit, near])) 1 = some false := by
  decide +kernel

/-- After matching the old label, or recovering a legacy collision from its
one-based number, the helper decodes the old stride before assigning the new
number. The recovered coordinate, rather than the old flat index, survives. -/
def retainedPort (next : Parameters) (oldLanes oldIndex : Nat) (out : Bool) :
    Option (String × Nat) :=
  let s := (oldIndex - 1) / oldLanes
  let n := (oldIndex - 1) % oldLanes
  if 0 < oldIndex ∧ s < next.nStreams.toNat ∧ n < 2 * next.nInputs.toNat then
    some (dataName next s n out, if out then dataOutputPort next s n else dataInputPort next s n)
  else none

theorem surviving_coordinate (old next : Parameters) (s n : Nat) (out : Bool)
    (lane : n < 2 * old.nInputs.toNat) (hs : s < next.nStreams.toNat)
    (hn : n < 2 * next.nInputs.toNat) :
    retainedPort next (2 * old.nInputs.toNat) (flatLane old s n + 1) out =
    some (dataName next s n out, if out then dataOutputPort next s n else dataInputPort next s n) := by
  have hp : 0 < 2 * old.nInputs.toNat := by omega
  have d : flatLane old s n / (2 * old.nInputs.toNat) = s := by
    rw [flatLane, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt lane, Nat.zero_add]
  have r : flatLane old s n % (2 * old.nInputs.toNat) = n := by
    rw [flatLane, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lane]
  simp [retainedPort, d, r, hs, hn]

end Casper.Blocks.FftBiplexFamily

namespace Casper.Blocks.FftBiplexFamily
namespace Simulink
open Casper.Simulink

open Casper.HW

variable (c : Config) (env : Environment c)

def inputs : Ports :=
  join (bus (Fin (2 * busCount c.source)) (packed (inputWidth c.source)))
    (join (single (unsignedTy c.source.fftSize.toNat))
      (bus (PLift (c.source.async = true)) flagTy))

def outputs : Ports :=
  join (bus (Fin (2 * busCount c.source)) (packed (outputWidth c.source)))
    (join (single (packed (BiplexCoreFamily.finalOverflowWidth
      c.core.source.nInputs.toNat c.core.stages))) (bus (PLift (c.source.async = true)) flagTy))

def encode (x : Casper.Simulink.Stream (inputs c)) (t : Nat) : Input :=
  { data := fun k => if h : k < 2 * busCount c.source then
      ((x t).data (.inl ⟨k, h⟩)).toNat else 0
    sync := (x t).sync
    shift := ((x t).data (.inr (.inl ()))).toNat
    enable := if h : c.source.async then (x t).data (.inr (.inr ⟨h⟩)) != 0 else true }

/-- The assembled bank puts sync first, then interleaved data, overflow and valid. -/
def decode (t : Nat) (ys : Outputs) : PortFrame (outputs c) :=
  let last := 2 * busCount c.source
  ⟨fun i => Bridge.unpack _ (observe ys (Sum.elim (fun k => k.val + 1)
    (Sum.elim (fun _ => last + 1) (fun _ => last + 2)) i) t),
    ((observe ys 0 t).map TV.bits).getD 0 != 0⟩

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c t (execute c env (encode c x) t)⟩

theorem spec (x : Casper.Simulink.Stream (inputs c)) (t : Nat) :
    ∃ ys, FamilyContract c env (encode c x) ys t ∧ (block c env).run x t = decode c t ys :=
  ⟨_, family_contract c env (encode c x) t, rfl⟩

end Simulink
end Casper.Blocks.FftBiplexFamily
