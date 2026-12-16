import CasperLean.Blocks.FftFamilyConfig
import CasperLean.Blocks.BiplexCoreFamilyContract
import CasperLean.Blocks.BiplexCplxUnscramblerFamilyStorageAligned
import CasperLean.Blocks.FftDirectFamilyContract
import CasperLean.Blocks.FftUnscramblerFamily
import CasperLean.Blocks.BusExpandComplete

/-!
Clock-indexed execution of the pinned fft initializer, including its private
expansion of fft_biplex. The core and direct arithmetic are accepted child
executors. The complex unscrambler executes the aligned physical storage runner
on consistent finite prefixes. The optional final unscrambler executes its
accepted composed circuit. No concurrently submitted fft_biplex module is used.

Absent arithmetic words are completed explicitly at parent-child boundaries;
the chosen histories are universally quantified and are not validity claims.
The accepted core retains its separately documented internal zero completion.
The overflow OR retains the literal unmatched current child clocks.
-/
namespace Casper.FftFamily

abbrev PackedWord := ButterflyDirectFamily.PackedWord
abbrev CoreTrace := Blocks.BiplexCoreFamily.Trace
abbrev CoreOutput := Blocks.BiplexCoreFamily.StageOutput
abbrev TypedStream := Array (Option HW.TV)

/-- A source-selected final branch carries only the actual child resolver
equation. It cannot contain an assumption about any runtime output. -/
inductive FinalStage (p : Parameters) (synchronousEnable : Bool)
  | bypass (disabled : p.unscramble = false)
  | reorder (config : FftUnscrambler.CircuitConfig)
      (enabled : p.unscramble = true)
      (ready : FftUnscrambler.resolveCircuit
        (FftUnscrambler.resolvedContext (unscramblerParameters p))
        (unscramblerParameters p) synchronousEnable = .ok config)

/-- Fresh SID16 receives these two popup assignments in parent argument order.
Return the first unsupported field and its literal requested value. -/
def wrapperPopupError (p : Parameters) : Option (String × String) :=
  if p.quantization ∉ maskQuantizationOptions then some ("quantization", p.quantization)
  else if p.overflow ∉ maskOverflowOptions then some ("overflow", p.overflow)
  else none

/-- Both wrapper expanders have identical masks. pol0_debus is requested
first, immediately after the two positive-count input bus creators. -/
def wrapperExpandError (p : Parameters) : Option String :=
  match Blocks.busExpandNormalize
      ⟨true, (biplexLanes p : Int), [2 * directWidth p], [0], [0]⟩ with
  | .error reason => some reason
  | .ok _ => none

/-- Compare the actual direct output Slice width with the fixed-point
unscrambler input width before using its uniform stream packer. -/
def FinalWidthsAgree (p : Parameters) : Prop :=
  FftDirectFamily.finalWordWidth (directParameters p) = 2 * (finalWidth p).toNat

instance finalWidthsAgreeDecidable (p : Parameters) : Decidable (FinalWidthsAgree p) :=
  inferInstanceAs (Decidable
    (FftDirectFamily.finalWordWidth (directParameters p) = 2 * (finalWidth p).toNat))

structure Network where
  source : Parameters
  parentReady : FreshReady source
  wrapperPopupReady : wrapperPopupError source = none
  wrapperReady : wrapperExpandError source = none
  core : Blocks.BiplexCoreFamily.Config
  coreReady : Blocks.BiplexCoreFamily.resolve (coreParameters source) = .ready core
  direct : FftDirectFamily.Network
  directSource : direct.source = directParameters source
  bcuSyncEnable : Bool
  bcuPositive : 0 < (bcuParameters source).fftSize
  bcuLatency : 0 ≤ (bcuParameters source).bramLatency
  bcuFits : BiplexCplxUnscrambler.childFits (bcuParameters source)
  finalSyncEnable : Bool
  final : FinalStage source finalSyncEnable
  finalWidthReady : source.unscramble = true → FinalWidthsAgree source

structure Input where
  data : Nat → Nat → Nat
  sync : Bool := false
  shift : Nat := 0
  enable : Bool := true

structure Environment (network : Network) where
  core : Blocks.BiplexCoreFamily.Environment network.core.stages
  direct : FftDirectFamily.Environment network.direct
  coreDataCompletion : Bool → Nat → Nat
  coreControlCompletion : Bool → Nat → Bool
  directDataCompletion : Nat → Nat → Nat → Nat
  directControlCompletion : Bool → Nat → Bool
  finalInitial : Nat → ReorderFamily.LaneData
  overflowInitialBits : Nat

def inputWordWidth (p : Parameters) : Nat := 2 * p.inputBitWidth.toNat

def halfLanes (p : Parameters) : Nat := 2 ^ (p.nInputs.toNat - 1)

def busLanes (p : Parameters) : Nat := streams p * halfLanes p

/-- The executable packing count is the exact source expression passed as
the accepted core's parallel input count, including signed normalization. -/
theorem bus_lanes_source (p : Parameters) : busLanes p = biplexLanes p := by
  have exponent : (p.nInputs - 1).toNat = p.nInputs.toNat - 1 := by omega
  simp only [busLanes, halfLanes, biplexLanes, exponent]

theorem core_bus_lanes (network : Network) :
    network.core.source.nInputs.toNat = busLanes network.source := by
  rw [Blocks.BiplexCoreFamily.resolve_source _ _ network.coreReady]
  exact (bus_lanes_source network.source).symm

/-- In each stream, even and odd sample positions feed separate buses. Within
either bus the source orders streams first, then sample pairs. -/
def busValues (p : Parameters) (input : Input) (second : Bool) : List Nat :=
  (List.range (busLanes p)).map fun index =>
    input.data (index / halfLanes p)
      (2 * (index % halfLanes p) + if second then 1 else 0)

def coreInput (p : Parameters) (input : Nat → Input) (time : Nat) :
    Blocks.BiplexCoreFamily.Input :=
  { pol1 := FftDirectFamily.packUniform (inputWordWidth p) (busValues p (input time) false)
    pol2 := FftDirectFamily.packUniform (inputWordWidth p) (busValues p (input time) true)
    sync := (input time).sync
    shift := (input time).shift
    enable := if p.async then (input time).enable else true }

def coreTrace (network : Network) (env : Environment network) (input : Nat → Input) : CoreTrace :=
  Blocks.BiplexCoreFamily.execute network.core env.core (coreInput network.source input)

def bcuConfig (network : Network) : Blocks.BiplexCplxUnscramblerP :=
  BiplexCplxUnscrambler.normalized (bcuParameters network.source) network.bcuSyncEnable

theorem bcu_config_positive (network : Network) : 0 < (bcuConfig network).FFTSize :=
  BiplexCplxUnscrambler.normalized_positive _ _ network.bcuPositive

/-- Preserve the core's actual packed bus width. The subsequent source-requested
slices are not silently repaired when their requested widths disagree. -/
def bcuType (network : Network) : HW.Ty :=
  { w := Blocks.BiplexCoreFamily.lastDataWidth network.core.stages }

def completedCoreData (env : Environment network) (core : CoreTrace)
    (second : Bool) (time : Nat) : Nat :=
  ((if second then (core.values time).minus else (core.values time).plus).map (·.bits)).getD
    (env.coreDataCompletion second time)

def completedCoreSync (env : Environment network) (core : CoreTrace) (time : Nat) : Bool :=
  (core.values time).sync.getD (env.coreControlCompletion false time)

def completedCoreEnable (env : Environment network) (core : CoreTrace) (time : Nat) : Bool :=
  if network.source.async then
    ((core.values time).valid.getD none).getD (env.coreControlCompletion true time)
  else true

def bcuInputs (network : Network) (env : Environment network) (core : CoreTrace) (through : Nat) :
    Array TypedStream :=
  BiplexCplxUnscrambler.inputWitness through (bcuType network)
    (completedCoreSync env core) (completedCoreEnable env core)
    (completedCoreData env core false) (completedCoreData env core true)

/-- Prefix length grows with observation time. The accepted prefix theorem
proves this denotes one consistent unbounded circuit history. -/
def bcuRun (network : Network) (env : Environment network) (core : CoreTrace) (through : Nat) :
    Array TypedStream :=
  BiplexCplxUnscrambler.Storage.run (bcuConfig network) (Blocks.bcuBramMap (bcuConfig network))
    (bcuInputs network env core through) through

def bcuDataAt (outs : Array TypedStream) (port time : Nat) :
    Option PackedWord :=
  ((outs[port]?.bind (·[time]?)).getD none).map fun value =>
    match value with
    | ⟨ty, bits⟩ => ⟨ty.w, bits⟩

def bcuControlAt (outs : Array TypedStream) (port time : Nat) : Option Bool :=
  ((outs[port]?.bind (·[time]?)).getD none).map fun value =>
    match value with
    | ⟨_, bits⟩ => decide (bits ≠ 0)

structure BiplexOutput where
  data : Nat → Nat → Option PackedWord
  sync : Option Bool
  overflow : Option PackedWord
  valid : Option (Option Bool)

def biplexObservation (network : Network) (core : CoreTrace)
    (outs : Array TypedStream) (time : Nat) : BiplexOutput :=
  { data := fun stream lane =>
      FftDirectFamily.sliceWire (2 * (directWidth network.source).toNat)
        (stream * halfLanes network.source + lane / 2)
        (bcuDataAt outs (if lane % 2 = 1 then 1 else 0) time)
    sync := bcuControlAt outs 2 time
    overflow := (core.values time).overflow
    valid := if network.source.async then some (bcuControlAt outs 3 time) else none }

def biplexTrace (network : Network) (env : Environment network) (core : CoreTrace)
    (time : Nat) : BiplexOutput :=
  biplexObservation network core (bcuRun network env core time) time

def directShift (p : Parameters) (shift : Nat) : Nat :=
  shift / 2 ^ (gap p).toNat % 2 ^ p.nInputs.toNat

def directInput (network : Network) (env : Environment network) (input : Nat → Input)
    (biplex : Nat → BiplexOutput) (time : Nat) : FftDirectFamily.Input :=
  { data := fun stream lane =>
      (((biplex time).data stream lane).map (·.bits)).getD
        (env.directDataCompletion time stream lane)
    sync := (biplex time).sync.getD (env.directControlCompletion false time)
    shift := directShift network.source (input time).shift
    enable := if network.source.async then
      ((biplex time).valid.getD none).getD (env.directControlCompletion true time)
      else true }

def directTrace (network : Network) (env : Environment network) (input : Nat → Input)
    (biplex : Nat → BiplexOutput) : Nat → FftDirectFamily.Output :=
  FftDirectFamily.execute network.direct env.direct (directInput network env input biplex)

/-- For a live final connection, Network.finalWidthReady and the direct output
Slice shape justify passing the bits to the child's uniform-width bus creator. -/
def finalInput (network : Network) (env : Environment network)
    (direct : Nat → FftDirectFamily.Output) : FftUnscrambler.Input :=
  { data := fun time stream lane =>
      (((direct time).data stream lane).map (·.bits)).getD
        (env.directDataCompletion time stream lane)
    sync := fun time => (direct time).sync.getD (env.directControlCompletion false time)
    enable := fun time => if network.source.async then
      ((direct time).valid.getD none).getD (env.directControlCompletion true time)
      else true }

/-- Bit j is counted from the least significant end. Contiguous groups
therefore appear in reverse stream order. The packer preserves this order. -/
def groupSet (bits groupSize j : Nat) : Bool :=
  (List.range groupSize).any fun k => decide (bits / 2 ^ (j*groupSize + k) % 2 = 1)

def packFlags (flag : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => (if flag 0 then 1 else 0) + 2 * packFlags (fun i => flag (i+1)) n

def streamOverflow (p : Parameters) (input : Option PackedWord) : Option PackedWord :=
  if halfLanes p = 1 then input
  else input.map fun word =>
    ⟨streams p, packFlags (groupSet word.bits (halfLanes p)) (streams p)⟩

def joinedOverflow (left right : Option PackedWord) : Option PackedWord := do
  let l ← left
  let r ← right
  let value ← HW.Prim.evalComb (.logical .or 2 1)
    [(⟨{ w := l.width }, l.bits⟩ : HW.TV), (⟨{ w := r.width }, r.bits⟩ : HW.TV)]
  pure ⟨value.ty.w, value.bits⟩

def overflowWidth (network : Network) : Nat :=
  streams network.source

def OverflowTypesAgree (network : Network) : Prop :=
  overflowWidth network = FftDirectFamily.streamCount network.direct.source

instance overflowTypesAgreeDecidable (network : Network) : Decidable (OverflowTypesAgree network) :=
  inferInstanceAs (Decidable (overflowWidth network = FftDirectFamily.streamCount network.direct.source))

def overflowInitial (network : Network) (env : Environment network) : Option PackedWord :=
  if OverflowTypesAgree network then
    some ⟨overflowWidth network, env.overflowInitialBits % 2 ^ overflowWidth network⟩
  else none

def overflowTrace (network : Network) (env : Environment network)
    (biplex : Nat → BiplexOutput) (direct : Nat → FftDirectFamily.Output) : Nat → Option PackedWord :=
  ButterflyDirectFamily.pipeline 1
    (fun time => joinedOverflow (streamOverflow network.source (biplex time).overflow) (direct time).overflow)
    (overflowInitial network env)

structure Output where
  data : Nat → Nat → Option PackedWord
  sync : Option Bool
  overflow : Option PackedWord
  valid : Option (Option Bool)

def directObservation (direct : FftDirectFamily.Output) (overflow : Option PackedWord) : Output :=
  { data := direct.data, sync := direct.sync, overflow := overflow, valid := direct.valid }

def reorderedObservation (p : Parameters) (reordered : FftUnscrambler.Output)
    (overflow : Option PackedWord) : Output :=
  { data := fun stream lane =>
      (reordered.data[stream * lanes p + lane]?).map fun word => ⟨word.width, word.bits⟩
    sync := some reordered.sync
    overflow := overflow
    valid := reordered.valid.map some }

def finalObservation (network : Network) (env : Environment network)
    (direct : Nat → FftDirectFamily.Output) (overflow : Nat → Option PackedWord) (time : Nat) : Output :=
  match network.final with
  | .bypass _ => directObservation (direct time) (overflow time)
  | .reorder config _ _ => reorderedObservation network.source
      (FftUnscrambler.runAt config (finalInput network env direct) env.finalInitial time)
      (overflow time)

/-- Every layer executes an accepted child; helper boundaries only implement
literal packing, source wiring, public slicing and the one-clock overflow OR. -/
def execute (network : Network) (env : Environment network) (input : Nat → Input) : Nat → Output :=
  let core := coreTrace network env input
  let biplex := biplexTrace network env core
  let direct := directTrace network env input biplex
  finalObservation network env direct (overflowTrace network env biplex direct)

def run (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : List Output :=
  (List.range length).map (execute network env input)

theorem run_length (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : (run network env input length).length = length := by
  simp [run]

theorem run_prefix (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : run network env input (length + 1) =
      run network env input length ++ [execute network env input length] := by
  simp [run, List.range_succ]

/-- Parent and embedded SID16 nodes. Wrapper pins and their local inport
and outport blocks are represented separately. All pin numbers are one-based. -/
inductive DrawNode
  | sync | shift | input (i : Nat) | enable | syncOut | output (i : Nat) | flag | valid
  | biplex | direct | slice | join | final
  | expand | pack | reduce (s : Nat)
  | localSync | localShift | localIn (i : Nat) | localEn
  | localSyncOut | localOut (i : Nat) | localFlag | localValid
  | ingress (parity : Nat) | core | bcu | split (parity : Nat)
  deriving DecidableEq

abbrev DrawWire := DrawNode × Nat × DrawNode × Nat

def generatedNodes (p : Parameters) : List DrawNode :=
  [DrawNode.sync,DrawNode.shift,DrawNode.syncOut,DrawNode.flag,DrawNode.biplex,DrawNode.direct,DrawNode.slice,DrawNode.join,
   DrawNode.localSync,DrawNode.localShift,DrawNode.localSyncOut,DrawNode.localFlag,DrawNode.ingress 0,DrawNode.ingress 1,DrawNode.core,DrawNode.bcu,DrawNode.split 0,DrawNode.split 1] ++
  (List.range (dataPorts p)).flatMap (fun i => [DrawNode.input i,DrawNode.output i,DrawNode.localIn i,DrawNode.localOut i]) ++
  (if p.async then [DrawNode.enable,DrawNode.valid,DrawNode.localEn,DrawNode.localValid] else []) ++
  (if p.unscramble then [DrawNode.final] else []) ++
  (if halfLanes p = 1 then [] else [DrawNode.expand,DrawNode.pack] ++ (List.range (streams p)).map DrawNode.reduce)

def generatedData (p : Parameters) (i : Nat) : List DrawWire :=
  [(DrawNode.input i,1,DrawNode.biplex,i+3),(DrawNode.biplex,i+2,DrawNode.direct,i+3),
   (DrawNode.localIn i,1,DrawNode.ingress (i%2),i/2+1),(DrawNode.split (i%2),i/2+1,DrawNode.localOut i,1)] ++
  if p.unscramble then [(DrawNode.direct,i+2,DrawNode.final,i+2),(DrawNode.final,i+2,DrawNode.output i,1)]
  else [(DrawNode.direct,i+2,DrawNode.output i,1)]

def generatedFlags (p : Parameters) : List DrawWire :=
  if halfLanes p = 1 then [(DrawNode.biplex,dataPorts p+2,DrawNode.join,2)]
  else [(DrawNode.biplex,dataPorts p+2,DrawNode.expand,1),(DrawNode.pack,1,DrawNode.join,2)] ++
    (List.range (streams p)).flatMap fun s =>
      ((List.range (halfLanes p)).map fun k =>
        (DrawNode.expand,s*halfLanes p+k+1,DrawNode.reduce s,k+1)) ++ [(DrawNode.reduce s,1,DrawNode.pack,s+1)]

def generatedEnable (p : Parameters) : List DrawWire :=
  if p.async then
    let d := dataPorts p
    [(DrawNode.enable,1,DrawNode.biplex,d+3),(DrawNode.biplex,d+3,DrawNode.direct,d+3),
     (DrawNode.localEn,1,DrawNode.core,5),(DrawNode.core,5,DrawNode.bcu,4),(DrawNode.bcu,4,DrawNode.localValid,1)] ++
    if p.unscramble then [(DrawNode.direct,d+3,DrawNode.final,d+2),(DrawNode.final,d+2,DrawNode.valid,1)]
    else [(DrawNode.direct,d+3,DrawNode.valid,1)]
  else []

def generatedWires (p : Parameters) : List DrawWire :=
  [(DrawNode.sync,1,DrawNode.biplex,1),(DrawNode.shift,1,DrawNode.biplex,2),(DrawNode.biplex,1,DrawNode.direct,1),
   (DrawNode.shift,1,DrawNode.slice,1),(DrawNode.slice,1,DrawNode.direct,2),(DrawNode.direct,dataPorts p+2,DrawNode.join,1),(DrawNode.join,1,DrawNode.flag,1),
   (DrawNode.localSync,1,DrawNode.core,1),(DrawNode.localShift,1,DrawNode.core,2),(DrawNode.ingress 0,1,DrawNode.core,3),(DrawNode.ingress 1,1,DrawNode.core,4),
   (DrawNode.core,1,DrawNode.bcu,3),(DrawNode.core,2,DrawNode.bcu,1),(DrawNode.core,3,DrawNode.bcu,2),(DrawNode.core,4,DrawNode.localFlag,1),
   (DrawNode.bcu,3,DrawNode.localSyncOut,1),(DrawNode.bcu,1,DrawNode.split 0,1),(DrawNode.bcu,2,DrawNode.split 1,1)] ++
  (if p.unscramble then [(DrawNode.direct,1,DrawNode.final,1),(DrawNode.final,1,DrawNode.syncOut,1)] else [(DrawNode.direct,1,DrawNode.syncOut,1)]) ++
  (List.range (dataPorts p)).flatMap (generatedData p) ++ generatedFlags p ++ generatedEnable p

end Casper.FftFamily
