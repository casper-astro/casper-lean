import CasperLean.Blocks.FftFamilyContract

/-!
Payload-independent event ancestry of the complete fft composition.  The
complex unscrambler runs ghost labels through the same counter, switch and
read-before-write memory histories as its accepted all-history semantics.
Initial registers and RAM cells remain different labels from input events.
The arithmetic ancestry keeps packing and requested Slice geometry explicit;
it does not turn a source width mismatch into a lane-preserving permutation.
-/
namespace Casper.FftFamily

namespace Provenance

def mapConfig {N ni : Nat} {α β : Type} (f : α → β)
    (c : Reorder.HW.Cfg N ni α) : Reorder.HW.Cfg N ni β :=
  { v := c.v, map := c.map, ml := c.ml, bl := c.bl, fl := c.fl, rep := c.rep,
    nbits0 := c.nbits0, z := f c.z, cr := c.cr,
    inp := fun time => ⟨(c.inp time).sync, (c.inp time).en,
      fun lane => f ((c.inp time).din lane)⟩,
    cm0 := c.cm0, ram0 := fun address => f (c.ram0 address) }

theorem delay_map {α β : Type} (f : α → β) (latency : Nat) (initial : α)
    (data : Nat → α) (time : Nat) :
    f (Reorder.HW.dly latency initial data time) =
      Reorder.HW.dly latency (f initial) (fun clock => f (data clock)) time := by
  unfold Reorder.HW.dly
  split <;> rfl

theorem memory_map {N : Nat} {α β : Type} (f : α → β)
    (initial : Fin N → α) (write : Nat → Bool) (address : Nat → Fin N)
    (data : Nat → α) (time : Nat) (cell : Fin N) :
    f (Reorder.HW.mem initial write address data time cell) =
      Reorder.HW.mem (fun index => f (initial index)) write address
        (fun clock => f (data clock)) time cell := by
  induction time with
  | zero => rfl
  | succ time ih =>
      simp only [Reorder.HW.mem]
      by_cases writing : write time = true
      · simp only [writing, ↓reduceIte]
        by_cases selected : cell = address time
        · subst cell
          simp
        · simp only [Function.update_of_ne selected]
          exact ih
      · simp only [writing, ↓reduceIte]
        exact ih

theorem ram_map {N : Nat} {α β : Type} (f : α → β)
    (latency : Nat) (zero : α) (initial : Fin N → α)
    (write : Nat → Bool) (address : Nat → Fin N) (data : Nat → α) (time : Nat) :
    f (Reorder.HW.spram latency zero initial write address data time) =
      Reorder.HW.spram latency (f zero) (fun index => f (initial index))
        write address (fun clock => f (data clock)) time := by
  unfold Reorder.HW.spram
  rw [delay_map f]
  congr 1
  funext clock
  exact memory_map f initial write address data clock (address clock)

theorem map_config_control {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) (time : Nat) :
    Reorder.HW.ctl (N := N) (mapConfig f c).v (mapConfig f c).inp time =
      Reorder.HW.ctl (N := N) c.v c.inp time := by
  induction time with
  | zero => rfl
  | succ time ih =>
      simp only [Reorder.HW.ctl, ih]
      cases variant : c.v <;>
        simp only [mapConfig, variant, Reorder.addrSync, Reorder.patchedFilter]

theorem map_config_counter {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) :
    (mapConfig f c).cnt = c.cnt := by
  funext time
  exact congrArg Prod.fst (map_config_control f c time)

theorem map_config_seen {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) :
    (mapConfig f c).seen = c.seen := by
  funext time
  exact congrArg Prod.snd (map_config_control f c time)

theorem map_config_sync {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) :
    (mapConfig f c).asy = c.asy := by
  funext time
  simp only [Reorder.HW.Cfg.asy, map_config_counter, map_config_seen]
  cases variant : c.v <;>
    simp only [mapConfig, variant, Reorder.addrSync, Reorder.patchedFilter]

theorem map_config_selector {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) :
    (mapConfig f c).sel = c.sel := by
  funext time
  induction time with
  | zero => rfl
  | succ time ih =>
      simp only [Reorder.HW.Cfg.sel, map_config_sync, map_config_counter, ih]
      rfl

theorem map_config_o1_counter {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) :
    (mapConfig f c).o1Ctr = c.o1Ctr := by
  funext time
  induction time with
  | zero => rfl
  | succ time ih =>
      simp only [Reorder.HW.Cfg.o1Ctr, ih]
      rfl

theorem map_config_o2_address {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) :
    (mapConfig f c).o2Addr = c.o2Addr := by
  simp only [Reorder.HW.Cfg.o2Addr, Reorder.HW.Cfg.o2Mux,
    map_config_selector, map_config_counter]
  rfl

theorem map_config_o1_data {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) (lane : Fin ni) :
    (mapConfig f c).o1Din lane = fun time => f (c.o1Din lane time) := by
  funext time
  symm
  exact delay_map f c.o1P c.z (c.din lane) time

theorem map_config_o2_data {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) (lane : Fin ni) :
    (mapConfig f c).o2Din lane = fun time => f (c.o2Din lane time) := by
  funext time
  symm
  exact delay_map f c.o2P c.z (c.din lane) time

theorem order_one_map {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) (lane : Fin ni) (time : Nat) :
    f (c.o1Dout lane time) = (mapConfig f c).o1Dout lane time := by
  simp only [Reorder.HW.Cfg.o1Dout, map_config_o1_counter, map_config_o1_data]
  exact ram_map f (c.bl + c.fl) c.z (fun _ => c.z) c.o1We c.o1Ctr (c.o1Din lane) time

theorem order_two_map {N ni : Nat} [NeZero N] {α β : Type}
    (f : α → β) (c : Reorder.HW.Cfg N ni α) (lane : Fin ni) (time : Nat) :
    f (c.o2Dout lane time) = (mapConfig f c).o2Dout lane time := by
  have writeEq : (mapConfig f c).o2We = c.o2We := rfl
  simp only [Reorder.HW.Cfg.o2Dout, Reorder.HW.Cfg.bufRam,
    map_config_o2_address, map_config_o2_data, writeEq]
  cases branch : c.nbits0
  · simp only [mapConfig, branch, Bool.false_eq_true, ↓reduceIte]
    simpa only [delay_map f] using ram_map f c.bl c.z c.ram0
      (Reorder.HW.dly c.fl false c.o2We) (Reorder.HW.dly c.fl 0 c.o2Addr)
      (Reorder.HW.dly c.fl c.z (c.o2Din lane)) time
  · simp only [mapConfig, branch, ↓reduceIte]
    exact ram_map f (c.bl + c.fl) c.z c.ram0 c.o2We c.o2Addr (c.o2Din lane) time

theorem reorder_sync_quiet {N ni : Nat} [NeZero N] {α : Type}
    (c : Reorder.HW.Cfg N ni α) (quiet : ∀ time, c.sync time = false)
    (before after time : Nat) : c.syncOut before after time = false := by
  by_cases filled : before + after ≤ time
  · have clock : time - (before + after) + (before + after) = time :=
      Nat.sub_add_cancel filled
    simpa only [clock] using c.no_marker_before_first before after
      (time - (before + after)) (fun prior _ => quiet prior)
  · exact c.syncOut_fill before after time (by omega)

end Provenance

theorem bcu_child_sync_quiet (p : Blocks.BiplexCplxUnscramblerP)
    (positive : 0 < p.FFTSize) (sync enable : Nat → Bool)
    (quiet : ∀ time, sync time = false) (second : Bool) (time : Nat) :
    BiplexCplxUnscrambler.Storage.childSync p positive (Blocks.bcuBramMap p) second sync enable time = false := by
  let config := BiplexCplxUnscrambler.Storage.cfg p positive (Blocks.bcuBramMap p) second { w := 1, bool := true }
    (BiplexCplxUnscrambler.childReset sync) (BiplexCplxUnscrambler.childEnable p enable)
    (fun _ => 0)
  have childQuiet (clock : Nat) : config.sync clock = false := by
    change HW.delayed 1 false sync clock = false
    simp only [HW.delayed, quiet, ite_self]
  change (if second = false ∧ p.FFTSize ≤ 2 then config.o1SyncOut time
    else config.o2SyncOut time) = false
  split
  · exact Provenance.reorder_sync_quiet config childQuiet config.o1P
      (config.bl + config.fl) time
  · exact Provenance.reorder_sync_quiet config childQuiet config.o2P
      (config.bl + config.fl) time

theorem specifiedBcuSync_quiet (network : Network) (env : Environment network)
    (core : CoreTrace) (quiet : ∀ time, completedCoreSync env core time = false) :
    ∀ time, specifiedBcuSync network env core time = false := by
  intro time
  unfold specifiedBcuSync BiplexCplxUnscrambler.Storage.outputSync
  simp only [HW.delayed, BiplexCplxUnscrambler.Storage.qualifiedSync,
    bcu_child_sync_quiet _ _ _ _ quiet, Bool.false_and, ite_self]

/-- These identities are independent of numerical bus contents.  RAM startup
is indexed by the child and physical address, so it cannot masquerade as a
root input event even when both numerical values happen to be equal. -/
inductive BcuBusOrigin
  | core (clock : Nat) (second : Bool)
  | registerStartup
  | memoryInitial (second : Bool) (address : Nat)
  deriving DecidableEq

def originBarrel {α : Type} (p : Blocks.BiplexCplxUnscramblerP)
    (sync enable : Nat → Bool) (initial : α) (left right : Nat → α)
    (second : Bool) : Nat → α :=
  Reorder.HW.dly 1 initial (fun time =>
    if Blocks.bcuSelect p sync enable time = 0 then
      if second then right time else left time
    else if second then left time else right time)

theorem origin_barrel_map {α β : Type} (f : α → β)
    (p : Blocks.BiplexCplxUnscramblerP) (sync enable : Nat → Bool)
    (initial : α) (left right : Nat → α) (second : Bool) (time : Nat) :
    f (originBarrel p sync enable initial left right second time) =
      originBarrel p sync enable (f initial)
        (fun clock => f (left clock)) (fun clock => f (right clock)) second time := by
  unfold originBarrel
  rw [Provenance.delay_map f]
  congr 1
  funext clock
  split <;> cases second <;> rfl

def bcuOriginConfig (p : Blocks.BiplexCplxUnscramblerP) (positive : 0 < p.FFTSize)
    (second : Bool) (sync enable : Nat → Bool) :
    Reorder.HW.Cfg (2 ^ p.FFTSize) 1 BcuBusOrigin :=
  { v := .stock, map := Blocks.bcuPermutation p positive second,
    ml := BiplexCplxUnscrambler.Storage.mapDelay p (Blocks.bcuBramMap p) second, bl := p.bramLatency, fl := 0, rep := 0,
    nbits0 := true, z := .registerStartup, cr := fun _ address => address,
    inp := fun time => ⟨BiplexCplxUnscrambler.childReset sync time,
      BiplexCplxUnscrambler.childEnable p enable time,
      fun _ => originBarrel p sync enable .registerStartup
        (fun clock => .core clock false) (fun clock => .core clock true) second time⟩,
    cm0 := id, ram0 := fun address => .memoryInitial second address.val }

def bcuChildOrigin (p : Blocks.BiplexCplxUnscramblerP) (positive : 0 < p.FFTSize)
    (sync enable : Nat → Bool) (second : Bool) (time : Nat) : BcuBusOrigin :=
  let config := bcuOriginConfig p positive second sync enable
  if second = false ∧ p.FFTSize ≤ 2 then config.o1Dout 0 time else config.o2Dout 0 time

/-- All-history origin of one complete BCU output bus.  Both counter histories
consume the source-selected control path; no service assumption is required. -/
def bcuBusOrigin (p : Blocks.BiplexCplxUnscramblerP) (positive : 0 < p.FFTSize)
    (sync enable : Nat → Bool) (second : Bool) : Nat → BcuBusOrigin :=
  originBarrel p (BiplexCplxUnscrambler.Storage.qualifiedSync p positive (Blocks.bcuBramMap p) sync enable)
    (BiplexCplxUnscrambler.Storage.childValid p (Blocks.bcuBramMap p) false enable) .registerStartup
    (bcuChildOrigin p positive sync enable false)
    (bcuChildOrigin p positive sync enable true) second

def evaluateBcuOrigin (p : Blocks.BiplexCplxUnscramblerP) (type : HW.Ty)
    (left right : Nat → Nat) : BcuBusOrigin → Nat
  | .core clock second => if second then right clock else left clock
  | .registerStartup => 0
  | .memoryInitial _ address => (Blocks.spramDefaultInit (2 ^ p.FFTSize) type).getD address 0

theorem bcu_origin_config_evaluation (p : Blocks.BiplexCplxUnscramblerP)
    (positive : 0 < p.FFTSize) (type : HW.Ty) (sync enable : Nat → Bool)
    (left right : Nat → Nat) (second : Bool) :
    Provenance.mapConfig (evaluateBcuOrigin p type left right)
      (bcuOriginConfig p positive second sync enable) =
    BiplexCplxUnscrambler.Storage.cfg p positive (Blocks.bcuBramMap p) second type
      (BiplexCplxUnscrambler.childReset sync) (BiplexCplxUnscrambler.childEnable p enable)
      (Blocks.bcuBarrelBits p sync enable left right second) := by
  have dataEq (time : Nat) : evaluateBcuOrigin p type left right
      (originBarrel p sync enable .registerStartup
        (fun clock => .core clock false) (fun clock => .core clock true) second time) =
      Blocks.bcuBarrelBits p sync enable left right second time := by
    rw [origin_barrel_map (evaluateBcuOrigin p type left right)]
    rfl
  unfold Provenance.mapConfig bcuOriginConfig BiplexCplxUnscrambler.Storage.cfg Blocks.bcuReorderCfg
  congr 1
  funext time
  congr 1
  funext lane
  exact dataEq time

theorem bcu_child_origin_payload (p : Blocks.BiplexCplxUnscramblerP)
    (positive : 0 < p.FFTSize) (type : HW.Ty) (sync enable : Nat → Bool)
    (left right : Nat → Nat) (second : Bool) (time : Nat) :
    evaluateBcuOrigin p type left right (bcuChildOrigin p positive sync enable second time) =
      BiplexCplxUnscrambler.Storage.childData p positive (Blocks.bcuBramMap p) second type sync enable left right time := by
  unfold bcuChildOrigin BiplexCplxUnscrambler.Storage.childData
  split
  · rw [Provenance.order_one_map (evaluateBcuOrigin p type left right),
      bcu_origin_config_evaluation]
  · rw [Provenance.order_two_map (evaluateBcuOrigin p type left right),
      bcu_origin_config_evaluation]

/-- Erasing the ghost labels recovers the accepted numerical specification at
every clock, including stalls, repeated sync and read-before-write collisions.
This proves the labels from control and storage, never from payload equality. -/
theorem bcu_origin_payload (p : Blocks.BiplexCplxUnscramblerP)
    (positive : 0 < p.FFTSize) (type : HW.Ty) (sync enable : Nat → Bool)
    (left right : Nat → Nat) (second : Bool) (time : Nat) :
    evaluateBcuOrigin p type left right (bcuBusOrigin p positive sync enable second time) =
      BiplexCplxUnscrambler.Storage.outputData p positive (Blocks.bcuBramMap p) type sync enable left right second time := by
  unfold bcuBusOrigin
  rw [origin_barrel_map (evaluateBcuOrigin p type left right)]
  simp only [bcu_child_origin_payload]
  rfl

/-- The public generated netlist and its literal requested slice expose exactly
the value associated with the same independently tracked whole-bus origin. -/
theorem biplex_origin_payload (network : Network) (env : Environment network)
    (core : CoreTrace) (time stream lane : Nat) :
    (biplexTrace network env core time).data stream lane = some
      ⟨2 * (directWidth network.source).toNat,
       evaluateBcuOrigin (bcuConfig network) (bcuType network)
         (completedCoreData env core false) (completedCoreData env core true)
         (bcuBusOrigin (bcuConfig network) (bcu_config_positive network)
           (completedCoreSync env core) (completedCoreEnable env core)
           (decide (lane % 2 = 1)) time) /
         2 ^ ((bcuType network).w -
           (stream * halfLanes network.source + lane / 2) *
             (2 * (directWidth network.source).toNat) -
           2 * (directWidth network.source).toNat) %
         2 ^ (2 * (directWidth network.source).toNat)⟩ := by
  rw [bcu_origin_payload]
  exact (biplex_contract network env core).data time stream lane

structure RootEvent where
  clock : Nat
  stream : Nat
  lane : Nat
  deriving DecidableEq

/-- Source slot order before biplex arithmetic: stream-major even/odd lanes.
The clock is an unbounded identity, not a frame number inferred from payload. -/
def rootBusEvent (p : Parameters) (time : Nat) (second : Bool) (index : Nat) : RootEvent :=
  ⟨time, index / halfLanes p, 2 * (index % halfLanes p) + if second then 1 else 0⟩

theorem root_bus_event_unique (p : Parameters) (firstTime secondTime firstIndex secondIndex : Nat)
    (firstSide secondSide : Bool)
    (same : rootBusEvent p firstTime firstSide firstIndex =
      rootBusEvent p secondTime secondSide secondIndex) :
    firstTime = secondTime ∧ firstSide = secondSide ∧ firstIndex = secondIndex := by
  have clocks := congrArg RootEvent.clock same
  have streams := congrArg RootEvent.stream same
  have lanes := congrArg RootEvent.lane same
  change firstTime = secondTime at clocks
  change firstIndex / halfLanes p = secondIndex / halfLanes p at streams
  have quotFirst := Nat.div_add_mod firstIndex (halfLanes p)
  have quotSecond := Nat.div_add_mod secondIndex (halfLanes p)
  cases firstSide <;> cases secondSide <;>
    simp only [rootBusEvent, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at lanes ⊢ <;>
    first
    | omega
    | exact ⟨clocks, True.intro, by rw [streams] at quotFirst; omega⟩

/-- A provenance expression keeps the complete arithmetic tree, not a single
sample pretending to be an FFT output. Packing and Slice nodes retain their
actual bit geometry, including source defects. No payload is stored here. -/
inductive DataAncestry
  | input (event : RootEvent)
  | pack (componentWidth : Nat) (values : List DataAncestry)
  | slice (actualWidth requestedWidth index : Nat) (source : DataAncestry)
  | truncate (width : Nat) (source : DataAncestry)
  | coreStartup
  | coreAbsent (clock : Nat) (second : Bool)
  | coreCompletion (clock : Nat) (second : Bool)
  | coreArithmetic (stage : Int) (second : Bool) (twiddleClock : Nat)
      (a bReal bImag : DataAncestry)
  | bcuRegisterStartup
  | bcuMemoryInitial (second : Bool) (address : Nat)
  | directStartup
  | directCompletion (stage group clock : Nat) (second : Bool)
  | directArithmetic (stage group : Nat) (second : Bool) (twiddleClock : Nat)
      (a bReal bImag : DataAncestry)
  | directAbsent (clock stream lane : Nat)
  | finalCompletion (clock stream lane : Nat)
  | finalUnattributed (clock stream lane : Nat)

def coreInputAncestry (p : Parameters) (time : Nat) (second : Bool) : DataAncestry :=
  .pack (inputWordWidth p) ((List.range (busLanes p)).map fun index =>
    .input (rootBusEvent p time second index))

/-- The root identities select the actual values packed onto the core's two
input ports, with precisely the source's ordering and component truncation. -/
theorem core_input_event_payload (p : Parameters) (input : Nat → Input) (time : Nat) :
    (coreInput p input time).pol1 = FftDirectFamily.packUniform (inputWordWidth p)
      ((List.range (busLanes p)).map fun index =>
        let event := rootBusEvent p time false index
        (input event.clock).data event.stream event.lane) ∧
    (coreInput p input time).pol2 = FftDirectFamily.packUniform (inputWordWidth p)
      ((List.range (busLanes p)).map fun index =>
        let event := rootBusEvent p time true index
        (input event.clock).data event.stream event.lane) := by
  exact ⟨rfl, rfl⟩

def liftCoreLineage (p : Parameters) : Blocks.BiplexCoreFamily.Lineage → DataAncestry
  | .input time second => coreInputAncestry p time second
  | .startup => .coreStartup
  | .absentWire time second => .coreAbsent time second
  | .arithmetic stage second clock a real imag =>
      .coreArithmetic stage second clock
        (liftCoreLineage p a) (liftCoreLineage p real) (liftCoreLineage p imag)

/-- The lifted core tree inherits the accepted independent enabled-history and
last-writer contributor specification for each arithmetic stage. -/
theorem core_lineage_specification (p : Parameters)
    (stage : Blocks.BiplexCoreFamily.StageConfig)
    (policy : Blocks.BiplexCoreFamily.StagePolicy)
    (coefficients : Blocks.BiplexCoreFamily.StageCoefficients stage)
    (input : Nat → Blocks.FftStageNFamily.Input) (previous : CoreTrace)
    (time : Nat) (second : Bool) :
    liftCoreLineage p (Blocks.BiplexCoreFamily.stageLineage stage policy coefficients
      input previous time second) =
    liftCoreLineage p (Blocks.BiplexCoreFamily.stageLineageSpecification stage policy
      coefficients input previous time second) := by
  rw [Blocks.BiplexCoreFamily.lineage_function_contract]

def liftBcuOrigin (p : Parameters) (core : CoreTrace) : BcuBusOrigin → DataAncestry
  | .core time second =>
      if (Blocks.BiplexCoreFamily.selectedWord (core.values time) second).isSome then
        liftCoreLineage p (core.lineage time second)
      else .coreCompletion time second
  | .registerStartup => .bcuRegisterStartup
  | .memoryInitial second address => .bcuMemoryInitial second address

def biplexAncestry (network : Network) (env : Environment network) (input : Nat → Input)
    (time stream lane : Nat) : DataAncestry :=
  let core := coreTrace network env input
  .slice (bcuType network).w (2 * (directWidth network.source).toNat)
    (stream * halfLanes network.source + lane / 2)
    (liftBcuOrigin network.source core
      (bcuBusOrigin (bcuConfig network) (bcu_config_positive network)
        (completedCoreSync env core) (completedCoreEnable env core)
        (decide (lane % 2 = 1)) time))

/-- Entry ordering of fft_direct is sample-major with streams adjacent. It is
kept distinct from the stream-major even/odd input buses of biplex_core. -/
def directEntryAncestry (network : Network) (env : Environment network)
    (input : Nat → Input) (time : Nat) (second : Bool) : DataAncestry :=
  let p := network.direct.source
  .pack (FftDirectFamily.entryComponentWordWidth p)
    ((List.range (FftDirectFamily.firstHalfLanes p)).map fun index =>
      biplexAncestry network env input time (index % FftDirectFamily.streamCount p)
        (index / FftDirectFamily.streamCount p +
          if second then 2 ^ (FftDirectFamily.stageCount p - 1) else 0))

def substituteDirectContributors (stage group : Nat) (second : Bool)
    (operand : Nat → Bool → DataAncestry) :
    Option ButterflyDirectFamily.Contributors → DataAncestry
  | none => .directStartup
  | some contributors =>
      .directArithmetic stage group second contributors.twiddleClock
        (contributors.a.elim .directStartup (fun time => operand time false))
        (contributors.bReal.elim .directStartup (fun time => operand time true))
        (contributors.bImag.elim .directStartup (fun time => operand time true))

def directInternalAncestry (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group : Nat) (previous : Nat → Bool → DataAncestry)
    (time : Nat) (second : Bool) : DataAncestry :=
  match FftDirectFamily.selectedButterflyBus group
      (FftDirectFamily.stageTrace network.direct env.direct (tailInput network env input)
        stage (group / 2) time) with
  | none => .directCompletion (stage + 1) group time second
  | some word => .slice word.width
      (FftDirectFamily.intermediateHalfWidth network.direct.source stage)
      (if second then 1 else 0) (previous time (decide (group % 2 ≠ 0)))

/-- Recursive substitution follows the actual generated butterfly tree. All
three operand identities survive even when real and imaginary payloads agree.
An absent numerical interstage wire is a completion label, not an input tag. -/
def directStageAncestry (network : Network) (env : Environment network)
    (input : Nat → Input) : Nat → Nat → Nat → Bool → DataAncestry
  | 0, group, time, second =>
      substituteDirectContributors 0 group second (directEntryAncestry network env input)
        (FftDirectFamily.stageContributors network.direct env.direct
          (tailInput network env input) 0 group time)
  | stage + 1, group, time, second =>
      substituteDirectContributors (stage + 1) group second
        (directInternalAncestry network env input stage group
          (directStageAncestry network env input stage (group / 2)))
        (FftDirectFamily.stageContributors network.direct env.direct
          (tailInput network env input) (stage + 1) group time)

def directOperandAncestry (network : Network) (env : Environment network)
    (input : Nat → Input) : Nat → Nat → Nat → Bool → DataAncestry
  | 0, _group => directEntryAncestry network env input
  | stage + 1, group => directInternalAncestry network env input stage group
      (directStageAncestry network env input stage (group / 2))

theorem direct_ancestry_unfold (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group time : Nat) (second : Bool) :
    directStageAncestry network env input stage group time second =
      substituteDirectContributors stage group second
        (directOperandAncestry network env input stage group)
        (FftDirectFamily.stageContributors network.direct env.direct
          (tailInput network env input) stage group time) := by
  cases stage <;> rfl

/-- Exact local arithmetic progress follows the accepted butterfly's event
tracker. It holds for every clock history; enable gates sideband validity,
not these arithmetic pipelines. Startup and absent wires remain explicit. -/
theorem direct_ancestry_delivery (network : Network) (env : Environment network)
    (input : Nat → Input) (stage group event : Nat) (second : Bool) :
    directStageAncestry network env input stage group
      (event + FftDirectFamily.childDataLatency network.direct env.direct stage group) second =
    .directArithmetic stage group second
      (event + ButterflyDirectFamily.twiddleLatency (network.direct.child stage group)
        (env.direct.coefficients stage group))
      (directOperandAncestry network env input stage group event false)
      (directOperandAncestry network env input stage group event true)
      (directOperandAncestry network env input stage group event true) := by
  rw [direct_ancestry_unfold, FftDirectFamily.child_contributors_delivery]
  rfl

def directOutputAncestry (network : Network) (env : Environment network)
    (input : Nat → Input) (time stream lane : Nat) : DataAncestry :=
  let p := network.direct.source
  let internal := FftDirectFamily.bitReverse (FftDirectFamily.stageCount p) lane
  let last := FftDirectFamily.stageCount p - 1
  match FftDirectFamily.selectedButterflyBus internal
      (FftDirectFamily.stageTrace network.direct env.direct (tailInput network env input)
        last (internal / 2) time) with
  | none => .directAbsent time stream lane
  | some word => .slice word.width (FftDirectFamily.finalWordWidth p) stream
      (directStageAncestry network env input last (internal / 2) time
        (decide (internal % 2 ≠ 0)))

def finalInputAncestry (network : Network) (env : Environment network)
    (input : Nat → Input) (time stream lane : Nat) : DataAncestry :=
  match (directTrace network env input
      (biplexTrace network env (coreTrace network env input)) time).data stream lane with
  | none => .finalCompletion time stream lane
  | some _ => directOutputAncestry network env input time stream lane

/-- Optional final reordering substitutes a clock/stream/lane identity produced
by the accepted transposer and last-writer RAM model. `finalUnattributed` means
that accepted event tracker has no input identity; no startup-delivery claim
is fabricated for that word. The numerical wire contract still covers it. -/
def publicAncestry (network : Network) (env : Environment network) (input : Nat → Input)
    (time stream lane : Nat) : DataAncestry :=
  match network.final with
  | .bypass _ => directOutputAncestry network env input time stream lane
  | .reorder config _ _ =>
      match FftUnscrambler.originalEvent config
          (finalInput network env (directTrace network env input
            (biplexTrace network env (coreTrace network env input)))) env.finalInitial
          time stream lane with
      | none => .finalUnattributed time stream lane
      | some original => .truncate (2 * (finalWidth network.source).toNat)
          (finalInputAncestry network env input original.clock original.stream original.lane)

theorem bypass_ancestry_substitution (network : Network) (env : Environment network)
    (input : Nat → Input) (disabled : network.source.unscramble = false)
    (time stream lane : Nat) :
    publicAncestry network env input time stream lane =
      directOutputAncestry network env input time stream lane := by
  unfold publicAncestry
  cases network.final with
  | bypass _ => rfl
  | reorder _ enabled _ => simp only [disabled, Bool.false_eq_true] at enabled

/-- Public arithmetic ancestry and the public numerical payload refer to the
same accepted final event. The proof neither searches for an equal value nor
assumes the selected child is correct. Arbitrary service histories are allowed;
the explicit present-event premise is the event tracker result at this clock. -/
theorem reordered_ancestry_substitution (network : Network) (env : Environment network)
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
    publicAncestry network env input time stream lane =
      .truncate (2 * (finalWidth network.source).toNat)
        (finalInputAncestry network env input original.clock original.stream original.lane) ∧
    (execute network env input time).data stream lane = some
      ⟨2 * (finalWidth network.source).toNat,
       (finalInput network env (directTrace network env input
          (biplexTrace network env (coreTrace network env input)))).data
          original.clock original.stream original.lane %
            2 ^ (2 * (finalWidth network.source).toNat)⟩ := by
  have payload := reordered_event_payload network env input config enabled ready selected
    time stream lane hs hl original origin
  refine ⟨payload.1, ?_, payload.2⟩
  simp only [publicAncestry, selected, origin]

/-- No duplicated serviced final event: the actual single-buffer mode is
derived from the selected successful resolver, and both valid gates are
explicit. No infinite-service hypothesis
or payload injectivity is required. An FFT arithmetic tree may legitimately
reuse a root event in several output bins; that is different from RAM delivery
of the same direct-output event twice. -/
theorem final_event_no_duplication (network : Network) (env : Environment network)
    (input : Nat → Input) (config : FftUnscrambler.CircuitConfig)
    (enabled : network.source.unscramble = true)
    (ready : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters network.source))
      (unscramblerParameters network.source) network.finalSyncEnable = .ok config)
    (_selected : network.final = .reorder config enabled ready)
    (first second stream stream' : Nat)
    (lane lane' : Fin (FftUnscrambler.laneCount config))
    (original : FftUnscrambler.InputEvent)
    (valid : (FftUnscrambler.reorderAt config
      (finalInput network env (directTrace network env input
        (biplexTrace network env (coreTrace network env input)))) env.finalInitial first).valid = true)
    (valid' : (FftUnscrambler.reorderAt config
      (finalInput network env (directTrace network env input
        (biplexTrace network env (coreTrace network env input)))) env.finalInitial second).valid = true)
    (present : FftUnscrambler.originalEvent config
      (finalInput network env (directTrace network env input
        (biplexTrace network env (coreTrace network env input)))) env.finalInitial
      first stream lane.val = some original)
    (present' : FftUnscrambler.originalEvent config
      (finalInput network env (directTrace network env input
        (biplexTrace network env (coreTrace network env input)))) env.finalInitial
      second stream' lane'.val = some original) :
    first = second ∧ stream = stream' ∧ lane = lane' := by
  have childReady := (FftUnscrambler.resolveCircuit_source _ _ _ config ready).2.2.1
  have single := FftUnscrambler.child_ready_single_buffer _ _ childReady rfl rfl
  exact FftUnscrambler.original_event_no_duplication config _ env.finalInitial
    first second stream stream' lane lane' original single valid valid' present present'

def FinalAncestryContract (network : Network) (env : Environment network)
    (input : Nat → Input) : Prop :=
  match network.final with
  | .bypass _ => ∀ time stream lane,
      publicAncestry network env input time stream lane =
        directOutputAncestry network env input time stream lane
  | .reorder config _ _ => ∀ time stream lane,
      stream < streams network.source → lane < lanes network.source →
      ∀ original : FftUnscrambler.InputEvent,
      FftUnscrambler.originalEvent config
        (finalInput network env (directTrace network env input
          (biplexTrace network env (coreTrace network env input)))) env.finalInitial
        time stream lane = some original →
      original.stream = stream ∧
      publicAncestry network env input time stream lane =
        .truncate (2 * (finalWidth network.source).toNat)
          (finalInputAncestry network env input original.clock original.stream original.lane) ∧
      (execute network env input time).data stream lane = some
        ⟨2 * (finalWidth network.source).toNat,
         (finalInput network env (directTrace network env input
            (biplexTrace network env (coreTrace network env input)))).data
            original.clock original.stream original.lane %
              2 ^ (2 * (finalWidth network.source).toNat)⟩

theorem final_ancestry_contract (network : Network) (env : Environment network)
    (input : Nat → Input) : FinalAncestryContract network env input := by
  cases selected : network.final with
  | bypass disabled =>
      simp only [FinalAncestryContract, selected]
      exact fun time stream lane => bypass_ancestry_substitution network env input
        disabled time stream lane
  | reorder config enabled ready =>
      simp only [FinalAncestryContract, selected]
      exact fun time stream lane hs hl original origin =>
        reordered_ancestry_substitution network env input config enabled ready selected
          time stream lane hs hl original origin

/-- Closed composition theorem: the actual numerical execution satisfies the
independent family relation; each direct operand tree substitutes the actual
BCU memory event; and every lifted core stage agrees with its independent
storage contributor specification. No child output law is a hypothesis. -/
theorem composed_provenance_contract (network : Network) (env : Environment network)
    (input : Nat → Input) :
    FamilyContract network env input (execute network env input) ∧
    (∀ time stream lane,
      (biplexTrace network env (coreTrace network env input) time).data stream lane = some
        ⟨2 * (directWidth network.source).toNat,
         evaluateBcuOrigin (bcuConfig network) (bcuType network)
           (completedCoreData env (coreTrace network env input) false)
           (completedCoreData env (coreTrace network env input) true)
           (bcuBusOrigin (bcuConfig network) (bcu_config_positive network)
             (completedCoreSync env (coreTrace network env input))
             (completedCoreEnable env (coreTrace network env input))
             (decide (lane % 2 = 1)) time) /
           2 ^ ((bcuType network).w -
             (stream * halfLanes network.source + lane / 2) *
               (2 * (directWidth network.source).toNat) -
             2 * (directWidth network.source).toNat) %
           2 ^ (2 * (directWidth network.source).toNat)⟩) ∧
    (∀ stage group event second,
      directStageAncestry network env input stage group
        (event + FftDirectFamily.childDataLatency network.direct env.direct stage group) second =
      .directArithmetic stage group second
        (event + ButterflyDirectFamily.twiddleLatency (network.direct.child stage group)
          (env.direct.coefficients stage group))
        (directOperandAncestry network env input stage group event false)
        (directOperandAncestry network env input stage group event true)
        (directOperandAncestry network env input stage group event true)) ∧
    FinalAncestryContract network env input := by
  exact ⟨full_contract network env input,
    fun time stream lane => biplex_origin_payload network env (coreTrace network env input)
      time stream lane,
    (fun stage group event second => direct_ancestry_delivery network env input
      stage group event second), final_ancestry_contract network env input⟩

end Casper.FftFamily
