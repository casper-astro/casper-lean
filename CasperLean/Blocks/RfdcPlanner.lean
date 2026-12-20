import CasperLean.Blocks.RfdcConfig
import CasperLean.Core.Ports

/-! Source-shaped ordered interface request planner for rfdc_mask.m.
ADC data pairs precede DAC data pairs and all RTS pairs follow both.
Stream-name aliasing remains distinct from the repaired ordinal partition. -/
namespace Casper.Blocks.Rfdc

def adcChannels (arch : Architecture) (enabled : Bool) (tile slice : Nat)
    (c : SliceConfig) (previous : MixerMode) : Except Fault (List Nat) :=
  if !enabled then .ok [] else
  if arch = .quad then
    if c.mixerOff then .ok [] else .ok [slice]
  else if c.dataMode = .real then .ok [2 * slice]
  else if c.mixerMode = .realIq then .ok [2 * slice, 2 * slice + 1]
  else if c.mixerMode = .iqIq then .ok [slice]
  else if slice % 2 = 1 then
    if previous = .iqIq then .ok [] else .error (.oddMixer tile slice)
  else .error (.evenMixer tile slice)

/-- Independent permitted-result table. The non-Real branch includes raw other strings. -/
def AdcChannelContract (arch : Architecture) (enabled : Bool) (t a : Nat)
    (c : SliceConfig) (previous : MixerMode) (out : Except Fault (List Nat)) : Prop :=
  (enabled = false ∧ out = .ok []) ∨
  (enabled = true ∧
   ((arch = .quad ∧
      ((c.mixerOff = true ∧ out = .ok []) ∨
       (c.mixerOff = false ∧ out = .ok [a]))) ∨
    (arch = .dual ∧
      ((c.dataMode = .real ∧ out = .ok [2 * a]) ∨
       (c.dataMode ≠ .real ∧
        ((c.mixerMode = .realIq ∧ out = .ok [2 * a, 2 * a + 1]) ∨
         (c.mixerMode = .iqIq ∧ out = .ok [a]) ∨
         (c.mixerMode ≠ .realIq ∧ c.mixerMode ≠ .iqIq ∧
          ((a % 2 = 1 ∧ previous = .iqIq ∧ out = .ok []) ∨
           (a % 2 = 1 ∧ previous ≠ .iqIq ∧ out = .error (.oddMixer t a)) ∨
           (a % 2 ≠ 1 ∧ out = .error (.evenMixer t a))))))))))

theorem adc_channel_contract (arch : Architecture) (enabled : Bool) (t a : Nat)
    (c : SliceConfig) (previous : MixerMode) (out : Except Fault (List Nat)) :
    adcChannels arch enabled t a c previous = out ↔
      AdcChannelContract arch enabled t a c previous out := by
  cases enabled with
  | false => simp [adcChannels, AdcChannelContract] <;> exact eq_comm
  | true =>
    cases arch with
    | quad =>
      cases ho : c.mixerOff <;> simp [adcChannels, AdcChannelContract, ho] <;> exact eq_comm
    | dual =>
      by_cases hd : c.dataMode = .real
      · simp [adcChannels, AdcChannelContract, hd] <;> exact eq_comm
      · by_cases hr : c.mixerMode = .realIq
        · simp [adcChannels, AdcChannelContract, hd, hr] <;> exact eq_comm
        · by_cases hi : c.mixerMode = .iqIq
          · simp [adcChannels, AdcChannelContract, hd, hr, hi] <;> exact eq_comm
          · by_cases hp : a % 2 = 1 <;> by_cases hprev : previous = .iqIq <;>
              simp [adcChannels, AdcChannelContract, hd, hr, hi, hp, hprev] <;> exact eq_comm

def dacChannels (arch : Architecture) (enabled : Bool) (slice : Nat)
    (c : SliceConfig) : List Nat :=
  if !enabled then [] else
  if arch = .quad then if c.mixerOff then [] else [slice]
  else if c.dataMode = .real then [slice]
  else if slice = 0 ∨ slice = 2 then [slice] else []

def DacChannelContract (arch : Architecture) (enabled : Bool) (a : Nat)
    (c : SliceConfig) (out : List Nat) : Prop :=
  (enabled = false ∧ out = []) ∨
  (enabled = true ∧
    ((arch = .quad ∧
      ((c.mixerOff = true ∧ out = []) ∨ (c.mixerOff = false ∧ out = [a]))) ∨
     (arch = .dual ∧
      ((c.dataMode = .real ∧ out = [a]) ∨
       (c.dataMode ≠ .real ∧
        (((a = 0 ∨ a = 2) ∧ out = [a]) ∨
         (a ≠ 0 ∧ a ≠ 2 ∧ out = [])))))))

theorem dac_channel_contract (arch : Architecture) (enabled : Bool) (a : Nat)
    (c : SliceConfig) (out : List Nat) :
    dacChannels arch enabled a c = out ↔ DacChannelContract arch enabled a c out := by
  cases arch <;> cases enabled <;> cases hd : c.dataMode <;> cases ho : c.mixerOff <;>
    by_cases h0 : a = 0 <;> by_cases h2 : a = 2 <;>
    simp [dacChannels, DacChannelContract, hd, ho, h0, h2, eq_comm]

inductive Direction where
  | adc | dac
  deriving DecidableEq

structure Stream where
  direction : Direction
  tile : Nat
  slice : Nat
  lane : Nat
  /-- Used by Gateway In; only a computed-but-unapplied request for Gateway Out. -/
  width : Int
  deriving DecidableEq

structure Job where
  tile : Nat
  slice : Nat
  deriving DecidableEq

def adcJobs (p : Platform) : List Job :=
  (List.range 4).flatMap fun t =>
    (List.range p.adcArchitecture.slices).map fun a => ⟨t, a⟩

def dacJobs (p : Platform) : List Job :=
  (List.range p.dacTiles).flatMap fun t =>
    (List.range p.dacArchitecture.slices).map fun a => ⟨t, a⟩

def adcStream (c : Config) (j : Job) (lane : Nat) : Stream :=
  ⟨.adc, j.tile, j.slice, lane, 16 * (c.adcSlice j.tile j.slice).samplesPerCycle⟩

def dacStream (c : Config) (j : Job) (lane : Nat) : Stream :=
  ⟨.dac, j.tile, j.slice, lane, 16 * (c.dacSlice j.tile j.slice).samplesPerCycle⟩

def adcJob (p : Platform) (c : Config) (j : Job) : Except Fault (List Stream) :=
  match adcChannels p.adcArchitecture
      (c.tileEnabled j.tile && (c.adcSlice j.tile j.slice).enabled)
      j.tile j.slice (c.adcSlice j.tile j.slice)
      (c.adcSlice j.tile (j.slice - 1)).mixerMode with
  | .error e => .error e
  | .ok lanes => .ok (lanes.map (adcStream c j))

def dacJob (p : Platform) (c : Config) (j : Job) : List Stream :=
  (dacChannels p.dacArchitecture
    (c.tileEnabled (4 + j.tile) && (c.dacSlice j.tile j.slice).enabled)
    j.slice (c.dacSlice j.tile j.slice)).map (dacStream c j)

def AdcJobContract (p : Platform) (c : Config) (j : Job)
    (out : Except Fault (List Stream)) : Prop :=
  ∃ result, AdcChannelContract p.adcArchitecture
      (c.tileEnabled j.tile && (c.adcSlice j.tile j.slice).enabled)
      j.tile j.slice (c.adcSlice j.tile j.slice)
      (c.adcSlice j.tile (j.slice - 1)).mixerMode result ∧
    out = match result with
      | .error e => .error e
      | .ok lanes => .ok (lanes.map (fun lane =>
          ⟨Direction.adc, j.tile, j.slice, lane, 16 * (c.adcSlice j.tile j.slice).samplesPerCycle⟩))

theorem adc_job_contract (p : Platform) (c : Config) (j : Job) :
    AdcJobContract p c j (adcJob p c j) := by
  refine ⟨_, (adc_channel_contract _ _ _ _ _ _ _).mp rfl, ?_⟩
  rfl

/-- Executable ordered short-circuit assembly. -/
def assemble {α β ε : Type} (f : α → Except ε (List β)) : List α → Except ε (List β)
  | [] => .ok []
  | x :: xs =>
    match f x with
    | .error e => .error e
    | .ok ys =>
      match assemble f xs with
      | .error e => .error e
      | .ok zs => .ok (ys ++ zs)

/-- Declarative composition relation, parameterized by an independent leaf relation. -/
inductive Assembly {α β ε : Type} (R : α → Except ε (List β) → Prop) :
    List α → Except ε (List β) → Prop where
  | empty : Assembly R [] (.ok [])
  | firstError {x xs e} : R x (.error e) → Assembly R (x :: xs) (.error e)
  | laterError {x xs ys e} : R x (.ok ys) → Assembly R xs (.error e) →
      Assembly R (x :: xs) (.error e)
  | success {x xs ys zs} : R x (.ok ys) → Assembly R xs (.ok zs) →
      Assembly R (x :: xs) (.ok (ys ++ zs))

theorem assembly_contract {α β ε : Type} (f : α → Except ε (List β))
    (R : α → Except ε (List β) → Prop) (leaf : ∀ x, R x (f x)) (xs : List α) :
    Assembly R xs (assemble f xs) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    cases hx : f x with
    | error e =>
      simpa [assemble, hx] using (Assembly.firstError (xs := xs) (hx ▸ leaf x))
    | ok ys =>
      cases hs : assemble f xs with
      | error e =>
        simpa [assemble, hx, hs] using
          (Assembly.laterError (R := R) (hx ▸ leaf x) (hs ▸ ih))
      | ok zs =>
        simpa [assemble, hx, hs] using
          (Assembly.success (R := R) (hx ▸ leaf x) (hs ▸ ih))

def adcStreams (p : Platform) (c : Config) : Except Fault (List Stream) :=
  assemble (adcJob p c) (adcJobs p)

def dacStreams (p : Platform) (c : Config) : List Stream :=
  (dacJobs p).flatMap (dacJob p c)

theorem adc_planner_contract (p : Platform) (c : Config) :
    Assembly (AdcJobContract p c) (adcJobs p) (adcStreams p c) :=
  assembly_contract _ _ (adc_job_contract p c) _

theorem dac_planner_contract (p : Platform) (c : Config) (j : Job) :
    ∃ lanes, DacChannelContract p.dacArchitecture
      (c.tileEnabled (4 + j.tile) && (c.dacSlice j.tile j.slice).enabled)
      j.slice (c.dacSlice j.tile j.slice) lanes ∧
      dacJob p c j = lanes.map (dacStream c j) := by
  refine ⟨_, (dac_channel_contract _ _ _ _ _).mp rfl, rfl⟩

structure NumberedPort where
  number : Nat
  stream : Stream
  deriving DecidableEq

def numberPorts (start : Nat) : List Stream → List NumberedPort
  | [] => []
  | x :: xs => ⟨start, x⟩ :: numberPorts (start + 1) xs

theorem numbering_preserves_streams (start : Nat) (xs : List Stream) :
    (numberPorts start xs).map NumberedPort.stream = xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => simp [numberPorts, ih]

theorem numbering_length (start : Nat) (xs : List Stream) :
    (numberPorts start xs).length = xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => simp [numberPorts, ih]

theorem numbering_head (start : Nat) (x : Stream) (xs : List Stream) :
    (numberPorts start (x :: xs)).head? = some ⟨start, x⟩ := by rfl

def enabledAdcSlices (p : Platform) (c : Config) (t : Nat) : List Nat :=
  (List.range p.adcArchitecture.slices).filter fun a => (c.adcSlice t a).enabled

def enabledAdcTiles (c : Config) : List Nat := (List.range 4).filter c.tileEnabled

def statusSuffixes (generation : Nat) : List String :=
  ["over_range", "over_threshold1", "over_threshold2", "over_voltage"] ++
  if generation > 1 then ["cm_over_voltage", "cm_under_voltage"] else []

def controlSuffixes (generation : Nat) : List String :=
  ["pl_event", "clear_or"] ++ if generation > 1 then ["clear_ov"] else []

def mtsSuffixEnabled (p : Platform) (c : Config) : Bool :=
  decide (p.generation > 1) && c.adcMts 0

structure RtsBundle where
  tile : Nat
  port : Nat
  statusWidth : Nat
  controlWidth : Nat
  deriving DecidableEq

def rtsBundle (p : Platform) (c : Config) (start t : Nat) : RtsBundle :=
  ⟨t, start,
   (statusSuffixes p.generation).length * (enabledAdcSlices p c t).length +
     if mtsSuffixEnabled p c then 1 else 0,
   (controlSuffixes p.generation).length * (enabledAdcSlices p c t).length +
     if mtsSuffixEnabled p c then 1 else 0⟩

def numberRts (p : Platform) (c : Config) (start : Nat) : List Nat → List RtsBundle
  | [] => []
  | t :: ts => rtsBundle p c start t :: numberRts p c (start + 1) ts

def rtsBundles (p : Platform) (c : Config) (start : Nat) : List RtsBundle :=
  if c.realtime then numberRts p c start (enabledAdcTiles c) else []

theorem rts_shape_contract (p : Platform) (c : Config) (n t : Nat) :
    (rtsBundle p c n t).statusWidth =
      (if p.generation > 1 then 6 else 4) * (enabledAdcSlices p c t).length +
        (if p.generation > 1 ∧ c.adcMts 0 = true then 1 else 0) ∧
    (rtsBundle p c n t).controlWidth =
      (if p.generation > 1 then 3 else 2) * (enabledAdcSlices p c t).length +
        (if p.generation > 1 ∧ c.adcMts 0 = true then 1 else 0) := by
  by_cases h : p.generation > 1 <;> cases hm : c.adcMts 0 <;>
    simp [rtsBundle, statusSuffixes, controlSuffixes, mtsSuffixEnabled, h, hm]

structure Plan where
  adc : List NumberedPort
  rts : List RtsBundle
  dac : List NumberedPort
  deriving DecidableEq

/-- add_rts_ports is called after the complete ADC and DAC drawing loops. -/
def connectPlan (p : Platform) (c : Config) (adcs : List Stream) : Plan :=
  ⟨numberPorts 1 adcs, rtsBundles p c (1 + adcs.length + (dacStreams p c).length),
   numberPorts (1 + adcs.length) (dacStreams p c)⟩

theorem connection_contract (p : Platform) (c : Config) (adcs : List Stream) :
    ((connectPlan p c adcs).adc.map NumberedPort.stream = adcs) ∧
    ((connectPlan p c adcs).dac.map NumberedPort.stream = dacStreams p c) ∧
    ((connectPlan p c adcs).adc.length = adcs.length) ∧
    ((connectPlan p c adcs).dac.length = (dacStreams p c).length) := by
  simp [connectPlan, numbering_preserves_streams, numbering_length]

/-- Every consecutive data ordinal is within its allocated half-open interval. -/
theorem numbered_port_bounds (start : Nat) (xs : List Stream) (q : NumberedPort)
    (h : q ∈ numberPorts start xs) : start ≤ q.number ∧ q.number < start + xs.length := by
  induction xs generalizing start with
  | nil => simp [numberPorts] at h
  | cons x xs ih =>
    simp only [numberPorts, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have hb := ih (start + 1) h
      simp only [List.length_cons]
      omega

theorem numbered_rts_bounds (p : Platform) (c : Config) (start : Nat) (ts : List Nat)
    (r : RtsBundle) (h : r ∈ numberRts p c start ts) :
    start ≤ r.port ∧ r.port < start + ts.length := by
  induction ts generalizing start with
  | nil => simp [numberRts] at h
  | cons t ts ih =>
    simp only [numberRts, List.mem_cons] at h
    rcases h with rfl | h
    · simp [rtsBundle]
    · have hb := ih (start + 1) h
      simp only [List.length_cons]
      omega

/-- Strict order for every DAC/RTS pair, including arbitrary enabled-tile selections. -/
theorem rts_dac_ports_disjoint (p : Platform) (c : Config) (adcs : List Stream)
    (r : RtsBundle) (q : NumberedPort)
    (hr : r ∈ (connectPlan p c adcs).rts) (hq : q ∈ (connectPlan p c adcs).dac) :
    q.number < r.port := by
  have hq' := numbered_port_bounds (1 + adcs.length) (dacStreams p c) q hq
  change r ∈ rtsBundles p c (1 + adcs.length + (dacStreams p c).length) at hr
  cases hc : c.realtime with
  | false => simp [rtsBundles, hc] at hr
  | true =>
    have hr' := numbered_rts_bounds p c
      (1 + adcs.length + (dacStreams p c).length) (enabledAdcTiles c) r
      (by simpa [rtsBundles, hc] using hr)
    omega

theorem rts_after_all_data (p : Platform) (c : Config) (adcs : List Stream)
    (r : RtsBundle) (hr : r ∈ (connectPlan p c adcs).rts) :
    1 + adcs.length + (dacStreams p c).length ≤ r.port := by
  change r ∈ rtsBundles p c (1 + adcs.length + (dacStreams p c).length) at hr
  cases hc : c.realtime with
  | false => simp [rtsBundles, hc] at hr
  | true =>
    exact (numbered_rts_bounds p c _ (enabledAdcTiles c) r
      (by simpa [rtsBundles, hc] using hr)).1

inductive Outcome where
  | skippedLibrary | skippedUnchanged | failed (fault : Fault) | generated (plan : Plan)
  deriving DecidableEq

def generateFresh (p : Platform) (c : Config) : Outcome :=
  match validateMts p c with
  | some e => .failed e
  | none =>
    match adcStreams p c with
    | .error e => .failed e
    | .ok adcs => .generated (connectPlan p c adcs)

def runResolved (p : Platform) (c : Config) : Outcome :=
  match validateTiles p c with
  | some e => .failed e
  | none =>
    match validateMts p c with
    | some e => .failed e
    | none => if shouldRebuild c then generateFresh p c else .skippedUnchanged

structure Request where
  isLibrary : Bool
  sysgenCount : Nat
  part : Part
  config : Config
  /-- Resolved auxiliary metadata; frontend validation and IP configuration are modeled separately. -/
  metadata : String → String

def runMask (request : Request) : Outcome :=
  if request.isLibrary then .skippedLibrary else
  match resolveArchitecture request.sysgenCount request.part with
  | .error e => .failed e
  | .ok p => runResolved p request.config

theorem library_early_return (request : Request) (h : request.isLibrary = true) :
    runMask request = .skippedLibrary := by simp [runMask, h]

theorem metadata_noninterference (request : Request) (metadata : String → String) :
    runMask { request with metadata := metadata } = runMask request := by rfl

theorem precheck_before_cache (p : Platform) (c : Config) (e : Fault)
    (h : validateTiles p c = some e) : runResolved p c = .failed e := by
  simp [runResolved, h]

theorem unchanged_requires_valid_mts (p : Platform) (c : Config)
    (h : validateTiles p c = none) (hm : validateMts p c = none)
    (hs : c.sameState = true) (hf : c.force = false) :
    runResolved p c = .skippedUnchanged := by
  simp [runResolved, h, hm, shouldRebuild, hs, hf]

theorem mts_checked_before_cache (p : Platform) (c : Config) (e : Fault)
    (h : validateTiles p c = none) (hm : validateMts p c = some e) :
    runResolved p c = .failed e := by simp [runResolved, h, hm]

theorem fresh_generation_contract (p : Platform) (c : Config) (adcs : List Stream)
    (hv : validateTiles p c = none) (hr : shouldRebuild c = true)
    (hm : validateMts p c = none) (ha : adcStreams p c = .ok adcs) :
    runResolved p c = .generated (connectPlan p c adcs) ∧
    Assembly (AdcJobContract p c) (adcJobs p) (.ok adcs) ∧
    (connectPlan p c adcs).adc.map NumberedPort.stream = adcs ∧
    (connectPlan p c adcs).dac.map NumberedPort.stream = dacStreams p c := by
  refine ⟨?_, ha ▸ adc_planner_contract p c, ?_, ?_⟩
  · simp [runResolved, generateFresh, hv, hr, hm, ha]
  · exact (connection_contract p c adcs).1
  · exact (connection_contract p c adcs).2.1


/-- Independent relation for consecutive, one-based port numbering. -/
inductive PortLayout : Nat → List Stream → List NumberedPort → Prop where
  | empty (start) : PortLayout start [] []
  | next {start x xs ports} : PortLayout (start + 1) xs ports →
      PortLayout start (x :: xs) (⟨start, x⟩ :: ports)

theorem port_layout_contract (start : Nat) (xs : List Stream) :
    PortLayout start xs (numberPorts start xs) := by
  induction xs generalizing start with
  | nil => exact .empty start
  | cons x xs ih => exact .next (ih (start + 1))

def DacJobContract (p : Platform) (c : Config) (j : Job) (out : List Stream) : Prop :=
  ∃ lanes, DacChannelContract p.dacArchitecture
    (c.tileEnabled (4 + j.tile) && (c.dacSlice j.tile j.slice).enabled)
    j.slice (c.dacSlice j.tile j.slice) lanes ∧
    out = lanes.map (fun lane =>
      ⟨Direction.dac, j.tile, j.slice, lane, 16 * (c.dacSlice j.tile j.slice).samplesPerCycle⟩)

inductive PureAssembly {α β : Type} (R : α → List β → Prop) : List α → List β → Prop where
  | empty : PureAssembly R [] []
  | next {x xs ys zs} : R x ys → PureAssembly R xs zs →
      PureAssembly R (x :: xs) (ys ++ zs)

theorem pure_assembly_contract {α β : Type} (f : α → List β)
    (R : α → List β → Prop) (leaf : ∀ x, R x (f x)) (xs : List α) :
    PureAssembly R xs (xs.flatMap f) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih => exact .next (leaf x) ih

theorem dac_assembly_contract (p : Platform) (c : Config) :
    PureAssembly (DacJobContract p c) (dacJobs p) (dacStreams p c) := by
  apply pure_assembly_contract
  intro j
  exact dac_planner_contract p c j

/-- RTS shape table independent of suffix-list execution. -/
def RtsRecordContract (p : Platform) (c : Config) (number tile : Nat) (r : RtsBundle) : Prop :=
  r.tile = tile ∧ r.port = number ∧
  r.statusWidth = (if p.generation > 1 then 6 else 4) *
    (enabledAdcSlices p c tile).length +
    (if p.generation > 1 ∧ c.adcMts 0 = true then 1 else 0) ∧
  r.controlWidth = (if p.generation > 1 then 3 else 2) *
    (enabledAdcSlices p c tile).length +
    (if p.generation > 1 ∧ c.adcMts 0 = true then 1 else 0)

inductive RtsLayout (p : Platform) (c : Config) : Nat → List Nat → List RtsBundle → Prop where
  | empty (n) : RtsLayout p c n [] []
  | next {n t ts r rs} : RtsRecordContract p c n t r →
      RtsLayout p c (n + 1) ts rs → RtsLayout p c n (t :: ts) (r :: rs)

theorem rts_layout_contract (p : Platform) (c : Config) (start : Nat) (tiles : List Nat) :
    RtsLayout p c start tiles (numberRts p c start tiles) := by
  induction tiles generalizing start with
  | nil => exact .empty start
  | cons t ts ih =>
    exact .next ⟨rfl, rfl, (rts_shape_contract p c start t).1,
      (rts_shape_contract p c start t).2⟩ (ih (start + 1))

/-- Complete ordered request-log contract. Physical uniqueness is separate. -/
def PlanContract (p : Platform) (c : Config) (plan : Plan) : Prop :=
  ∃ adcs dacs,
    Assembly (AdcJobContract p c) (adcJobs p) (.ok adcs) ∧
    PureAssembly (DacJobContract p c) (dacJobs p) dacs ∧
    PortLayout 1 adcs plan.adc ∧
    PortLayout (1 + adcs.length) dacs plan.dac ∧
    ((c.realtime = false ∧ plan.rts = []) ∨
     (c.realtime = true ∧ RtsLayout p c (1 + adcs.length + dacs.length) (enabledAdcTiles c) plan.rts))

theorem plan_contract (p : Platform) (c : Config) (adcs : List Stream)
    (h : Assembly (AdcJobContract p c) (adcJobs p) (.ok adcs)) :
    PlanContract p c (connectPlan p c adcs) := by
  refine ⟨adcs, dacStreams p c, h, dac_assembly_contract p c,
    port_layout_contract 1 adcs, port_layout_contract _ _, ?_⟩
  cases hr : c.realtime with
  | false => exact Or.inl ⟨rfl, by simp [connectPlan, rtsBundles, hr]⟩
  | true =>
    apply Or.inr
    refine ⟨rfl, ?_⟩
    simpa [connectPlan, rtsBundles, hr] using
      rts_layout_contract p c (1 + adcs.length + (dacStreams p c).length) (enabledAdcTiles c)

def FreshContract (p : Platform) (c : Config) (out : Outcome) : Prop :=
  (∃ e, MtsContract p c (some e) ∧ out = .failed e) ∨
  (MtsContract p c none ∧
    ((∃ e, Assembly (AdcJobContract p c) (adcJobs p) (.error e) ∧ out = .failed e) ∨
     (∃ plan, PlanContract p c plan ∧ out = .generated plan)))

def ResolvedContract (p : Platform) (c : Config) (out : Outcome) : Prop :=
  (∃ e, TileValidationContract p c (some e) ∧ out = .failed e) ∨
  (TileValidationContract p c none ∧
    ((∃ e, MtsContract p c (some e) ∧ out = .failed e) ∨
     (MtsContract p c none ∧
       ((c.sameState = true ∧ c.force = false ∧ out = .skippedUnchanged) ∨
        ((c.sameState = false ∨ c.force = true) ∧ FreshContract p c out)))))

/-- Public total result contract: it never assumes the planner's desired answer. -/
def MaskContract (request : Request) (out : Outcome) : Prop :=
  (request.isLibrary = true ∧ out = .skippedLibrary) ∨
  (request.isLibrary = false ∧
    ((∃ e, ArchitectureContract request.sysgenCount request.part (.error e) ∧ out = .failed e) ∨
     (∃ p, ArchitectureContract request.sysgenCount request.part (.ok p) ∧
        ResolvedContract p request.config out)))

theorem fresh_contract (p : Platform) (c : Config) : FreshContract p c (generateFresh p c) := by
  cases hm : validateMts p c with
  | some e =>
    exact Or.inl ⟨e, (mts_validation_contract p c _).mp hm, by simp [generateFresh, hm]⟩
  | none =>
    apply Or.inr
    refine ⟨(mts_validation_contract p c _).mp hm, ?_⟩
    cases ha : adcStreams p c with
    | error e =>
      exact Or.inl ⟨e, ha ▸ adc_planner_contract p c, by simp [generateFresh, hm, ha]⟩
    | ok adcs =>
      exact Or.inr ⟨connectPlan p c adcs, plan_contract p c adcs (ha ▸ adc_planner_contract p c),
        by simp [generateFresh, hm, ha]⟩

theorem resolved_contract (p : Platform) (c : Config) : ResolvedContract p c (runResolved p c) := by
  cases hv : validateTiles p c with
  | some e =>
    exact Or.inl ⟨e, hv ▸ tile_validation_contract p c, by simp [runResolved, hv]⟩
  | none =>
    apply Or.inr
    refine ⟨hv ▸ tile_validation_contract p c, ?_⟩
    cases hm : validateMts p c with
    | some e =>
      exact Or.inl ⟨e, (mts_validation_contract p c _).mp hm, by simp [runResolved, hv, hm]⟩
    | none =>
      apply Or.inr
      refine ⟨(mts_validation_contract p c _).mp hm, ?_⟩
      cases hr : shouldRebuild c with
      | true =>
        exact Or.inr ⟨(rebuild_contract c).mp hr,
          by simpa [runResolved, hv, hm, hr] using fresh_contract p c⟩
      | false =>
        have hs : c.sameState = true ∧ c.force = false := by
          cases hh : c.sameState <;> cases hf : c.force <;> simp_all [shouldRebuild]
        exact Or.inl ⟨hs.1, hs.2, by simp [runResolved, hv, hm, hr]⟩

theorem mask_contract (request : Request) : MaskContract request (runMask request) := by
  cases hl : request.isLibrary with
  | true => exact Or.inl ⟨hl, by simp [runMask, hl]⟩
  | false =>
    apply Or.inr
    refine ⟨hl, ?_⟩
    cases ha : resolveArchitecture request.sysgenCount request.part with
    | error e =>
      exact Or.inl ⟨e, (architecture_resolution _ _ _).mp ha, by simp [runMask, hl, ha]⟩
    | ok p =>
      exact Or.inr ⟨p, (architecture_resolution _ _ _).mp ha,
        by simpa [runMask, hl, ha] using resolved_contract p request.config⟩


/-- Productive source configurations used to rule out vacuity. -/
def oneAdc (samples : Int) : Config :=
  { tileEnabled := fun t => t == 0
    adcSlice := fun t a => ⟨t == 0 && a == 0, .real, false, .realReal, samples⟩
    dacSlice := fun _ _ => disabledSlice
    adcMts := fun _ => false, dacMts := fun _ => false, realtime := false, sameState := false, force := false }

def oneDac (samples : Int) : Config :=
  { tileEnabled := fun t => t == 4
    adcSlice := fun _ _ => disabledSlice
    dacSlice := fun t a => ⟨t == 0 && a == 0, .real, false, .realReal, samples⟩
    adcMts := fun _ => false, dacMts := fun _ => false, realtime := false, sameState := false, force := false }

def oneAdcExpected (samples : Int) : Plan :=
  ⟨[⟨1, ⟨.adc, 0, 0, 0, 16 * samples⟩⟩], [], []⟩

def oneDacExpected (samples : Int) : Plan :=
  ⟨[], [], [⟨1, ⟨.dac, 0, 0, 0, 16 * samples⟩⟩]⟩

theorem productive_adc_dual (samples : Int) :
    runResolved platform28 (oneAdc samples) = .generated (oneAdcExpected samples) := by rfl

theorem productive_adc_quad (samples : Int) :
    runResolved platform49 (oneAdc samples) = .generated (oneAdcExpected samples) := by rfl

theorem productive_dac_quad (samples : Int) :
    runResolved platform28 (oneDac samples) = .generated (oneDacExpected samples) := by rfl

theorem productive_dac_dual (samples : Int) :
    runResolved platform48 (oneDac samples) = .generated (oneDacExpected samples) := by rfl

theorem productive_positive_width (samples : Int) (h : 0 < samples) :
    ∃ plan, runResolved platform28 (oneAdc samples) = .generated plan ∧
      ∃ q ∈ plan.adc, 0 < q.stream.width := by
  refine ⟨oneAdcExpected samples, productive_adc_dual samples, ?_⟩
  refine ⟨⟨1, ⟨.adc, 0, 0, 0, 16 * samples⟩⟩, by simp [oneAdcExpected], ?_⟩
  change 0 < 16 * samples
  omega

def suppressedQuad : Config :=
  { oneAdc 8 with adcSlice := fun t a => ⟨t == 0 && a == 0, .iq, true, .iqIq, 8⟩ }

theorem successful_empty_configuration :
    runResolved platform49 suppressedQuad = .generated ⟨[], [], []⟩ := by decide

theorem zero_width_is_requested :
    runResolved platform28 (oneAdc 0) = .generated (oneAdcExpected 0) := by rfl

theorem negative_width_is_requested :
    runResolved platform28 (oneAdc (-1)) = .generated (oneAdcExpected (-1)) := by rfl

def splitDual : Config :=
  { oneAdc 8 with adcSlice := fun t a => ⟨t == 0 && a == 0, .iq, false, .realIq, 8⟩ }

theorem split_iq_witness : adcStreams platform28 splitDual = .ok
    [⟨.adc, 0, 0, 0, 128⟩, ⟨.adc, 0, 0, 1, 128⟩] := by rfl

def badEvenMixer : Config :=
  { oneAdc 8 with adcSlice := fun t a => ⟨t == 0 && a == 0, .iq, false, .other, 8⟩ }

def badOddMixer : Config :=
  { oneAdc 8 with adcSlice := fun t a => ⟨t == 0 && a == 1, .iq, false, .other, 8⟩ }

theorem even_mixer_error_witness :
    runResolved platform28 badEvenMixer = .failed (.evenMixer 0 0) := by decide

theorem odd_mixer_error_witness :
    runResolved platform28 badOddMixer = .failed (.oddMixer 0 1) := by decide

def suppressedOdd : Config :=
  { oneAdc 8 with adcSlice := fun t a =>
      ⟨t == 0 && a == 1, .iq, false, if a = 0 then .iqIq else .off, 8⟩ }

theorem suppressed_odd_witness :
    runResolved platform28 suppressedOdd = .generated ⟨[], [], []⟩ := by decide

def aliasDual : Config :=
  { oneAdc 8 with adcSlice := fun t a =>
      ⟨t == 0 && decide (a < 2), .iq, false, if a = 0 then .realIq else .iqIq, 8⟩ }

theorem alias_dual_requests : adcStreams platform28 aliasDual = .ok
    [⟨.adc, 0, 0, 0, 128⟩, ⟨.adc, 0, 0, 1, 128⟩, ⟨.adc, 0, 1, 1, 128⟩] := by rfl

def mixedRealtime : Config :=
  { oneAdc 8 with
    tileEnabled := fun t => t == 0 || t == 4,
    dacSlice := fun t a => ⟨t == 0 && a == 0, .real, false, .realReal, 8⟩,
    realtime := true }

theorem mixed_realtime_request_witness : runResolved platform28 mixedRealtime =
    .generated ⟨[⟨1, ⟨.adc, 0, 0, 0, 128⟩⟩], [⟨0, 3, 4, 2⟩],
      [⟨2, ⟨.dac, 0, 0, 0, 128⟩⟩]⟩ := by decide

theorem gen3_mts_witness :
    runResolved platform49 { oneAdc 8 with adcMts := fun t => t == 0, realtime := true } =
      .generated ⟨[⟨1, ⟨.adc, 0, 0, 0, 128⟩⟩], [⟨0, 2, 7, 4⟩], []⟩ := by decide

def unchangedBadMts : Config :=
  { oneAdc 8 with
    tileEnabled := fun t => t == 1,
    adcSlice := fun t a => ⟨t == 1 && a == 0, .real, false, .realReal, 8⟩,
    adcMts := fun _ => true, dacMts := fun _ => true, sameState := true }

theorem unchanged_rejects_invalid_mts_witness :
    runResolved platform28 unchangedBadMts = .failed .adcMtsBase := by decide

theorem force_and_mts_priority_witness :
    runResolved platform28 { unchangedBadMts with force := true } = .failed .adcMtsBase := by decide


theorem disabled_all_rejected :
    runResolved platform28 { oneAdc 8 with tileEnabled := fun _ => false, sameState := true } =
      .failed .noTile := by decide

/-- Lifted PG269 Master-Tile MTS Invariant on `runResolved`: any accepted configuration
(`.generated plan` or `.skippedUnchanged`) guarantees that enabling MTS on any enabled
ADC tile `t < 4` implies master Tile 224 (`0`) is enabled with MTS on, and enabling MTS
on any enabled DAC tile `d < p.dacTiles` implies master Tile 228 (`4`) is enabled with MTS on. -/
theorem resolved_mts_master_invariant (p : Platform) (c : Config)
    (hok : (∃ plan, runResolved p c = .generated plan) ∨ runResolved p c = .skippedUnchanged) :
    (∀ t, t < 4 → c.tileEnabled t = true → c.adcMts t = true →
      c.tileEnabled 0 = true ∧ c.adcMts 0 = true) ∧
    (∀ d, d < p.dacTiles → c.tileEnabled (4 + d) = true → c.dacMts d = true →
      c.tileEnabled 4 = true ∧ c.dacMts 0 = true) := by
  have hm : validateMts p c = none := by
    unfold runResolved at hok
    cases hv : validateTiles p c with
    | some e => simp [hv] at hok
    | none =>
        cases hvm : validateMts p c with
        | some e => simp [hv, hvm] at hok
        | none => rfl
  exact ⟨adc_mts_master_invariant p c hm, dac_mts_master_invariant p c hm⟩

def nonMasterAdcWithoutMaster : Config :=
  { oneAdc 8 with
    tileEnabled := fun t => t == 0 || t == 1,
    adcSlice := fun t a => ⟨(t == 0 || t == 1) && a == 0, .real, false, .realReal, 8⟩,
    adcMts := fun t => t == 1 }

def nonMasterDacWithoutMaster : Config :=
  { oneDac 8 with
    tileEnabled := fun t => t == 4 || t == 5,
    dacSlice := fun t a => ⟨(t == 0 || t == 1) && a == 0, .real, false, .realReal, 8⟩,
    dacMts := fun d => d == 1 }

def multiTileAdcMtsValid : Config :=
  { nonMasterAdcWithoutMaster with
    adcMts := fun t => t == 0 || t == 1 }

theorem nonmaster_adc_mts_without_master_rejected :
    runResolved platform28 nonMasterAdcWithoutMaster = .failed .adcMtsBase := by decide

theorem nonmaster_dac_mts_without_master_rejected :
    runResolved platform28 nonMasterDacWithoutMaster = .failed .dacMtsBase := by decide

theorem multi_tile_adc_mts_accepted :
    runResolved platform28 multiTileAdcMtsValid =
      .generated ⟨[⟨1, ⟨.adc, 0, 0, 0, 128⟩⟩, ⟨2, ⟨.adc, 1, 0, 0, 128⟩⟩], [], []⟩ := by decide

end Casper.Blocks.Rfdc

namespace Casper.Blocks.Rfdc
namespace Simulink

def platform : Casper.Simulink.PlatformBlock where
  family := "rfdc"
  kind := "interface planner"
  notes := "Validate the tile configuration and plan ADC, DAC and RTS connections."

theorem contract (p : Platform) (c : Config) : ResolvedContract p c (runResolved p c) :=
  resolved_contract p c

end Simulink
end Casper.Blocks.Rfdc
