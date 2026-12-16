import CasperLean.Blocks.SpectPowerGraph
import CasperLean.Blocks.SpectPowerArithmetic
import CasperLean.Blocks.SpectPowerPipeline
import CasperLean.Blocks.SpectPowerStructure
import CasperLean.Blocks.SpectPowerChild
import CasperLean.Blocks.SpectPowerInput
import CasperLean.Core.Ports

/-!
# Complete represented spect_power circuit

`sourceRun` interprets the generated lane children and the independent sync
register chain. Each child has two parallel product paths followed by an adder
pipeline. `publicSpec` instead indexes the original packed input stream and
uses independent arithmetic expressions. This is a specialized represented
circuit interpreter, not `Netlist.run` or the repository's recursive `eval`.
-/
namespace Casper.SpectPower

/-- Only the DSP output arithmetic type remains a vendor choice. -/
structure OutputProfile where
  dspSigned : Bool
  deriving DecidableEq, Repr

def referenceProfile : OutputProfile := ⟨false⟩

structure Inputs (lanes : Nat) where
  sync : Nat → Bool
  data : Fin lanes → Nat → Int

abbrev Outputs (lanes : Nat) := Bool × (Fin lanes → Option OutputWord)

def childSigned (p : OutputProfile) (c : Child) : Bool :=
  match c.kind with
  | .behavioral => false
  | .dsp48e => p.dspSigned

def childProducts (c : Child) (packed : Int) : Int × Int :=
  match c.kind with
  | .behavioral => behavioralProducts c.width packed
  | .dsp48e => dspProducts c.width packed

def childAdder (p : OutputProfile) (c : Child) : Int → Int → OutputWord :=
  match c.kind with
  | .behavioral => behavioralAdder c.width
  | .dsp48e => dspAdder c.width p.dspSigned

def runChild (p : OutputProfile) (c : Child) (input : Nat → Int) (t : Nat) : OutputWord :=
  binaryPipeline (childAdder p c)
    (fun s => (childProducts c (input s)).1)
    (fun s => (childProducts c (input s)).2) c.multDelay c.addDelay t

def childZeroSpec (p : OutputProfile) (c : Child) : OutputWord :=
  match c.kind with
  | .behavioral => zeroWord (2 * c.width) (2 * ((c.width : Int) - 1)) false
  | .dsp48e => zeroWord (2 * c.width) (2 * ((c.width : Int) - 1)) p.dspSigned

def childArithmeticSpec (p : OutputProfile) (c : Child) (packed : Int) : OutputWord :=
  match c.kind with
  | .behavioral => behavioralSpec c.width packed
  | .dsp48e => dspSpec c.width p.dspSigned packed

theorem runChild_contract (p : OutputProfile) (c : Child) (input : Nat → Int) (t : Nat) :
    runChild p c input t =
      if t < c.addDelay + c.multDelay then childZeroSpec p c
      else childArithmeticSpec p c (input (t - (c.addDelay + c.multDelay))) := by
  rw [runChild, binaryPipeline_contract]
  split
  · cases h : c.kind <;> simp [childAdder, childZeroSpec, h]
  · cases h : c.kind
    · simpa [childAdder, childProducts, childArithmeticSpec, h, behavioralPrimitive] using
        behavioralPrimitive_contract c.width (input (t - (c.addDelay + c.multDelay)))
    · simpa [childAdder, childProducts, childArithmeticSpec, h, dspPrimitive] using
        dspPrimitive_contract c.width p.dspSigned (input (t - (c.addDelay + c.multDelay)))

def dataLatency (c : Config) : Nat :=
  match c.mode with
  | .behavioral => c.addLatency + c.multLatency
  | .dsp48e => 4
  | .undriven => 0

/-- Execute actual registered child paths, including the DSP0 PCOUT/DSP1 PCIN
cascade. The grouped `runChild` is used only after its bridge is proved. -/
def runLane (p : OutputProfile) (c : Config) (input : Nat → Int) (t : Nat) : Option OutputWord :=
  match c.mode with
  | .behavioral => some (sourceBehavioralChild c.width
      c.multLatency c.addLatency input t)
  | .dsp48e => some (sourceDspChild c.width p.dspSigned input t)
  | .undriven => none

theorem runLane_source_bridge (p : OutputProfile) (c : Config) (input : Nat → Int) (t : Nat) :
    runLane p c input t = (laneChild c).map (fun child => runChild p child input t) := by
  cases h : c.mode <;>
    simp [runLane, laneChild, h, sourceBehavioralChild_eq_grouped, sourceDspChild_eq_grouped,
      runChild, childAdder, childProducts]

def laneSpec (p : OutputProfile) (c : Config) (input : Nat → Int) (t : Nat) : Option OutputWord :=
  match c.mode with
  | .behavioral => some (if t < c.addLatency + c.multLatency then
      zeroWord (2 * c.width) (2 * ((c.width : Int) - 1)) false
      else behavioralSpec c.width (input (t - (c.addLatency + c.multLatency))))
  | .dsp48e => some (if t < 4 then
      zeroWord (2 * c.width) (2 * ((c.width : Int) - 1)) p.dspSigned
      else dspSpec c.width p.dspSigned (input (t - 4)))
  | .undriven => none

theorem runLane_contract (p : OutputProfile) (c : Config) (input : Nat → Int) (t : Nat) :
    runLane p c input t = laneSpec p c input t := by
  rw [runLane_source_bridge]
  cases h : c.mode <;>
    simp [laneChild, laneSpec, h, runChild_contract, childZeroSpec, childArithmeticSpec]

def sourceRun (p : OutputProfile) (c : Config) (input : Inputs c.lanes) (t : Nat) : Outputs c.lanes :=
  (pipeline false input.sync c.syncLatency t, fun lane => runLane p c (input.data lane) t)

def publicSpec (p : OutputProfile) (c : Config) (input : Inputs c.lanes) (t : Nat) : Outputs c.lanes :=
  (if t < c.syncLatency then false else input.sync (t - c.syncLatency),
    fun lane => laneSpec p c (input.data lane) t)

/-- Complete public value theorem: every output lane and the sync sideband,
all clocks, all histories, all represented configurations and both output types. -/
theorem sourceRun_contract (p : OutputProfile) (c : Config) (input : Inputs c.lanes) (t : Nat) :
    sourceRun p c input t = publicSpec p c input t := by
  apply Prod.ext
  · exact pipeline_contract false input.sync c.syncLatency t
  · funext lane
    exact runLane_contract p c (input.data lane) t

theorem resolved_family_complete (raw : Parameters) (profile : OutputProfile)
    (input : Inputs (generatedConfig raw).lanes) (t : Nat) :
    (Supported raw ∧ resolveConfig raw = .ok (generatedConfig raw) ∧
      sourceRun profile (generatedConfig raw) input t = publicSpec profile (generatedConfig raw) input t) ∨
    (¬ Supported raw ∧ ∃ e, resolveConfig raw = .error e) := by
  rcases resolveConfig_partition raw with h | h
  · exact Or.inl ⟨h.1, h.2, sourceRun_contract _ _ _ _⟩
  · exact Or.inr h

def dataValueSpec (p : OutputProfile) (c : Config) (packed : Int) : Option OutputWord :=
  match c.mode with
  | .behavioral => some (behavioralSpec c.width packed)
  | .dsp48e => some (dspSpec c.width p.dspSigned packed)
  | .undriven => none

theorem lane_delivery (p : OutputProfile) (c : Config) (input : Nat → Int) (s : Nat) :
    runLane p c input (s + dataLatency c) = dataValueSpec p c (input s) := by
  rw [runLane_contract]
  cases h : c.mode <;> simp [laneSpec, dataLatency, dataValueSpec, h,
      show ¬ s + (c.addLatency + c.multLatency) < c.addLatency + c.multLatency by omega,
      show ¬ s + 4 < 4 by omega]

theorem sync_delivery (p : OutputProfile) (c : Config) (input : Inputs c.lanes) (s : Nat) :
    (sourceRun p c input (s + c.syncLatency)).1 = input.sync s :=
  pipeline_delivery false input.sync c.syncLatency s

theorem lane_presence (p : OutputProfile) (c : Config) (input : Nat → Int) (t : Nat) :
    runLane p c input t = none ↔ c.mode = .undriven := by
  rw [runLane_contract]
  cases h : c.mode <;> simp [laneSpec, h]

theorem lane_metadata (p : OutputProfile) (c : Config) (input : Nat → Int) (t : Nat)
    (out : OutputWord) (h : runLane p c input t = some out) :
    out.width = 2 * c.width ∧
    (c.mode = .behavioral → out.binPt = 2 * ((c.width : Int) - 1) ∧
      out.isSigned = false) ∧
    (c.mode = .dsp48e → out.binPt = 2 * ((c.width : Int) - 1) ∧ out.isSigned = p.dspSigned) := by
  rw [runLane_contract] at h
  cases hm : c.mode <;> simp [laneSpec, hm] at h
  · split at h <;> cases h <;> simp [zeroWord, behavioralSpec]
  · split at h <;> cases h <;> simp [zeroWord, dspSpec]

theorem lane_word_range (p : OutputProfile) (c : Config) (input : Nat → Int) (t : Nat)
    (out : OutputWord) (h : runLane p c input t = some out) :
    0 ≤ out.bits ∧ out.bits < pow2 (2 * c.width) := by
  rw [runLane_contract] at h
  cases hm : c.mode <;> simp [laneSpec, hm] at h
  · split at h <;> cases h
    · exact ⟨Int.le_refl 0, pow2_pos _⟩
    · exact ⟨wrap_nonneg _ _, wrap_lt _ _⟩
  · split at h <;> cases h
    · exact ⟨Int.le_refl 0, pow2_pos _⟩
    · exact ⟨wrap_nonneg _ _, wrap_lt _ _⟩

/-- Each produced event keeps its lane identity even when payloads coincide. -/
def laneOrigin (c : Config) (lane : Fin c.lanes) (t : Nat) : Option (Nat × Nat) :=
  if c.mode = .undriven then none else
    (eventOrigin (dataLatency c) t).map (fun s => (s, lane.val))

theorem laneOrigin_iff (c : Config) (lane : Fin c.lanes) (t s k : Nat) :
    laneOrigin c lane t = some (s, k) ↔
      c.mode ≠ .undriven ∧ t = s + dataLatency c ∧ k = lane.val := by
  unfold laneOrigin
  by_cases hm : c.mode = .undriven
  · simp [hm]
  · by_cases ht : t < dataLatency c
    · simp [hm, eventOrigin, pipeline_contract, delayed, ht]
      omega
    · simp [hm, eventOrigin, pipeline_contract, delayed, ht]
      omega

theorem lane_no_loss_or_duplication (c : Config) (lane : Fin c.lanes)
    (hm : c.mode ≠ .undriven) (s : Nat) :
    ∃ t, laneOrigin c lane t = some (s, lane.val) ∧
      ∀ u, laneOrigin c lane u = some (s, lane.val) → u = t := by
  refine ⟨s + dataLatency c, ?_, ?_⟩
  · exact (laneOrigin_iff _ _ _ _ _).mpr ⟨hm, rfl, rfl⟩
  · intro u hu
    exact ((laneOrigin_iff _ _ _ _ _).mp hu).2.1

theorem lane_no_reordering (c : Config) (lane : Fin c.lanes) (t u s r : Nat)
    (ht : laneOrigin c lane t = some (s, lane.val))
    (hu : laneOrigin c lane u = some (r, lane.val)) : t < u ↔ s < r := by
  have h1 := ((laneOrigin_iff _ _ _ _ _).mp ht).2.1
  have h2 := ((laneOrigin_iff _ _ _ _ _).mp hu).2.1
  omega

theorem lane_identity (c : Config) (lane : Fin c.lanes) (t s k : Nat)
    (h : laneOrigin c lane t = some (s, k)) : k = lane.val :=
  ((laneOrigin_iff _ _ _ _ _).mp h).2.2

/-- Direct value/provenance bridge: the event used by the numerical result is
the same event whose clock and lane identity the ordering theorems track. -/
theorem sourceRun_event_value (p : OutputProfile) (c : Config) (input : Inputs c.lanes)
    (lane : Fin c.lanes) (t s k : Nat) (h : laneOrigin c lane t = some (s, k)) :
    k = lane.val ∧ (sourceRun p c input t).2 lane =
      dataValueSpec p c (input.data lane s) := by
  have ho := (laneOrigin_iff c lane t s k).mp h
  refine ⟨ho.2.2, ?_⟩
  rw [ho.2.1]
  exact lane_delivery p c (input.data lane) s

theorem resolved_alignment (raw : Parameters) (h : Supported raw)
    (hm : modeOf raw.mode ≠ .undriven) :
    dataLatency (generatedConfig raw) = (generatedConfig raw).syncLatency := by
  unfold modeOf at hm
  split at hm <;> rename_i hd
  · simp [dataLatency, generatedConfig, modeOf, hd]
  · split at hm <;> rename_i hb
    · have ha := successful_behavioral_alignment raw hb h
      simpa [dataLatency, generatedConfig, modeOf, hd, hb] using ha.symm
    · contradiction

theorem sourceRun_sync_noninterference (p : OutputProfile) (c : Config)
    (a b : Inputs c.lanes) (h : a.data = b.data) (t : Nat) :
    (sourceRun p c a t).2 = (sourceRun p c b t).2 := by
  simp [sourceRun, h]

theorem sourceRun_lane_noninterference (p : OutputProfile) (c : Config)
    (a b : Inputs c.lanes) (lane : Fin c.lanes) (h : a.data lane = b.data lane) (t : Nat) :
    (sourceRun p c a t).2 lane = (sourceRun p c b t).2 lane := by
  simp [sourceRun, h]

theorem sourceRun_prefix (p : OutputProfile) (c : Config) (a b : Inputs c.lanes) (t : Nat)
    (hs : ∀ s, s ≤ t → a.sync s = b.sync s)
    (hd : ∀ lane s, s ≤ t → a.data lane s = b.data lane s) :
    sourceRun p c a t = sourceRun p c b t := by
  rw [sourceRun_contract, sourceRun_contract]
  apply Prod.ext
  · simp only [publicSpec]
    split
    · rfl
    · exact hs _ (Nat.sub_le _ _)
  · funext lane
    change laneSpec p c (a.data lane) t = laneSpec p c (b.data lane) t
    cases hm : c.mode <;> simp only [laneSpec, hm]
    · split
      · rfl
      · rw [hd lane _ (Nat.sub_le _ _)]
    · split
      · rfl
      · rw [hd lane _ (Nat.sub_le _ _)]

theorem every_lane_productive (p : OutputProfile) (c : Config) (input : Inputs c.lanes)
    (lane : Fin c.lanes) (s : Nat) (hm : c.mode ≠ .undriven) :
    ∃ t out, (sourceRun p c input t).2 lane = some out ∧
      laneOrigin c lane t = some (s, lane.val) := by
  refine ⟨s + dataLatency c, ?_⟩
  have origin := (laneOrigin_iff c lane (s + dataLatency c) s lane.val).mpr ⟨hm, rfl, rfl⟩
  have delivery := lane_delivery p c (input.data lane) s
  cases hc : c.mode
  · refine ⟨behavioralSpec c.width (input.data lane s), ?_, origin⟩
    simpa [sourceRun, dataValueSpec, hc] using delivery
  · refine ⟨dspSpec c.width p.dspSigned (input.data lane s), ?_, origin⟩
    simpa [sourceRun, dataValueSpec, hc] using delivery
  · exact (hm hc).elim

/-- Width one, zero behavioral delay, and a sync transition at the same clock. -/
theorem zero_latency_boundary :
    let c : Config := ⟨.behavioral, 1, 1, 0, 0, 0⟩
    let input : Inputs 1 := ⟨fun _ => true, fun _ _ => pack 1 (-1) 0⟩
    (sourceRun ⟨false⟩ c input 0).1 = true ∧
    ((sourceRun ⟨false⟩ c input 0).2 ⟨0, by decide⟩).map OutputWord.bits = some 1 := by
  decide

theorem dsp_startup_and_four_clock_delivery :
    let c : Config := ⟨.dsp48e, 1, 1, 100, 200, 4⟩
    let input : Inputs 1 := ⟨fun t => t == 0, fun _ _ => pack 1 (-1) 0⟩
    (sourceRun referenceProfile c input 3).1 = false ∧
    ((sourceRun referenceProfile c input 3).2 ⟨0, by decide⟩).map OutputWord.bits = some 0 ∧
    (sourceRun referenceProfile c input 4).1 = true ∧
    ((sourceRun referenceProfile c input 4).2 ⟨0, by decide⟩).map OutputWord.bits = some 1 := by
  decide

/-! Arbitrary physical input widths and arbitrary sync payload types. -/

structure PhysicalInputs (lanes : Nat) (Sync : Type) where
  width : Fin lanes → Nat
  sync : Nat → Sync
  data : Fin lanes → Nat → Int

/-- A driven input Slice must fit the physical word. Empty interfaces satisfy
this universally; undriven modes instantiate no Slice and impose no width rule. -/
def PhysicalInterfaceLegal {Sync : Type} (c : Config) (input : PhysicalInputs c.lanes Sync) : Prop :=
  c.mode = .undriven ∨ ∀ lane, InputWidthLegal c.width (input.width lane)

def physicalSourceRun {Sync : Type} (syncZero : Sync) (p : OutputProfile) (c : Config)
    (input : PhysicalInputs c.lanes Sync) (t : Nat) : Sync × (Fin c.lanes → Option OutputWord) :=
  (pipeline syncZero input.sync c.syncLatency t,
    fun lane => runLane p c
      (fun u => normalizeInput c.width (input.width lane) (input.data lane u)) t)

def physicalLaneSpec (p : OutputProfile) (c : Config) (inputWidth : Nat)
    (input : Nat → Int) (t : Nat) : Option OutputWord :=
  match c.mode with
  | .behavioral => some (if t < c.addLatency + c.multLatency then
      zeroWord (2 * c.width) (2 * ((c.width : Int) - 1)) false
      else physicalBehavioralSpec c.width inputWidth
        (input (t - (c.addLatency + c.multLatency))))
  | .dsp48e => some (if t < 4 then
      zeroWord (2 * c.width) (2 * ((c.width : Int) - 1)) p.dspSigned
      else physicalDspSpec c.width inputWidth p.dspSigned (input (t - 4)))
  | .undriven => none

def physicalPublicSpec {Sync : Type} (syncZero : Sync) (p : OutputProfile) (c : Config)
    (input : PhysicalInputs c.lanes Sync) (t : Nat) : Sync × (Fin c.lanes → Option OutputWord) :=
  (if t < c.syncLatency then syncZero else input.sync (t - c.syncLatency),
    fun lane => physicalLaneSpec p c (input.width lane) (input.data lane) t)

theorem physicalLane_contract (p : OutputProfile) (c : Config) (inputWidth : Nat)
    (input : Nat → Int) (t : Nat) :
    runLane p c (fun u => normalizeInput c.width inputWidth (input u)) t =
      physicalLaneSpec p c inputWidth input t := by
  rw [runLane_contract]
  cases hm : c.mode <;>
    simp [laneSpec, physicalLaneSpec, hm, behavioralSpec_normalizeInput, dspSpec_normalizeInput]

/-- Full typed-interface theorem. `syncZero` is the chosen typed zero of the
resolved Delay primitive. No arithmetic or correctness assumption is made on Sync. -/
theorem physicalSourceRun_contract {Sync : Type} (syncZero : Sync) (p : OutputProfile)
    (c : Config) (input : PhysicalInputs c.lanes Sync) (t : Nat) :
    physicalSourceRun syncZero p c input t = physicalPublicSpec syncZero p c input t := by
  apply Prod.ext
  · exact pipeline_contract syncZero input.sync c.syncLatency t
  · funext lane
    exact physicalLane_contract p c (input.width lane) (input.data lane) t

theorem physical_sync_delivery {Sync : Type} (syncZero : Sync) (p : OutputProfile)
    (c : Config) (input : PhysicalInputs c.lanes Sync) (s : Nat) :
    (physicalSourceRun syncZero p c input (s + c.syncLatency)).1 = input.sync s :=
  pipeline_delivery syncZero input.sync c.syncLatency s

theorem physical_prefix {Sync : Type} (syncZero : Sync) (p : OutputProfile)
    (c : Config) (a b : PhysicalInputs c.lanes Sync) (t : Nat)
    (hw : a.width = b.width) (hs : ∀ s, s ≤ t → a.sync s = b.sync s)
    (hd : ∀ lane s, s ≤ t → a.data lane s = b.data lane s) :
    physicalSourceRun syncZero p c a t = physicalSourceRun syncZero p c b t := by
  rw [physicalSourceRun_contract, physicalSourceRun_contract]
  apply Prod.ext
  · simp only [physicalPublicSpec]
    split
    · rfl
    · exact hs _ (Nat.sub_le _ _)
  · funext lane
    change physicalLaneSpec p c (a.width lane) (a.data lane) t =
      physicalLaneSpec p c (b.width lane) (b.data lane) t
    rw [hw]
    cases hm : c.mode <;> simp only [physicalLaneSpec, hm]
    · split
      · rfl
      · rw [hd lane _ (Nat.sub_le _ _)]
    · split
      · rfl
      · rw [hd lane _ (Nat.sub_le _ _)]

def physicalDataValueSpec (p : OutputProfile) (c : Config) (inputWidth : Nat) (raw : Int) :
    Option OutputWord :=
  match c.mode with
  | .behavioral => some (physicalBehavioralSpec c.width inputWidth raw)
  | .dsp48e => some (physicalDspSpec c.width inputWidth p.dspSigned raw)
  | .undriven => none

theorem physical_event_value {Sync : Type} (syncZero : Sync) (p : OutputProfile)
    (c : Config) (input : PhysicalInputs c.lanes Sync) (lane : Fin c.lanes)
    (t s k : Nat) (h : laneOrigin c lane t = some (s, k)) :
    k = lane.val ∧ (physicalSourceRun syncZero p c input t).2 lane =
      physicalDataValueSpec p c (input.width lane) (input.data lane s) := by
  have ho := (laneOrigin_iff c lane t s k).mp h
  refine ⟨ho.2.2, ?_⟩
  change runLane p c (fun u => normalizeInput c.width (input.width lane) (input.data lane u)) t = _
  rw [ho.2.1, lane_delivery]
  cases hm : c.mode <;>
    simp [dataValueSpec, physicalDataValueSpec, hm, behavioralSpec_normalizeInput, dspSpec_normalizeInput]

theorem physical_interface_witness {Sync : Type} (c : Config) (sync : Nat → Sync)
    (data : Fin c.lanes → Nat → Int) :
    PhysicalInterfaceLegal c (⟨fun _ => 2 * c.width, sync, data⟩ : PhysicalInputs c.lanes Sync) := by
  right
  intro lane
  unfold InputWidthLegal
  change c.width ≤ 2 * c.width
  omega

theorem physical_canonical_eq_sourceRun (p : OutputProfile) (c : Config)
    (input : Inputs c.lanes) (t : Nat)
    (h : ∀ lane s, 0 ≤ input.data lane s ∧ input.data lane s < pow2 (2 * c.width)) :
    physicalSourceRun false p c
      (⟨fun _ => 2 * c.width, input.sync, input.data⟩ : PhysicalInputs c.lanes Bool) t =
      sourceRun p c input t := by
  apply Prod.ext
  · rfl
  · funext lane
    have hn : (fun s => normalizeInput c.width (2 * c.width) (input.data lane s)) =
        input.data lane := by
      funext s
      exact normalizeInput_canonical c.width (input.data lane s) (h lane s).1 (h lane s).2
    change runLane p c (fun s => normalizeInput c.width (2 * c.width) (input.data lane s)) t =
      runLane p c (input.data lane) t
    rw [hn]

theorem physical_drain {Sync : Type} (syncZero : Sync) (p : OutputProfile) (c : Config)
    (input : PhysicalInputs c.lanes Sync) (lane : Fin c.lanes) (N s : Nat)
    (htail : ∀ u, N ≤ u → input.data lane u = 0) :
    (physicalSourceRun syncZero p c input (N + s + dataLatency c)).2 lane =
      physicalDataValueSpec p c (input.width lane) 0 := by
  change runLane p c
    (fun u => normalizeInput c.width (input.width lane) (input.data lane u))
    ((N + s) + dataLatency c) = _
  rw [lane_delivery, htail (N + s) (by omega)]
  cases hm : c.mode <;>
    simp [dataValueSpec, physicalDataValueSpec, hm, behavioralSpec_normalizeInput, dspSpec_normalizeInput]

theorem physical_every_event_delivered {Sync : Type} (syncZero : Sync) (p : OutputProfile)
    (c : Config) (input : PhysicalInputs c.lanes Sync) (lane : Fin c.lanes)
    (s : Nat) (hm : c.mode ≠ .undriven) :
    ∃ out, (physicalSourceRun syncZero p c input (s + dataLatency c)).2 lane = some out ∧
      laneOrigin c lane (s + dataLatency c) = some (s, lane.val) := by
  have ho := (laneOrigin_iff c lane (s + dataLatency c) s lane.val).mpr ⟨hm, rfl, rfl⟩
  have hv := (physical_event_value syncZero p c input lane (s + dataLatency c) s lane.val ho).2
  cases hc : c.mode
  · refine ⟨physicalBehavioralSpec c.width (input.width lane)
      (input.data lane s), ?_, ho⟩
    simpa [physicalDataValueSpec, hc] using hv
  · refine ⟨physicalDspSpec c.width (input.width lane) p.dspSigned
      (input.data lane s), ?_, ho⟩
    simpa [physicalDataValueSpec, hc] using hv
  · exact (hm hc).elim

theorem resolved_physical_family_complete {Sync : Type} (syncZero : Sync) (raw : Parameters)
    (p : OutputProfile) (input : PhysicalInputs (generatedConfig raw).lanes Sync) (t : Nat) :
    (Supported raw ∧ resolveConfig raw = .ok (generatedConfig raw) ∧
      physicalSourceRun syncZero p (generatedConfig raw) input t =
        physicalPublicSpec syncZero p (generatedConfig raw) input t) ∨
    (¬ Supported raw ∧ ∃ e, resolveConfig raw = .error e) := by
  rcases resolveConfig_partition raw with h | h
  · exact Or.inl ⟨h.1, h.2, physicalSourceRun_contract _ _ _ _ _⟩
  · exact Or.inr h

theorem dsp_signed_endpoint :
    (dspPrimitive 2 false (pack 2 (-2) (-2))).decodedInteger = 8 ∧
    (dspPrimitive 2 true (pack 2 (-2) (-2))).decodedInteger = -8 ∧
    (dspPrimitive 2 true (pack 2 (-2) (-2))).binPt = 2 := by decide

/-- Simultaneous data and sync delivery for every generated behavioral lane.
The numerator is unwrapped and the complete unsigned word is specified. -/
theorem behavioral_lane_exact (p : OutputProfile) (c : Config)
    (hm : c.mode = .behavioral) (hw : 0 < c.width)
    (ha : c.syncLatency = c.addLatency + c.multLatency)
    (x : Inputs c.lanes) (lane : Fin c.lanes) (s : Nat) :
    (sourceRun p c x (s + c.syncLatency)).1 = x.sync s ∧
    (sourceRun p c x (s + c.syncLatency)).2 lane =
      some ⟨2 * c.width, 2 * ((c.width : Int) - 1), false,
        magnitudeNumerator c.width (x.data lane s)⟩ := by
  refine ⟨sync_delivery .., ?_⟩
  have hd : c.syncLatency = dataLatency c := by simp [ha, dataLatency, hm]
  change runLane p c (x.data lane) _ = _
  rw [hd, lane_delivery, dataValueSpec, hm]
  simp only [← behavioralPrimitive_contract, (behavioral_exact_magnitude hw _).1]

theorem resolved_dsp_exact (raw : Parameters) (hm : raw.mode = "dsp48e")
    (c : Config) (h : resolveConfig raw = .ok c) (p : OutputProfile)
    (x : Inputs c.lanes) (lane : Fin c.lanes) (s : Nat) :
    0 < c.width ∧ c.width ≤ 18 ∧ c.syncLatency = 4 ∧
    (sourceRun p c x (s + 4)).1 = x.sync s ∧
    ((sourceRun p c x (s + 4)).2 lane).map OutputWord.bits =
      some (magnitudeNumerator c.width (x.data lane s)) := by
  have hc := resolveConfig_success_unique raw c h
  have hs := (resolveConfig_complete raw).mp (hc ▸ h)
  have hu := hs.2.1 hm
  have hw := hs.1
  have hmode : c.mode = .dsp48e := by simp [hc, generatedConfig, modeOf, hm]
  have ht : c.syncLatency = 4 := by simp [hc, generatedConfig, hm]
  have h0 : 0 < c.width := by rw [hc]; simp [generatedConfig, hw]
  have h1 : c.width ≤ 18 := by rw [hc]; simp [generatedConfig]; omega
  refine ⟨h0, h1, ht, ht ▸ sync_delivery p c x s, ?_⟩
  have hd : dataLatency c = 4 := by simp [dataLatency, hmode]
  change (runLane p c (x.data lane) _).map _ = _
  rw [← hd, lane_delivery, dataValueSpec, hmode]
  simp only [Option.map_some, ← dspPrimitive_contract, dsp_exact_magnitude h0 h1]

/-- Each delivered lane comes from the exact instance called on that lane's
own input, with its complete local circuits and both parent connections. -/
theorem generated_lane_delivery (l : Libraries) (p : OutputProfile) (c : Config)
    (x : Inputs c.lanes) (lane : Fin c.lanes) (hm : c.mode ≠ .undriven) (t : Nat) :
    let name := "power" ++ toString (lane.val + 1)
    ∃ child, laneChild c = some child ∧
      (name, childOp child) ∈ generatedNodes l c ∧
      (name, childBody l p.dspSigned child) ∈ generatedBodies l p.dspSigned c ∧
      (("din_" ++ toString lane.val, 1), (name, 1)) ∈ generatedWires c ∧
      ((name, 1), ("dout_" ++ toString lane.val, 1)) ∈ generatedWires c ∧
      (sourceRun p c x t).2 lane = some (runChild p child (x.data lane) t) := by
  have hchild : ∃ child, laneChild c = some child := by
    cases h : c.mode <;> simp_all [laneChild]
  obtain ⟨child, hc⟩ := hchild
  have hk : lane.val ∈ List.range c.lanes := List.mem_range.mpr lane.isLt
  have hname : "power" ++ toString (lane.val + 1) ∈ childNames c := by
    cases h : c.mode <;> simp only [childNames, h]
    · exact List.mem_map.mpr ⟨lane.val, hk, rfl⟩
    · exact List.mem_map.mpr ⟨lane.val, hk, rfl⟩
    · contradiction
  refine ⟨child, hc, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [generatedNodes, hc, List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨_, hname, rfl⟩)
  · simp only [generatedBodies, hc]
    exact List.mem_map.mpr ⟨_, hname, rfl⟩
  · rw [parent_wires_complete, ite_eq_right hm]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_, hk, .head _⟩))
  · rw [parent_wires_complete, ite_eq_right hm]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_, hk, .tail _ (.head _)⟩))
  · simp [sourceRun, runLane_source_bridge, hc]

theorem resolved_behavioral_exact (raw : Parameters) (hm : raw.mode = "behavioral")
    (c : Config) (h : resolveConfig raw = .ok c) (p : OutputProfile)
    (x : Inputs c.lanes) (lane : Fin c.lanes) (s : Nat) :
    c.syncLatency = c.addLatency + c.multLatency ∧
    (sourceRun p c x (s + c.syncLatency)).1 = x.sync s ∧
    (sourceRun p c x (s + c.syncLatency)).2 lane =
      some ⟨2 * c.width, 2 * ((c.width : Int) - 1), false,
        magnitudeNumerator c.width (x.data lane s)⟩ := by
  have hc := resolveConfig_success_unique raw c h
  subst c
  have hs := (resolveConfig_complete raw).mp h
  have ha := successful_behavioral_alignment raw hm hs
  exact ⟨ha, behavioral_lane_exact p _ (by simp [generatedConfig, modeOf, hm])
    (by simp [generatedConfig, hs.1]) ha x lane s⟩

/-- Bridge the evaluated mask, child revalidation, binary64 block arguments,
and public numerical result. Exactness of the request is checked separately
from constructor acceptance, since finite integral doubles can still round. -/
theorem typed_behavioral_delivery (v a m : MaskValue) (mode : ModeValue)
    (hs : comparisonText mode = some "behavioral") (n : Int) (raw : Parameters)
    (h : evaluatedParent v a m mode n = .ok raw)
    (c : Config) (hc : generatedConfig raw = c)
    (hw : c.width ≤ 2^52) (hd : c.addLatency + c.multLatency ≤ 2^53)
    (p : OutputProfile) (x : Inputs c.lanes) (lane : Fin c.lanes) (s : Nat) :
    behavioralConstructor (.floatingInteger raw.bitwidth) (.floatingInteger raw.addLatency)
        (.floatingInteger raw.multLatency) = .ok (raw.bitwidth, raw.addLatency, raw.multLatency) ∧
    behavioralRequest c.width c.addLatency c.multLatency =
      ⟨some (c.width - 1), some (2 * c.width), some (2 * (c.width - 1)), some c.syncLatency⟩ ∧
    (sourceRun p c x (s + c.syncLatency)).1 = x.sync s ∧
    (sourceRun p c x (s + c.syncLatency)).2 lane =
      some ⟨2 * c.width, 2 * ((c.width : Int) - 1), false,
        magnitudeNumerator c.width (x.data lane s)⟩ := by
  obtain ⟨hr, _, _, ht⟩ := typed_parent_supported v a m mode n raw h
  have hm := Option.some.inj (ht.symm.trans hs)
  have hv := (resolveConfig_complete raw).mp hr
  have hl := hv.2.2 hm
  rw [hc] at hr
  have he := resolved_behavioral_exact raw hm c hr p x lane s
  refine ⟨(behavioral_constructor_exact ..).mpr ⟨rfl, hv.1, rfl, hl.1, rfl, hl.2⟩, ?_, he.2⟩
  rw [he.1, exact_parameters _ _ _ hw hd]

end Casper.SpectPower

namespace Casper.SpectPower.Simulink
open Casper.Simulink

def inputs (c : Config) : Ports := bus (Fin c.lanes) (packed (2 * c.width))

def outputs (p : OutputProfile) (c : Config) : Ports :=
  let bp := 2 * ((c.width : Int) - 1)
  let signed := match c.mode with
    | .dsp48e => p.dspSigned
    | _ => false
  bus (Fin c.lanes) (if signed then signedTy (2 * c.width) bp else unsignedTy (2 * c.width) bp)

def encode (c : Config) (x : Stream (inputs c)) : Inputs c.lanes :=
  ⟨pulses x, fun i t => ((x t).data i).toNat⟩

def decode (p : OutputProfile) (c : Config) (y : Outputs c.lanes) :
    PortFrame (outputs p c) :=
  ⟨fun i => BitVec.ofInt _ (((y.2 i).map OutputWord.bits).getD 0), y.1⟩

def block (p : OutputProfile) (c : Config) : SimulinkBlock (inputs c) (outputs p c) :=
  ⟨fun x t => decode p c (sourceRun p c (encode c x) t)⟩

theorem spec (p : OutputProfile) (c : Config) :
    Spec (block p c) (fun x t => decode p c (publicSpec p c (encode c x) t)) := by
  intro x
  funext t
  exact congrArg (decode p c) (sourceRun_contract p c (encode c x) t)

/-- The drawing has a dedicated sync delay, independent of child selection. -/
theorem sync (p : OutputProfile) (c : Config) :
    SyncContract (block p c) c.syncLatency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec p c x]
  funext t
  change (if t < c.syncLatency then false else pulses x (t - c.syncLatency)) = _
  unfold shift
  repeat (first | split | rfl | omega)

/-- For a supported, driven selection the sync delay also equals the lane latency. -/
theorem resolved_spec (raw : Parameters) (p : OutputProfile) (hs : Supported raw)
    (hm : modeOf raw.mode ≠ .undriven) :
    let c := generatedConfig raw
    Spec (block p c) (fun x t => decode p c (publicSpec p c (encode c x) t)) ∧
    SyncContract (block p c) (dataLatency c) := by
  refine ⟨?_, ?_⟩
  · intro x
    funext t
    have h := resolved_family_complete raw p (encode (generatedConfig raw) x) t
    exact congrArg (decode p (generatedConfig raw)) ((h.resolve_right (fun e => e.1 hs)).2.2)
  · rw [resolved_alignment raw hs hm]
    exact sync p _

end Casper.SpectPower.Simulink
