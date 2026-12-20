import CasperLean.Core.Ports
import CasperLean.Blocks.PfbFirTapsArithmetic

/-!
Public fixed-point and floating-point contracts for `pfb_fir_taps` at
mlib_devel 1525e02316c693758db9f4fd3199e1c9e7c61bb2.

The executable uses the three storage modes (1-tap bypass, per-phase register
bank, and banked dual-port RAM with cross-port collision forwarding), pairwise
arithmetic tree, and source register groups. The public specification uses
ideal phase-indexed tap ancestry, exact signed sums, positional packing,
accepted-sync delivery, and a closed clock shift. Positive contracts cover all
nine upstream repairs (CASPER-013, 066, 188, 199, 221, 278, 282, 330, 347),
while `CASPER-001` remains preserved on the uninvoked library `fixed_to_float`.
-/
namespace Casper.PfbFirTaps

structure OutputPacket where
  origin : Nat
  taps : List Sample
  bits : Nat
  deriving DecidableEq, Repr

def rawPacket (c : Resolved) (x : History) (t : Nat) : OutputPacket :=
  ⟨t, executeFrame c x t, arithmeticExec c x t (executeFrame c x t)⟩

def referencePacket (c : Resolved) (x : History) (t : Nat) : OutputPacket :=
  ⟨t, referenceFrame c x t, arithmeticSpec c x t⟩

theorem rawPacket_correct (c : Resolved) (x : History) (t : Nat)
    (ht : 0 < c.taps) : rawPacket c x t = referencePacket c x t := by
  unfold rawPacket referencePacket
  rw [arithmetic_correct c x t _ (executeFrame_correct c x t ht),
    executeFrame_correct c x t ht]

/-- Register grouping follows ddin/dcoeffs, bus_mult, and bus_adder_tree.
Combinational child operations are fused within a tagged frame. -/
def sourcePipeline (c : Resolved) (signal : Nat → Option α) (t : Nat) : Option α :=
  registers (registers (registers signal (readLatency c)) c.multLatency)
    (ceilLog2 c.taps * c.addLatency) t

theorem sourcePipeline_clock (c : Resolved) (signal : Nat → Option α) (t : Nat) :
    sourcePipeline c signal t =
      if totalLatency c ≤ t then signal (t - totalLatency c) else none := by
  unfold sourcePipeline
  rw [registers_compose, registers_compose, registers_clock]
  simp [totalLatency, arithmeticLatency]
  rfl

def executePacket (c : Resolved) (x : History) (t : Nat) : Option OutputPacket :=
  sourcePipeline c (fun n => some (rawPacket c x n)) t

def packetSpecification (c : Resolved) (x : History) (t : Nat) : Option OutputPacket :=
  if totalLatency c ≤ t then some (referencePacket c x (t - totalLatency c)) else none

theorem packet_contract (c : Resolved) (x : History) (t : Nat)
    (ht : 0 < c.taps) : executePacket c x t = packetSpecification c x t := by
  simp only [executePacket, sourcePipeline_clock, packetSpecification]
  split
  · rw [rawPacket_correct c x _ ht]
  · rfl

structure Output where
  dout : Option Nat
  syncOut : Option Bool
  dvalid : Option Bool
  deriving DecidableEq, Repr

def execute (c : Resolved) (x : History) (t : Nat) : Output :=
  { dout := (executePacket c x t).map OutputPacket.bits,
    syncOut := sourcePipeline c (fun n => some (syncExec c x n)) t,
    dvalid := if c.asyncMode then sourcePipeline c (fun n => some ((x n).en)) t else none }

/-- Closed public output formula; no executable machine or register interpreter. -/
def specification (c : Resolved) (x : History) (t : Nat) : Output :=
  if totalLatency c ≤ t then
    { dout := some (arithmeticSpec c x (t - totalLatency c)),
      syncOut := some (syncSpec c x (t - totalLatency c)),
      dvalid := if c.asyncMode then some ((x (t - totalLatency c)).en) else none }
  else ⟨none, none, none⟩

theorem public_outputs_correct (c : Resolved) (x : History) (t : Nat)
    (ht : 0 < c.taps) : execute c x t = specification c x t := by
  simp only [execute, packet_contract c x t ht, packetSpecification, sourcePipeline_clock]
  by_cases hl : totalLatency c ≤ t
  · simp [specification, hl, referencePacket, sync_contract]
  · simp [specification, hl]

/-- Complete fixed-point model contract over arbitrary input/control histories
and every wall clock. Width hypotheses discharge all arithmetic headroom, and
all three storage modes (bypass, registers, RAM with arbitrary collision oracle)
refine `referenceFrame` identically. -/
theorem complete_contract (c : Resolved) (x : History)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) (t : Nat) :
    execute c x t = specification c x t ∧
    executePacket c x t = packetSpecification c x t ∧
    (∀ o : CollisionOracle, executeFrameWithOracle c x o t = referenceFrame c x t) ∧
    (historyStorage c = .ram → MachineInvariant c x t (run c x t)) ∧
    (executeFrame c x t).length = c.taps ∧
    arithmeticSpec c x t < 2 ^ outputWordWidth c ∧
    (∀ lane, signedFits (outputWidth c) (laneSumSpec c x t lane)) := by
  refine ⟨public_outputs_correct c x t ht, packet_contract c x t ht,
    fun o => executeFrameWithOracle_correct c x o t ht, ?_,
    executeFrame_shape c x t ht, arithmetic_word_fit c x t,
    fun lane => lane_sum_full_width c x t lane hd hc⟩
  intro hram
  unfold historyStorage storage at hram
  have hdl : 0 < readLatency c := by
    split at hram
    · cases hram
    · split at hram
      · cases hram
      · rename_i hnot; omega
  exact run_invariant c x t ht hdl

/-- Every input clock produces exactly one tagged output clock after pipeline fill.
No payload equality is used to establish event identity. -/
theorem output_identity (c : Resolved) (x : History) (t : Nat) (ht : 0 < c.taps) :
    executePacket c x (t + totalLatency c) = some (referencePacket c x t) := by
  rw [packet_contract c x _ ht]
  simp [packetSpecification]

theorem output_no_loss_or_reordering (c : Resolved) (x : History) (a b : Nat)
    (ht : 0 < c.taps) :
    (executePacket c x (a + totalLatency c)).map OutputPacket.origin = some a ∧
    (executePacket c x (b + totalLatency c)).map OutputPacket.origin = some b ∧
    (a < b ↔ a + totalLatency c < b + totalLatency c) := by
  simp [output_identity c x a ht, output_identity c x b ht, referencePacket]

theorem output_progress (c : Resolved) (x : History) (t : Nat)
    (ht : 0 < c.taps) (he : enabled c x t = true) :
    (execute c x (t + totalLatency c)).dout = some (arithmeticSpec c x t) ∧
    (c.asyncMode = true → (execute c x (t + totalLatency c)).dvalid = some true) := by
  rw [public_outputs_correct c x _ ht]
  simp only [specification, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right]
  constructor
  · trivial
  · intro ha
    have hx : (x t).en = true := by simpa [enabled, ha] using he
    simp [ha, hx]

theorem pipeline_fill (c : Resolved) (x : History) (t : Nat)
    (ht : 0 < c.taps) (hfill : t < totalLatency c) :
    execute c x t = ⟨none, none, none⟩ := by
  rw [public_outputs_correct c x t ht]
  simp [specification, show ¬totalLatency c ≤ t by omega]

theorem fixed_point_numerics (c : Resolved) (x : History) (t lane : Nat)
    (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    laneExec c x t (executeFrame c x t) lane = laneSumSpec c x t lane ∧
    signedDecode (outputWidth c)
      (encodeInt (outputWidth c) (laneExec c x t (executeFrame c x t) lane)) =
      laneSumSpec c x t lane := by
  have hv := laneExec_correct c x t _ lane (executeFrame_correct c x t ht)
  constructor
  · exact hv
  · rw [hv]
    exact output_lane_decodes_exactly c x t lane hd hc

def witnessInput : History := fun t =>
  ⟨t + 1, 1, decide (t = 0), true⟩

/-- Legal productive controls exist for every represented positive-tap geometry,
including arbitrary stream count, real/complex mode and pipeline latencies. -/
theorem productive_witness (c : Resolved) (ht : 0 < c.taps) :
    ∃ x : History, (∀ t, enabled c x t = true) ∧
      ∀ t, executePacket c x (t + totalLatency c) = some (referencePacket c x t) := by
  refine ⟨witnessInput, ?_, ?_⟩
  · intro t; simp [enabled, witnessInput]
  · intro t; exact output_identity c witnessInput t ht

def originChain (c : Resolved) (x : History) : Nat → Option Nat → List Nat
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some t => t :: originChain c x n (predecessor c x t)

theorem originChain_none (c : Resolved) (x : History) (n : Nat) :
    originChain c x n none = [] := by cases n <;> rfl

theorem sampleChain_origins (c : Resolved) (x : History) (n : Nat) (o : Option Nat) :
    (sampleChain c x n o).filterMap Sample.origin = originChain c x n o := by
  induction n generalizing o with
  | zero => simp [sampleChain, originChain]
  | succ n ih => cases o <;> simp [sampleChain, originChain, zeroSample, inputSample, ih, originChain_none]

theorem originChain_bound (c : Resolved) (x : History) (n t j : Nat)
    (h : j ∈ originChain c x n (some t)) : j ≤ t := by
  induction n generalizing t with
  | zero => simp [originChain] at h
  | succ n ih =>
      simp only [originChain, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_refl _
      · cases hp : predecessor c x t with
        | none => cases n <;> simp [hp, originChain] at h
        | some u =>
            rw [hp] at h
            have hj := ih u h
            have hu := predecessor_strict c x t u hp
            omega

theorem originChain_strict (c : Resolved) (x : History) (n : Nat) (o : Option Nat) :
    (originChain c x n o).Pairwise (fun newer older => older < newer) := by
  induction n generalizing o with
  | zero => simp [originChain]
  | succ n ih =>
      cases o with
      | none => simp [originChain]
      | some t =>
          simp only [originChain, List.pairwise_cons]
          refine ⟨?_, ih _⟩
          intro j hj
          cases hp : predecessor c x t with
          | none => cases n <;> simp [hp, originChain] at hj
          | some u =>
              rw [hp] at hj
              have hju := originChain_bound c x n u j hj
              have hut := predecessor_strict c x t u hp
              omega

/-- All initialized (nonzero-origin) taps retain strictly ordered distinct events. -/
theorem tap_event_order (c : Resolved) (x : History) (t : Nat) (ht : 0 < c.taps) :
    ((executeFrame c x t).filterMap Sample.origin).Pairwise
      (fun newer older => older < newer) := by
  rw [executeFrame_correct c x t ht]
  unfold referenceFrame
  rw [sampleChain_origins]
  exact originChain_strict c x c.taps (some t)

/-!
## Positive regression witnesses for all 9 fixed bugs and async sync carry
-/

def shortPhaseConfig : Resolved :=
  resolve { fallbackDefaults with
    inputExp := 0, pfbExp := 1, taps := 3,
    dataWidth := 3, coeffWidth := 3, coeffBp := 2,
    fanLatency := 1, bramLatency := 1, multLatency := 0, addLatency := 0 }

def ramForwardConfig : Resolved :=
  resolve { fallbackDefaults with
    inputExp := 0, pfbExp := 3, taps := 3,
    dataWidth := 3, coeffWidth := 3, coeffBp := 2,
    fanLatency := 1, bramLatency := 1, multLatency := 0, addLatency := 0 }

def repeatedResetInput : History := fun t => ⟨t + 1, 1, true, true⟩

/-- Repaired CASPER-066: short phase periods use `phase_registers` and RAM mode
uses `collision_data` + `history_mux` forwarding; repeated resets never lose
event 1, even under an adversarial cross-port collision oracle. -/
theorem no_pipeline_collision_witness :
    historyStorage shortPhaseConfig = .registers ∧
    (executeFrame shortPhaseConfig repeatedResetInput 2).map Sample.origin =
      [some 2, some 1, some 0] ∧
    historyStorage ramForwardConfig = .ram ∧
    (executeFrameWithOracle ramForwardConfig repeatedResetInput
      (fun _ _ => [⟨some 999, 7⟩, ⟨some 998, 7⟩]) 3).map Sample.origin =
      [some 3, some 2, some 1] := by
  decide

def freeInput : History := fun _ => ⟨1, 1, false, true⟩

theorem phaseCount_free (c : Resolved) (t : Nat) : phaseCount c freeInput t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [phaseCount, freeInput, enabled, ih]

theorem phaseSpec_free (c : Resolved) (t : Nat) : phaseSpec c freeInput t = t % depth c := by
  rw [phaseSpec, phaseCount_free]

theorem readAddress_free (c : Resolved) (t : Nat) :
    readAddressSpec c freeInput t = t % depth c := by
  rw [(readAddress_eq_phase c freeInput t).2, phaseSpec_free]

def bankWitnessConfig : Resolved :=
  resolve { fallbackDefaults with
    inputExp := 0, pfbExp := 18, taps := 3,
    fanLatency := 1, bramLatency := 1 }

/-- Repaired CASPER-013: crossing the 2^17 bank boundary with `fanLatency = 1`
keeps read address and phase aligned at 131,071. -/
theorem bank_boundary_aligned_witness :
    addressWidth bankWitnessConfig = 18 ∧
    readAddressSpec bankWitnessConfig freeInput 131071 = 131071 ∧
    phaseSpec bankWitnessConfig freeInput 131071 = 131071 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [readAddress_free]; decide
  · rw [phaseSpec_free]; decide

def stallConfig : Resolved :=
  resolve { fallbackDefaults with
    inputExp := 0, pfbExp := 1, taps := 3,
    fanLatency := 0, bramLatency := 0, multLatency := 0, addLatency := 0 }

def stalledInput : History := fun t =>
  ⟨1, 1, decide (t = 0), decide (t < 4 ∨ 6 ≤ t)⟩

/-- Async sync carry across stall gaps:
a due pulse is suppressed while `en = false` (t = 4, 5), held in `sync_delay_en`,
and emitted once on resume (t = 6) under both saved `sync_delay_en` and
fixed `sync_delay_init.m`. -/
theorem stalled_sync_carried_witness :
    syncExec stallConfig stalledInput 4 = false ∧
    syncExec stallConfig stalledInput 5 = false ∧
    syncExec stallConfig stalledInput 6 = true ∧
    syncExec stallConfig stalledInput 7 = false ∧
    syncExecInit stallConfig stalledInput 4 = false ∧
    syncExecInit stallConfig stalledInput 5 = false ∧
    syncExecInit stallConfig stalledInput 6 = true ∧
    syncExecInit stallConfig stalledInput 7 = false ∧
    enabled stallConfig stalledInput 5 = false := by
  decide

/-- Concrete multi-phase witness (`P = 2, taps = 3, L = 4`): phase advances to `1` at `t = 0`,
an idle-cycle `sync` (`sync = true, en = false`) arrives at `t = 1`, resetting phase to `0`
and loading the first `syncCounter = 2`; after `4` enabled clocks (`t = 2, 3, 4, 5`), `sync_out` fires
in phase at `t = 5` (`phaseExec = 1`, wrapping to `0` at `t = 6`)! -/
def idleSyncWitnessInput : History
  | 0 => ⟨10, 1, false, true⟩
  | 1 => ⟨20, 1, true, false⟩
  | _ => ⟨30, 1, false, true⟩

theorem idle_sync_phase_locked_witness :
    phaseExec stallConfig idleSyncWitnessInput 1 = 1 ∧
    (idleSyncWitnessInput 1).sync = true ∧
    (idleSyncWitnessInput 1).en = false ∧
    phaseExec stallConfig idleSyncWitnessInput 2 = 0 ∧
    syncCounter stallConfig idleSyncWitnessInput 2 = 2 ∧
    (execute stallConfig idleSyncWitnessInput 5).syncOut = some true ∧
    (execute stallConfig idleSyncWitnessInput 5).dvalid = some true ∧
    phaseExec stallConfig idleSyncWitnessInput 5 = 1 ∧
    phaseExec stallConfig idleSyncWitnessInput 6 = 0 := by
  decide

def signedComplexConfig : Resolved :=
  resolve { fallbackDefaults with
    inputExp := 0, pfbExp := 1, taps := 3,
    dataWidth := 3, coeffWidth := 3, coeffBp := 2, complexData := true,
    fanLatency := 0, bramLatency := 0, multLatency := 0, addLatency := 0 }

def signedComplexInput : History := fun _ => ⟨57, 77824, false, true⟩

/-- Two scalar complex components (-1,1) multiplied by (2,3): no complex
cross-products, swapped lanes, unsigned decoding or hidden coefficient fanout. -/
theorem signed_complex_order_witness :
    laneSumSpec signedComplexConfig signedComplexInput 0 0 = -2 ∧
    laneSumSpec signedComplexConfig signedComplexInput 0 1 = 3 ∧
    arithmeticSpec signedComplexConfig signedComplexInput 0 = 65027 := by
  decide

/-- Repaired CASPER-188: one-phase (`pfbExp = inputExp`) config is admissible
and uses `phase_registers` without `counter` or `tap_delays`. -/
theorem one_phase_admissible_witness :
    let raw := { fallbackDefaults with inputExp := 2, pfbExp := 2, taps := 3 }
    SourceAdmissible raw ∧
    plan raw = .fixed (resolve raw) ∧
    historyStorage (resolve raw) = .registers ∧
    "counter" ∉ nodeNames (drawPfbFirTaps (resolve raw) (normalizeFloat raw)) ∧
    "tap_delays" ∉ nodeNames (drawPfbFirTaps (resolve raw) (normalizeFloat raw)) := by
  decide

/-- Repaired CASPER-282: one-tap and two-tap configurations are admissible,
bypass/omit nonpositive Slices, and have zero `Slice` blocks in their drawings. -/
theorem one_and_two_tap_admissible_witness :
    let raw1 := { fallbackDefaults with taps := 1 }
    let raw2 := { fallbackDefaults with taps := 2 }
    SourceAdmissible raw1 ∧ plan raw1 = .fixed (resolve raw1) ∧
    historyStorage (resolve raw1) = .bypass ∧
    ((drawPfbFirTaps (resolve raw1) (normalizeFloat raw1)).nodes.all
      fun b => b.ref != "xbsIndex_r4/Slice") = true ∧
    SourceAdmissible raw2 ∧ plan raw2 = .fixed (resolve raw2) ∧
    ((drawPfbFirTaps (resolve raw2) (normalizeFloat raw2)).nodes.all
      fun b => b.ref != "xbsIndex_r4/Slice") = true := by
  decide

/-- Repaired CASPER-278: `multiplier_implementation` is forwarded to `bus_mult`. -/
theorem multiplier_selector_distinguishes_witness :
    let raw := { fallbackDefaults with multiplierImplementation := "embedded multiplier core" }
    (childRequests (resolve raw)).multiplierImplementation = "embedded multiplier core" ∧
    (childRequests (resolve raw)).multiplierImplementation ≠ "behavioral HDL" := by
  decide

/-- Repaired CASPER-199 & CASPER-221: custom complex floating-point configuration
is admissible, forwards custom exp/frac/latency to per-lane Converts, sizes
`bus_mult` and `bus_adder_tree` for all doubled complex lanes, and omits `fixed_to_float`. -/
theorem complex_float_admissible_witness :
    let raw := { fallbackDefaults with
      inputExp := 0, pfbExp := 2, taps := 2, complexData := true,
      floatingPoint := .on, floatSelector := 2, expWidth := 8, fracWidth := 24,
      fixedFloatLatency := 2 }
    SourceAdmissible raw ∧
    plan raw = .floating (resolve raw) (normalizeFloat raw) ∧
    (floatChildRequests raw).multiplierVectorA = 4 ∧
    (floatChildRequests raw).converterVectors = 4 ∧
    (floatChildRequests raw).adderVectorCount = 2 ∧
    (floatChildRequests raw).converterLatency = 2 ∧
    floatTotalLatency (resolve raw) (normalizeFloat raw) = 11 := by
  decide

/-- Repaired CASPER-330: oversized RAM bus width (> 21420 bits) is rejected finitely
as `.unrepresented` rather than diverging in the layout loop. -/
theorem oversized_ram_rejected_finitely_witness :
    let raw := { fallbackDefaults with
      streams := 3, inputExp := 5, pfbExp := 10, taps := 30, dataWidth := 8 }
    requestedMemoryWidth raw = 22272 ∧
    layoutRequired raw = true ∧
    layoutOK raw = false ∧
    plan raw = .unrepresented [.layoutRejected 22272] := by
  decide

/-- Repaired CASPER-347: comparator bank decode handles 2048 banks (> 1024, where
2^bank would overflow double precision) without any one-hot ROM. -/
theorem deep_bank_no_rom_overflow_witness :
    writeGate true true 2048 1500 1500 = true ∧
    writeGate true true 2048 1500 1499 = false ∧
    writeGate false true 2048 1500 1500 = false := by
  decide

theorem service_reaches_enabled (c : Resolved) (x : History) (n k t : Nat)
    (hs : serviceCount c x n + k < serviceCount c x t) :
    ∃ u, n ≤ u ∧ u < t ∧ serviceCount c x u = serviceCount c x n + k ∧ enabled c x u = true := by
  induction t with
  | zero =>
      simp only [serviceCount] at hs
      omega
  | succ t ih =>
      by_cases hst : serviceCount c x n + k < serviceCount c x t
      · obtain ⟨u, hnu, hut, hu, he⟩ := ih hst
        exact ⟨u, hnu, by omega, hu, he⟩
      · have he : enabled c x t = true := by
          cases h : enabled c x t
          · simp [serviceCount, h] at hs; omega
          · rfl
        have hstep : serviceCount c x (t + 1) = serviceCount c x t + 1 := by
          simp [serviceCount, he]
        have hnt : n ≤ t := by
          apply Nat.le_of_not_lt
          intro hlt
          have hmono := serviceCount_mono c x (a := t + 1) (b := n) (by omega)
          omega
        exact ⟨t, hnt, by omega, by omega, he⟩

theorem lastAcceptedSync_quiet (c : Resolved) (x : History) (t n : Nat) (hn : n < t)
    (hs : acceptedSyncIn c x n = true)
    (hq : ∀ j, n < j → j < t → acceptedSyncIn c x j = false) :
    lastAcceptedSync c x t = some n := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases hnt : n = t
      · subst n; simp [lastAcceptedSync, hs]
      · have hlt : n < t := by omega
        have hprev := ih hlt (fun j hj hjt => hq j hj (by omega))
        simp [lastAcceptedSync, hq t hlt (by omega), hprev]

private theorem latest_load (c : Resolved) (x : History) (t n : Nat)
    (h : lastAcceptedSync c x t = some n) :
    (x n).sync = true ∧ ∀ j, n < j → j < t → (x j).sync = false := by
  induction t with
  | zero => simp [lastAcceptedSync] at h
  | succ t ih =>
    rw [lastAcceptedSync] at h
    split at h
    · cases h
      exact ⟨by assumption, by intros; omega⟩
    · rename_i hn
      obtain ⟨hs, hq⟩ := ih h
      refine ⟨hs, fun j hj hjt => ?_⟩
      by_cases he : j = t
      · subst j; simpa [acceptedSyncIn] using hn
      · exact hq j hj (by omega)

private theorem stage_origin (c : Resolved) (x : History) (t : Nat)
    (h : stageSpec c x t = true) :
    enabled c x t = true ∧ ∃ n, n < t ∧ lastAcceptedSync c x t = some n ∧
      serviceCount c x t + 1 = serviceCount c x (n + 1) + depth c := by
  simp only [stageSpec, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have hp := depth_pos c
  cases hl : lastAcceptedSync c x t with
  | none => simp [hl] at h
  | some n =>
    simp only [hl, decide_eq_true_eq] at h
    exact ⟨n, lastAcceptedSync_bound _ _ _ _ hl, rfl, by omega⟩

/-- Two distinct enabled outputs of a stage are always at least P services
apart. Thus a downstream stage cannot be reloaded before its due beat. -/
theorem stage_spacing (c : Resolved) (x : History) (u t : Nat) (hut : u < t)
    (hu : stageSpec c x u = true) (ht : stageSpec c x t = true) :
    serviceCount c x (u + 1) + depth c ≤ serviceCount c x t + 1 := by
  obtain ⟨he, a, ha, hla, hca⟩ := stage_origin c x u hu
  obtain ⟨_, b, _, hlb, hcb⟩ := stage_origin c x t ht
  by_cases h : u ≤ b
  · have := serviceCount_mono c x (a := u + 1) (b := b + 1) (by omega)
    omega
  · obtain ⟨hs, hq⟩ := latest_load c x t b hlb
    have hb := lastAcceptedSync_quiet c x u b (by omega) hs
      (fun j hj hju => hq j hj (by omega))
    have hab := Option.some.inj (hla.symm.trans hb)
    subst b
    have hm := serviceCount_mono c x (a := u + 1) (b := t) hut
    rw [serviceCount, ite_eq_left he] at hm
    omega

/-- A raw load only needs protection from another load until the first
handoff. The rest of the pipeline is protected by `stage_spacing`. -/
theorem cascade_delivery (c : Resolved) (k : Nat) (x : History) (n t : Nat)
    (hk : 0 < k) (hn : n < t) (hs : (x n).sync = true)
    (hq : ∀ j, n < j → j < t →
      serviceCount c x (j + 1) < serviceCount c x (n + 1) + depth c → (x j).sync = false)
    (he : enabled c x t = true)
    (hc : serviceCount c x t + 1 = serviceCount c x (n + 1) + depth c * k) :
    cascade c stageSpec k x t = true := by
  induction k generalizing x n with
  | zero => omega
  | succ k ih =>
    rw [cascade]
    rw [Nat.mul_succ] at hc
    have hp := depth_pos c
    have fire : ∀ u, n < u → u ≤ t → enabled c x u = true →
        serviceCount c x u + 1 = serviceCount c x (n + 1) + depth c →
        stageSpec c x u = true := by
      intro u hnu hut hu hcu
      have hl := lastAcceptedSync_quiet c x u n hnu hs (by
        intro j hj hju
        have hm := serviceCount_mono c x (a := j + 1) (b := u) hju
        exact hq j hj (by omega) (by omega))
      simp only [stageSpec, hu, hl, Bool.true_and, decide_eq_true_eq]
      omega
    by_cases hzero : k = 0
    · subst k; rw [Nat.mul_zero] at hc
      exact fire t hn (Nat.le_refl _) he (by omega)
    · have hprod := Nat.mul_pos hp (Nat.pos_of_ne_zero hzero)
      obtain ⟨u, hnu, hut, hcu, hu⟩ :=
        service_reaches_enabled c x (n + 1) (depth c - 1) t (by omega)
      have hf := fire u hnu (by omega) hu (by omega)
      refine ih (handoff x (stageSpec c x)) u (by omega) hut hf ?_ he ?_
      · intro j hj _ hjc
        simp only [handoff_service] at hjc
        change stageSpec c x j = false
        cases h : stageSpec c x j with
        | false => rfl
        | true =>
          have hsp := stage_spacing c x u j hj hf h
          rw [serviceCount, ite_eq_left (stage_origin c x j h).1] at hjc
          omega

      · simp only [handoff_service]
        rw [serviceCount, ite_eq_left hu]
        omega

/-- Every delivered marker has an input origin exactly k spectra earlier
in enabled time. In particular the cascade cannot fire during cold fill. -/
theorem cascade_origin (c : Resolved) (k : Nat) (x : History) (t : Nat)
    (hk : 0 < k) (h : cascade c stageSpec k x t = true) :
    enabled c x t = true ∧ ∃ n, n < t ∧ (x n).sync = true ∧
      serviceCount c x t + 1 = serviceCount c x (n + 1) + depth c * k := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [cascade] at h
    rw [Nat.mul_succ]
    obtain ⟨u, hut, hu, hc⟩ : ∃ u, u ≤ t ∧ stageSpec c x u = true ∧
        serviceCount c x t = serviceCount c x u + depth c * k := by
      by_cases hz : k = 0
      · subst k; exact ⟨t, by omega, h, by simp⟩
      obtain ⟨_, u, hut, hu, hc⟩ := ih _ (by omega) h
      simp only [handoff_service] at hc
      change stageSpec c x u = true at hu
      rw [serviceCount, ite_eq_left (stage_origin c x u hu).1] at hc
      exact ⟨u, by omega, hu, by omega⟩
    obtain ⟨_, n, hn, hl, hcount⟩ := stage_origin c x u hu
    refine ⟨?_, n, by omega, (latest_load c x u n hl).1, by omega⟩
    by_cases hz : k = 0
    · subst k; exact (stage_origin c x t h).1
    exact (ih _ (by omega) h).1

theorem sync_output (c : Resolved) (x : History) (t : Nat) :
    (execute c x (t + totalLatency c)).syncOut = some (syncSpec c x t) := by
  simp [execute, sourcePipeline_clock, sync_contract]

/-- An idle reset is accepted immediately even if phase was nonzero.
There may be arbitrary stalls between the reset and the completing service.
Only later raw resets are excluded, since they change the reference phase. -/
theorem idle_sync_fires_in_phase (c : Resolved) (x : History) (n t : Nat)
    (ha : c.asyncMode = true) (ht : 1 < c.taps)
    (hidle : (x n).sync = true ∧ (x n).en = false)
    (hn : n < t) (hq : ∀ j, n < j → j < t → (x j).sync = false)
    (he : (x t).en = true)
    (hc : serviceCount c x t + 1 = serviceCount c x (n + 1) + syncLength c) :
    phaseExec c x (n + 1) = 0 ∧ syncCounter c x (n + 1) = depth c ∧
    (∀ j, n < j → j ≤ t →
      phaseExec c x j = (serviceCount c x j - serviceCount c x (n + 1)) % depth c) ∧
    (execute c x (t + totalLatency c)).syncOut = some true ∧
    (execute c x (t + totalLatency c)).dvalid = some true ∧
    phaseExec c x t = depth c - 1 ∧ phaseExec c x (t + 1) = 0 := by
  have hen : enabled c x t = true := by simp [enabled, ha, he]
  have hp := depth_pos c
  have hphase : ∀ j, n < j → j ≤ t →
      phaseExec c x j = (serviceCount c x j - serviceCount c x (n + 1)) % depth c := by
    intro j hj hjt
    have hl := lastAcceptedSync_quiet c x j n hj hidle.1 (fun i hi hij => hq i hi (by omega))
    rw [phase_correct, phaseSpec, phaseCount_eq_service_since_lastSync c x j n hl]
  have hpe : phaseExec c x t = depth c - 1 := by
    rw [hphase t hn (Nat.le_refl _)]
    have hl : syncLength c = depth c * (c.taps - 2) + depth c := by
      unfold syncLength
      rw [show c.taps - 1 = (c.taps - 2) + 1 by omega, Nat.mul_succ]
    rw [show serviceCount c x t - serviceCount c x (n + 1) =
      depth c * (c.taps - 2) + (depth c - 1) by omega,
      Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hs, hr⟩ := (sync_controls c x n).1 hidle.1
  refine ⟨hr, hs, hphase, ?_, ?_, hpe, ?_⟩
  · rw [sync_output]
    exact congrArg some (cascade_delivery c (c.taps - 1) x n t (by omega) hn hidle.1
      (fun j hj hjt _ => hq j hj hjt) hen hc)
  · simp [execute, sourcePipeline_clock, ha, he]
  · rw [phaseExec, ite_eq_left hen, hpe, show depth c - 1 + 1 = depth c by omega, Nat.mod_self]
    simp

/-- Exact period-P stream, including the empty prefix. The arbitrary start
accounts for the generic wrapper's coefficient pipeline, whose fill may
have enable low or high. The singleton wire also satisfies the formula. -/
theorem periodic_sync_after_fill (c : Resolved) (x : History) (start : Nat)
    (hfill : ∀ j, j < start → (x j).sync = false)
    (hs : ∀ j, (x (start + j)).sync = decide (j % depth c = 0))
    (he : ∀ j, enabled c x (start + j) = true) (t : Nat) :
    (execute c x (start + t + totalLatency c)).syncOut =
      some (decide (syncLength c ≤ t ∧ t % depth c = 0)) := by
  rw [sync_output]
  apply congrArg some
  have counts : ∀ j, serviceCount c x (start + j) = serviceCount c x start + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc, serviceCount, ih, ite_eq_left (he j), Nat.add_assoc]
  have after : ∀ j, serviceCount c x (start + j + 1) = serviceCount c x start + j + 1 :=
    fun j => by rw [serviceCount, counts, ite_eq_left (he j)]
  by_cases hz : c.taps - 1 = 0
  · simp [syncSpec, syncLength, hz, cascade, hs]
  have hk := Nat.pos_of_ne_zero hz
  have hp := Nat.mul_pos (depth_pos c) hk
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨_, n, _, hn, hc⟩ := cascade_origin c (c.taps - 1) x (start + t) hk h
    have hn0 : start ≤ n := by
      apply Nat.le_of_not_lt
      intro hlt
      rw [hfill n hlt] at hn
      contradiction
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn0
    rw [hs, decide_eq_true_eq] at hn
    rw [counts, after] at hc
    rw [show t = i + depth c * (c.taps - 1) by omega, Nat.add_mul_mod_self_left]
    exact ⟨Nat.le_add_left _ _, hn⟩
  · rintro ⟨ht, hmod⟩
    unfold syncLength at ht
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_comm] at hi
    rw [hi, Nat.add_mul_mod_self_left] at hmod
    refine cascade_delivery c (c.taps - 1) x (start + i) (start + t) hk
      (by omega) (by simp [hs, hmod]) ?_ (he t) (by rw [counts, after]; omega)
    intro j hj _ hjc
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hj)
    rw [hd, Nat.add_assoc start i d] at hjc ⊢
    rw [after, after] at hjc
    rw [hs, ← Nat.mod_add_mod, hmod, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)

theorem periodic_sync (c : Resolved) (x : History)
    (hs : ∀ j, (x j).sync = decide (j % depth c = 0))
    (he : ∀ j, (x j).en = true) (t : Nat) :
    (execute c x (t + totalLatency c)).syncOut =
      some (decide (syncLength c ≤ t ∧ t % depth c = 0)) := by
  simpa only [Nat.zero_add] using periodic_sync_after_fill c x 0 (by intros; omega)
    (by simpa only [Nat.zero_add] using hs) (by simp [enabled, he]) t

/-- Finite input-side service suffices for sync delivery under the repaired
cascade. Arbitrary earlier history and finite stall gaps are permitted. -/
theorem sync_progress (c : Resolved) (x : History) (n t : Nat)
    (ht : 0 < c.taps) (hd : 0 < syncLength c)
    (hs : acceptedSyncIn c x n = true)
    (hq : ∀ j, n < j → j < t → acceptedSyncIn c x j = false)
    (hservice : serviceCount c x (n + 1) + syncLength c ≤ serviceCount c x t) :
    ∃ u, n < u ∧ u < t ∧
      (execute c x (u + totalLatency c)).syncOut = some true := by
  have hlt : serviceCount c x (n + 1) + (syncLength c - 1) < serviceCount c x t := by omega
  obtain ⟨u, hnu, hut, hcount, hen⟩ := service_reaches_enabled c x (n + 1) (syncLength c - 1) t hlt
  have hk : 0 < c.taps - 1 := by
    by_cases h : c.taps = 1
    · simp [syncLength, h] at hd
    · omega
  refine ⟨u, by omega, hut, ?_⟩
  rw [sync_output]
  apply congrArg some
  exact cascade_delivery c (c.taps - 1) x n u hk hnu hs
    (fun j hj hju _ => hq j hj (by omega)) hen (by change _ = _ + syncLength c; omega)

theorem witness_service (c : Resolved) (t : Nat) : serviceCount c witnessInput t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [serviceCount, enabled, witnessInput, ih]

theorem productive_sync_witness (c : Resolved) (ht : 0 < c.taps)
    (hd : 0 < syncLength c) :
    ∃ t, (execute c witnessInput t).syncOut = some true := by
  obtain ⟨u, _, _, hu⟩ := sync_progress c witnessInput 0 (syncLength c + 1) ht hd
    (by simp [acceptedSyncIn, witnessInput])
    (by intro j hj _; simp [acceptedSyncIn, witnessInput, show j ≠ 0 by omega])
    (by simp only [witness_service]; omega)
  exact ⟨u + totalLatency c, hu⟩

theorem configuration_coverage (c : RawConfig) : SourceContract c (plan c) :=
  source_planner_complete c

/-- Entry point from the classified raw parameter family to the complete
public fixed-point behavior; no client-supplied child-correctness premise. -/
theorem source_fixed_complete (raw : RawConfig)
    (hf : floatEnabled raw.floatingPoint = false) (ha : SourceAdmissible raw)
    (x : History) (t : Nat) :
    plan raw = .fixed (resolve raw) ∧
    execute (resolve raw) x t = specification (resolve raw) x t ∧
    (∀ o : CollisionOracle, executeFrameWithOracle (resolve raw) x o t = referenceFrame (resolve raw) x t) ∧
    (∀ lane, lane < components (resolve raw) →
      signedDecode (outputWidth (resolve raw))
        (fieldBits (outputWidth (resolve raw)) (components (resolve raw)) lane
          (arithmeticSpec (resolve raw) x t)) = laneSumSpec (resolve raw) x t lane) := by
  have hs := resolved_shape raw ha
  have ht : 0 < (resolve raw).taps := by omega
  have hd : 0 < (resolve raw).dataWidth := hs.2.2.2.1
  have hc : 0 < (resolve raw).coeffWidth := hs.2.2.2.2.1
  refine ⟨source_fixed_plan raw hf ha, public_outputs_correct _ x t ht,
    fun o => executeFrameWithOracle_correct _ x o t ht, ?_⟩
  intro lane hl
  exact packed_output_lane_decodes_exactly _ x t lane hd hc hl

/-- Entry point from the classified raw parameter family to the repaired
floating-point drawing, converter routing, and tap-history semantics. -/
theorem source_float_complete (raw : RawConfig)
    (hf : floatEnabled raw.floatingPoint = true) (ha : SourceAdmissible raw)
    (x : History) (t : Nat) :
    plan raw = .floating (resolve raw) (normalizeFloat raw) ∧
    allSlicesPositive (drawPfbFirTaps (resolve raw) (normalizeFloat raw)) ∧
    (∀ b ∈ (drawPfbFirTaps (resolve raw) (normalizeFloat raw)).nodes,
      b.ref ≠ "casper_library_misc/fixed_to_float") ∧
    (∀ o : CollisionOracle, executeFrameWithOracle (resolve raw) x o t = referenceFrame (resolve raw) x t) := by
  have hs := resolved_shape raw ha
  have ht : 0 < (resolve raw).taps := by omega
  exact ⟨source_float_plan raw hf ha,
    drawing_slices_positive _ _,
    drawing_never_instantiates_fixed_to_float _ _,
    fun o => executeFrameWithOracle_correct _ x o t ht⟩

end Casper.PfbFirTaps

namespace Casper.PfbFirTaps
namespace Simulink
open Casper.Simulink

def control (c : Resolved) : Ports := bus (Fin c.asyncMode.toNat) flagTy

def inputs (c : Resolved) : Ports :=
  join (join (single (packed (dataBusWidth c))) (single (packed (coefficientBusWidth c))))
    (control c)

def outputs (c : Resolved) : Ports := join (single (packed (outputWordWidth c))) (control c)

def encode (c : Resolved) (x : Stream (inputs c)) : History := fun t =>
  ⟨((x t).data (.inl (.inl ()))).toNat, ((x t).data (.inl (.inr ()))).toNat, (x t).sync,
   if h : 0 < c.asyncMode.toNat then ((x t).data (.inr ⟨0, h⟩)).getLsbD 0 else true⟩

/-- Fill is zero and the valid pin exists only in asynchronous mode. -/
def decode (c : Resolved) (y : Output) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => BitVec.ofNat (outputWordWidth c) (y.dout.getD 0))
    (fun _ => BitVec.ofBool (y.dvalid.getD false)), y.syncOut.getD false⟩

def block (c : Resolved) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (execute c (encode c x) t)⟩

theorem spec (c : Resolved) (ht : 0 < c.taps) (hd : 0 < c.dataWidth) (hc : 0 < c.coeffWidth) :
    Spec (block c) (fun x t => decode c (specification c (encode c x) t)) :=
  fun x => funext fun t => congrArg (decode c) (complete_contract c (encode c x) ht hd hc t).1

/-- A zero marker delay bypasses the accepted-event counter. -/
theorem sync (c : Resolved) (h : syncLength c = 0) : SyncContract (block c) (totalLatency c) := by
  refine ⟨rfl, rfl, fun x => funext fun t => ?_⟩
  change (sourcePipeline c (fun n => some (syncExec c (encode c x) n)) t).getD false = _
  rw [sourcePipeline_clock]
  have hz : c.taps - 1 = 0 := by
    cases Nat.mul_eq_zero.mp h with
    | inl he => exact absurd he (Nat.ne_of_gt (depth_pos c))
    | inr he => exact he
  simp only [shift, syncExec, hz, cascade]
  split <;> rfl

end Simulink
end Casper.PfbFirTaps
