import CasperLean.Core.Ports
import CasperLean.Blocks.PfbFirTapsArithmetic

/-!
Public fixed-point and floating-point contracts for `pfb_fir_taps` at
xzackli/mlib_devel 6989d899ee09873333fdad1b6c182869bcfa027f.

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

/-- Async sync carry across stall gaps (`pfb_fir_taps_init.m:242-250`):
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

/-- **Explicit Positive Behavioral Theorem (Bug #6 — Idle-Cycle `sync` Phase-Lock)**:
After an idle-cycle `sync` (`(x t₀).sync = true`, `(x t₀).en = false` in `asyncMode = true`,
even when `phaseExec c x t₀` was at an arbitrary misaligned phase!) followed by
`P * (c.taps - 1)` enabled clocks (`P = depth c`), `sync_delay_en` and `phaseExec`
both load/reset on `t₀`, step in lockstep `phaseExec c x (t₀ + 1 + k) = k % depth c`,
and `sync_out` (`execute c x (t₀ + depth c * (c.taps - 1) + totalLatency c)`) fires
`some true` with `dvalid = some true` in exact phase with the polyphase cycle
(`phaseExec = depth c - 1`, wrapping to `0` on the immediately following clock)! -/
theorem idle_sync_fires_in_phase (c : Resolved) (x : History) (t₀ : Nat)
    (ha : c.asyncMode = true) (ht : 1 < c.taps)
    (hidle_sync : (x t₀).sync = true ∧ (x t₀).en = false)
    (hrun : ∀ k, k < depth c * (c.taps - 1) →
      (x (t₀ + 1 + k)).sync = false ∧ (x (t₀ + 1 + k)).en = true) :
    let L := depth c * (c.taps - 1)
    let t_fire := t₀ + L
    phaseExec c x (t₀ + 1) = 0 ∧
    syncCounter c x (t₀ + 1) = L ∧
    (∀ k, k < L → phaseExec c x (t₀ + 1 + k) = k % depth c) ∧
    (∀ k, k + 1 < L →
      (execute c x (t₀ + 1 + k + totalLatency c)).syncOut = some false) ∧
    (execute c x (t_fire + totalLatency c)).syncOut = some true ∧
    (execute c x (t_fire + totalLatency c)).dvalid = some true ∧
    phaseExec c x t_fire = depth c - 1 ∧
    phaseExec c x (t_fire + 1) = 0 := by
  dsimp only
  let L := depth c * (c.taps - 1)
  have hP : 0 < depth c := Nat.two_pow_pos _
  have hL_pos : 0 < L := Nat.mul_pos hP (by omega)
  have hL_eq : syncLength c = L := rfl
  have hp0 : phaseExec c x (t₀ + 1) = 0 := by simp [phaseExec, hidle_sync.1]
  have hs0 : syncCounter c x (t₀ + 1) = L := by simp [syncCounter, hidle_sync.1, hL_eq]
  have hstep : ∀ k, k ≤ L →
      phaseCount c x (t₀ + 1 + k) = k ∧
      syncCounter c x (t₀ + 1 + k) = L - k ∧
      lastAcceptedSync c x (t₀ + 1 + k) = some t₀ ∧
      serviceCount c x (t₀ + 1 + k) = serviceCount c x (t₀ + 1) + k := by
    intro k hk
    induction k with
    | zero =>
        simp [phaseCount, syncCounter, lastAcceptedSync, acceptedSyncIn, hidle_sync.1, hL_eq]
    | succ k ih =>
        obtain ⟨hpc, hsc, hlas, hsrv⟩ := ih (by omega)
        obtain ⟨hns, hen⟩ := hrun k (by omega)
        have henab : enabled c x (t₀ + 1 + k) = true := by simp [enabled, ha, hen]
        have hidx : t₀ + 1 + (k + 1) = (t₀ + 1 + k) + 1 := by omega
        rw [hidx]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [phaseCount, hns, henab, hpc]
        · simp [syncCounter, hns, henab, hsc]; omega
        · simp [lastAcceptedSync, acceptedSyncIn, hns, hlas]
        · simp [serviceCount, henab, hsrv]; omega
  refine ⟨hp0, hs0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [phase_correct, phaseSpec, (hstep k (by omega)).1]
  · intro k hk
    rw [public_outputs_correct c x _ (by omega)]
    simp only [specification, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right]
    have hsc := (hstep k (by omega)).2.1
    rw [← sync_contract]
    have henab : enabled c x (t₀ + 1 + k) = true := by
      simp [enabled, ha, (hrun k (by omega)).2]
    simp [syncExec, hL_eq, show L ≠ 0 by omega, ha, acceptedSyncOut, syncDelayLevel,
      hsc, henab, show L - k ≠ 1 by omega]
  · have hfire_idx : t₀ + L = t₀ + 1 + (L - 1) := by omega
    rw [public_outputs_correct c x _ (by omega)]
    simp only [specification, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right]
    rw [← sync_contract, hfire_idx]
    have hsc := (hstep (L - 1) (by omega)).2.1
    have henab : enabled c x (t₀ + 1 + (L - 1)) = true := by
      simp [enabled, ha, (hrun (L - 1) (by omega)).2]
    simp [syncExec, hL_eq, show L ≠ 0 by omega, ha, acceptedSyncOut, syncDelayLevel,
      hsc, henab, show L - (L - 1) = 1 by omega]
  · have hfire_idx : t₀ + L = t₀ + 1 + (L - 1) := by omega
    rw [public_outputs_correct c x _ (by omega)]
    simp only [specification, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right, ha,
      Option.some.injEq]
    change (x (t₀ + L)).en = true
    rw [hfire_idx]
    exact (hrun (L - 1) (by omega)).2
  · have hfire_idx : t₀ + L = t₀ + 1 + (L - 1) := by omega
    have hse : syncExec c x (t₀ + L) = true := by
      rw [hfire_idx]
      have hsc := (hstep (L - 1) (by omega)).2.1
      have henab : enabled c x (t₀ + 1 + (L - 1)) = true := by
        simp [enabled, ha, (hrun (L - 1) (by omega)).2]
      simp [syncExec, hL_eq, show L ≠ 0 by omega, ha, acceptedSyncOut, syncDelayLevel,
        hsc, henab, show L - (L - 1) = 1 by omega]
    exact (syncExec_phase_locked c x (t₀ + L) ht hse).2.1
  · have hfire_idx : t₀ + L = t₀ + 1 + (L - 1) := by omega
    have hse : syncExec c x (t₀ + L) = true := by
      rw [hfire_idx]
      have hsc := (hstep (L - 1) (by omega)).2.1
      have henab : enabled c x (t₀ + 1 + (L - 1)) = true := by
        simp [enabled, ha, (hrun (L - 1) (by omega)).2]
      simp [syncExec, hL_eq, show L ≠ 0 by omega, ha, acceptedSyncOut, syncDelayLevel,
        hsc, henab, show L - (L - 1) = 1 by omega]
    have hns : (x (t₀ + L)).sync = false := by
      rw [hfire_idx]
      exact (hrun (L - 1) (by omega)).1
    exact (syncExec_phase_locked c x (t₀ + L) ht hse).2.2 hns

/-- Concrete multi-phase witness (`P = 2, taps = 3, L = 4`): phase advances to `1` at `t = 0`,
an idle-cycle `sync` (`sync = true, en = false`) arrives at `t = 1`, resetting phase to `0`
and loading `syncCounter = 4`; after `4` enabled clocks (`t = 2, 3, 4, 5`), `sync_out` fires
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
    syncCounter stallConfig idleSyncWitnessInput 2 = 4 ∧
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

/-- Finite input-side service suffices for sync delivery under the repaired
accepted-sync latch. Arbitrary earlier history and finite stall gaps are permitted. -/
theorem sync_progress (c : Resolved) (x : History) (n t : Nat)
    (ht : 0 < c.taps) (hd : 0 < syncLength c)
    (hs : acceptedSyncIn c x n = true)
    (hq : ∀ j, n < j → j < t → acceptedSyncIn c x j = false)
    (hservice : serviceCount c x (n + 1) + syncLength c ≤ serviceCount c x t) :
    ∃ u, n < u ∧ u < t ∧
      (execute c x (u + totalLatency c)).syncOut = some true := by
  have hlt : serviceCount c x (n + 1) + (syncLength c - 1) < serviceCount c x t := by omega
  obtain ⟨u, hnu, hut, hcount, hen⟩ := service_reaches_enabled c x (n + 1) (syncLength c - 1) t hlt
  have hlu := lastAcceptedSync_quiet c x u n (by omega) hs (fun j hj hju => hq j hj (by omega))
  refine ⟨u, by omega, hut, ?_⟩
  rw [public_outputs_correct c x _ ht]
  simp [specification, syncSpec, show syncLength c ≠ 0 by omega, hen, hlu, hcount]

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
  simp only [shift, syncExec, h, ↓reduceIte]
  split <;> rfl

end Simulink
end Casper.PfbFirTaps
