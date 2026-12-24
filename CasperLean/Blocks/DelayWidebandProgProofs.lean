import CasperLean.Core.Ports
import CasperLean.Blocks.DelayWidebandProgSpec
import CasperLean.Blocks.DelayBramProgHistory
import CasperLean.Blocks.DelayBramProgDpProofs
import CasperLean.Blocks.BarrelSwitcherProofs

namespace Casper.DelayWidebandProg

theorem pipelineSpec_succ {β : Type} (initial : Nat → β) (history : Nat → β)
    (t : Nat) :
    pipelineSpec initial history (t + 1) = shift (history t) (pipelineSpec initial history t) := by
  funext i
  cases i with
  | zero => simp [pipelineSpec, shift]
  | succ i =>
    by_cases h : i < t
    · have h' : i + 1 < t + 1 := by omega
      have he : t + 1 - (i + 1 + 1) = t - (i + 1) := by omega
      simp [pipelineSpec, shift, h, h', he]
    · have h' : ¬i + 1 < t + 1 := by omega
      have he : i + 1 - (t + 1) = i - t := by omega
      simp [pipelineSpec, shift, h, h', he]

theorem enabledHistory_succ {β : Type} (c : RuntimeConfig) (xs : Nat → Input α)
    (initial history : Nat → β) (t : Nat) :
    enabledHistory c xs initial history (t+1) =
      if !c.async || (xs t).enable then shift (history t) (enabledHistory c xs initial history t)
      else enabledHistory c xs initial history t := by
  funext i
  rw [enabledHistory]
  split <;> rfl

theorem enabledHistory_continuous {β : Type} (c : RuntimeConfig) (xs : Nat → Input α)
    (ha : Continuous c xs) (initial history : Nat → β) (t : Nat) :
    enabledHistory c xs initial history t = pipelineSpec initial history t := by
  induction t with
  | zero => rw [pipelineSpec_zero]; rfl
  | succ t ih => rw [enabledHistory_succ, ite_eq_left (ha t), ih, pipelineSpec_succ]

theorem controlSpec_zero (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) : controlSpec c seed xs 0 = seed := by
  simp [controlSpec, registerSpec, lastLoad, adderSpec,
    pipelineSpec_zero]
  rfl

theorem controlSpec_succ (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t : Nat) :
    controlSpec c seed xs (t + 1) = controlStep c (controlSpec c seed xs t) (xs t) := by
  simp only [controlSpec, controlStep, registerSpec_succ, Nat.min_def, adderSpec,
    Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, pipelineSpec_succ, enabledHistory_succ, effective, remainder,
    remainderSpec, effectiveSpec]

theorem control_run_matches (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t : Nat) : controlRun c seed xs t = controlSpec c seed xs t := by
  induction t with
  | zero => exact (controlSpec_zero c seed xs).symm
  | succ t ih => rw [controlRun, ih, ← controlSpec_succ]

theorem tap_pipeline {β : Type} (latency : Nat) (initial : Nat → β)
    (history : Nat → β) (t : Nat) :
    tap latency (pipelineSpec initial history t) (history t) =
      delayed latency initial history t := by
  by_cases hz : latency = 0
  · simp [tap, delayed, hz]
  · by_cases h : latency ≤ t
    · have hi : latency - 1 < t := by omega
      have he : latency - 1 + 1 = latency := by omega
      simp [tap, delayed, pipelineSpec, hz, h, hi, he]
    · have hi : ¬latency - 1 < t := by omega
      have he : latency - 1 - t = latency - t - 1 := by omega
      simp [tap, delayed, pipelineSpec, hz, h, hi, he]

theorem sp_control_matches (c : RuntimeConfig) (seed : Seed α) (xs : Nat → Input α)
    (lane : Nat) : spControl c seed xs lane = spControlSpec c seed xs lane := by
  funext t
  simp only [spControl, spControlSpec, control_run_matches]
  rfl

theorem dp_input_matches (c : RuntimeConfig) (seed : Seed α) (xs : Nat → Input α)
    (lane : Nat) : dpInput c seed xs lane = dpInputSpec c seed xs lane := by
  funext t
  simp only [dpInput, dpInputSpec, control_run_matches]
  rfl

/-- Every selected RAM output is its independent immutable-history specification.
No memory correctness, child contract, or output equation is a premise. -/
theorem bank_refinement (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t lane : Nat) :
    bankOutput c zero seed xs t lane = bankSpec c zero seed xs t lane := by
  unfold bankOutput bankSpec
  split
  · change some (Casper.DelayBramProg.modelOutput (spConfig c) (initialSample zero)
      (seed.sp lane) (spControl c seed xs lane) (fun k => inputSample xs k lane) t) = _
    rw [Casper.DelayBramProg.model_contract, sp_control_matches]
  · change CasperLean.DelayBramProgDp.dout (dpConfig c) (initialSample zero)
      (dpInput c seed xs lane) t = _
    rw [CasperLean.DelayBramProgDp.dout_eq_publicContract, dp_input_matches]

theorem barrel_input_refinement (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) :
    barrelInput c zero seed xs = barrelInputSpec c zero seed xs := by
  funext t
  unfold barrelInput barrelInputSpec
  simp only [control_run_matches, controlSpec]
  have hs : selectorLatency c ≠ 0 := by unfold selectorLatency; split <;> omega
  have hsync : tap (syncLatency c) (pipelineSpec seed.control.syncPipe
      (fun k => (xs k).sync) t) (xs t).sync =
      delayed (syncLatency c) seed.control.syncPipe (fun k => (xs k).sync) t :=
    tap_pipeline _ _ (fun k => (xs k).sync) _
  rw [hsync]
  simp only [bank_refinement, tap, hs, syncLatency, Nat.add_eq_zero_iff, Nat.one_ne_zero,
    and_false, ↓reduceIte]

theorem barrel_legal (c : RuntimeConfig) (hn : 0 < c.n) :
    Casper.Blocks.BarrelSwitcher.Legal (barrelConfig c) := ⟨hn, Nat.le_refl _⟩

/-- The closed zero-stage rotation is the direct bank wire. -/
theorem single_lane_bypass (c : RuntimeConfig) (h : c.n = 0) (zero : α)
    (seed : Seed α) (xs : Nat → Input α) (t : Nat) :
    outputAt c zero seed xs t =
      ⟨tap (c.bramLatency+1) (controlRun c seed.control xs t).syncPipe (xs t).sync,
       if c.async then some ((xs t).enable && tap (c.bramLatency+1)
         (controlRun c seed.control xs t).enablePipe (xs t).enable) else none,
       bankOutput c zero seed xs t⟩ := by
  rw [outputAt, ite_eq_left h]
  rfl

theorem public_refinement (c : RuntimeConfig) (zero : α)
    (seed : Seed α) (xs : Nat → Input α) (t : Nat) :
    (outputAt c zero seed xs t).sync = (contract c zero seed xs t).sync ∧
    (outputAt c zero seed xs t).valid = (contract c zero seed xs t).valid ∧
    ∀ lane, lane < lanes c →
      (outputAt c zero seed xs t).data lane = (contract c zero seed xs t).data lane := by
  by_cases hz : c.n = 0
  · rw [outputAt, ite_eq_left hz, barrel_input_refinement]
    simp [contract, Casper.Blocks.BarrelSwitcher.spec, Casper.Blocks.BarrelSwitcher.specSync,
      Casper.Blocks.BarrelSwitcher.specDvalid, Casper.Blocks.BarrelSwitcher.specLatched,
      Casper.Blocks.BarrelSwitcher.dvalidOf, Casper.Blocks.BarrelSwitcher.specData, barrelConfig,
      hz, lanes, reverseLane, barrelInputSpec, bank_refinement]
  have hn : 0 < c.n := by omega
  have h := Casper.Blocks.BarrelSwitcher.outputAt_refines_spec (barrelConfig c)
    (barrel_legal c hn) seed.barrel (barrelInput c zero seed xs) t
  rw [barrel_input_refinement] at h
  rw [outputAt, ite_eq_right hz]
  unfold observe run
  rw [barrel_input_refinement]
  exact ⟨h.1, h.2.1, fun lane _ => h.2.2 (reverseLane c lane) (reverseLane_bound c lane)⟩

/-- Full parent control state and every public value, provenance tag and sideband.
The child state refinements below discharge each RAM dependency separately. -/
theorem full_contract (c : RuntimeConfig) (_hc : SourceLegal c) (zero : α)
    (seed : Seed α) (xs : Nat → Input α) (t : Nat) :
    controlRun c seed.control xs t = controlSpec c seed.control xs t ∧
    (∀ lane, bankOutput c zero seed xs t lane = bankSpec c zero seed xs t lane) ∧
    (outputAt c zero seed xs t).sync = (contract c zero seed xs t).sync ∧
    (outputAt c zero seed xs t).valid = (contract c zero seed xs t).valid ∧
    ∀ lane, lane < lanes c →
      (outputAt c zero seed xs t).data lane = (contract c zero seed xs t).data lane :=
  ⟨control_run_matches c seed.control xs t, fun lane => bank_refinement c zero seed xs t lane,
    public_refinement c zero seed xs t⟩

/-- All represented SP state: both arithmetic registers, counter, RAM and output
pipeline, with child initialization seeds kept explicit. -/
theorem sp_state_contract (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (lane t : Nat) :
    (spRun c zero seed xs lane t).address = Casper.DelayBramProg.addressAt (spConfig c)
      (seed.sp lane) (spControlSpec c seed xs lane) t ∧
    (spRun c zero seed xs lane t).second = Casper.DelayBramProg.limitAt (spConfig c)
      (seed.sp lane) (spControlSpec c seed xs lane) t ∧
    (∀ address, (spRun c zero seed xs lane t).memory address = Casper.DelayBramProg.valueOf
      (initialSample zero) (fun k => inputSample xs k lane)
      (Casper.DelayBramProg.lastVisit (Casper.DelayBramProg.addressAt (spConfig c)
        (seed.sp lane) (spControlSpec c seed xs lane)) t address)) ∧
    (∀ stage, (spRun c zero seed xs lane t).pipeline stage =
      if stage < t then Casper.DelayBramProg.readSpec (spConfig c) (initialSample zero)
        (seed.sp lane) (spControlSpec c seed xs lane) (fun k => inputSample xs k lane)
        (t - (stage + 1)) else initialSample zero) := by
  unfold spRun
  rw [sp_control_matches]
  exact ⟨Casper.DelayBramProg.execute_address _ _ _ _ _ _,
    Casper.DelayBramProg.execute_second _ _ _ _ _ _,
    Casper.DelayBramProg.execute_memory _ _ _ _ _ _,
    Casper.DelayBramProg.execute_pipeline _ _ _ _ _ _⟩

/-- All represented DP state: counter, registered address, RAM and output stages.
Enable affects the counter; the underlying accepted theorem still writes at
every physical clock. -/
theorem dp_state_contract (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (lane t : Nat) :
    (dpRun c zero seed xs lane t).clock = t ∧
    (dpRun c zero seed xs lane t).wrAddr = CasperLean.DelayBramProgDp.writeAddress
      (dpConfig c) (dpInputSpec c seed xs lane) t ∧
    (dpRun c zero seed xs lane t).rdAddr = CasperLean.DelayBramProgDp.readAddress
      (dpConfig c) (dpInputSpec c seed xs lane) t ∧
    (∀ address, (dpRun c zero seed xs lane t).memory address =
      CasperLean.DelayBramProgDp.historyCell (dpConfig c) (initialSample zero)
        (dpInputSpec c seed xs lane) t address) ∧
    (∀ stage, (dpRun c zero seed xs lane t).registers stage =
      CasperLean.DelayBramProgDp.registerSpec (dpConfig c) (initialSample zero)
        (dpInputSpec c seed xs lane) t stage) := by
  unfold dpRun
  rw [dp_input_matches]
  exact ⟨CasperLean.DelayBramProgDp.run_clock _ _ _ _,
    CasperLean.DelayBramProgDp.run_writeAddress _ _ _ _,
    CasperLean.DelayBramProgDp.run_readAddress _ _ _ _,
    CasperLean.DelayBramProgDp.run_memory _ _ _ _,
    CasperLean.DelayBramProgDp.run_registers _ _ _ _⟩

theorem lane_address_bounded (c : RuntimeConfig) (s : ControlState) (lane : Nat) :
    laneAddress c s lane < depth c := by
  have hd : 0 < depth c := Nat.pow_pos (by decide)
  unfold laneAddress quotient
  split <;> exact Nat.mod_lt _ hd

theorem selector_bounded (c : RuntimeConfig) (s : ControlState) :
    remainder c s < lanes c := Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- Both slices are taken from this edge's effective word, even on retuning. -/
theorem current_lane_address (c : RuntimeConfig) (s : ControlState) (j : Nat) :
    let word := if c.singlePort then s.adder else min s.delayReg (cap c)
    laneAddress c s j =
      if j = 0 then (word / lanes c) % depth c else
        ((word / lanes c) % depth c +
          if lanes c - 1 - j < word % lanes c then 1 else 0) % depth c := by
  by_cases h : j = 0
  · simp [laneAddress, h, quotient, effective]
  · simp [laneAddress, h, carryBit, show 0 < j by omega, quotient, remainder, effective]

theorem current_clipping (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t : Nat) :
    (controlRun c seed xs (t + 1)).adder =
      min (controlRun c seed xs t).delayReg (cap c) + offset c := by
  rw [controlRun]
  exact (control_load_priority _ _ _).2

theorem captured_history (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t : Nat) :
    (controlRun c seed xs t).delayReg =
      match lastLoad xs t with
      | none => seed.delayReg
      | some k => (xs k).delay := by
  rw [control_run_matches]
  rfl

/-- The reverse wiring is a bijection on the actual public lanes. -/
theorem reverseLane_involution (c : RuntimeConfig) (lane : Nat) (hl : lane < lanes c) :
    reverseLane c (reverseLane c lane) = lane := by
  unfold reverseLane
  omega

/-- After barrel fill, the exact RAM sample, selector time, and lane are exposed. -/
theorem data_after_barrel (c : RuntimeConfig) (zero : α)
    (seed : Seed α) (xs : Nat → Input α) (t lane : Nat) (ht : c.n ≤ t)
    (hl : lane < lanes c) :
    (outputAt c zero seed xs t).data lane =
      bankSpec c zero seed xs (t - c.n)
        (reverseLane c (Casper.Blocks.BarrelSwitcher.rotateIndex (lanes c)
          (Casper.Blocks.BarrelSwitcher.selectorField (barrelConfig c)
            (barrelInputSpec c zero seed xs (t - c.n)).sel) (reverseLane c lane))) := by
  rw [(public_refinement c zero seed xs t).2.2 lane hl]
  simp [contract, Casper.Blocks.BarrelSwitcher.spec,
    Casper.Blocks.BarrelSwitcher.specData, barrelConfig, ht, barrelInputSpec, lanes]

/-- Exact carry out of the low lane field and the corresponding lane
permutation. No assumption on the payload or previous commands. -/
def frameDelay (c : RuntimeConfig) (d j : Nat) : Nat :=
  d / lanes c + if lanes c ≤ j + d % lanes c then 1 else 0

def destination (c : RuntimeConfig) (d j : Nat) : Nat :=
  (j + d % lanes c) % lanes c

theorem frame_decomposition (c : RuntimeConfig) (d j : Nat) (hj : j < lanes c) :
    destination c d j < lanes c ∧
    lanes c * frameDelay c d j + destination c d j = j + d ∧
    reverseLane c (Casper.Blocks.BarrelSwitcher.rotateIndex (lanes c)
      (d % lanes c) (reverseLane c (destination c d j))) = j := by
  have hp : 0 < lanes c := by omega
  have hr := Nat.mod_lt d hp
  have he := Nat.mod_add_div d (lanes c)
  refine ⟨Nat.mod_lt _ hp, ?_⟩
  unfold destination frameDelay reverseLane Casper.Blocks.BarrelSwitcher.rotateIndex
  by_cases h : lanes c ≤ j + d % lanes c
  · rw [ite_eq_left h, Nat.mul_add, Nat.mul_one, Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (show j + d % lanes c - lanes c < lanes c by omega)]
    have hsum : lanes c - 1 - (j + d % lanes c - lanes c) + d % lanes c =
        lanes c - 1 - j + lanes c := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (show lanes c - 1 - j < lanes c by omega)]
    omega
  · rw [ite_eq_right h, Nat.add_zero, Nat.mod_eq_of_lt (show j + d % lanes c < lanes c by omega),
      Nat.mod_eq_of_lt (show lanes c - 1 - (j + d % lanes c) + d % lanes c < lanes c by omega)]
    omega

theorem dual_clipped_exact (c : RuntimeConfig) (hc : SourceLegal c) (dp : c.singlePort = false)
    (seed : ControlState) (xs : Nat → Input α) (t j : Nat) (hj : j < lanes c) :
    let d := min (registerSpec seed xs t) (cap c)
    addressSpec c seed xs t j = frameDelay c d j ∧
    frameDelay c d j + 1 < (dpConfig c).depth := by
  intro d
  have hd : d ≤ (depth c - 2) * lanes c := by
    have hmin : d ≤ cap c := Nat.min_le_right _ _
    simpa [cap, dp] using hmin
  have h := (frame_decomposition c d j hj).2.1
  have h2 : 2 ≤ depth c := by
    unfold depth
    have := Nat.one_lt_pow (Nat.ne_of_gt hc.2.2.1) (by decide : 1 < 2)
    omega
  have hb : frameDelay c d j + 1 < depth c := by
    apply Nat.lt_of_not_ge
    intro ge
    have hge : depth c - 1 ≤ frameDelay c d j := by omega
    have hm := Nat.mul_le_mul_left (lanes c) hge
    have hrhs : lanes c * (depth c - 1) = (depth c - 2) * lanes c + lanes c := by
      have hsplit : depth c - 1 = (depth c - 2) + 1 := by omega
      rw [hsplit, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega
  have hp : 0 < lanes c := by omega
  have hr := Nat.mod_lt d hp
  have hq : d / lanes c < depth c := by unfold frameDelay at hb; omega
  have hcarry : (0 < j ∧ lanes c - 1 - j < d % lanes c) ↔ lanes c ≤ j + d % lanes c := by omega
  refine ⟨?_, ?_⟩
  · simp only [addressSpec, quotientSpec, carrySpec, remainderSpec, effectiveSpec,
      dp, Bool.false_eq_true, ↓reduceIte, show min (registerSpec seed xs t) (cap c) = d from rfl,
      Nat.mod_eq_of_lt hq, hcarry, decide_eq_true_eq]
    split
    · rename_i hj0
      unfold frameDelay
      rw [ite_eq_right (by omega), Nat.add_zero]
    · exact Nat.mod_eq_of_lt (show frameDelay c d j < depth c by omega)
  · simpa [dpConfig, CasperLean.DelayBramProgDp.Config.depth, depth] using hb

theorem dual_address_exact (c : RuntimeConfig) (hc : SourceLegal c) (dp : c.singlePort = false)
    (seed : ControlState) (xs : Nat → Input α) (t d j : Nat) (hj : j < lanes c)
    (cmd : registerSpec seed xs t = d) (hd : d ≤ cap c) :
    addressSpec c seed xs t j = frameDelay c d j ∧
    frameDelay c d j + 1 < (dpConfig c).depth := by
  have hclip := dual_clipped_exact c hc dp seed xs t j hj
  have hmin : min (registerSpec seed xs t) (cap c) = d := by rw [cmd]; exact Nat.min_eq_left hd
  simpa only [hmin] using hclip

/-- All bank addresses are separated at startup and on every subsequent
clock for *arbitrary* runtime delay words (combinational clipping bounds
every dual-port request to `<= (2^ramBits - 2)*N` without doubling BRAM). -/
theorem dual_banks_collision_free (c : RuntimeConfig) (hc : SourceLegal c)
    (dp : c.singlePort = false) (zero : α) (seed : Seed α) (xs : Nat → Input α)
    (j t : Nat) (hj : j < lanes c) :
    let state := CasperLean.DelayBramProgDp.run (dpConfig c) (initialSample zero)
      (dpInputSpec c seed xs j) t
    state.wrAddr ≠ state.rdAddr := by
  apply CasperLean.DelayBramProgDp.addresses_distinct (dpConfig c) hc.2.2.1
  intro u
  obtain ⟨ha, hm⟩ := dual_clipped_exact c hc dp seed.control xs u j hj
  simp only [dpInputSpec, ha]
  exact hm

theorem enabled_history_sample {β : Type} (c : RuntimeConfig) (seed : Seed α)
    (xs : Nat → Input α) (initial history : Nat → β) (j u k t : Nat)
    (hs : CasperLean.DelayBramProgDp.sampleClock (dpConfig c) (dpInputSpec c seed xs j)
      u (k+1) = some t) :
    enabledHistory c xs initial history u k = history t := by
  induction u generalizing k with
  | zero => simp [CasperLean.DelayBramProgDp.sampleClock] at hs
  | succ u ih =>
    rw [CasperLean.DelayBramProgDp.sampleClock] at hs
    rw [enabledHistory]
    split at hs
    · rename_i h
      change (!c.async || (xs u).enable) = true at h
      rw [ite_eq_left h]
      cases k with
      | zero => simp [CasperLean.DelayBramProgDp.sampleClock] at hs; subst t; rfl
      | succ k => exact ih _ hs
    · rename_i h
      change ¬ (!c.async || (xs u).enable) = true at h
      rw [ite_eq_right h]
      exact ih k hs

/-- An enabled request for d serial samples preserves event identity through
RAM, selector pipeline, both lane reversals and every barrel stage. The
source frame precedes the request by exactly frameDelay accepted edges.
The serialized index equality includes the carry across frame boundaries. -/
theorem dual_coherent_delivery (c : RuntimeConfig) (hc : SourceLegal c)
    (dp : c.singlePort = false) (zero : α) (seed : Seed α) (xs : Nat → Input α)
    (event request bankTime d j : Nat) (hj : j < lanes c)
    (cmd : registerSpec seed.control xs request = d) (hd : d ≤ cap c)
    (accepted : (!c.async || (xs event).enable) = true)
    (service : CasperLean.DelayBramProgDp.sampleClock (dpConfig c)
      (dpInputSpec c seed xs j) bankTime (c.bramLatency + 1) = some request)
    (rank : let count := CasperLean.DelayBramProgDp.advanceCount (dpConfig c) (dpInputSpec c seed xs j)
            count request = count event + frameDelay c d j) :
    (outputAt c zero seed xs (bankTime + c.n)).data (destination c d j) =
      some (inputSample xs event j) ∧
    (let count := CasperLean.DelayBramProgDp.advanceCount (dpConfig c) (dpInputSpec c seed xs j)
     lanes c * count request + destination c d j = lanes c * count event + j + d) := by
  obtain ⟨hout, he, hrev⟩ := frame_decomposition c d j hj
  obtain ⟨ha, hm⟩ := dual_address_exact c hc dp seed.control xs request d j hj cmd hd
  have hmin : min d (cap c) = d := Nat.min_eq_left hd
  dsimp only at rank
  refine ⟨?_, ?_⟩
  · have hs := enabled_history_sample c seed xs seed.control.selectorPipe
      (remainderSpec c seed.control xs) j bankTime _ request service
    have hsel : Casper.Blocks.BarrelSwitcher.selectorField (barrelConfig c)
        (barrelInputSpec c zero seed xs bankTime).sel = d % lanes c := by
      simp only [barrelInputSpec, selectorLatency, dp, Bool.false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel, hs, remainderSpec, effectiveSpec, cmd, hmin]
      simp [Casper.Blocks.BarrelSwitcher.selectorField, Casper.Blocks.BarrelSwitcher.topField,
        barrelConfig, lanes]
    rw [data_after_barrel _ _ _ _ _ _ (by omega) hout, Nat.add_sub_cancel, hsel, hrev]
    have hc' : (dpInputSpec c seed xs j request).delay = frameDelay c d j := ha
    have hx := CasperLean.DelayBramProgDp.enabled_delay_delivery (dpConfig c)
      (initialSample zero) (dpInputSpec c seed xs j) event request bankTime accepted service
      (by rw [hc']; exact rank) (by rw [hc']; omega)
    rw [CasperLean.DelayBramProgDp.observe_eq_contract] at hx
    simp only [bankSpec, dp, Bool.false_eq_true, ↓reduceIte,
      CasperLean.DelayBramProgDp.publicContract, hx]
    rfl
  · dsimp only
    rw [rank, Nat.mul_add]
    omega

/-- Once a request has traversed the enabled bank pipeline, the barrel
marks exactly the advancing copies valid. A held copy cannot be emitted twice. -/
theorem dual_validity_after_service (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (j bankTime request : Nat) (mode : c.async = true)
    (service : CasperLean.DelayBramProgDp.sampleClock (dpConfig c)
      (dpInputSpec c seed xs j) bankTime (c.bramLatency + 1) = some request) :
    (outputAt c zero seed xs (bankTime + c.n)).valid = some (xs bankTime).enable := by
  have en := CasperLean.DelayBramProgDp.sampleClock_enabled _ _ _ _ _ service
  change (!c.async || (xs request).enable) = true at en
  have enabled : (xs request).enable = true := by simpa [mode] using en
  have h := enabled_history_sample c seed xs seed.control.enablePipe (fun t => (xs t).enable)
    j bankTime _ request service
  rw [(public_refinement c zero seed xs _).2.1]
  simp [contract, Casper.Blocks.BarrelSwitcher.spec, Casper.Blocks.BarrelSwitcher.specDvalid,
    Casper.Blocks.BarrelSwitcher.specLatched, Casper.Blocks.BarrelSwitcher.dvalidOf,
    barrelConfig, barrelInputSpec, syncLatency, h, mode, enabled]

/-- Physical-clock sync alignment. No enable or sync event resets any state. -/
theorem sync_after_fill (c : RuntimeConfig) (zero : α)
    (seed : Seed α) (xs : Nat → Input α) (t : Nat)
    (ht : syncLatency c + c.n ≤ t) :
    (outputAt c zero seed xs t).sync = (xs (t - (syncLatency c + c.n))).sync := by
  rw [(public_refinement c zero seed xs t).1]
  have hb : c.n ≤ t := by omega
  have hs : syncLatency c ≤ t - c.n := by omega
  have he : t - c.n - syncLatency c = t - (syncLatency c + c.n) := by omega
  simp [contract, Casper.Blocks.BarrelSwitcher.spec, Casper.Blocks.BarrelSwitcher.specSync,
    Casper.Blocks.BarrelSwitcher.specLatched, barrelConfig, hb, barrelInputSpec,
    delayed, hs, he]

theorem validity_after_fill (c : RuntimeConfig) (zero : α)
    (seed : Seed α) (xs : Nat → Input α) (t : Nat)
    (ht : syncLatency c + c.n ≤ t) (ha : Continuous c xs) :
    (outputAt c zero seed xs t).valid =
      if c.async then some (xs (t - (syncLatency c + c.n))).enable else none := by
  rw [(public_refinement c zero seed xs t).2.1]
  have hb : c.n ≤ t := by omega
  cases hm : c.async with
  | false => simp [contract, Casper.Blocks.BarrelSwitcher.spec, Casper.Blocks.BarrelSwitcher.specDvalid,
      Casper.Blocks.BarrelSwitcher.dvalidOf, barrelConfig, hm]
  | true =>
    have hp : ∀ u, (xs u).enable = true := fun u => by simpa [hm] using ha u
    have hi : syncLatency c - 1 < t - c.n := by unfold syncLatency at *; omega
    simp [contract, Casper.Blocks.BarrelSwitcher.spec, Casper.Blocks.BarrelSwitcher.specDvalid,
      Casper.Blocks.BarrelSwitcher.specLatched, Casper.Blocks.BarrelSwitcher.dvalidOf,
      barrelConfig, hb, barrelInputSpec, enabledHistory_continuous c xs ha, pipelineSpec, hm, hp, hi]

theorem sp_first_register_contract (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (lane t : Nat) :
    (spRun c zero seed xs lane t).first = if t = 0 then (seed.sp lane).first
      else Casper.DelayBramProg.adjusted (spConfig c) (spControlSpec c seed xs lane (t - 1)) := by
  unfold spRun
  rw [sp_control_matches]
  exact Casper.DelayBramProg.execute_first _ _ _ _ _ _

/-- Every operative register of the barrel child, not just its last output stage. -/
theorem barrel_state_contract (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t : Nat) :
    (∀ stage, 1 ≤ stage → (run c zero seed xs t).selDelay stage =
      if stage ≤ t then (barrelInputSpec c zero seed xs (t - stage)).sel
      else seed.barrel.selDelay (stage - t)) ∧
    (∀ stage, 1 ≤ stage → (run c zero seed xs t).syncDelay stage =
      if stage ≤ t then (barrelInputSpec c zero seed xs (t - stage)).sync
      else seed.barrel.syncDelay (stage - t)) ∧
    (∀ stage, 1 ≤ stage → (run c zero seed xs t).denDelay stage =
      if c.async then
        if stage ≤ t then (barrelInputSpec c zero seed xs (t - stage)).en
        else seed.barrel.denDelay (stage - t)
      else seed.barrel.denDelay stage) ∧
    (∀ stage lane, 1 ≤ stage → lane < lanes c →
      (run c zero seed xs t).mux stage lane = Casper.Blocks.BarrelSwitcher.stageValue
        (barrelConfig c) seed.barrel (barrelInputSpec c zero seed xs) stage t lane) := by
  unfold run
  rw [barrel_input_refinement]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Casper.Blocks.BarrelSwitcher.selDelay_history _ _ _ t
  · exact Casper.Blocks.BarrelSwitcher.syncDelay_history _ _ _ t
  · intro stage hs
    cases ha : c.async with
    | false =>
      rw [Casper.Blocks.BarrelSwitcher.denDelay_sync_mode _ (by exact ha)]
      simp
    | true =>
      rw [Casper.Blocks.BarrelSwitcher.denDelay_history _ (by exact ha) _ _ _ _ hs]
      simp
  · intro stage lane hs hl
    exact Casper.Blocks.BarrelSwitcher.mux_history (barrelConfig c) seed.barrel
      (barrelInputSpec c zero seed xs) t stage lane hs hl

/-- Progress under an explicit condition on the input address history. The
condition is a latest-writer/next-visit relation, never desired output behavior. -/
theorem bank_service_delivery (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (lane event readTime : Nat)
    (hs : BankService c seed xs lane event readTime) :
    bankSpec c zero seed xs (readTime + c.bramLatency) lane =
      some (inputSample xs event lane) := by
  cases hm : c.singlePort with
  | true =>
    simp only [BankService, hm, ↓reduceIte] at hs
    simp only [bankSpec, hm, ↓reduceIte, Casper.DelayBramProg.contractOutput]
    have ho := Casper.DelayBramProg.outputOrigin_at_read (spConfig c) (seed.sp lane)
      (spControlSpec c seed xs lane) readTime
    change Casper.DelayBramProg.outputOrigin (spConfig c) (seed.sp lane)
      (spControlSpec c seed xs lane) (readTime + c.bramLatency) = _ at ho
    rw [ho, hs]
    rfl
  | false =>
    simp only [BankService, hm, Bool.false_eq_true, ↓reduceIte] at hs
    have h := CasperLean.DelayBramProgDp.selected_payload_preserved (dpConfig c)
      (initialSample zero) (dpInputSpec c seed xs lane) readTime event hs.1 hs.2
    rw [CasperLean.DelayBramProgDp.dout_eq_publicContract] at h
    simpa only [bankSpec, hm, Bool.false_eq_true, ↓reduceIte, dpConfig, dpInputSpec] using h

/-- A public output's contributing lane, expressed entirely through input
history and the two literal lane reversals. -/
def selectedLane (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (bankTime outputLane : Nat) : Nat :=
  reverseLane c (Casper.Blocks.BarrelSwitcher.rotateIndex (lanes c)
    (Casper.Blocks.BarrelSwitcher.selectorField (barrelConfig c)
      (barrelInputSpec c zero seed xs bankTime).sel) (reverseLane c outputLane))

theorem public_service_delivery (c : RuntimeConfig) (zero : α)
    (seed : Seed α) (xs : Nat → Input α) (outputLane event readTime : Nat)
    (hl : outputLane < lanes c)
    (hs : BankService c seed xs
      (selectedLane c zero seed xs (readTime + c.bramLatency) outputLane) event readTime) :
    (outputAt c zero seed xs (readTime + c.bramLatency + c.n)).data outputLane =
      some (inputSample xs event
        (selectedLane c zero seed xs (readTime + c.bramLatency) outputLane)) := by
  rw [data_after_barrel c zero seed xs _ outputLane (by omega) hl]
  simp only [Nat.add_sub_cancel]
  exact bank_service_delivery c zero seed xs _ event readTime hs

/-- Causality of the parent registers: equal finite input prefixes give equal
states, without imposing any restriction on later inputs. -/
theorem control_prefix_consistent (c : RuntimeConfig) (seed : ControlState)
    (xs ys : Nat → Input α) (t : Nat)
    (h : ∀ k, k < t → xs k = ys k) : controlRun c seed xs t = controlRun c seed ys t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [controlRun]
    rw [ih (fun k hk => h k (by omega)), h t (by omega)]

theorem sp_execute_prefix (p : Casper.DelayBramProg.Config) (zero : β)
    (seed : Casper.DelayBramProg.Seed) (cx cy : Nat → Casper.DelayBramProg.Control)
    (dx dy : Nat → β) (t : Nat)
    (hc : ∀ k, k < t → cx k = cy k) (hd : ∀ k, k < t → dx k = dy k) :
    Casper.DelayBramProg.execute p zero seed cx dx t =
      Casper.DelayBramProg.execute p zero seed cy dy t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Casper.DelayBramProg.execute]
    rw [ih (fun k hk => hc k (by omega)) (fun k hk => hd k (by omega)),
      hc t (by omega), hd t (by omega)]

theorem bank_prefix_consistent (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs ys : Nat → Input α) (t lane : Nat)
    (h : ∀ k, k < t → xs k = ys k) :
    bankOutput c zero seed xs t lane = bankOutput c zero seed ys t lane := by
  have controlEq : ∀ k, k < t → controlRun c seed.control xs k = controlRun c seed.control ys k := by
    intro k hk
    exact control_prefix_consistent c seed.control xs ys k (fun j hj => h j (by omega))
  unfold bankOutput
  split
  · unfold spRun
    rw [sp_execute_prefix (spConfig c) (initialSample zero) (seed.sp lane)
      (spControl c seed xs lane) (spControl c seed ys lane)
      (fun k => inputSample xs k lane) (fun k => inputSample ys k lane) t]
    · intro k hk
      simp only [spControl, controlEq k hk]
    · intro k hk
      simp only [inputSample, h k hk]
  · unfold dpRun
    rw [CasperLean.DelayBramProgDp.run_prefix_consistent (dpConfig c) (initialSample zero)
      (dpInput c seed xs lane) (dpInput c seed ys lane) t]
    intro k hk
    simp only [dpInput, inputSample, h k hk, controlEq k hk]

theorem barrel_input_prefix (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs ys : Nat → Input α) (t : Nat)
    (h : ∀ k, k ≤ t → xs k = ys k) :
    barrelInput c zero seed xs t = barrelInput c zero seed ys t := by
  have hc := control_prefix_consistent c seed.control xs ys t (fun k hk => h k (by omega))
  have hb : ∀ lane, bankOutput c zero seed xs t lane = bankOutput c zero seed ys t lane := by
    intro lane
    exact bank_prefix_consistent c zero seed xs ys t lane (fun k hk => h k (by omega))
  simp only [barrelInput, hc, h t (Nat.le_refl _), hb]

theorem barrel_run_prefix (c : Casper.Blocks.BarrelSwitcher.Config)
    (seed : Casper.Blocks.BarrelSwitcher.State β)
    (xs ys : Nat → Casper.Blocks.BarrelSwitcher.Input β) (t : Nat)
    (h : ∀ k, k < t → xs k = ys k) :
    Casper.Blocks.BarrelSwitcher.run c seed xs t = Casper.Blocks.BarrelSwitcher.run c seed ys t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Casper.Blocks.BarrelSwitcher.run]
    rw [ih (fun k hk => h k (by omega)), h t (by omega)]

/-- Arbitrary finite-prefix semantics is consistent under all extensions. -/
theorem output_prefix_consistent (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs ys : Nat → Input α) (t : Nat)
    (h : ∀ k, k ≤ t → xs k = ys k) :
    outputAt c zero seed xs t = outputAt c zero seed ys t := by
  unfold outputAt
  split
  · rw [barrel_input_prefix c zero seed xs ys t h,
      funext (fun j => bank_prefix_consistent c zero seed xs ys t j (fun k hk => h k (by omega)))]
  unfold run
  rw [barrel_run_prefix (barrelConfig c) seed.barrel
    (barrelInput c zero seed xs) (barrelInput c zero seed ys) t]
  intro k hk
  exact barrel_input_prefix c zero seed xs ys k (fun j hj => h j (by omega))

end Casper.DelayWidebandProg

namespace Casper.DelayWidebandProg
namespace Simulink
open Casper.Simulink

variable (c : RuntimeConfig) (ty : Casper.HW.Ty)

def outputs : Ports := join (bus (Fin (lanes c)) ty) (bus (Fin c.async.toNat) flagTy)

def inputs : Ports :=
  join (single (unsignedTy (c.n + c.ramBits))) (join (single flagTy) (outputs c ty))

def encode (x : Stream (inputs c ty)) (t : Nat) : Input (BitVec ty.w) :=
  { delay := ((x t).data (.inl ())).toNat
    load := ((x t).data (.inr (.inl ()))).getLsbD 0
    sync := (x t).sync
    enable := if h : 0 < c.async.toNat then
      ((x t).data (.inr (.inr (.inr ⟨0, h⟩)))).getLsbD 0 else true
    data := fun i => if h : i < lanes c then (x t).data (.inr (.inr (.inl ⟨i, h⟩))) else 0 }

def decode (y : Output (BitVec ty.w)) : PortFrame (outputs c ty) :=
  ⟨Casper.Simulink.sumCase (fun i => ((y.data i.val).map Sample.value).getD 0)
    (fun _ => BitVec.ofBool (y.valid.getD false)), y.sync⟩

variable (seed : Seed (BitVec ty.w))

def block : SimulinkBlock (inputs c ty) (outputs c ty) :=
  ⟨fun x t => decode c ty (outputAt c 0 seed (encode c ty x) t)⟩

theorem spec (hc : SourceLegal c) : Spec (block c ty seed) (fun x t =>
    decode c ty (contract c 0 seed (encode c ty x) t)) := by
  intro x
  funext t
  obtain ⟨_, _, hs, hv, hd⟩ := full_contract c hc 0 seed (encode c ty x) t
  simp only [block, decode, hs, hv]
  congr 1
  funext i
  cases i with
  | inl i => exact congrArg (fun y => (y.map Sample.value).getD 0) (hd i.val i.isLt)
  | inr i => rfl

/-- Retuning affects payload origins. Sync still traverses two fixed pipelines. -/
theorem sync (hc : SourceLegal c) (hs : ∀ i, seed.control.syncPipe i = false)
    (hb : ∀ i, seed.barrel.syncDelay i = false) :
    SyncContract (block c ty seed) (syncLatency c + c.n) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c ty seed hc x, ← Casper.Simulink.shift_add]
  funext t
  simp only [pulses, PortFrame.sync, outputs, join, bus, Bool.true_and, decode, contract,
    Casper.Blocks.BarrelSwitcher.spec, Casper.Blocks.BarrelSwitcher.specSync,
    Casper.Blocks.BarrelSwitcher.specLatched, barrelConfig, barrelInputSpec,
    delayed, hs, hb, Casper.Simulink.shift, encode]

end Simulink
end Casper.DelayWidebandProg
