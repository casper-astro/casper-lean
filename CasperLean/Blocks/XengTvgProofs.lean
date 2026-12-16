import CasperLean.Core.Ports
import CasperLean.Blocks.XengTvgSpec
import CasperLean.Blocks.XengTvgWitnesses

namespace Casper.Blocks.XengTvg

theorem delay_refines_past (n : Nat) (initial : α) (signal : Stream α) (t : Nat) :
    delay n initial signal t = Specification.past n initial signal t := by
  induction n generalizing t with
  | zero => simp [delay, Specification.past]
  | succ n ih =>
    cases t with
    | zero => simp [delay, Specification.past]
    | succ t => simpa [delay, Specification.past] using ih t

theorem delay_eq_past (n : Nat) (initial : α) (signal : Stream α) :
    delay n initial signal = Specification.past n initial signal := by
  funext t
  exact delay_refines_past n initial signal t

theorem delay_add (a b : Nat) (initial : α) (signal : Stream α) (t : Nat) :
    delay a initial (delay b initial signal) t = delay (a + b) initial signal t := by
  induction a generalizing t with
  | zero => simp [delay]
  | succ a ih =>
    cases t with
    | zero => simp [delay, Nat.succ_add]
    | succ t => simpa [delay, Nat.succ_add] using ih t

theorem delay_at_add (n : Nat) (initial : α) (signal : Stream α) (t : Nat) :
    delay n initial signal (t + n) = signal t := by
  rw [delay_refines_past]
  simp [Specification.past]

theorem three_delays (initial : α) (signal : Stream α) (t : Nat) :
    delay 1 initial (delay 1 initial (delay 1 initial signal)) t =
      Specification.past 3 initial signal t := by
  rw [delay_add, delay_add, delay_refines_past]

/-- Closed modular state after an unbounded count of enabled events. -/
theorem counter_refines_epochs (width initial delta : Nat)
    (reset enable : Stream Bool) (t : Nat) :
    counter width initial delta reset enable t =
      (initial + delta * Specification.epochs reset enable t) % 2 ^ width := by
  induction t with
  | zero => simp [counter, Specification.epochs]
  | succ t ih =>
    cases hr : reset t <;> cases he : enable t <;>
      simp [counter, Specification.epochs, hr, he, ih,
        Nat.mul_add, Nat.mod_add_mod, Nat.add_assoc]

theorem always_enabled_epochs (t : Nat) :
    Specification.epochs (fun _ => false) (fun _ => true) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Specification.epochs, ih]

theorem edgeBoth_refines_xor (signal : Stream Bool) (t : Nat) :
    edgeBoth signal t = (signal t ^^ Specification.past 1 false signal t) := by
  cases hc : signal t <;>
    cases hp : Specification.past 1 false signal t <;>
      simp [edgeBoth, delay_refines_past, hc, hp]

theorem useTvg_refinement (input : Stream (Input f)) (t : Nat) :
    useTvg input t = Specification.useGenerator input t := by
  unfold useTvg
  rw [delay_add, delay_refines_past]
  rfl

theorem syncCounter_refinement (c : Config) (t : Nat) :
    syncCounter c t = Specification.syncValue c t := by
  simp [syncCounter, counter_refines_epochs, always_enabled_epochs,
    syncStart, Specification.syncValue, Nat.mod_add_mod]

theorem generatedSync_refinement (c : Config) (t : Nat) :
    generatedSync c t = Specification.syncPulse c t := by
  unfold generatedSync
  rw [edgeBoth_refines_xor]
  have hb : (fun k => bitAt (syncCounter c k) c.syncPeriod) = Specification.syncBit c := by
    funext k
    simp only [bitAt, syncCounter_refinement, Specification.syncBit]
  rw [hb]
  rw [show bitAt (syncCounter c t) c.syncPeriod = Specification.syncBit c t from
    congrFun hb t]
  rfl

theorem selectedSync_refinement (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    selectedSync c input t = Specification.syncSelected c input t := by
  simp only [selectedSync, Specification.syncSelected, useTvg_refinement,
    generatedSync_refinement]

theorem selectedValid_refinement (input : Stream (Input f)) (t : Nat) :
    selectedValid input t = Specification.validSelected input t := by
  simp only [selectedValid, Specification.validSelected, useTvg_refinement]

theorem integration_epoch (c : Config)
    (input : Stream (Input c.dataFormat)) (t : Nat) :
    integrationCounter c input t = Specification.integrationValue c input t ∧
    bitAt (integrationCounter c input t) c.xIntBits =
      decide (Specification.elapsed c input t / 2 ^ c.xIntBits % 2 = 1) := by
  unfold integrationCounter
  rw [counter_refines_epochs, funext (selectedSync_refinement c input)]
  simp [Specification.integrationValue, Specification.elapsed, bitAt,
    Nat.pow_succ, Nat.mod_mul_right_div_self]
  rfl

theorem antennaEdge_refinement (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    antennaEdge c input t = Specification.antennaPulse c input t := by
  unfold antennaEdge
  rw [edgeBoth_refines_xor]
  have hb : (fun k => bitAt (integrationCounter c input k) c.xIntBits) =
      Specification.integrationBit c input := by
    funext k
    simp only [bitAt, (integration_epoch c input _).1, Specification.integrationBit]
  rw [hb]
  rw [show bitAt (integrationCounter c input t) c.xIntBits =
    Specification.integrationBit c input t from congrFun hb t]
  rfl

theorem upCounter_refinement (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    upCounter c input t = Specification.upValue c input t := by
  unfold upCounter
  rw [counter_refines_epochs, funext (selectedSync_refinement c input),
    delay_eq_past, funext (antennaEdge_refinement c input)]
  simp [Specification.upValue, Specification.phase]

theorem register_phase (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    rowCounter c input t = Specification.rowValue c input t ∧
    rowCounter c input t < 8 := by
  refine ⟨?_, row_bounded c input t⟩
  unfold rowCounter
  rw [counter_refines_epochs, funext (selectedSync_refinement c input),
    delay_eq_past, funext (antennaEdge_refinement c input)]
  simp [Specification.rowValue, Specification.phase]

theorem downCounter_refinement (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    downCounter c input t = Specification.downValue c input t := by
  unfold downCounter
  rw [counter_refines_epochs, funext (selectedSync_refinement c input),
    delay_eq_past, funext (antennaEdge_refinement c input)]
  simp [Specification.downValue, Specification.phase]

/-- The actual antenna codes depend only on event count, including after wrap. -/
theorem pattern_cycles (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    upCounter c input t = Specification.phase c input t % 16 ∧
    downCounter c input t = 15 - Specification.phase c input t % 16 ∧
    rowCounter c input t = Specification.phase c input t % 8 := by
  rw [downCounter_refinement, upCounter_refinement, (register_phase c input t).1]
  simp only [Specification.downValue, Specification.upValue, Specification.rowValue]
  exact ⟨trivial, by omega, trivial⟩

theorem packRamp_positional (up down : Nat) :
    packRamp up down = 4112 * up + 257 * down := by
  unfold packRamp
  omega

theorem constantCode_positional (nibble : Fin 16) :
    constantCode nibble = 4096 * nibble.val + 2638 := by
  unfold constantCode
  omega

theorem inputPacket_refinement (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    inputPacket c input t = Specification.passPacket c input t := rfl

theorem rampPacket_refinement (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    rampPacket c input t = Specification.ramp c input t := by
  simp only [rampPacket, upCounter_refinement, downCounter_refinement,
    packRamp_positional, Specification.ramp]
  rfl

theorem constantPacket_refinement (c : Config) :
    constantPacket c = Specification.fixed c := by
  simp only [constantPacket, constantCode_positional, Specification.fixed]
  rfl

theorem tablePacket_refinement (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    tablePacket c input t = Specification.tablePacketAt c input t := by
  simp [tablePacket, tableCode, (register_phase c input _).1, Specification.rowValue,
    Specification.tablePacketAt, promoteCode, Specification.codeNumerator, outputBinPt]

theorem muxData_refines_choice (selector : Nat) (a b c d : Packet) :
    muxData selector a b c d = Specification.choice selector a b c d := by
  cases selector with
  | zero => rfl
  | succ selector =>
    cases selector with
    | zero => rfl
    | succ selector =>
      cases selector with
      | zero => rfl
      | succ selector =>
        cases selector with
        | zero => rfl
        | succ selector => simp [muxData, Specification.choice]

theorem dataMux_at_two (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    dataMux c input (t + 2) = muxData (input t).selector
      (delay 1 startup (inputPacket c input) t)
      (rampPacket c input t) (constantPacket c) (tablePacket c input t) := rfl

theorem dataMux_refinement (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    dataMux c input t = Specification.data c input t := by
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ t =>
      change dataMux c input (t + 2) = Specification.data c input (t + 2)
      rw [dataMux_at_two]
      simp only [Specification.data, muxData_refines_choice,
        rampPacket_refinement, constantPacket_refinement, tablePacket_refinement]
      rw [delay_refines_past]
      rfl

/-- Full public refinement, for every configuration, arbitrary history, and clock.
No child-correctness premise or implementation/specification equality is assumed. -/
theorem full_contract (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    runCircuit c input t = Specification.output c input t := by
  simp only [runCircuit, Specification.output, three_delays, dataMux_refinement]
  rw [funext (selectedSync_refinement c input), funext (selectedValid_refinement input)]

/-- Refinement of the counter/control state summary, including initialization. -/
theorem state_refinement (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    stateAt c input t = Specification.state c input t := by
  simp only [stateAt, Specification.state, syncCounter_refinement,
    (integration_epoch c input _).1, upCounter_refinement, (register_phase c input _).1,
    downCounter_refinement, delay_refines_past, useTvg_refinement, full_contract,
    bitAt]
  rfl

/-- The retained antenna mask parameter has no effect on the source circuit. -/
theorem antBits_irrelevant (c : Config) (ant : Int)
    (input : Stream (Input c.dataFormat)) (t : Nat) :
    stateAt { c with antBits := ant } input t = stateAt c input t ∧
    runCircuit { c with antBits := ant } input t = runCircuit c input t := ⟨rfl, rfl⟩

/-- The resolved-domain partition is exhaustive and records error priority. -/
theorem configurations_exhaustive (r : RawConfig) :
    (r.xIntBits < 0 ∧ resolve r = .error .negativeIntegrationBit) ∨
    (0 ≤ r.xIntBits ∧ r.syncPeriod < 0 ∧ resolve r = .error .negativeSyncBit) ∨
    (0 ≤ r.xIntBits ∧ 0 ≤ r.syncPeriod ∧ r.dataWidth ≤ 0 ∧
      resolve r = .error .nonpositiveDataWidth) ∨
    (0 ≤ r.xIntBits ∧ 0 ≤ r.syncPeriod ∧ 0 < r.dataWidth ∧
      r.arithmetic = .floating ∧ resolve r = .error .mixedFloatingPoint) ∨
    (0 ≤ r.xIntBits ∧ 0 ≤ r.syncPeriod ∧ 0 < r.dataWidth ∧
      r.arithmetic = .fixed ∧ ∃ c, resolve r = .ok c) := by
  by_cases hx : r.xIntBits < 0
  · exact Or.inl ⟨hx, by simp [resolve, hx]⟩
  right
  have hx0 : 0 ≤ r.xIntBits := by omega
  by_cases hs : r.syncPeriod < 0
  · exact Or.inl ⟨hx0, hs, by simp [resolve, hx, hs]⟩
  right
  have hs0 : 0 ≤ r.syncPeriod := by omega
  by_cases hw : r.dataWidth ≤ 0
  · exact Or.inl ⟨hx0, hs0, hw, by simp [resolve, hx, hs, hw]⟩
  right
  have hw0 : 0 < r.dataWidth := by omega
  cases ha : r.arithmetic with
  | fixed =>
    right
    refine ⟨hx0, hs0, hw0, rfl, ?_⟩
    exact ⟨⟨r.antBits, r.xIntBits.toNat, r.syncPeriod.toNat,
      ⟨r.dataWidth.toNat, r.dataBinPt, r.signed⟩, r.constantNibble⟩,
      by simp [resolve, hx, hs, hw, ha]⟩
  | floating =>
    exact Or.inl ⟨hx0, hs0, hw0, rfl, by simp [resolve, hx, hs, hw, ha]⟩

theorem data_two_cycle_selection (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    (runCircuit c input (t + 2)).data =
      Specification.choice (input t).selector
        (Specification.past 1 startup (Specification.passPacket c input) t)
        (Specification.ramp c input t) (Specification.fixed c)
        (Specification.tablePacketAt c input t) := by
  rw [full_contract]
  rfl

theorem sideband_three_cycle_latency (c : Config)
    (input : Stream (Input c.dataFormat)) (t : Nat) :
    (runCircuit c input (t + 3)).sync = selectedSync c input t ∧
      (runCircuit c input (t + 3)).valid = selectedValid input t := ⟨rfl, rfl⟩

theorem bypass_event_identity (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (mode : (input (t + 1)).selector = 0) :
    (runCircuit c input (t + 3)).data =
      some ⟨promoteInput c.dataFormat (input t).data, .input t⟩ := by
  change dataMux c input ((t + 1) + 2) = _
  rw [dataMux_at_two, mode]
  rfl

theorem ramp_event_identity (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (mode : (input t).selector = 1) :
    (runCircuit c input (t + 2)).data =
      some ⟨promoteCode c.dataFormat
        (packRamp (upCounter c input t) (downCounter c input t)), .ramp t⟩ := by
  change dataMux c input (t + 2) = _
  rw [dataMux_at_two, mode]
  rfl

theorem fixed_event_identity (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (mode : (input t).selector = 2) :
    (runCircuit c input (t + 2)).data =
      some ⟨promoteCode c.dataFormat (constantCode c.constantNibble), .constant⟩ := by
  change dataMux c input (t + 2) = _
  rw [dataMux_at_two, mode]
  rfl

theorem table_event_identity (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (mode : (input t).selector = 3) :
    (runCircuit c input (t + 2)).data =
      some ⟨promoteCode c.dataFormat (tableCode (input t).registers (rowCounter c input t)),
        .table t (rowCounter c input t)⟩ := by
  change dataMux c input (t + 2) = _
  rw [dataMux_at_two, mode]
  rfl

/-- Distinct input event identities remain distinct even for equal payloads. -/
theorem bypass_origin_order (c : Config) (input : Stream (Input c.dataFormat))
    (a b : Nat) (order : a < b)
    (ha : (input (a + 1)).selector = 0) (hb : (input (b + 1)).selector = 0) :
    Option.map Packet.origin (runCircuit c input (a + 3)).data = some (.input a) ∧
    Option.map Packet.origin (runCircuit c input (b + 3)).data = some (.input b) ∧
    a + 3 < b + 3 ∧ Origin.input a ≠ Origin.input b := by
  rw [bypass_event_identity c input a ha, bypass_event_identity c input b hb]
  simp only [Option.map_some]
  constructor
  · exact True.intro
  constructor
  · exact True.intro
  constructor
  · omega
  · intro h
    cases h
    omega

theorem bypass_contract (c : Config) (input : Stream (Input c.dataFormat))
    (mode : ∀ k, (input k).selector = 0) (t : Nat) :
    runCircuit c input (t + 3) =
      ⟨(input t).sync,
        some ⟨promoteInput c.dataFormat (input t).data, .input t⟩,
        (input t).valid⟩ := by
  have hu : ∀ k, useTvg input k = false := by
    intro k
    rw [useTvg_refinement]
    simp [Specification.useGenerator, Specification.past, mode]
  have hd := bypass_event_identity c input t (mode (t + 1))
  have hs := (sideband_three_cycle_latency c input t).1
  have hv := (sideband_three_cycle_latency c input t).2
  simp [selectedSync, selectedValid, hu] at hs hv
  cases ho : runCircuit c input (t + 3) <;> simp_all

/-- No service assumption is needed for presence: every legal selector produces data. -/
theorem legal_selector_output_present (c : Config) (input : Stream (Input c.dataFormat))
    (legal : ∀ k, (input k).selector < 4) (t : Nat) :
    ∃ packet, (runCircuit c input t).data = some packet := by
  rw [full_contract]
  simp only [Specification.output]
  cases t with
  | zero => exact ⟨⟨0, .startup⟩, rfl⟩
  | succ t =>
    cases t with
    | zero => exact ⟨⟨0, .startup⟩, rfl⟩
    | succ t =>
      have hm := legal t
      have modes : (input t).selector = 0 ∨ (input t).selector = 1 ∨
          (input t).selector = 2 ∨ (input t).selector = 3 := by omega
      rcases modes with h | h | h | h <;>
        simp [Specification.data, Specification.choice, h]

theorem generator_valid_after_five (c : Config)
    (input : Stream (Input c.dataFormat)) (t : Nat) (mode : (input t).selector ≠ 0) :
    (runCircuit c input (t + 5)).valid = true := by
  rw [full_contract]
  simp [Specification.output, Specification.validSelected,
    Specification.useGenerator, Specification.past, mode]

theorem delay_preserves_predicate (property : α → Prop) (n : Nat) (initial : α)
    (signal : Stream α) (t : Nat) (initial_ok : property initial)
    (signal_ok : ∀ k, property (signal k)) : property (delay n initial signal t) := by
  rw [delay_refines_past]
  unfold Specification.past
  split
  · exact signal_ok _
  · exact initial_ok

theorem muxData_preserves_predicate (property : Packet → Prop) (selector : Nat)
    (a b c d : Packet) (ha : property a) (hb : property b)
    (hc : property c) (hd : property d) (packet : Packet)
    (present : muxData selector a b c d = some packet) : property packet := by
  rw [muxData_refines_choice] at present
  unfold Specification.choice at present
  split at present
  · exact (Option.some.inj present) ▸ ha
  · split at present
    · exact (Option.some.inj present) ▸ hb
    · split at present
      · exact (Option.some.inj present) ▸ hc
      · split at present
        · exact (Option.some.inj present) ▸ hd
        · cases present

/-- All present public payloads fit the inherited full-precision output format.
This includes both startup samples and arbitrary runtime switching. -/
theorem output_representable (c : Config) (input : Stream (Input c.dataFormat))
    (width : 0 < c.dataFormat.width) (t : Nat) (packet : Packet)
    (present : (runCircuit c input t).data = some packet) :
    FitsFormat (outputFormat c.dataFormat) packet.numerator := by
  have hstartup : FitsFormat (outputFormat c.dataFormat) startup.numerator := by
    simpa [startup, promoteCode] using
      (promoteCode_representable c.dataFormat 0 (by decide))
  have hpass : ∀ k, FitsFormat (outputFormat c.dataFormat) (inputPacket c input k).numerator := by
    intro k
    exact promoteInput_representable c.dataFormat (input k).data width
  have hramp : ∀ k, FitsFormat (outputFormat c.dataFormat) (rampPacket c input k).numerator := by
    intro k
    exact promoteCode_representable c.dataFormat _ (rampCode_bounded c input k)
  have hfixed : FitsFormat (outputFormat c.dataFormat) (constantPacket c).numerator :=
    promoteCode_representable c.dataFormat _ (constantCode_lt_65536 c.constantNibble)
  have htable : ∀ k, FitsFormat (outputFormat c.dataFormat) (tablePacket c input k).numerator := by
    intro k
    exact promoteCode_representable c.dataFormat _
      (tableCode_lt_65536 (input k).registers (rowCounter c input k))
  change dataMux c input t = some packet at present
  cases t with
  | zero =>
    have hp : startup = packet := Option.some.inj present
    exact hp ▸ hstartup
  | succ t =>
    cases t with
    | zero =>
      have hp : startup = packet := Option.some.inj present
      exact hp ▸ hstartup
    | succ t =>
      change dataMux c input (t + 2) = some packet at present
      rw [dataMux_at_two] at present
      exact muxData_preserves_predicate
        (fun p => FitsFormat (outputFormat c.dataFormat) p.numerator)
        _ _ _ _ _
        (delay_preserves_predicate
          (fun p => FitsFormat (outputFormat c.dataFormat) p.numerator)
          1 startup (inputPacket c input) t hstartup hpass)
        (hramp t) hfixed (htable t) packet present

/-- Two histories agree on every sample through the stated clock. -/
def AgreeThrough (a b : Stream α) (t : Nat) : Prop :=
  ∀ k, k ≤ t → a k = b k

theorem agreeThrough_mono {a b : Stream α} {t k : Nat}
    (agree : AgreeThrough a b t) (bound : k ≤ t) : AgreeThrough a b k := by
  intro j hj
  exact agree j (Nat.le_trans hj bound)

theorem delay_congr_through (n : Nat) (initial : α) (a b : Stream α) (t : Nat)
    (agree : AgreeThrough a b t) : delay n initial a t = delay n initial b t := by
  rw [delay_refines_past, delay_refines_past]
  unfold Specification.past
  by_cases bound : n ≤ t
  · simp only [ite_eq_left bound]
    exact agree (t - n) (Nat.sub_le _ _)
  · simp [bound]

theorem counter_congr_through (width initial delta : Nat)
    (ra rb ea eb : Stream Bool) (t : Nat) :
    AgreeThrough ra rb t → AgreeThrough ea eb t →
    counter width initial delta ra ea t = counter width initial delta rb eb t := by
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro hr he
    have hr0 := agreeThrough_mono hr (Nat.le_succ t)
    have he0 := agreeThrough_mono he (Nat.le_succ t)
    simp only [counter]
    rw [hr t (Nat.le_succ t), he t (Nat.le_succ t), ih hr0 he0]

theorem edgeBoth_congr_through (a b : Stream Bool) (t : Nat)
    (agree : AgreeThrough a b t) : edgeBoth a t = edgeBoth b t := by
  simp only [edgeBoth]
  rw [agree t (Nat.le_refl t), delay_congr_through 1 false a b t agree]

theorem useTvg_congr_through (a b : Stream (Input f)) (t : Nat)
    (agree : AgreeThrough a b t) : useTvg a t = useTvg b t := by
  unfold useTvg
  apply delay_congr_through
  intro k hk
  apply delay_congr_through
  intro j hj
  dsimp only
  rw [agree j (Nat.le_trans hj hk)]

theorem selectedSync_congr_through (c : Config)
    (a b : Stream (Input c.dataFormat)) (t : Nat) (agree : AgreeThrough a b t) :
    selectedSync c a t = selectedSync c b t := by
  simp only [selectedSync]
  rw [useTvg_congr_through a b t agree, agree t (Nat.le_refl t)]

theorem selectedValid_congr_through (a b : Stream (Input f)) (t : Nat)
    (agree : AgreeThrough a b t) : selectedValid a t = selectedValid b t := by
  simp only [selectedValid]
  rw [useTvg_congr_through a b t agree, agree t (Nat.le_refl t)]

theorem integrationCounter_congr_through (c : Config)
    (a b : Stream (Input c.dataFormat)) (t : Nat) (agree : AgreeThrough a b t) :
    integrationCounter c a t = integrationCounter c b t := by
  unfold integrationCounter
  apply counter_congr_through
  · intro k hk
    exact selectedSync_congr_through c a b k (agreeThrough_mono agree hk)
  · intro _ _
    rfl

theorem antennaEdge_congr_through (c : Config)
    (a b : Stream (Input c.dataFormat)) (t : Nat) (agree : AgreeThrough a b t) :
    antennaEdge c a t = antennaEdge c b t := by
  unfold antennaEdge
  apply edgeBoth_congr_through
  intro k hk
  dsimp only
  rw [integrationCounter_congr_through c a b k (agreeThrough_mono agree hk)]

theorem phaseCounter_congr_through (c : Config)
    (a b : Stream (Input c.dataFormat)) (t : Nat) (agree : AgreeThrough a b t)
    (width initial delta : Nat) :
    counter width initial delta (delay 1 false (selectedSync c a)) (antennaEdge c a) t =
      counter width initial delta (delay 1 false (selectedSync c b)) (antennaEdge c b) t := by
  apply counter_congr_through
  · intro k hk
    apply delay_congr_through
    intro j hj
    exact selectedSync_congr_through c a b j
      (agreeThrough_mono agree (Nat.le_trans hj hk))
  · intro k hk
    exact antennaEdge_congr_through c a b k (agreeThrough_mono agree hk)

theorem upCounter_congr_through (c : Config)
    (a b : Stream (Input c.dataFormat)) (t : Nat) (agree : AgreeThrough a b t) :
    upCounter c a t = upCounter c b t :=
  phaseCounter_congr_through c a b t agree 4 0 1

theorem rowCounter_congr_through (c : Config)
    (a b : Stream (Input c.dataFormat)) (t : Nat) (agree : AgreeThrough a b t) :
    rowCounter c a t = rowCounter c b t :=
  phaseCounter_congr_through c a b t agree 3 0 1

theorem downCounter_congr_through (c : Config)
    (a b : Stream (Input c.dataFormat)) (t : Nat) (agree : AgreeThrough a b t) :
    downCounter c a t = downCounter c b t :=
  phaseCounter_congr_through c a b t agree 4 15 15

theorem dataMux_congr_through (c : Config)
    (a b : Stream (Input c.dataFormat)) (t : Nat) (agree : AgreeThrough a b t) :
    dataMux c a t = dataMux c b t := by
  unfold dataMux
  apply delay_congr_through
  intro k hk
  have hsel : delay 1 0 (fun j => (a j).selector) k =
      delay 1 0 (fun j => (b j).selector) k := by
    apply delay_congr_through
    intro j hj
    dsimp only
    rw [agree j (Nat.le_trans hj hk)]
  have hpass : delay 2 startup (inputPacket c a) k =
      delay 2 startup (inputPacket c b) k := by
    apply delay_congr_through
    intro j hj
    simp only [inputPacket]
    rw [agree j (Nat.le_trans hj hk)]
  have hramp : delay 1 startup (rampPacket c a) k =
      delay 1 startup (rampPacket c b) k := by
    apply delay_congr_through
    intro j hj
    have hab := agreeThrough_mono agree (Nat.le_trans hj hk)
    simp only [rampPacket]
    rw [upCounter_congr_through c a b j hab, downCounter_congr_through c a b j hab]
  have htable : delay 1 startup (tablePacket c a) k =
      delay 1 startup (tablePacket c b) k := by
    apply delay_congr_through
    intro j hj
    have hab := agreeThrough_mono agree (Nat.le_trans hj hk)
    simp only [tablePacket]
    rw [rowCounter_congr_through c a b j hab, agree j (Nat.le_trans hj hk)]
  dsimp only
  rw [hsel, hpass, hramp, htable]

/-- An arbitrary finite prefix has one result independent of its future extension. -/
theorem runCircuit_prefix_consistent (c : Config)
    (a b : Stream (Input c.dataFormat)) (t : Nat) (agree : AgreeThrough a b t) :
    runCircuit c a t = runCircuit c b t := by
  have hs : AgreeThrough (selectedSync c a) (selectedSync c b) t := by
    intro k hk
    exact selectedSync_congr_through c a b k (agreeThrough_mono agree hk)
  have hv : AgreeThrough (selectedValid a) (selectedValid b) t := by
    intro k hk
    exact selectedValid_congr_through a b k (agreeThrough_mono agree hk)
  simp only [runCircuit, delay_add]
  rw [delay_congr_through 3 false (selectedSync c a) (selectedSync c b) t hs,
    dataMux_congr_through c a b t agree,
    delay_congr_through 3 false (selectedValid a) (selectedValid b) t hv]

theorem every_finite_prefix_consistent (c : Config)
    (a b : Stream (Input c.dataFormat)) (last : Nat) (agree : AgreeThrough a b last) :
    ∀ k, k ≤ last → runCircuit c a k = runCircuit c b k := by
  intro k hk
  exact runCircuit_prefix_consistent c a b k (agreeThrough_mono agree hk)

/-- Both transitions of the sliced counter bit mark a quotient increment. -/
theorem quotient_edge (a n : Nat) :
    (decide ((a + 1) / n % 2 = 1) ^^ decide (a / n % 2 = 1)) =
      decide ((a + 1) % n = 0) := by
  simp only [Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
  by_cases h : (a + 1) % n = 0
  · by_cases p : a / n % 2 = 1
    · have q : (a / n + 1) % 2 ≠ 1 := by omega
      simp [h, p, q]
    · have q : (a / n + 1) % 2 = 1 := by omega
      simp [h, p, q]
  · simp [h]

/-- The free sync generator first reaches the selected path at clock two.
This includes the modular one-bit extension at syncPeriod = 0. -/
theorem sync_cadence (c : Config) (t : Nat) :
    generatedSync c (t + 2) = decide (t % 2 ^ c.syncPeriod = 0) := by
  rw [generatedSync_refinement]
  simp only [Specification.syncPulse, Specification.past, Nat.le_add_left 1 (t + 1),
    ↓reduceIte, Specification.syncBit, Specification.syncValue,
    Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  let n := 2 ^ c.syncPeriod
  have hn : 0 < n := twoPow_positive _
  have e : n + n * 2 - 2 + (t + 1) + 1 = n * 3 + t := by omega
  have edge := quotient_edge (n + n * 2 - 2 + (t + 1)) n
  rw [show (n + n * 2 - 2 + (t + 1) + 1) % n = t % n by rw [e, Nat.mul_add_mod]] at edge
  exact edge

/-- The selector at t controls the sideband *source* at t+5. Bypass sync
and valid themselves come from clock t+2. -/
theorem sideband_sources (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    (runCircuit c input (t + 5)).sync =
      (if (input t).selector = 0 then (input (t + 2)).sync
       else decide (t % 2 ^ c.syncPeriod = 0)) ∧
    (runCircuit c input (t + 5)).valid =
      (if (input t).selector = 0 then (input (t + 2)).valid else true) := by
  rw [(sideband_three_cycle_latency c input (t + 2)).1,
      (sideband_three_cycle_latency c input (t + 2)).2]
  simp [selectedSync, selectedValid, useTvg, delay, sync_cadence]

/-- The counter bank observes integration boundaries one clock later.
On reset the delayed reset suppresses even a coincident falling edge. -/
theorem elapsed_phase (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    Specification.phase c input (t + 1) = Specification.elapsed c input t / 2 ^ c.xIntBits := by
  have bit (k : Nat) : Specification.integrationBit c input k =
      decide (Specification.elapsed c input k / 2 ^ c.xIntBits % 2 = 1) := by
    simp only [Specification.integrationBit, Specification.integrationValue,
      Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]
  induction t with
  | zero =>
    simp [Specification.phase, Specification.epochs, Specification.elapsed,
      Specification.past, Specification.antennaPulse, bit]
  | succ t ih =>
    have prev : Specification.past 1 false (Specification.syncSelected c input) (t + 1) =
        Specification.syncSelected c input t := by simp [Specification.past]
    have advance : Specification.elapsed c input (t + 1) =
        if Specification.syncSelected c input t then 0 else Specification.elapsed c input t + 1 := by
      simp [Specification.elapsed, Specification.epochs]
    unfold Specification.phase at ih ⊢
    rw [Specification.epochs, prev, advance]
    cases h : Specification.syncSelected c input t with
    | true => simp
    | false =>
      rw [ih]
      have pulse : Specification.antennaPulse c input (t + 1) =
          decide ((Specification.elapsed c input t + 1) % 2 ^ c.xIntBits = 0) := by
        simp only [Specification.antennaPulse, Specification.past, Nat.le_add_left,
          ↓reduceIte, Nat.add_sub_cancel, bit, advance, h, Bool.false_eq_true, quotient_edge]
      simp [pulse, Nat.succ_div, Nat.dvd_iff_mod_eq_zero]

/-- All three codes at any offset inside a dwell. -/
theorem dwell_codes (c : Config) (input : Stream (Input c.dataFormat)) (t k offset : Nat)
    (age : Specification.elapsed c input t = 2 ^ c.xIntBits * k + offset)
    (inside : offset < 2 ^ c.xIntBits) :
    upCounter c input (t + 1) = k % 16 ∧ downCounter c input (t + 1) = 15 - k % 16 ∧
    rowCounter c input (t + 1) = k % 8 := by
  have p := pattern_cycles c input (t + 1)
  rwa [elapsed_phase, age, Nat.mul_add_div (twoPow_positive _),
    Nat.div_eq_of_lt inside, Nat.add_zero] at p

/-- A selected sync at t starts a new integration at t+1 and a fresh
pattern at t+2, including repeated syncs and shortened dwells. -/
theorem sync_restart (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (h : Specification.syncSelected c input t = true) :
    integrationCounter c input (t + 1) = 0 ∧
    upCounter c input (t + 2) = 0 ∧ downCounter c input (t + 2) = 15 ∧
    rowCounter c input (t + 2) = 0 := by
  have age : Specification.elapsed c input (t + 1) = 0 := by
    simp [Specification.elapsed, Specification.epochs, h]
  rw [(integration_epoch c input _).1, Specification.integrationValue, age, Nat.zero_mod]
  exact ⟨rfl, dwell_codes c input (t + 1) 0 0 (by simpa using age) (twoPow_positive _)⟩

/-- A reset-free prefix of any epoch. Start at power-up or just after a sync. -/
theorem uninterrupted_clocks (c : Config) (input : Stream (Input c.dataFormat)) (s d : Nat)
    (start : s = 0 ∨ ∃ r, s = r + 1 ∧ Specification.syncSelected c input r = true)
    (quiet : ∀ i, i < d → Specification.syncSelected c input (s + i) = false) :
    Specification.elapsed c input (s + d) = d := by
  induction d with
  | zero =>
    rcases start with rfl | ⟨r, rfl, reset⟩
    · rfl
    · simp [Specification.elapsed, Specification.epochs, reset]
  | succ d ih =>
    have prev := ih (fun i hi => quiet i (by omega))
    unfold Specification.elapsed at *
    rw [← Nat.add_assoc, Specification.epochs, quiet d (by omega), prev]
    rfl

/-- Every row is sampled from the current register history, including writes
during a dwell. The result and its address reach the data port two clocks later. -/
theorem register_delivery (c : Config) (input : Stream (Input c.dataFormat)) (s d : Nat)
    (start : s = 0 ∨ ∃ r, s = r + 1 ∧ Specification.syncSelected c input r = true)
    (quiet : ∀ i, i < d → Specification.syncSelected c input (s + i) = false)
    (mode : (input (s + d + 1)).selector = 3) :
    let row := d / 2 ^ c.xIntBits % 8
    rowCounter c input (s + d + 1) = row ∧
    (runCircuit c input (s + d + 3)).data =
      some ⟨Specification.codeNumerator c.dataFormat
        (((input (s + d + 1)).registers ⟨row, Nat.mod_lt _ (by decide)⟩).toNat % 65536),
        .table (s + d + 1) row⟩ := by
  have h := (pattern_cycles c input (s + d + 1)).2.2
  rw [elapsed_phase, uninterrupted_clocks c input s d start quiet] at h
  refine ⟨h, ?_⟩
  rw [table_event_identity c input _ mode, h, tableCode_of_bounded_row _ _ (Nat.mod_lt _ (by decide))]
  rfl

/-- The generated word uses both copies of the actual four-bit complement.
Modular negation in the design intent is one code higher modulo 16. -/
theorem ramp_delivery (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (mode : (input t).selector = 1) :
    let u := Specification.phase c input t % 16
    let v := 15 - u
    downCounter c input t = v ∧ (v + 1) % 16 = (16 - u) % 16 ∧
    v ≠ (16 - u) % 16 ∧
    (runCircuit c input (t + 2)).data =
      some ⟨Specification.codeNumerator c.dataFormat (257 * (16 * u + v)), .ramp t⟩ := by
  obtain ⟨up, down, _⟩ := pattern_cycles c input t
  refine ⟨down, by omega, by omega, ?_⟩
  rw [ramp_event_identity c input t mode, up, down, packRamp_positional]
  rw [show ∀ u v : Nat, 4112 * u + 257 * v = 257 * (16 * u + v) by intros; omega]
  rfl

/-- RST examples on live packets after reset, alongside signed nibble decoding. -/
theorem ramp_examples :
    let c := simulationTraceConfig
    let x := witnessInput c 1 false
    (runCircuit c x 6).data = some ⟨0x0F0F, .ramp 4⟩ ∧
    (runCircuit c x 10).data = some ⟨0x4B4B, .ramp 8⟩ ∧
    decode ⟨4, 0, true⟩ 0xF = -1 ∧ decode ⟨4, 0, true⟩ 0xB = -5 ∧
    decode ⟨4, 0, true⟩ (BitVec.ofNat 4 ((16 - 0) % 16)) = 0 ∧
    decode ⟨4, 0, true⟩ (BitVec.ofNat 4 ((16 - 4) % 16)) = -4 := by decide

/-- At the legacy antenna default the eighth event wraps only the row,
and the sixteenth wraps the ramp. -/
theorem default_antenna_wrap :
    let c := { defaultConfig with xIntBits := 0, syncPeriod := 5 }
    let x := simulationInput c 3 false
    c.antBits = 2 ∧
    rowCounter c x 11 = 7 ∧ rowCounter c x 12 = 0 ∧ upCounter c x 12 = 8 ∧
    upCounter c x 19 = 15 ∧ downCounter c x 19 = 0 ∧
    upCounter c x 20 = 0 ∧ downCounter c x 20 = 15 ∧
    (runCircuit c x 14).data = some ⟨0, .table 12 0⟩ := by decide

/-- Early generated sync shortens the second two-clock row (sync at 2). -/
theorem shortened_row :
    let c := { defaultConfig with xIntBits := 1, syncPeriod := 3 }
    let x := simulationInput c 3 false
    (runCircuit c x 4).data = some ⟨0, .table 2 0⟩ ∧
    (runCircuit c x 5).data = some ⟨4369, .table 3 1⟩ ∧
    (runCircuit c x 6).data = some ⟨0, .table 4 0⟩ ∧
    (runCircuit c x 7).data = some ⟨0, .table 5 0⟩ ∧
    (runCircuit c x 8).data = some ⟨4369, .table 6 1⟩ := by decide

theorem constant_delivery (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (mode : (input t).selector = 2) :
    (runCircuit c input (t + 2)).data =
      some ⟨Specification.codeNumerator c.dataFormat (4096 * c.constantNibble.val + 0xA4E),
        .constant⟩ ∧
    (c.constantNibble.val = 1 → (runCircuit c input (t + 2)).data =
      some ⟨Specification.codeNumerator c.dataFormat 0x1A4E, .constant⟩) := by
  rw [fixed_event_identity c input t mode, constantCode_positional]
  exact ⟨rfl, fun h => by rw [h]; rfl⟩

/-- The inherited data path and the unsigned patterns share a full precision format. -/
theorem mux_format (f : Format) :
    outputFormat f =
      ⟨max (f.width + (-f.binPt).toNat) (16 + f.binPt.toNat + if f.signed then 1 else 0),
       max f.binPt 0, f.signed⟩ := by
  simp only [outputFormat, outputWidth, inputShift_negative_binpt, outputBinPt, intOfNat_as_cast]
  congr 1
  omega

theorem bypass_delivery (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (mode : (input (t + 1)).selector = 0) :
    (runCircuit c input (t + 3)).data =
      some ⟨Specification.inputNumerator c.dataFormat (input t).data, .input t⟩ := by
  rw [bypass_event_identity c input t mode]
  rfl

theorem startup_ports (c : Config) (input : Stream (Input c.dataFormat)) :
    runCircuit c input 0 = ⟨false, some ⟨0, .startup⟩, false⟩ ∧
    runCircuit c input 1 = ⟨false, some ⟨0, .startup⟩, false⟩ ∧
    ((input 0).selector = 0 → runCircuit c input 2 = ⟨false, some ⟨0, .startup⟩, false⟩) ∧
    (runCircuit c input 3).sync = (input 0).sync ∧
    (runCircuit c input 3).valid = (input 0).valid ∧
    (runCircuit c input 4).sync = (input 1).sync ∧
    (runCircuit c input 4).valid = (input 1).valid := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  intro h
  simp [runCircuit, dataMux, delay, h, muxData, startup]

end Casper.Blocks.XengTvg

namespace Casper.Blocks.XengTvg
namespace Simulink
open Casper.Simulink

def fixedTy (f : Format) : HW.Ty :=
  { w := f.width, bp := f.binPt, arith := if f.signed then .signed else .unsigned }

def inputs (c : Config) : Ports :=
  join (single (unsignedTy 2)) (join (single (fixedTy c.dataFormat)) (single flagTy))

def outputs (c : Config) : Ports :=
  join (single (fixedTy (outputFormat c.dataFormat))) (single flagTy)

/-- The eight internal software registers are supplied separately from the inports. -/
def encode (c : Config) (regs : Nat → Fin 8 → BitVec 32)
    (x : Casper.Simulink.Stream (inputs c)) (t : Nat) : Input c.dataFormat :=
  ⟨((x t).data (.inl ())).toNat, (x t).sync, (x t).data (.inr (.inl ())),
    ((x t).data (.inr (.inr ()))).getLsbD 0, regs t⟩

def frame (c : Config) (y : Output) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => BitVec.ofInt (outputWidth c.dataFormat) (y.data.elim 0 (·.numerator)))
    (fun _ => BitVec.ofBool y.valid), y.sync⟩

def block (c : Config) (regs : Nat → Fin 8 → BitVec 32) :
    SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (runCircuit c (encode c regs x) t)⟩

/-- The live selector can switch sync to the internal generator. -/
theorem spec (c : Config) (regs : Nat → Fin 8 → BitVec 32) :
    Spec (block c regs) (fun x t => frame c (Specification.output c (encode c regs x) t)) :=
  fun x => funext fun t => congrArg (frame c) (full_contract c (encode c regs x) t)

end Simulink
end Casper.Blocks.XengTvg
