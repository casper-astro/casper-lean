import CasperLean.Core.Ports
import CasperLean.Blocks.XengModel
import CasperLean.Blocks.XengOutput

namespace Casper.Xeng

theorem baseline_count_positive (c : Config) : 0 < baselineCount c := by
  have h := antenna_lower_bound c
  unfold baselineCount
  omega

theorem forward_history (c : Config) (hc : Legal c) (initial : AntennaWord c)
    (input : Nat → AntennaWord c) (t : Nat) :
    forwardAntenna c initial input t = specifiedForward c initial input t := by
  cases t with
  | zero => rfl
  | succ t =>
    have hb := baseline_legal c hc ⟨0, baseline_count_positive c⟩
    have hd := CasperLean.BaselineTap.delay_legal (baselineConfig c 0) hb
    exact CasperLean.BaselineTap.Delay.word_contract _ _ _ _ input t c.accLen_pos hd
      (CasperLean.BaselineTap.delay_bram_latency _ hb)
      (CasperLean.BaselineTap.delay_bram_length_limit _ hb)

theorem antenna_path_history (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (j : Nat) :
    antennaPath c initial input j = antennaHistory c initial input j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext t
    simp only [antennaPath, antennaHistory, ih]
    exact forward_history c hc (initial.baseline j).registers.delayed
      (antennaHistory c initial input j) t

theorem auto_input_history (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) : autoInput c initial input = specifiedAutoInput c initial input := by
  funext t
  simp only [autoInput, specifiedAutoInput, antenna_path_history c hc]

theorem tap_history (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (j : Nat) (hj : j ≤ baselineCount c) :
    tapTrace c initial input j = tapSpecification c initial input j := by
  induction j with
  | zero =>
    funext t
    simp only [tapTrace, tapSpecification, AutoTap.wired_public_contract _ (auto_legal c hc),
      auto_input_history c hc]
  | succ j ih =>
    have hlegal := baseline_legal c hc ⟨j, by omega⟩
    have hp := ih (by omega)
    funext t
    simp only [tapTrace, tapSpecification, CasperLean.BaselineTap.complete_contract _ hlegal, hp]

theorem final_tap_history (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) : finalTap c initial input = specifiedFinalTap c initial input :=
  tap_history c hc initial input _ (Nat.le_refl _)

/-- The first channel has no dependence on the arithmetic/feedback channels.
This follows from the accepted child's actual front-register interpreter. -/
theorem baseline_delayed_path (c : Config) (j : Nat)
    (initial : CasperLean.BaselineTap.Startup (baselineConfig c j)) (bus : Nat → TapBus c) (t : Nat) :
    (fromBaseline c j (CasperLean.BaselineTap.execute (baselineConfig c j) initial
      (fun k => baselineInput c j (bus k)) t)).delayed =
    forwardAntenna c initial.registers.delayed (fun k => (bus k).delayed) t := by
  simp only [fromBaseline, CasperLean.BaselineTap.execute,
    CasperLean.BaselineTap.wired_assemble_refines, CasperLean.BaselineTap.front_components]
  cases t <;> rfl

theorem tap_delayed_path (c : Config) (initial : Startup c) (input : Nat → Input c) (j t : Nat) :
    (tapTrace c initial input j t).delayed = antennaPath c initial input j t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    change (fromBaseline c j (CasperLean.BaselineTap.execute (baselineConfig c j)
      (initial.baseline j) (fun k => baselineInput c j (tapTrace c initial input j k)) t)).delayed = _
    rw [baseline_delayed_path]
    have he : (fun k => (tapTrace c initial input j k).delayed) = antennaPath c initial input j := by
      funext k
      exact ih k
    rw [he]
    rfl

/-- Actual closed feedback, with no external feedback stream or assumed tap
correctness in the hypotheses. -/
theorem closed_feedback (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    (autoInput c initial input t).aLoop = (finalTap c initial input t).delayed := by
  exact (tap_delayed_path c initial input (baselineCount c) t).symm

theorem forward_delivery (c : Config) (hc : Legal c) (initial : AntennaWord c)
    (input : Nat → AntennaWord c) (n : Nat) :
    forwardAntenna c initial input (n + (c.accLen + 1)) = input n := by
  rw [forward_history c hc]
  have he : n + (c.accLen + 1) = (n + c.accLen) + 1 := by omega
  rw [he, specifiedForward]
  simp

theorem antenna_path_delivery (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (j n : Nat) :
    antennaPath c initial input j (n + j * (c.accLen + 1)) = (input n).ant := by
  induction j with
  | zero => simp [antennaPath]
  | succ j ih =>
    rw [Nat.succ_mul]
    rw [show n + (j * (c.accLen + 1) + (c.accLen + 1)) =
      (n + j * (c.accLen + 1)) + (c.accLen + 1) by omega]
    rw [antennaPath]
    exact (forward_delivery c hc (initial.baseline j).registers.delayed
      (antennaPath c initial input j) (n + j * (c.accLen + 1))).trans ih

theorem window_history (c : Config) (initial : Startup c) (input : Nat → Input c) :
    windowTrace c initial input = windowSpecification c initial input := by
  funext t
  exact WindowDelay.output_history _ _ _ _ t

theorem general_input_history (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) : generalInputs c initial input = specifiedGeneralInputs c initial input := by
  simp only [generalInputs, specifiedGeneralInputs, final_tap_history c hc, window_history]

theorem four_input_history (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) : fourInputs c initial input = specifiedFourInputs c initial input := by
  simp only [fourInputs, specifiedFourInputs, final_tap_history c hc, window_history]

def observedMetadataControls (c : Config) (input : Nat → Input c)
    (taps : Nat → TapBus c) (outputs : Nat → Output c) : Metadata.Controls :=
  ⟨fun t => (input t).sync, fun t => busSync (taps t), fun t => (outputs t).sync⟩

/-- Independent contract on a proposed output/state trace. General descrambler
state is constrained by its independently stated scalar controller equations,
backward last-write history, provenance and exact signed word arithmetic.
The four-antenna branch uses the separately constructed history function.
The metadata schedule follows the actual source's output-sync feedback wire. -/
structure FamilyContract (c : Config) (initial : Startup c) (input : Nat → Input c)
    (taps : Nat → Nat → TapBus c) (window : Nat → Bool)
    (generalStates : Nat → CasperLean.Blocks.XengDescramble.Circuit.State (generalConfig c))
    (outputs : Nat → Output c) : Prop where
  allTapOutputs : ∀ j, j ≤ baselineCount c → ∀ t,
    taps j t = tapSpecification c initial input j t
  windowOutput : ∀ t, window t = windowSpecification c initial input t
  generalChild : antennas c ≠ 4 →
    CasperLean.Blocks.XengDescramble.FullContract (generalConfig c)
      (specifiedGeneralInputs c initial input) generalStates
  generalOutputs : antennas c ≠ 4 → ∀ t, (outputs t).acc = .inr (generalStates t).output
  fourOutputs : antennas c = 4 → ∀ t, (outputs t).acc = .inl
    (Descrambler.fourSpec (fourConfig c) (specifiedFourInputs c initial input) t)
  metadataOutput : ∀ t, (outputs t).mcnt = some
    (Metadata.contract (holdConfig c) (observedMetadataControls c input (taps (baselineCount c)) outputs)
      (fun k => (input k).mcnt) t)
  feedback : ∀ t, (specifiedAutoInput c initial input t).aLoop = (taps (baselineCount c) t).delayed
  graphSize : (sourceGraph c).blocks.length = 20 + baselineCount c ∧
    (sourceGraph c).edges.length = 25 + 7 * baselineCount c

/-- Complete composition theorem. Every supplied history and every clock is
quantified; no premise assumes a child output, a feedback value or a contract. -/
theorem family_contract (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) :
    FamilyContract c initial input (tapTrace c initial input) (windowTrace c initial input)
      (CasperLean.Blocks.XengDescramble.Circuit.run (generalConfig c) (generalInputs c initial input))
      (execute c initial input) := by
  constructor
  · intro j hj t
    exact congrFun (tap_history c hc initial input j hj) t
  · intro t
    exact congrFun (window_history c initial input) t
  · intro hgeneral
    rw [general_input_history c hc]
    exact CasperLean.Blocks.XengDescramble.full_contract _ (general_legal c hc hgeneral) _
  · intro hgeneral t
    simp [execute, correlation, hgeneral]
  · intro hfour t
    simp only [execute, correlation, hfour, ↓reduceIte]
    rw [Descrambler.four_execute_eq_spec, four_input_history c hc]
  · intro t
    exact Metadata.execute_history (holdConfig c) (metadataControls c initial input)
      (fun k => (input k).mcnt) t
  · intro t
    rw [← auto_input_history c hc]
    exact closed_feedback c initial input t
  · exact ⟨Source.generated_block_count _ _, Source.generated_edge_count _ _⟩

theorem metadata_contract (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    (execute c initial input t).mcnt = some
      (match Metadata.selectedEvent (holdConfig c) (metadataControls c initial input) t with
       | none => SampleAndHold.zeroLike (input 0).mcnt
       | some s => (input (s + 1)).mcnt) :=
  Metadata.selected_event_contract (holdConfig c) (metadataControls c initial input)
    (fun k => (input k).mcnt) t

theorem metadata_original_identity (c : Config) (initial : Startup c) (input : Nat → Input c)
    (t s : Nat) (h : Metadata.selectedEvent (holdConfig c) (metadataControls c initial input) t = some s) :
    s + 5 ≤ t ∧ (execute c initial input t).mcnt = some (input (s + 1)).mcnt := by
  refine ⟨Metadata.selected_event_age _ _ _ _ h, ?_⟩
  rw [metadata_contract, h]

theorem finite_trace_contract (c : Config) (initial : Startup c) (input : Nat → Input c)
    (length t : Nat) (h : t < length) :
    (run c initial input length)[t]? = some (execute c initial input t) := by
  simp [run, h]

theorem finite_prefix_consistent (c : Config) (initial : Startup c) (input : Nat → Input c)
    (m n t : Nat) (hm : t < m) (hn : t < n) :
    (run c initial input m)[t]? = (run c initial input n)[t]? := by
  rw [finite_trace_contract c initial input m t hm, finite_trace_contract c initial input n t hn]

/-! Signed numerical projections of the actual parent accumulator bus. The
two descrambler masks use this same component width for all lengths. -/

def componentWidth (c : Config) : Nat := c.bits + c.bits + 1 + Cmac.bitGrowth c.accLen

def decodeAccumulator (c : Config) (bus : TapBus c) (lane : DualPolCmac.Lane) : Int × Int :=
  Cmac.decodeComplex (Cmac.splitWord (componentWidth c)
    (DualPolCmac.unpack4 (componentWidth c + componentWidth c) bus.acc lane))

theorem auto_component_width (c : Config) :
    Cmac.outputWidth (DualPolCmac.childConfig (AutoTap.childConfig (autoConfig c))) =
      componentWidth c :=
  DualPolCmac.child_output_width _ rfl

theorem baseline_component_width (c : Config) (j : Nat) :
    Cmac.outputWidth (DualPolCmac.childConfig (CasperLean.BaselineTap.childConfig (baselineConfig c j))) =
      componentWidth c :=
  DualPolCmac.child_output_width _ rfl

theorem equal_width_resize_roundtrip (m n : Nat) (h : m = n) (word : BitVec m) :
    (word.setWidth n).setWidth m = word := by
  subst n
  simp only [BitVec.setWidth_eq]

theorem equal_component_decode (m n : Nat) (h : m = n)
    (word : BitVec (DualPolCmac.quadWidth (m + m))) (lane : DualPolCmac.Lane) :
    Cmac.decodeComplex (Cmac.splitWord n
      (DualPolCmac.unpack4 (n + n) (word.setWidth _) lane)) =
    Cmac.decodeComplex (Cmac.splitWord m
      (DualPolCmac.unpack4 (m + m) word lane)) := by
  subst n
  simp only [BitVec.setWidth_eq]

/-- The parent conversion is an equal-width cast, never truncation. -/
theorem from_auto_accumulator_roundtrip (c : Config)
    (out : AutoTap.Output (autoConfig c) ((c.bits + c.bits) + (c.bits + c.bits))) :
    (fromAuto c out).acc.setWidth _ = out.accOut := by
  exact equal_width_resize_roundtrip _ _
    (congrArg (fun w => DualPolCmac.quadWidth (w + w)) (auto_component_width c)) out.accOut

theorem from_baseline_accumulator_roundtrip (c : Config) (j : Nat)
    (out : CasperLean.BaselineTap.Output (baselineConfig c j)) :
    (fromBaseline c j out).acc.setWidth _ = out.accOut := by
  exact equal_width_resize_roundtrip _ _
    (congrArg (fun w => DualPolCmac.quadWidth (w + w)) (baseline_component_width c j)) out.accOut

theorem decode_from_auto (c : Config)
    (out : AutoTap.Output (autoConfig c) ((c.bits + c.bits) + (c.bits + c.bits)))
    (lane : DualPolCmac.Lane) :
    decodeAccumulator c (fromAuto c out) lane = AutoTap.decodeOutput (autoConfig c) out lane :=
  equal_component_decode _ _ (auto_component_width c) out.accOut lane

theorem decode_from_baseline (c : Config) (j : Nat)
    (out : CasperLean.BaselineTap.Output (baselineConfig c j)) (lane : DualPolCmac.Lane) :
    decodeAccumulator c (fromBaseline c j out) lane =
      CasperLean.BaselineTap.decodeOutput (baselineConfig c j) out lane :=
  equal_component_decode _ _ (baseline_component_width c j) out.accOut lane

/-- Original public antenna word, decoded in physical HH,LL,HL,LH order.
The accepted visibility operation is the signed product A times conjugate B. -/
def antennaVisibility (c : Config) (word : AntennaWord c) (lane : DualPolCmac.Lane) : Int × Int :=
  Cmac.visibility
    (Cmac.decodeComplex (Cmac.splitWord c.bits
      (DualPolCmac.polarization (AutoTap.childConfig (autoConfig c)) word (DualPolCmac.aHigh lane))))
    (Cmac.decodeComplex (Cmac.splitWord c.bits
      (DualPolCmac.polarization (AutoTap.childConfig (autoConfig c)) word (DualPolCmac.bHigh lane))))

def autoSignedWindow (c : Config) (input : Nat → Input c)
    (lane : DualPolCmac.Lane) (first length : Nat) : Int × Int :=
  (Cmac.History.intervalSum (fun t => (antennaVisibility c (input t).ant lane).1) first length,
   Cmac.History.intervalSum (fun t => (antennaVisibility c (input t).ant lane).2) first length)

theorem auto_window_original_inputs (c : Config) (initial : Startup c) (input : Nat → Input c)
    (lane : DualPolCmac.Lane) (first length : Nat) :
    AutoTap.inputWindow (autoConfig c) (specifiedAutoInput c initial input) lane first length =
      autoSignedWindow c input lane first length := rfl

def specifiedBaselineInput (c : Config) (initial : Startup c) (input : Nat → Input c)
    (j : Nat) (t : Nat) : CasperLean.BaselineTap.Input (baselineConfig c j) :=
  baselineInput c j (tapSpecification c initial input j t)

def baselineSignedWindow (c : Config) (initial : Startup c) (input : Nat → Input c)
    (j : Nat) (lane : DualPolCmac.Lane) (first length : Nat) : Int × Int :=
  CasperLean.BaselineTap.window (baselineConfig c j) (initial.baseline j)
    (specifiedBaselineInput c initial input j) lane first length

def autoBoundary (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → Bool :=
  DualPolCmac.specifiedReset (AutoTap.childConfig (autoConfig c))
    (AutoTap.childTrace (autoConfig c) (specifiedAutoInput c initial input))

def baselineBoundary (c : Config) (initial : Startup c) (input : Nat → Input c) (j : Nat) : Nat → Bool :=
  CasperLean.BaselineTap.boundaryStream (baselineConfig c j) (initial.baseline j)
    (specifiedBaselineInput c initial input j)

theorem auto_tap_connected (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t : Nat) :
    tapTrace c initial input 0 t = fromAuto c
      (AutoTap.execute (autoConfig c) initial.auto (specifiedAutoInput c initial input) t) := by
  simp only [tapTrace, AutoTap.source_execution_refines, auto_input_history c hc]

theorem baseline_tap_connected (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (j : Fin (baselineCount c)) (t : Nat) :
    tapTrace c initial input (j.val + 1) t = fromBaseline c j.val
      (CasperLean.BaselineTap.execute (baselineConfig c j.val) (initial.baseline j.val)
        (specifiedBaselineInput c initial input j.val) t) := by
  simp only [tapTrace, tap_history c hc initial input j.val (Nat.le_of_lt j.isLt),
    specifiedBaselineInput]
  rfl

/-- Arbitrary repeated public sync: the independently derived latest boundary
selects the exact original antenna interval. Signed sums and nonzero bounded
window length are conclusions, with no no-overflow assumption. -/
theorem auto_arbitrary_signed_window (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t first : Nat)
    (selected : autoBoundary c initial input t = true)
    (latest : Cmac.History.lastReset (autoBoundary c initial input) t = some first)
    (filled : c.multLatency + c.addLatency ≤ first) :
    0 < t - first ∧ t - first ≤ c.accLen ∧ (tapTrace c initial input 0 (t + 2)).valid = true ∧
    ∀ lane, decodeAccumulator c (tapTrace c initial input 0 (t + 2)) lane =
      autoSignedWindow c input lane (first - (c.multLatency + c.addLatency)) (t - first) := by
  have reset_eq : DualPolCmac.resetStream (AutoTap.childConfig (autoConfig c))
      (AutoTap.childTrace (autoConfig c) (specifiedAutoInput c initial input)) =
      autoBoundary c initial input := DualPolCmac.reset_refines_specification _ _
  have result := AutoTap.arbitrary_sync_decoded_contract (autoConfig c) (auto_legal c hc)
    initial.auto (specifiedAutoInput c initial input) t first
    (by rw [reset_eq]; exact selected) (by rw [reset_eq]; exact latest) filled
  refine ⟨result.1, result.2.1, ?_, ?_⟩
  · rw [auto_tap_connected c hc]
    exact result.2.2.1
  · intro lane
    rw [auto_tap_connected c hc, decode_from_auto]
    exact (result.2.2.2 lane).trans (auto_window_original_inputs c initial input lane _ _)

/-- Full frames after a public sync, for every lane and every frame number. -/
theorem auto_complete_signed_frames (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (start : Nat) (pulse : (input start).sync = true)
    (quiet : ∀ k, (input (start + 1 + k)).sync = false) (frame : Nat) :
    (tapTrace c initial input 0
      (start + (c.multLatency + c.addLatency) + c.accLen * (frame + 1) + 3)).valid = true ∧
    ∀ lane, decodeAccumulator c (tapTrace c initial input 0
      (start + (c.multLatency + c.addLatency) + c.accLen * (frame + 1) + 3)) lane =
      autoSignedWindow c input lane (start + 1 + c.accLen * frame) c.accLen := by
  have result := AutoTap.after_sync_decoded_contract (autoConfig c) (auto_legal c hc)
    initial.auto (specifiedAutoInput c initial input) start pulse quiet frame
  refine ⟨?_, ?_⟩
  · rw [auto_tap_connected c hc]
    exact result.1
  · intro lane
    rw [auto_tap_connected c hc, decode_from_auto]
    exact (result.2 lane).trans (auto_window_original_inputs c initial input lane _ _)

/-- Each generated baseline's actual packed output decodes to the independent
signed sum over its operand registers. Early windows can include startup
registers even after the arithmetic pipeline has filled. -/
theorem baseline_arbitrary_signed_window (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (j : Fin (baselineCount c)) (t first : Nat)
    (selected : baselineBoundary c initial input j.val t = true)
    (latest : Cmac.History.lastReset (baselineBoundary c initial input j.val) t = some first)
    (filled : c.multLatency + c.addLatency ≤ first) :
    0 < t - first ∧ t - first ≤ c.accLen ∧
    (tapTrace c initial input (j.val + 1) (t + 2)).valid = true ∧
    ∀ lane, decodeAccumulator c (tapTrace c initial input (j.val + 1) (t + 2)) lane =
      baselineSignedWindow c initial input j.val lane
        (first - (c.multLatency + c.addLatency)) (t - first) := by
  have reset_eq : DualPolCmac.resetStream (CasperLean.BaselineTap.childConfig (baselineConfig c j.val))
      (CasperLean.BaselineTap.specifiedChildTrace (baselineConfig c j.val) (initial.baseline j.val)
        (specifiedBaselineInput c initial input j.val)) = baselineBoundary c initial input j.val :=
    DualPolCmac.reset_refines_specification _ _
  have result := CasperLean.BaselineTap.arbitrary_reset_numerical (baselineConfig c j.val)
    (baseline_legal c hc j) (initial.baseline j.val) (specifiedBaselineInput c initial input j.val)
    t first (by rw [reset_eq]; exact selected) (by rw [reset_eq]; exact latest) filled
  refine ⟨result.1, result.2.1, ?_, ?_⟩
  · rw [baseline_tap_connected c hc initial input j]
    exact result.2.2.1
  · intro lane
    rw [baseline_tap_connected c hc initial input j, decode_from_baseline]
    exact result.2.2.2 lane

/-- Between local boundaries every signed component is preserved through the
two actual CMAC mux registers. This is a data equality on the parent cascade,
not a premise that upstream accumulated values survive. -/
theorem baseline_chain_signed_preservation (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (j : Fin (baselineCount c)) (t : Nat)
    (chain : baselineBoundary c initial input j.val t = false) (lane : DualPolCmac.Lane) :
    decodeAccumulator c (tapTrace c initial input (j.val + 1) (t + 2)) lane =
      decodeAccumulator c (tapTrace c initial input j.val t) lane := by
  have reset_eq : DualPolCmac.resetStream (CasperLean.BaselineTap.childConfig (baselineConfig c j.val))
      (CasperLean.BaselineTap.specifiedChildTrace (baselineConfig c j.val) (initial.baseline j.val)
        (specifiedBaselineInput c initial input j.val)) = baselineBoundary c initial input j.val :=
    DualPolCmac.reset_refines_specification _ _
  rw [baseline_tap_connected c hc initial input j, decode_from_baseline,
    congrFun (tap_history c hc initial input j.val (Nat.le_of_lt j.isLt)) t]
  unfold CasperLean.BaselineTap.decodeOutput
  rw [CasperLean.BaselineTap.execute_child_projection _ (baseline_legal c hc j)]
  exact DualPolCmac.chain_slot_decoded _ rfl _ _ t (by rw [reset_eq]; exact chain) lane

/-- All accumulator registers, including arbitrary startup and repeated resets,
follow independently stated integer sum histories at every clock. -/
theorem baseline_accumulator_state_history (c : Config) (hc : Legal c) (initial : Startup c)
    (input : Nat → Input c) (j : Fin (baselineCount c)) (t : Nat) (lane : DualPolCmac.Lane) :
    (CasperLean.BaselineTap.childState (baselineConfig c j.val) (initial.baseline j.val)
      (fun k => baselineInput c j.val (tapTrace c initial input j.val k)) t lane).realAcc =
      BitVec.ofInt (componentWidth c)
        (Cmac.specifiedSums (DualPolCmac.childConfig (CasperLean.BaselineTap.childConfig (baselineConfig c j.val)))
          ((initial.baseline j.val).child lane)
          (DualPolCmac.childTrace (CasperLean.BaselineTap.childConfig (baselineConfig c j.val))
            (CasperLean.BaselineTap.specifiedChildTrace (baselineConfig c j.val) (initial.baseline j.val)
              (specifiedBaselineInput c initial input j.val)) lane) t).1 ∧
    (CasperLean.BaselineTap.childState (baselineConfig c j.val) (initial.baseline j.val)
      (fun k => baselineInput c j.val (tapTrace c initial input j.val k)) t lane).imagAcc =
      BitVec.ofInt (componentWidth c)
        (Cmac.specifiedSums (DualPolCmac.childConfig (CasperLean.BaselineTap.childConfig (baselineConfig c j.val)))
          ((initial.baseline j.val).child lane)
          (DualPolCmac.childTrace (CasperLean.BaselineTap.childConfig (baselineConfig c j.val))
            (CasperLean.BaselineTap.specifiedChildTrace (baselineConfig c j.val) (initial.baseline j.val)
              (specifiedBaselineInput c initial input j.val)) lane) t).2 := by
  rw [tap_history c hc initial input j.val (Nat.le_of_lt j.isLt)]
  exact CasperLean.BaselineTap.child_state_contract _ (baseline_legal c hc j) _ _ t lane

/-- The source planner selects exactly the represented engine graph on every
resolved nonempty configuration; the five-antenna branch is excluded by its
actual source rejection, not silently replaced by a child. -/
theorem source_plan_refines (c : Config) (hc : Legal c) :
    Source.sourcePlan (sourceParameters c) = some (sourceGraph c) := by
  by_cases hfour : antennas c = 4
  · simp [Source.sourcePlan, sourceGraph, sourceParameters, hc.1, hfour,
      Source.four_ant_branch]
  · have hgeneral : 6 ≤ antennas c := hc.2.1.resolve_left hfour
    simp [Source.sourcePlan, sourceGraph, sourceParameters, hc.1, hfour,
      Source.general_branch _ hgeneral]

theorem source_accumulator_width (c : Config) :
    Source.accumulatorWidth (sourceParameters c) = componentWidth c := by
  simp [Source.accumulatorWidth, sourceParameters, componentWidth,
    Source.ceilLog2, Cmac.bitGrowth, two_mul]
  rfl

theorem source_descrambler_slice_widths (c : Config) :
    Source.descramblerSliceWidth (sourceParameters c) =
      CasperLean.Blocks.XengDescramble.inputWidth (generalConfig c) ∧
    Source.descramblerSliceWidth (sourceParameters c) = (fourConfig c).laneBits := by
  constructor
  · rfl
  · change 2 * c.bits + 1 + Cmac.bitGrowth c.accLen =
      (2 * (c.bits : Int) + (Cmac.bitGrowth c.accLen : Int) + 1).toNat
    omega

/-- The eight signed components have the same boundaries from either tap
through either reader, without a power-of-two assumption. -/
theorem tap_descrambler_widths (c : Config) (j : Nat) :
    Cmac.outputWidth (DualPolCmac.childConfig (AutoTap.childConfig (autoConfig c))) =
      componentWidth c ∧
    Cmac.outputWidth (DualPolCmac.childConfig (CasperLean.BaselineTap.childConfig (baselineConfig c j))) =
      componentWidth c ∧
    componentWidth c = CasperLean.Blocks.XengDescramble.inputWidth (generalConfig c) ∧
    componentWidth c = (fourConfig c).laneBits := by
  obtain ⟨g, f⟩ := source_descrambler_slice_widths c
  rw [Source.packing_agreement, source_accumulator_width] at g f
  exact ⟨auto_component_width c, baseline_component_width c j, g, f⟩

theorem source_window_parameter (c : Config) :
    Source.windowDelay (sourceParameters c).rawAnts (sourceParameters c).accLen
      (sourceParameters c).addLatency (sourceParameters c).multLatency = windowDelay c := by
  unfold Source.windowDelay sourceParameters windowDelay antennas
  dsimp only
  omega

theorem source_metadata_period (c : Config) :
    SampleAndHold.period (holdConfig c) = Source.metadataPeriod (sourceParameters c) :=
  hold_period c

/-- Every generated tap has a source multiplier entry. The model's default
value for an absent list element is unreachable at all actual tap indices. -/
theorem source_multiplier_parameter (c : Config) (hc : Legal c) (index : Nat)
    (hi : index ≤ baselineCount c) :
    Source.multiplierAt c.multTypes index = some (multiplier c index) := by
  by_cases hone : c.multTypes.length = 1
  · cases hlist : c.multTypes with
    | nil => simp [hlist] at hone
    | cons value rest =>
      cases rest with
      | nil => simp [Source.multiplierAt, multiplier, hlist]
      | cons next tail =>
        simp only [hlist, List.length_cons] at hone
        omega
  · have hlen : c.multTypes.length = baselineCount c + 1 := hc.2.2.2.1.resolve_left hone
    have hindex : index < c.multTypes.length := by omega
    simp [Source.multiplierAt, multiplier, hone, List.getElem?_eq_getElem hindex]


/-- Independent port inventory, expressed in terms of parent signal names
and one-based tap numbers. The required graph uses no generated edge lists. -/
def requiredDescrambler (c : Config) : String :=
  if antennas c = 4 then "xeng_descramble_4ant" else "xeng_descramble"

def requiredNodes (c : Config) : List Source.BlockId :=
  Source.staticNames.map Source.BlockId.named ++
    (List.range (baselineCount c)).map (fun k => .baseline (k+1)) ++
    [.named (requiredDescrambler c)]

open Source in
def requiredFixed (c : Config) : List Wire :=
  let endTap := BlockId.baseline (baselineCount c)
  let decoder := BlockId.named (requiredDescrambler c)
  [wire endTap 4 decoder 1, wire endTap 5 decoder 2, wire endTap 7 decoder 3,
   wire (.named "window_delay") 1 decoder 4,
   wire decoder 1 (.named "acc") 1, wire decoder 2 (.named "valid") 1,
   wire decoder 3 (.named "sync_out") 1, wire decoder 3 (.named "sample_and_hold3") 1,
   wire (.named "ant") 1 (.named "auto_tap") 1, wire (.named "ant") 1 (.named "auto_tap") 2,
   wire (.named "Constant") 1 (.named "auto_tap") 4,
   wire (.named "Constant1") 1 (.named "auto_tap") 5,
   wire (.named "sync_in") 1 (.named "auto_tap") 6,
   wire (.named "window_valid") 1 (.named "window_delay") 1,
   wire (.named "sync_in") 1 (.named "sample_and_hold1") 1,
   wire (.named "mcnt_in") 1 (.named "sample_and_hold1") 2,
   wire (.named "sample_and_hold1") 1 (.named "sample_and_hold2") 2,
   wire (.named "sample_and_hold2") 1 (.named "sample_and_hold3") 2,
   wire (.named "sample_and_hold3") 1 (.named "delay") 1,
   wire (.named "delay") 1 (.named "mcnt_out") 1,
   wire endTap 1 (.named "auto_tap") 3, wire endTap 2 (.named "Term1") 1,
   wire endTap 3 (.named "Term2") 1, wire endTap 6 (.named "Term3") 1,
   wire endTap 7 (.named "sample_and_hold2") 1]

open Source in
def requiredChannels (i : Nat) : List Wire :=
  let src := if i = 0 then BlockId.named "auto_tap" else BlockId.baseline i
  let dst := BlockId.baseline (i + 1)
  [wire src 1 dst 1, wire src 2 dst 2, wire src 3 dst 3, wire src 4 dst 4,
   wire src 5 dst 5, wire src 6 dst 6, wire src 7 dst 7]

def requiredEdges (c : Config) : List Source.Wire :=
  requiredFixed c ++ (List.range (baselineCount c)).flatMap requiredChannels

theorem complete_graph (c : Config) :
    (sourceGraph c).blocks.map Source.Block.id = requiredNodes c ∧
    (sourceGraph c).edges = requiredEdges c := by
  have hs : Source.stageEdges = requiredChannels := by funext i; rfl
  unfold sourceGraph Source.generatedGraph Source.generatedBlocks Source.generatedEdges
  simp only [List.map_append, List.map_map, hs]
  unfold requiredNodes requiredEdges requiredFixed requiredDescrambler
  split <;> exact ⟨rfl, rfl⟩

def publicDrivers (graph : Source.SourceGraph) : List Source.Wire :=
  graph.edges.filter (fun edge => match edge.target.block with
    | .named name => decide (name ∈ ["acc", "valid", "sync_out", "mcnt_out"])
    | .baseline _ => false)

open Source in
theorem exact_public_drivers (c : Config) :
    publicDrivers (sourceGraph c) =
      [wire (.named (requiredDescrambler c)) 1 (.named "acc") 1,
       wire (.named (requiredDescrambler c)) 2 (.named "valid") 1,
       wire (.named (requiredDescrambler c)) 3 (.named "sync_out") 1,
       wire (.named "delay") 1 (.named "mcnt_out") 1] := by
  have h : ∀ xs : List Nat, publicDrivers ⟨[], xs.flatMap requiredChannels⟩ = [] := by
    intro xs
    induction xs with
    | nil => rfl
    | cons k ks ih => exact ih
  unfold publicDrivers at *
  rw [(complete_graph c).2, requiredEdges, List.filter_append]
  change _ ++ _ = _
  have hh := h (List.range (baselineCount c))
  dsimp only at hh
  rw [hh, List.append_nil]
  unfold requiredFixed requiredDescrambler
  split <;> rfl

theorem tap_parameters_bound (c : Config) (hc : Legal c) (j : Fin (baselineCount c)) :
    Source.integerParam "mult_type" (autoConfig c).multType ∈
      (Source.autoBlock (sourceParameters c)).parameters ∧
    Source.integerParam "mult_type" (baselineConfig c j.val).multType ∈
      (Source.baselineBlock (sourceParameters c) (j.val + 1)).parameters := by
  have az := source_multiplier_parameter c hc 0 (Nat.zero_le _)
  have bj := source_multiplier_parameter c hc (j.val + 1) j.isLt
  simp [Source.autoBlock, Source.baselineBlock, Source.multiplierParameters,
    autoConfig, baselineConfig, sourceParameters, az, bj]

theorem request_reaches_taps (r : RawConfig) (c : Config) (hr : resolve r = .resolved c)
    (j : Fin (baselineCount c)) :
    Source.multiplierAt r.multTypes 0 = some (autoConfig c).multType ∧
    Source.multiplierAt r.multTypes (j.val + 1) = some (baselineConfig c j.val).multType := by
  rw [← (resolved_matches_request r c hr).2.1]
  exact ⟨source_multiplier_parameter c (resolved_is_legal r c hr) 0 (Nat.zero_le _),
    source_multiplier_parameter c (resolved_is_legal r c hr) (j.val + 1) j.isLt⟩

/-- Success of the repaired integral initializer suffices for the complete
cycle contract, including feedback and all metadata outputs. -/
theorem resolved_contract (r : RawConfig) (c : Config) (hr : resolve r = .resolved c)
    (initial : Startup c) (input : Nat → Input c) :
    DrawLegal c ∧ (sourceGraph c).blocks.map Source.Block.id = requiredNodes c ∧
    (sourceGraph c).edges = requiredEdges c ∧
    FamilyContract c initial input (tapTrace c initial input) (windowTrace c initial input)
      (CasperLean.Blocks.XengDescramble.Circuit.run (generalConfig c) (generalInputs c initial input))
      (execute c initial input) :=
  ⟨(resolved_matches_request r c hr).1, (complete_graph c).1, (complete_graph c).2,
    family_contract c (resolved_is_legal r c hr) initial input⟩

/-- Model the decisions at the parent boundary. A cache hit is supplied
by same_state after validation. It says nothing about child cache hits.
Boundary outcomes are explicitly unknown, since they are not MATLAB errors. -/
inductive DrawAction where
  | reject
  | retain
  | clear
  | refreshParameters
  | rebuild (c : Config)
  | outsideDomain

def drawAction (result : Resolution) (cacheHit : Bool) : DrawAction :=
  match result with
  | .empty => if cacheHit then .retain else .clear
  | .resolved c => if cacheHit then .refreshParameters else .rebuild c
  | .arithmeticDomainBoundary | .childDomainBoundary _ => .outsideDomain
  | _ => .reject

def resultingGraph (before : Source.SourceGraph) : DrawAction → Option Source.SourceGraph
  | .reject | .retain | .refreshParameters => some before
  | .clear => some ⟨[], []⟩
  | .rebuild c => some (sourceGraph c)
  | .outsideDomain => none

theorem five_preserves_graph (r : RawConfig) (hf : r.ants = 5)
    (hit : Bool) (before : Source.SourceGraph) :
    drawAction (resolve r) hit = .reject ∧
    resultingGraph before (drawAction (resolve r) hit) = some before := by
  rw [five_preflight r hf]
  exact ⟨rfl, rfl⟩

theorem resolved_cache_choice (r : RawConfig) (c : Config) (hr : resolve r = .resolved c)
    (before : Source.SourceGraph) :
    drawAction (resolve r) true = .refreshParameters ∧
    resultingGraph before (drawAction (resolve r) true) = some before ∧
    resultingGraph before (drawAction (resolve r) false) = some (sourceGraph c) := by
  rw [hr]
  exact ⟨rfl, rfl, rfl⟩


theorem every_read_in_range (r : RawConfig) (c : Config) (hr : resolve r = .resolved c)
    (i : Fin (elements c)) (chunk : Fin c.demux.factor) :
    ∃ w, (writeClocks c)[i.val]? = some w ∧
      w < firstRead c i.val + chunk.val * wordPeriod c ∧
      firstRead c i.val + chunk.val * wordPeriod c < w + frameLength c := by
  obtain ⟨_, length_eq, safe⟩ := resolved_schedule r c hr
  have hi : i.val < (writeClocks c).length := by rw [length_eq]; exact i.isLt
  have hw := List.getElem?_eq_getElem hi
  obtain ⟨lo, hi'⟩ := safe ((writeClocks c)[i.val], i.val)
    (List.mem_zipIdx_iff_getElem?.mpr hw)
  change (writeClocks c)[i.val] < firstRead c i.val at lo
  change lastRead c i.val < (writeClocks c)[i.val] + frameLength c at hi'
  have hchunk := Nat.mul_le_mul_right (wordPeriod c)
    (show chunk.val ≤ c.demux.factor - 1 by omega)
  unfold lastRead at hi'
  exact ⟨_, hw, by omega, by omega⟩

theorem required_baseline (c : Config) (j : Nat) (pos : 0 < j) (le : j ≤ baselineCount c) :
    Source.BlockId.baseline j ∈ requiredNodes c := by
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
    (List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by simp [Nat.sub_add_cancel pos]⟩))))

theorem required_endpoints (c : Config) :
    ∀ edge ∈ (sourceGraph c).edges,
      edge.source.block ∈ (sourceGraph c).blocks.map Source.Block.id ∧
      edge.target.block ∈ (sourceGraph c).blocks.map Source.Block.id := by
  rw [(complete_graph c).1, (complete_graph c).2, requiredEdges, List.forall_mem_append]
  constructor
  · have last := required_baseline c _ (baseline_count_positive c) (le_refl _)
    have decoder : Source.BlockId.named (requiredDescrambler c) ∈ requiredNodes c :=
      List.mem_append.mpr (.inr (by simp))
    have fixed (s : String) (h : s ∈ Source.staticNames) : Source.BlockId.named s ∈ requiredNodes c :=
      List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨s, h, rfl⟩))))
    simp only [requiredFixed, Source.wire, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, last, decoder, true_and, and_true]
    repeat' first | constructor | apply fixed; decide
  · intro edge he
    obtain ⟨i, hi, hchan⟩ := List.mem_flatMap.mp he
    have hlt := List.mem_range.mp hi
    have dest := required_baseline c (i+1) (by omega) hlt
    have src : (if i = 0 then Source.BlockId.named "auto_tap" else .baseline i) ∈ requiredNodes c := by
      split
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
          (List.mem_map.mpr ⟨"auto_tap", by decide, rfl⟩))))
      · exact required_baseline c i (by omega) (by omega)
    simp only [requiredChannels, List.mem_cons, List.not_mem_nil, or_false] at hchan
    rcases hchan with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨src, dest⟩

end Casper.Xeng

namespace Casper.Xeng
namespace Simulink
open Casper.Simulink

open Casper.Blocks.XengDescramble4Ant

def fourInput (c : Blocks.XengDescramble4Ant.Config)
    (x : Stream (Blocks.XengDescramble4Ant.Simulink.inputs c)) (t : Nat) :
    Blocks.XengDescramble4Ant.Input c :=
  let ctrl := Blocks.XengDescramble4Ant.Simulink.controls c x t
  ⟨fun k => ((x t).data (.inl ())).extractLsb' ((7 - k.val) * c.laneBits) c.laneBits,
    ctrl.valid, ctrl.sync, ctrl.window⟩

/-- Narrow RAM groups are MSB first. Undefined reads drive zero. -/
def fourPins (c : Blocks.XengDescramble4Ant.Config) (y : Blocks.XengDescramble4Ant.Output c) :
    BitVec c.readBits × Bool × Bool :=
  ⟨BitVec.ofNat c.readBits (y.accOut.elim 0 fun s =>
    (List.ofFn s.lanes).foldl (fun acc v => acc * 2 ^ c.paddedBits + v.toNat) 0),
    y.validOut, y.syncOut⟩

/-- Bind the upstream reader to its downstream RAM interpreter. -/
instance : Blocks.XengDescramble4Ant.Simulink.Machine where
  run c x t := fourPins c (Blocks.XengDescramble4Ant.execute c (fourInput c x) t)
  valid c x t := (public_latency_exact c (sourceInitialMemory c) (fourInput c x) t).2.1

theorem four_spec (c : Blocks.XengDescramble4Ant.Config) :
    Spec (Blocks.XengDescramble4Ant.Simulink.block c) (fun x t =>
      Blocks.XengDescramble4Ant.Simulink.frame c
        (fourPins c (Descrambler.fourSpec c (fourInput c x) t))) :=
  fun x => funext fun t => congrArg (fun y => Blocks.XengDescramble4Ant.Simulink.frame c
    (fourPins c y)) (Descrambler.four_execute_eq_spec c (fourInput c x) t)

def inputs (c : Config) (mcnt : HW.Ty) : Ports :=
  join (single (packed ((c.bits + c.bits) + (c.bits + c.bits))))
    (join (single flagTy) (single mcnt))

def accWidth (c : Config) : Nat :=
  if antennas c = 4 then (fourConfig c).readBits
  else CasperLean.Blocks.XengDescramble.Circuit.narrowWidth (generalConfig c)

def outputs (c : Config) (mcnt : HW.Ty) : Ports :=
  join (single (packed (accWidth c))) (join (single flagTy) (single mcnt))

def encode (c : Config) (mcnt : HW.Ty) (x : Stream (inputs c mcnt)) (t : Nat) : Input c :=
  ⟨(x t).data (.inl ()), (x t).sync, ((x t).data (.inr (.inl ()))).getLsbD 0,
    (x t).tv (.inr (.inr ()))⟩

def acc (c : Config) : CorrelationOutput c → BitVec (accWidth c)
  | .inl y => (fourPins (fourConfig c) y).1.setWidth _
  | .inr y => (CasperLean.Blocks.XengDescramble.Simulink.word (generalConfig c) y.acc).setWidth _

def decode (c : Config) (mcnt : HW.Ty) (y : Output c) : PortFrame (outputs c mcnt) :=
  ⟨Casper.Simulink.sumCase (fun _ => acc c y.acc) (Casper.Simulink.sumCase (fun _ => BitVec.ofBool y.valid)
    (fun _ => BitVec.ofNat mcnt.w (y.mcnt.elim 0 (·.bits)))), y.sync⟩

def block (c : Config) (mcnt : HW.Ty) (initial : Startup c) :
    SimulinkBlock (inputs c mcnt) (outputs c mcnt) :=
  ⟨fun x t => decode c mcnt (execute c initial (encode c mcnt x) t)⟩

theorem spec (c : Config) (hc : Legal c) (mcnt : HW.Ty) (initial : Startup c)
    (x : Stream (inputs c mcnt)) :
    ∃ taps window states y, FamilyContract c initial (encode c mcnt x) taps window states y ∧
      ∀ t, (block c mcnt initial).run x t = decode c mcnt (y t) :=
  ⟨_, _, _, _, family_contract c hc initial (encode c mcnt x), fun _ => rfl⟩

end Simulink
end Casper.Xeng
