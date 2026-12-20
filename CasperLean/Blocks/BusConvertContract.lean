import CasperLean.Blocks.BusConvertExecution
import CasperLean.Core.Ports

/-!
# Independent all-history specification and execution bridge for `bus_convert`

All numerical and overflow-flag clauses are relations on the source event's input bits.
No public sample contract invokes `transition`, `stateAt`, `outputAt`, `laneConversion`,
or `laneOverflowFlag`.
-/

namespace Casper.BusConvertFamily

theorem data_state_composition (g : Circuit) (input : Nat → Input g.inputType)
    (time : Nat) (i : LaneIndex g.configuration) :
    (stateAt g input time).data i =
      registerStateAt g.configuration.latency initialData
        (fun t => convertedLane g i t (input t)) time := by
  induction time with
  | zero => rfl
  | succ t ih => simp only [stateAt, transition, registerStateAt, Casper.ComplexConvert.laneStateAt, ih]

theorem misc_state_composition (g : Circuit) (input : Nat → Input g.inputType)
    (time : Nat) :
    (stateAt g input time).misc =
      registerStateAt (miscLatency g.configuration) initialMisc
        (fun t => (⟨(input t).misc.val, some t⟩ : MiscToken)) time := by
  induction time with
  | zero => rfl
  | succ t ih => simp only [stateAt, transition, registerStateAt, Casper.ComplexConvert.laneStateAt, ih]

theorem first_flag_state_composition (g : Circuit) (input : Nat → Input g.inputType)
    (time : Nat) (i : LaneIndex g.configuration) :
    ((stateAt g input time).flags i).first =
      registerStateAt (flagFirstLatency g.configuration i) 0
        (fun t => flagInputWord g i (input t)) time := by
  induction time with
  | zero => rfl
  | succ t ih =>
      simp only [stateAt, transition, flagTransition, registerStateAt,
        Casper.ComplexConvert.laneStateAt, ih]

def firstFlagOutput (g : Circuit) (input : Nat → Input g.inputType)
    (i : LaneIndex g.configuration) (time : Nat) : Nat :=
  registerOutput (flagFirstLatency g.configuration i) 0
    (fun t => flagInputWord g i (input t)) time

theorem last_flag_state_composition (g : Circuit) (input : Nat → Input g.inputType)
    (time : Nat) (i : LaneIndex g.configuration) :
    ((stateAt g input time).flags i).last =
      registerStateAt (flagLastLatency g.configuration i) false
        (fun t => flagCombinationalEval g.configuration i (firstFlagOutput g input i t)) time := by
  induction time with
  | zero => rfl
  | succ t ih =>
      simp only [stateAt, transition, flagTransition, registerStateAt,
        Casper.ComplexConvert.laneStateAt, ih, first_flag_state_composition]
      rfl

theorem data_output_exact (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) (i : LaneIndex c) :
    (outputAt (sourceCircuit c ty) input time).data i =
      if c.latency ≤ time then convertedLane (sourceCircuit c ty) i
        (time - c.latency) (input (time - c.latency)) else initialData := by
  unfold outputAt transition
  dsimp [sourceCircuit, sourceRouting]
  rw [data_state_composition]
  exact Casper.ComplexConvert.lane_output_exact _ _ _ _

theorem misc_output_exact (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) :
    (outputAt (sourceCircuit c ty) input time).misc =
      if c.misc then some (if c.latency ≤ time then
        ⟨(input (time - c.latency)).misc.val, some (time - c.latency)⟩ else initialMisc)
      else none := by
  unfold outputAt transition
  dsimp [sourceCircuit, sourceRouting]
  rw [misc_state_composition]
  simp only [miscLatency]
  cases hm : c.misc
  · simp
  · simpa [Casper.ComplexConvert.laneOutput] using
      congrArg some (Casper.ComplexConvert.lane_output_exact c.latency initialMisc
        (fun t => (⟨(input t).misc.val, some t⟩ : MiscToken)) time)

theorem signedHighOverflow_zero (width highWidth : Nat) :
    signedHighOverflow width highWidth 0 = false := by
  simp [signedHighOverflow, signedHighField, Casper.ComplexConvert.signedDecode,
    Casper.ComplexConvert.pow2_pos]

theorem flagCombinationalEval_zero (c : Configuration) (i : LaneIndex c) :
    flagCombinationalEval c i 0 = false := by
  unfold flagCombinationalEval
  split
  · exact signedHighOverflow_zero _ _
  · rfl

theorem flag_output_pipeline (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) (i : LaneIndex c) :
    (outputAt (sourceCircuit c ty) input time).flags i =
      if flagActive c i then
        registerOutput (flagLastLatency c i) false (fun t =>
          flagCombinationalEval c i (firstFlagOutput (sourceCircuit c ty) input i t)) time
      else false := by
  unfold outputAt transition
  dsimp [sourceCircuit, sourceRouting, flagTransition]
  rw [first_flag_state_composition, last_flag_state_composition]
  rfl

theorem flag_output_exact (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) (i : LaneIndex c) :
    (outputAt (sourceCircuit c ty) input time).flags i =
      if c.of && decide (c.latency ≤ time) then
        let l := laneAt c i
        laneOverflowFlag l.requestedTypeOut l.inputArithmetic l.quantization
          l.nIn l.nOut l.bpIn l.bpOut
          (sliceLane c ty i (input (time - c.latency)).data)
      else false := by
  rw [flag_output_pipeline]
  by_cases ho : c.of = true
  · by_cases hact : flagActive c i = true
    · simp only [hact, ite_true]
      by_cases hfirst : flagUsesFirstStage c i = true
      · have hfl : flagFirstLatency c i = c.latency := by simp [flagFirstLatency, hfirst]
        have hll : flagLastLatency c i = 0 := by simp [flagLastLatency, hfirst]
        rw [hll]
        simp only [registerOutput, Casper.ComplexConvert.lane_output_exact, Nat.zero_le, ite_true,
          Nat.sub_zero, firstFlagOutput, hfl]
        by_cases ht : c.latency ≤ time
        · simp only [ho, ht, decide_true, Bool.and_self, ite_true]
          have hreq := hfirst
          simp only [flagUsesFirstStage, LaneConfig.usesConvertOf, Bool.and_eq_true,
            decide_eq_true_eq] at hreq
          obtain ⟨⟨_, hreq, hsigned⟩, _⟩ := hreq
          have hround : signedUsesRounding (laneAt c i).quantization (laneAt c i).nIn
              (laneAt c i).nOut (laneAt c i).bpIn (laneAt c i).bpOut = true := by
            unfold flagUsesFirstStage at hfirst
            cases hsr : signedUsesRounding (laneAt c i).quantization (laneAt c i).nIn
                (laneAt c i).nOut (laneAt c i).bpIn (laneAt c i).bpOut <;> simp [hsr] at hfirst ⊢
          have hwb : 0 < signedWbLost (laneAt c i).quantization (laneAt c i).nIn
              (laneAt c i).nOut (laneAt c i).bpIn (laneAt c i).bpOut := by
            unfold signedUsesRounding at hround
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hround
            exact hround.2
          have hnotle : ¬ signedWbLost (laneAt c i).quantization (laneAt c i).nIn
              (laneAt c i).nOut (laneAt c i).bpIn (laneAt c i).bpOut ≤ 0 := by omega
          unfold flagCombinationalEval flagInputWord laneOverflowFlag signedOverflowFlag
          simp [hfirst, hreq, hsigned, hround, hnotle, sourceCircuit, sourceRouting]
        · simp only [ho, ht, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
          exact flagCombinationalEval_zero c i
      · have hfl : flagFirstLatency c i = 0 := by simp [flagFirstLatency, hfirst]
        have hll : flagLastLatency c i = c.latency := by
          have hf0 : flagUsesFirstStage c i = false := by
            cases h : flagUsesFirstStage c i <;> simp_all
          simp [flagLastLatency, hact, hf0]
        rw [hll]
        simp only [registerOutput, Casper.ComplexConvert.lane_output_exact, firstFlagOutput, hfl,
          Nat.zero_le, ite_true, Nat.sub_zero]
        by_cases ht : c.latency ≤ time
        · simp only [ho, ht, decide_true, Bool.and_self, ite_true]
          unfold flagCombinationalEval flagInputWord
          have hf0 : flagUsesFirstStage c i = false := by
            cases h : flagUsesFirstStage c i <;> simp_all
          simp only [hf0, Bool.false_eq_true, ite_false, sourceCircuit, sourceRouting, id_eq]
          have hbool : ∀ b : Bool, decide ((if b = true then (1 : Nat) else 0) ≠ 0) = b := by
            intro b; cases b <;> rfl
          exact hbool _
        · simp [ho, ht]
    · have hact0 : flagActive c i = false := by cases h : flagActive c i <;> simp_all
      simp only [hact0, Bool.false_eq_true, ite_false]
      unfold flagActive at hact0
      cases hu : (laneAt c i).usesConvertOf with
      | false => simp [ho, hu] at hact0
      | true =>
          simp only [ho, hu, Bool.true_and, ite_true, decide_eq_false_iff_not] at hact0
          simp only [LaneConfig.usesConvertOf, Bool.and_eq_true, decide_eq_true_eq] at hu
          have hle := Int.le_of_not_gt hact0
          simp [ho, laneOverflowFlag, hu.1, hu.2, signedOverflowFlag, hle]
  · have ho0 : c.of = false := by cases h : c.of <;> simp_all
    simp [flagActive, ho0]

/-- Specification-side source integer. Its formula names only public bits,
slice layout, and mathematical signedness; it does not call the converter. -/
def sourceInteger (c : Configuration) (ty : BusType) (i : LaneIndex c)
    (input : Input ty) : Int :=
  inputInteger (laneAt c i).inputArithmetic (laneAt c i).nIn
    ((input.data.val / 2 ^ (ty.width - inputOffset c i - (laneAt c i).nIn)) %
      2 ^ (laneAt c i).nIn)

theorem sourceInteger_sliceLane (c : Configuration) (ty : BusType) (i : LaneIndex c)
    (input : Input ty) :
    sourceInteger c ty i input =
      inputInteger (laneAt c i).inputArithmetic (laneAt c i).nIn (sliceLane c ty i input.data) :=
  rfl

theorem inputWidth_eq_packedWidth (c : Configuration) (fields : List (Nat × Nat))
    (hf : fields.map Prod.fst = c.lanes.map (·.nIn)) :
    packedWidth fields = inputWidth c := by
  rw [packedWidth_eq_sum, hf]
  rfl

theorem inputOffset_eq_packedWidth_take (c : Configuration) (fields : List (Nat × Nat))
    (hf : fields.map Prod.fst = c.lanes.map (·.nIn)) (i : LaneIndex c) :
    packedWidth (fields.take i.val) = inputOffset c i := by
  rw [packedWidth_eq_sum, List.map_take, hf, ← List.map_take]
  rfl

theorem fields_length (c : Configuration) (fields : List (Nat × Nat))
    (hf : fields.map Prod.fst = c.lanes.map (·.nIn)) : fields.length = c.lanes.length := by
  simpa using congrArg List.length hf

theorem sliceLane_packWords (c : Configuration) (ty : BusType) (fields : List (Nat × Nat))
    (hv : WordsValid fields) (hf : fields.map Prod.fst = c.lanes.map (·.nIn))
    (hw : inputWidth c ≤ ty.width) (low : Nat) (hl : low < 2 ^ (ty.width - inputWidth c))
    (input : BusWord ty.width)
    (hi : input.val = packWords fields * 2 ^ (ty.width - inputWidth c) + low)
    (i : LaneIndex c) :
    sliceLane c ty i input = (fields.map Prod.snd).getD i.val 0 := by
  have hk : i.val < fields.length := by
    rw [fields_length c fields hf]
    exact i.isLt
  have hW := inputWidth_eq_packedWidth c fields hf
  have hO := inputOffset_eq_packedWidth_take c fields hf i
  have hN : (fields[i.val]'hk).1 = (laneAt c i).nIn := by
    have h := congrArg (fun xs => xs[i.val]?) hf
    simp only [List.getElem?_map] at h
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem i.isLt] at h
    simpa [laneAt] using h
  have hle := packedWidth_take_add_le fields i.val hk
  rw [hW, hO, hN] at hle
  have hexp : ty.width - inputOffset c i - (laneAt c i).nIn =
      (inputWidth c - inputOffset c i - (laneAt c i).nIn) + (ty.width - inputWidth c) := by
    omega
  have hs := packWords_slice fields hv i.val hk
  rw [hW, hO, hN] at hs
  unfold sliceLane
  rw [hi, hexp, shifted_slice _ _ _ _ _ hl, hs]
  simp [List.getD_eq_getElem?_getD, hk]

theorem sliced_lanes_packWords (c : Configuration) (ty : BusType) (fields : List (Nat × Nat))
    (hv : WordsValid fields) (hf : fields.map Prod.fst = c.lanes.map (·.nIn))
    (hw : inputWidth c ≤ ty.width) (low : Nat) (hl : low < 2 ^ (ty.width - inputWidth c))
    (input : BusWord ty.width)
    (hi : input.val = packWords fields * 2 ^ (ty.width - inputWidth c) + low) :
    List.ofFn (fun i : LaneIndex c => sliceLane c ty i input) = fields.map Prod.snd := by
  have hlen := fields_length c fields hf
  apply List.ext_getElem
  · simp [hlen]
  · intro k h1 h2
    rw [List.getElem_ofFn, sliceLane_packWords c ty fields hv hf hw low hl input hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simpa [hlen] using h1)]
    rfl

theorem sourceInteger_packWords (c : Configuration) (ty : BusType) (fields : List (Nat × Nat))
    (hv : WordsValid fields) (hf : fields.map Prod.fst = c.lanes.map (·.nIn))
    (hw : inputWidth c ≤ ty.width) (low : Nat) (hl : low < 2 ^ (ty.width - inputWidth c))
    (input : Input ty)
    (hi : input.data.val = packWords fields * 2 ^ (ty.width - inputWidth c) + low)
    (i : LaneIndex c) :
    sourceInteger c ty i input =
      inputInteger (laneAt c i).inputArithmetic (laneAt c i).nIn
        ((fields.map Prod.snd).getD i.val 0) := by
  rw [sourceInteger_sliceLane, sliceLane_packWords c ty fields hv hf hw low hl input.data hi]

def LaneEventContract (c : Configuration) (ty : BusType) (event : Nat)
    (input : Input ty) (i : LaneIndex c) (out : DataToken) : Prop :=
  out.origin = some event ∧
    LaneConversionContract (laneAt c i).requestedTypeOut (laneAt c i).quantization
      (laneAt c i).overflow (laneAt c i).nOut (laneAt c i).bpIn (laneAt c i).bpOut
      (sourceInteger c ty i input) out.value

def FlagSampleContract (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) (i : LaneIndex c) (flag : Bool) : Prop :=
  if c.of && decide (c.latency ≤ time) then
    let l := laneAt c i
    LaneOverflowFlagContract l.requestedTypeOut l.inputArithmetic l.quantization
      l.nIn l.nOut l.bpIn l.bpOut
      ((input (time - c.latency)).data.val /
        2 ^ (ty.width - inputOffset c i - l.nIn) % 2 ^ l.nIn) flag
  else flag = false

def SampleContract (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) (out : Output c) : Prop :=
  (∀ i, if c.latency ≤ time then
      LaneEventContract c ty (time - c.latency) (input (time - c.latency)) i (out.data i)
    else (out.data i).value = some 0 ∧ (out.data i).origin = none) ∧
  (∀ i, FlagSampleContract c ty input time i (out.flags i)) ∧
  out.misc = (if c.misc then some (if c.latency ≤ time then
    ⟨(input (time - c.latency)).misc.val, some (time - c.latency)⟩ else initialMisc) else none)

theorem converted_lane_contract (c : Configuration) (ty : BusType)
    (event : Nat) (input : Input ty) (i : LaneIndex c)
    (hn : 0 < (laneAt c i).nOut) :
    LaneEventContract c ty event input i (convertedLane (sourceCircuit c ty) i event input) := by
  refine ⟨rfl, ?_⟩
  exact laneConversion_contract _ _ _ _ hn _ _ _

theorem valid_lane_at (c : Configuration) (hc : Valid c) (i : LaneIndex c) :
    (laneAt c i).Valid := (hc.2.2 (laneAt c i) (List.get_mem c.lanes i)).1

theorem valid_output_widths (c : Configuration) (hc : Valid c) (i : LaneIndex c) :
    0 < (laneAt c i).nOut := (valid_lane_at c hc i).2.1

/-- Complete numerical, post-rounding overflow-flag, sideband, startup, and origin
contract for every resolved lane (signed or unsigned output), all three quantizers,
all overflow modes, every latency, and arbitrary unbounded input histories. -/
theorem complete_contract (c : Configuration) (ty : BusType)
    (hc : Valid c) (input : Nat → Input ty) (time : Nat) :
    SampleContract c ty input time (outputAt (sourceCircuit c ty) input time) := by
  refine ⟨?_, ?_, misc_output_exact c ty input time⟩
  · intro i
    rw [data_output_exact]
    split
    next h => exact converted_lane_contract c ty _ _ i (valid_output_widths c hc i)
    next h => exact ⟨rfl, rfl⟩
  · intro i
    rw [flag_output_exact]
    unfold FlagSampleContract
    split
    next h =>
      have hl := valid_lane_at c hc i
      have hbits : sliceLane c ty i (input (time - c.latency)).data <
          Casper.ComplexConvert.pow2 (laneAt c i).nIn := by
        unfold sliceLane Casper.ComplexConvert.pow2
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact laneOverflowFlag_contract _ _ _ _ _ _ _ _ hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 hbits
    next h => rfl

/-- End-to-end signed range test on a delivered unsigned lane. The
comparison uses the unsigned magnitude before output wrapping or saturation. -/
theorem unsigned_to_signed_delivery_iff (c : Configuration) (ty : BusType)
    (hc : Valid c) (input : Nat → Input ty) (event : Nat) (i : LaneIndex c)
    (ho : c.of = true) (hi : (laneAt c i).inputArithmetic = .unsigned)
    (hs : (laneAt c i).requestedTypeOut = true) :
    let l := laneAt c i
    (outputAt (sourceCircuit c ty) input (event + c.latency)).flags i = true ↔
      ¬ Casper.ComplexConvert.InSignedRange l.nOut
        (Casper.ComplexConvert.requantize l.quantization
          (sliceLane c ty i (input event).data : Int) l.bpIn l.bpOut) := by
  have h := (complete_contract c ty hc input (event + c.latency)).2.1 i
  simp only [FlagSampleContract, ho, Nat.le_add_left, decide_true, Bool.and_self, ↓reduceIte,
    Nat.add_sub_cancel, LaneOverflowFlagContract, hs, hi, inputInteger] at h
  exact h

theorem data_state_cell (c : Configuration) (ty : BusType) (input : Nat → Input ty)
    (time : Nat) (i : LaneIndex c) (cell : Fin c.latency) :
    (stateAt (sourceCircuit c ty) input time).data i cell =
      if time + cell.val < c.latency then initialData else
        convertedLane (sourceCircuit c ty) i (time + cell.val - c.latency)
          (input (time + cell.val - c.latency)) := by
  rw [data_state_composition]
  exact Casper.ComplexConvert.lane_state_invariant _ _ _ _ _

theorem output_event (c : Configuration) (ty : BusType) (input : Nat → Input ty)
    (time : Nat) (i : LaneIndex c) :
    ((outputAt (sourceCircuit c ty) input time).data i).origin =
      if c.latency ≤ time then some (time - c.latency) else none := by
  rw [data_output_exact]
  split <;> rfl

theorem event_iff_delivery_time (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time event : Nat) (i : LaneIndex c) :
    ((outputAt (sourceCircuit c ty) input time).data i).origin = some event ↔
      time = event + c.latency := by
  rw [output_event]
  by_cases h : c.latency ≤ time
  · simp only [ite_eq_left h, Option.some.injEq]
    omega
  · have hn : time ≠ event + c.latency := by omega
    simp [h, hn]

theorem no_loss (c : Configuration) (ty : BusType) (input : Nat → Input ty)
    (event : Nat) (i : LaneIndex c) :
    ((outputAt (sourceCircuit c ty) input (event + c.latency)).data i).origin = some event := by
  exact (event_iff_delivery_time c ty input _ _ i).mpr rfl

theorem no_duplication (c : Configuration) (ty : BusType) (input : Nat → Input ty)
    (t u event : Nat) (i j : LaneIndex c)
    (ht : ((outputAt (sourceCircuit c ty) input t).data i).origin = some event)
    (hu : ((outputAt (sourceCircuit c ty) input u).data j).origin = some event) : t = u := by
  rw [(event_iff_delivery_time c ty input t event i).mp ht,
      (event_iff_delivery_time c ty input u event j).mp hu]

theorem lane_alignment (c : Configuration) (ty : BusType) (input : Nat → Input ty)
    (time : Nat) (i j : LaneIndex c) :
    ((outputAt (sourceCircuit c ty) input time).data i).origin =
      ((outputAt (sourceCircuit c ty) input time).data j).origin := by
  rw [output_event, output_event]

theorem delivery (c : Configuration) (ty : BusType)
    (hc : Valid c) (input : Nat → Input ty) (event : Nat) (i : LaneIndex c) :
    LaneEventContract c ty event (input event) i
      ((outputAt (sourceCircuit c ty) input (event + c.latency)).data i) := by
  rw [data_output_exact]
  have h : c.latency ≤ event + c.latency := by omega
  simpa only [ite_eq_left h, Nat.add_sub_cancel] using
    converted_lane_contract c ty event (input event) i (valid_output_widths c hc i)

theorem finite_prefix_drain (c : Configuration) (ty : BusType)
    (hc : Valid c) (input : Nat → Input ty) (T event : Nat) (h : event < T) (i : LaneIndex c) :
    event + c.latency < T + c.latency ∧
    LaneEventContract c ty event (input event) i
      ((outputAt (sourceCircuit c ty) input (event + c.latency)).data i) :=
  ⟨by omega, delivery c ty hc input event i⟩

theorem packed_delivery (c : Configuration) (ty : BusType)
    (hc : Valid c) (hw : inputWidth c ≤ ty.width)
    (input : Nat → Input ty) (event : Nat) (fields : List (Nat × Nat))
    (hv : WordsValid fields) (hf : fields.map Prod.fst = c.lanes.map (·.nIn))
    (low : Nat) (hl : low < 2 ^ (ty.width - inputWidth c))
    (hi : (input event).data.val = packWords fields * 2 ^ (ty.width - inputWidth c) + low)
    (i : LaneIndex c) :
    ((outputAt (sourceCircuit c ty) input (event + c.latency)).data i).origin = some event ∧
    LaneConversionContract (laneAt c i).requestedTypeOut (laneAt c i).quantization
      (laneAt c i).overflow (laneAt c i).nOut (laneAt c i).bpIn (laneAt c i).bpOut
      (inputInteger (laneAt c i).inputArithmetic (laneAt c i).nIn
        ((fields.map Prod.snd).getD i.val 0))
      ((outputAt (sourceCircuit c ty) input (event + c.latency)).data i).value := by
  have h := delivery c ty hc input event i
  unfold LaneEventContract at h
  rw [sourceInteger_packWords c ty fields hv hf hw low hl (input event) hi] at h
  exact h

theorem packed_flag (c : Configuration) (ty : BusType) (hw : inputWidth c ≤ ty.width)
    (input : Nat → Input ty) (event : Nat) (fields : List (Nat × Nat))
    (hv : WordsValid fields) (hf : fields.map Prod.fst = c.lanes.map (·.nIn))
    (low : Nat) (hl : low < 2 ^ (ty.width - inputWidth c))
    (hi : (input event).data.val = packWords fields * 2 ^ (ty.width - inputWidth c) + low)
    (i : LaneIndex c) :
    (outputAt (sourceCircuit c ty) input (event + c.latency)).flags i =
      (c.of && laneOverflowFlag (laneAt c i).requestedTypeOut (laneAt c i).inputArithmetic
        (laneAt c i).quantization (laneAt c i).nIn (laneAt c i).nOut
        (laneAt c i).bpIn (laneAt c i).bpOut ((fields.map Prod.snd).getD i.val 0)) := by
  rw [flag_output_exact, Nat.add_sub_cancel,
    sliceLane_packWords c ty fields hv hf hw low hl (input event).data hi]
  cases c.of <;> simp

theorem run_prefix_length (g : Circuit) (input : Nat → Input g.inputType) (horizon : Nat) :
    (runPrefix g input horizon).length = horizon := by simp [runPrefix]

theorem prefix_consistency (g : Circuit) (input : Nat → Input g.inputType)
    (T U t : Nat) (hT : t < T) (hU : t < U) :
    (runPrefix g input T)[t]'(by simpa [run_prefix_length] using hT) =
    (runPrefix g input U)[t]'(by simpa [run_prefix_length] using hU) := by
  simp [runPrefix]

theorem public_interface (c : Configuration) (ty : BusType) (out : Output c) :
    (publicOutput c ty out).dataWidth = outputWidth c ∧
    (publicOutput c ty out).dataSigned = false ∧
    (publicOutput c ty out).dataBinaryPoint = 0 ∧
    (publicOutput c ty out).overflowWidth = (if c.of then some c.lanes.length else none) ∧
    (publicOutput c ty out).miscWidth = (if c.misc then some ty.miscWidth else none) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_port_partition (c : Configuration) :
    publicInputs c = [("din", 1)] ++ (if c.misc then [("misci", 2)] else []) ∧
    publicOutputs c = [("dout", 1)] ++ (if c.of then [("overflow", 2)] else []) ++
      (if c.misc then [("misco", if c.of then 3 else 2)] else []) := ⟨rfl, rfl⟩

theorem executable_source_routing (c : Configuration) (i : LaneIndex c) :
    (sourceRouting c).converterInput i = i ∧
    (sourceRouting c).dataJoinInput i = i ∧
    (sourceRouting c).flagJoinInput i = i := ⟨rfl, rfl, rfl⟩

/-- §9.2 full netlist graph connectivity: covers input/output ports, `debus`, `bussify`,
per-lane converter (`conv_of` vs `conv_xbs`), signed/unsigned overflow flag subgraphs,
`of_bussify`, `overflow`, and `misc` delay paths. Fails compilation under any node or
wire disconnection mutation. -/
theorem source_lane_edges (c : Configuration) (i : LaneIndex c) :
    .din ∈ sourceNodes c ∧ .debus ∈ sourceNodes c ∧
    .bussify ∈ sourceNodes c ∧ .dout ∈ sourceNodes c ∧
    laneConverterNode c i.val ∈ sourceNodes c ∧
    (⟨.din, 1⟩, ⟨.debus, 1⟩) ∈ sourceEdges c ∧
    (⟨.bussify, 1⟩, ⟨.dout, 1⟩) ∈ sourceEdges c ∧
    (⟨.debus, i.val + 1⟩, ⟨laneConverterNode c i.val, 1⟩) ∈ sourceEdges c ∧
    (⟨laneConverterNode c i.val, 1⟩, ⟨.bussify, i.val + 1⟩) ∈ sourceEdges c ∧
    (c.of = true → .overflowJoin ∈ sourceNodes c ∧ .overflowOut ∈ sourceNodes c ∧
      (⟨.overflowJoin, 1⟩, ⟨.overflowOut, 1⟩) ∈ sourceEdges c ∧
      (if (laneAt c i).usesConvertOf then
        (⟨.convOf i.val, 2⟩, ⟨.overflowJoin, i.val + 1⟩) ∈ sourceEdges c
      else
        .unsignedNonzero i.val ∈ sourceNodes c ∧
        (⟨.unsignedNonzero i.val, 1⟩, ⟨.overflowJoin, i.val + 1⟩) ∈ sourceEdges c)) ∧
    (c.misc = true → .miscIn ∈ sourceNodes c ∧ .miscDelay ∈ sourceNodes c ∧
      .miscOut ∈ sourceNodes c ∧
      (⟨.miscIn, 1⟩, ⟨.miscDelay, 1⟩) ∈ sourceEdges c ∧
      (⟨.miscDelay, 1⟩, ⟨.miscOut, 1⟩) ∈ sourceEdges c) := by
  have hget : c.lanes[i.val]? = some (laneAt c i) := by
    simp [laneAt]
  refine ⟨by simp [sourceNodes], by simp [sourceNodes], by simp [sourceNodes],
    by simp [sourceNodes], ?_, by simp [sourceEdges], by simp [sourceEdges], ?_, ?_, ?_, ?_⟩
  · simp only [sourceNodes, List.mem_append, List.mem_flatMap, List.mem_range]
    left; left; left; left; left; left; right
    refine ⟨i.val, i.isLt, ?_⟩
    unfold laneConverterNode
    rw [hget]
    cases hc : c.of <;> cases hrt : (laneAt c i).usesConvertOf <;> simp [hc, hrt]
  · simp only [sourceEdges, List.mem_append, List.mem_flatMap, List.mem_range]
    left; left; right
    exact ⟨i.val, i.isLt, by simp⟩
  · simp only [sourceEdges, List.mem_append, List.mem_flatMap, List.mem_range]
    left; left; right
    exact ⟨i.val, i.isLt, by simp⟩
  · intro hof
    refine ⟨by simp [sourceNodes, hof], by simp [sourceNodes, hof], by simp [sourceEdges, hof], ?_⟩
    cases hrt : (laneAt c i).usesConvertOf with
    | true =>
        simp only [ite_true, sourceEdges, List.mem_append, List.mem_flatMap, List.mem_range]
        left; left; right
        refine ⟨i.val, i.isLt, ?_⟩
        rw [hget]
        simp [hof, hrt]
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        constructor
        · simp only [sourceNodes, List.mem_append, List.mem_flatMap, List.mem_range]
          left; left; left; left; left; left; right
          refine ⟨i.val, i.isLt, ?_⟩
          rw [hget]
          simp [hof, hrt]
        · simp only [sourceEdges, List.mem_append, List.mem_flatMap, List.mem_range]
          left; left; right
          refine ⟨i.val, i.isLt, ?_⟩
          rw [hget]
          simp [hof, hrt, laneUnsignedOverflowEdges]
  · intro hmisc
    refine ⟨by simp [sourceNodes, hmisc], by simp [sourceNodes, hmisc],
      by simp [sourceNodes, hmisc], by simp [sourceEdges, hmisc], by simp [sourceEdges, hmisc]⟩

def zeroInput (ty : BusType) : Input ty := ⟨zeroBusWord ty.width, zeroBusWord ty.miscWidth⟩

theorem zero_lane_productive (c : Configuration) (ty : BusType) (event : Nat)
    (i : LaneIndex c) :
    ((outputAt (sourceCircuit c ty) (fun _ => zeroInput ty)
      (event + c.latency)).data i).value = some 0 := by
  rw [data_output_exact]
  have h : c.latency ≤ event + c.latency := by omega
  simp [h, convertedLane, sourceCircuit, sourceRouting, sliceLane, zeroInput,
    zeroBusWord, inputInteger_zero, laneConversion_zero]

theorem generate_exact (c : Configuration) (ty : BusType) :
    generate c ty = some (sourceCircuit c ty) ↔ Valid c ∧ inputWidth c ≤ ty.width := by
  unfold generate
  split <;> simp_all

theorem generate_rejected (c : Configuration) (ty : BusType) :
    generate c ty = none ↔ ¬ (Valid c ∧ inputWidth c ≤ ty.width) := by
  unfold generate
  split <;> simp_all

theorem generated_contract (c : Configuration) (ty : BusType) (g : Circuit)
    (hg : generate c ty = some g) (input : Nat → Input g.inputType) (time : Nat) :
    SampleContract g.configuration g.inputType input time (outputAt g input time) := by
  unfold generate at hg
  split at hg
  next h =>
    have he : sourceCircuit c ty = g := Option.some.inj hg
    subst g
    exact complete_contract c ty h.1 input time
  next h => simp at hg

theorem family_contract (c : Configuration) (hc : Valid c) (ty : BusType)
    (hw : inputWidth c ≤ ty.width) (input : Nat → Input ty) :
    generate c ty = some (sourceCircuit c ty) ∧
    (∀ time, SampleContract c ty input time (outputAt (sourceCircuit c ty) input time)) ∧
    (∀ time (i : LaneIndex c) (cell : Fin c.latency),
      (stateAt (sourceCircuit c ty) input time).data i cell =
        if time + cell.val < c.latency then initialData else
          convertedLane (sourceCircuit c ty) i (time + cell.val - c.latency)
            (input (time + cell.val - c.latency))) ∧
    (∀ time event (i : LaneIndex c),
      ((outputAt (sourceCircuit c ty) input time).data i).origin = some event ↔
        time = event + c.latency) ∧
    (∀ horizon, (runPrefix (sourceCircuit c ty) input horizon).length = horizon) := by
  exact ⟨(generate_exact c ty).mpr ⟨hc, hw⟩,
    complete_contract c ty hc input,
    data_state_cell c ty input,
    fun time event i => event_iff_delivery_time c ty input time event i,
    run_prefix_length (sourceCircuit c ty) input⟩

def StateCellContract (c : Configuration) (ty : BusType)
    (input : Nat → Input ty) (time cell : Nat) (i : LaneIndex c) (value : DataToken) : Prop :=
  if time + cell < c.latency then value.value = some 0 ∧ value.origin = none
  else LaneEventContract c ty (time + cell - c.latency)
    (input (time + cell - c.latency)) i value

theorem state_contract (c : Configuration) (hc : Valid c) (ty : BusType)
    (input : Nat → Input ty) (time : Nat) (i : LaneIndex c) (cell : Fin c.latency) :
    StateCellContract c ty input time cell.val i
      ((stateAt (sourceCircuit c ty) input time).data i cell) := by
  rw [data_state_cell]
  unfold StateCellContract
  split
  next h => exact ⟨rfl, rfl⟩
  next h => exact converted_lane_contract c ty _ _ i (valid_output_widths c hc i)

theorem raw_generated_contract (r : RawConfiguration) (c : Configuration)
    (hr : r.resolve = .ok (.circuit c)) (ty : BusType)
    (hw : inputWidth c ≤ ty.width) (input : Nat → Input ty) (time : Nat) :
    generate c ty = some (sourceCircuit c ty) ∧
    SampleContract c ty input time (outputAt (sourceCircuit c ty) input time) := by
  have hc := RawConfiguration.resolve_valid r c hr
  exact ⟨(generate_exact c ty).mpr ⟨hc, hw⟩,
    complete_contract c ty hc input time⟩

def resolvedPublicPorts : Resolution → List (String × Nat) × List (String × Nat)
  | .empty => ([], [])
  | .circuit c => (publicInputs c, publicOutputs c)

theorem empty_configuration_has_no_ports : resolvedPublicPorts .empty = ([], []) := rfl

end Casper.BusConvertFamily

namespace Casper.BusConvertFamily
namespace Simulink
open Casper.Simulink Casper.HW

variable (c : Configuration) (ty : BusType)

def miscTy : Ty :=
  ⟨ty.miscWidth, if ty.miscArithmetic == .signed then .signed else .unsigned,
    ty.miscBinaryPoint, ty.miscArithmetic == .boolean⟩

def inputs : Ports :=
  join (single (packed ty.width)) (bus (Fin c.misc.toNat) (miscTy ty))

def outputs : Ports :=
  join (single (packed (outputWidth c)))
    (join (bus (Fin c.of.toNat) (packed c.lanes.length)) (bus (Fin c.misc.toNat) (miscTy ty)))

def encode (x : Stream (inputs c ty)) (t : Nat) : Input ty :=
  ⟨((x t).data (.inl ())).toFin, if h : 0 < c.misc.toNat then
    ((x t).data (.inr ⟨0, h⟩)).toFin else zeroBusWord ty.miscWidth⟩

def decode (x : Stream (inputs c ty)) (out : Output c) : PortFrame (outputs c ty) :=
  let y := publicOutput c ty out
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun _ => y.data.getD 0)
    (Sum.elim (fun _ => y.overflow.getD 0) (fun _ => y.misc.getD 0)) i),
    if h : 0 < c.lanes.length then
      ((out.data ⟨0, h⟩).origin.map (pulses x)).getD false else false⟩

def block : SimulinkBlock (inputs c ty) (outputs c ty) :=
  ⟨fun x t => decode c ty x (outputAt (sourceCircuit c ty) (encode c ty x) t)⟩

theorem spec (hc : Valid c) (hw : inputWidth c ≤ ty.width)
    (x : Stream (inputs c ty)) (t : Nat) :
    ∃ out, SampleContract c ty (encode c ty x) t out ∧
      (block c ty).run x t = decode c ty x out :=
  ⟨_, (family_contract c hc ty hw (encode c ty x)).2.1 t, rfl⟩

theorem sync (hc : Valid c) : SyncContract (block c ty) c.latency := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  have h := List.length_pos_iff.mpr hc.1
  simp only [pulses, block, PortFrame.sync, outputs, join, single, bus, Bool.true_and,
    decode, dite_eq_left h, output_event, shift]
  split <;> rfl

end Simulink
end Casper.BusConvertFamily
