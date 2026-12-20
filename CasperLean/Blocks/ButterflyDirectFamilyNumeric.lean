import CasperLean.Blocks.BusConvertConfiguration

/-! Exact fixed-point conversion and the independent post-round flag circuit.
MSB-first field extraction is the declared represented interface convention.
The arithmetic uses the accepted integer quantizer; its independent relational
contract includes scaling, ties, wrapping, saturation and numeric errors. -/
namespace Casper.ButterflyDirectFamily

structure PackedWord where
  width : Nat
  bits : Nat
  deriving DecidableEq, Repr

def sliceComponent (input : PackedWord) (offset width : Nat) : Nat :=
  (input.bits / 2 ^ (input.width - offset - width)) % 2 ^ width

def componentValues (input : PackedWord) : Nat →
    List BusConvertFamily.LaneConfig → List (Nat × Option Nat)
  | _, [] => []
  | offset, lane :: rest =>
    (lane.nOut, BusConvertFamily.laneConversion lane.requestedTypeOut lane.quantization lane.overflow
      lane.nOut lane.bpIn lane.bpOut
      (BusConvertFamily.inputInteger lane.inputArithmetic lane.nIn
        (sliceComponent input offset lane.nIn))) ::
      componentValues input (offset + lane.nIn) rest

def componentFlags (input : PackedWord) : Nat →
    List BusConvertFamily.LaneConfig → List Bool
  | _, [] => []
  | offset, lane :: rest =>
    BusConvertFamily.laneOverflowFlag lane.requestedTypeOut lane.inputArithmetic
      lane.quantization lane.nIn lane.nOut lane.bpIn lane.bpOut
      (sliceComponent input offset lane.nIn) ::
      componentFlags input (offset + lane.nIn) rest

def assembleConverted (fields : List (Nat × Option Nat)) : Option PackedWord :=
  (BusConvertFamily.gatherFields fields).map fun words =>
    ⟨BusConvertFamily.packedWidth words, BusConvertFamily.packWords words⟩

structure ConversionObservation where
  data : Option PackedWord
  flags : List Bool
  deriving DecidableEq, Repr

def numericConvert (c : BusConvertFamily.Configuration) (input : PackedWord) :
    ConversionObservation :=
  ⟨assembleConverted (componentValues input 0 c.lanes),
   if c.of then componentFlags input 0 c.lanes else []⟩

/-- Independent numerical and bit-position relation, component by component.
It never calls componentValues, componentFlags or numericConvert. -/
inductive ComponentsContract (input : PackedWord) : Nat →
    List BusConvertFamily.LaneConfig → List (Nat × Option Nat) → List Bool → Prop
  | nil (offset) : ComponentsContract input offset [] [] []
  | cons (offset : Nat) (lane : BusConvertFamily.LaneConfig)
      (rest : List BusConvertFamily.LaneConfig) (value : Option Nat)
      (values : List (Nat × Option Nat)) (flag : Bool) (flags : List Bool)
      (numeric : BusConvertFamily.LaneConversionContract lane.requestedTypeOut lane.quantization lane.overflow
        lane.nOut lane.bpIn lane.bpOut
        (BusConvertFamily.inputInteger lane.inputArithmetic lane.nIn
          ((input.bits / 2 ^ (input.width - offset - lane.nIn)) % 2 ^ lane.nIn)) value)
      (overflow : BusConvertFamily.LaneOverflowFlagContract lane.requestedTypeOut lane.inputArithmetic
        lane.quantization lane.nIn lane.nOut lane.bpIn lane.bpOut
        ((input.bits / 2 ^ (input.width - offset - lane.nIn)) % 2 ^ lane.nIn) flag)
      (tail : ComponentsContract input (offset + lane.nIn) rest values flags) :
      ComponentsContract input offset (lane :: rest) ((lane.nOut, value) :: values)
        (flag :: flags)

def ConversionContract (c : BusConvertFamily.Configuration) (input : PackedWord)
    (out : ConversionObservation) : Prop :=
  ∃ fields flags, ComponentsContract input 0 c.lanes fields flags ∧
    out.data = assembleConverted fields ∧ out.flags = if c.of then flags else []

theorem components_contract (input : PackedWord) (offset : Nat)
    (lanes : List BusConvertFamily.LaneConfig)
    (valid : ∀ lane ∈ lanes, lane.Valid) :
    ComponentsContract input offset lanes
      (componentValues input offset lanes) (componentFlags input offset lanes) := by
  induction lanes generalizing offset with
  | nil => exact .nil offset
  | cons lane rest ih =>
    refine .cons offset lane rest _ _ _ _ ?_ ?_ ?_
    · exact BusConvertFamily.laneConversion_contract _ _ _ _ (valid lane (by simp)).2.1 _ _ _
    · obtain ⟨hi, ho, hb, ht⟩ := valid lane (by simp)
      exact BusConvertFamily.laneOverflowFlag_contract _ _ _ _ _ _ _ _ hi ho hb ht
        (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    · apply ih
      intro l hl
      exact valid l (List.mem_cons_of_mem _ hl)

theorem numericConvert_contract (c : BusConvertFamily.Configuration)
    (valid : BusConvertFamily.Valid c) (input : PackedWord) :
    ConversionContract c input (numericConvert c input) := by
  refine ⟨_, _, components_contract input 0 c.lanes ?_, rfl, rfl⟩
  intro lane hl
  exact (valid.2.2 lane hl).1


theorem component_flag_at (input : PackedWord) (offset : Nat)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) :
    (componentFlags input offset (pre ++ l :: post))[pre.length]? =
      some (BusConvertFamily.laneOverflowFlag l.requestedTypeOut l.inputArithmetic
        l.quantization l.nIn l.nOut l.bpIn l.bpOut
        (sliceComponent input (offset + (pre.map (·.nIn)).sum) l.nIn)) := by
  induction pre generalizing offset with
  | nil => simp [componentFlags]
  | cons a pre ih => simp [componentFlags, ih, Nat.add_assoc]

/-- CASPER-008. At every position in the actual packed flag vector the
signed detector compares the requantized integer, including its carry, against
the destination range before wrapping, saturation or an Error result. -/
theorem signed_flag_after_rounding (c : BusConvertFamily.Configuration)
    (valid : BusConvertFamily.Valid c) (enabled : c.of = true) (input : PackedWord)
    (pre : List BusConvertFamily.LaneConfig) (l : BusConvertFamily.LaneConfig)
    (post : List BusConvertFamily.LaneConfig) (layout : c.lanes = pre ++ l :: post)
    (signed : l.requestedTypeOut = true) :
    (numericConvert c input).flags[pre.length]? = some true ↔
      ¬ ComplexConvert.InSignedRange l.nOut
        (ComplexConvert.requantize l.quantization
          (BusConvertFamily.inputInteger l.inputArithmetic l.nIn
            (sliceComponent input (pre.map (·.nIn)).sum l.nIn)) l.bpIn l.bpOut) := by
  have hv := (valid.2.2 l (by simp [layout])).1
  simp only [numericConvert, enabled, ite_true, layout, component_flag_at, Nat.zero_add,
    Option.some.injEq, signed]
  exact BusConvertFamily.laneOverflowFlag_contract true l.inputArithmetic _ _ _ _ _ _
    hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 (Nat.mod_lt _ (Nat.pow_pos (by decide)))

theorem component_widths (input : PackedWord) (offset : Nat)
    (lanes : List BusConvertFamily.LaneConfig) :
    (componentValues input offset lanes).map Prod.fst = lanes.map (·.nOut) := by
  induction lanes generalizing offset with
  | nil => rfl
  | cons lane rest ih => simp [componentValues, ih]

theorem component_flags_length (input : PackedWord) (offset : Nat)
    (lanes : List BusConvertFamily.LaneConfig) :
    (componentFlags input offset lanes).length = lanes.length := by
  induction lanes generalizing offset with
  | nil => rfl
  | cons lane rest ih => simp [componentFlags, ih]

theorem component_values_bounded (input : PackedWord) (offset : Nat)
    (lanes : List BusConvertFamily.LaneConfig) :
    BusConvertFamily.PresentFieldsValid (componentValues input offset lanes) := by
  induction lanes generalizing offset with
  | nil => intro w v h; simp [componentValues] at h
  | cons lane rest ih =>
    intro w v h
    simp only [componentValues, List.mem_cons] at h
    rcases h with h | h
    · have hw : w = lane.nOut := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      subst w
      exact BusConvertFamily.laneConversion_some_bound _ _ _ _ _ _ _ _ hv.symm
    · exact ih (offset + lane.nIn) w v h

theorem converted_word_bound (c : BusConvertFamily.Configuration) (input out : PackedWord)
    (h : (numericConvert c input).data = some out) : out.bits < 2 ^ out.width := by
  unfold numericConvert assembleConverted at h
  dsimp at h
  cases hg : BusConvertFamily.gatherFields (componentValues input 0 c.lanes) with
  | none => simp [hg] at h
  | some words =>
    have he : (⟨BusConvertFamily.packedWidth words,
      BusConvertFamily.packWords words⟩ : PackedWord) = out := by simpa [hg] using h
    subst out
    exact BusConvertFamily.gatherFields_pack_bound _ words
      (component_values_bounded input 0 c.lanes) hg

theorem converted_word_width (c : BusConvertFamily.Configuration) (input out : PackedWord)
    (h : (numericConvert c input).data = some out) :
    out.width = (c.lanes.map (·.nOut)).sum := by
  unfold numericConvert assembleConverted at h
  dsimp at h
  cases hg : BusConvertFamily.gatherFields (componentValues input 0 c.lanes) with
  | none => simp [hg] at h
  | some words =>
    have he : (⟨BusConvertFamily.packedWidth words,
      BusConvertFamily.packWords words⟩ : PackedWord) = out := by simpa [hg] using h
    subst out
    rw [BusConvertFamily.packedWidth_eq_sum,
      BusConvertFamily.gatherFields_widths _ words hg, component_widths]

/-- The source munge puts the two real/imag flag pairs for lane i together.
bus_relational then compares this four-bit group with zero. -/
def overflowLane (lanes : Nat) (flags : List Bool) (i : Nat) : Bool :=
  flags.getD (2 * i) false || flags.getD (2 * i + 1) false ||
  flags.getD (2 * lanes + 2 * i) false || flags.getD (2 * lanes + 2 * i + 1) false

def aggregateFlags (lanes : Nat) (flags : List Bool) : List Bool :=
  (List.range lanes).map (overflowLane lanes flags)

theorem overflow_lane_contract (lanes : Nat) (flags : List Bool) (i : Nat) :
    overflowLane lanes flags i = true ↔
      flags.getD (2 * i) false = true ∨ flags.getD (2 * i + 1) false = true ∨
      flags.getD (2 * lanes + 2 * i) false = true ∨
      flags.getD (2 * lanes + 2 * i + 1) false = true := by
  simp [overflowLane, or_assoc]

theorem aggregate_flags_shape (lanes : Nat) (flags : List Bool) :
    (aggregateFlags lanes flags).length = lanes := by simp [aggregateFlags]

end Casper.ButterflyDirectFamily
