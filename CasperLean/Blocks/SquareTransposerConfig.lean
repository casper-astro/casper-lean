import Std

/-!
# Resolved configuration and source drawing of `square_transposer`

The source is `xzackli/mlib_devel` at
`6989d899ee09873333fdad1b6c182869bcfa027f`,
`casper_library/square_transposer_init.m` and the SID 6 mask in
`casper_library/casper_library_reorder.slx`.

`nInputs` is an integer exponent, not a lane count. The redraw path rejects
negative values before deleting lines, accepts zero as an empty drawing, and
draws `2^n` lanes for positive `n`. A raw MATLAB expression, a fractional or
non-finite number, a malformed checkbox value, an arbitrary old drawing, and
vendor primitive validation are outside this resolved adapter.

The child formats one-based decimal coordinates separated by an underscore.
The separator cannot occur inside either coordinate.
-/

namespace Casper.Blocks.SquareTransposer

/-- Resolved public mask arguments; `async` denotes exactly checkbox on/off. -/
structure Parameters where
  nInputs : Int
  async : Bool
  deriving DecidableEq, Repr

/-- Values saved in the pinned library mask, whose child system is empty. -/
def maskDefaults : Parameters := ⟨0, false⟩

/-- Fallbacks in the initializer, used only when the explicit argument is absent. -/
def initializerDefaults : Parameters := ⟨1, true⟩

/-- Result of the resolved redraw decision, before vendor execution. -/
inductive DrawResult where
  | rejected
  | empty
  | populated (logLanes : Nat) (async : Bool)
  deriving DecidableEq, Repr

def resolve (p : Parameters) : DrawResult :=
  if p.nInputs < 0 then .rejected
  else if p.nInputs = 0 then .empty
  else .populated p.nInputs.toNat p.async

/-- The source exponent counts selector bits; the actual lane count is a power of two. -/
def laneCount (n : Nat) : Nat := 2 ^ n

theorem laneCount_pos (n : Nat) : 0 < laneCount n := by
  have := Nat.one_le_two_pow (n := n)
  change 0 < 2 ^ n
  omega

theorem laneCount_at_least_two {n : Nat} (hn : 0 < n) : 2 ≤ laneCount n := by
  have hpow : 1 < 2 ^ n := Nat.one_lt_two_pow (n := n) (by omega)
  change 2 ≤ 2 ^ n
  omega

theorem resolve_negative (p : Parameters) (h : p.nInputs < 0) :
    resolve p = .rejected := by
  simp [resolve, h]

theorem resolve_zero (p : Parameters) (h : p.nInputs = 0) :
    resolve p = .empty := by
  simp [resolve, h]

theorem resolve_positive (p : Parameters) (h : 0 < p.nInputs) :
    resolve p = .populated p.nInputs.toNat p.async := by
  simp [resolve, show ¬p.nInputs < 0 by omega, show p.nInputs ≠ 0 by omega]

theorem resolve_rejected_iff (p : Parameters) :
    resolve p = .rejected ↔ p.nInputs < 0 := by
  unfold resolve
  split <;> rename_i h
  · simp [h]
  · split <;> simp_all

theorem resolve_empty_iff (p : Parameters) :
    resolve p = .empty ↔ p.nInputs = 0 := by
  unfold resolve
  split <;> rename_i h
  · have : p.nInputs ≠ 0 := by omega
    simp [this]
  · split <;> simp_all

theorem resolve_populated_iff (p : Parameters) (n : Nat) (a : Bool) :
    resolve p = .populated n a ↔
      0 < n ∧ p.nInputs = (n : Int) ∧ p.async = a := by
  unfold resolve
  split <;> rename_i hneg
  · constructor
    · intro h; cases h
    · intro h; omega
  · split <;> rename_i hzero
    · constructor
      · intro h; cases h
      · intro h; omega
    · constructor
      · intro h
        cases h
        constructor
        · omega
        constructor
        · omega
        · rfl
      · intro h
        have hn : p.nInputs.toNat = n := by omega
        simp [hn, h.2.2]

/-- Exhaustive, disjoint sign partition, including successful empty configurations. -/
theorem configuration_partition (p : Parameters) :
    (p.nInputs < 0 ∧ resolve p = .rejected) ∨
    (p.nInputs = 0 ∧ resolve p = .empty) ∨
    (0 < p.nInputs ∧ resolve p = .populated p.nInputs.toNat p.async) := by
  by_cases hneg : p.nInputs < 0
  · exact Or.inl ⟨hneg, resolve_negative p hneg⟩
  by_cases hzero : p.nInputs = 0
  · exact Or.inr (Or.inl ⟨hzero, resolve_zero p hzero⟩)
  · have hpos : 0 < p.nInputs := by omega
    exact Or.inr (Or.inr ⟨hpos, resolve_positive p hpos⟩)

theorem defaults_differ : maskDefaults ≠ initializerDefaults := by decide

theorem mask_defaults_exact : maskDefaults = ⟨0, false⟩ := rfl

theorem mask_defaults_empty : resolve maskDefaults = .empty := by decide

theorem fallback_defaults_two_lane_async :
    resolve initializerDefaults = .populated 1 true ∧ laneCount 1 = 2 := by decide

/-- Source effects after cache/mask checks and resolved argument retrieval. -/
inductive InitAction where
  | rejectNegative
  | deleteLines
  | cleanBlocks
  | clearAnnotation
  | drawPortsAndChildren
  | setAnnotation
  | saveState
  deriving DecidableEq, Repr

def initializationPlan (p : Parameters) : List InitAction :=
  if p.nInputs < 0 then [.rejectNegative]
  else if p.nInputs = 0 then
    [.deleteLines, .cleanBlocks, .clearAnnotation, .saveState]
  else [.deleteLines, .drawPortsAndChildren, .cleanBlocks, .setAnnotation, .saveState]

theorem rejection_precedes_destructive_clear (p : Parameters) (h : p.nInputs < 0) :
    initializationPlan p = [.rejectNegative] ∧
    InitAction.deleteLines ∉ initializationPlan p := by
  simp [initializationPlan, h]

theorem empty_cleans_before_return (p : Parameters) (h : p.nInputs = 0) :
    initializationPlan p = [.deleteLines, .cleanBlocks, .clearAnnotation, .saveState] := by
  simp [initializationPlan, h]

theorem positive_is_drawn_even_above_ten (n : Nat) (a : Bool) (h : 0 < n) :
    resolve ⟨(n : Int), a⟩ = .populated n a := by
  exact (resolve_populated_iff _ n a).mpr ⟨h, rfl, rfl⟩

structure PublicPort where
  name : String
  number : Nat
  deriving DecidableEq, Repr

def populatedInputPorts (n : Nat) (a : Bool) : List PublicPort :=
  [⟨"sync", 1⟩] ++
    (List.range (laneCount n)).map (fun q => ⟨"in" ++ Nat.repr q, q + 2⟩) ++
    (if a then [⟨"en", laneCount n + 2⟩] else [])

def populatedOutputPorts (n : Nat) (a : Bool) : List PublicPort :=
  [⟨"sync_out", 1⟩] ++
    (List.range (laneCount n)).map (fun q => ⟨"out" ++ Nat.repr q, q + 2⟩) ++
    (if a then [⟨"dvalid", laneCount n + 2⟩] else [])

def populatedPortCount (n : Nat) (a : Bool) : Nat :=
  laneCount n + 1 + if a then 1 else 0

def inputPorts : DrawResult → List PublicPort
  | .populated n a => populatedInputPorts n a
  | _ => []

def outputPorts : DrawResult → List PublicPort
  | .populated n a => populatedOutputPorts n a
  | _ => []

theorem populated_input_port_count (n : Nat) (a : Bool) :
    (populatedInputPorts n a).length = populatedPortCount n a := by
  cases a <;> simp [populatedInputPorts, populatedPortCount, Nat.add_comm]

theorem populated_output_port_count (n : Nat) (a : Bool) :
    (populatedOutputPorts n a).length = populatedPortCount n a := by
  cases a <;> simp [populatedOutputPorts, populatedPortCount, Nat.add_comm]

theorem public_port_counts_equal (r : DrawResult) :
    (inputPorts r).length = (outputPorts r).length := by
  cases r with
  | rejected => rfl
  | empty => rfl
  | populated n a =>
    exact (populated_input_port_count n a).trans (populated_output_port_count n a).symm

theorem zero_has_no_ports (a : Bool) :
    inputPorts (resolve ⟨0, a⟩) = [] ∧ outputPorts (resolve ⟨0, a⟩) = [] := by
  simp [resolve, inputPorts, outputPorts]

theorem positive_public_ports (p : Parameters) (h : 0 < p.nInputs) :
    inputPorts (resolve p) = populatedInputPorts p.nInputs.toNat p.async ∧
    outputPorts (resolve p) = populatedOutputPorts p.nInputs.toNat p.async ∧
    (inputPorts (resolve p)).length = populatedPortCount p.nInputs.toNat p.async ∧
    (outputPorts (resolve p)).length = populatedPortCount p.nInputs.toNat p.async := by
  rw [resolve_positive p h]
  exact ⟨rfl, rfl, populated_input_port_count _ _, populated_output_port_count _ _⟩

/-- Length zero denotes a direct wire; the source omits that delay child. -/
def frontDelay (q : Nat) : Nat := q

/-- Length zero denotes the direct last-lane wire. -/
def backDelay (n q : Nat) : Nat := laneCount n - (q + 1)

/-- Zero-based barrel data-input lane wired from source input lane q. -/
def barrelInputLane (n q : Nat) : Nat := (laneCount n - q) % laneCount n

def barrelInputPort (n q : Nat) : Nat := barrelInputLane n q + 3

def syncDelay (n : Nat) : Nat := laneCount n - 1

def barrelLatency (n : Nat) : Nat := n

theorem front_zero_is_direct : frontDelay 0 = 0 := rfl

theorem back_last_is_direct (n : Nat) : backDelay n (laneCount n - 1) = 0 := by
  have := laneCount_pos n
  simp only [backDelay]
  omega

theorem back_delay_zero_iff (n q : Nat) (hq : q < laneCount n) :
    backDelay n q = 0 ↔ q = laneCount n - 1 := by
  simp only [backDelay]
  omega

theorem delay_balance (n q : Nat) (hq : q < laneCount n) :
    frontDelay q + backDelay n q = laneCount n - 1 := by
  simp only [frontDelay, backDelay]
  omega

theorem barrel_input_lane_bounded (n q : Nat) :
    barrelInputLane n q < laneCount n := by
  exact Nat.mod_lt _ (laneCount_pos n)

theorem barrel_input_lane_zero (n : Nat) : barrelInputLane n 0 = 0 := by
  simp [barrelInputLane]

theorem barrel_input_lane_positive (n q : Nat) (hq : 0 < q) (hqlt : q < laneCount n) :
    barrelInputLane n q = laneCount n - q := by
  exact Nat.mod_eq_of_lt (by omega)

theorem barrel_input_permutation_involutive (n q : Nat) (hq : q < laneCount n) :
    barrelInputLane n (barrelInputLane n q) = q := by
  by_cases hz : q = 0
  · simp [hz, barrel_input_lane_zero]
  · have hpos : 0 < q := by omega
    rw [barrel_input_lane_positive n q hpos hq]
    rw [barrel_input_lane_positive n (laneCount n - q) (by omega) (by omega)]
    omega

theorem barrel_input_permutation_injective (n q r : Nat)
    (hq : q < laneCount n) (hr : r < laneCount n)
    (h : barrelInputLane n q = barrelInputLane n r) : q = r := by
  have := congrArg (barrelInputLane n) h
  simpa only [barrel_input_permutation_involutive n q hq,
    barrel_input_permutation_involutive n r hr] using this

def validMuxLocation (n i j : Nat) : Prop :=
  1 ≤ i ∧ i ≤ laneCount n ∧ 1 ≤ j ∧ j ≤ n

def indexedName (stem : String) (i j : Nat) : String :=
  stem ++ (i.repr ++ "_" ++ j.repr)

def muxName := indexedName "Mux"
def sliceName := indexedName "Slice"

theorem mux_name_format (i j : Nat) :
    muxName i j = "Mux" ++ (i.repr ++ "_" ++ j.repr) := rfl

theorem split_coordinates (a b x y : List Char) (ha : '_' ∉ a) (hb : '_' ∉ b)
    (h : a ++ '_' :: x = b ++ '_' :: y) : a = b ∧ x = y := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons c cs => simp at h; exact (hb (by simp [← h.1])).elim
  | cons c cs ih =>
    cases b with
    | nil => simp at h; exact (ha (by simp [h.1])).elim
    | cons d ds =>
      simp at h ha hb
      obtain ⟨rfl, rfl⟩ := ih ds ha.2 hb.2 h.2
      simp [h.1]

theorem indexed_name_injective (stem : String) (i j k l : Nat)
    (h : indexedName stem i j = indexedName stem k l) : i = k ∧ j = l := by
  have e := congrArg String.toList ((String.append_right_inj stem).mp h)
  simp only [String.toList_append, List.append_assoc] at e
  have h₁ : '_' ∉ i.repr.toList := Nat.toList_repr ▸ Nat.underscore_not_in_toDigits
  have h₂ : '_' ∉ k.repr.toList := Nat.toList_repr ▸ Nat.underscore_not_in_toDigits
  obtain ⟨a, b⟩ := split_coordinates _ _ j.repr.toList l.repr.toList h₁ h₂ e
  exact ⟨Nat.repr_injective (String.toList_inj.mp a), Nat.repr_injective (String.toList_inj.mp b)⟩

theorem mux_names_collision_free_iff (i j k l : Nat) :
    muxName i j = muxName k l ↔ i = k ∧ j = l := by
  constructor
  · exact indexed_name_injective "Mux" i j k l
  · rintro ⟨rfl, rfl⟩; rfl

theorem valid_mux_names_injective (n i j k l : Nat)
    (_ : validMuxLocation n i j) (_ : validMuxLocation n k l)
    (h : muxName i j = muxName k l) : i = k ∧ j = l :=
  (mux_names_collision_free_iff i j k l).mp h

theorem stage_eleven_distinct (n : Nat) (hn : 11 ≤ n) :
    validMuxLocation n 1 11 ∧ validMuxLocation n 2 1 ∧
    muxName 1 11 = "Mux1_11" ∧ muxName 2 1 = "Mux2_1" ∧ muxName 1 11 ≠ muxName 2 1 := by
  have := laneCount_at_least_two (n := n) (by omega)
  refine ⟨?_, ?_, rfl, rfl, by decide⟩ <;> unfold validMuxLocation <;> omega

end Casper.Blocks.SquareTransposer
