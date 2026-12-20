import Std

/-! Resolved integer mask parameters for SID 928 of the pinned correlator library.
The output-space failure is a hard mask error. Raw MATLAB expressions and vendor dimensional legality are
separate correspondence boundaries. In particular negative n_bits is retained
whenever the resolved signed lane width remains positive. -/

namespace Casper.Blocks.XengDescramble4Ant

inductive Demux where
  | one | two | four | eight
  deriving DecidableEq, Repr

def Demux.factor : Demux → Nat
  | .one => 1
  | .two => 2
  | .four => 4
  | .eight => 8

def Demux.ofInt (d : Int) : Option Demux :=
  if d = 1 then some .one else
  if d = 2 then some .two else
  if d = 4 then some .four else
  if d = 8 then some .eight else none

theorem demux_factor_positive (d : Demux) : 0 < d.factor := by
  cases d <;> decide

theorem demux_exhaustive (d : Demux) :
    d.factor = 1 ∨ d.factor = 2 ∨ d.factor = 4 ∨ d.factor = 8 := by
  cases d <;> simp [Demux.factor]

theorem demux_resolve_roundtrip (d : Demux) : Demux.ofInt d.factor = some d := by
  cases d <;> decide

theorem demux_resolve_exists (n : Int) :
    (∃ d, Demux.ofInt n = some d) ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  simp only [Demux.ofInt]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

/-- Integer ceiling of the base-two logarithm, with value zero at zero.
The two bound theorems identify the mathematical ceil(log2 n) for n>0. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else ceilLog2 ((n + 1) / 2) + 1
termination_by n
decreasing_by omega

theorem ceilLog2_bounds (n : Nat) :
    n ≤ 2 ^ ceilLog2 n ∧ (ceilLog2 n = 0 ∨ 2 ^ (ceilLog2 n - 1) < n) := by
  refine Nat.strongRecOn n ?_
  intro n ih
  rw [ceilLog2]
  split
  · rename_i hn
    simp [hn]
  · rename_i hn
    have hsmall : (n + 1) / 2 < n := by omega
    obtain ⟨hu, hl⟩ := ih ((n + 1) / 2) hsmall
    constructor
    · simp only [Nat.pow_succ]
      omega
    · right
      simp only [Nat.add_sub_cancel]
      by_cases hz : ceilLog2 ((n + 1) / 2) = 0
      · simp only [hz, Nat.pow_zero]
        omega
      · have hlow : 2 ^ (ceilLog2 ((n + 1) / 2) - 1) < (n + 1) / 2 := by
          rcases hl with hl | hl
          · exact False.elim (hz hl)
          · exact hl
        have he : ceilLog2 ((n + 1) / 2) =
            (ceilLog2 ((n + 1) / 2) - 1) + 1 := by omega
        have hp : 2 ^ ceilLog2 ((n + 1) / 2) =
            2 ^ (ceilLog2 ((n + 1) / 2) - 1) * 2 := by
          conv => lhs; rw [he]
          rw [Nat.pow_succ]
        omega

theorem ceilLog2_cover (n : Nat) : n ≤ 2 ^ ceilLog2 n := (ceilLog2_bounds n).1

structure RawConfig where
  nBits : Int
  accLen : Int
  demux : Int
  deriving DecidableEq, Repr

def resolvedLaneWidth (n : Int) (a : Nat) : Int := 2 * n + ((if a ≤ 1 then 0 else (a - 1).log2 + 1 : Nat) : Int) + 1

theorem floor_log2_bounds (a : Nat) (ha : 0 < a) :
    2 ^ a.log2 ≤ a ∧ a < 2 ^ (a.log2 + 1) := by
  revert ha
  refine Nat.strongRecOn a ?_
  intro a ih ha
  rw [Nat.log2_def]
  split
  · rename_i htwo
    have hs : a / 2 < a := by omega
    have hp : 0 < a / 2 := by omega
    obtain ⟨hl, hu⟩ := ih (a / 2) hs hp
    simp only [Nat.pow_succ]
    omega
  · simp only [Nat.pow_zero, Nat.zero_add, Nat.pow_one]
    omega

/-- A resolved model configuration. These are numerical domain conditions,
not hardware vendor certification or assumptions about output behavior. -/
structure Config where
  nBits : Int
  accLen : Nat
  demux : Demux
  accLen_pos : 0 < accLen
  width_pos : 0 < resolvedLaneWidth nBits accLen

def Config.laneBits (c : Config) : Nat := (resolvedLaneWidth c.nBits c.accLen).toNat
def Config.paddedBits (c : Config) : Nat := 2 ^ ceilLog2 c.laneBits
def Config.binaryPoint (c : Config) : Int := 2 * (c.nBits - 1)
def Config.groupLanes (c : Config) : Nat := 8 / c.demux.factor
def Config.inputBits (c : Config) : Nat := 8 * c.laneBits
def Config.writeBits (c : Config) : Nat := 8 * c.paddedBits
def Config.readBits (c : Config) : Nat := c.groupLanes * c.paddedBits
def Config.shipDelay (c : Config) : Nat := c.accLen / (3 * c.demux.factor) - 1
def Config.shipCount (c : Config) : Nat :=
  if c.shipDelay = 0 then 10 * c.demux.factor - 1 else 10 * c.demux.factor
def Config.timerBits (c : Config) : Nat := max 1 (ceilLog2 (c.shipDelay + 1))
def Config.readAddressBits (c : Config) : Nat := ceilLog2 (c.shipCount + 1)
def Config.pulseLength (c : Config) : Nat := 2 * c.accLen
def Config.pulseBits (c : Config) : Nat := ceilLog2 (c.pulseLength + 1)
def Config.insufficientSpace (c : Config) : Bool := decide (c.accLen < 3 * c.demux.factor)
def Config.pulseDialog (c : Config) : Bool := decide (c.pulseLength < 3)

/-- The signed mask calculation precedes the natural-number reader model. -/
def rawShipDelay (r : RawConfig) : Int := r.accLen / (3 * r.demux) - 1

theorem signed_delay_negative_iff (c : Config) :
    rawShipDelay ⟨c.nBits, c.accLen, c.demux.factor⟩ < 0 ↔ c.insufficientSpace = true := by
  cases hd : c.demux <;>
    simp only [rawShipDelay, Config.insufficientSpace, hd, Demux.factor, decide_eq_true_eq] <;>
    omega

def resolveIntegerConfig (r : RawConfig) : Option Config :=
  if rawShipDelay r < 0 then none
  else if ha : 0 < r.accLen then
    if hw : 0 < resolvedLaneWidth r.nBits r.accLen.toNat then
      match Demux.ofInt r.demux with
      | none => none
      | some d => some ⟨r.nBits, r.accLen.toNat, d, by omega, hw⟩
    else none
  else none

theorem resolved_integer_partition (r : RawConfig) :
    (∃ c, resolveIntegerConfig r = some c) ↔
      0 ≤ rawShipDelay r ∧ 0 < r.accLen ∧ 0 < resolvedLaneWidth r.nBits r.accLen.toNat ∧
      (r.demux = 1 ∨ r.demux = 2 ∨ r.demux = 4 ∨ r.demux = 8) := by
  unfold resolveIntegerConfig
  split
  · simp_all <;> omega
  rename_i hship
  simp only [Int.not_lt.mp hship, true_and]
  split
  · rename_i ha
    split
    · rename_i hw
      cases hd : Demux.ofInt r.demux with
      | none =>
        have hn : ¬ (r.demux = 1 ∨ r.demux = 2 ∨ r.demux = 4 ∨ r.demux = 8) := by
          intro h
          obtain ⟨d, he⟩ := (demux_resolve_exists r.demux).2 h
          rw [hd] at he
          cases he
        simp [ha, hw, hn]
      | some d =>
        have hm := (demux_resolve_exists r.demux).1 ⟨d, hd⟩
        simp [ha, hw, hm]
    · simp_all <;> omega
  · simp_all <;> omega

theorem nonpositive_accumulation_unresolved (r : RawConfig) (h : r.accLen ≤ 0) :
    resolveIntegerConfig r = none := by simp [resolveIntegerConfig, show ¬ 0 < r.accLen by omega]

theorem nonpositive_lane_width_unresolved (r : RawConfig)
    (h : resolvedLaneWidth r.nBits r.accLen.toNat ≤ 0) :
    resolveIntegerConfig r = none := by
  simp [resolveIntegerConfig, show ¬ 0 < resolvedLaneWidth r.nBits r.accLen.toNat by omega]

theorem unsupported_demux_unresolved (r : RawConfig)
    (h : r.demux ≠ 1 ∧ r.demux ≠ 2 ∧ r.demux ≠ 4 ∧ r.demux ≠ 8) :
    resolveIntegerConfig r = none := by simp [resolveIntegerConfig, Demux.ofInt, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem lane_width_positive (c : Config) : 0 < c.laneBits := by
  have := c.width_pos
  simp only [Config.laneBits]
  omega

theorem padded_width_covers (c : Config) : c.laneBits ≤ c.paddedBits :=
  ceilLog2_cover c.laneBits

theorem padded_width_positive (c : Config) : 0 < c.paddedBits := by
  have := lane_width_positive c
  have := padded_width_covers c
  omega

theorem group_lanes_positive (c : Config) : 0 < c.groupLanes := by
  cases hd : c.demux <;> simp [Config.groupLanes, hd, Demux.factor]

theorem demux_preserves_width (c : Config) : c.readBits * c.demux.factor = c.writeBits := by
  cases hd : c.demux <;>
    simp [Config.readBits, Config.groupLanes, Config.writeBits, hd, Demux.factor] <;> omega

theorem negative_delay_rejected (r : RawConfig) (h : rawShipDelay r < 0) :
    resolveIntegerConfig r = none := by simp [resolveIntegerConfig, h]

theorem shipping_configuration_partition (c : Config) :
    c.insufficientSpace = true ∨
    (3 * c.demux.factor ≤ c.accLen ∧
      ((c.shipDelay = 0 ∧ c.shipCount = 10 * c.demux.factor - 1) ∨
       (0 < c.shipDelay ∧ c.shipCount = 10 * c.demux.factor))) := by
  by_cases h : c.accLen < 3 * c.demux.factor
  · exact Or.inl (by simp [Config.insufficientSpace, h])
  right
  refine ⟨by omega, ?_⟩
  by_cases hz : c.shipDelay = 0
  · exact Or.inl ⟨hz, by simp [Config.shipCount, hz]⟩
  · exact Or.inr ⟨by omega, by simp [Config.shipCount, hz]⟩

theorem shipping_delay_zero_iff (c : Config) :
    c.shipDelay = 0 ↔ c.accLen < 6 * c.demux.factor := by
  cases hd : c.demux <;> simp only [Config.shipDelay, hd, Demux.factor] <;> omega

theorem standalone_capacity_boundary :
    resolveIntegerConfig ⟨8, 4, 2⟩ = none ∧ resolveIntegerConfig ⟨8, 5, 2⟩ = none ∧
    ∃ c, resolveIntegerConfig ⟨8, 6, 2⟩ = some c ∧ c.shipDelay = 0 ∧ c.shipCount = 19 :=
  ⟨rfl, rfl, ⟨8, 6, .two, by decide, by decide⟩, rfl, rfl, rfl⟩

theorem timer_width_covers (c : Config) : c.shipDelay < 2 ^ c.timerBits := by
  have hc := ceilLog2_cover (c.shipDelay + 1)
  cases he : ceilLog2 (c.shipDelay + 1) with
  | zero =>
    simp only [he, Nat.pow_zero] at hc
    simp [Config.timerBits, he]
    omega
  | succ n =>
    have hm : max 1 (n + 1) = n + 1 := by omega
    simp only [he] at hc
    simp only [Config.timerBits, he, hm]
    omega

theorem read_counter_width_covers (c : Config) :
    c.shipCount < 2 ^ c.readAddressBits := by
  have hc := ceilLog2_cover (c.shipCount + 1)
  exact Nat.lt_of_succ_le hc

theorem pulse_counter_width_covers (c : Config) :
    c.pulseLength < 2 ^ c.pulseBits := by
  have hc := ceilLog2_cover (c.pulseLength + 1)
  exact Nat.lt_of_succ_le hc

/-- Parameterized witnesses include arbitrarily large positive accumulation
lengths and every supported demux mode. -/
def usefulConfig (n a : Nat) (ha : 0 < a) (d : Demux) : Config :=
  ⟨(n + 1 : Nat), a, d, ha, by simp only [resolvedLaneWidth]; omega⟩

theorem useful_configuration_exists (n a : Nat) (ha : 0 < a) (d : Demux) :
    (usefulConfig n a ha d).accLen = a ∧
    (usefulConfig n a ha d).demux = d ∧
    (usefulConfig n a ha d).laneBits > 0 := by
  exact ⟨rfl, rfl, lane_width_positive _⟩

def defaultConfig : Config := ⟨8, 256, .one, by decide, by decide⟩

theorem mask_defaults :
    defaultConfig.laneBits = 25 ∧ defaultConfig.paddedBits = 32 ∧
    defaultConfig.binaryPoint = 14 ∧ defaultConfig.shipDelay = 84 ∧
    defaultConfig.shipCount = 10 ∧ defaultConfig.readBits = 256 := by
  have hq : defaultConfig.laneBits = 25 := by decide
  have hw : defaultConfig.paddedBits = 32 := by
    simp [Config.paddedBits, hq, ceilLog2]
  refine ⟨hq, hw, by decide, by decide, by decide, ?_⟩
  change 8 * defaultConfig.paddedBits = 256
  rw [hw]

theorem one_accumulation_rejected : resolveIntegerConfig ⟨8, 1, 8⟩ = none := rfl

theorem negative_input_width_is_not_silently_discarded :
    ∃ c, resolveIntegerConfig ⟨-1, 8, 1⟩ = some c ∧ c.laneBits = 2 := by
  refine ⟨⟨-1, 8, .one, by decide, by decide⟩, ?_⟩
  constructor
  · rfl
  · decide

end Casper.Blocks.XengDescramble4Ant
