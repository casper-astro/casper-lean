import CasperLean.Blocks.BusDualPortRamConfig

/-!
# Configuration and generated structure of bus_single_port_ram (drawing version 6)

Exact entry: `casper_library_bus/bus_single_port_ram`, initializer
`casper_library/bus_single_port_ram_init.m` (drawing version 6) at
`xzackli/mlib_devel@399af2dbf3766648359443b6389f79f72bb1368b`, with its
generated library mask and the helpers `doubles2unsigned.m`,
`bus_expand_init.m`, `bus_replicate_init.m`, `bus_create_init.m` and
`bus_dual_port_ram_init.m` (the banked core of a deep array).

The fixed initializer validates its parameters and never loops forever:

* a parent `same_state` hit preserves the existing drawing before resolution;
* `n_bits(1) == 0` (guarded by `~isempty(n_bits)`) draws nothing;
* an empty initialization matrix or width vector, an outer column mismatch, a
  maximum fanout that is not a finite positive integer, a helper column
  mismatch, a failed or empty translation, and a layout that needs more than
  the Simulink height at 36-bit tiles are all source `error(...)` calls;
* a depth (`riv`) above `max_depth` (2^17 Block RAM words, 2^16 distributed)
  is drawn by `draw_banked_single` as the A port of a private
  `bus_dual_port_ram` core whose B port idles at row zero;
* every other array draws free-running single-port RAMs of
  `ram_depth = max(min_depth, rtiv)` rows (a power of two for distributed
  memory or an asynchronous port), addressed by `row_bits = max(1,
  ceil(log2(rtiv)))` bits, whose writes are qualified by a registered address
  range check and, on an asynchronous port, the registered enable.

`classify` routes every raw parameter set to the outcome the initializer
produces, in source order. Raw parameters keep their invalid cases.
-/

namespace Casper.BusSinglePortRamFamily

inductive MemoryKind where
  | distributed
  | blockRam
  deriving Repr, DecidableEq

inductive Optimization where
  | area
  | speed
  deriving Repr, DecidableEq

inductive Implementation where
  | core
  | behavioral
  deriving Repr, DecidableEq

structure Registers where
  addr : Bool := true
  din : Bool := true
  we : Bool := true
  en : Bool := true
  deriving Repr, DecidableEq

structure Implementations where
  addr : Implementation := .behavioral
  din : Implementation := .behavioral
  we : Implementation := .behavioral
  en : Implementation := .behavioral
  deriving Repr, DecidableEq

/-- Resolved parameters: expanded width and binary-point rows, the
initializer depth `riv`, the signed `fan_latency` (a negative value is drawn
by `bus_replicate` as zero stages), the natural `bram_latency` and the
validated integral `max_fanout`. -/
structure Config where
  widths : List Nat
  binPoints : List Int
  depth : Nat
  fanLatency : Int
  ramLatency : Nat
  maxFanout : Nat
  memory : MemoryKind
  optimization : Optimization
  registers : Registers
  implementations : Implementations
  asyncMode : Bool
  misc : Bool
  /-- External address wire width, independent of the mask. -/
  addrWidth : Nat := max 1 (BusDualPortRam.ceilLog2 depth)
  deriving Repr, DecidableEq

def totalWidth (c : Config) : Nat := c.widths.sum

/-! ## Depth geometry (lines 105-112 and 190-194) -/

/-- `min_depth`: 2 Block RAM words, 16 distributed words. -/
def minDepthOf : MemoryKind → Nat
  | .blockRam => 2
  | .distributed => 16

/-- `max_depth`: 2^17 Block RAM words, 2^16 distributed words. -/
def maxDepthOf : MemoryKind → Nat
  | .blockRam => 2 ^ 17
  | .distributed => 2 ^ 16

def minDepth (c : Config) : Nat := minDepthOf c.memory
def maxDepth (c : Config) : Nat := maxDepthOf c.memory

/-- `riv > max_depth`: the array is drawn by `draw_banked_single`. -/
def isBanked (c : Config) : Bool := decide (maxDepth c < c.depth)

/-- MATLAB `ceil(log2(n))` for a positive integer `n` (exact in binary64 for
the depths that reach it). -/
def ceilLog2 (n : Nat) : Nat := BusDualPortRam.ceilLog2 n

/-- `addr_bits = ceil(log2(max(min_depth, rtiv)))`, taken before the
power-of-two rounding. -/
def addrBits (c : Config) : Nat := ceilLog2 (max (minDepth c) c.depth)

/-- `row_bits = max(1, ceil(log2(rtiv)))`: the width of every replicated row
slice. A one-row array keeps one (constant zero) row bit. -/
def rowBits (c : Config) : Nat := max 1 (ceilLog2 c.depth)

/-- `ram_depth = max(min_depth, rtiv)`, rounded to `2^addr_bits` for
distributed memory or an asynchronous port. -/
def ramDepth (c : Config) : Nat :=
  if c.memory = .distributed ∨ c.asyncMode = true then 2 ^ addrBits c
  else max (minDepth c) c.depth

theorem ceilLog2_spec (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2 BusDualPortRam.ceilLog2
  split
  · simp only [Nat.pow_zero]
    omega
  · have := @Nat.lt_log2_self (n - 1)
    omega

theorem ceilLog2_le_of_le_pow (n k : Nat) (h : n ≤ 2 ^ k) : ceilLog2 n ≤ k := by
  unfold ceilLog2 BusDualPortRam.ceilLog2
  split
  · omega
  · have hl : (n - 1).log2 < k := (Nat.log2_lt (by omega)).2 (by omega)
    omega

theorem ceilLog2_mono (a b : Nat) (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  unfold ceilLog2 BusDualPortRam.ceilLog2
  split
  · omega
  · have hb : ¬ b ≤ 1 := by omega
    rw [ite_eq_right hb]
    have hs := Nat.log2_self_le (n := a - 1) (by omega)
    have hl : (a - 1).log2 ≤ (b - 1).log2 := (Nat.le_log2 (by omega)).2 (by omega)
    omega

theorem ceilLog2_two_pow (k : Nat) : ceilLog2 (2 ^ k) = k := by
  apply Nat.le_antisymm (ceilLog2_le_of_le_pow _ _ (Nat.le_refl _))
  have h := ceilLog2_spec (2 ^ k)
  exact (Nat.pow_le_pow_iff_right (by omega)).1 h

theorem one_le_ceilLog2 (n : Nat) (h : 2 ≤ n) : 1 ≤ ceilLog2 n := by
  unfold ceilLog2 BusDualPortRam.ceilLog2
  rw [ite_eq_right (by omega)]
  omega

theorem minDepth_ge_two (c : Config) : 2 ≤ minDepth c := by
  unfold minDepth minDepthOf
  cases c.memory <;> simp

theorem minDepth_le_maxDepth (c : Config) : minDepth c ≤ maxDepth c := by
  unfold minDepth maxDepth minDepthOf maxDepthOf
  cases c.memory <;> simp

/-- `row_bits >= 1`: the replicated row slices are never empty. -/
theorem row_bits_pos (c : Config) : 0 < rowBits c := by
  unfold rowBits
  omega

/-- Every logical row has a row code: `rtiv <= 2^row_bits`. -/
theorem depth_le_two_pow_rowBits (c : Config) : c.depth ≤ 2 ^ rowBits c := by
  have h := ceilLog2_spec c.depth
  have hm : 2 ^ ceilLog2 c.depth ≤ 2 ^ rowBits c :=
    Nat.pow_le_pow_right (by omega) (by unfold rowBits; omega)
  omega

/-- The row slices fit the RAM address port: `row_bits <= addr_bits`, so the
`extend_row` converters only add zero MSBs. -/
theorem rowBits_le_addrBits (c : Config) : rowBits c ≤ addrBits c := by
  unfold rowBits addrBits
  have h1 : 1 ≤ ceilLog2 (max (minDepth c) c.depth) :=
    one_le_ceilLog2 _ (by have := minDepth_ge_two c; omega)
  have h2 : ceilLog2 c.depth ≤ ceilLog2 (max (minDepth c) c.depth) :=
    ceilLog2_mono _ _ (by omega)
  omega

/-- The physical RAM geometry of the shallow drawing: `ram_depth` is the
source's expression, every logical row exists physically, the depth meets the
primitive minimum, every row code is addressable, and a shallow array fits
the primitive maximum. -/
theorem ram_depth_eq (c : Config) :
    ramDepth c = (if c.memory = .distributed ∨ c.asyncMode = true then 2 ^ addrBits c
      else max (minDepth c) c.depth) ∧
    c.depth ≤ ramDepth c ∧ minDepth c ≤ ramDepth c ∧ ramDepth c ≤ 2 ^ addrBits c ∧
    2 ^ rowBits c ≤ 2 ^ addrBits c ∧
    (c.depth ≤ maxDepth c → ramDepth c ≤ maxDepth c) := by
  have hs := ceilLog2_spec (max (minDepth c) c.depth)
  have hr : 2 ^ rowBits c ≤ 2 ^ addrBits c :=
    Nat.pow_le_pow_right (by omega) (rowBits_le_addrBits c)
  refine ⟨rfl, ?_, ?_, ?_, hr, ?_⟩
  · unfold ramDepth
    split
    · exact Nat.le_trans (Nat.le_max_right _ _) hs
    · exact Nat.le_max_right _ _
  · unfold ramDepth
    split
    · exact Nat.le_trans (Nat.le_max_left _ _) hs
    · exact Nat.le_max_left _ _
  · unfold ramDepth
    split
    · exact Nat.le_refl _
    · exact hs
  · intro hd
    have hm := minDepth_le_maxDepth c
    unfold ramDepth
    split
    · have hp : ∃ k, maxDepth c = 2 ^ k := by
        unfold maxDepth maxDepthOf
        cases c.memory
        · exact ⟨16, rfl⟩
        · exact ⟨17, rfl⟩
      obtain ⟨k, hk⟩ := hp
      have hl : addrBits c ≤ k := ceilLog2_le_of_le_pow _ _ (by rw [← hk]; omega)
      rw [hk]
      exact Nat.pow_le_pow_right (by omega) hl
    · omega

/-! ## Input delays (lines 195 and 254-320) -/

/-- A registered control is delayed by `fan_latency` stages; a negative
`fan_latency` reaches a replicate as zero stages. -/
def selectedDelay (c : Config) (registered : Bool) : Nat :=
  if registered then c.fanLatency.toNat else 0

/-- `addr_latency = fan_latency*strcmp(addr_register,'on')`: `rep_addr`,
`invalid_addr_d` and `dmisc0` all use it. -/
def addrDelay (c : Config) : Nat := selectedDelay c c.registers.addr
def dinDelay (c : Config) : Nat := selectedDelay c c.registers.din
def weDelay (c : Config) : Nat := selectedDelay c c.registers.we
def enDelay (c : Config) : Nat := selectedDelay c c.registers.en
/-- `dmisc0` (`addr_latency`) then `dmisc1` (`bram_latency`): the misc tag
follows the address path. -/
def miscDelay (c : Config) : Nat := addrDelay c + c.ramLatency
/-- `read_en` uses the registered EN; `den` delays the read token by
`bram_latency`. -/
def validDelay (c : Config) : Nat := enDelay c + c.ramLatency

theorem selectedDelay_on (c : Config) : selectedDelay c true = c.fanLatency.toNat := rfl
theorem selectedDelay_off (c : Config) : selectedDelay c false = 0 := rfl
theorem selectedDelay_zero (c : Config) (registered : Bool) (hz : c.fanLatency = 0) :
    selectedDelay c registered = 0 := by simp [selectedDelay, hz]

theorem selectedDelay_cases (c : Config) (registered : Bool) :
    selectedDelay c registered = 0 ∨ selectedDelay c registered = c.fanLatency.toNat := by
  cases registered <;> simp [selectedDelay]

/-- CASPER-079: the misc tag is delayed exactly like the address and read,
`addr_latency + bram_latency`; with the address register off it is delayed
only by the RAM latency, whatever `fan_latency` is. -/
theorem misc_delay_eq_address_delay (c : Config) :
    miscDelay c = addrDelay c + c.ramLatency ∧
    (c.registers.addr = false → miscDelay c = c.ramLatency) ∧
    (c.registers.addr = true → miscDelay c = c.fanLatency.toNat + c.ramLatency) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    simp [miscDelay, addrDelay, selectedDelay, h]
  · intro h
    simp [miscDelay, addrDelay, selectedDelay, h]

/-- Retiming parameters do not add or remove logical delay stages. -/
def retiming (implementation : Implementation) : Bool :=
  match implementation with
  | .core => false
  | .behavioral => true

/-- `ddin` (with `din_register` on) and `invalid_addr_d` / `dmisc0` (with
`addr_register` on) are `xbsIndex_r4/Delay` blocks: a negative `fan_latency`
reaching them is outside the vendor primitive model. -/
def negativeDelayReached (c : Config) : Bool := c.registers.din || c.registers.addr

def inputPorts (c : Config) : List String :=
  ["addr", "din", "we"] ++ (if c.asyncMode then ["en"] else []) ++
    (if c.misc then ["misci"] else [])

def outputPorts (c : Config) : List String :=
  ["dout"] ++ (if c.asyncMode then ["dvalid"] else []) ++
    (if c.misc then ["misco"] else [])

theorem port_counts (c : Config) :
    (inputPorts c).length = 3 + (if c.asyncMode then 1 else 0) +
      (if c.misc then 1 else 0) ∧
    (outputPorts c).length = 1 + (if c.asyncMode then 1 else 0) +
      (if c.misc then 1 else 0) := by
  cases ha : c.asyncMode <;> cases hm : c.misc <;>
    simp [inputPorts, outputPorts, ha, hm]

theorem ports_async_misc (c : Config) (ha : c.asyncMode = true) (hm : c.misc = true) :
    inputPorts c = ["addr", "din", "we", "en", "misci"] ∧
    outputPorts c = ["dout", "dvalid", "misco"] := by
  simp [inputPorts, outputPorts, ha, hm]

theorem ports_plain (c : Config) (ha : c.asyncMode = false) (hm : c.misc = false) :
    inputPorts c = ["addr", "din", "we"] ∧ outputPorts c = ["dout"] := by
  simp [inputPorts, outputPorts, ha, hm]

/-! ## Layout search (lines 139-188) -/

/-- Lines 142-156: the architecture estimate is used for both memory types. -/
def initialWordSize (depth : Nat) (optimization : Optimization) : Nat :=
  match optimization with
  | .area => if 2048 ≤ depth then 9 else if 1024 ≤ depth then 18 else 36
  | .speed =>
    if 16384 ≤ depth then 1 else if 8192 ≤ depth then 2 else
    if 4096 ≤ depth then 4 else if 2048 ≤ depth then 9 else
    if 1024 ≤ depth then 18 else 36

/-- `ceil(bits/w)`, the `doubles2unsigned` column count (`words_required`). -/
def bankCount (bits wordSize : Nat) : Nat := (bits + wordSize - 1) / wordSize

/-- The widening sequence the loop can visit from its starting width. -/
def wordCandidates (depth : Nat) (optimization : Optimization) : List Nat :=
  [1, 2, 4, 9, 18, 36].filter (fun w => initialWordSize depth optimization ≤ w)

/-- The first width whose tile column fits the Simulink height
(`ctiv*bram_d <= maxy`, `bram_d = 40`, `maxy = 2^13`). -/
def wordSize? (depth bits : Nat) (optimization : Optimization) : Option Nat :=
  (wordCandidates depth optimization).find? (fun w => bankCount bits w * 40 ≤ 8192)

def layoutWordSize? (c : Config) : Option Nat := wordSize? c.depth (totalWidth c) c.optimization

def chosenWordSize (c : Config) : Nat := (layoutWordSize? c).getD 36

/-- The three ways the bounded loop ends. -/
inductive LayoutOutcome where
  | fits (wordSize : Nat)
  | emptyLayout
  | infeasible
  deriving Repr, DecidableEq

/-- The `while` loop of lines 160-188, run over the widening sequence: a pass
translates at the current width (`ctiv = ceil(sum(n_bits)/w)`); an empty
translation raises `Bus RAM requires a nonempty translated initialization
matrix`; a fitting tile column ends the loop; otherwise the next width is
tried, and past 36 bits the loop raises `Bus RAM layout needs ...`. The
recursion is structural on the six widths: the loop is total. -/
def layoutLoop (bits : Nat) : List Nat → LayoutOutcome
  | [] => .infeasible
  | w :: rest =>
    if bankCount bits w = 0 then .emptyLayout
    else if bankCount bits w * 40 ≤ 8192 then .fits w
    else layoutLoop bits rest

def layoutSearch (depth bits : Nat) (optimization : Optimization) : LayoutOutcome :=
  layoutLoop bits (wordCandidates depth optimization)

/-- MSB first: an optional short leading bank followed by full-width banks. -/
def bankWidths (bits wordSize : Nat) : List Nat :=
  (if bits % wordSize = 0 then [] else [bits % wordSize]) ++
    List.replicate (bits / wordSize) wordSize

def chunkWidths (c : Config) : List Nat := bankWidths (totalWidth c) (chosenWordSize c)
def chunkCount (c : Config) : Nat := bankCount (totalWidth c) (chosenWordSize c)

/-- `replication = ceil(ctiv/max_fanout)` with the validated integer fanout. -/
def replicaCount (c : Config) : Nat := bankCount (chunkCount c) c.maxFanout

/-- Line 504: `rep_index = mod(bram_index-1, replication) + 1`. -/
def replicaFor (c : Config) (bank : Nat) : Nat := bank % replicaCount c

theorem initialWordSize_mem (depth : Nat) (optimization : Optimization) :
    initialWordSize depth optimization ∈ [1, 2, 4, 9, 18, 36] := by
  cases optimization
  · simp only [initialWordSize]
    split
    · simp
    · split <;> simp
  · simp only [initialWordSize]
    split
    · simp
    · split
      · simp
      · split
        · simp
        · split
          · simp
          · split <;> simp

theorem wordCandidates_positive (depth : Nat) (optimization : Optimization) :
    ∀ w ∈ wordCandidates depth optimization, 0 < w := by
  intro w hw
  have := (List.mem_filter.mp hw).1
  simp at this
  omega

theorem wordCandidates_has_36 (depth : Nat) (optimization : Optimization) :
    36 ∈ wordCandidates depth optimization := by
  have hi := initialWordSize_mem depth optimization
  simp at hi
  simp only [wordCandidates, List.mem_filter, List.mem_cons, List.not_mem_nil,
    or_false, decide_eq_true_eq]
  exact ⟨by simp, by omega⟩

theorem wordSize_mem (depth bits : Nat) (optimization : Optimization) (w : Nat)
    (h : wordSize? depth bits optimization = some w) : w ∈ [1, 2, 4, 9, 18, 36] := by
  have hm := List.mem_of_find?_eq_some h
  exact (List.mem_filter.mp hm).1

theorem wordSize_positive (depth bits : Nat) (optimization : Optimization) (w : Nat)
    (h : wordSize? depth bits optimization = some w) : 0 < w := by
  have hm := wordSize_mem depth bits optimization w h
  simp at hm
  omega

theorem wordSize_ge_initial (depth bits : Nat) (optimization : Optimization) (w : Nat)
    (h : wordSize? depth bits optimization = some w) :
    initialWordSize depth optimization ≤ w := by
  have hm := List.mem_of_find?_eq_some h
  exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem wordSize_capacity (depth bits : Nat) (optimization : Optimization) (w : Nat)
    (h : wordSize? depth bits optimization = some w) : bankCount bits w * 40 ≤ 8192 := by
  have hh := List.find?_some (p := fun v => decide (bankCount bits v * 40 ≤ 8192)) h
  exact of_decide_eq_true hh

theorem wordSize_exists (depth bits : Nat) (optimization : Optimization)
    (hb : bits ≤ 7344) : ∃ w, wordSize? depth bits optimization = some w := by
  have hm := wordCandidates_has_36 depth optimization
  have hc : bankCount bits 36 * 40 ≤ 8192 := by
    unfold bankCount
    omega
  have hs : (wordSize? depth bits optimization).isSome :=
    List.find?_isSome.mpr ⟨36, hm, by simpa using hc⟩
  cases h : wordSize? depth bits optimization with
  | none => simp [h] at hs
  | some w => exact ⟨w, rfl⟩

theorem wordSize_total_width_bound (depth bits : Nat) (optimization : Optimization) (w : Nat)
    (h : wordSize? depth bits optimization = some w) : bits ≤ 7344 := by
  have hw := wordSize_positive depth bits optimization w h
  have hm := wordSize_mem depth bits optimization w h
  simp at hm
  have hc := wordSize_capacity depth bits optimization w h
  have hd : (bits + w - 1) / w < 205 := by unfold bankCount at hc; omega
  have hh := (Nat.div_lt_iff_lt_mul hw).mp hd
  have : w ≤ 36 := by omega
  omega

theorem wordSize_none_iff (depth bits : Nat) (optimization : Optimization) :
    wordSize? depth bits optimization = none ↔ 7344 < bits := by
  constructor
  · intro hn
    by_cases hb : bits ≤ 7344
    · obtain ⟨w, hw⟩ := wordSize_exists depth bits optimization hb
      simp [hn] at hw
    · omega
  · intro hb
    cases h : wordSize? depth bits optimization with
    | none => rfl
    | some w =>
      have := wordSize_total_width_bound depth bits optimization w h
      omega

theorem bankCount_eq_zero_iff (bits w : Nat) (hw : 0 < w) : bankCount bits w = 0 ↔ bits = 0 := by
  unfold bankCount
  constructor
  · intro h
    have := (Nat.div_eq_zero_iff_lt hw).1 h
    omega
  · intro h
    subst h
    exact (Nat.div_eq_zero_iff_lt hw).2 (by omega)

theorem layoutLoop_zero (w : Nat) (rest : List Nat) (hw : 0 < w) :
    layoutLoop 0 (w :: rest) = .emptyLayout := by
  simp [layoutLoop, (bankCount_eq_zero_iff 0 w hw).2 rfl]

theorem layoutLoop_find (bits : Nat) (hb : bits ≠ 0) (ws : List Nat) (hpos : ∀ w ∈ ws, 0 < w) :
    layoutLoop bits ws =
      match ws.find? (fun w => bankCount bits w * 40 ≤ 8192) with
      | some w => .fits w
      | none => .infeasible := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw := hpos w List.mem_cons_self
    have hz : bankCount bits w ≠ 0 := fun h => hb ((bankCount_eq_zero_iff bits w hw).1 h)
    have ih' := ih (fun v hv => hpos v (List.mem_cons_of_mem w hv))
    by_cases hf : bankCount bits w * 40 ≤ 8192
    · simp [layoutLoop, hz, hf]
    · simp only [layoutLoop, hz, hf, ite_false, List.find?_cons]
      exact ih'

/-- The bounded source loop agrees with the two classifier checks: it raises
`emptyLayout` exactly for zero total width, stops at the first fitting width
otherwise, and raises the layout error exactly when no width fits. -/
theorem layoutSearch_eq (depth bits : Nat) (optimization : Optimization) :
    layoutSearch depth bits optimization =
      if bits = 0 then .emptyLayout
      else match wordSize? depth bits optimization with
        | some w => .fits w
        | none => .infeasible := by
  unfold layoutSearch
  split
  · next h =>
    subst h
    have hm := wordCandidates_has_36 depth optimization
    cases hc : wordCandidates depth optimization with
    | nil => rw [hc] at hm; simp at hm
    | cons w rest =>
      have hw := wordCandidates_positive depth optimization w (by rw [hc]; simp)
      exact layoutLoop_zero w rest hw
  · next h =>
    rw [layoutLoop_find bits h _ (wordCandidates_positive depth optimization)]
    rfl

/-- CASPER-330: the layout search is total. It ends in a fitting width from
the widening sequence, in `emptyLayout` (zero total width) or in the source
layout error, and the error occurs exactly when no width up to 36 fits
(more than 7344 bits). -/
theorem layout_search_total (depth bits : Nat) (optimization : Optimization) :
    (∃ w, layoutSearch depth bits optimization = .fits w ∧ 0 < bits ∧
      w ∈ wordCandidates depth optimization ∧ bankCount bits w * 40 ≤ 8192 ∧
      wordSize? depth bits optimization = some w) ∨
    (layoutSearch depth bits optimization = .emptyLayout ∧ bits = 0) ∨
    (layoutSearch depth bits optimization = .infeasible ∧ 7344 < bits ∧
      ∀ w ∈ wordCandidates depth optimization, 8192 < bankCount bits w * 40) := by
  rw [layoutSearch_eq]
  by_cases hb : bits = 0
  · exact Or.inr (Or.inl ⟨by simp [hb], hb⟩)
  · rw [ite_eq_right hb]
    cases hw : wordSize? depth bits optimization with
    | some w =>
      left
      exact ⟨w, rfl, by omega, List.mem_of_find?_eq_some hw,
        wordSize_capacity depth bits optimization w hw, rfl⟩
    | none =>
      right; right
      refine ⟨rfl, (wordSize_none_iff depth bits optimization).1 hw, ?_⟩
      intro w hm
      have hn := List.find?_eq_none.mp hw w hm
      simp at hn
      omega

theorem bankWidths_sum (bits w : Nat) : (bankWidths bits w).sum = bits := by
  have h := Nat.mod_add_div bits w
  by_cases hz : bits % w = 0
  · simpa [bankWidths, hz, Nat.mul_comm] using h
  · simpa [bankWidths, hz, Nat.mul_comm] using h

theorem bankWidths_positive (bits w : Nat) (hw : 0 < w) :
    ∀ v ∈ bankWidths bits w, 0 < v := by
  intro v hv
  by_cases hz : bits % w = 0
  · simp [bankWidths, hz] at hv
    omega
  · simp [bankWidths, hz] at hv
    rcases hv with rfl | ⟨_, rfl⟩ <;> omega

theorem bankWidths_length (bits w : Nat) (hw : 0 < w) :
    (bankWidths bits w).length = bankCount bits w := by
  have hm := Nat.mod_lt bits hw
  have hd := Nat.mod_add_div bits w
  rw [Nat.mul_comm w] at hd
  by_cases hz : bits % w = 0
  · simp only [bankWidths, hz, ↓reduceIte, List.nil_append, List.length_replicate]
    unfold bankCount
    symm
    apply (Nat.div_eq_iff hw).2
    constructor <;> omega
  · simp only [bankWidths, hz, ↓reduceIte, List.length_append, List.length_singleton,
      List.length_replicate]
    unfold bankCount
    symm
    apply (Nat.div_eq_iff hw).2
    simp only [Nat.add_mul, Nat.one_mul]
    constructor <;> omega

theorem bankCount_positive (bits w : Nat) (hb : 0 < bits) (hw : 0 < w) :
    0 < bankCount bits w := by
  unfold bankCount
  exact Nat.div_pos (by omega) hw

/-! ## Raw parameters and the banked core -/

/-- Every `error(...)` the shallow initializer (or `doubles2unsigned`) can
raise, in source order; `banked` carries an error raised by the private
`bus_dual_port_ram` core of a deep array. -/
inductive SourceError where
  | emptyInit
  | outerColumnMismatch
  | nonIntegerFanout
  | negativeLaneWidth
  | helperColumnMismatch
  | unsupportedFixedPointFormat
  | translationFailed
  | emptyLayout
  | layoutInfeasible
  | banked (error : BusDualPortRam.SourceError)
  deriving Repr, DecidableEq

/-- Inputs whose MATLAB/vendor meaning the model does not represent.
`bankedCoreNotDrawn` would require an empty child despite a nonzero
parent sentinel, or a cache hit without an existing child. -/
inductive ModelBoundary where
  | unresolvedMatlabExpression
  | nonRowParameters
  | negativeRamLatency
  | negativeDirectDelay
  | banked (reason : BusDualPortRam.ModelBoundary)
  | bankedCoreNotDrawn
  deriving Repr, DecidableEq

/-- Resolved scalar/row MATLAB inputs. `max_fanout` is the rational
`fanoutNum/fanoutDen`; a zero denominator stands for a non-finite value. -/
structure RawConfig where
  widths : List Int := [36]
  binPoints : List Int := [0]
  initColumns : Nat := 1
  depth : Nat := 8192
  fanLatency : Int := 0
  ramLatency : Int := 1
  fanoutNum : Int := 1
  fanoutDen : Nat := 1
  memory : MemoryKind := .distributed
  optimization : Optimization := .speed
  registers : Registers := {}
  implementations : Implementations := {}
  asyncMode : Bool := false
  misc : Bool := false
  expressionsResolved : Bool := true
  rowParameters : Bool := true
  addrWidth : Option Nat := none
  cachedSameState : Bool := false
  existingCore : Option BusDualPortRam.Config := none
  coreCachedSameState : Bool := false
  deriving Repr, DecidableEq

def resolvedConfig (r : RawConfig) : Config where
  widths := (BusDualPortRam.expandScalar r.widths r.initColumns).map Int.toNat
  binPoints := BusDualPortRam.expandScalar r.binPoints r.initColumns
  depth := r.depth
  fanLatency := r.fanLatency
  ramLatency := r.ramLatency.toNat
  maxFanout := r.fanoutNum.toNat / r.fanoutDen
  memory := r.memory
  optimization := r.optimization
  registers := r.registers
  implementations := r.implementations
  asyncMode := r.asyncMode
  misc := r.misc
  addrWidth := r.addrWidth.getD (max 1 (ceilLog2 r.depth))

def dualMemory : MemoryKind → BusDualPortRam.MemoryKind
  | .distributed => .distributed
  | .blockRam => .block

def dualOptimization : Optimization → BusDualPortRam.Optimization
  | .area => .area
  | .speed => .speed

def dualImplementation : Implementation → BusDualPortRam.Implementation
  | .core => .core
  | .behavioral => .behavioral

/-- `core_args`: `addra_register` and `addrb_register` both take
`addr_register`; the `dina`/`wea`/`ena` settings take the single-port ones;
`dinb`/`web`/`enb` keep the core defaults (`'on'`). -/
def dualRegisters (r : Registers) : BusDualPortRam.Registers where
  addra := r.addr
  dina := r.din
  wea := r.we
  ena := r.en
  addrb := r.addr
  dinb := true
  web := true
  enb := true

/-- `addrb`, `dinb`, `web` and `enb` keep the default `behavioral`. -/
def dualImplementations (i : Implementations) : BusDualPortRam.Implementations where
  addra := dualImplementation i.addr
  dina := dualImplementation i.din
  wea := dualImplementation i.we
  ena := dualImplementation i.en
  addrb := .behavioral
  dinb := .behavioral
  web := .behavioral
  enb := .behavioral

/-- The private core a deep array draws (`draw_banked_single`): port A is the
single port (`async_a = async`), port B is synchronous (`async_b = 'off'`),
`b_to_a_ratio_bits = 0`, and the persisted `b_data_order` of a fresh core is
`word` (at ratio zero both orders are the same memory). -/
def toDual (c : Config) : BusDualPortRam.Config where
  widths := c.widths
  binaryPoints := c.binPoints
  depth := c.depth
  fanLatency := c.fanLatency
  ramLatency := c.ramLatency
  maxFanout := c.maxFanout
  ratioBits := 0
  memory := dualMemory c.memory
  optimization := dualOptimization c.optimization
  asyncA := c.asyncMode
  asyncB := false
  misc := c.misc
  registers := dualRegisters c.registers
  implementations := dualImplementations c.implementations
  bDataOrder := .word

/-- The raw `core_args` of `draw_banked_single`: the evaluated mask values,
passed to `bus_dual_port_ram_init` of the private core. -/
def toDualRaw (r : RawConfig) : BusDualPortRam.RawConfig where
  widths := r.widths
  binaryPoints := r.binPoints
  depth := r.depth
  initColumns := r.initColumns
  fanLatency := r.fanLatency
  ramLatency := r.ramLatency
  fanoutNum := r.fanoutNum
  fanoutDen := r.fanoutDen
  ratioBitsNum := 0
  memory := dualMemory r.memory
  optimization := dualOptimization r.optimization
  asyncA := r.asyncMode
  asyncB := false
  misc := r.misc
  registers := dualRegisters r.registers
  implementations := dualImplementations r.implementations
  cachedSameState := r.existingCore.isSome && r.coreCachedSameState

/-- The core resolves the passed arguments to exactly `toDual` of the
single-port resolution. -/
theorem toDualRaw_resolved (r : RawConfig) :
    BusDualPortRam.resolvedConfig (toDualRaw r) = toDual (resolvedConfig r) := by
  simp only [BusDualPortRam.resolvedConfig, toDualRaw, toDual, resolvedConfig,
    BusDualPortRam.rawRatioBits, BusDualPortRam.resolvedDataOrder]
  rfl

/-- A ready drawing: free-running single-port RAMs, or a deep array's private
banked dual-port core. -/
inductive Plan where
  | shallow (config : Config)
  | banked (core : BusDualPortRam.Config)
  deriving Repr, DecidableEq

inductive Classification where
  | cached
  | reusedCore (saved : BusDualPortRam.Config)
  | empty
  | sourceError (error : SourceError)
  | modelBoundary (boundary : ModelBoundary)
  | ready (plan : Plan)
  deriving Repr, DecidableEq

def outerColumnMismatch (raw : RawConfig) : Prop :=
  raw.widths.length ≠ 1 ∧ raw.binPoints.length ≠ 1 ∧
    (raw.initColumns ≠ raw.widths.length ∨ raw.initColumns ≠ raw.binPoints.length)

instance (raw : RawConfig) : Decidable (outerColumnMismatch raw) :=
  inferInstanceAs (Decidable (raw.widths.length ≠ 1 ∧ raw.binPoints.length ≠ 1 ∧
    (raw.initColumns ≠ raw.widths.length ∨ raw.initColumns ≠ raw.binPoints.length)))

/-- `if ~isfinite(max_fanout) || max_fanout < 1 || max_fanout ~= fix(max_fanout)`. -/
def nonIntegerFanout (raw : RawConfig) : Prop :=
  raw.fanoutDen = 0 ∨ raw.fanoutNum < raw.fanoutDen ∨ raw.fanoutNum.toNat % raw.fanoutDen ≠ 0

instance (raw : RawConfig) : Decidable (nonIntegerFanout raw) :=
  inferInstanceAs (Decidable (raw.fanoutDen = 0 ∨ raw.fanoutNum < raw.fanoutDen ∨
    raw.fanoutNum.toNat % raw.fanoutDen ≠ 0))

/-- `doubles2unsigned` ends with `result = 0` whenever it returns (its own
failures are `error(...)` calls), so the `result ~= 0` branch is not taken. -/
def translationResult (_c : Config) : Int := 0

/-- The outcome of the private core's initializer, as seen by the parent. -/
def bankedOutcome (raw : RawConfig) : BusDualPortRam.Classification → Classification
  | .resolved _ => .ready (.banked (toDual (resolvedConfig raw)))
  | .sourceError error => .sourceError (.banked error)
  | .boundary reason => .modelBoundary (.banked reason)
  | .empty => .modelBoundary .bankedCoreNotDrawn
  | .cached => match raw.existingCore with
    | some saved => .reusedCore saved
    | none => .modelBoundary .bankedCoreNotDrawn

/-- The initializer in source order (lines 41-206). -/
def classify (raw : RawConfig) : Classification :=
  if raw.cachedSameState then .cached else
  if raw.expressionsResolved = false then .modelBoundary .unresolvedMatlabExpression else
  if raw.widths.head? = some 0 then .empty else
  if raw.widths = [] ∨ raw.depth = 0 ∨ raw.initColumns = 0 then .sourceError .emptyInit else
  if raw.rowParameters = false then .modelBoundary .nonRowParameters else
  if outerColumnMismatch raw then .sourceError .outerColumnMismatch else
  if nonIntegerFanout raw then .sourceError .nonIntegerFanout else
  if maxDepthOf raw.memory < raw.depth then
    bankedOutcome raw (BusDualPortRam.classify (toDualRaw raw)) else
  if raw.widths.any (fun w => w < 0) then .sourceError .negativeLaneWidth else
  if raw.widths.length ≠ raw.binPoints.length then .sourceError .helperColumnMismatch else
  if BusDualPortRam.unsupportedFormat (totalWidth (resolvedConfig raw)) raw.binPoints then
    .sourceError .unsupportedFixedPointFormat else
  if translationResult (resolvedConfig raw) ≠ 0 then .sourceError .translationFailed else
  if totalWidth (resolvedConfig raw) = 0 then .sourceError .emptyLayout else
  if layoutWordSize? (resolvedConfig raw) = none then .sourceError .layoutInfeasible else
  if raw.ramLatency < 0 then .modelBoundary .negativeRamLatency else
  if raw.fanLatency < 0 ∧ negativeDelayReached (resolvedConfig raw) = true then
    .modelBoundary .negativeDirectDelay else
  .ready (.shallow (resolvedConfig raw))

/-- The resolved domain established by the ordered source checks. A shallow
array has a nonempty layout found by the bounded search; a deep array is a
legal banked dual-port core. -/
def Config.Legal (c : Config) : Prop :=
  1 ≤ c.depth ∧ c.widths.length = c.binPoints.length ∧ 0 < c.maxFanout ∧
  0 < totalWidth c ∧
  (c.depth ≤ maxDepth c →
    (layoutWordSize? c).isSome = true ∧ (c.fanLatency < 0 → negativeDelayReached c = false)) ∧
  (maxDepth c < c.depth → (toDual c).Legal)

theorem toDual_totalWidth (c : Config) : BusDualPortRam.totalWidth (toDual c) = totalWidth c := rfl

theorem isBanked_iff (c : Config) : isBanked c = true ↔ maxDepth c < c.depth := by
  simp [isBanked]

theorem isBanked_false_iff (c : Config) : isBanked c = false ↔ c.depth ≤ maxDepth c := by
  simp [isBanked]

theorem dual_resolved_eq (r : BusDualPortRam.RawConfig) (d : BusDualPortRam.Config)
    (h : BusDualPortRam.classify r = .resolved d) : d = BusDualPortRam.resolvedConfig r := by
  unfold BusDualPortRam.classify at h
  by_cases h0 : r.bDataOrder = .other
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases h1 : r.cachedSameState = true
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : (!r.expressionsResolved) = true
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : r.widths.head? = some 0
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : r.widths = [] ∨ r.depth = 0 ∨ r.initColumns = 0
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  by_cases h5 : r.widths.length ≠ 1 ∧ r.binaryPoints.length ≠ 1 ∧
      (r.initColumns ≠ r.widths.length ∨ r.initColumns ≠ r.binaryPoints.length)
  · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  by_cases h6 : r.fanoutDen = 0 ∨ r.fanoutNum < r.fanoutDen ∨ r.fanoutNum.toNat % r.fanoutDen ≠ 0
  · rw [ite_eq_left h6] at h; cases h
  rw [ite_eq_right h6] at h
  by_cases h7 : r.ratioBitsDen = 0 ∨ r.ratioBitsNum % (r.ratioBitsDen : Int) ≠ 0
  · rw [ite_eq_left h7] at h; cases h
  rw [ite_eq_right h7] at h
  by_cases h8 : r.memory = .block ∧ 5 < (BusDualPortRam.rawRatioBits r).natAbs
  · rw [ite_eq_left h8] at h; cases h
  rw [ite_eq_right h8] at h
  by_cases h9 : r.memory = .distributed ∧ BusDualPortRam.rawRatioBits r ≠ 0
  · rw [ite_eq_left h9] at h; cases h
  rw [ite_eq_right h9] at h
  by_cases h10 : r.depth % 2 ^ (BusDualPortRam.rawRatioBits r).toNat ≠ 0
  · rw [ite_eq_left h10] at h; cases h
  rw [ite_eq_right h10] at h
  by_cases h11 : r.widthRows ≠ 1 ∨ r.binaryPointRows ≠ 1
  · rw [ite_eq_left h11] at h; cases h
  rw [ite_eq_right h11] at h
  by_cases h12 : r.widths.any (fun w => w < 0) = true
  · rw [ite_eq_left h12] at h; cases h
  rw [ite_eq_right h12] at h
  by_cases h13 : BusDualPortRam.totalWidth (BusDualPortRam.resolvedConfig r) = 0 ∨
      BusDualPortRam.totalWidth (BusDualPortRam.resolvedConfig r) %
        BusDualPortRam.laneCount (BusDualPortRam.resolvedConfig r) ≠ 0
  · rw [ite_eq_left h13] at h; cases h
  rw [ite_eq_right h13] at h
  by_cases h14 : BusDualPortRam.layoutWordSize? (BusDualPortRam.resolvedConfig r) = none
  · rw [ite_eq_left h14] at h; cases h
  rw [ite_eq_right h14] at h
  by_cases h15 : r.widths.length ≠ r.binaryPoints.length
  · rw [ite_eq_left h15] at h; cases h
  rw [ite_eq_right h15] at h
  by_cases hfmt : BusDualPortRam.unsupportedFormat (BusDualPortRam.totalWidth (BusDualPortRam.resolvedConfig r)) r.binaryPoints = true
  · rw [ite_eq_left hfmt] at h; cases h
  rw [ite_eq_right hfmt] at h
  rw [ite_eq_right (by simp [BusDualPortRam.translation_shape_exact])] at h
  by_cases h16 : r.ramLatency < 0
  · rw [ite_eq_left h16] at h; cases h
  rw [ite_eq_right h16] at h
  by_cases h17 : r.fanLatency < 0 ∧
      BusDualPortRam.negativeDelayReached (BusDualPortRam.resolvedConfig r) = true
  · rw [ite_eq_left h17] at h; cases h
  rw [ite_eq_right h17] at h
  cases h
  rfl

/-- Every ready outcome is derived from the ordered checks, not assumed: a
shallow plan carries the resolved configuration, which is Legal and fits the
primitive depth; a banked plan carries `toDual` of a Legal deep resolution. -/
theorem classify_ready_checked (raw : RawConfig) :
    (∀ c, classify raw = .ready (.shallow c) →
      c = resolvedConfig raw ∧ c.Legal ∧ isBanked c = false ∧
      totalWidth c < 2^53 ∧ ∀ p ∈ raw.binPoints, p.natAbs < 2^53) ∧
    (∀ d, classify raw = .ready (.banked d) →
      d = toDual (resolvedConfig raw) ∧ (resolvedConfig raw).Legal ∧
        isBanked (resolvedConfig raw) = true ∧
        BusDualPortRam.totalWidth d < 2^53 ∧ ∀ p ∈ raw.binPoints, p.natAbs < 2^53) := by
  unfold classify
  by_cases hit : raw.cachedSameState = true
  · rw [ite_eq_left hit]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right hit]
  by_cases h0 : raw.expressionsResolved = false
  · rw [ite_eq_left h0]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h0]
  by_cases h1 : raw.widths.head? = some 0
  · rw [ite_eq_left h1]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h1]
  by_cases h2 : raw.widths = [] ∨ raw.depth = 0 ∨ raw.initColumns = 0
  · rw [ite_eq_left h2]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h2]
  by_cases h3 : raw.rowParameters = false
  · rw [ite_eq_left h3]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h3]
  by_cases h4 : outerColumnMismatch raw
  · rw [ite_eq_left h4]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h4]
  by_cases h5 : nonIntegerFanout raw
  · rw [ite_eq_left h5]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h5]
  have hdepth : 1 ≤ (resolvedConfig raw).depth := by
    change 1 ≤ raw.depth
    omega
  by_cases h6 : maxDepthOf raw.memory < raw.depth
  · rw [ite_eq_left h6]
    have hb : isBanked (resolvedConfig raw) = true := decide_eq_true h6
    constructor
    · intro c h
      cases hd : BusDualPortRam.classify (toDualRaw raw) <;> rw [hd] at h <;>
        simp [bankedOutcome] at h <;> split at h <;> contradiction
    · intro d h
      cases hd : BusDualPortRam.classify (toDualRaw raw) with
      | resolved e =>
        rw [hd] at h
        simp only [bankedOutcome, Classification.ready.injEq, Plan.banked.injEq] at h
        have he := dual_resolved_eq _ _ hd
        rw [toDualRaw_resolved] at he
        have hl := BusDualPortRam.classify_resolved_legal _ _ hd
        rw [he] at hl
        have hoff := (BusDualPortRam.classify_resolved_checked _ _ hd).2
        rw [he, h] at hoff
        refine ⟨h.symm, ⟨hdepth, hl.2.1, hl.2.2.1, hl.2.2.2.2.2.2.1, ?_, fun _ => hl⟩, hb, hoff⟩
        intro hle
        have := (isBanked_iff _).1 hb
        omega
      | cached => rw [hd] at h; simp [bankedOutcome] at h <;> split at h <;> contradiction
      | empty => rw [hd] at h; simp [bankedOutcome] at h <;> split at h <;> contradiction
      | sourceError e => rw [hd] at h; simp [bankedOutcome] at h <;> split at h <;> contradiction
      | boundary e => rw [hd] at h; simp [bankedOutcome] at h <;> split at h <;> contradiction
  rw [ite_eq_right h6]
  by_cases h8 : raw.widths.any (fun w => w < 0) = true
  · rw [ite_eq_left h8]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h8]
  by_cases h7 : raw.widths.length ≠ raw.binPoints.length
  · rw [ite_eq_left h7]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h7]
  by_cases hfmt : BusDualPortRam.unsupportedFormat (totalWidth (resolvedConfig raw)) raw.binPoints = true
  · rw [ite_eq_left hfmt]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right hfmt]
  rw [ite_eq_right (by simp [translationResult])]
  by_cases h10 : totalWidth (resolvedConfig raw) = 0
  · rw [ite_eq_left h10]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h10]
  by_cases h11 : layoutWordSize? (resolvedConfig raw) = none
  · rw [ite_eq_left h11]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h11]
  by_cases h12 : raw.ramLatency < 0
  · rw [ite_eq_left h12]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h12]
  by_cases h13 : raw.fanLatency < 0 ∧ negativeDelayReached (resolvedConfig raw) = true
  · rw [ite_eq_left h13]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rw [ite_eq_right h13]
  refine ⟨fun c h => ?_, fun _ h => (by cases h)⟩
  cases h
  have hlen : raw.widths.length = raw.binPoints.length := by omega
  have hb : isBanked (resolvedConfig raw) = false := decide_eq_false h6
  refine ⟨rfl, ⟨hdepth, ?_, ?_, Nat.pos_of_ne_zero h10, ?_, ?_⟩, hb,
    (BusDualPortRam.supported_format_iff _ _).mp (by simpa using hfmt)⟩
  · change ((BusDualPortRam.expandScalar raw.widths raw.initColumns).map Int.toNat).length =
      (BusDualPortRam.expandScalar raw.binPoints raw.initColumns).length
    simpa only [List.length_map] using
      BusDualPortRam.expandScalar_length_congr raw.widths raw.binPoints raw.initColumns hlen
  · change 0 < raw.fanoutNum.toNat / raw.fanoutDen
    simp only [nonIntegerFanout, not_or] at h5
    apply Nat.div_pos _ (by omega)
    omega
  · intro _
    refine ⟨?_, ?_⟩
    · cases hs : layoutWordSize? (resolvedConfig raw) with
      | none => exact absurd hs h11
      | some _ => rfl
    · intro hn
      cases hd : negativeDelayReached (resolvedConfig raw)
      · rfl
      · exact absurd ⟨hn, hd⟩ h13
  · intro hlt
    exact absurd hlt h6

theorem classify_ready_legal (raw : RawConfig) :
    (∀ c, classify raw = .ready (.shallow c) →
      c = resolvedConfig raw ∧ c.Legal ∧ isBanked c = false) ∧
    (∀ d, classify raw = .ready (.banked d) →
      d = toDual (resolvedConfig raw) ∧ (resolvedConfig raw).Legal ∧
        isBanked (resolvedConfig raw) = true) := by
  obtain ⟨shallow, banked⟩ := classify_ready_checked raw
  constructor
  · intro c h
    obtain ⟨eq, legal, depth, _⟩ := shallow c h
    exact ⟨eq, legal, depth⟩
  · intro d h
    obtain ⟨eq, legal, depth, _⟩ := banked d h
    exact ⟨eq, legal, depth⟩

/-- Exhaustive raw-family partition. No divergence outcome exists: every
input is cached, reuses a child, is empty, a source error, an explicit model boundary, or a ready
drawing of a Legal configuration, shallow or banked through `toDual`. -/
theorem configuration_coverage (raw : RawConfig) :
    (classify raw = .cached ∨ ∃ saved, classify raw = .reusedCore saved) ∨
    classify raw = .empty ∨
    (∃ error, classify raw = .sourceError error) ∨
    (∃ boundary, classify raw = .modelBoundary boundary) ∨
    (∃ c, c.Legal ∧
      ((classify raw = .ready (.shallow c) ∧ isBanked c = false) ∨
        (classify raw = .ready (.banked (toDual c)) ∧ isBanked c = true))) := by
  cases h : classify raw with
  | cached => exact Or.inl (.inl rfl)
  | reusedCore saved => exact Or.inl (.inr ⟨saved, rfl⟩)
  | empty => exact Or.inr (Or.inl rfl)
  | sourceError error => exact Or.inr (Or.inr (Or.inl ⟨error, rfl⟩))
  | modelBoundary boundary => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨boundary, rfl⟩)))
  | ready plan =>
    cases plan with
    | shallow c =>
      obtain ⟨_, hl, hb⟩ := (classify_ready_legal raw).1 c h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hl, Or.inl ⟨rfl, hb⟩⟩)))
    | banked d =>
      obtain ⟨hd, hl, hb⟩ := (classify_ready_legal raw).2 d h
      subst hd
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨resolvedConfig raw, hl, Or.inr ⟨rfl, hb⟩⟩)))

/-- CASPER-330: nothing diverges. A shallow ready drawing carries the width at
which the bounded source loop stopped; a banked one, the width the core's
bounded search accepted; every other input is cached, reuses a child, is empty, a source error or an
explicit boundary. -/
theorem classify_never_nonterminating (raw : RawConfig) :
    (classify raw = .cached ∨ ∃ saved, classify raw = .reusedCore saved) ∨
    classify raw = .empty ∨ (∃ e, classify raw = .sourceError e) ∨
    (∃ b, classify raw = .modelBoundary b) ∨
    (∃ c w, classify raw = .ready (.shallow c) ∧
      layoutSearch c.depth (totalWidth c) c.optimization = .fits w) ∨
    (∃ c, classify raw = .ready (.banked (toDual c)) ∧
      (BusDualPortRam.layoutWordSize? (toDual c)).isSome = true) := by
  rcases configuration_coverage raw with hit | h | h | h | ⟨c, hl, ⟨h, hb⟩ | ⟨h, hb⟩⟩
  · exact Or.inl hit
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hs := (hl.2.2.2.2.1 ((isBanked_false_iff c).1 hb)).1
    cases hw : layoutWordSize? c with
    | none => rw [hw] at hs; cases hs
    | some w =>
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, w, h, ?_⟩))))
      have hp := hl.2.2.2.1
      rw [layoutSearch_eq, ite_eq_right (by omega)]
      unfold layoutWordSize? at hw
      rw [hw]
  · have hd := hl.2.2.2.2.2 ((isBanked_iff c).1 hb)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, h, hd.2.2.2.2.2.2.2.2.1⟩))))

theorem ite_ne_of_ne {α : Type} {p : Prop} [Decidable p] {a b c : α} (ha : a ≠ c) (hb : b ≠ c) :
    (if p then a else b) ≠ c := by
  by_cases hp : p
  · rw [ite_eq_left hp]; exact ha
  · rw [ite_eq_right hp]; exact hb

/-- `same_state` checks the parent before ordinary argument resolution. -/
theorem parent_cache_hit (raw : RawConfig) (hit : raw.cachedSameState = true) :
    classify raw = .cached := by simp [classify, hit]

/-- The private mask skips mask munging but still checks its own state.
A newly created subsystem has no saved drawing to reuse. -/
theorem core_cache_iff (raw : RawConfig) :
    BusDualPortRam.classify (toDualRaw raw) = .cached ↔
      raw.existingCore.isSome = true ∧ raw.coreCachedSameState = true := by
  unfold BusDualPortRam.classify
  rw [ite_eq_right (show (toDualRaw raw).bDataOrder ≠ .other by simp [toDualRaw])]
  change (if (raw.existingCore.isSome && raw.coreCachedSameState) = true then _ else _) = _ ↔ _
  by_cases hit : (raw.existingCore.isSome && raw.coreCachedSameState) = true
  · rw [ite_eq_left hit]
    rw [Bool.and_eq_true] at hit
    exact iff_of_true rfl hit
  · rw [ite_eq_right hit]
    have miss := hit
    rw [Bool.and_eq_true] at miss
    rw [iff_false_intro miss, iff_false]
    repeat (first | apply ite_ne_of_ne (by simp) | simp)

/-- When the child is absent or misses, a successful resolution draws
the requested core. Validation errors are still possible on this path. -/
theorem banked_core_fresh_on_miss (raw : RawConfig) (h : raw.widths.head? ≠ some 0)
    (miss : raw.existingCore = none ∨ raw.coreCachedSameState = false) :
    BusDualPortRam.classify (toDualRaw raw) ≠ .cached ∧
    BusDualPortRam.classify (toDualRaw raw) ≠ .empty ∧
    (∀ d, BusDualPortRam.classify (toDualRaw raw) = .resolved d →
      bankedOutcome raw (BusDualPortRam.classify (toDualRaw raw)) =
        .ready (.banked (toDual (resolvedConfig raw)))) := by
  have h0 : (toDualRaw raw).bDataOrder ≠ .other := by simp [toDualRaw]
  have h1 : ¬ (toDualRaw raw).cachedSameState = true := by
    rcases miss with hm | hm <;> simp [toDualRaw, hm]
  have h2 : ¬ (!(toDualRaw raw).expressionsResolved) = true := by simp [toDualRaw]
  have h3 : ¬ (toDualRaw raw).widths.head? = some 0 := h
  refine ⟨fun hit => h1 (by simpa only [toDualRaw, Bool.and_eq_true] using ((core_cache_iff raw).mp hit)), ?_,
    fun d hd => by rw [hd]; rfl⟩
  unfold BusDualPortRam.classify
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  repeat (first | apply ite_ne_of_ne (by simp) | simp)

theorem banked_core_reuses_saved (raw : RawConfig) (saved : BusDualPortRam.Config)
    (existsCore : raw.existingCore = some saved) (hit : raw.coreCachedSameState = true) :
    bankedOutcome raw (BusDualPortRam.classify (toDualRaw raw)) = .reusedCore saved := by
  rw [(core_cache_iff raw).mpr ⟨by simp [existsCore], hit⟩]
  simp [bankedOutcome, existsCore]

theorem no_banked_core_not_drawn (raw : RawConfig) :
    classify raw ≠ .modelBoundary .bankedCoreNotDrawn := by
  intro h
  unfold classify at h
  by_cases hit : raw.cachedSameState = true
  · rw [ite_eq_left hit] at h; cases h
  rw [ite_eq_right hit] at h
  by_cases h0 : raw.expressionsResolved = false
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases h1 : raw.widths.head? = some 0
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : raw.widths = [] ∨ raw.depth = 0 ∨ raw.initColumns = 0
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : raw.rowParameters = false
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : outerColumnMismatch raw
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  by_cases h5 : nonIntegerFanout raw
  · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  by_cases h6 : maxDepthOf raw.memory < raw.depth
  · rw [ite_eq_left h6] at h
    by_cases miss : raw.existingCore = none ∨ raw.coreCachedSameState = false
    · have hf := banked_core_fresh_on_miss raw h1 miss
      cases hd : BusDualPortRam.classify (toDualRaw raw) with
      | cached => exact hf.1 hd
      | empty => exact hf.2.1 hd
      | _ => rw [hd] at h; simp [bankedOutcome] at h
    · obtain ⟨saved, he⟩ := Option.ne_none_iff_exists'.mp (fun e => miss (.inl e))
      have hit : raw.coreCachedSameState = true := by
        cases ht : raw.coreCachedSameState
        · exact absurd (.inr ht) miss
        · rfl
      rw [banked_core_reuses_saved raw saved he hit] at h
      cases h
  rw [ite_eq_right h6] at h
  revert h
  repeat (first | apply ite_ne_of_ne (by simp) | simp)

/-! ## Source-order precedence -/

/-- The `n_bits(1) == 0` branch precedes every other check after argument
evaluation, including empty initialization data and malformed fanout. -/
theorem first_zero_empty (raw : RawConfig) (tail : List Int)
    (miss : raw.cachedSameState = false) (he : raw.expressionsResolved = true) (hw : raw.widths = 0 :: tail) :
    classify raw = .empty := by
  simp [classify, miss, he, hw]

/-- CASPER-188 (input side): an empty width vector is a guarded source error,
not an index failure. -/
theorem empty_widths_init_error (raw : RawConfig)
    (miss : raw.cachedSameState = false) (he : raw.expressionsResolved = true) (hw : raw.widths = []) :
    classify raw = .sourceError .emptyInit := by
  simp [classify, miss, he, hw]

theorem unresolved_expression_boundary (raw : RawConfig)
    (miss : raw.cachedSameState = false) (he : raw.expressionsResolved = false) :
    classify raw = .modelBoundary .unresolvedMatlabExpression := by
  simp [classify, miss, he]

theorem outer_shape_error_precedence (raw : RawConfig) (first : Int) (tail : List Int)
    (miss : raw.cachedSameState = false) (he : raw.expressionsResolved = true) (hw : raw.widths = first :: tail)
    (hf : first ≠ 0) (hd : raw.depth ≠ 0) (hc : raw.initColumns ≠ 0)
    (hr : raw.rowParameters = true) (hs : outerColumnMismatch raw) :
    classify raw = .sourceError .outerColumnMismatch := by
  simp [classify, miss, he, hw, hf, hd, hc, hr, hs]

/-- The fanout check precedes the depth split and every later check. -/
theorem fanout_error_precedence (raw : RawConfig) (first : Int) (tail : List Int)
    (miss : raw.cachedSameState = false) (he : raw.expressionsResolved = true) (hw : raw.widths = first :: tail)
    (hf : first ≠ 0) (hd : raw.depth ≠ 0) (hc : raw.initColumns ≠ 0)
    (hr : raw.rowParameters = true) (hs : ¬ outerColumnMismatch raw)
    (hn : nonIntegerFanout raw) :
    classify raw = .sourceError .nonIntegerFanout := by
  simp [classify, miss, he, hw, hf, hd, hc, hr, hs, hn]

theorem helper_shape_error_precedence (raw : RawConfig) (first : Int) (tail : List Int)
    (miss : raw.cachedSameState = false) (he : raw.expressionsResolved = true) (hw : raw.widths = first :: tail)
    (hf : first ≠ 0) (hd : raw.depth ≠ 0) (hc : raw.initColumns ≠ 0)
    (hr : raw.rowParameters = true) (hs : ¬ outerColumnMismatch raw)
    (hn : ¬ nonIntegerFanout raw) (hshallow : raw.depth ≤ maxDepthOf raw.memory)
    (hwpos : raw.widths.any (fun w => w < 0) = false)
    (hm : raw.widths.length ≠ raw.binPoints.length) :
    classify raw = .sourceError .helperColumnMismatch := by
  have hm' : tail.length + 1 ≠ raw.binPoints.length := by simpa [hw] using hm
  have hk : ¬ maxDepthOf raw.memory < raw.depth := by omega
  simp only [classify, hwpos]
  simp [miss, he, hw, hf, hd, hc, hr, hs, hn, hk, hm']

/-- A deep array is classified by its private core, with the core's own
source order. -/
theorem deep_array_delegates (raw : RawConfig) (first : Int) (tail : List Int)
    (miss : raw.cachedSameState = false) (he : raw.expressionsResolved = true) (hw : raw.widths = first :: tail)
    (hf : first ≠ 0) (hd : raw.depth ≠ 0) (hc : raw.initColumns ≠ 0)
    (hr : raw.rowParameters = true) (hs : ¬ outerColumnMismatch raw)
    (hn : ¬ nonIntegerFanout raw) (hdeep : maxDepthOf raw.memory < raw.depth) :
    classify raw = bankedOutcome raw (BusDualPortRam.classify (toDualRaw raw)) := by
  simp [classify, miss, he, hw, hf, hd, hc, hr, hs, hn, hdeep]

/-! ## Shallow layout of a Legal configuration -/

theorem shallow_layout (c : Config) (h : c.Legal) (hs : isBanked c = false) :
    layoutWordSize? c = some (chosenWordSize c) := by
  have hl := (h.2.2.2.2.1 ((isBanked_false_iff c).1 hs)).1
  cases hw : layoutWordSize? c with
  | none => rw [hw] at hl; cases hl
  | some w => simp [chosenWordSize, hw]

theorem chosenWordSize_positive (c : Config) (h : c.Legal) (hs : isBanked c = false) :
    0 < chosenWordSize c :=
  wordSize_positive _ _ _ _ (shallow_layout c h hs)

theorem chunkCount_capacity (c : Config) (h : c.Legal) (hs : isBanked c = false) :
    chunkCount c ≤ 204 := by
  have := wordSize_capacity _ _ _ _ (shallow_layout c h hs)
  unfold chunkCount
  omega

/-- The generated tile partition preserves width, has no empty tile, and has
exactly the number of RAM instances the loop builds. -/
theorem chunk_partition (c : Config) (h : c.Legal) (hs : isBanked c = false) :
    (chunkWidths c).sum = totalWidth c ∧
    (chunkWidths c).length = chunkCount c ∧
    (∀ w ∈ chunkWidths c, 0 < w) ∧
    0 < chunkCount c ∧ chunkCount c ≤ 204 := by
  have hp := chosenWordSize_positive c h hs
  exact ⟨bankWidths_sum _ _, bankWidths_length _ _ hp, bankWidths_positive _ _ hp,
    bankCount_positive _ _ h.2.2.2.1 hp, chunkCount_capacity c h hs⟩

theorem chunkWidths_sum (c : Config) : (chunkWidths c).sum = totalWidth c := bankWidths_sum _ _

/-- `validateattributes(replication, ..., 'positive', '<=', ctiv)` holds. -/
theorem replicaCount_bounds (c : Config) (h : c.Legal) (hs : isBanked c = false) :
    0 < replicaCount c ∧ replicaCount c ≤ chunkCount c := by
  have hb := (chunk_partition c h hs).2.2.2.1
  have hf := h.2.2.1
  refine ⟨bankCount_positive _ _ hb hf, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, c.maxFanout = m + 1 := ⟨c.maxFanout - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, chunkCount c = n + 1 := ⟨chunkCount c - 1, by omega⟩
  unfold replicaCount bankCount
  rw [hm, hn]
  apply Nat.div_le_of_le_mul
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem replicaCount_integer_fanout_exact (c : Config) (hpos : 0 < c.maxFanout) :
    replicaCount c = (chunkCount c + c.maxFanout - 1) / c.maxFanout ∧
    chunkCount c ≤ replicaCount c * c.maxFanout ∧
    ∀ r, chunkCount c ≤ r * c.maxFanout → replicaCount c ≤ r := by
  have hrc : replicaCount c = (chunkCount c + c.maxFanout - 1) / c.maxFanout := rfl
  refine ⟨hrc, ?_, ?_⟩
  · rw [hrc]
    have hdm := Nat.div_add_mod (chunkCount c + c.maxFanout - 1) c.maxFanout
    have hml := Nat.mod_lt (chunkCount c + c.maxFanout - 1) hpos
    rw [Nat.mul_comm] at hdm
    omega
  · intro r hr
    rw [hrc]
    have hlt : chunkCount c + c.maxFanout - 1 < (r + 1) * c.maxFanout := by
      rw [Nat.succ_mul]
      omega
    have := (Nat.div_lt_iff_lt_mul hpos).2 hlt
    omega

theorem replica_assignment_in_range (c : Config) (h : c.Legal) (hs : isBanked c = false)
    (bank : Nat) : replicaFor c bank < replicaCount c :=
  Nat.mod_lt _ (replicaCount_bounds c h hs).1

/-! ## Generated structure (lines 208-588 and `draw_banked_single`) -/

structure BankParameters where
  width : Nat
  depth : Nat
  initializedRows : Nat
  readBeforeWrite : Bool
  enablePort : Bool
  latency : Nat
  memory : MemoryKind
  optimization : Optimization
  controlReplica : Nat
  deriving Repr, DecidableEq

/-- Lines 484-495: every RAM has `ram_depth` rows, the first `rtiv` from the
translated matrix and the rest zero (`initVector(ram_depth) = 0`), writes
`Read Before Write`, and has no enable port (`'en','off'`). -/
def bankParameters (c : Config) (bank : Nat) : BankParameters where
  width := ((chunkWidths c)[bank]?).getD 0
  depth := ramDepth c
  initializedRows := c.depth
  readBeforeWrite := true
  enablePort := false
  latency := c.ramLatency
  memory := c.memory
  optimization := c.optimization
  controlReplica := replicaFor c bank

inductive NodeId where
  | addr | din | we | en | misci
  | unsignedAddr | addrZero | rowBus | repAddr | dataDelay | repWe | repEn
  | debusAddr | debusDin | debusWe | debusEn | miscDelay0
  | lastAddr | invalidAddr | invalidAddrDelay | legalAddr | wordInRange
  | legalRow (group : Nat) | simLegal | assertAddrInRange | extendRow (group : Nat)
  | readEn (group : Nat) | writeEn (group : Nat)
  | ram (index : Nat) | validDelayNode | miscDelay1 | bussify | dout | dvalid | misco
  | bankedCore | idleAddrB | idleWeB | unusedB
  deriving Repr, DecidableEq

inductive Relation where
  | greater | atMost
  deriving Repr, DecidableEq

inductive LogicOp where
  | and | or
  deriving Repr, DecidableEq

inductive Primitive where
  | input (port : Nat)
  | output (port : Nat)
  | reinterpretUnsigned
  | constant (value width : Nat)
  | booleanConstant (value : Bool)
  | logical (op : LogicOp) (inputs : Nat)
  | relational (relation : Relation)
  | inverter
  | convert (width : Nat)
  | replicate (copies latency : Nat) (implementation : Implementation)
  | delay (latency : Nat) (retiming : Bool)
  | expand (widths : List Nat) (boolean : Bool)
  | memory (parameters : BankParameters)
  | create (inputs : Nat)
  | gatewayOut
  | assertion
  | dualCore (core : BusDualPortRam.Config)
  | terminator
  deriving Repr, DecidableEq

structure Node where
  id : NodeId
  primitive : Primitive
  deriving Repr, DecidableEq

/-- Wire ports are one-based, as in the pinned MATLAB add_line calls. -/
structure Wire where
  source : NodeId
  sourcePort : Nat
  target : NodeId
  targetPort : Nat
  deriving Repr, DecidableEq

/-- `ram_depth > rtiv && 2^row_bits > rtiv`: the per-slice row checks. -/
def hasWordCheck (c : Config) : Bool :=
  decide (c.depth < ramDepth c) && decide (c.depth < 2 ^ rowBits c)
/-- `~async_read && ram_depth > rtiv`: the simulation-only range assertion. -/
def hasAssertion (c : Config) : Bool := !c.asyncMode && decide (c.depth < ramDepth c)
/-- `addr_bits > row_bits`: zero-extending converters before the RAM address. -/
def needsExtend (c : Config) : Bool := decide (rowBits c < addrBits c)
/-- `rtiv > 1` replicates `row_bus`; a one-row array replicates `addr_zero`. -/
def addrSource (c : Config) : NodeId := if 1 < c.depth then .rowBus else .addrZero
def inRangeSource (c : Config) : NodeId := if hasWordCheck c then .wordInRange else .legalAddr
/-- `accepted`: the range flag, ANDed with the group's EN when asynchronous. -/
def acceptedSource (c : Config) (group : Nat) : NodeId :=
  if c.asyncMode then .readEn group else inRangeSource c
def rowSource (c : Config) (group : Nat) : NodeId × Nat :=
  if needsExtend c then (.extendRow group, 1) else (.debusAddr, group)
/-- One-based replica groups. -/
def groups (c : Config) : List Nat := (List.range (replicaCount c)).map (· + 1)

def groupNodes (c : Config) (group : Nat) : List Node :=
  (if hasWordCheck c then [⟨.legalRow group, .relational .atMost⟩] else []) ++
  (if needsExtend c then [⟨.extendRow group, .convert (addrBits c)⟩] else []) ++
  (if c.asyncMode then [⟨.readEn group, .logical .and 2⟩] else []) ++
  [⟨.writeEn group, .logical .and 2⟩]

def bankNode (c : Config) (index : Nat) : Node := ⟨.ram index, .memory (bankParameters c index)⟩

def shallowNodes (c : Config) : List Node :=
  [⟨.addr, .input 1⟩, ⟨.din, .input 2⟩, ⟨.we, .input 3⟩,
   ⟨.unsignedAddr, .reinterpretUnsigned⟩, ⟨.addrZero, .constant 0 (rowBits c)⟩] ++
  (if 1 < c.depth then [⟨.rowBus, .logical .or 2⟩] else []) ++
  [⟨.repAddr, .replicate (replicaCount c) (addrDelay c) c.implementations.addr⟩,
   ⟨.dataDelay, .delay (dinDelay c) (retiming c.implementations.din)⟩,
   ⟨.repWe, .replicate (replicaCount c) (weDelay c) c.implementations.we⟩,
   ⟨.debusAddr, .expand (List.replicate (replicaCount c) (rowBits c)) false⟩,
   ⟨.debusDin, .expand (chunkWidths c) false⟩,
   ⟨.debusWe, .expand (List.replicate (replicaCount c) 1) true⟩,
   ⟨.lastAddr, .constant (c.depth - 1) (addrBits c)⟩,
   ⟨.invalidAddr, .relational .greater⟩,
   ⟨.invalidAddrDelay, .delay (addrDelay c) true⟩,
   ⟨.legalAddr, .inverter⟩,
   ⟨.bussify, .create (chunkCount c)⟩, ⟨.dout, .output 1⟩] ++
  (if hasWordCheck c then [⟨.wordInRange, .logical .and (replicaCount c + 1)⟩] else []) ++
  (if hasAssertion c then [⟨.simLegal, .gatewayOut⟩, ⟨.assertAddrInRange, .assertion⟩] else []) ++
  (groups c).flatMap (groupNodes c) ++
  (List.range (chunkCount c)).map (bankNode c) ++
  (if c.asyncMode then
    [⟨.en, .input 4⟩,
     ⟨.repEn, .replicate (replicaCount c) (enDelay c) c.implementations.en⟩,
     ⟨.debusEn, .expand (List.replicate (replicaCount c) 1) true⟩,
     ⟨.validDelayNode, .delay c.ramLatency true⟩,
     ⟨.dvalid, .output 2⟩] else []) ++
  (if c.misc then
    [⟨.misci, .input (if c.asyncMode then 5 else 4)⟩,
     ⟨.miscDelay0, .delay (addrDelay c) true⟩,
     ⟨.miscDelay1, .delay c.ramLatency true⟩,
     ⟨.misco, .output (if c.asyncMode then 3 else 2)⟩] else [])

def groupWires (c : Config) (group : Nat) : List Wire :=
  (if hasWordCheck c then
    [⟨.debusAddr, group, .legalRow group, 1⟩, ⟨.lastAddr, 1, .legalRow group, 2⟩,
     ⟨.legalRow group, 1, .wordInRange, group + 1⟩] else []) ++
  (if needsExtend c then [⟨.debusAddr, group, .extendRow group, 1⟩] else []) ++
  (if c.asyncMode then
    [⟨.debusEn, group, .readEn group, 1⟩, ⟨inRangeSource c, 1, .readEn group, 2⟩] else []) ++
  [⟨.debusWe, group, .writeEn group, 1⟩, ⟨acceptedSource c group, 1, .writeEn group, 2⟩]

/-- Lines 504-507: RAM `i` takes its group's row, its own data slice and its
group's qualified write. -/
def bankWires (c : Config) (index : Nat) : List Wire :=
  [⟨(rowSource c (replicaFor c index + 1)).1, (rowSource c (replicaFor c index + 1)).2,
     .ram index, 1⟩,
   ⟨.debusDin, index + 1, .ram index, 2⟩,
   ⟨.writeEn (replicaFor c index + 1), 1, .ram index, 3⟩,
   ⟨.ram index, 1, .bussify, index + 1⟩]

def shallowWires (c : Config) : List Wire :=
  [⟨.addr, 1, .unsignedAddr, 1⟩] ++
  (if 1 < c.depth then [⟨.unsignedAddr, 1, .rowBus, 1⟩, ⟨.addrZero, 1, .rowBus, 2⟩] else []) ++
  [⟨addrSource c, 1, .repAddr, 1⟩, ⟨.din, 1, .dataDelay, 1⟩, ⟨.we, 1, .repWe, 1⟩,
   ⟨.repAddr, 1, .debusAddr, 1⟩, ⟨.dataDelay, 1, .debusDin, 1⟩, ⟨.repWe, 1, .debusWe, 1⟩,
   ⟨.unsignedAddr, 1, .invalidAddr, 1⟩, ⟨.lastAddr, 1, .invalidAddr, 2⟩,
   ⟨.invalidAddr, 1, .invalidAddrDelay, 1⟩, ⟨.invalidAddrDelay, 1, .legalAddr, 1⟩,
   ⟨.bussify, 1, .dout, 1⟩] ++
  (if hasWordCheck c then [⟨.legalAddr, 1, .wordInRange, 1⟩] else []) ++
  (if hasAssertion c then
    [⟨inRangeSource c, 1, .simLegal, 1⟩, ⟨.simLegal, 1, .assertAddrInRange, 1⟩] else []) ++
  (groups c).flatMap (groupWires c) ++
  (List.range (chunkCount c)).flatMap (bankWires c) ++
  (if c.asyncMode then
    [⟨.en, 1, .repEn, 1⟩, ⟨.repEn, 1, .debusEn, 1⟩,
     ⟨acceptedSource c (replicaCount c), 1, .validDelayNode, 1⟩,
     ⟨.validDelayNode, 1, .dvalid, 1⟩] else []) ++
  (if c.misc then
    [⟨.misci, 1, .miscDelay0, 1⟩, ⟨.miscDelay0, 1, .miscDelay1, 1⟩,
     ⟨.miscDelay1, 1, .misco, 1⟩] else [])

/-- `next = 5 + 2*block_ram`: the core port of `en`. -/
def enCorePort (c : Config) : Nat := 5 + 2 * (if c.memory = .blockRam then 1 else 0)
def miscCorePort (c : Config) : Nat := enCorePort c + (if c.asyncMode then 1 else 0)
/-- `index + (index > 1)`: the core output of the parent's `misco`. -/
def miscOutPort (c : Config) : Nat := if c.asyncMode then 4 else 3

def wrapperNodes (c : Config) (core : BusDualPortRam.Config) : List Node :=
  [⟨.bankedCore, .dualCore core⟩, ⟨.idleAddrB, .constant 0 (ceilLog2 c.depth)⟩,
   ⟨.unusedB, .terminator⟩, ⟨.addr, .input 1⟩, ⟨.din, .input 2⟩, ⟨.we, .input 3⟩,
   ⟨.dout, .output 1⟩] ++
  (if c.memory = .blockRam then [⟨.idleWeB, .booleanConstant false⟩] else []) ++
  (if c.asyncMode then [⟨.en, .input 4⟩, ⟨.dvalid, .output 2⟩] else []) ++
  (if c.misc then
    [⟨.misci, .input (if c.asyncMode then 5 else 4)⟩,
     ⟨.misco, .output (if c.asyncMode then 3 else 2)⟩] else [])

def bankedNodes (c : Config) : List Node := wrapperNodes c (toDual c)

def bankedWires (c : Config) : List Wire :=
  [⟨.addr, 1, .bankedCore, 1⟩, ⟨.din, 1, .bankedCore, 2⟩, ⟨.we, 1, .bankedCore, 3⟩,
   ⟨.idleAddrB, 1, .bankedCore, 4⟩] ++
  (if c.memory = .blockRam then
    [⟨.din, 1, .bankedCore, 5⟩, ⟨.idleWeB, 1, .bankedCore, 6⟩] else []) ++
  (if c.asyncMode then [⟨.en, 1, .bankedCore, enCorePort c⟩] else []) ++
  (if c.misc then [⟨.misci, 1, .bankedCore, miscCorePort c⟩] else []) ++
  [⟨.bankedCore, 2, .unusedB, 1⟩, ⟨.bankedCore, 1, .dout, 1⟩] ++
  (if c.asyncMode then [⟨.bankedCore, 3, .dvalid, 1⟩] else []) ++
  (if c.misc then [⟨.bankedCore, miscOutPort c, .misco, 1⟩] else [])

def generatedNodes (c : Config) : List Node :=
  if isBanked c then bankedNodes c else shallowNodes c

def generatedWires (c : Config) : List Wire :=
  if isBanked c then bankedWires c else shallowWires c

/-- On a parent hit the whole prior drawing survives. On a child hit
only the wrapper is rewired. The saved core descriptor is retained even
when a stale hash makes it disagree with the requested arguments. -/
def drawingAfter (raw : RawConfig) (previous : List Node × List Wire) :
    Option (List Node × List Wire) :=
  match classify raw with
  | .cached => some previous
  | .reusedCore saved =>
    some (wrapperNodes (resolvedConfig raw) saved, bankedWires (resolvedConfig raw))
  | .empty => some ([], [])
  | .ready _ => some (generatedNodes (resolvedConfig raw), generatedWires (resolvedConfig raw))
  | .sourceError _ | .modelBoundary _ => none

theorem cached_drawing_unchanged (raw : RawConfig) (previous : List Node × List Wire)
    (hit : raw.cachedSameState = true) : drawingAfter raw previous = some previous := by
  simp [drawingAfter, parent_cache_hit raw hit]

theorem reused_core_preserved (raw : RawConfig) (previous : List Node × List Wire)
    (saved : BusDualPortRam.Config) (hit : classify raw = .reusedCore saved) :
    let c := resolvedConfig raw
    drawingAfter raw previous = some (wrapperNodes c saved, bankedWires c) ∧
    (⟨.bankedCore, .dualCore saved⟩ : Node) ∈ wrapperNodes c saved := by
  simp [drawingAfter, hit, wrapperNodes]

/-- Reuse of the requested canonical child recovers the same wrapper
graph. A cache hit by itself supplies no equality of the arguments. -/
theorem matching_child_drawing (raw : RawConfig) (previous : List Node × List Wire)
    (hb : isBanked (resolvedConfig raw) = true)
    (hit : classify raw = .reusedCore (toDual (resolvedConfig raw))) :
    drawingAfter raw previous =
      some (generatedNodes (resolvedConfig raw), generatedWires (resolvedConfig raw)) := by
  simp [drawingAfter, hit, generatedNodes, generatedWires, hb, bankedNodes]

/-- Drawing version 6 RAMs are free-running read-before-write primitives with
`ram_depth` rows, `rtiv` of them initialized. -/
theorem ram_free_running (c : Config) (bank : Nat) :
    (bankParameters c bank).enablePort = false ∧
    (bankParameters c bank).readBeforeWrite = true ∧
    (bankParameters c bank).depth = ramDepth c ∧
    (bankParameters c bank).initializedRows = c.depth ∧
    (bankParameters c bank).latency = c.ramLatency ∧
    (bankParameters c bank).controlReplica = bank % replicaCount c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem group_mem (c : Config) (bank : Nat) (hr : 0 < replicaCount c) :
    replicaFor c bank + 1 ∈ groups c :=
  List.mem_map.mpr ⟨replicaFor c bank, List.mem_range.mpr (Nat.mod_lt _ hr), rfl⟩

/-- Every RAM's write port is its group's `write_en`, the AND of the group's
registered WE slice and `accepted` (the range flag, and on an asynchronous
port the registered EN); its address port is its group's row slice. -/
theorem write_strobe_wiring (c : Config) (bank : Nat) (hb : bank < chunkCount c)
    (hr : 0 < replicaCount c) :
    (⟨.writeEn (replicaFor c bank + 1), 1, .ram bank, 3⟩ : Wire) ∈ shallowWires c ∧
    (⟨.debusWe, replicaFor c bank + 1, .writeEn (replicaFor c bank + 1), 1⟩ : Wire) ∈
      shallowWires c ∧
    (⟨acceptedSource c (replicaFor c bank + 1), 1, .writeEn (replicaFor c bank + 1), 2⟩ : Wire) ∈
      shallowWires c ∧
    (⟨(rowSource c (replicaFor c bank + 1)).1, (rowSource c (replicaFor c bank + 1)).2,
      .ram bank, 1⟩ : Wire) ∈ shallowWires c := by
  have hg := group_mem c bank hr
  have hbank : ∀ w ∈ bankWires c bank, w ∈ shallowWires c := by
    intro w hw
    have hm : w ∈ (List.range (chunkCount c)).flatMap (bankWires c) :=
      List.mem_flatMap.mpr ⟨bank, List.mem_range.mpr hb, hw⟩
    simp only [shallowWires, List.mem_append, hm, or_true, true_or]
  have hgroup : ∀ w ∈ groupWires c (replicaFor c bank + 1), w ∈ shallowWires c := by
    intro w hw
    have hm : w ∈ (groups c).flatMap (groupWires c) := List.mem_flatMap.mpr ⟨_, hg, hw⟩
    simp only [shallowWires, List.mem_append, hm, or_true, true_or]
  refine ⟨hbank _ (by simp [bankWires]), hgroup _ (by simp [groupWires]),
    hgroup _ (by simp [groupWires]), hbank _ (by simp [bankWires])⟩

/-- CASPER-024 (structure): an asynchronous port's read token is the group's
registered EN AND the range flag, and `den` delays the token, not a stalled
enable, by `bram_latency` onto `dvalid`. -/
theorem read_token_wiring (c : Config) (ha : c.asyncMode = true) :
    (∀ group ∈ groups c,
      (⟨.debusEn, group, .readEn group, 1⟩ : Wire) ∈ shallowWires c ∧
      (⟨inRangeSource c, 1, .readEn group, 2⟩ : Wire) ∈ shallowWires c) ∧
    (⟨.readEn (replicaCount c), 1, .validDelayNode, 1⟩ : Wire) ∈ shallowWires c ∧
    (⟨.validDelayNode, 1, .dvalid, 1⟩ : Wire) ∈ shallowWires c ∧
    (⟨.validDelayNode, .delay c.ramLatency true⟩ : Node) ∈ shallowNodes c := by
  refine ⟨fun group hg => ?_, ?_, ?_, ?_⟩
  · have hgroup : ∀ w ∈ groupWires c group, w ∈ shallowWires c := by
      intro w hw
      have hm : w ∈ (groups c).flatMap (groupWires c) := List.mem_flatMap.mpr ⟨_, hg, hw⟩
      simp only [shallowWires, List.mem_append, hm, or_true, true_or]
    exact ⟨hgroup _ (by simp [groupWires, ha]), hgroup _ (by simp [groupWires, ha])⟩
  · simp [shallowWires, acceptedSource, ha]
  · simp [shallowWires, ha]
  · simp [shallowNodes, ha]

/-- The range flag compares the full unsigned input with `rtiv-1` and is
registered by `addr_latency` (`invalid_addr_d`, zero-initialized) before the
inverter. -/
theorem range_check_wiring (c : Config) :
    (⟨.addr, 1, .unsignedAddr, 1⟩ : Wire) ∈ shallowWires c ∧
    (⟨.unsignedAddr, 1, .invalidAddr, 1⟩ : Wire) ∈ shallowWires c ∧
    (⟨.lastAddr, 1, .invalidAddr, 2⟩ : Wire) ∈ shallowWires c ∧
    (⟨.invalidAddr, 1, .invalidAddrDelay, 1⟩ : Wire) ∈ shallowWires c ∧
    (⟨.invalidAddrDelay, 1, .legalAddr, 1⟩ : Wire) ∈ shallowWires c ∧
    (⟨.lastAddr, .constant (c.depth - 1) (addrBits c)⟩ : Node) ∈ shallowNodes c ∧
    (⟨.invalidAddr, .relational .greater⟩ : Node) ∈ shallowNodes c ∧
    (⟨.invalidAddrDelay, .delay (addrDelay c) true⟩ : Node) ∈ shallowNodes c ∧
    (⟨.legalAddr, .inverter⟩ : Node) ∈ shallowNodes c := by
  simp [shallowWires, shallowNodes]

/-- CASPER-079 (structure): `dmisc0` uses `addr_latency`, the latency of the
address replicate. -/
theorem misc_follows_address (c : Config) (hm : c.misc = true) :
    (⟨.miscDelay0, .delay (addrDelay c) true⟩ : Node) ∈ shallowNodes c ∧
    (⟨.miscDelay1, .delay c.ramLatency true⟩ : Node) ∈ shallowNodes c ∧
    (⟨.repAddr, .replicate (replicaCount c) (addrDelay c) c.implementations.addr⟩ : Node) ∈
      shallowNodes c := by
  simp [shallowNodes, hm]

/-- CASPER-188 (structure): a one-row array replicates the constant
`addr_zero` of one row bit, so every RAM address is the constant row zero;
the input address only drives `unsigned_addr`, i.e. the range check. -/
theorem depth_one_address_tied_zero_structure (c : Config) (h : c.depth = 1) :
    addrSource c = .addrZero ∧ rowBits c = 1 ∧
    (⟨.addrZero, 1, .repAddr, 1⟩ : Wire) ∈ shallowWires c ∧
    (⟨.addrZero, .constant 0 1⟩ : Node) ∈ shallowNodes c ∧
    (⟨.addr, 1, .unsignedAddr, 1⟩ : Wire) ∈ shallowWires c := by
  have hr : rowBits c = 1 := by
    unfold rowBits ceilLog2 BusDualPortRam.ceilLog2
    rw [h]
    rfl
  have ha : addrSource c = .addrZero := by simp [addrSource, h]
  exact ⟨ha, hr, by simp [shallowWires, ha], by simp [shallowNodes, hr], by simp [shallowWires]⟩

/-- `draw_banked_single` wires each parent port to the core port of the same
role: `addr`, `din`, `we` to A, the idle constants to B, `en` to `ena`,
`misci` to `misci`; `dout` from A, `dvalid` from `dvalida`, `misco` from
`misco`. -/
theorem banked_ports_match_core (c : Config) :
    (BusDualPortRam.inputPorts (toDual c)).take 4 = ["addra", "dina", "wea", "addrb"] ∧
    (c.memory = .blockRam →
      (BusDualPortRam.inputPorts (toDual c))[4]? = some "dinb" ∧
      (BusDualPortRam.inputPorts (toDual c))[5]? = some "web") ∧
    (c.asyncMode = true → (BusDualPortRam.inputPorts (toDual c))[enCorePort c - 1]? = some "ena") ∧
    (c.misc = true → (BusDualPortRam.inputPorts (toDual c))[miscCorePort c - 1]? = some "misci") ∧
    (BusDualPortRam.outputPorts (toDual c)).take 2 = ["A", "B"] ∧
    (c.asyncMode = true → (BusDualPortRam.outputPorts (toDual c))[2]? = some "dvalida") ∧
    (c.misc = true → (BusDualPortRam.outputPorts (toDual c))[miscOutPort c - 1]? = some "misco") := by
  cases hm : c.memory <;> cases ha : c.asyncMode <;> cases hx : c.misc <;>
    simp [BusDualPortRam.inputPorts, BusDualPortRam.outputPorts, toDual, dualMemory, hm, ha, hx,
      enCorePort, miscCorePort, miscOutPort]

/-! ## Connectivity of the actual generated drawing -/

theorem bank_parameters_match_source (c : Config) (bank : Nat) :
    bankParameters c bank =
      ⟨((chunkWidths c)[bank]?).getD 0, ramDepth c, c.depth, true, false,
        c.ramLatency, c.memory, c.optimization, bank % replicaCount c⟩ := rfl

theorem generated_bank_present (c : Config) (hs : isBanked c = false)
    (i : Nat) (hi : i < chunkCount c) :
    (⟨.ram i, .memory (bankParameters c i)⟩ : Node) ∈ generatedNodes c := by
  have hm : (⟨.ram i, .memory (bankParameters c i)⟩ : Node) ∈
      (List.range (chunkCount c)).map (bankNode c) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  simp only [generatedNodes, hs, Bool.false_eq_true, ↓reduceIte, shallowNodes,
    List.mem_append, hm, or_true, true_or]

theorem generated_bank_wiring (c : Config) (hs : isBanked c = false)
    (i : Nat) (hi : i < chunkCount c) : bankWires c i ⊆ generatedWires c := by
  intro w hw
  have hm : w ∈ (List.range (chunkCount c)).flatMap (bankWires c) :=
    List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hw⟩
  simp only [generatedWires, hs, Bool.false_eq_true, ↓reduceIte, shallowWires,
    List.mem_append, hm, or_true, true_or]

/-- From din through the registered split and every indexed RAM to dout.
The selected replica supplies the address and the qualified write strobe. -/
theorem bank_has_read_write_connections (c : Config) (hs : isBanked c = false)
    (i : Nat) (hi : i < chunkCount c) :
    let g := replicaFor c i + 1
    (⟨.din, .input 2⟩ : Node) ∈ generatedNodes c ∧
    (⟨.dataDelay, .delay (dinDelay c) (retiming c.implementations.din)⟩ : Node) ∈ generatedNodes c ∧
    (⟨.debusDin, .expand (chunkWidths c) false⟩ : Node) ∈ generatedNodes c ∧
    (⟨.ram i, .memory (bankParameters c i)⟩ : Node) ∈ generatedNodes c ∧
    (⟨.bussify, .create (chunkCount c)⟩ : Node) ∈ generatedNodes c ∧
    (⟨.dout, .output 1⟩ : Node) ∈ generatedNodes c ∧
    (⟨.din, 1, .dataDelay, 1⟩ : Wire) ∈ generatedWires c ∧
    (⟨.dataDelay, 1, .debusDin, 1⟩ : Wire) ∈ generatedWires c ∧
    (⟨(rowSource c g).1, (rowSource c g).2, .ram i, 1⟩ : Wire) ∈ generatedWires c ∧
    (⟨.debusDin, i+1, .ram i, 2⟩ : Wire) ∈ generatedWires c ∧
    (⟨.writeEn g, 1, .ram i, 3⟩ : Wire) ∈ generatedWires c ∧
    (⟨.ram i, 1, .bussify, i+1⟩ : Wire) ∈ generatedWires c ∧
    (⟨.bussify, 1, .dout, 1⟩ : Wire) ∈ generatedWires c := by
  have hw := generated_bank_wiring c hs i hi
  refine ⟨?_, ?_, ?_, generated_bank_present c hs i hi, ?_, ?_, ?_, ?_,
    hw (by simp [bankWires]), hw (by simp [bankWires]), hw (by simp [bankWires]),
    hw (by simp [bankWires]), ?_⟩ <;>
    simp [generatedNodes, generatedWires, hs, shallowNodes, shallowWires]

theorem generated_group_path (c : Config) (hs : isBanked c = false)
    (g : Nat) (hg : g ∈ groups c) :
    (⟨.writeEn g, .logical .and 2⟩ : Node) ∈ generatedNodes c ∧
    (⟨.debusWe, g, .writeEn g, 1⟩ : Wire) ∈ generatedWires c ∧
    (⟨acceptedSource c g, 1, .writeEn g, 2⟩ : Wire) ∈ generatedWires c ∧
    (needsExtend c = true →
      (⟨.extendRow g, .convert (addrBits c)⟩ : Node) ∈ generatedNodes c ∧
      (⟨.debusAddr, g, .extendRow g, 1⟩ : Wire) ∈ generatedWires c) ∧
    (hasWordCheck c = true →
      (⟨.wordInRange, .logical .and (replicaCount c + 1)⟩ : Node) ∈ generatedNodes c ∧
      (⟨.legalAddr, 1, .wordInRange, 1⟩ : Wire) ∈ generatedWires c ∧
      (⟨.legalRow g, .relational .atMost⟩ : Node) ∈ generatedNodes c ∧
      (⟨.debusAddr, g, .legalRow g, 1⟩ : Wire) ∈ generatedWires c ∧
      (⟨.lastAddr, 1, .legalRow g, 2⟩ : Wire) ∈ generatedWires c ∧
      (⟨.legalRow g, 1, .wordInRange, g+1⟩ : Wire) ∈ generatedWires c) ∧
    (c.asyncMode = true →
      (⟨.readEn g, .logical .and 2⟩ : Node) ∈ generatedNodes c ∧
      (⟨.debusEn, g, .readEn g, 1⟩ : Wire) ∈ generatedWires c ∧
      (⟨inRangeSource c, 1, .readEn g, 2⟩ : Wire) ∈ generatedWires c) := by
  have hn : groupNodes c g ⊆ generatedNodes c := by
    intro n hx
    have hm : n ∈ (groups c).flatMap (groupNodes c) := List.mem_flatMap.mpr ⟨_, hg, hx⟩
    simp only [generatedNodes, hs, Bool.false_eq_true, ↓reduceIte, shallowNodes,
      List.mem_append, hm, or_true, true_or]
  have hw : groupWires c g ⊆ generatedWires c := by
    intro w hx
    have hm : w ∈ (groups c).flatMap (groupWires c) := List.mem_flatMap.mpr ⟨_, hg, hx⟩
    simp only [generatedWires, hs, Bool.false_eq_true, ↓reduceIte, shallowWires,
      List.mem_append, hm, or_true, true_or]
  refine ⟨hn (by simp [groupNodes]), hw (by simp [groupWires]), hw (by simp [groupWires]),
    fun he => ⟨hn (by simp [groupNodes, he]), hw (by simp [groupWires, he])⟩,
    fun hc => ⟨by simp [generatedNodes, hs, shallowNodes, hc],
      by simp [generatedWires, hs, shallowWires, hc], hn (by simp [groupNodes, hc]),
      hw (by simp [groupWires, hc]), hw (by simp [groupWires, hc]),
      hw (by simp [groupWires, hc])⟩,
    fun ha => ⟨hn (by simp [groupNodes, ha]), hw (by simp [groupWires, ha]),
      hw (by simp [groupWires, ha])⟩⟩

theorem generated_control_nodes (c : Config) (hs : isBanked c = false) :
    (⟨.addr, .input 1⟩ : Node) ∈ generatedNodes c ∧
    (⟨.we, .input 3⟩ : Node) ∈ generatedNodes c ∧
    (⟨.unsignedAddr, .reinterpretUnsigned⟩ : Node) ∈ generatedNodes c ∧
    (⟨.addrZero, .constant 0 (rowBits c)⟩ : Node) ∈ generatedNodes c ∧
    (1 < c.depth → (⟨.rowBus, .logical .or 2⟩ : Node) ∈ generatedNodes c) ∧
    (⟨.repAddr, .replicate (replicaCount c) (addrDelay c) c.implementations.addr⟩ : Node)
      ∈ generatedNodes c ∧
    (⟨.debusAddr, .expand (List.replicate (replicaCount c) (rowBits c)) false⟩ : Node)
      ∈ generatedNodes c ∧
    (⟨.repWe, .replicate (replicaCount c) (weDelay c) c.implementations.we⟩ : Node)
      ∈ generatedNodes c ∧
    (⟨.debusWe, .expand (List.replicate (replicaCount c) 1) true⟩ : Node) ∈ generatedNodes c ∧
    (hasAssertion c = true →
      (⟨.simLegal, .gatewayOut⟩ : Node) ∈ generatedNodes c ∧
      (⟨.assertAddrInRange, .assertion⟩ : Node) ∈ generatedNodes c) ∧
    (c.asyncMode = true →
      (⟨.en, .input 4⟩ : Node) ∈ generatedNodes c ∧
      (⟨.repEn, .replicate (replicaCount c) (enDelay c) c.implementations.en⟩ : Node)
        ∈ generatedNodes c ∧
      (⟨.debusEn, .expand (List.replicate (replicaCount c) 1) true⟩ : Node) ∈ generatedNodes c ∧
      (⟨.validDelayNode, .delay c.ramLatency true⟩ : Node) ∈ generatedNodes c ∧
      (⟨.dvalid, .output 2⟩ : Node) ∈ generatedNodes c) ∧
    (c.misc = true →
      (⟨.misci, .input (if c.asyncMode then 5 else 4)⟩ : Node) ∈ generatedNodes c ∧
      (⟨.miscDelay0, .delay (addrDelay c) true⟩ : Node) ∈ generatedNodes c ∧
      (⟨.miscDelay1, .delay c.ramLatency true⟩ : Node) ∈ generatedNodes c ∧
      (⟨.misco, .output (if c.asyncMode then 3 else 2)⟩ : Node) ∈ generatedNodes c) := by
  simp (config := { contextual := true }) only [generatedNodes, hs, Bool.false_eq_true,
    ↓reduceIte, shallowNodes, List.mem_append, List.mem_cons, or_true, true_or, and_self,
    implies_true]

theorem generated_control_paths (c : Config) (hs : isBanked c = false) :
    (⟨.addr, 1, .unsignedAddr, 1⟩ : Wire) ∈ generatedWires c ∧
    (1 < c.depth →
      (⟨.unsignedAddr, 1, .rowBus, 1⟩ : Wire) ∈ generatedWires c ∧
      (⟨.addrZero, 1, .rowBus, 2⟩ : Wire) ∈ generatedWires c) ∧
    (⟨addrSource c, 1, .repAddr, 1⟩ : Wire) ∈ generatedWires c ∧
    (⟨.repAddr, 1, .debusAddr, 1⟩ : Wire) ∈ generatedWires c ∧
    (⟨.we, 1, .repWe, 1⟩ : Wire) ∈ generatedWires c ∧
    (⟨.repWe, 1, .debusWe, 1⟩ : Wire) ∈ generatedWires c ∧
    (hasAssertion c = true →
      (⟨inRangeSource c, 1, .simLegal, 1⟩ : Wire) ∈ generatedWires c ∧
      (⟨.simLegal, 1, .assertAddrInRange, 1⟩ : Wire) ∈ generatedWires c) ∧
    (c.asyncMode = true →
      (⟨.en, 1, .repEn, 1⟩ : Wire) ∈ generatedWires c ∧
      (⟨.repEn, 1, .debusEn, 1⟩ : Wire) ∈ generatedWires c ∧
      (⟨.readEn (replicaCount c), 1, .validDelayNode, 1⟩ : Wire) ∈ generatedWires c ∧
      (⟨.validDelayNode, 1, .dvalid, 1⟩ : Wire) ∈ generatedWires c) ∧
    (c.misc = true →
      (⟨.misci, 1, .miscDelay0, 1⟩ : Wire) ∈ generatedWires c ∧
      (⟨.miscDelay0, 1, .miscDelay1, 1⟩ : Wire) ∈ generatedWires c ∧
      (⟨.miscDelay1, 1, .misco, 1⟩ : Wire) ∈ generatedWires c) := by
  refine ⟨?_, fun h => ?_, ?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp_all only [generatedWires, Bool.false_eq_true, ↓reduceIte, shallowWires,
      acceptedSource, List.mem_append, List.mem_cons, or_true, true_or, and_self]

/-- All public and idle paths, including the skipped B output index. -/
theorem banked_wrapper_connected (c : Config) (hb : isBanked c = true) :
    (⟨.bankedCore, .dualCore (toDual c)⟩ : Node) ∈ generatedNodes c ∧
    (⟨.idleAddrB, .constant 0 (ceilLog2 c.depth)⟩ : Node) ∈ generatedNodes c ∧
    (⟨.unusedB, .terminator⟩ : Node) ∈ generatedNodes c ∧
    (⟨.addr, .input 1⟩ : Node) ∈ generatedNodes c ∧
    (⟨.din, .input 2⟩ : Node) ∈ generatedNodes c ∧
    (⟨.we, .input 3⟩ : Node) ∈ generatedNodes c ∧
    (⟨.dout, .output 1⟩ : Node) ∈ generatedNodes c ∧
    (⟨.addr, 1, .bankedCore, 1⟩ : Wire) ∈ generatedWires c ∧
    (⟨.din, 1, .bankedCore, 2⟩ : Wire) ∈ generatedWires c ∧
    (⟨.we, 1, .bankedCore, 3⟩ : Wire) ∈ generatedWires c ∧
    (⟨.idleAddrB, 1, .bankedCore, 4⟩ : Wire) ∈ generatedWires c ∧
    (⟨.bankedCore, 2, .unusedB, 1⟩ : Wire) ∈ generatedWires c ∧
    (⟨.bankedCore, 1, .dout, 1⟩ : Wire) ∈ generatedWires c ∧
    (c.memory = .blockRam →
      (⟨.idleWeB, .booleanConstant false⟩ : Node) ∈ generatedNodes c ∧
      (⟨.din, 1, .bankedCore, 5⟩ : Wire) ∈ generatedWires c ∧
      (⟨.idleWeB, 1, .bankedCore, 6⟩ : Wire) ∈ generatedWires c) ∧
    (c.asyncMode = true →
      (⟨.en, .input 4⟩ : Node) ∈ generatedNodes c ∧
      (⟨.dvalid, .output 2⟩ : Node) ∈ generatedNodes c ∧
      (⟨.en, 1, .bankedCore, enCorePort c⟩ : Wire) ∈ generatedWires c ∧
      (⟨.bankedCore, 3, .dvalid, 1⟩ : Wire) ∈ generatedWires c) ∧
    (c.misc = true →
      (⟨.misci, .input (if c.asyncMode then 5 else 4)⟩ : Node) ∈ generatedNodes c ∧
      (⟨.misco, .output (if c.asyncMode then 3 else 2)⟩ : Node) ∈ generatedNodes c ∧
      (⟨.misci, 1, .bankedCore, miscCorePort c⟩ : Wire) ∈ generatedWires c ∧
      (⟨.bankedCore, miscOutPort c, .misco, 1⟩ : Wire) ∈ generatedWires c) := by
  simp (config := { contextual := true }) [generatedNodes, generatedWires, hb,
    bankedNodes, wrapperNodes, bankedWires]

/-- The generated wrapper contains the precise core whose internal memories
and RAM wires are covered by the dual-port graph theorems. -/
theorem banked_generated_ram (c : Config) (hb : isBanked c = true) (b k : Nat)
    (hbank : b < BusDualPortRam.bankCount (toDual c))
    (hk : k < BusDualPortRam.chunkCount (toDual c)) :
    let d := toDual c
    (⟨.bankedCore, .dualCore d⟩ : Node) ∈ generatedNodes c ∧
    BusDualPortRam.ramNode d b k ∈ BusDualPortRam.generatedNodes d ∧
    (BusDualPortRam.ramParameters d b k).memory = dualMemory c.memory ∧
    (BusDualPortRam.ramParameters d b k).optimization = dualOptimization c.optimization ∧
    (BusDualPortRam.ramParameters d b k).latency = c.ramLatency ∧
    BusDualPortRam.ramWires d b k ⊆ BusDualPortRam.generatedWires d :=
  ⟨(banked_wrapper_connected c hb).1, BusDualPortRam.generated_ram_present _ _ _ hbank hk,
    rfl, rfl, rfl, fun _ hw => BusDualPortRam.generated_ram_wiring _ _ _ hbank hk _ hw⟩

/-! ## Control replication -/

/-- An executable path through any finite replication tree of one-cycle
registers. `parent stage copy` names the previous stage's source replica. -/
def replicaEval {α : Type} (parent : Nat → Nat → Nat) (source : Nat → α) :
    Nat → Nat → Nat → Option α
  | 0, time, _ => some (source time)
  | _ + 1, 0, _ => none
  | stages + 1, time + 1, copy => replicaEval parent source stages time (parent stages copy)

def replicaSpec {α : Type} (source : Nat → α) (stages time : Nat) : Option α :=
  if time < stages then none else some (source (time - stages))

theorem replicaEval_contract {α : Type} (parent : Nat → Nat → Nat) (source : Nat → α)
    (stages time copy : Nat) :
    replicaEval parent source stages time copy = replicaSpec source stages time := by
  induction stages generalizing time copy with
  | zero => simp [replicaEval, replicaSpec]
  | succ stages ih =>
    cases time with
    | zero => simp [replicaEval, replicaSpec]
    | succ time => simpa [replicaEval, replicaSpec] using ih time (parent stages copy)

theorem replica_copies_equal {α : Type} (parent : Nat → Nat → Nat) (source : Nat → α)
    (stages time first second : Nat) :
    replicaEval parent source stages time first = replicaEval parent source stages time second := by
  rw [replicaEval_contract, replicaEval_contract]

theorem replica_delivers_identified_event {α : Type} (parent : Nat → Nat → Nat)
    (source : Nat → α) (stages time copy : Nat) :
    replicaEval parent (fun t => (t, source t)) stages (time + stages) copy =
      some (time, source time) := by
  rw [replicaEval_contract]
  simp [replicaSpec]

/-! ## Witnesses -/

/-- A family witness for every mode, every register and implementation
selection, every shallow depth, every allowed width, every binary point and
every nonnegative latency. -/
def usefulConfig (width depth fanLatency ramLatency : Nat) (binaryPoint : Int)
    (memory : MemoryKind) (optimization : Optimization) (registers : Registers)
    (implementations : Implementations) (asyncMode misc : Bool) : Config where
  widths := [width]
  binPoints := [binaryPoint]
  depth := depth
  fanLatency := fanLatency
  ramLatency := ramLatency
  maxFanout := 1
  memory := memory
  optimization := optimization
  registers := registers
  implementations := implementations
  asyncMode := asyncMode
  misc := misc

theorem usefulConfig_legal (width depth fanLatency ramLatency : Nat) (binaryPoint : Int)
    (memory : MemoryKind) (optimization : Optimization) (registers : Registers)
    (implementations : Implementations) (asyncMode misc : Bool)
    (hw : 0 < width) (hmax : width ≤ 7344) (hd : 1 ≤ depth) (hdm : depth ≤ maxDepthOf memory) :
    (usefulConfig width depth fanLatency ramLatency binaryPoint memory optimization
      registers implementations asyncMode misc).Legal := by
  have ht : totalWidth (usefulConfig width depth fanLatency ramLatency binaryPoint memory
      optimization registers implementations asyncMode misc) = width := by
    simp [totalWidth, usefulConfig]
  refine ⟨hd, rfl, Nat.one_pos, by omega, fun _ => ⟨?_, ?_⟩, fun hlt => ?_⟩
  · obtain ⟨w, hw'⟩ := wordSize_exists depth width optimization hmax
    unfold layoutWordSize?
    rw [ht]
    simp [usefulConfig, hw']
  · intro hn
    simp [usefulConfig] at hn
    omega
  · exact absurd hlt (by simp [maxDepth, usefulConfig]; omega)

def libraryMaskDefaults : RawConfig where
  widths := [0]
  binPoints := [17]
  initColumns := 1
  depth := 4096
  fanLatency := 1
  ramLatency := 2
  fanoutNum := 4
  memory := .blockRam
  implementations := ⟨.core, .core, .core, .core⟩

/-- The initializer's `defaults` cell array. -/
def initializerFallbackDefaults : RawConfig := {}

/-- Parent invalidation clears only the parent's state. A second redraw
with unchanged core arguments can preserve the first drawing. -/
theorem parent_invalidated_child_cached :
    let r := { initializerFallbackDefaults with depth := 65537 }
    let d := toDual (resolvedConfig r)
    classify r = .ready (.banked d) ∧
    classify { r with existingCore := some d, coreCachedSameState := true } = .reusedCore d ∧
    classify { r with existingCore := some d, coreCachedSameState := false } = .ready (.banked d) := by
  decide

/-- Adversarial raw flags, independent of checkedRequest. A forced stale
hit retains a child. Version 3 excludes hits for changed evaluated keys. -/
theorem stale_cache_hit :
    let old := toDual (resolvedConfig { initializerFallbackDefaults with depth := 65537 })
    classify { initializerFallbackDefaults with
      cachedSameState := true,
      expressionsResolved := false, widths := [] } = .cached ∧
    classify { initializerFallbackDefaults with
      depth := 65538, existingCore := some old,
      coreCachedSameState := true } = .reusedCore old ∧ old.depth ≠ 65538 := by
  decide

theorem library_mask_empty : classify libraryMaskDefaults = .empty := by decide

theorem initializer_fallback_productive :
    classify initializerFallbackDefaults =
      .ready (.shallow (resolvedConfig initializerFallbackDefaults)) := by
  decide

theorem initializer_fallback_legal : (resolvedConfig initializerFallbackDefaults).Legal :=
  ((classify_ready_legal _).1 _ initializer_fallback_productive).2.1

theorem depth_three_supported :
    classify { initializerFallbackDefaults with depth := 3 } =
      .ready (.shallow (resolvedConfig { initializerFallbackDefaults with depth := 3 })) := by
  decide

/-- CASPER-188: a one-row array is drawn for both memory kinds, with one row
bit and a full primitive of `min_depth` rows. -/
theorem depth_one_ready :
    classify { initializerFallbackDefaults with depth := 1 } =
      .ready (.shallow (resolvedConfig { initializerFallbackDefaults with depth := 1 })) ∧
    classify { initializerFallbackDefaults with depth := 1, memory := .blockRam } =
      .ready (.shallow (resolvedConfig
        { initializerFallbackDefaults with depth := 1, memory := .blockRam })) ∧
    rowBits (resolvedConfig { initializerFallbackDefaults with depth := 1 }) = 1 ∧
    ramDepth (resolvedConfig { initializerFallbackDefaults with depth := 1 }) = 16 ∧
    ramDepth (resolvedConfig
      { initializerFallbackDefaults with depth := 1, memory := .blockRam }) = 2 := by
  refine ⟨by decide, by decide, rfl, ?_, rfl⟩
  have h : addrBits (resolvedConfig { initializerFallbackDefaults with depth := 1 }) = 4 := by
    unfold addrBits
    exact ceilLog2_two_pow 4
  unfold ramDepth
  rw [ite_eq_left (by decide), h]

/-- A maximum fanout that is not a finite positive integer is a source error
(the a56efef5 source accepted the fractional values). -/
theorem fractional_fanout_rejected :
    classify { initializerFallbackDefaults with fanoutNum := 1, fanoutDen := 2 } =
      .sourceError .nonIntegerFanout ∧
    classify { initializerFallbackDefaults with fanoutNum := 3, fanoutDen := 2 } =
      .sourceError .nonIntegerFanout ∧
    classify { initializerFallbackDefaults with
      fanoutNum := 6004799503160661, fanoutDen := 4503599627370496 } =
      .sourceError .nonIntegerFanout ∧
    classify { initializerFallbackDefaults with fanoutNum := 0 } = .sourceError .nonIntegerFanout ∧
    classify { initializerFallbackDefaults with fanoutDen := 0 } = .sourceError .nonIntegerFanout ∧
    classify { initializerFallbackDefaults with fanoutNum := 4, fanoutDen := 2 } =
      .ready (.shallow (resolvedConfig
        { initializerFallbackDefaults with fanoutNum := 4, fanoutDen := 2 })) := by
  decide

theorem later_zero_lane_supported :
    classify { initializerFallbackDefaults with
      widths := [8, 0, 8], binPoints := [0, 0, 0], initColumns := 3 } =
      .ready (.shallow (resolvedConfig { initializerFallbackDefaults with
        widths := [8, 0, 8], binPoints := [0, 0, 0], initColumns := 3 })) := by
  decide

/-- Empty initialization data (zero rows or columns, or an empty width
vector) is a guarded source error. -/
theorem empty_init_errors :
    classify { initializerFallbackDefaults with initColumns := 0 } = .sourceError .emptyInit ∧
    classify { initializerFallbackDefaults with depth := 0 } = .sourceError .emptyInit ∧
    classify { initializerFallbackDefaults with widths := [] } = .sourceError .emptyInit := by
  decide

/-- CASPER-330: the width that made the a56efef5 loop repeat forever is the
source layout error; the widest fitting width is drawn. -/
theorem oversized_layout_rejected :
    classify { initializerFallbackDefaults with widths := [7345] } =
      .sourceError .layoutInfeasible ∧
    classify { initializerFallbackDefaults with widths := [7344] } =
      .ready (.shallow (resolvedConfig { initializerFallbackDefaults with widths := [7344] })) := by
  decide

theorem outer_error_wins_over_helper_error :
    classify { initializerFallbackDefaults with widths := [8, 8], binPoints := [0, 0, 0] } =
      .sourceError .outerColumnMismatch := by
  decide

theorem scalar_vector_mismatch_helper_error :
    classify { initializerFallbackDefaults with widths := [8], binPoints := [0, 0] } =
      .sourceError .helperColumnMismatch := by
  decide

theorem negative_width_is_visible :
    classify { initializerFallbackDefaults with widths := [-1] } =
      .sourceError .negativeLaneWidth := by
  decide

/-- Exact-offset guard on both paths. The same wide request reaches
translation *before* the shallow layout search, and *after* core layout. -/
theorem exact_offset_examples :
    classify { initializerFallbackDefaults with binPoints := [2^53] } =
      .sourceError .unsupportedFixedPointFormat ∧
    classify { initializerFallbackDefaults with widths := [2^52], initColumns := 2 } =
      .sourceError .unsupportedFixedPointFormat ∧
    classify { initializerFallbackDefaults with binPoints := [-(2^53-1)] } =
      .ready (.shallow (resolvedConfig { initializerFallbackDefaults with binPoints := [-(2^53-1)] })) ∧
    classify { initializerFallbackDefaults with depth := 65537, binPoints := [-(2^53)] } =
      .sourceError (.banked .unsupportedFixedPointFormat) ∧
    classify { initializerFallbackDefaults with depth := 65537, widths := [2^53] } =
      .sourceError (.banked .layoutInfeasible) ∧
    classify { initializerFallbackDefaults with widths := [-1], binPoints := [0,0] } =
      .sourceError .negativeLaneWidth := by decide

theorem negative_binary_point_supported :
    classify { initializerFallbackDefaults with binPoints := [-5] } =
      .ready (.shallow (resolvedConfig { initializerFallbackDefaults with binPoints := [-5] })) := by
  decide

theorem zero_latency_distributed_supported :
    classify { initializerFallbackDefaults with ramLatency := 0 } =
      .ready (.shallow (resolvedConfig { initializerFallbackDefaults with ramLatency := 0 })) := by
  decide

theorem zero_latency_block_ram_model_supported :
    classify { initializerFallbackDefaults with ramLatency := 0, memory := .blockRam } =
      .ready (.shallow (resolvedConfig
        { initializerFallbackDefaults with ramLatency := 0, memory := .blockRam })) := by
  decide

/-- A negative `fan_latency` that only reaches replicates is drawn as zero
stages; one that reaches `ddin` or `invalid_addr_d` is a vendor boundary. -/
theorem negative_fan_latency_cases :
    classify { initializerFallbackDefaults with
      fanLatency := -1, registers := ⟨false, false, true, true⟩ } =
      .ready (.shallow (resolvedConfig { initializerFallbackDefaults with
        fanLatency := -1, registers := ⟨false, false, true, true⟩ })) ∧
    classify { initializerFallbackDefaults with fanLatency := -1 } =
      .modelBoundary .negativeDirectDelay := by
  decide

/-- Arrays deeper than `max_depth` are drawn by the banked core; arrays at
`max_depth` stay shallow. -/
theorem deep_arrays_banked :
    classify { initializerFallbackDefaults with depth := 65537 } =
      .ready (.banked (toDual (resolvedConfig { initializerFallbackDefaults with depth := 65537 }))) ∧
    classify { initializerFallbackDefaults with depth := 65536 } =
      .ready (.shallow (resolvedConfig { initializerFallbackDefaults with depth := 65536 })) ∧
    classify { initializerFallbackDefaults with depth := 131073, memory := .blockRam } =
      .ready (.banked (toDual (resolvedConfig
        { initializerFallbackDefaults with depth := 131073, memory := .blockRam }))) ∧
    classify { initializerFallbackDefaults with depth := 131072, memory := .blockRam } =
      .ready (.shallow (resolvedConfig
        { initializerFallbackDefaults with depth := 131072, memory := .blockRam })) := by
  decide

/-- CASPER-079 (restated): the four input registers are still selected
independently, but the misc tag follows the address path: with the address
register off and `fan_latency = 2`, the tag is delayed by the RAM latency
alone (the a56efef5 drawing delayed it by `fan_latency + bram_latency`). -/
theorem independently_selected_delays :
    let c := usefulConfig 8 3 2 1 0 .blockRam .speed ⟨false, true, true, false⟩ {} true true
    addrDelay c = 0 ∧ dinDelay c = 2 ∧ weDelay c = 2 ∧ enDelay c = 0 ∧
      validDelay c = 1 ∧ miscDelay c = 1 := by
  decide

/-! ## Independent parent and private-core keys (CASPER-006) -/

def parentKey (defaults arguments : List BusDualPortRam.CacheToken) : BusDualPortRam.DrawingKey :=
  ⟨defaults, 6, arguments, none⟩

/-- The two argument lists come from the evaluated parent mask and the
delegated core_args, respectively. A new child has no reusable drawing. -/
def checkedRequest (raw : RawConfig) (hash : BusDualPortRam.KeyHash)
    (parent child : BusDualPortRam.DrawingCache)
    (defaults args coreDefaults coreArgs : List BusDualPortRam.CacheToken) : RawConfig :=
  { raw with
    cachedSameState := BusDualPortRam.cacheHit hash parent (parentKey defaults args)
    coreCachedSameState := BusDualPortRam.cacheHit hash child
      (BusDualPortRam.coreKey (toDualRaw raw) coreDefaults coreArgs) }

theorem independent_typed_hits (raw : RawConfig) (hash : BusDualPortRam.KeyHash)
    (parent child : BusDualPortRam.DrawingKey)
    (defaults args coreDefaults coreArgs : List BusDualPortRam.CacheToken) :
    let req := checkedRequest raw hash (BusDualPortRam.saveDrawing hash parent)
      (BusDualPortRam.saveDrawing hash child) defaults args coreDefaults coreArgs
    (req.cachedSameState = true ↔ parent = parentKey defaults args) ∧
    (BusDualPortRam.classify (toDualRaw req) = .cached ↔
      raw.existingCore.isSome = true ∧
      child = BusDualPortRam.coreKey (toDualRaw raw) coreDefaults coreArgs) := by
  dsimp only
  rw [core_cache_iff]
  simp only [checkedRequest, BusDualPortRam.saved_hit_iff, and_self]

theorem parent_cache_miss (r : RawConfig) (miss : r.cachedSameState ≠ true) :
    classify r ≠ .cached := by
  unfold classify
  rw [ite_eq_right miss]
  have child (out : BusDualPortRam.Classification) : bankedOutcome r out ≠ .cached := by
    cases out <;> simp [bankedOutcome]
    split <;> simp
  iterate 6 apply ite_ne_of_ne (by simp)
  apply ite_ne_of_ne (child _)
  repeat (first | apply ite_ne_of_ne (by simp) | simp)

theorem changed_parent_redraw (raw : RawConfig) (hash : BusDualPortRam.KeyHash)
    (parent : BusDualPortRam.DrawingKey) (child : BusDualPortRam.DrawingCache)
    (defaults args coreDefaults coreArgs : List BusDualPortRam.CacheToken)
    (changed : parent ≠ parentKey defaults args) :
    classify (checkedRequest raw hash (BusDualPortRam.saveDrawing hash parent)
        child defaults args coreDefaults coreArgs) ≠ .cached := by
  apply parent_cache_miss
  change BusDualPortRam.cacheHit hash (BusDualPortRam.saveDrawing hash parent)
    (parentKey defaults args) ≠ true
  rw [BusDualPortRam.collision_rejected _ _ _ changed]
  decide

end Casper.BusSinglePortRamFamily
