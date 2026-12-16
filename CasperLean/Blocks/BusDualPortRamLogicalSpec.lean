import CasperLean.Blocks.BusDualPortRamSourceContract

/-!
# The logical dual-port RAM and the refinement of the generated circuit

`LogicalDualRam` is the specification a user of `bus_dual_port_ram` relies on.
It is one flat array of `depth * totalWidth` bits. Port A word `x` is bits
`x*WA .. x*WA+WA-1`. Port B word `y` bit `j` is bit `bLane y j`: contiguous B
words for `b_data_order = word` (or a single tile, or equal widths), and one
lane of every A tile for `b_data_order = tile`. Every port control passes
through its own input register (`clockDelay`, zero-initialized). A write
happens when the registered WE is high, the registered address is in range
and, on an asynchronous port, the registered EN is high. Both ports read
before writing. Bits written by both ports in the same clock become unknown,
and a read that clock returns unknown for every bit. Reads arrive
`bram_latency` clocks later; `dvalid` is the registered EN AND the range flag,
delayed by `bram_latency`.

The specification does NOT use `ramPins`, bank selectors, write strobes,
`busCreate`, `portBus`, the radix multiplexer, `unpack`, `historyCell`,
`run`, read logs, bank contents or physical rows. The tile-order convention
shares `locate`, chunk widths and suffix offsets with the circuit. Word order
uses contiguous flat bit addresses. Both use the configured delays and widths.

`refines_logical_dual_ram` proves that the source-composed circuit `execute`
with the source initial memory equals this specification at every clock, for
every resolved configuration and every input history. The data of a read
whose registered address is out of range is not constrained
(`LogicalRead.outOfRange`).
-/

namespace Casper.BusDualPortRam

/-! ## The specification -/

/-- Registered port controls of one clock. -/
structure LogicalEvent where
  addrA : Nat
  dataA : Nat
  writeA : Bool
  tokenA : Bool
  addrB : Nat
  dataB : Nat
  writeB : Bool
  tokenB : Bool

def logicalEvent {M : Type} (c : Config) (input : Nat → PublicInput M) (u : Nat) : LogicalEvent :=
  { addrA := clockDelay 0 (aAddressDelay c) (fun t => (input t).addra) u
    dataA := clockDelay 0 (aDataDelay c) (fun t => (input t).dina) u
    writeA := clockDelay false (aWriteDelay c) (fun t => (input t).wea) u &&
      decide (clockDelay 0 (aAddressDelay c) (fun t => (input t).addra) u < c.depth) &&
      (!c.asyncA || clockDelay false (aEnableDelay c) (fun t => (input t).ena) u)
    tokenA := clockDelay false (aEnableDelay c) (fun t => (input t).ena) u &&
      decide (clockDelay 0 (aAddressDelay c) (fun t => (input t).addra) u < c.depth)
    addrB := clockDelay 0 (bAddressDelay c) (fun t => (input t).addrb) u
    dataB := clockDelay 0 (bDataDelay c) (fun t => (input t).dinb) u
    writeB := decide (c.memory = .block) &&
      clockDelay false (bWriteDelay c) (fun t => (input t).web) u &&
      decide (clockDelay 0 (bAddressDelay c) (fun t => (input t).addrb) u < depthB c) &&
      (!c.asyncB || clockDelay false (bEnableDelay c) (fun t => (input t).enb) u)
    tokenB := clockDelay false (bEnableDelay c) (fun t => (input t).enb) u &&
      decide (clockDelay 0 (bAddressDelay c) (fun t => (input t).addrb) u < depthB c) }

/-- Contiguous B words: `b_data_order = word`, a single tile, or equal widths. -/
def wordLike (c : Config) : Bool :=
  decide (c.bDataOrder = .word) || decide (chunkCount c ≤ 1) || decide (c.ratioBits = 0)

/-- Flat bit of B word `y` bit `j`. In tile order, B bit `j` is bit `q` of B
tile `k` (`(k, q) = locate bChunkWidths j`). A wider B word (positive ratio
bits) takes `q / wA` A words and A tile bit `q % wA` of each; a narrower B word
(negative ratio bits) is lane `y % L` of every tile of A word `y / L`. -/
def bLane (c : Config) (y j : Nat) : Nat :=
  if wordLike c then y * bTotalWidth c + j
  else if 0 < c.ratioBits then
    y * bTotalWidth c +
      (locate (bChunkWidths c) j).2 / aChunkWidth c (locate (bChunkWidths c) j).1 * totalWidth c +
      aChunkOffset c (locate (bChunkWidths c) j).1 +
      (locate (bChunkWidths c) j).2 % aChunkWidth c (locate (bChunkWidths c) j).1
  else
    y / laneCount c * totalWidth c + aChunkOffset c (locate (bChunkWidths c) j).1 +
      y % laneCount c * bChunkWidth c (locate (bChunkWidths c) j).1 + (locate (bChunkWidths c) j).2

/-- The B bit of word `y` stored at flat bit `z`, if any. -/
def laneB? (c : Config) (y z : Nat) : Option Nat :=
  (List.range (bTotalWidth c)).find? (fun j => bLane c y j == z)

def coverA (c : Config) (e : LogicalEvent) (z : Nat) : Bool :=
  e.writeA && decide (z / totalWidth c = e.addrA)

def coverB (c : Config) (e : LogicalEvent) (z : Nat) : Bool :=
  e.writeB && (laneB? c e.addrB z).isSome

/-- The two writes of a clock share a bit. -/
def collision (c : Config) (e : LogicalEvent) : Bool :=
  e.writeA && e.writeB &&
    decide (e.addrA * totalWidth c < (e.addrB + 1) * bTotalWidth c ∧
      e.addrB * bTotalWidth c < (e.addrA + 1) * totalWidth c)

/-- Flat memory before the writes of clock `u`. Row `x` starts as `rows x`. -/
def memoryAt {M : Type} (c : Config) (rows : Nat → Nat) (input : Nat → PublicInput M) :
    Nat → Nat → Option Bool
  | 0, z => some ((rows (z / totalWidth c)).testBit (z % totalWidth c))
  | u + 1, z =>
    if coverA c (logicalEvent c input u) z then
      if coverB c (logicalEvent c input u) z then none
      else some ((logicalEvent c input u).dataA.testBit (z % totalWidth c))
    else if (logicalEvent c input u).writeB then
      match laneB? c (logicalEvent c input u).addrB z with
      | some j => some ((logicalEvent c input u).dataB.testBit j)
      | none => memoryAt c rows input u z
    else memoryAt c rows input u z

inductive LogicalRead where
  | pending
  | outOfRange
  | word (bits : List (Option Bool))
  deriving Repr, DecidableEq

structure LogicalOutput (M : Type) where
  a : LogicalRead
  b : LogicalRead
  dvalidA : Option Bool
  dvalidB : Option Bool
  misc : Option M

/-- Read of clock `t - bram_latency`, MSB first. -/
def logicalReadA {M : Type} (c : Config) (rows : Nat → Nat) (input : Nat → PublicInput M)
    (t : Nat) : LogicalRead :=
  if t < c.ramLatency then .pending
  else if (logicalEvent c input (t - c.ramLatency)).addrA < c.depth then
    .word ((List.range (totalWidth c)).reverse.map (fun i =>
      if collision c (logicalEvent c input (t - c.ramLatency)) then none
      else memoryAt c rows input (t - c.ramLatency)
        ((logicalEvent c input (t - c.ramLatency)).addrA * totalWidth c + i)))
  else .outOfRange

def logicalReadB {M : Type} (c : Config) (rows : Nat → Nat) (input : Nat → PublicInput M)
    (t : Nat) : LogicalRead :=
  if t < c.ramLatency then .pending
  else if (logicalEvent c input (t - c.ramLatency)).addrB < depthB c then
    .word ((List.range (bTotalWidth c)).reverse.map (fun j =>
      if collision c (logicalEvent c input (t - c.ramLatency)) then none
      else memoryAt c rows input (t - c.ramLatency)
        (bLane c (logicalEvent c input (t - c.ramLatency)).addrB j)))
  else .outOfRange

/-- `LogicalDualRam`: the complete public behaviour. -/
def logicalOutput {M : Type} (c : Config) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) : LogicalOutput M :=
  { a := logicalReadA c rows input t
    b := logicalReadB c rows input t
    dvalidA := if c.asyncA then
      some (clockDelay false c.ramLatency (fun u => (logicalEvent c input u).tokenA) t) else none
    dvalidB := if c.asyncB then
      some (clockDelay false c.ramLatency (fun u => (logicalEvent c input u).tokenB) t) else none
    misc := if c.misc then some (clockDelay miscZero (miscDelay c) (fun u => (input u).misc) t)
      else none }

/-- What a user observes of a public output: a present word is a read result
when the registered address of its clock was in range. -/
def observeRead (inRange : Bool) : Option (List (Option Bool)) → LogicalRead
  | none => .pending
  | some bits => if inRange then .word bits else .outOfRange

def observe {M : Type} (c : Config) (input : Nat → PublicInput M) (t : Nat)
    (out : PublicOutput M) : LogicalOutput M :=
  { a := observeRead (decide ((logicalEvent c input (t - c.ramLatency)).addrA < c.depth)) out.a
    b := observeRead (decide ((logicalEvent c input (t - c.ramLatency)).addrB < depthB c)) out.b
    dvalidA := out.dvalidA
    dvalidB := out.dvalidB
    misc := out.misc }

/-! ## Arithmetic of the physical geometry -/

theorem ceilLog2_two_pow (k : Nat) : ceilLog2 (2 ^ k) = k := by
  unfold ceilLog2
  cases k with
  | zero => simp
  | succ k =>
    have hp := Nat.two_pow_pos k
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    have h1 : ¬ 2 ^ (k + 1) ≤ 1 := by omega
    have hne : 2 ^ (k + 1) - 1 ≠ 0 := by omega
    simp only [h1, ↓reduceIte, Nat.add_right_cancel_iff]
    apply Nat.le_antisymm
    · have := (Nat.log2_lt hne).2 (show 2 ^ (k + 1) - 1 < 2 ^ (k + 1) by omega)
      omega
    · apply (Nat.le_log2 hne).2
      omega

theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · simp only [Nat.pow_zero]
    omega
  · have := Nat.lt_log2_self (n := n - 1)
    omega

/-- B rows of one full bank, `maxa/ratio`. -/
def bankRowsB (c : Config) : Nat := maxA c * laneCount c / ratioUp c

theorem exponents_bound (c : Config) (h : c.Legal) :
    (-c.ratioBits).toNat ≤ 5 ∧ c.ratioBits.toNat ≤ 5 ∧
      (c.memory = .distributed → c.ratioBits = 0) := by
  rcases h with ⟨_, _, _, hb, hd, _⟩
  cases hm : c.memory
  · have := hd hm
    refine ⟨by omega, by omega, fun _ => this⟩
  · have := hb hm
    refine ⟨by omega, by omega, fun h => by cases h⟩

theorem maxA_lanes (c : Config) (h : c.Legal) :
    maxA c * laneCount c = if c.memory = .block then 2 ^ 17 else 2 ^ 16 := by
  obtain ⟨h1, _, h3⟩ := exponents_bound c h
  unfold maxA
  cases hm : c.memory
  · have hr := h3 hm
    have : (-c.ratioBits).toNat = 0 := by omega
    simp [laneCount, this]
  · simp only [↓reduceIte, laneCount]
    exact Nat.div_mul_cancel (Nat.pow_dvd_pow 2 (by omega))

theorem ratio_dvd_lanes (c : Config) (h : c.Legal) : ratioUp c ∣ maxA c * laneCount c := by
  obtain ⟨_, h2, h3⟩ := exponents_bound c h
  rw [maxA_lanes c h, ratioUp]
  split
  · exact Nat.pow_dvd_pow 2 (by omega)
  · rename_i hm
    have hd : c.memory = .distributed := by cases hc : c.memory <;> simp_all
    have : c.ratioBits.toNat = 0 := by have := h3 hd; omega
    rw [this]
    exact Nat.pow_dvd_pow 2 (by omega)

theorem bankRowsB_mul (c : Config) (h : c.Legal) :
    bankRowsB c * ratioUp c = maxA c * laneCount c :=
  Nat.div_mul_cancel (ratio_dvd_lanes c h)

theorem maxA_pow (c : Config) (h : c.Legal) : 2 ^ ceilLog2 (maxA c) = maxA c := by
  obtain ⟨h1, _, _⟩ := exponents_bound c h
  unfold maxA laneCount
  split
  · rw [Nat.pow_div (by omega) (by decide), ceilLog2_two_pow]
  · rw [ceilLog2_two_pow]

theorem bankRowsB_pow (c : Config) (h : c.Legal) : 2 ^ ceilLog2 (bankRowsB c) = bankRowsB c := by
  obtain ⟨_, h2, h3⟩ := exponents_bound c h
  unfold bankRowsB
  rw [maxA_lanes c h, ratioUp]
  split
  · rw [Nat.pow_div (by omega) (by decide), ceilLog2_two_pow]
  · rename_i hm
    have hd : c.memory = .distributed := by cases hc : c.memory <;> simp_all
    have : c.ratioBits.toNat = 0 := by have := h3 hd; omega
    rw [this, Nat.pow_zero, Nat.div_one, ceilLog2_two_pow]

theorem bankRowsB_pos (c : Config) (h : c.Legal) : 0 < bankRowsB c := by
  rw [← bankRowsB_pow c h]
  exact Nat.two_pow_pos _

theorem single_bank_depth (c : Config) (h : c.Legal) (hs : multibank c = false) :
    c.depth ≤ maxA c := by
  have h2 := (bank_count_is_ceil c h).2.2
  have hb : ¬ 1 < bankCount c := by simpa [multibank] using hs
  have hp := bankCount_pos c h
  have : bankCount c = 1 := by omega
  rw [this, Nat.mul_one] at h2
  exact h2

theorem multi_bank_depth (c : Config) (h : c.Legal) (hm : multibank c = true) :
    maxA c < c.depth := by
  have h1 := (bank_count_is_ceil c h).2.1
  have hb : 1 < bankCount c := by simpa [multibank] using hm
  have : maxA c ≤ maxA c * (bankCount c - 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Port A address split: bank `x / maxa`, row `x % maxa`, for every in-range address. -/
theorem address_splitA (c : Config) (h : c.Legal) (x : Nat) (hx : x < c.depth) :
    x / 2 ^ aRowBits c % 2 ^ bankBits c = x / maxA c ∧ x % 2 ^ aRowBits c = x % maxA c ∧
      x / maxA c < bankCount c := by
  have hm := maxA_pos c h
  have hbank : x / maxA c < bankCount c := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have := (bank_count_is_ceil c h).2.2
    rw [Nat.mul_comm] at this
    omega
  cases hmb : multibank c
  · have hd := single_bank_depth c h hmb
    have hr : rowsPerBank c = c.depth := Nat.min_eq_left hd
    have hp : c.depth ≤ 2 ^ aRowBits c := by
      rw [aRowBits, hr]
      exact le_two_pow_ceilLog2 _
    rw [Nat.div_eq_of_lt (by omega : x < 2 ^ aRowBits c), Nat.div_eq_of_lt (by omega : x < maxA c),
      Nat.mod_eq_of_lt (by omega : x < 2 ^ aRowBits c), Nat.mod_eq_of_lt (by omega : x < maxA c)]
    exact ⟨Nat.zero_mod _, rfl, bankCount_pos c h⟩
  · have hd := multi_bank_depth c h hmb
    have hr : rowsPerBank c = maxA c := Nat.min_eq_right (Nat.le_of_lt hd)
    have hp : 2 ^ aRowBits c = maxA c := by
      rw [aRowBits, hr]
      exact maxA_pow c h
    rw [hp]
    exact ⟨Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hbank (le_two_pow_ceilLog2 _)), rfl, hbank⟩

theorem depthB_le (c : Config) (h : c.Legal) : depthB c ≤ bankCount c * bankRowsB c := by
  have h2 := (bank_count_is_ceil c h).2.2
  have hr := ratioUp_pos c
  unfold depthB
  apply Nat.div_le_of_le_mul
  calc c.depth * laneCount c ≤ maxA c * bankCount c * laneCount c := Nat.mul_le_mul_right _ h2
    _ = bankCount c * (maxA c * laneCount c) := by
      rw [Nat.mul_comm (maxA c) (bankCount c), Nat.mul_assoc]
    _ = bankCount c * (bankRowsB c * ratioUp c) := by rw [bankRowsB_mul c h]
    _ = ratioUp c * (bankCount c * bankRowsB c) := by
      rw [Nat.mul_comm (bankRowsB c) (ratioUp c), ← Nat.mul_assoc, Nat.mul_comm (bankCount c),
        Nat.mul_assoc]

/-- Port B address split: bank `y / (maxa/ratio)`, row `y % (maxa/ratio)`. -/
theorem address_splitB (c : Config) (h : c.Legal) (y : Nat) (hy : y < depthB c) :
    y / 2 ^ bRowBits c % 2 ^ bankBits c = y / bankRowsB c ∧
      y % 2 ^ bRowBits c = y % bankRowsB c ∧ y / bankRowsB c < bankCount c := by
  have hm := bankRowsB_pos c h
  have hbank : y / bankRowsB c < bankCount c := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have := depthB_le c h
    omega
  cases hmb : multibank c
  · have hd := single_bank_depth c h hmb
    have hr : rowsPerBank c = c.depth := Nat.min_eq_left hd
    have hbr : bRowsPerBank c = depthB c := by rw [bRowsPerBank, hr, depthB]
    have hp : depthB c ≤ 2 ^ bRowBits c := by
      rw [bRowBits, hbr]
      exact le_two_pow_ceilLog2 _
    have hq : depthB c ≤ bankRowsB c := by
      unfold depthB
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm (ratioUp c), bankRowsB_mul c h]
      exact Nat.mul_le_mul_right _ hd
    rw [Nat.div_eq_of_lt (by omega : y < 2 ^ bRowBits c), Nat.div_eq_of_lt (by omega : y < bankRowsB c),
      Nat.mod_eq_of_lt (by omega : y < 2 ^ bRowBits c), Nat.mod_eq_of_lt (by omega : y < bankRowsB c)]
    exact ⟨Nat.zero_mod _, rfl, bankCount_pos c h⟩
  · have hd := multi_bank_depth c h hmb
    have hr : rowsPerBank c = maxA c := Nat.min_eq_right (Nat.le_of_lt hd)
    have hp : 2 ^ bRowBits c = bankRowsB c := by
      rw [bRowBits, bRowsPerBank, hr]
      exact bankRowsB_pow c h
    rw [hp]
    exact ⟨Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hbank (le_two_pow_ceilLog2 _)), rfl, hbank⟩

/-! ## Tile coordinates of flat bits -/

def locA (c : Config) (z : Nat) : Nat × Nat × Nat :=
  (z / totalWidth c / maxA c, (aLaneOf c (z % totalWidth c)).1,
    z / totalWidth c % maxA c * aChunkWidth c (aLaneOf c (z % totalWidth c)).1 +
      (aLaneOf c (z % totalWidth c)).2)

theorem aLane_aWordBit (c : Config) (h : c.Legal) (k p : Nat) (hk : k < chunkCount c)
    (hp : p < aChunkWidth c k) :
    aWordBit c k p < totalWidth c ∧ aLaneOf c (aWordBit c k p) = (k, p) := by
  by_cases hpa : permuteA c = true
  · have hr := permuteA_neg c hpa
    obtain ⟨hrel, hW⟩ := (tile_width_relation c h k hk).2 hr
    have hlen : k < (bChunkWidths c).length := by rw [bChunk_length c h]; exact hk
    have hwB : 0 < bChunkWidth c k := by
      rcases Nat.eq_zero_or_pos (bChunkWidth c k) with h0 | h0
      · rw [h0, Nat.zero_mul] at hrel; omega
      · exact h0
    have hob := bChunk_offset_bound c h k hk
    have hmod := Nat.mod_lt p hwB
    have hlane : p / bChunkWidth c k < laneCount c := by
      rw [Nat.div_lt_iff_lt_mul hwB, Nat.mul_comm, ← hrel]
      exact hp
    have hr' : bChunkOffset c k + p % bChunkWidth c k < bTotalWidth c := by omega
    have hBpos : 0 < bTotalWidth c := by omega
    have hdiv : (p / bChunkWidth c k * bTotalWidth c + bChunkOffset c k + p % bChunkWidth c k) /
        bTotalWidth c = p / bChunkWidth c k := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hr', Nat.add_zero]
    have hmd : (p / bChunkWidth c k * bTotalWidth c + bChunkOffset c k + p % bChunkWidth c k) %
        bTotalWidth c = bChunkOffset c k + p % bChunkWidth c k := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    have hloc : locate (bChunkWidths c) (bChunkOffset c k + p % bChunkWidth c k) =
        (k, p % bChunkWidth c k) :=
      locate_offset (bChunkWidths c) k (p % bChunkWidth c k) hlen (by simpa [bChunkWidth] using hmod)
    constructor
    · simp only [aWordBit, hpa, ↓reduceIte]
      rw [hW]
      have h2 : (p / bChunkWidth c k + 1) * bTotalWidth c ≤ laneCount c * bTotalWidth c :=
        Nat.mul_le_mul_right _ hlane
      rw [Nat.add_mul, Nat.one_mul] at h2
      rw [Nat.mul_comm (bTotalWidth c)]
      omega
    · simp only [aLaneOf, aWordBit, hpa, ↓reduceIte, hdiv, hmd, hloc, Prod.mk.injEq, true_and]
      have := Nat.div_add_mod p (bChunkWidth c k)
      rw [Nat.mul_comm] at this
      exact this
  · have hpa' : permuteA c = false := by simpa using hpa
    have hlen : k < (chunkWidths c).length := by rw [(chunk_facts c h).2.1]; exact hk
    have hloc : locate (chunkWidths c) (aChunkOffset c k + p) = (k, p) :=
      locate_offset (chunkWidths c) k p hlen (by simpa [aChunkWidth] using hp)
    have hob := aChunk_offset_bound c h k hk
    simp only [aWordBit, aLaneOf, hpa', Bool.false_eq_true, ↓reduceIte, hloc]
    exact ⟨by omega, trivial⟩

theorem locA_word (c : Config) (h : c.Legal) (x k p : Nat) (hk : k < chunkCount c)
    (hp : p < aChunkWidth c k) :
    locA c (x * totalWidth c + aWordBit c k p) = (x / maxA c, k, x % maxA c * aChunkWidth c k + p) := by
  obtain ⟨hlt, hlane⟩ := aLane_aWordBit c h k p hk hp
  have hW : 0 < totalWidth c := h.2.2.2.2.2.2.1
  have hd : (x * totalWidth c + aWordBit c k p) / totalWidth c = x := by
    rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hm : (x * totalWidth c + aWordBit c k p) % totalWidth c = aWordBit c k p := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  simp only [locA, hd, hm, hlane]

theorem flat_decompose (c : Config) (h : c.Legal) (z : Nat) :
    (aLaneOf c (z % totalWidth c)).1 < chunkCount c ∧
    (aLaneOf c (z % totalWidth c)).2 < aChunkWidth c (aLaneOf c (z % totalWidth c)).1 ∧
    z / totalWidth c * totalWidth c +
      aWordBit c (aLaneOf c (z % totalWidth c)).1 (aLaneOf c (z % totalWidth c)).2 = z := by
  have hW : 0 < totalWidth c := h.2.2.2.2.2.2.1
  obtain ⟨h1, h2, h3⟩ := aLane_spec c h (z % totalWidth c) (Nat.mod_lt _ hW)
  refine ⟨h1, h2, ?_⟩
  rw [h3]
  have := Nat.div_add_mod z (totalWidth c)
  rw [Nat.mul_comm] at this
  exact this

def unlocA (c : Config) (loc : Nat × Nat × Nat) : Nat :=
  (loc.1 * maxA c + loc.2.2 / aChunkWidth c loc.2.1) * totalWidth c +
    aWordBit c loc.2.1 (loc.2.2 % aChunkWidth c loc.2.1)

theorem unlocA_word (c : Config) (h : c.Legal) (x k p : Nat) (hk : k < chunkCount c)
    (hp : p < aChunkWidth c k) :
    unlocA c (x / maxA c, k, x % maxA c * aChunkWidth c k + p) = x * totalWidth c + aWordBit c k p := by
  have hw := (aChunkWidth_pos c h k hk).1
  have hd : (x % maxA c * aChunkWidth c k + p) / aChunkWidth c k = x % maxA c := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hp, Nat.add_zero]
  have hm : (x % maxA c * aChunkWidth c k + p) % aChunkWidth c k = p := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  have hx : x / maxA c * maxA c + x % maxA c = x := by
    have := Nat.div_add_mod x (maxA c)
    rw [Nat.mul_comm] at this
    exact this
  simp only [unlocA, hd, hm, hx]

theorem unlocA_locA (c : Config) (h : c.Legal) (z : Nat) : unlocA c (locA c z) = z := by
  obtain ⟨hk, hp, hz⟩ := flat_decompose c h z
  calc unlocA c (locA c z)
      = unlocA c (locA c (z / totalWidth c * totalWidth c +
          aWordBit c (aLaneOf c (z % totalWidth c)).1 (aLaneOf c (z % totalWidth c)).2)) := by
        rw [hz]
    _ = z := by rw [locA_word c h _ _ _ hk hp, unlocA_word c h _ _ _ hk hp, hz]

theorem locA_inj (c : Config) (h : c.Legal) (z z' : Nat) (he : locA c z = locA c z') : z = z' := by
  rw [← unlocA_locA c h z, ← unlocA_locA c h z', he]


theorem single_tile (c : Config) (h : c.Legal) (hc : chunkCount c ≤ 1) (k : Nat)
    (hk : k < chunkCount c) :
    aChunkOffset c k = 0 ∧ bChunkOffset c k = 0 ∧ aChunkWidth c k = totalWidth c ∧
      bChunkWidth c k = bTotalWidth c := by
  obtain ⟨hs, hl, _, _⟩ := chunk_facts c h
  have hk0 : k = 0 := by omega
  subst hk0
  have hl1 : (chunkWidths c).length = 1 := by omega
  obtain ⟨w, hw⟩ : ∃ w, chunkWidths c = [w] := by
    match hcw : chunkWidths c with
    | [w] => exact ⟨w, rfl⟩
    | [] => simp [hcw] at hl1
    | _ :: _ :: _ => simp [hcw] at hl1
  have hwt : w = totalWidth c := by rw [← hs, hw]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [aChunkOffset, hw]
  · simp [bChunkOffset, bChunkWidths, hw]
  · simp [aChunkWidth, hw, hwt]
  · simp [bChunkWidth, bChunkWidths, hw, bTotalWidth, hwt]

theorem equal_widths (c : Config) (h0 : c.ratioBits = 0) (k : Nat) :
    bChunkOffset c k = aChunkOffset c k ∧ bChunkWidth c k = aChunkWidth c k ∧
      bTotalWidth c = totalWidth c ∧ ratioUp c = 1 ∧ laneCount c = 1 := by
  have hR : ratioUp c = 1 := by simp [ratioUp, h0]
  have hL : laneCount c = 1 := by simp [laneCount, h0]
  have hs : ∀ w, scaleB c w = w := by intro w; simp [scaleB, hR, hL]
  have hf : scaleB c = fun w => w := funext hs
  have he : bChunkWidths c = chunkWidths c := by simp [bChunkWidths, hf]
  refine ⟨?_, ?_, hs _, hR, hL⟩
  · simp [bChunkOffset, aChunkOffset, he]
  · simp [bChunkWidth, aChunkWidth, he]

theorem bLane_nonneg (c : Config) (h : c.Legal) (hr : 0 ≤ c.ratioBits) (y k q : Nat)
    (hk : k < chunkCount c) (hq : q < bChunkWidth c k) :
    bLane c y (bWordBit c k q) =
      (y * ratioUp c + q / aChunkWidth c k) * totalWidth c + aWordBit c k (q % aChunkWidth c k) := by
  obtain ⟨hrel, hWB⟩ := (tile_width_relation c h k hk).1 hr
  have hpa : permuteA c = false := by
    simp only [permuteA, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right
    omega
  have hlen : k < (bChunkWidths c).length := by rw [bChunk_length c h]; exact hk
  have hloc : locate (bChunkWidths c) (bChunkOffset c k + q) = (k, q) :=
    locate_offset (bChunkWidths c) k q hlen (by simpa [bChunkWidth] using hq)
  have tileForm : y * bTotalWidth c + q / aChunkWidth c k * totalWidth c + aChunkOffset c k +
      q % aChunkWidth c k =
      (y * ratioUp c + q / aChunkWidth c k) * totalWidth c + aWordBit c k (q % aChunkWidth c k) := by
    simp only [aWordBit, hpa, Bool.false_eq_true, ↓reduceIte]
    rw [hWB, Nat.add_mul, Nat.mul_comm (totalWidth c) (ratioUp c), ← Nat.mul_assoc]
    omega
  by_cases hpb : permuteB c = true
  · have hwl : wordLike c = true := by
      simp only [permuteB, Bool.and_eq_true, decide_eq_true_eq] at hpb
      simp [wordLike, hpb.1.1]
    simp only [bLane, hwl, ↓reduceIte, bWordBit, hpb]
    rw [← tileForm]
    omega
  · have hpb' : permuteB c = false := by simpa using hpb
    simp only [bWordBit, hpb', Bool.false_eq_true, ↓reduceIte]
    by_cases hwl : wordLike c = true
    · simp only [bLane, hwl, ↓reduceIte]
      by_cases h0 : c.ratioBits = 0
      · obtain ⟨hoff, hwk, hWBA, hR, _⟩ := equal_widths c h0 k
        rw [hwk] at hq
        simp only [aWordBit, hpa, Bool.false_eq_true, ↓reduceIte, hR, Nat.div_eq_of_lt hq,
          Nat.mod_eq_of_lt hq, hoff, hWBA, Nat.mul_one, Nat.add_zero]
      · have hc : chunkCount c ≤ 1 := by
          simp only [wordLike, Bool.or_eq_true, decide_eq_true_eq] at hwl
          simp only [permuteB, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hpb'
          rcases hwl with (hw | hc) | h0'
          · rcases hpb' with (hn | hn) | hn
            · exact absurd hw hn
            · omega
            · omega
          · exact hc
          · exact absurd h0' h0
        obtain ⟨hoA, hoB, hwA, _⟩ := single_tile c h hc k hk
        simp only [aWordBit, hpa, Bool.false_eq_true, ↓reduceIte, hoA, hoB, hwA]
        have e1 : y * (totalWidth c * ratioUp c) = y * ratioUp c * totalWidth c := by
          rw [Nat.mul_comm (totalWidth c) (ratioUp c), ← Nat.mul_assoc]
        have e2 := Nat.div_add_mod q (totalWidth c)
        rw [Nat.add_mul, hWB, e1, Nat.mul_comm (q / totalWidth c)]
        omega
    · have hwl' : wordLike c = false := by simpa using hwl
      have hpos : 0 < c.ratioBits := by
        simp only [wordLike, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hwl'
        omega
      simp only [bLane, hwl', Bool.false_eq_true, ↓reduceIte, hpos, hloc]
      exact tileForm

theorem bLane_neg (c : Config) (h : c.Legal) (hr : c.ratioBits < 0) (y k q : Nat)
    (hk : k < chunkCount c) (hq : q < bChunkWidth c k) :
    bLane c y (bWordBit c k q) =
      y / laneCount c * totalWidth c + aWordBit c k (y % laneCount c * bChunkWidth c k + q) := by
  obtain ⟨hrel, hWA⟩ := (tile_width_relation c h k hk).2 hr
  have hpb : permuteB c = false := by
    simp only [permuteB, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right
    omega
  have hlen : k < (bChunkWidths c).length := by rw [bChunk_length c h]; exact hk
  have hloc : locate (bChunkWidths c) (bChunkOffset c k + q) = (k, q) :=
    locate_offset (bChunkWidths c) k q hlen (by simpa [bChunkWidth] using hq)
  have hwB : 0 < bChunkWidth c k := by omega
  have hp_div : (y % laneCount c * bChunkWidth c k + q) / bChunkWidth c k = y % laneCount c := by
    rw [Nat.mul_comm, Nat.mul_add_div hwB, Nat.div_eq_of_lt hq, Nat.add_zero]
  have hp_mod : (y % laneCount c * bChunkWidth c k + q) % bChunkWidth c k = q := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have hy : y / laneCount c * laneCount c + y % laneCount c = y := by
    have := Nat.div_add_mod y (laneCount c)
    rw [Nat.mul_comm] at this
    exact this
  have hyWB : y * bTotalWidth c =
      y / laneCount c * totalWidth c + y % laneCount c * bTotalWidth c := by
    rw [hWA]
    conv => lhs; rw [← hy]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (laneCount c) (bTotalWidth c)]
  simp only [bWordBit, hpb, Bool.false_eq_true, ↓reduceIte]
  by_cases hpa : permuteA c = true
  · have hwl : wordLike c = true := by
      simp only [permuteA, Bool.and_eq_true, decide_eq_true_eq] at hpa
      simp [wordLike, hpa.1.1]
    simp only [bLane, hwl, ↓reduceIte, aWordBit, hpa, hp_div, hp_mod]
    rw [hyWB]
    omega
  · have hpa' : permuteA c = false := by simpa using hpa
    simp only [aWordBit, hpa', Bool.false_eq_true, ↓reduceIte]
    by_cases hwl : wordLike c = true
    · have hc : chunkCount c ≤ 1 := by
        simp only [wordLike, Bool.or_eq_true, decide_eq_true_eq] at hwl
        simp only [permuteA, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hpa'
        rcases hwl with (hw | hc) | h0'
        · rcases hpa' with (hn | hn) | hn
          · exact absurd hw hn
          · omega
          · omega
        · exact hc
        · omega
      obtain ⟨hoA, hoB, _, hwB'⟩ := single_tile c h hc k hk
      simp only [bLane, hwl, ↓reduceIte, hoA, hoB, hwB']
      rw [hyWB]
      omega
    · have hwl' : wordLike c = false := by simpa using hwl
      have hneg : ¬ 0 < c.ratioBits := by omega
      simp only [bLane, hwl', Bool.false_eq_true, ↓reduceIte, hneg, hloc]
      omega


/-- Crux: B tile bit `q` of tile `k` at B row `y` is the flat bit that port A
stores at the same bank, tile and tile bit. -/
theorem locA_bLane (c : Config) (h : c.Legal) (y k q : Nat) (hk : k < chunkCount c)
    (hq : q < bChunkWidth c k) :
    locA c (bLane c y (bWordBit c k q)) =
      (y / bankRowsB c, k, y % bankRowsB c * bChunkWidth c k + q) := by
  have hw := (aChunkWidth_pos c h k hk).1
  by_cases hr : 0 ≤ c.ratioBits
  · obtain ⟨hrel, _⟩ := (tile_width_relation c h k hk).1 hr
    have hL : laneCount c = 1 := laneCount_of_nonneg c hr
    have hM : maxA c = ratioUp c * bankRowsB c := by
      have := bankRowsB_mul c h
      rw [hL, Nat.mul_one] at this
      rw [← this, Nat.mul_comm]
    rw [bLane_nonneg c h hr y k q hk hq, locA_word c h _ _ _ hk (Nat.mod_lt _ hw)]
    have hR := ratioUp_pos c
    have hs : q / aChunkWidth c k < ratioUp c := by
      rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm, ← hrel]
      exact hq
    have hxR : (y * ratioUp c + q / aChunkWidth c k) / ratioUp c = y := by
      rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hs, Nat.add_zero]
    have hxRm : (y * ratioUp c + q / aChunkWidth c k) % ratioUp c = q / aChunkWidth c k := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have hdiv : (y * ratioUp c + q / aChunkWidth c k) / maxA c = y / bankRowsB c := by
      rw [hM, ← Nat.div_div_eq_div_mul, hxR]
    have hmod : (y * ratioUp c + q / aChunkWidth c k) % maxA c =
        q / aChunkWidth c k + ratioUp c * (y % bankRowsB c) := by
      rw [hM, Nat.mod_mul, hxRm, hxR]
    rw [hdiv, hmod]
    simp only [Prod.mk.injEq, true_and]
    rw [hrel, Nat.add_mul]
    have e1 : ratioUp c * (y % bankRowsB c) * aChunkWidth c k =
        y % bankRowsB c * (aChunkWidth c k * ratioUp c) := by
      rw [Nat.mul_comm (ratioUp c), Nat.mul_assoc, Nat.mul_comm (ratioUp c)]
    have e2 := Nat.div_add_mod q (aChunkWidth c k)
    rw [e1, Nat.mul_comm (q / aChunkWidth c k)]
    omega
  · have hr' : c.ratioBits < 0 := by omega
    obtain ⟨hrel, _⟩ := (tile_width_relation c h k hk).2 hr'
    have hR : ratioUp c = 1 := ratioUp_of_neg c hr'
    have hM : bankRowsB c = laneCount c * maxA c := by
      have := bankRowsB_mul c h
      rw [hR, Nat.mul_one] at this
      rw [this, Nat.mul_comm]
    have hL := laneCount_pos c
    have hwB : 0 < bChunkWidth c k := by
      rcases Nat.eq_zero_or_pos (bChunkWidth c k) with h0 | h0
      · rw [h0, Nat.zero_mul] at hrel; omega
      · exact h0
    have hp : y % laneCount c * bChunkWidth c k + q < aChunkWidth c k := by
      rw [hrel]
      have := Nat.mod_lt y hL
      have h2 : (y % laneCount c + 1) * bChunkWidth c k ≤ laneCount c * bChunkWidth c k :=
        Nat.mul_le_mul_right _ this
      rw [Nat.add_mul, Nat.one_mul] at h2
      rw [Nat.mul_comm (bChunkWidth c k)]
      omega
    rw [bLane_neg c h hr' y k q hk hq, locA_word c h _ _ _ hk hp]
    have hdiv : y / laneCount c / maxA c = y / bankRowsB c := by
      rw [hM, Nat.div_div_eq_div_mul]
    have hmod : y % bankRowsB c = y % laneCount c + laneCount c * (y / laneCount c % maxA c) := by
      rw [hM, Nat.mod_mul]
    rw [hdiv, hmod]
    simp only [Prod.mk.injEq, true_and]
    rw [hrel, Nat.add_mul]
    have e1 : laneCount c * (y / laneCount c % maxA c) * bChunkWidth c k =
        y / laneCount c % maxA c * (bChunkWidth c k * laneCount c) := by
      rw [Nat.mul_comm (laneCount c), Nat.mul_assoc, Nat.mul_comm (laneCount c)]
    rw [e1]
    omega

theorem depthB_pos (c : Config) (h : c.Legal) : 0 < depthB c := by
  have hd := h.1
  have hm : c.depth % ratioUp c = 0 := h.2.2.2.2.2.1
  have hR := ratioUp_pos c
  have hL := laneCount_pos c
  unfold depthB
  apply Nat.div_pos _ hR
  have hle : ratioUp c ≤ c.depth := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)
  calc ratioUp c ≤ c.depth := hle
    _ ≤ c.depth * laneCount c := Nat.le_mul_of_pos_right _ hL

/-- Every in-range B word lies inside the logical memory. -/
theorem bLane_row (c : Config) (h : c.Legal) (y j : Nat) (hy : y < depthB c)
    (hj : j < bTotalWidth c) : bLane c y j / totalWidth c < c.depth := by
  obtain ⟨hk, hq, hj'⟩ := bLane_spec c h j hj
  generalize (bLaneOf c j).1 = k at hk hq hj'
  generalize (bLaneOf c j).2 = q at hq hj'
  subst hj'
  have hW : 0 < totalWidth c := h.2.2.2.2.2.2.1
  have hw := (aChunkWidth_pos c h k hk).1
  by_cases hr : 0 ≤ c.ratioBits
  · obtain ⟨hrel, _⟩ := (tile_width_relation c h k hk).1 hr
    have hlt := (aLane_aWordBit c h k (q % aChunkWidth c k) hk (Nat.mod_lt _ hw)).1
    rw [bLane_nonneg c h hr y k q hk hq, Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hlt,
      Nat.add_zero]
    have hL : laneCount c = 1 := laneCount_of_nonneg c hr
    have hR := ratioUp_pos c
    have hs : q / aChunkWidth c k < ratioUp c := by
      rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm, ← hrel]
      exact hq
    have hdB : depthB c = c.depth / ratioUp c := by simp [depthB, hL]
    rw [hdB] at hy
    have h1 : (y + 1) * ratioUp c ≤ c.depth / ratioUp c * ratioUp c := Nat.mul_le_mul_right _ hy
    have h2 := Nat.div_mul_le_self c.depth (ratioUp c)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · have hr' : c.ratioBits < 0 := by omega
    obtain ⟨hrel, _⟩ := (tile_width_relation c h k hk).2 hr'
    have hR : ratioUp c = 1 := ratioUp_of_neg c hr'
    have hL := laneCount_pos c
    have hwB : 0 < bChunkWidth c k := by
      rcases Nat.eq_zero_or_pos (bChunkWidth c k) with h0 | h0
      · rw [h0, Nat.zero_mul] at hrel; omega
      · exact h0
    have hp : y % laneCount c * bChunkWidth c k + q < aChunkWidth c k := by
      rw [hrel]
      have := Nat.mod_lt y hL
      have h2 : (y % laneCount c + 1) * bChunkWidth c k ≤ laneCount c * bChunkWidth c k :=
        Nat.mul_le_mul_right _ this
      rw [Nat.add_mul, Nat.one_mul] at h2
      rw [Nat.mul_comm (bChunkWidth c k)]
      omega
    have hlt := (aLane_aWordBit c h k _ hk hp).1
    rw [bLane_neg c h hr' y k q hk hq, Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hlt,
      Nat.add_zero]
    have hdB : depthB c = c.depth * laneCount c := by simp [depthB, hR]
    rw [hdB] at hy
    exact (Nat.div_lt_iff_lt_mul hL).2 hy

/-- `bLane y` is injective on the B word bits. -/
theorem bLane_inj (c : Config) (h : c.Legal) (y j j' : Nat) (hj : j < bTotalWidth c)
    (hj' : j' < bTotalWidth c) (he : bLane c y j = bLane c y j') : j = j' := by
  obtain ⟨hk, hq, e⟩ := bLane_spec c h j hj
  obtain ⟨hk', hq', e'⟩ := bLane_spec c h j' hj'
  have l1 := locA_bLane c h y _ _ hk hq
  have l2 := locA_bLane c h y _ _ hk' hq'
  rw [e] at l1
  rw [e', ← he, l1] at l2
  simp only [Prod.mk.injEq, true_and] at l2
  obtain ⟨hkk, hqq⟩ := l2
  rw [← e, ← e', ← hkk]
  rw [← hkk] at hqq
  have : (bLaneOf c j).2 = (bLaneOf c j').2 := by omega
  rw [this]


theorem split_eq (x x' m : Nat) : (x / m = x' / m ∧ x % m = x' % m) ↔ x = x' := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [← Nat.div_add_mod x m, ← Nat.div_add_mod x' m, h1, h2]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem div_eq_bounds (x d q : Nat) (hd : 0 < d) : x / d = q ↔ q * d ≤ x ∧ x < q * d + d := by
  rw [Nat.div_eq_iff hd]
  omega

/-- Rows of a wider B tile (`wB = wA * R`) overlap the A row `Q` iff `Q / R = P`. -/
theorem rows_overlap_wide (Q P w R : Nat) (hw : 0 < w) (hR : 0 < R) :
    (Q * w < P * (w * R) + w * R ∧ P * (w * R) < Q * w + w) ↔ Q / R = P := by
  have e1 : P * (w * R) + w * R = (P * R + R) * w := by
    rw [Nat.add_mul, Nat.mul_comm w R, ← Nat.mul_assoc]
  have e2 : P * (w * R) = P * R * w := by rw [Nat.mul_comm w R, ← Nat.mul_assoc]
  have e3 : Q * w + w = (Q + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
  rw [e1, e2, e3, Nat.mul_lt_mul_right hw, Nat.mul_lt_mul_right hw, div_eq_bounds _ _ _ hR]
  omega

/-- Rows of a narrower B tile (`wA = wB * L`) overlap the A row `Q` iff `P / L = Q`. -/
theorem rows_overlap_narrow (Q P v L : Nat) (hv : 0 < v) (hL : 0 < L) :
    (Q * (v * L) < P * v + v ∧ P * v < Q * (v * L) + v * L) ↔ P / L = Q := by
  have e1 : Q * (v * L) = Q * L * v := by rw [Nat.mul_comm v L, ← Nat.mul_assoc]
  have e2 : P * v + v = (P + 1) * v := by rw [Nat.add_mul, Nat.one_mul]
  have e3 : Q * L * v + v * L = (Q * L + L) * v := by rw [Nat.add_mul, Nat.mul_comm v L]
  rw [e1, e2, e3, Nat.mul_lt_mul_right hv, Nat.mul_lt_mul_right hv, div_eq_bounds _ _ _ hL]
  omega

/-- A word `a` and a wider B word `y` (`WB = WA * R`) share a bit iff `a / R = y`. -/
theorem words_overlap_wide (a y W R : Nat) (hW : 0 < W) (hR : 0 < R) :
    (a * W < (y + 1) * (W * R) ∧ y * (W * R) < (a + 1) * W) ↔ a / R = y := by
  have e1 : (y + 1) * (W * R) = (y * R + R) * W := by
    rw [Nat.mul_comm W R, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  have e2 : y * (W * R) = y * R * W := by rw [Nat.mul_comm W R, ← Nat.mul_assoc]
  rw [e1, e2, Nat.mul_lt_mul_right hW, Nat.mul_lt_mul_right hW, div_eq_bounds _ _ _ hR]
  omega

/-- A word `a` and a narrower B word `y` (`WA = WB * L`) share a bit iff `y / L = a`. -/
theorem words_overlap_narrow (a y V L : Nat) (hV : 0 < V) (hL : 0 < L) :
    (a * (V * L) < (y + 1) * V ∧ y * V < (a + 1) * (V * L)) ↔ y / L = a := by
  have e1 : a * (V * L) = a * L * V := by rw [Nat.mul_comm V L, ← Nat.mul_assoc]
  have e2 : (a + 1) * (V * L) = (a * L + L) * V := by
    rw [Nat.mul_comm V L, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  rw [e1, e2, Nat.mul_lt_mul_right hV, Nat.mul_lt_mul_right hV, div_eq_bounds _ _ _ hL]
  omega

/-- The bank and row of a wider-B address pair agree iff `a / R = y`. -/
theorem bank_rows_wide (a y R M : Nat) (hR : 0 < R) :
    (y / M = a / (R * M) ∧ a % (R * M) / R = y % M) ↔ a / R = y := by
  have h1 : a / (R * M) = a / R / M := (Nat.div_div_eq_div_mul a R M).symm
  have h2 : a % (R * M) / R = a / R % M := by
    rw [Nat.mod_mul, Nat.add_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt (Nat.mod_lt _ hR),
      Nat.add_zero]
  rw [h1, h2]
  constructor
  · rintro ⟨e1, e2⟩
    exact (split_eq _ _ M).1 ⟨e1.symm, e2⟩
  · intro e
    rw [e]
    exact ⟨rfl, rfl⟩

/-- The bank and row of a narrower-B address pair agree iff `y / L = a`. -/
theorem bank_rows_narrow (a y L N : Nat) (hL : 0 < L) :
    (y / (L * N) = a / N ∧ y % (L * N) / L = a % N) ↔ y / L = a := by
  have h1 : y / (L * N) = y / L / N := (Nat.div_div_eq_div_mul y L N).symm
  have h2 : y % (L * N) / L = y / L % N := by
    rw [Nat.mod_mul, Nat.add_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt (Nat.mod_lt _ hL),
      Nat.add_zero]
  rw [h1, h2]
  exact split_eq _ _ N

/-- A write collision in the tiles of the selected bank is exactly a shared
bit of the two logical words. -/
theorem collision_geometry (c : Config) (h : c.Legal) (a y k : Nat) (ha : a < c.depth)
    (hy : y < depthB c) (hk : k < chunkCount c) :
    ((!multibank c || decide (y / bankRowsB c = a / maxA c)) &&
      decide (a % maxA c * aChunkWidth c k < y % bankRowsB c * bChunkWidth c k + bChunkWidth c k ∧
        y % bankRowsB c * bChunkWidth c k < a % maxA c * aChunkWidth c k + aChunkWidth c k)) =
    decide (a * totalWidth c < (y + 1) * bTotalWidth c ∧
      y * bTotalWidth c < (a + 1) * totalWidth c) := by
  have hbank : (!multibank c || decide (y / bankRowsB c = a / maxA c)) =
      decide (y / bankRowsB c = a / maxA c) := by
    cases hm : multibank c
    · have h1 := (address_splitA c h a ha).2.2
      have h2 := (address_splitB c h y hy).2.2
      have hb1 : bankCount c = 1 := by
        have := bankCount_pos c h
        simp only [multibank, decide_eq_false_iff_not] at hm
        omega
      rw [hb1] at h1 h2
      have e1 : a / maxA c = 0 := Nat.lt_one_iff.mp h1
      have e2 : y / bankRowsB c = 0 := Nat.lt_one_iff.mp h2
      simp [e1, e2]
    · simp
  rw [hbank, ← Bool.decide_and]
  apply decide_eq_decide.mpr
  have hW : 0 < totalWidth c := h.2.2.2.2.2.2.1
  have hw := (aChunkWidth_pos c h k hk).1
  by_cases hr : 0 ≤ c.ratioBits
  · obtain ⟨hrel, hWB⟩ := (tile_width_relation c h k hk).1 hr
    have hL : laneCount c = 1 := laneCount_of_nonneg c hr
    have hR := ratioUp_pos c
    have hM : maxA c = ratioUp c * bankRowsB c := by
      have := bankRowsB_mul c h
      rw [hL, Nat.mul_one] at this
      rw [← this, Nat.mul_comm]
    rw [hrel, hWB, rows_overlap_wide _ _ _ _ hw hR, words_overlap_wide _ _ _ _ hW hR, hM,
      bank_rows_wide _ _ _ _ hR]
  · have hr' : c.ratioBits < 0 := by omega
    obtain ⟨hrel, hWA⟩ := (tile_width_relation c h k hk).2 hr'
    have hR : ratioUp c = 1 := ratioUp_of_neg c hr'
    have hL := laneCount_pos c
    have hM : bankRowsB c = laneCount c * maxA c := by
      have := bankRowsB_mul c h
      rw [hR, Nat.mul_one] at this
      rw [this, Nat.mul_comm]
    have hwB : 0 < bChunkWidth c k := by
      rcases Nat.eq_zero_or_pos (bChunkWidth c k) with h0 | h0
      · rw [h0, Nat.zero_mul] at hrel; omega
      · exact h0
    have hWB : 0 < bTotalWidth c := by
      rcases Nat.eq_zero_or_pos (bTotalWidth c) with h0 | h0
      · rw [h0, Nat.zero_mul] at hWA; omega
      · exact h0
    rw [hrel, hWA, rows_overlap_narrow _ _ _ _ hwB hL, words_overlap_narrow _ _ _ _ hWB hL, hM,
      bank_rows_narrow _ _ _ _ hL]


/-! ## Pins and the logical event -/

theorem pins_logical {M : Type} (c : Config) (h : c.Legal) (input : Nat → PublicInput M) (u : Nat) :
    legalA c input u = decide ((logicalEvent c input u).addrA < c.depth) ∧
    legalB c input u = decide ((logicalEvent c input u).addrB < depthB c) ∧
    bankSelectA c input u = (logicalEvent c input u).addrA / 2 ^ aRowBits c % 2 ^ bankBits c ∧
    bankSelectB c input u = (logicalEvent c input u).addrB / 2 ^ bRowBits c % 2 ^ bankBits c ∧
    rowAddressA c input u = (logicalEvent c input u).addrA % 2 ^ aRowBits c ∧
    rowAddressB c input u = (logicalEvent c input u).addrB % 2 ^ bRowBits c := by
  have hd := h.1
  have hdB := depthB_pos c h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [legalA, logicalEvent, clockDelay, relational]
    split
    · simp only [Bool.not_false]
      exact (decide_eq_true (by omega)).symm
    · rw [← decide_not]
      apply decide_eq_decide.mpr
      constructor <;> intro <;> omega
  · simp only [legalB, logicalEvent, clockDelay, relational]
    split
    · simp only [Bool.not_false]
      exact (decide_eq_true (by omega)).symm
    · rw [← decide_not]
      apply decide_eq_decide.mpr
      constructor <;> intro <;> omega
  · simp only [bankSelectA, logicalEvent, clockDelay]
    split <;> simp
  · simp only [bankSelectB, logicalEvent, clockDelay]
    split <;> simp
  · simp only [rowAddressA, logicalEvent, clockDelay]
    split <;> simp
  · simp only [rowAddressB, logicalEvent, clockDelay]
    split <;> simp


theorem writes_logical {M : Type} (c : Config) (h : c.Legal) (input : Nat → PublicInput M) (u : Nat) :
    qualifiedWriteA c input u = (logicalEvent c input u).writeA ∧
    (decide (c.memory = .block) && qualifiedWriteB c input u) = (logicalEvent c input u).writeB ∧
    readTokenA c input u = (logicalEvent c input u).tokenA ∧
    readTokenB c input u = (logicalEvent c input u).tokenB := by
  obtain ⟨hA, hB, _⟩ := pins_logical c h input u
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [qualifiedWriteA, hA]
    rfl
  · simp only [qualifiedWriteB, hB, logicalEvent, weB, enB, Bool.and_assoc]
  · simp only [readTokenA, hA]
    rfl
  · simp only [readTokenB, hB]
    rfl

theorem row_cover (r r' w q : Nat) (hq : q < w) :
    (r * w ≤ r' * w + q ∧ r' * w + q < r * w + w) ↔ r = r' := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_trichotomy r r' with hl | he | hg
    · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
    · exact he
    · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hg)
      rw [Nat.succ_mul] at this
      omega
  · rintro rfl
    omega

theorem laneB_some (c : Config) (y z j : Nat) (hj : laneB? c y z = some j) :
    j < bTotalWidth c ∧ bLane c y j = z := by
  unfold laneB? at hj
  have h1 := List.mem_of_find?_eq_some hj
  have h2 := List.find?_some hj
  simp only [List.mem_range] at h1
  simp only [beq_iff_eq] at h2
  exact ⟨h1, h2⟩

theorem laneB_isSome (c : Config) (y z : Nat) :
    (laneB? c y z).isSome = true ↔ ∃ j, j < bTotalWidth c ∧ bLane c y j = z := by
  unfold laneB?
  rw [List.find?_isSome]
  simp [List.mem_range]

theorem strobeA_eq {M : Type} (c : Config) (input : Nat → PublicInput M) (bank u : Nat) :
    writeStrobeA c input bank u =
      (qualifiedWriteA c input u && (!multibank c || decide (bankSelectA c input u = bank))) := by
  unfold writeStrobeA bankWrite
  cases multibank c <;> simp

theorem strobeB_eq {M : Type} (c : Config) (input : Nat → PublicInput M) (bank u : Nat) :
    writeStrobeB c input bank u =
      (decide (c.memory = .block) && qualifiedWriteB c input u &&
        (!multibank c || decide (bankSelectB c input u = bank))) := by
  unfold writeStrobeB bankWrite
  cases c.memory <;> cases multibank c <;> simp

/-- Port A of the tile holding flat bit `z` writes it exactly when the
logical A write covers it. -/
theorem coverA_correct {M : Type} (c : Config) (h : c.Legal) (input : Nat → PublicInput M)
    (u z : Nat) (hz : z / totalWidth c < c.depth) :
    covers (ramPins c input (locA c z).1 (locA c z).2.1 u).a (locA c z).2.2 =
      coverA c (logicalEvent c input u) z := by
  obtain ⟨hk, hq, hz'⟩ := flat_decompose c h z
  generalize z / totalWidth c = x at hz hz'
  generalize (aLaneOf c (z % totalWidth c)).1 = k at hk hq hz'
  generalize (aLaneOf c (z % totalWidth c)).2 = q at hq hz'
  subst hz'
  have hW : 0 < totalWidth c := h.2.2.2.2.2.2.1
  have hlt := (aLane_aWordBit c h k q hk hq).1
  have hdiv : (x * totalWidth c + aWordBit c k q) / totalWidth c = x := by
    rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hlt, Nat.add_zero]
  rw [locA_word c h x k q hk hq]
  obtain ⟨_, _, hsA, _, hrA, _⟩ := pins_logical c h input u
  obtain ⟨hqA, _⟩ := writes_logical c h input u
  simp only [covers, coverA, hdiv, bitBase]
  change (true && writeStrobeA c input (x / maxA c) u &&
    decide (rowAddressA c input u * aChunkWidth c k ≤ x % maxA c * aChunkWidth c k + q ∧
      x % maxA c * aChunkWidth c k + q < rowAddressA c input u * aChunkWidth c k + aChunkWidth c k)) = _
  rw [strobeA_eq, hqA, hsA, hrA]
  cases hw : (logicalEvent c input u).writeA
  · simp
  · have ha : (logicalEvent c input u).addrA < c.depth := by
      simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact hw.1.2
    obtain ⟨e1, e2, _⟩ := address_splitA c h _ ha
    rw [e1, e2]
    simp only [Bool.true_and]
    have hrow := row_cover ((logicalEvent c input u).addrA % maxA c) (x % maxA c) (aChunkWidth c k) q hq
    cases hm : multibank c
    · have hd := single_bank_depth c h hm
      have ex : x % maxA c = x := Nat.mod_eq_of_lt (by omega)
      have ea : (logicalEvent c input u).addrA % maxA c = (logicalEvent c input u).addrA :=
        Nat.mod_eq_of_lt (by omega)
      simp only [Bool.not_false, Bool.true_or, Bool.true_and]
      apply decide_eq_decide.mpr
      rw [hrow, ex, ea]
      exact eq_comm
    · simp only [Bool.not_true, Bool.false_or]
      rw [← Bool.decide_and]
      apply decide_eq_decide.mpr
      rw [hrow]
      exact (split_eq _ _ _).trans eq_comm


/-- Port B of the tile holding flat bit `z` writes it exactly when the
logical B write covers it. -/
theorem coverB_correct {M : Type} (c : Config) (h : c.Legal) (input : Nat → PublicInput M)
    (u z : Nat) (hz : z / totalWidth c < c.depth) :
    covers (ramPins c input (locA c z).1 (locA c z).2.1 u).b (locA c z).2.2 =
      coverB c (logicalEvent c input u) z := by
  obtain ⟨hk, hq, hz'⟩ := flat_decompose c h z
  generalize z / totalWidth c = x at hz hz'
  generalize (aLaneOf c (z % totalWidth c)).1 = k at hk hq hz'
  generalize (aLaneOf c (z % totalWidth c)).2 = q at hq hz'
  subst hz'
  have hlocz := locA_word c h x k q hk hq
  rw [hlocz]
  obtain ⟨_, _, _, hsB, _, hrB⟩ := pins_logical c h input u
  obtain ⟨_, hqB, _⟩ := writes_logical c h input u
  simp only [covers, coverB, bitBase]
  change (true && writeStrobeB c input (x / maxA c) u &&
    decide (rowAddressB c input u * bChunkWidth c k ≤ x % maxA c * aChunkWidth c k + q ∧
      x % maxA c * aChunkWidth c k + q < rowAddressB c input u * bChunkWidth c k + bChunkWidth c k)) = _
  rw [strobeB_eq, hqB, hsB, hrB]
  cases hw : (logicalEvent c input u).writeB
  · simp
  · have hy : (logicalEvent c input u).addrB < depthB c := by
      simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact hw.1.2
    obtain ⟨e1, e2, hbB⟩ := address_splitB c h _ hy
    rw [e1, e2]
    simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [laneB_isSome]
    generalize (logicalEvent c input u).addrB = y at hy hbB ⊢
    constructor
    · intro hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      obtain ⟨hbank, hlo, hhi⟩ := hc
      have hbk : y / bankRowsB c = x / maxA c := by
        rcases hbank with hm | hb
        · have hb1 : bankCount c = 1 := by
            have := bankCount_pos c h
            simp only [multibank, decide_eq_false_iff_not] at hm
            omega
          have h1 := (address_splitA c h x hz).2.2
          rw [hb1] at h1 hbB
          rw [Nat.lt_one_iff.mp h1, Nat.lt_one_iff.mp hbB]
        · exact hb
      refine ⟨bWordBit c k (x % maxA c * aChunkWidth c k + q - y % bankRowsB c * bChunkWidth c k),
        bWordBit_lt c h k _ hk (by omega), ?_⟩
      apply locA_inj c h
      rw [locA_bLane c h y k _ hk (by omega), hlocz, hbk]
      simp only [Prod.mk.injEq, true_and]
      omega
    · rintro ⟨j, hj, hjz⟩
      obtain ⟨hk', hq', hj'⟩ := bLane_spec c h j hj
      have hl := locA_bLane c h y _ _ hk' hq'
      rw [hj', hjz, hlocz] at hl
      simp only [Prod.mk.injEq] at hl
      obtain ⟨hb, hkk, hp⟩ := hl
      subst hkk
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨Or.inr hb.symm, by omega, by omega⟩

theorem dataA_correct {M : Type} (c : Config) (h : c.Legal) (input : Nat → PublicInput M)
    (u z : Nat) (hz : z / totalWidth c < c.depth)
    (hc : coverA c (logicalEvent c input u) z = true) :
    (newCellA (ramPins c input (locA c z).1 (locA c z).2.1 u) (locA c z).2.2).value =
      some ((logicalEvent c input u).dataA.testBit (z % totalWidth c)) := by
  obtain ⟨hk, hq, hz'⟩ := flat_decompose c h z
  generalize z / totalWidth c = x at hz hz'
  generalize (aLaneOf c (z % totalWidth c)).1 = k at hk hq hz'
  generalize (aLaneOf c (z % totalWidth c)).2 = q at hq hz'
  subst hz'
  have hW : 0 < totalWidth c := h.2.2.2.2.2.2.1
  have hlt := (aLane_aWordBit c h k q hk hq).1
  have hdiv : (x * totalWidth c + aWordBit c k q) / totalWidth c = x := by
    rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hmod : (x * totalWidth c + aWordBit c k q) % totalWidth c = aWordBit c k q := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [locA_word c h x k q hk hq, hmod]
  simp only [coverA, hdiv, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨_, hx⟩ := hc
  obtain ⟨_, _, _, _, hrA, _⟩ := pins_logical c h input u
  have hrow : rowAddressA c input u = x % maxA c := by
    rw [hrA, (address_splitA c h _ (hx ▸ hz)).2.1, hx]
  simp only [newCellA, pinBit, bitBase]
  change some (if hi : x % maxA c * aChunkWidth c k + q - rowAddressA c input u * aChunkWidth c k <
      aChunkWidth c k then
    (clockDelay 0 (aDataDelay c) (fun t => (input t).dina) u).testBit
      (aWordBit c k (x % maxA c * aChunkWidth c k + q - rowAddressA c input u * aChunkWidth c k))
    else false) = _
  rw [hrow, Nat.add_sub_cancel_left]
  simp only [hq, ↓reduceDIte]
  rfl

theorem dataB_correct {M : Type} (c : Config) (h : c.Legal) (input : Nat → PublicInput M)
    (u z j : Nat) (hc : coverB c (logicalEvent c input u) z = true)
    (hj : laneB? c (logicalEvent c input u).addrB z = some j) :
    (newCellB (ramPins c input (locA c z).1 (locA c z).2.1 u) (locA c z).2.2).value =
      some ((logicalEvent c input u).dataB.testBit j) := by
  obtain ⟨hjw, hjz⟩ := laneB_some c _ _ _ hj
  have hw : (logicalEvent c input u).writeB = true := by
    simp only [coverB, Bool.and_eq_true] at hc
    exact hc.1
  have hy : (logicalEvent c input u).addrB < depthB c := by
    simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.1.2
  obtain ⟨hk', hq', hj'⟩ := bLane_spec c h j hjw
  have hl := locA_bLane c h (logicalEvent c input u).addrB _ _ hk' hq'
  rw [hj', hjz] at hl
  rw [hl]
  obtain ⟨_, _, _, _, _, hrB⟩ := pins_logical c h input u
  have hrow : rowAddressB c input u = (logicalEvent c input u).addrB % bankRowsB c := by
    rw [hrB, (address_splitB c h _ hy).2.1]
  simp only [newCellB, pinBit, bitBase]
  change some (if hi : (logicalEvent c input u).addrB % bankRowsB c * bChunkWidth c (bLaneOf c j).1 +
      (bLaneOf c j).2 - rowAddressB c input u * bChunkWidth c (bLaneOf c j).1 <
      bChunkWidth c (bLaneOf c j).1 then
    (clockDelay 0 (bDataDelay c) (fun t => (input t).dinb) u).testBit
      (bWordBit c (bLaneOf c j).1 ((logicalEvent c input u).addrB % bankRowsB c *
        bChunkWidth c (bLaneOf c j).1 + (bLaneOf c j).2 -
        rowAddressB c input u * bChunkWidth c (bLaneOf c j).1))
    else false) = _
  rw [hrow, Nat.add_sub_cancel_left]
  simp only [hq', ↓reduceDIte, hj']
  rfl

theorem row_lt_bankDepth (c : Config) (h : c.Legal) (x : Nat) (hx : x < c.depth) :
    x % maxA c < bankDepth c := by
  have hm := maxA_pos c h
  have h1 : x % maxA c < rowsPerBank c := by
    unfold rowsPerBank
    rw [Nat.lt_min]
    exact ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx, Nat.mod_lt _ hm⟩
  have h2 : rowsPerBank c ≤ baseBankDepth c := Nat.le_max_left _ _
  have h3 : baseBankDepth c ≤ bankDepth c := by
    unfold bankDepth
    split
    · exact le_two_pow_ceilLog2 _
    · exact Nat.le_refl _
  omega

/-- Simulation invariant: at every clock, the tile cell holding flat bit `z`
of the logical memory holds exactly its logical value. -/
theorem memory_invariant {M : Type} (c : Config) (h : c.Legal) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (u z : Nat) (hz : z / totalWidth c < c.depth) :
    (historyCell (sourceInitialMemory c rows (locA c z).1 (locA c z).2.1)
      (eventHistory (ramPins c input (locA c z).1 (locA c z).2.1) u) (locA c z).2.2).value =
    memoryAt c rows input u z := by
  induction u with
  | zero =>
    simp only [eventHistory, historyCell, memoryAt]
    obtain ⟨hk, hq, hz'⟩ := flat_decompose c h z
    generalize z / totalWidth c = x at hz hz'
    generalize (aLaneOf c (z % totalWidth c)).1 = k at hk hq hz'
    generalize (aLaneOf c (z % totalWidth c)).2 = q at hq hz'
    subst hz'
    have hW : 0 < totalWidth c := h.2.2.2.2.2.2.1
    have hw := (aChunkWidth_pos c h k hk).1
    have hlt := (aLane_aWordBit c h k q hk hq).1
    have hmod : (x * totalWidth c + aWordBit c k q) % totalWidth c = aWordBit c k q := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [locA_word c h x k q hk hq, hmod, source_initial_memory_exact]
    have hpd : (x % maxA c * aChunkWidth c k + q) / aChunkWidth c k = x % maxA c := by
      rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hq, Nat.add_zero]
    have hpm : (x % maxA c * aChunkWidth c k + q) % aChunkWidth c k = q := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    have hx : x / maxA c * maxA c + x % maxA c = x := by
      have := Nat.div_add_mod x (maxA c)
      rw [Nat.mul_comm] at this
      exact this
    have hin : x % maxA c < min (bankDepth c) (c.depth - x / maxA c * maxA c) := by
      rw [Nat.lt_min]
      exact ⟨row_lt_bankDepth c h x hz, by omega⟩
    simp only [hpd, hpm, hx, hin, ↓reduceIte]
  | succ u ih =>
    simp only [eventHistory, historyCell]
    rw [coverA_correct c h input u z hz, coverB_correct c h input u z hz]
    simp only [memoryAt]
    cases hA : coverA c (logicalEvent c input u) z <;>
      cases hB : coverB c (logicalEvent c input u) z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      split
      · rename_i hwB
        have hn : laneB? c (logicalEvent c input u).addrB z = none := by
          simp only [coverB, hwB, Bool.true_and] at hB
          cases hl : laneB? c (logicalEvent c input u).addrB z
          · rfl
          · rw [hl] at hB
            simp at hB
        rw [hn]
      · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hwB : (logicalEvent c input u).writeB = true := by
        simp only [coverB, Bool.and_eq_true] at hB
        exact hB.1
      have hs : (laneB? c (logicalEvent c input u).addrB z).isSome = true := by
        simp only [coverB, Bool.and_eq_true] at hB
        exact hB.2
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
      rw [dataB_correct c h input u z j hB hj]
      simp only [hwB, ↓reduceIte, hj]
    · simp only [↓reduceIte, Bool.false_eq_true]
      exact dataA_correct c h input u z hz hA
    · simp only [↓reduceIte]
      rfl


/-! ## The read path -/

theorem busCreate_all (widths : List Nat) (n : Nat) (f : Nat → ReadResponse) :
    busCreate widths ((List.range n).map (fun k => some (f k))) =
      some (fun i => if (locate widths i).1 < n then
        ((f (locate widths i).1).cells[(locate widths i).2]?).bind Cell.value else none) := by
  have hall : ((List.range n).map (fun k => some (f k))).all Option.isSome = true := by simp
  simp only [busCreate, hall, ↓reduceIte, getD_range_map]
  congr 1
  funext i
  split <;> simp

theorem specifiedReadA_cell {wa wb : Nat} (initial : Nat → Cell) (older : List (RamPins wa wb))
    (event : RamPins wa wb) (q : Nat) (hq : q < wa) :
    ((specifiedReadA initial older event).cells[q]?).bind Cell.value =
      if writeCollision event then none
      else (historyCell initial older (event.a.address * wa + q)).value := by
  simp only [specifiedReadA, List.getElem?_map, List.getElem?_range hq, Option.map_some,
    Option.bind_some]
  split <;> rfl

theorem specifiedReadB_cell {wa wb : Nat} (initial : Nat → Cell) (older : List (RamPins wa wb))
    (event : RamPins wa wb) (q : Nat) (hq : q < wb) :
    ((specifiedReadB initial older event).cells[q]?).bind Cell.value =
      if writeCollision event then none
      else (historyCell initial older (event.b.address * wb + q)).value := by
  simp only [specifiedReadB, List.getElem?_map, List.getElem?_range hq, Option.map_some,
    Option.bind_some]
  split <;> rfl

theorem unpackA_tile (c : Config) (h : c.Legal) (bus : Nat → Option Bool) (i : Nat)
    (hi : i < totalWidth c) :
    unpackA c bus i = bus (aChunkOffset c (aLaneOf c i).1 + (aLaneOf c i).2) := by
  unfold unpackA
  split
  · rfl
  · rename_i hp
    have hp' : permuteA c = false := by simpa using hp
    have hs := (chunk_facts c h).1
    obtain ⟨_, _, h3⟩ := locate_spec (chunkWidths c) i (by rw [hs]; exact hi)
    simp only [aLaneOf, hp', Bool.false_eq_true, ↓reduceIte, aChunkOffset]
    rw [h3]

theorem unpackB_tile (c : Config) (h : c.Legal) (bus : Nat → Option Bool) (j : Nat)
    (hj : j < bTotalWidth c) :
    unpackB c bus j = bus (bChunkOffset c (bLaneOf c j).1 + (bLaneOf c j).2) := by
  unfold unpackB
  split
  · rfl
  · rename_i hp
    have hp' : permuteB c = false := by simpa using hp
    have hs := bChunk_sum c h
    obtain ⟨_, _, h3⟩ := locate_spec (bChunkWidths c) j (by rw [hs]; exact hj)
    simp only [bLaneOf, hp', Bool.false_eq_true, ↓reduceIte, bChunkOffset]
    rw [h3]

theorem portBus_bank (c : Config) (sel : Nat) (banks : Nat → Option (Nat → Option Bool))
    (h1 : sel < 2 ^ bankBits c) (h2 : sel < bankCount c) (h3 : multibank c = false → sel = 0) :
    portBus c sel banks = banks sel := by
  rw [portBus_select c sel banks h1]
  cases hm : multibank c
  · simp [h3 hm]
  · simp [h2]

theorem writeCollision_ramPins {M : Type} (c : Config) (input : Nat → PublicInput M)
    (b k u : Nat) :
    writeCollision (ramPins c input b k u) =
      (writeStrobeA c input b u && writeStrobeB c input b u &&
        decide (rowAddressA c input u * aChunkWidth c k <
            rowAddressB c input u * bChunkWidth c k + bChunkWidth c k ∧
          rowAddressB c input u * bChunkWidth c k <
            rowAddressA c input u * aChunkWidth c k + aChunkWidth c k)) := by
  show (true && writeStrobeA c input b u && true && writeStrobeB c input b u &&
    decide (rowAddressA c input u * aChunkWidth c k <
        rowAddressB c input u * bChunkWidth c k + bChunkWidth c k ∧
      rowAddressB c input u * bChunkWidth c k <
        rowAddressA c input u * aChunkWidth c k + aChunkWidth c k)) = _
  simp only [Bool.true_and, Bool.and_true]

/-- The tiles of the bank a port reads collide exactly when the two logical
writes share a bit. -/
theorem collision_bank {M : Type} (c : Config) (h : c.Legal) (input : Nat → PublicInput M)
    (b k u : Nat) (hk : k < chunkCount c)
    (hb : (b = (logicalEvent c input u).addrA / maxA c ∧ (logicalEvent c input u).addrA < c.depth) ∨
      (b = (logicalEvent c input u).addrB / bankRowsB c ∧
        (logicalEvent c input u).addrB < depthB c)) :
    writeCollision (ramPins c input b k u) = collision c (logicalEvent c input u) := by
  rw [writeCollision_ramPins, strobeA_eq, strobeB_eq]
  obtain ⟨_, _, hsA, hsB, hrA, hrB⟩ := pins_logical c h input u
  obtain ⟨hqA, hqB, _⟩ := writes_logical c h input u
  rw [hqA, hqB]
  unfold collision
  cases hwA : (logicalEvent c input u).writeA
  · simp
  cases hwB : (logicalEvent c input u).writeB
  · simp
  have ha : (logicalEvent c input u).addrA < c.depth := by
    simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at hwA
    exact hwA.1.2
  have hy : (logicalEvent c input u).addrB < depthB c := by
    simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at hwB
    exact hwB.1.2
  obtain ⟨eA1, eA2, _⟩ := address_splitA c h _ ha
  obtain ⟨eB1, eB2, _⟩ := address_splitB c h _ hy
  rw [hsA, hsB, hrA, hrB, eA1, eA2, eB1, eB2]
  simp only [Bool.true_and]
  rw [← collision_geometry c h _ _ k ha hy hk]
  rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · simp
  · have hcomm : decide ((logicalEvent c input u).addrA / maxA c =
        (logicalEvent c input u).addrB / bankRowsB c) =
        decide ((logicalEvent c input u).addrB / bankRowsB c =
          (logicalEvent c input u).addrA / maxA c) := decide_eq_decide.mpr eq_comm
    rw [hcomm]
    simp

theorem ramPins_address {M : Type} (c : Config) (input : Nat → PublicInput M) (b k u : Nat) :
    (ramPins c input b k u).a.address = rowAddressA c input u ∧
      (ramPins c input b k u).b.address = rowAddressB c input u := ⟨rfl, rfl⟩

/-- Port A returns the logical word of its registered address, `bram_latency`
clocks later, for every in-range address. -/
theorem readA_word {M : Type} (c : Config) (h : c.Legal) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) (ht : c.ramLatency ≤ t)
    (ha : (logicalEvent c input (t - c.ramLatency)).addrA < c.depth) :
    (execute c miscZero (sourceInitialMemory c rows) input t).a =
      some ((List.range (totalWidth c)).reverse.map (fun i =>
        if collision c (logicalEvent c input (t - c.ramLatency)) then none
        else memoryAt c rows input (t - c.ramLatency)
          ((logicalEvent c input (t - c.ramLatency)).addrA * totalWidth c + i))) := by
  have hnt : ¬ t < c.ramLatency := by omega
  have hW : 0 < totalWidth c := h.2.2.2.2.2.2.1
  obtain ⟨_, _, hsA, _, hrA, _⟩ := pins_logical c h input (t - c.ramLatency)
  obtain ⟨eA1, eA2, hbank⟩ := address_splitA c h _ ha
  generalize hA : (logicalEvent c input (t - c.ramLatency)).addrA = A at ha hsA hrA eA1 eA2 hbank
  have hsel : readSelectA c input t = A / maxA c := by
    simp only [readSelectA, clockDelay, hnt, ↓reduceIte]
    rw [hsA, eA1]
  have hsel1 : A / maxA c < 2 ^ bankBits c := by
    rw [← eA1]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsel3 : multibank c = false → A / maxA c = 0 := fun hm =>
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (single_bank_depth c h hm))
  have hout : (fun k => bankOutputA c (sourceInitialMemory c rows) input (A / maxA c) k t) =
      (fun k => some (specifiedReadA (sourceInitialMemory c rows (A / maxA c) k)
        (eventHistory (ramPins c input (A / maxA c) k) (t - c.ramLatency))
        (ramPins c input (A / maxA c) k (t - c.ramLatency)))) := by
    funext k
    rw [(bank_output_timing c _ input (A / maxA c) k t).1]
    simp [hnt]
  simp only [execute]
  rw [hsel, portBus_bank c _ _ hsel1 hbank hsel3]
  simp only [bankBusA]
  rw [hout, busCreate_all]
  simp only [Option.map_some, msbWord, Option.some.injEq]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_reverse, List.mem_range] at hi
  rw [unpackA_tile c h _ i hi]
  obtain ⟨hk, hq, hi'⟩ := aLane_spec c h i hi
  have hlen : (aLaneOf c i).1 < (chunkWidths c).length := by
    rw [(chunk_facts c h).2.1]
    exact hk
  have hloc : locate (chunkWidths c) (aChunkOffset c (aLaneOf c i).1 + (aLaneOf c i).2) =
      aLaneOf c i :=
    locate_offset _ _ _ hlen (by simpa [aChunkWidth] using hq)
  rw [hloc]
  simp only [hk, ↓reduceIte]
  rw [specifiedReadA_cell _ _ _ _ hq,
    collision_bank c h input _ _ _ hk (Or.inl ⟨by rw [hA], by rw [hA]; exact ha⟩)]
  split
  · rfl
  · have hz : (A * totalWidth c + i) / totalWidth c < c.depth := by
      rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt hi, Nat.add_zero]
      exact ha
    have inv := memory_invariant c h rows input (t - c.ramLatency) (A * totalWidth c + i) hz
    have hl := locA_word c h A _ _ hk hq
    rw [hi'] at hl
    rw [hl] at inv
    rw [(ramPins_address c input _ _ _).1, hrA, eA2]
    exact inv

/-- Port B returns the logical word of its registered address (through the
lane map), `bram_latency` clocks later, for every in-range address. -/
theorem readB_word {M : Type} (c : Config) (h : c.Legal) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) (ht : c.ramLatency ≤ t)
    (hy : (logicalEvent c input (t - c.ramLatency)).addrB < depthB c) :
    (execute c miscZero (sourceInitialMemory c rows) input t).b =
      some ((List.range (bTotalWidth c)).reverse.map (fun j =>
        if collision c (logicalEvent c input (t - c.ramLatency)) then none
        else memoryAt c rows input (t - c.ramLatency)
          (bLane c (logicalEvent c input (t - c.ramLatency)).addrB j))) := by
  have hnt : ¬ t < c.ramLatency := by omega
  obtain ⟨_, _, _, hsB, _, hrB⟩ := pins_logical c h input (t - c.ramLatency)
  obtain ⟨eB1, eB2, hbank⟩ := address_splitB c h _ hy
  generalize hY : (logicalEvent c input (t - c.ramLatency)).addrB = Y at hy hsB hrB eB1 eB2 hbank
  have hsel : readSelectB c input t = Y / bankRowsB c := by
    simp only [readSelectB, clockDelay, hnt, ↓reduceIte]
    rw [hsB, eB1]
  have hsel1 : Y / bankRowsB c < 2 ^ bankBits c := by
    rw [← eB1]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsel3 : multibank c = false → Y / bankRowsB c = 0 := fun hm => by
    have hb1 : bankCount c = 1 := by
      have := bankCount_pos c h
      simp only [multibank, decide_eq_false_iff_not] at hm
      omega
    rw [hb1] at hbank
    exact Nat.lt_one_iff.mp hbank
  have hout : (fun k => bankOutputB c (sourceInitialMemory c rows) input (Y / bankRowsB c) k t) =
      (fun k => some (specifiedReadB (sourceInitialMemory c rows (Y / bankRowsB c) k)
        (eventHistory (ramPins c input (Y / bankRowsB c) k) (t - c.ramLatency))
        (ramPins c input (Y / bankRowsB c) k (t - c.ramLatency)))) := by
    funext k
    rw [(bank_output_timing c _ input (Y / bankRowsB c) k t).2]
    simp [hnt]
  simp only [execute]
  rw [hsel, portBus_bank c _ _ hsel1 hbank hsel3]
  simp only [bankBusB]
  rw [hout, busCreate_all]
  simp only [Option.map_some, msbWord, Option.some.injEq]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_reverse, List.mem_range] at hj
  rw [unpackB_tile c h _ j hj]
  obtain ⟨hk, hq, hj'⟩ := bLane_spec c h j hj
  have hlen : (bLaneOf c j).1 < (bChunkWidths c).length := by
    rw [bChunk_length c h]
    exact hk
  have hloc : locate (bChunkWidths c) (bChunkOffset c (bLaneOf c j).1 + (bLaneOf c j).2) =
      bLaneOf c j :=
    locate_offset _ _ _ hlen (by simpa [bChunkWidth] using hq)
  rw [hloc]
  simp only [hk, ↓reduceIte]
  rw [specifiedReadB_cell _ _ _ _ hq,
    collision_bank c h input _ _ _ hk (Or.inr ⟨by rw [hY], by rw [hY]; exact hy⟩)]
  split
  · rfl
  · have hz := bLane_row c h Y j hy hj
    have inv := memory_invariant c h rows input (t - c.ramLatency) (bLane c Y j) hz
    have hl := locA_bLane c h Y _ _ hk hq
    rw [hj'] at hl
    rw [hl] at inv
    rw [(ramPins_address c input _ _ _).2, hrB, eB2]
    exact inv

/-- **Refinement.** For every resolved configuration, every resolved
initialization matrix and every input history, the source-composed circuit
is observationally the logical dual-port RAM at every clock. -/
theorem refines_logical_dual_ram {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    observe c input t (execute c miscZero (sourceInitialMemory c rows) input t) =
      logicalOutput c miscZero rows input t := by
  have ho := public_output_timing c h miscZero (sourceInitialMemory c rows) input t
  have hsb := independent_sideband_timing c miscZero (sourceInitialMemory c rows) input t
  have htokA : readTokenA c input = fun u => (logicalEvent c input u).tokenA :=
    funext fun u => (writes_logical c h input u).2.2.1
  have htokB : readTokenB c input = fun u => (logicalEvent c input u).tokenB :=
    funext fun u => (writes_logical c h input u).2.2.2
  simp only [observe, logicalOutput]
  congr 1
  · unfold logicalReadA
    by_cases ht : t < c.ramLatency
    · have hn : (execute c miscZero (sourceInitialMemory c rows) input t).a = none := by
        have := ho.1
        have hd : decide (c.ramLatency ≤ t) = false := by simp; omega
        rw [hd] at this
        exact Option.not_isSome_iff_eq_none.mp (by simp [this])
      rw [hn]
      simp [observeRead, ht]
    · by_cases ha : (logicalEvent c input (t - c.ramLatency)).addrA < c.depth
      · rw [readA_word c h miscZero rows input t (by omega) ha]
        simp [observeRead, ht, ha]
      · have hs : (execute c miscZero (sourceInitialMemory c rows) input t).a.isSome = true := by
          rw [ho.1]
          simp
          omega
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
        rw [hw]
        simp [observeRead, ht, ha]
  · unfold logicalReadB
    by_cases ht : t < c.ramLatency
    · have hn : (execute c miscZero (sourceInitialMemory c rows) input t).b = none := by
        have := ho.2
        have hd : decide (c.ramLatency ≤ t) = false := by simp; omega
        rw [hd] at this
        exact Option.not_isSome_iff_eq_none.mp (by simp [this])
      rw [hn]
      simp [observeRead, ht]
    · by_cases hy : (logicalEvent c input (t - c.ramLatency)).addrB < depthB c
      · rw [readB_word c h miscZero rows input t (by omega) hy]
        simp [observeRead, ht, hy]
      · have hs : (execute c miscZero (sourceInitialMemory c rows) input t).b.isSome = true := by
          rw [ho.2]
          simp
          omega
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
        rw [hw]
        simp [observeRead, ht, hy]
  · rw [hsb.1, htokA]
  · rw [hsb.2.1, htokB]
  · exact hsb.2.2

/-! ## Consequences -/

/-- Source-scoped refinement: the only hypothesis is the frontend
classification; legality is derived. -/
theorem source_refines_logical_dual_ram {M : Type} (raw : RawConfig) (c : Config)
    (resolved : classify raw = .resolved c) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) :
    rawExecute raw miscZero (sourceInitialMemory c rows) input t =
      .active c (execute c miscZero (sourceInitialMemory c rows) input t) ∧
    observe c input t (execute c miscZero (sourceInitialMemory c rows) input t) =
      logicalOutput c miscZero rows input t :=
  ⟨by simp [rawExecute, resolved],
    refines_logical_dual_ram c (classify_resolved_legal raw c resolved) miscZero rows input t⟩

/-- CASPER-024, CASPER-077: `dvalid` is high exactly when the registered EN
was high and the registered address was in range `bram_latency` clocks
earlier, independent of the bank, the memory and the other port. -/
theorem port_valid_iff_read_token {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (t : Nat) :
    ((execute c miscZero initial input t).dvalidA = some true ↔
      c.asyncA = true ∧ c.ramLatency ≤ t ∧
        (logicalEvent c input (t - c.ramLatency)).tokenA = true) ∧
    ((execute c miscZero initial input t).dvalidB = some true ↔
      c.asyncB = true ∧ c.ramLatency ≤ t ∧
        (logicalEvent c input (t - c.ramLatency)).tokenB = true) := by
  have hsb := independent_sideband_timing c miscZero initial input t
  rw [hsb.1, hsb.2.1]
  have htA := (writes_logical c h input (t - c.ramLatency)).2.2.1
  have htB := (writes_logical c h input (t - c.ramLatency)).2.2.2
  constructor
  · cases ha : c.asyncA
    · simp
    · by_cases ht : t < c.ramLatency
      · have hn : ¬ c.ramLatency ≤ t := by omega
        simp [clockDelay, ht, hn]
      · have hn : c.ramLatency ≤ t := by omega
        simp [clockDelay, ht, hn, htA]
  · cases hb : c.asyncB
    · simp
    · by_cases ht : t < c.ramLatency
      · have hn : ¬ c.ramLatency ≤ t := by omega
        simp [clockDelay, ht, hn]
      · have hn : c.ramLatency ≤ t := by omega
        simp [clockDelay, ht, hn, htB]

/-- CASPER-024, CASPER-039: whenever `dvalid` is high the data output is the
logical word of the accepted address, for every bank count, enable mode and
memory kind. -/
theorem valid_read_is_logical_word {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    ((execute c miscZero (sourceInitialMemory c rows) input t).dvalidA = some true →
      (execute c miscZero (sourceInitialMemory c rows) input t).a =
        some ((List.range (totalWidth c)).reverse.map (fun i =>
          if collision c (logicalEvent c input (t - c.ramLatency)) then none
          else memoryAt c rows input (t - c.ramLatency)
            ((logicalEvent c input (t - c.ramLatency)).addrA * totalWidth c + i)))) ∧
    ((execute c miscZero (sourceInitialMemory c rows) input t).dvalidB = some true →
      (execute c miscZero (sourceInitialMemory c rows) input t).b =
        some ((List.range (bTotalWidth c)).reverse.map (fun j =>
          if collision c (logicalEvent c input (t - c.ramLatency)) then none
          else memoryAt c rows input (t - c.ramLatency)
            (bLane c (logicalEvent c input (t - c.ramLatency)).addrB j)))) := by
  have hv := port_valid_iff_read_token c h miscZero (sourceInitialMemory c rows) input t
  constructor
  · intro hd
    obtain ⟨_, ht, htok⟩ := hv.1.mp hd
    have ha : (logicalEvent c input (t - c.ramLatency)).addrA < c.depth := by
      simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at htok
      exact htok.2
    exact readA_word c h miscZero rows input t ht ha
  · intro hd
    obtain ⟨_, ht, htok⟩ := hv.2.mp hd
    have hy : (logicalEvent c input (t - c.ramLatency)).addrB < depthB c := by
      simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at htok
      exact htok.2
    exact readB_word c h miscZero rows input t ht hy

/-- The bank and tile row of flat bit `z` recombine to its logical row. -/
theorem locA_row (c : Config) (h : c.Legal) (z : Nat) :
    (locA c z).1 * maxA c + (locA c z).2.2 / aChunkWidth c (locA c z).2.1 = z / totalWidth c := by
  obtain ⟨hk, hq, _⟩ := flat_decompose c h z
  have hw := (aChunkWidth_pos c h _ hk).1
  simp only [locA]
  rw [Nat.mul_comm (z / totalWidth c % maxA c), Nat.mul_add_div hw, Nat.div_eq_of_lt hq,
    Nat.add_zero]
  have := Nat.div_add_mod (z / totalWidth c) (maxA c)
  rw [Nat.mul_comm] at this
  exact this

/-- CASPER-240: the padding rows of a partly filled final bank are never
written by either port and always hold zero. -/
theorem padded_rows_never_written {M : Type} (c : Config) (h : c.Legal) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (bank chunk p u : Nat) (hb : bank < bankCount c)
    (hk : chunk < chunkCount c) (hpad : c.depth ≤ bank * maxA c + p / aChunkWidth c chunk) :
    (historyCell (sourceInitialMemory c rows bank chunk)
      (eventHistory (ramPins c input bank chunk) u) p).value = some false := by
  have hw := (aChunkWidth_pos c h chunk hk).1
  have hsingle : multibank c = false → bank = 0 := fun hm => by
    have hb1 : bankCount c = 1 := by
      have := bankCount_pos c h
      simp only [multibank, decide_eq_false_iff_not] at hm
      omega
    rw [hb1] at hb
    exact Nat.lt_one_iff.mp hb
  induction u with
  | zero => exact padded_rows_initialized_zero c rows bank chunk p hpad
  | succ u ih =>
    obtain ⟨_, _, hsA, hsB, hrA, hrB⟩ := pins_logical c h input u
    have hA : covers (ramPins c input bank chunk u).a p = false := by
      cases hc : covers (ramPins c input bank chunk u).a p
      · rfl
      · exfalso
        change (true && writeStrobeA c input bank u &&
          decide (rowAddressA c input u * aChunkWidth c chunk ≤ p ∧
            p < rowAddressA c input u * aChunkWidth c chunk + aChunkWidth c chunk)) = true at hc
        rw [strobeA_eq, (writes_logical c h input u).1] at hc
        simp only [Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hc
        obtain ⟨⟨hwA, hsel⟩, hlo, hhi⟩ := hc
        have ha : (logicalEvent c input u).addrA < c.depth := by
          simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at hwA
          exact hwA.1.2
        obtain ⟨e1, e2, hbA⟩ := address_splitA c h _ ha
        rw [hrA, e2] at hlo hhi
        have hrow : p / aChunkWidth c chunk = (logicalEvent c input u).addrA % maxA c :=
          (div_eq_bounds _ _ _ hw).2 ⟨hlo, hhi⟩
        have hbank : bank = (logicalEvent c input u).addrA / maxA c := by
          rcases hsel with hm | hs'
          · rw [hsingle hm]
            have hb1 : bankCount c = 1 := by
              have := bankCount_pos c h
              simp only [multibank, decide_eq_false_iff_not] at hm
              omega
            rw [hb1] at hbA
            exact (Nat.lt_one_iff.mp hbA).symm
          · rw [hsA, e1] at hs'
            exact hs'.symm
        have hx := Nat.div_add_mod ((logicalEvent c input u).addrA) (maxA c)
        rw [Nat.mul_comm] at hx
        rw [hrow, hbank] at hpad
        omega
    have hB : covers (ramPins c input bank chunk u).b p = false := by
      cases hc : covers (ramPins c input bank chunk u).b p
      · rfl
      · exfalso
        change (true && writeStrobeB c input bank u &&
          decide (rowAddressB c input u * bChunkWidth c chunk ≤ p ∧
            p < rowAddressB c input u * bChunkWidth c chunk + bChunkWidth c chunk)) = true at hc
        rw [strobeB_eq, (writes_logical c h input u).2.1] at hc
        simp only [Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hc
        obtain ⟨⟨hwB, hsel⟩, hlo, hhi⟩ := hc
        have hy : (logicalEvent c input u).addrB < depthB c := by
          simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at hwB
          exact hwB.1.2
        obtain ⟨e1, e2, hbY⟩ := address_splitB c h _ hy
        rw [hrB, e2] at hlo hhi
        generalize (logicalEvent c input u).addrB = Y at hy e1 e2 hbY hlo hhi hsel hsB
        have hbank : bank = Y / bankRowsB c := by
          rcases hsel with hm | hs'
          · rw [hsingle hm]
            have hb1 : bankCount c = 1 := by
              have := bankCount_pos c h
              simp only [multibank, decide_eq_false_iff_not] at hm
              omega
            rw [hb1] at hbY
            exact (Nat.lt_one_iff.mp hbY).symm
          · rw [hsB, e1] at hs'
            exact hs'.symm
        have hq' : p - Y % bankRowsB c * bChunkWidth c chunk < bChunkWidth c chunk := by omega
        have hl := locA_bLane c h Y chunk _ hk hq'
        have hz := bLane_row c h Y _ hy (bWordBit_lt c h chunk _ hk hq')
        have hr := locA_row c h (bLane c Y (bWordBit c chunk (p - Y % bankRowsB c *
          bChunkWidth c chunk)))
        rw [hl] at hr
        have hp : Y % bankRowsB c * bChunkWidth c chunk +
            (p - Y % bankRowsB c * bChunkWidth c chunk) = p := by omega
        simp only [hp, ← hbank] at hr
        omega
    simp only [eventHistory, historyCell, hA, hB, Bool.false_eq_true, ↓reduceIte]
    exact ih

/-- Dividing a flat bit index by the A word width recovers its word. -/
theorem word_div (c : Config) (h : c.Legal) (A B : Nat) (hB : B < totalWidth c) :
    (A * totalWidth c + B) / totalWidth c = A := by
  have hW : 0 < totalWidth c := h.2.2.2.2.2.2.1
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hB, Nat.zero_add]

/-- The B lane map of both data orders: a wider B word holds exactly the A
words `y*ratio .. y*ratio+ratio-1`, a narrower B word lies inside A word
`y / L`, and word order is the contiguous map. -/
theorem b_data_order_lane_map (c : Config) (h : c.Legal) (y j : Nat) (hj : j < bTotalWidth c) :
    (0 ≤ c.ratioBits → y * ratioUp c ≤ bLane c y j / totalWidth c ∧
        bLane c y j / totalWidth c < y * ratioUp c + ratioUp c) ∧
    (c.ratioBits < 0 → bLane c y j / totalWidth c = y / laneCount c) ∧
    (wordLike c = true → bLane c y j = y * bTotalWidth c + j) := by
  have hW : 0 < totalWidth c := h.2.2.2.2.2.2.1
  refine ⟨?_, ?_, fun hwl => by simp [bLane, hwl]⟩
  · intro hr
    obtain ⟨hk, hq, hj'⟩ := bLane_spec c h j hj
    rw [← hj', bLane_nonneg c h hr y _ _ hk hq]
    have hw := (aChunkWidth_pos c h _ hk).1
    have hlt := (aLane_aWordBit c h _ _ hk (Nat.mod_lt (bLaneOf c j).2 hw)).1
    rw [word_div c h _ _ hlt]
    have hrel := ((tile_width_relation c h _ hk).1 hr).1
    have hs : (bLaneOf c j).2 / aChunkWidth c (bLaneOf c j).1 < ratioUp c := by
      rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm, ← hrel]
      exact hq
    generalize (bLaneOf c j).2 / aChunkWidth c (bLaneOf c j).1 = s at hs ⊢
    omega
  · intro hr
    obtain ⟨hk, hq, hj'⟩ := bLane_spec c h j hj
    rw [← hj', bLane_neg c h hr y _ _ hk hq]
    have hrel := ((tile_width_relation c h _ hk).2 hr).1
    have hL := laneCount_pos c
    have hp : y % laneCount c * bChunkWidth c (bLaneOf c j).1 + (bLaneOf c j).2 <
        aChunkWidth c (bLaneOf c j).1 := by
      rw [hrel]
      have := Nat.mod_lt y hL
      have h2 : (y % laneCount c + 1) * bChunkWidth c (bLaneOf c j).1 ≤
          laneCount c * bChunkWidth c (bLaneOf c j).1 := Nat.mul_le_mul_right _ this
      rw [Nat.add_mul, Nat.one_mul] at h2
      rw [Nat.mul_comm (bChunkWidth c _)]
      omega
    have hlt := (aLane_aWordBit c h _ _ hk hp).1
    rw [word_div c h _ _ hlt]


/-! ## Regression contracts of the PR-05 repairs -/

/-- The read multiplexer of port A selects the bank of the address registered
`bram_latency` clocks earlier. -/
theorem readSelectA_logical {M : Type} (c : Config) (h : c.Legal) (input : Nat → PublicInput M)
    (t : Nat) (ht : c.ramLatency ≤ t)
    (ha : (logicalEvent c input (t - c.ramLatency)).addrA < c.depth) :
    readSelectA c input t = (logicalEvent c input (t - c.ramLatency)).addrA / maxA c := by
  have hnt : ¬ t < c.ramLatency := by omega
  obtain ⟨_, _, hsA, _, _, _⟩ := pins_logical c h input (t - c.ramLatency)
  simp only [readSelectA, clockDelay, hnt, ↓reduceIte]
  rw [hsA, (address_splitA c h _ ha).1]

/-- The read multiplexer of port B selects the bank of the address registered
`bram_latency` clocks earlier. -/
theorem readSelectB_logical {M : Type} (c : Config) (h : c.Legal) (input : Nat → PublicInput M)
    (t : Nat) (ht : c.ramLatency ≤ t)
    (hy : (logicalEvent c input (t - c.ramLatency)).addrB < depthB c) :
    readSelectB c input t = (logicalEvent c input (t - c.ramLatency)).addrB / bankRowsB c := by
  have hnt : ¬ t < c.ramLatency := by omega
  obtain ⟨_, _, _, hsB, _, _⟩ := pins_logical c h input (t - c.ramLatency)
  simp only [readSelectB, clockDelay, hnt, ↓reduceIte]
  rw [hsB, (address_splitB c h _ hy).1]

theorem logicalReadA_word {M : Type} (c : Config) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) (ht : c.ramLatency ≤ t)
    (ha : (logicalEvent c input (t - c.ramLatency)).addrA < c.depth) :
    logicalReadA c rows input t =
      .word ((List.range (totalWidth c)).reverse.map (fun i =>
        if collision c (logicalEvent c input (t - c.ramLatency)) then none
        else memoryAt c rows input (t - c.ramLatency)
          ((logicalEvent c input (t - c.ramLatency)).addrA * totalWidth c + i))) := by
  have hnt : ¬ t < c.ramLatency := by omega
  simp only [logicalReadA, hnt, ha, ↓reduceIte]

theorem logicalReadB_word {M : Type} (c : Config) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) (ht : c.ramLatency ≤ t)
    (hy : (logicalEvent c input (t - c.ramLatency)).addrB < depthB c) :
    logicalReadB c rows input t =
      .word ((List.range (bTotalWidth c)).reverse.map (fun j =>
        if collision c (logicalEvent c input (t - c.ramLatency)) then none
        else memoryAt c rows input (t - c.ramLatency)
          (bLane c (logicalEvent c input (t - c.ramLatency)).addrB j))) := by
  have hnt : ¬ t < c.ramLatency := by omega
  simp only [logicalReadB, hnt, hy, ↓reduceIte]

/-- CASPER-013: two consecutive in-range reads on one port each return the
logical word of their own registered address, and the read multiplexer
selects the bank of each address on exactly the clock its word arrives. This
covers reads in one bank and bank transitions in both directions, on both
ports, for every address-register setting: the selector is delayed by the
port's own address latency and then by `bram_latency`. -/
theorem bank_transition_reads_correct {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) (ht : c.ramLatency ≤ t) :
    ((logicalEvent c input (t - c.ramLatency)).addrA < c.depth →
      (logicalEvent c input (t + 1 - c.ramLatency)).addrA < c.depth →
      readSelectA c input t = (logicalEvent c input (t - c.ramLatency)).addrA / maxA c ∧
      readSelectA c input (t + 1) =
        (logicalEvent c input (t + 1 - c.ramLatency)).addrA / maxA c ∧
      ∃ w w', (execute c miscZero (sourceInitialMemory c rows) input t).a = some w ∧
        logicalReadA c rows input t = .word w ∧
        (execute c miscZero (sourceInitialMemory c rows) input (t + 1)).a = some w' ∧
        logicalReadA c rows input (t + 1) = .word w') ∧
    ((logicalEvent c input (t - c.ramLatency)).addrB < depthB c →
      (logicalEvent c input (t + 1 - c.ramLatency)).addrB < depthB c →
      readSelectB c input t = (logicalEvent c input (t - c.ramLatency)).addrB / bankRowsB c ∧
      readSelectB c input (t + 1) =
        (logicalEvent c input (t + 1 - c.ramLatency)).addrB / bankRowsB c ∧
      ∃ w w', (execute c miscZero (sourceInitialMemory c rows) input t).b = some w ∧
        logicalReadB c rows input t = .word w ∧
        (execute c miscZero (sourceInitialMemory c rows) input (t + 1)).b = some w' ∧
        logicalReadB c rows input (t + 1) = .word w') := by
  have ht' : c.ramLatency ≤ t + 1 := by omega
  exact ⟨fun ha ha' => ⟨readSelectA_logical c h input t ht ha,
      readSelectA_logical c h input (t + 1) ht' ha', _, _,
      readA_word c h miscZero rows input t ht ha, logicalReadA_word c rows input t ht ha,
      readA_word c h miscZero rows input (t + 1) ht' ha',
      logicalReadA_word c rows input (t + 1) ht' ha'⟩,
    fun hy hy' => ⟨readSelectB_logical c h input t ht hy,
      readSelectB_logical c h input (t + 1) ht' hy', _, _,
      readB_word c h miscZero rows input t ht hy, logicalReadB_word c rows input t ht hy,
      readB_word c h miscZero rows input (t + 1) ht' hy',
      logicalReadB_word c rows input (t + 1) ht' hy'⟩⟩

/-- CASPER-039: every bank, including a padded final bank, holds in-range
addresses of both ports. A read of such an address is served by that bank
(the read multiplexer selects it), returns the logical word, and on an
asynchronous port raises `dvalid` exactly when the registered EN was high. -/
theorem every_bank_readable_both_ports {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (bank : Nat) (hb : bank < bankCount c) :
    (∃ x, x < c.depth ∧ x / maxA c = bank ∧
      ∀ t, c.ramLatency ≤ t → (logicalEvent c input (t - c.ramLatency)).addrA = x →
        readSelectA c input t = bank ∧
        (∃ w, (execute c miscZero (sourceInitialMemory c rows) input t).a = some w ∧
          logicalReadA c rows input t = .word w) ∧
        (c.asyncA = true →
          ((execute c miscZero (sourceInitialMemory c rows) input t).dvalidA = some true ↔
            clockDelay false (aEnableDelay c) (fun u => (input u).ena) (t - c.ramLatency) =
              true))) ∧
    (∃ y, y < depthB c ∧ y / bankRowsB c = bank ∧
      ∀ t, c.ramLatency ≤ t → (logicalEvent c input (t - c.ramLatency)).addrB = y →
        readSelectB c input t = bank ∧
        (∃ w, (execute c miscZero (sourceInitialMemory c rows) input t).b = some w ∧
          logicalReadB c rows input t = .word w) ∧
        (c.asyncB = true →
          ((execute c miscZero (sourceInitialMemory c rows) input t).dvalidB = some true ↔
            clockDelay false (bEnableDelay c) (fun u => (input u).enb) (t - c.ramLatency) =
              true))) := by
  have hm := maxA_pos c h
  have hL := laneCount_pos c
  have hbr := bankRowsB_pos c h
  obtain ⟨_, hlast, _⟩ := bank_count_is_ceil c h
  have hx : bank * maxA c < c.depth := by
    have : maxA c * bank ≤ maxA c * (bankCount c - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm]
    omega
  have hy : bank * bankRowsB c < depthB c := by
    have hdvd : ratioUp c ∣ c.depth * laneCount c :=
      Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h.2.2.2.2.2.1) (Nat.dvd_mul_right _ _)
    have hdB : depthB c * ratioUp c = c.depth * laneCount c := Nat.div_mul_cancel hdvd
    apply Nat.lt_of_mul_lt_mul_right (a := ratioUp c)
    rw [hdB, Nat.mul_assoc, bankRowsB_mul c h, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hx hL
  refine ⟨⟨bank * maxA c, hx, Nat.mul_div_cancel _ hm, fun t ht hA => ?_⟩,
    ⟨bank * bankRowsB c, hy, Nat.mul_div_cancel _ hbr, fun t ht hY => ?_⟩⟩
  · have ha : (logicalEvent c input (t - c.ramLatency)).addrA < c.depth := by
      rw [hA]
      exact hx
    have htok : (logicalEvent c input (t - c.ramLatency)).tokenA =
        clockDelay false (aEnableDelay c) (fun u => (input u).ena) (t - c.ramLatency) := by
      simp only [logicalEvent] at ha ⊢
      simp [ha]
    refine ⟨by rw [readSelectA_logical c h input t ht ha, hA, Nat.mul_div_cancel _ hm],
      ⟨_, readA_word c h miscZero rows input t ht ha, logicalReadA_word c rows input t ht ha⟩,
      fun hasync => ?_⟩
    rw [(port_valid_iff_read_token c h miscZero _ input t).1, htok]
    simp [hasync, ht]
  · have hy' : (logicalEvent c input (t - c.ramLatency)).addrB < depthB c := by
      rw [hY]
      exact hy
    have htok : (logicalEvent c input (t - c.ramLatency)).tokenB =
        clockDelay false (bEnableDelay c) (fun u => (input u).enb) (t - c.ramLatency) := by
      simp only [logicalEvent] at hy' ⊢
      simp [hy']
    refine ⟨by rw [readSelectB_logical c h input t ht hy', hY, Nat.mul_div_cancel _ hbr],
      ⟨_, readB_word c h miscZero rows input t ht hy', logicalReadB_word c rows input t ht hy'⟩,
      fun hasync => ?_⟩
    rw [(port_valid_iff_read_token c h miscZero _ input t).2, htok]
    simp [hasync, ht]

/-- CASPER-039: an asynchronous port drives its data and `dvalid` outputs at
every clock from `bram_latency` on, for every bank count. At a56efef5 the
enable ROM never enabled any RAM once there were four banks, so that whole
class had no output. Four banks with both ports asynchronous now resolve. -/
theorem multibank_async_output_present {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (t : Nat) (ht : c.ramLatency ≤ t) :
    (c.asyncA = true →
      (execute c miscZero initial input t).a.isSome = true ∧
      (execute c miscZero initial input t).dvalidA.isSome = true) ∧
    (c.asyncB = true →
      (execute c miscZero initial input t).b.isSome = true ∧
      (execute c miscZero initial input t).dvalidB.isSome = true) ∧
    classify { rawInitializerDefaults with depth := 524288, asyncA := true, asyncB := true } =
      .resolved { initializerDefaults with depth := 524288, asyncA := true, asyncB := true } ∧
    bankCount { initializerDefaults with depth := 524288, asyncA := true, asyncB := true } = 4 := by
  have ho := public_output_timing c h miscZero initial input t
  have hp := public_port_presence c miscZero initial input t
  have hd : decide (c.ramLatency ≤ t) = true := decide_eq_true ht
  exact ⟨fun ha => ⟨by rw [ho.1, hd], by rw [hp.1, ha]⟩,
    fun hb => ⟨by rw [ho.2, hd], by rw [hp.2.1, hb]⟩, by decide, by decide⟩

/-- CASPER-188: a depth-one memory has no A row-address bits (nor B
row-address bits when the widths are equal). A port with no row-address bits
drives the constant zero (`addr_zero_<port>`) into the address pin of every
bank and tile at every clock, whatever its address input does. -/
theorem depth_one_address_tied_zero {M : Type} (c : Config) (input : Nat → PublicInput M) :
    (c.depth = 1 → aRowBits c = 0 ∧ (c.ratioBits = 0 → bRowBits c = 0)) ∧
    (aRowBits c = 0 → ∀ bank chunk t, (ramPins c input bank chunk t).a.address = 0) ∧
    (bRowBits c = 0 → ∀ bank chunk t, (ramPins c input bank chunk t).b.address = 0) := by
  refine ⟨fun hd => ?_, fun ha bank chunk t => ?_, fun hb bank chunk t => ?_⟩
  · have hr1 : rowsPerBank c ≤ 1 := by
      unfold rowsPerBank
      rw [hd]
      exact Nat.min_le_left _ _
    refine ⟨by simp [aRowBits, ceilLog2, hr1], fun hr => ?_⟩
    have hl : laneCount c = 1 := by simp [laneCount, hr]
    have hu : ratioUp c = 1 := by simp [ratioUp, hr]
    simp [bRowBits, bRowsPerBank, hl, hu, ceilLog2, hr1]
  · rw [(ramPins_address c input bank chunk t).1]
    simp only [rowAddressA, clockDelay, ha, Nat.pow_zero, Nat.mod_one]
    split <;> rfl
  · rw [(ramPins_address c input bank chunk t).2]
    simp only [rowAddressB, clockDelay, hb, Nat.pow_zero, Nat.mod_one]
    split <;> rfl


/-! ## Public identity, bank and bit origin -/

theorem collected_iff (c : Config) (b : Nat) (f : Nat → Option ReadResponse) (ws : List Nat) :
    (collectOrigin c b f).isSome = true ↔ b < bankCount c ∧
      (busCreate ws ((List.range (chunkCount c)).map f)).isSome = true := by
  rw [busCreate_isSome]
  simp only [collectOrigin]
  split <;> simp_all

theorem response_origin_timing {M : Type} (c : Config) (h : c.Legal) (initial : InitialMemory)
    (input : Nat → PublicInput M) (t : Nat) :
    ((responseOriginA c initial input t).isSome = true ↔
      readSelectA c input t < bankCount c ∧ c.ramLatency ≤ t) ∧
    ((responseOriginB c initial input t).isSome = true ↔
      readSelectB c input t < bankCount c ∧ c.ramLatency ≤ t) := by
  have hs := bankBus_isSome c (chunk_facts c h).2.2.2 initial input
  constructor
  · rw [responseOriginA, collected_iff _ _ _ (chunkWidths c)]
    exact and_congr_right fun _ => by rw [← bankBusA, (hs _ t).1, decide_eq_true_eq]
  · rw [responseOriginB, collected_iff _ _ _ (bChunkWidths c)]
    exact and_congr_right fun _ => by rw [← bankBusB, (hs _ t).2, decide_eq_true_eq]

/-- Project each lane from the actual ordered RAM responses. The returned
cell retains the write or initialization origin even when the value is unknown. -/
theorem collected_word (c : Config) (b : Nat) (f : Nat → Option ReadResponse)
    (o : ResponseOrigin) (ho : collectOrigin c b f = some o) (ws : List Nat)
    (width : Nat) (lane : Nat → Nat × Nat) (unpack : (Nat → Option Bool) → Nat → Option Bool)
    (hu : ∀ bus i, i < width →
      unpack bus i = bus ((ws.drop ((lane i).1 + 1)).sum + (lane i).2))
    (hl : ws.length = chunkCount c)
    (hb : ∀ i < width, (lane i).1 < chunkCount c ∧ (lane i).2 < ws.getD (lane i).1 0) :
    (busCreate ws ((List.range (chunkCount c)).map f)).map
      (fun bus => msbWord width (unpack bus)) = some (o.word width lane) := by
  have hs := ((collected_iff c b f ws).mp (by simp [ho])).2
  rw [busCreate_isSome] at hs
  have he := (combineResponses_preserves_chunk_order c b f o ho).2.2.2
  simp only [busCreate, hs, ↓reduceIte, Option.map_some, Option.some.injEq,
    ResponseOrigin.word, msbWord]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_reverse, List.mem_range] at hi
  obtain ⟨hk, hq⟩ := hb i hi
  rw [hu _ i hi, locate_offset _ _ _ (by rw [hl]; exact hk) hq, getD_range_map]
  simp only [hk, ↓reduceIte, ResponseOrigin.cell, he _ hk, Option.bind_assoc]

theorem selected_bus_exact (c : Config) (sel : Nat) (banks : Nat → Option (Nat → Option Bool))
    (h1 : sel < 2 ^ bankBits c) (h2 : sel < bankCount c) : portBus c sel banks = banks sel := by
  apply portBus_bank c sel banks h1 h2
  intro hm
  simp [multibank] at hm
  omega

/-- Selected bank, tile count, exact event and public bit order on port A. -/
theorem public_outputA_shape {M : Type} (c : Config) (h : c.Legal) (zero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (t : Nat) (o : ResponseOrigin)
    (ho : responseOriginA c initial input t = some o) :
    (execute c zero initial input t).a = some (o.word (totalWidth c) (aLaneOf c)) ∧
    (o.word (totalWidth c) (aLaneOf c)).length = totalWidth c ∧
    o.bank = readSelectA c input t ∧ o.identities.length = chunkCount c ∧
    ∀ k < chunkCount c,
      o.tiles[k]? = bankOutputA c initial input o.bank k t ∧
      o.identities[k]? = some (identityOf (t - c.ramLatency)
        (ramPins c input o.bank k (t - c.ramLatency)).a) := by
  have ht := ((response_origin_timing c h initial input t).1.mp (by simp [ho])).2
  have hn : ¬ t < c.ramLatency := by omega
  obtain ⟨he, hb, _, hk⟩ := combineResponses_preserves_chunk_order c _ _ _ ho
  obtain ⟨hl, hid⟩ := combineResponses_shape c _ _ _ ho
  refine ⟨?_, msbWord_length _ _, he, hl, ?_⟩
  · simp only [execute]
    rw [selected_bus_exact c _ _ (readSelect_lt c input t).1 hb]
    exact collected_word c _ _ o ho (chunkWidths c) _ _ (unpackA c)
      (unpackA_tile c h) ((chunk_facts c h).2.1) (fun i hi => ⟨(aLane_spec c h i hi).1, (aLane_spec c h i hi).2.1⟩)
  · intro k hkc
    rw [he]
    refine ⟨hk k hkc, ?_⟩
    rw [hid k hkc, (bank_output_timing c _ _ _ _ _).1, ite_eq_right hn]
    rfl

/-- An in-range read has a real RAM event even on a synchronous port or
during an EN bubble. Its logical address decomposes into bank and row. -/
theorem read_originA {M : Type} (c : Config) (h : c.Legal) (zero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (t : Nat) (ht : c.ramLatency ≤ t)
    (ha : (logicalEvent c input (t - c.ramLatency)).addrA < c.depth) :
    let u := t - c.ramLatency
    let x := (logicalEvent c input u).addrA
    ∃ o, responseOriginA c initial input t = some o ∧
      (execute c zero initial input t).a = some (o.word (totalWidth c) (aLaneOf c)) ∧
      o.bank = x / maxA c ∧ o.identities.length = chunkCount c ∧
      ∀ k < chunkCount c, o.identities[k]? =
        some ⟨u, x % maxA c, portCycle (aAddressDelay c) u, portCycle (aDataDelay c) u,
          portCycle (aWriteDelay c) u, none⟩ := by
  obtain ⟨_, hr, hb⟩ := address_splitA c h _ ha
  have hs := readSelectA_logical c h input t ht ha
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ((response_origin_timing c h initial input t).1.mpr
    ⟨by rw [hs]; exact hb, ht⟩)
  obtain ⟨hw, _, he, hl, hid⟩ := public_outputA_shape c h zero initial input t o ho
  refine ⟨o, ho, hw, he.trans hs, hl, ?_⟩
  intro k hk
  rw [(hid k hk).2]
  simp only [identityOf, ramPins, (pins_logical c h input (t - c.ramLatency)).2.2.2.2.1, hr]

/-- Selected bank, tile count, exact event and public bit order on port B. -/
theorem public_outputB_shape {M : Type} (c : Config) (h : c.Legal) (zero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (t : Nat) (o : ResponseOrigin)
    (ho : responseOriginB c initial input t = some o) :
    (execute c zero initial input t).b = some (o.word (bTotalWidth c) (bLaneOf c)) ∧
    (o.word (bTotalWidth c) (bLaneOf c)).length = bTotalWidth c ∧
    o.bank = readSelectB c input t ∧ o.identities.length = chunkCount c ∧
    ∀ k < chunkCount c,
      o.tiles[k]? = bankOutputB c initial input o.bank k t ∧
      o.identities[k]? = some (identityOf (t - c.ramLatency)
        (ramPins c input o.bank k (t - c.ramLatency)).b) := by
  have ht := ((response_origin_timing c h initial input t).2.mp (by simp [ho])).2
  have hn : ¬ t < c.ramLatency := by omega
  obtain ⟨he, hb, _, hk⟩ := combineResponses_preserves_chunk_order c _ _ _ ho
  obtain ⟨hl, hid⟩ := combineResponses_shape c _ _ _ ho
  refine ⟨?_, msbWord_length _ _, he, hl, ?_⟩
  · simp only [execute]
    rw [selected_bus_exact c _ _ (readSelect_lt c input t).2 hb]
    exact collected_word c _ _ o ho (bChunkWidths c) _ _ (unpackB c)
      (unpackB_tile c h) (bChunk_length c h) (fun i hi => ⟨(bLane_spec c h i hi).1, (bLane_spec c h i hi).2.1⟩)
  · intro k hkc
    rw [he]
    refine ⟨hk k hkc, ?_⟩
    rw [hid k hkc, (bank_output_timing c _ _ _ _ _).2, ite_eq_right hn]
    rfl

/-- An in-range read has a real RAM event even on a synchronous port or
during an EN bubble. Its logical address decomposes into bank and row. -/
theorem read_originB {M : Type} (c : Config) (h : c.Legal) (zero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (t : Nat) (ht : c.ramLatency ≤ t)
    (ha : (logicalEvent c input (t - c.ramLatency)).addrB < depthB c) :
    let u := t - c.ramLatency
    let x := (logicalEvent c input u).addrB
    ∃ o, responseOriginB c initial input t = some o ∧
      (execute c zero initial input t).b = some (o.word (bTotalWidth c) (bLaneOf c)) ∧
      o.bank = x / bankRowsB c ∧ o.identities.length = chunkCount c ∧
      ∀ k < chunkCount c, o.identities[k]? =
        some ⟨u, x % bankRowsB c, portCycle (bAddressDelay c) u, portCycle (bDataDelay c) u,
          if c.memory = .block then portCycle (bWriteDelay c) u else none, none⟩ := by
  obtain ⟨_, hr, hb⟩ := address_splitB c h _ ha
  have hs := readSelectB_logical c h input t ht ha
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ((response_origin_timing c h initial input t).2.mpr
    ⟨by rw [hs]; exact hb, ht⟩)
  obtain ⟨hw, _, he, hl, hid⟩ := public_outputB_shape c h zero initial input t o ho
  refine ⟨o, ho, hw, he.trans hs, hl, ?_⟩
  intro k hk
  rw [(hid k hk).2]
  simp only [identityOf, ramPins, (pins_logical c h input (t - c.ramLatency)).2.2.2.2.2, hr]

/-- Projection for a wrapper consuming either port. In particular a high
valid signal can never accompany a padding constant with a fabricated tag. -/
theorem valid_implies_identity {M : Type} (c : Config) (h : c.Legal) (zero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (t : Nat) :
    let u := t - c.ramLatency
    ((execute c zero initial input t).dvalidA = some true →
      ∃ o, responseOriginA c initial input t = some o ∧
        (execute c zero initial input t).a = some (o.word (totalWidth c) (aLaneOf c)) ∧
        o.bank = (logicalEvent c input u).addrA / maxA c ∧
        o.identities.length = chunkCount c ∧
        ∀ k < chunkCount c, (o.identities[k]?).map ReadIdentity.clock = some u) ∧
    ((execute c zero initial input t).dvalidB = some true →
      ∃ o, responseOriginB c initial input t = some o ∧
        (execute c zero initial input t).b = some (o.word (bTotalWidth c) (bLaneOf c)) ∧
        o.bank = (logicalEvent c input u).addrB / bankRowsB c ∧
        o.identities.length = chunkCount c ∧
        ∀ k < chunkCount c, (o.identities[k]?).map ReadIdentity.clock = some u) := by
  have hv := port_valid_iff_read_token c h zero initial input t
  constructor
  · intro ha
    obtain ⟨_, ht, hr⟩ := hv.1.mp ha
    simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨o, ho, hw, hb, hl, hid⟩ := read_originA c h zero initial input t ht hr.2
    exact ⟨o, ho, hw, hb, hl, fun k hk => by rw [hid k hk]; rfl⟩
  · intro ha
    obtain ⟨_, ht, hr⟩ := hv.2.mp ha
    simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨o, ho, hw, hb, hl, hid⟩ := read_originB c h zero initial input t ht hr.2
    exact ⟨o, ho, hw, hb, hl, fun k hk => by rw [hid k hk]; rfl⟩

theorem b_chunk_fits_memory (c : Config) (h : c.Legal) (chunk : Nat) :
    bChunkWidth c chunk ≤ bankDepth c * aChunkWidth c chunk := by
  have hd : baseBankDepth c ≤ bankDepth c := by
    unfold bankDepth
    split
    · exact le_two_pow_ceilLog2 _
    · exact Nat.le_refl _
  have hr : ratioUp c ≤ minDepth c := by
    unfold minDepth
    cases hm : c.memory with
    | distributed => simp [ratioUp, h.2.2.2.2.1 hm]
    | block => simp; omega
  have hm : ratioUp c ≤ bankDepth c := Nat.le_trans hr (Nat.le_trans (Nat.le_max_right _ _) hd)
  rw [bChunkWidth_scaled, scaleB, Nat.mul_comm (aChunkWidth c chunk)]
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_right _ hm)

/-- Concrete MSB-first [4,36] tiles. Expected flat addresses are literal
values at the lane and tile boundaries of both asymmetric ratios. -/
theorem unequal_tile_known_answers :
    let small := { initializerDefaults with
      depth := 16, widths := [40], binaryPoints := [0],
      ratioBits := -1, bDataOrder := .tile }
    let wide := { small with ratioBits := 1 }
    chunkWidths small = [4, 36] ∧ bChunkWidths small = [2, 18] ∧ bChunkWidths wide = [8, 72] ∧
    [0, 17, 18, 19].map (bLane small 0) = [0, 17, 36, 37] ∧
    [0, 17, 18, 19].map (bLane small 1) = [18, 35, 38, 39] ∧
    [0, 35, 36, 71, 72, 75, 76, 79].map (bLane wide 0) = [0, 35, 40, 75, 36, 39, 76, 79] ∧
    [0, 35, 36, 71, 72, 75, 76, 79].map (bLane wide 1) = [80, 115, 120, 155, 116, 119, 156, 159] := by
  decide

/-- Structural and observational guarantees for the very same fresh resolution. -/
theorem resolved_graph_and_refinement {M : Type} (raw : RawConfig) (c : Config)
    (resolved : classify raw = .resolved c) (zero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) :
    (∀ n ∈ generatedNodes c, ∀ i < inputCount n.primitive,
      ∃ d, (nodeDrivers c n.id)[i]? = some d ∧ Available c d ∧ SoleDriver c n.id (i+1) d) ∧
    (∀ w ∈ generatedWires c, Available c (w.source, w.sourcePort) ∧
      ∃ prim, (⟨w.target, prim⟩ : SourceNode) ∈ generatedNodes c ∧
        0 < w.targetPort ∧ w.targetPort ≤ inputCount prim) ∧
    SoleDriver c (.output "A") 1 (if permuteA c then .transpose "unpack_a" else selectedData c .a, 1) ∧
    SoleDriver c (.output "B") 1 (if permuteB c then .transpose "unpack_b" else selectedData c .b, 1) ∧
    observe c input t (execute c zero (sourceInitialMemory c rows) input t) =
      logicalOutput c zero rows input t := by
  have h := classify_resolved_legal _ _ resolved
  exact ⟨generated_single_driver c h, generated_endpoints c h, (public_data_drivers c).1,
    (public_data_drivers c).2, refines_logical_dual_ram c h zero rows input t⟩

/-- Each reduction consumes up to four more selector bits. Exactly one
group remains at the root, even for a non-power-of-two bank count. -/
theorem mux_root_unique (c : Config) (h : c.Legal) :
    stageSize c (ceilDiv (bankBits c) 4) = 1 := by
  have bound (s : Nat) : stageSize c s ≤ 2 ^ (bankBits c - 4*s) := by
    induction s with
    | zero => rw [Nat.mul_zero, Nat.sub_zero]; exact le_two_pow_ceilLog2 (bankCount c)
    | succ s ih =>
      have hp : 0 < muxRadix c s := Nat.two_pow_pos _
      have he : 2 ^ (bankBits c - 4*s) =
          2 ^ (bankBits c - 4*(s+1)) * muxRadix c s := by
        unfold muxRadix
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [he] at ih
      rw [stage_next, ceilDiv, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
      omega
  have hx := bound (ceilDiv (bankBits c) 4)
  have h0 : bankBits c - 4 * ceilDiv (bankBits c) 4 = 0 := by unfold ceilDiv; omega
  rw [h0, Nat.pow_zero] at hx
  exact Nat.le_antisymm hx (stage_pos c h _)

end Casper.BusDualPortRam
