import CasperLean.Blocks.BusSinglePortRamFamilyConfig
import CasperLean.Blocks.BusSinglePortRamFamilyProgress
import CasperLean.Blocks.BusDualPortRamLogicalSpec

/-!
# Source-composed bus_single_port_ram execution (drawing version 6)

`execute` composes the `xzackli/mlib_devel@399af2db` circuit.

A shallow array (`depth ≤ max_depth`) draws the `unsigned_addr`/`row_bus`
address source (`addr_zero` for one row) replicated by `rep_addr` with
`addr_latency`; the `ddin`, `rep_we` and (asynchronous) `rep_en` input
registers; the `legal_addr` range flag (`invalid_addr_d`, registered by
`addr_latency` and zero initialized, so the initial row-zero RAM address is
legal); the `read_en`/`write_en` qualification; free-running (`'en','off'`)
read-before-write RAMs; `den`, the accepted read token delayed by
`bram_latency`; and the misc tag delayed by `addr_latency`, then by
`bram_latency`.

A deep array (`depth > max_depth`) is `draw_banked_single`: the private
`bus_dual_port_ram` core of `toDual`, whose port A is the single port and
whose port B is idle (`idle_addr_b` zero, `idle_we_b` zero). Its `A`,
`dvalida` and `misco` outputs are the single-port outputs.

This is a hand-written interpreter of the reviewed source. It does not
consume `generatedNodes`/`generatedWires`. The memory specification that
shares none of the circuit definitions is `BusSinglePortRamFamilyLogicalSpec`.

Public inputs are unsigned values; `address` is the value of the `addr` port.
The full address is compared before slicing. Each shallow RAM takes the
row_bits MSB window of its replica group, including windows that cross
copy boundaries. Public data outputs are MSB-first bit lists;
`none` for the whole word is an unfilled read pipeline.
-/

namespace Casper.BusSinglePortRamFamily

/-! ## Delay lines -/

def clockDelay {A : Type} (zero : A) (delay : Nat) (input : Nat → A) (t : Nat) : A :=
  if t < delay then zero else input (t - delay)

def portCycle (delay t : Nat) : Option Nat :=
  if t < delay then none else some (t - delay)

theorem clockDelay_zero {A : Type} (zero : A) (input : Nat → A) (t : Nat) :
    clockDelay zero 0 input t = input t := by simp [clockDelay]

theorem clockDelay_comp {A : Type} (zero : A) (a b : Nat) (input : Nat → A) (t : Nat) :
    clockDelay zero b (clockDelay zero a input) t = clockDelay zero (a + b) input t := by
  by_cases hb : t < b
  · have hab : t < a + b := by omega
    simp [clockDelay, hb, hab]
  · by_cases ha : t - b < a
    · have hab : t < a + b := by omega
      simp [clockDelay, hb, ha, hab]
    · have hab : ¬ t < a + b := by omega
      have hs : t - b - a = t - (a + b) := by omega
      simp [clockDelay, hb, ha, hab, hs]

theorem clockDelay_at_source {A : Type} (zero : A) (delay : Nat)
    (input : Nat → A) (source : Nat) :
    clockDelay zero delay input (source + delay) = input source ∧
      portCycle delay (source + delay) = some source := by
  have h : ¬ source + delay < delay := by omega
  simp [clockDelay, portCycle, h]

/-- The private dual-port core uses the same zero-initialized delay line. -/
theorem dual_clockDelay {A : Type} (zero : A) (delay : Nat) (input : Nat → A) (t : Nat) :
    BusDualPortRam.clockDelay zero delay input t = clockDelay zero delay input t := rfl

/-! ## Public ports -/

/-- One clock of the public inputs: the unsigned values of `addr` and `din`,
`we`, `en` (read only when `async` is on) and the `misci` tag (read only when
`misc` is on). -/
structure PublicInput (Metadata : Type) where
  address : Nat
  data : Nat
  write : Bool
  enable : Bool
  misc : Metadata

/-- `dout` as an MSB-first bit list (`none`: unfilled read pipeline), the
optional `dvalid`, and the optional `misco`. -/
structure PublicOutput (Metadata : Type) where
  data : Option (List (Option Bool))
  dvalid : Option Bool
  misc : Option Metadata

/-! ## Registered controls -/

section Pins

variable {M : Type} (c : Config) (input : Nat → PublicInput M)

/-- `rep_addr`: the address registered by `addr_latency`. -/
def regAddr (t : Nat) : Nat := clockDelay 0 (addrDelay c) (fun k => (input k).address) t
/-- `ddin`: the data registered when `din_register` is on. -/
def regDin (t : Nat) : Nat := clockDelay 0 (dinDelay c) (fun k => (input k).data) t
/-- `rep_we`: WE registered when `we_register` is on. -/
def regWe (t : Nat) : Bool := clockDelay false (weDelay c) (fun k => (input k).write) t
/-- `rep_en`: EN registered when `en_register` is on. -/
def regEn (t : Nat) : Bool := clockDelay false (enDelay c) (fun k => (input k).enable) t

/-- `legal_addr`: the inverted, zero-initialized `invalid_addr_d` register
(`addr_latency`) of `unsigned_addr > last_addr`. -/
def legal (t : Nat) : Bool :=
  !(clockDelay false (addrDelay c)
    (fun k => BusDualPortRam.relational .greater (input k).address (c.depth - 1)) t)

/-- Full-precision unsigned OR with row_bits zeros preserves the input bits
and widens short wires. The one-row drawing uses only addr_zero. -/
def rowBusWidth : Nat := if 1 < c.depth then max c.addrWidth (rowBits c) else rowBits c

def rowBus (a : Nat) : Nat := if 1 < c.depth then a % 2 ^ c.addrWidth else 0

/-- Zero-based MSB window in the concatenated copies of row_bus. Its start
is g * row_bits bits from the MSB. Since row_bits ≤ width, only the copy
containing the start and (possibly) the next copy can contribute. -/
def replicaSlice (a g : Nat) : Nat :=
  let w := rowBusWidth c
  let offset := g * rowBits c % w
  let pair := 2 ^ w * rowBus c a + rowBus c a
  pair / 2 ^ (2*w - offset - rowBits c) % 2 ^ rowBits c

def replicatedRows (a : Nat) : List Nat :=
  (List.range (replicaCount c)).map (replicaSlice c a)

/-- The shallow word check has one comparator per group. Deep arrays
delegate their own address decode to the dual core. -/
def slicesLegal (a : Nat) : Bool :=
  if !isBanked c && hasWordCheck c then
    (replicatedRows c a).all (fun x => decide (x < c.depth))
  else true

def wordInRange (t : Nat) : Bool := legal c input t && slicesLegal c (regAddr c input t)

def accepted (t : Nat) : Bool := wordInRange c input t && (!c.asyncMode || regEn c input t)

/-- `write_en`: the registered WE AND `accepted`. -/
def writeStrobe (t : Nat) : Bool := regWe c input t && accepted c input t

/-- The read token: the registered EN AND the range flag. -/
def readToken (t : Nat) : Bool := regEn c input t && wordInRange c input t

end Pins

/-- Common row when the replicated wire has exactly row_bits bits. -/
def ramAddress (c : Config) (a : Nat) : Nat := if 1 < c.depth then a % 2 ^ rowBits c else 0

theorem ramAddress_of_lt (c : Config) (a : Nat) (ha : a < c.depth) : ramAddress c a = a := by
  unfold ramAddress
  split
  · exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha (depth_le_two_pow_rowBits c))
  · omega

theorem legal_eq {M : Type} (c : Config) (h : 1 ≤ c.depth) (input : Nat → PublicInput M)
    (t : Nat) : legal c input t = decide (regAddr c input t < c.depth) := by
  simp only [legal, regAddr, clockDelay, BusDualPortRam.relational]
  split
  · simp only [Bool.not_false]
    exact (decide_eq_true (by omega)).symm
  · rw [← decide_not]
    apply decide_eq_decide.mpr
    constructor <;> intro <;> omega

theorem legal_iff {M : Type} (c : Config) (h : 1 ≤ c.depth) (input : Nat → PublicInput M)
    (t : Nat) : legal c input t = true ↔ regAddr c input t < c.depth := by
  rw [legal_eq c h]
  exact decide_eq_true_iff

theorem replicaSlice_bound (c : Config) (a g : Nat) :
    replicaSlice c a g < 2 ^ rowBits c := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem replicaSlice_one (c : Config) (h : c.depth = 1) (a g : Nat) :
    replicaSlice c a g = 0 := by simp [replicaSlice, rowBus, h]

/-- At exact width, every window starts on a copy boundary. -/
theorem replicaSlice_exact (c : Config) (hw : c.addrWidth = rowBits c) (a g : Nat) :
    replicaSlice c a g = ramAddress c a := by
  by_cases hd : 1 < c.depth
  · have hp := Nat.two_pow_pos (rowBits c)
    have hv := Nat.mod_lt a hp
    simp only [replicaSlice, rowBusWidth, rowBus, ramAddress, hd, ↓reduceIte, hw,
      Nat.max_self, Nat.mul_mod_left, Nat.sub_zero, show 2 * rowBits c - rowBits c = rowBits c by omega,
      Nat.mul_add_div hp, Nat.div_eq_of_lt hv, Nat.add_zero, Nat.mod_mod]
  · simp [replicaSlice, rowBus, ramAddress, hd]

/-- Even a padding code survives intact at exact width. The one-row
constant-address exception is covered by replicaSlice_one. -/
theorem exact_wire_slice (c : Config) (hw : c.addrWidth = rowBits c) (hd : 1 < c.depth)
    (a : Nat) (fit : a < 2 ^ c.addrWidth) (g : Nat) : replicaSlice c a g = a := by
  rw [replicaSlice_exact c hw, ramAddress, ite_eq_left hd, ← hw, Nat.mod_eq_of_lt fit]

theorem every_replica_eq_flat (c : Config) (hw : c.addrWidth = rowBits c)
    (a : Nat) (ha : a < c.depth) (g : Nat) : replicaSlice c a g = a :=
  (replicaSlice_exact c hw a g).trans (ramAddress_of_lt c a ha)

theorem slicesLegal_iff (c : Config) (hs : isBanked c = false) (hc : hasWordCheck c = true)
    (a : Nat) : slicesLegal c a = true ↔ ∀ g < replicaCount c, replicaSlice c a g < c.depth := by
  simp [slicesLegal, hs, hc, replicatedRows, List.all_eq_true]

theorem wordInRange_exact {M : Type} (c : Config) (h : 1 ≤ c.depth)
    (hw : c.addrWidth = rowBits c) (input : Nat → PublicInput M) (u : Nat) :
    wordInRange c input u = decide (regAddr c input u < c.depth) := by
  rw [wordInRange, legal_eq c h]
  by_cases ha : regAddr c input u < c.depth
  · have hl : slicesLegal c (regAddr c input u) = true := by
      unfold slicesLegal
      split
      · simp [replicatedRows, List.all_eq_true, every_replica_eq_flat c hw _ ha, ha]
      · rfl
    simp [hl]
  · simp [ha]

theorem wordInRange_banked {M : Type} (c : Config) (hb : isBanked c = true)
    (input : Nat → PublicInput M) (u : Nat) : wordInRange c input u = legal c input u := by
  simp [wordInRange, slicesLegal, hb]

/-- With `async` on, `accepted` is the read token. -/
theorem accepted_eq_readToken {M : Type} (c : Config) (ha : c.asyncMode = true)
    (input : Nat → PublicInput M) : accepted c input = readToken c input := by
  funext t
  simp [accepted, readToken, ha, Bool.and_comm]

/-! ## Words -/

/-- The `width`-bit word of an unsigned value, most significant bit at index zero. -/
def natWord (width value : Nat) : BitWord width := fun i => value.testBit (width - 1 - i.val)

/-- Bit `i` (least significant = 0) of an MSB-indexed word; `false` past its width. -/
def wordBit {width : Nat} (word : BitWord width) (i : Nat) : Bool :=
  if h : i < width then word ⟨width - 1 - i, by omega⟩ else false

/-- The MSB-first public bit list of a word. -/
def wordBits {width : Nat} (word : BitWord width) : List (Option Bool) :=
  (List.range width).reverse.map (fun i => some (wordBit word i))

theorem wordBit_natWord (width value i : Nat) (h : i < width) :
    wordBit (natWord width value) i = value.testBit i := by
  simp only [wordBit, natWord, h, ↓reduceDIte]
  congr 1
  omega

/-! ## Shallow arrays -/

/-- Per-bank pins. Bank i uses the MSB window of group i mod replication.
Unsigned zero extension to addr_bits preserves the numeric slice value. -/
def shallowPins {M : Type} (c : Config) (input : Nat → PublicInput M) (bank t : Nat) :
    RamEvent Nat (chunkWidths c).sum where
  clock := t
  address := replicaSlice c (regAddr c input t) (replicaFor c bank)
  data := natWord _ (regDin c input t)
  write := writeStrobe c input t
  enable := true
  addressCycle := portCycle (addrDelay c) t
  dataCycle := portCycle (dinDelay c) t
  writeCycle := portCycle (weDelay c) t
  enableCycle := if c.asyncMode then portCycle (enDelay c) t else none

/-- The `initVector` of the shallow RAMs: row `x < depth` holds `rows x`; the
padding rows up to `ram_depth` (`initVector(ram_depth) = 0`) hold zero. -/
def shallowInitial (c : Config) (rows : Nat → Nat) (x : Nat) : BitWord (chunkWidths c).sum :=
  if x < c.depth then natWord _ (rows x) else wordZero _

theorem resolved_initialization_complete (c : Config)
    (banks : BankMemory Nat (chunkWidths c)) :
    (initialPhysical (chunkWidths c) c.ramLatency
      (fun address => joinBanks (chunkWidths c)
        (readBanks (chunkWidths c) banks address))).memory = banks :=
  splitMemory_join_read (chunkWidths c) banks

/-- Select the ith field of the ith registered response. Each group runs
the existing packed-memory transition on its own row stream. Only the
fields assigned to that group are connected to din_bussify. -/
def gatherBanks : (ws : List Nat) → (Nat → BitWord ws.sum) → BitWord ws.sum
  | [], _ => wordZero _
  | w :: ws, payload =>
    appendWord (takeWord (a := w) (b := ws.sum) (payload 0))
      (gatherBanks ws (fun i => dropWord (a := w) (payload (i+1))))

theorem gatherBanks_same (ws : List Nat) (word : BitWord ws.sum) :
    gatherBanks ws (fun _ => word) = word := by
  induction ws with
  | nil => funext i; exact Fin.elim0 i
  | cons w ws ih =>
    simp only [gatherBanks, ih]
    exact append_take_dropWord (a := w) (b := ws.sum) word

abbrev ShallowResponses (c : Config) := Nat → PackedResponse Nat (chunkWidths c)

def responseBits (c : Config) (rs : ShallowResponses c) : List (Option Bool) :=
  wordBits (gatherBanks (chunkWidths c) (fun i => (rs i).data))

/-- All free-running pipelines have the same fill time. Preserve each
bank's response, including address, originating clock and last write. -/
structure ShallowOutput (c : Config) (Metadata : Type) where
  identity : Option (ShallowResponses c)
  dvalid : Option Bool
  misc : Option Metadata

def bankResponse {M : Type} (c : Config) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t bank : Nat) :
    Option (PackedResponse Nat (chunkWidths c)) :=
  physicalOutput (chunkWidths c) c.ramLatency
    (physicalRun (chunkWidths c) c.ramLatency (shallowInitial c rows) (shallowPins c input bank) t)
    (shallowPins c input bank t)

/-- The shallow drawing: banks, input registers, den and dmisc0/dmisc1.
The common fill test uses bank zero. The fallback is unreachable by
bank_response_exact and shallow_identity, even at latency zero. -/
def shallowExecute {M : Type} (c : Config) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) : ShallowOutput c M :=
  { identity := (bankResponse c rows input t 0).map fun first bank =>
      (bankResponse c rows input t bank).getD first
    dvalid := if c.asyncMode then
      some (clockDelay false c.ramLatency (accepted c input) t) else none
    misc := if c.misc then
      some (clockDelay miscZero c.ramLatency
        (clockDelay miscZero (addrDelay c) (fun k => (input k).misc)) t) else none }

def ShallowOutput.toPublic {c : Config} {M : Type} (out : ShallowOutput c M) : PublicOutput M :=
  { data := out.identity.map (responseBits c)
    dvalid := out.dvalid
    misc := out.misc }

/-! ## Deep arrays -/

/-- The core inputs of `draw_banked_single`: port A is the single port;
`addrb` is `idle_addr_b` (zero), `dinb` is `din` and `web` is `idle_we_b`
(zero); the core has no `enb` port (`async_b` is off). -/
def idleB {M : Type} (input : Nat → PublicInput M) (t : Nat) : BusDualPortRam.PublicInput M :=
  { addra := (input t).address
    dina := (input t).data
    wea := (input t).write
    addrb := 0
    dinb := (input t).data
    web := false
    ena := (input t).enable
    enb := false
    misc := (input t).misc }

/-- `dout`, `dvalid` and `misco` are the core's `A`, `dvalida` and `misco`;
`B` ends in `unused_b`. -/
def projectA {M : Type} (out : BusDualPortRam.PublicOutput M) : PublicOutput M :=
  { data := out.a
    dvalid := out.dvalidA
    misc := out.misc }

/-! ## The public circuit -/

/-- Executable source composition for every resolved configuration. `rows x`
is the resolved packed initialization row `x`. -/
def execute {M : Type} (c : Config) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) : PublicOutput M :=
  if isBanked c then
    projectA (BusDualPortRam.execute (toDual c) miscZero
      (BusDualPortRam.sourceInitialMemory (toDual c) rows) (idleB input) t)
  else (shallowExecute c miscZero rows input t).toPublic

/-! ## Shallow pipeline -/

def readResponses {M : Type} (c : Config) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (u : Nat) : ShallowResponses c :=
  fun i => specifiedRead (shallowInitial c rows) (eventHistory (shallowPins c input i) u)
    (shallowPins c input i u)

theorem bank_response_exact {M : Type} (c : Config) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t bank : Nat) :
    bankResponse c rows input t bank =
      if t < c.ramLatency then none else some (readResponses c rows input (t - c.ramLatency) bank) :=
  free_running_output (chunkWidths c) c.ramLatency (shallowInitial c rows)
    (shallowPins c input bank) (fun _ => rfl) t

theorem shallow_identity {M : Type} (c : Config) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) :
    (shallowExecute c miscZero rows input t).identity =
      if t < c.ramLatency then none else some (readResponses c rows input (t - c.ramLatency)) := by
  by_cases ht : t < c.ramLatency <;> simp [shallowExecute, bank_response_exact, ht]

theorem every_read_delivered {M : Type} (c : Config) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (s : Nat) :
    (shallowExecute c miscZero rows input (s + c.ramLatency)).identity =
      some (readResponses c rows input s) := by
  rw [shallow_identity]
  simp

/-- Public data for arbitrary address widths, including mixed-row words. -/
theorem shallow_data_by_group {M : Type} (c : Config) (hs : isBanked c = false) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    (execute c miscZero rows input t).data =
      if t < c.ramLatency then none
      else some (responseBits c (readResponses c rows input (t - c.ramLatency))) := by
  simp only [execute, hs, Bool.false_eq_true, ↓reduceIte, ShallowOutput.toPublic, shallow_identity]
  split <;> rfl

theorem shallow_data {M : Type} (c : Config) (hs : isBanked c = false)
    (uniform : ∀ a g, replicaSlice c a g = ramAddress c a) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    (execute c miscZero rows input t).data =
      if t < c.ramLatency then none
      else some (wordBits (specWord (shallowInitial c rows)
        (eventHistory (shallowPins c input 0) (t - c.ramLatency))
        (ramAddress c (regAddr c input (t - c.ramLatency))))) := by
  rw [shallow_data_by_group c hs]
  have he : ∀ i, shallowPins c input i = shallowPins c input 0 := by
    intro i
    funext u
    simp only [shallowPins, uniform]
  have hr : ∀ u, readResponses c rows input u = fun _ =>
      specifiedRead (shallowInitial c rows) (eventHistory (shallowPins c input 0) u)
        (shallowPins c input 0 u) := by
    intro u
    funext i
    unfold readResponses
    rw [he i]
  simp only [responseBits, hr, gatherBanks_same, specifiedRead, shallowPins, uniform]

/-- The complete history refinement of the shallow banks: every memory cell,
its write provenance and every pipeline stage. -/
theorem shallow_history_contract {M : Type} (c : Config) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (bank t : Nat) :
    HistoryContract (chunkWidths c) c.ramLatency (shallowInitial c rows)
      (eventHistory (shallowPins c input bank) t)
      (physicalRun (chunkWidths c) c.ramLatency (shallowInitial c rows) (shallowPins c input bank) t) :=
  run_refines_history _ _ _ _ _

/-- All source clocks of the pins are explicit. -/
theorem pin_event_identity {M : Type} (c : Config) (input : Nat → PublicInput M) (bank t : Nat) :
    (shallowPins c input bank t).clock = t ∧
    (shallowPins c input bank t).enable = true ∧
    (shallowPins c input bank t).addressCycle = portCycle (addrDelay c) t ∧
    (shallowPins c input bank t).dataCycle = portCycle (dinDelay c) t ∧
    (shallowPins c input bank t).writeCycle = portCycle (weDelay c) t ∧
    (shallowPins c input bank t).enableCycle =
      (if c.asyncMode then portCycle (enDelay c) t else none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Composition bridge from the explicitly evaluated replication tree to the
closed clock-delay semantics used at the RAM pins. -/
theorem replica_matches_clockDelay {A : Type} (zero : A)
    (parent : Nat → Nat → Nat) (source : Nat → A) (stages time copy : Nat) :
    (replicaEval parent source stages time copy).getD zero =
      clockDelay zero stages source time := by
  rw [replicaEval_contract]
  by_cases h : time < stages <;> simp [replicaSpec, clockDelay, h]

/-- Every shallow bank receives an in-range control replica carrying exactly
the registered address, WE and EN. -/
theorem control_replica_pins {M : Type} (c : Config) (h : c.Legal) (hs : isBanked c = false)
    (input : Nat → PublicInput M) (parent : Nat → Nat → Nat) (bank time : Nat) :
    replicaFor c bank < replicaCount c ∧
    (replicaEval parent (fun k => (input k).address) (addrDelay c) time
      (replicaFor c bank)).getD 0 = regAddr c input time ∧
    (replicaEval parent (fun k => (input k).write) (weDelay c) time
      (replicaFor c bank)).getD false = regWe c input time ∧
    (replicaEval parent (fun k => (input k).enable) (enDelay c) time
      (replicaFor c bank)).getD false = regEn c input time :=
  ⟨replica_assignment_in_range c h hs bank, replica_matches_clockDelay _ _ _ _ _ _,
    replica_matches_clockDelay _ _ _ _ _ _, replica_matches_clockDelay _ _ _ _ _ _⟩

/-! ## Deep arrays are the dual-port core with port B idle -/

theorem dual_miscDelay (c : Config) : BusDualPortRam.miscDelay (toDual c) = miscDelay c := by
  unfold BusDualPortRam.miscDelay
  split
  · rfl
  · rename_i hne
    exact absurd rfl hne

/-- CASPER-013/039/040/077/078/240/347 (deep arrays): a deep array is exactly
the private dual-port core with port B idle. The core's port-A write
qualification is the single-port `write_en`, port B never writes, the
port-A read token is the single-port token, and the misc tag follows the
address path. -/
theorem banked_single_eq_dual_idle_b {M : Type} (c : Config) (hb : isBanked c = true)
    (miscZero : M) (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    execute c miscZero rows input t =
      projectA (BusDualPortRam.execute (toDual c) miscZero
        (BusDualPortRam.sourceInitialMemory (toDual c) rows) (idleB input) t) ∧
    BusDualPortRam.qualifiedWriteA (toDual c) (idleB input) t = writeStrobe c input t ∧
    BusDualPortRam.weB (toDual c) (idleB input) t = false ∧
    BusDualPortRam.readTokenA (toDual c) (idleB input) t = readToken c input t ∧
    BusDualPortRam.miscDelay (toDual c) = miscDelay c := by
  refine ⟨by simp [execute, hb], ?_, ?_, ?_, dual_miscDelay c⟩
  · rw [writeStrobe, accepted, wordInRange_banked c hb]
    exact Bool.and_assoc _ _ _
  · simp [BusDualPortRam.weB, BusDualPortRam.clockDelay, idleB]
  · rw [readToken, wordInRange_banked c hb]
    rfl

/-! ## Timing and control contracts -/

/-- CASPER-079: data, `dvalid` and `misco` are aligned for every legal
configuration. The data word is present from clock `bram_latency` on;
`dvalid` is the read token delayed by `bram_latency`; the misc tag is
delayed by the address latency and then `bram_latency`, the delay of the
address whose read the data output carries. -/
theorem aligned_port_timing {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    (execute c miscZero rows input t).data.isSome = decide (c.ramLatency ≤ t) ∧
    (execute c miscZero rows input t).dvalid =
      (if c.asyncMode then some (clockDelay false c.ramLatency (readToken c input) t)
        else none) ∧
    (execute c miscZero rows input t).misc =
      (if c.misc then some (clockDelay miscZero (miscDelay c) (fun k => (input k).misc) t)
        else none) := by
  cases hb : isBanked c
  · simp only [execute, hb, Bool.false_eq_true, ↓reduceIte, ShallowOutput.toPublic,
      Option.isSome_map]
    refine ⟨?_, ?_, ?_⟩
    · rw [shallow_identity]
      by_cases ht : t < c.ramLatency
      · have hn : ¬ c.ramLatency ≤ t := by omega
        simp [ht, hn]
      · have hn : c.ramLatency ≤ t := by omega
        simp [ht, hn]
    · simp only [shallowExecute]
      cases ha : c.asyncMode
      · rfl
      · rw [accepted_eq_readToken c ha]
    · simp only [shallowExecute, miscDelay, clockDelay_comp]
  · have hd : (toDual c).Legal := h.2.2.2.2.2 ((isBanked_iff c).mp hb)
    have hsb := BusDualPortRam.independent_sideband_timing (toDual c) miscZero
      (BusDualPortRam.sourceInitialMemory (toDual c) rows) (idleB input) t
    simp only [execute, hb, ↓reduceIte, projectA]
    refine ⟨(BusDualPortRam.public_output_timing (toDual c) hd miscZero _ (idleB input) t).1,
      ?_, ?_⟩
    · have ht : BusDualPortRam.readTokenA (toDual c) (idleB input) = readToken c input :=
        funext fun u => (banked_single_eq_dual_idle_b c hb miscZero rows input u).2.2.2.1
      rw [hsb.1, ht]
      rfl
    · rw [hsb.2.2, dual_miscDelay]
      rfl

theorem public_port_presence {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    (execute c miscZero rows input t).dvalid.isSome = c.asyncMode ∧
    (execute c miscZero rows input t).misc.isSome = c.misc := by
  have ht := aligned_port_timing c h miscZero rows input t
  rw [ht.2.1, ht.2.2]
  cases c.asyncMode <;> cases c.misc <;> simp

/-- CASPER-024: `dvalid` is high exactly when the registered EN was high and
the registered address and all active slice checks passed `bram_latency` clocks earlier, for
shallow and deep arrays alike. -/
theorem valid_iff_read_token {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    (execute c miscZero rows input t).dvalid = some true ↔
      c.asyncMode = true ∧ c.ramLatency ≤ t ∧ regEn c input (t - c.ramLatency) = true ∧
        regAddr c input (t - c.ramLatency) < c.depth ∧
        slicesLegal c (regAddr c input (t - c.ramLatency)) = true := by
  rw [(aligned_port_timing c h miscZero rows input t).2.1]
  cases ha : c.asyncMode
  · simp
  · by_cases ht : t < c.ramLatency
    · have hn : ¬ c.ramLatency ≤ t := by omega
      simp [clockDelay, ht, hn]
    · have hn : c.ramLatency ≤ t := by omega
      simp [clockDelay, ht, hn, readToken, wordInRange, legal_iff c h.1]

/-- Shallow banks share one word qualification. The private dual-port
strobe agrees with it in the deep branch. -/
theorem write_iff_we_and_accepted {M : Type} (c : Config) (h : 1 ≤ c.depth)
    (input : Nat → PublicInput M) (t : Nat) :
    (∀ i, (shallowPins c input i t).write = writeStrobe c input t) ∧
    (writeStrobe c input t = true ↔ regWe c input t = true ∧ accepted c input t = true) ∧
    (accepted c input t = true ↔
      regAddr c input t < c.depth ∧ slicesLegal c (regAddr c input t) = true ∧
        (c.asyncMode = true → regEn c input t = true)) ∧
    (isBanked c = true →
      BusDualPortRam.qualifiedWriteA (toDual c) (idleB input) t = writeStrobe c input t) := by
  refine ⟨fun _ => rfl, by simp [writeStrobe], ?_, fun hb => ?_⟩
  · cases ha : c.asyncMode <;> simp [accepted, wordInRange, legal_iff c h, ha, and_assoc]
  · rw [writeStrobe, accepted, wordInRange_banked c hb]
    exact Bool.and_assoc _ _ _

/-- Any padding slice vetoes the complete word. There is no width
restriction here. A synchronous unpadded Block RAM has no padding rows
and the MATLAB branch deliberately omits the word check in that case. -/
theorem padding_slice_rejects {M : Type} (c : Config) (hs : isBanked c = false)
    (pad : c.depth < ramDepth c) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (u g : Nat) (hg : g < replicaCount c)
    (bad : c.depth ≤ replicaSlice c (regAddr c input u) g) :
    wordInRange c input u = false ∧ accepted c input u = false ∧
    writeStrobe c input u = false ∧ (∀ i, (shallowPins c input i u).write = false) ∧
    readToken c input u = false ∧
    (execute c miscZero rows input (u + c.ramLatency)).dvalid =
      (if c.asyncMode then some false else none) := by
  have hc : hasWordCheck c = true := by
    have := replicaSlice_bound c (regAddr c input u) g
    simp [hasWordCheck, pad]; omega
  have hf : slicesLegal c (regAddr c input u) = false := by
    cases hl : slicesLegal c (regAddr c input u)
    · rfl
    · exact absurd ((slicesLegal_iff c hs hc _).mp hl g hg) (Nat.not_lt.mpr bad)
  have hn : wordInRange c input u = false := by simp [wordInRange, hf]
  have ha : accepted c input u = false := by simp [accepted, hn]
  have hw : writeStrobe c input u = false := by simp [writeStrobe, ha]
  refine ⟨hn, ha, hw, fun _ => hw, by simp [readToken, hn], ?_⟩
  simp [execute, hs, ShallowOutput.toPublic, shallowExecute, clockDelay, ha]

/-- In async mode the physical depth always covers every row code. -/
theorem wide_address_rejects_word {M : Type} (c : Config) (hs : isBanked c = false)
    (ha : c.asyncMode = true) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (u g : Nat) (hg : g < replicaCount c)
    (bad : c.depth ≤ replicaSlice c (regAddr c input u) g) :
    accepted c input u = false ∧ writeStrobe c input u = false ∧
    (execute c miscZero rows input (u + c.ramLatency)).dvalid = some false := by
  have hp : c.depth < ramDepth c := by
    rw [ramDepth, ite_eq_left (Or.inr ha)]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt bad (replicaSlice_bound _ _ _))
      (ram_depth_eq c).2.2.2.2.1
  obtain ⟨_, hacc, hw, _, _, hv⟩ := padding_slice_rejects c hs hp miscZero rows input u g hg bad
  exact ⟨hacc, hw, by simpa only [ha, ↓reduceIte] using hv⟩

theorem specWord_cons {Addr : Type} [DecidableEq Addr] {width : Nat}
    (initial : Addr → BitWord width) (event : RamEvent Addr width)
    (older : List (RamEvent Addr width)) (query : Addr) :
    specWord initial (event :: older) query =
      if (event.enable && event.write && decide (query = event.address)) = true then event.data
      else specWord initial older query := by
  by_cases hc : (event.enable && event.write && decide (query = event.address)) = true
  · simp only [specWord, lastWrite, hc, ↓reduceIte]
  · simp only [specWord, lastWrite, hc, Bool.false_eq_true, ↓reduceIte]

/-- An out-of-range registered address never writes, and the rows at or past
`depth` (the padding rows of the RAMs) are never written and read zero. -/
theorem out_of_range_never_writes {M : Type} (c : Config) (h : c.Legal) (hs : isBanked c = false)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (bank t : Nat) :
    (c.depth ≤ regAddr c input t →
      writeStrobe c input t = false ∧ (shallowPins c input bank t).write = false) ∧
    (∀ x, c.depth ≤ x → x < ramDepth c →
      specWord (shallowInitial c rows) (eventHistory (shallowPins c input bank) t) x = wordZero _) := by
  have hw := write_iff_we_and_accepted c h.1 input
  constructor
  · intro hx
    have hf : writeStrobe c input t = false := by
      cases hst : writeStrobe c input t
      · rfl
      · have hacc := ((hw t).2.1.mp hst).2
        have := ((hw t).2.2.1.mp hacc).1
        omega
    exact ⟨hf, hf⟩
  · intro x hx hpad
    induction t with
    | zero =>
      have hn : ¬ x < c.depth := by omega
      simp [eventHistory, specWord, lastWrite, shallowInitial, hn]
    | succ u ih =>
      simp only [eventHistory]
      rw [specWord_cons]
      have hne : ((shallowPins c input bank u).enable && (shallowPins c input bank u).write &&
          decide (x = (shallowPins c input bank u).address)) = false := by
        show (true && writeStrobe c input u && decide (x = replicaSlice c (regAddr c input u) (replicaFor c bank))) =
          false
        cases hst : writeStrobe c input u
        · rfl
        · have hacc := ((hw u).2.1.mp hst).2
          have hl := ((hw u).2.2.1.mp hacc).2.1
          simp only [Bool.true_and, decide_eq_false_iff_not]
          intro he
          have hb := replicaSlice_bound c (regAddr c input u) (replicaFor c bank)
          have hc : hasWordCheck c = true := by simp [hasWordCheck]; constructor <;> omega
          have := (slicesLegal_iff c hs hc _).mp hl _ (replica_assignment_in_range c h hs bank)
          omega
      rw [hne]
      exact ih

/-- CASPER-079: the misc tag of input clock `s` emerges at
`s + addr_latency + bram_latency`, together with the data word read at the
address registered from the same input clock. -/
theorem misc_tag_aligned_with_data {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (hm : c.misc = true) (s : Nat) :
    (execute c miscZero rows input (s + miscDelay c)).misc = some (input s).misc ∧
    regAddr c input (s + miscDelay c - c.ramLatency) = (input s).address ∧
    (execute c miscZero rows input (s + miscDelay c)).data.isSome = true := by
  have ht := aligned_port_timing c h miscZero rows input (s + miscDelay c)
  refine ⟨?_, ?_, ?_⟩
  · rw [ht.2.2, hm]
    simp [(clockDelay_at_source miscZero (miscDelay c) (fun k => (input k).misc) s).1]
  · have he : s + miscDelay c - c.ramLatency = s + addrDelay c := by
      show s + (addrDelay c + c.ramLatency) - c.ramLatency = s + addrDelay c
      omega
    rw [he]
    exact (clockDelay_at_source 0 (addrDelay c) (fun k => (input k).address) s).1
  · rw [ht.1]
    exact decide_eq_true (by unfold miscDelay; omega)

/-- CASPER-188: a one-row array is shallow, has one row bit, and every RAM
access (read or write) is row zero (`addr_zero`); only address zero is in
range, and the data output reads row zero. -/
theorem depth_one_reads_row_zero {M : Type} (c : Config) (h1 : c.depth = 1) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    isBanked c = false ∧ rowBits c = 1 ∧ (∀ bank, (shallowPins c input bank t).address = 0) ∧
    (legal c input t = true ↔ regAddr c input t = 0) ∧
    (execute c miscZero rows input t).data =
      if t < c.ramLatency then none
      else some (wordBits (specWord (shallowInitial c rows)
        (eventHistory (shallowPins c input 0) (t - c.ramLatency)) 0)) := by
  have hs : isBanked c = false := by
    rw [isBanked_false_iff, h1]
    have := minDepth_ge_two c
    have := minDepth_le_maxDepth c
    omega
  have hz : ∀ a, ramAddress c a = 0 := fun a => by simp [ramAddress, h1]
  refine ⟨hs, ?_, fun _ => replicaSlice_one c h1 _ _, ?_, ?_⟩
  · simp [rowBits, h1, ceilLog2, BusDualPortRam.ceilLog2]
  · rw [legal_iff c (by omega)]
    omega
  · rw [shallow_data c hs (fun a g => (replicaSlice_one c h1 a g).trans (hz a).symm), hz]

/-! ## Witnesses -/

def wideRaw : RawConfig :=
  { initializerFallbackDefaults with
    depth := 5, memory := .distributed, widths := [18, 18, 4], initColumns := 3,
    binPoints := [0, 0, 0], fanoutNum := 1, asyncMode := true, ramLatency := 1,
    fanLatency := 0, addrWidth := some 5 }

def wideInput (_ : Nat) : PublicInput Nat := ⟨0b00011, 1, true, true, 0⟩

/-- The first six bits of 00011 00011 are 000 and 110. The full
address passes but the second slice vetoes both banks and den. -/
theorem wide_address_counterexample :
    let c := resolvedConfig wideRaw
    classify wideRaw = .ready (.shallow c) ∧ c.addrWidth = 5 ∧ rowBits c = 3 ∧
    ramDepth c = 16 ∧ chunkWidths c = [4, 36] ∧ replicaCount c = 2 ∧ hasWordCheck c = true ∧
    legal c wideInput 0 = true ∧ replicatedRows c 3 = [0b000, 0b110] ∧
    (shallowPins c wideInput 0 0).address = 0 ∧ (shallowPins c wideInput 1 0).address = 6 ∧
    wordInRange c wideInput 0 = false ∧ accepted c wideInput 0 = false ∧
    writeStrobe c wideInput 0 = false ∧ (shallowPins c wideInput 0 0).write = false ∧
    (shallowPins c wideInput 1 0).write = false ∧
    (execute c 0 (fun _ => 0) wideInput 1).dvalid = some false := by
  decide

/-- Write both fields at address 1 (rows 0,2). Reading address 0
returns the high field but the low field is still zero there. -/
def mixedRowInput (t : Nat) : PublicInput Nat :=
  ⟨if t = 1 then 0 else 1, 2^36 + 1, t = 0, true, 0⟩

set_option maxRecDepth 4096 in
theorem wide_legal_mixed_rows :
    let c := resolvedConfig wideRaw
    let out := execute c 0 (fun _ => 0) mixedRowInput
    replicatedRows c 1 = [0, 2] ∧ accepted c mixedRowInput 0 = true ∧
    (out 2).dvalid = some true ∧ (out 2).data.map (fun bits => (bits[3]?, bits[39]?)) =
      some (some (some true), some (some false)) ∧
    (out 3).data.map (fun bits => (bits[3]?, bits[39]?)) =
      some (some (some true), some (some true)) := by
  decide

/-- A one-lane, three-row distributed array with every register off. -/
def witnessConfig (latency : Nat) : Config :=
  usefulConfig 1 3 0 latency 0 .distributed .speed {} {} true true

theorem witnessConfig_legal (latency : Nat) : (witnessConfig latency).Legal :=
  usefulConfig_legal 1 3 0 latency 0 .distributed .speed {} {} true true
    (by decide) (by decide) (by decide) (by decide)

def writeThenRead (t : Nat) : PublicInput Nat :=
  ⟨0, 1, t = 0, true, t⟩

/-- A simultaneous read/write returns the old word; the next read returns
the new word and identifies the write that supplied it. -/
theorem read_before_write_witness :
    (execute (witnessConfig 1) 0 (fun _ => 0) writeThenRead 1).data = some [some false] ∧
    (execute (witnessConfig 1) 0 (fun _ => 0) writeThenRead 2).data = some [some true] ∧
    (execute (witnessConfig 1) 0 (fun _ => 0) writeThenRead 1).dvalid = some true ∧
    ((shallowExecute (witnessConfig 1) 0 (fun _ => 0) writeThenRead 2).identity.bind
      (fun r => (r 0).storedOrigin.map (fun w => w.clock))) = some 0 := by
  decide

def sparseEnable (t : Nat) : PublicInput Nat :=
  ⟨0, 0, false, t % 2 = 0, t⟩

/-- CASPER-024 (fixed): with EN high only on even clocks and two clocks of
RAM latency, the RAM still reads every clock; `dvalid` at clock 2 accompanies
the read of clock 0, and at clock 3 the read of clock 1 is present but not
valid. -/
theorem sparse_enable_reads_every_clock :
    (execute (witnessConfig 2) 0 (fun _ => 1) sparseEnable 2).dvalid = some true ∧
    (shallowExecute (witnessConfig 2) 0 (fun _ => 1) sparseEnable 2).identity.map
      (fun r => (r 0).clock) = some 0 ∧
    (execute (witnessConfig 2) 0 (fun _ => 1) sparseEnable 2).data = some [some true] ∧
    (shallowExecute (witnessConfig 2) 0 (fun _ => 1) sparseEnable 3).identity.map
      (fun r => (r 0).clock) = some 1 ∧
    (execute (witnessConfig 2) 0 (fun _ => 1) sparseEnable 3).dvalid = some false := by
  decide

/-- Independently registered address/WE (on) and data (off). -/
def mixedConfig : Config :=
  usefulConfig 1 3 1 1 0 .distributed .speed ⟨true, false, true, false⟩ {} false false

theorem mixedConfig_legal : mixedConfig.Legal :=
  usefulConfig_legal 1 3 1 1 0 .distributed .speed ⟨true, false, true, false⟩ {} false false
    (by decide) (by decide) (by decide) (by decide)

def mixedInput (t : Nat) : PublicInput Nat :=
  ⟨t % 3, if t = 1 then 1 else 0, t = 0, true, t⟩

/-- The input registers are selected independently: the write of clock 1
takes its address and WE from input clock 0 and its data from input clock 1. -/
theorem misaligned_controls_witness :
    let state := physicalRun (chunkWidths mixedConfig) mixedConfig.ramLatency
      (shallowInitial mixedConfig (fun _ => 0)) (shallowPins mixedConfig mixedInput 0) 2
    wordValue 1 (joinBanks (chunkWidths mixedConfig)
      (readBanks (chunkWidths mixedConfig) state.memory 0)) = 1 ∧
    state.origins 0 = some ⟨1, some 0, some 1, some 0, none⟩ := by
  decide

def zeroLatencyInput (t : Nat) : PublicInput Nat :=
  ⟨0, 1, t = 0, true, t⟩

/-- The latency-zero branch is a current-address combinational read before
the write. Acceptance by a particular vendor backend is external. -/
theorem zero_latency_read_before_write :
    (execute (witnessConfig 0) 0 (fun _ => 0) zeroLatencyInput 0).data = some [some false] ∧
    (execute (witnessConfig 0) 0 (fun _ => 0) zeroLatencyInput 1).data = some [some true] := by
  decide

end Casper.BusSinglePortRamFamily
