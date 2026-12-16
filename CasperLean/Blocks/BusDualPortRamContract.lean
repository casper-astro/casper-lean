import CasperLean.Blocks.BusDualPortRamConfig
import CasperLean.Blocks.BusDualPortRamSemantics
import CasperLean.Core.Ports

/-!
# Source-composed bus_dual_port_ram execution (drawing version 5)

`execute` composes the 399af2db circuit: per-signal input registers;
free-running (`en_a`/`en_b` off) read-before-write dual-port bit memories;
per-bank write strobes that AND the registered WE with the registered address
range flag, the Boolean bank comparison (`a=b`) and, on an asynchronous port,
the registered EN; bank selectors registered by their own port's address
latency and then by the RAM latency; the zero-padded radix-16 read
multiplexer; the `pack`/`unpack` lane transposes of `b_data_order = word`; the
`port_valid` read tokens; and the misc tag delay.

This is a hand-written interpreter of the reviewed source. It does not
consume `generatedNodes`/`generatedWires`. `publicSpec` replaces every RAM
state machine by its event-history characterization and every delay chain by
its closed formula, but it shares the pin, multiplexer and lane definitions
with `execute`. The memory specification that shares none of them is
`BusDualPortRamLogicalSpec.LogicalDualRam`.

Public inputs are packed unsigned words. Public data outputs are MSB-first bit
lists; `none` for the whole word is an unfilled read pipeline, a `none` bit is
an unknown (collision) bit.
-/

namespace Casper.BusDualPortRam

def clockDelay {A : Type} (zero : A) (delay : Nat) (input : Nat → A) (t : Nat) : A :=
  if t < delay then zero else input (t - delay)

def portCycle (delay time : Nat) : Option Nat :=
  if time < delay then none else some (time - delay)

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

/-- `locate widths i`: the MSB-first tile index and the in-tile bit of bus
bit `i` (LSB = 0) of the MSB-first concatenation of `widths`. -/
def locate : List Nat → Nat → Nat × Nat
  | [], i => (0, i)
  | _ :: rest, i =>
    if rest.sum ≤ i then (0, i - rest.sum) else ((locate rest i).1 + 1, (locate rest i).2)

def aChunkWidth (c : Config) (chunk : Nat) : Nat := (chunkWidths c).getD chunk 0
def bChunkWidth (c : Config) (chunk : Nat) : Nat := (bChunkWidths c).getD chunk 0
def aChunkOffset (c : Config) (chunk : Nat) : Nat := ((chunkWidths c).drop (chunk + 1)).sum
def bChunkOffset (c : Config) (chunk : Nat) : Nat := ((bChunkWidths c).drop (chunk + 1)).sum

/-- Input word bit of tile `chunk`'s A data bit `bit`: with `permute_a` the
`pack_a` transpose takes whole B words lane by lane (`bit / wB` is the lane),
otherwise `debus_dina` takes the tile's own slice. -/
def aWordBit (c : Config) (chunk bit : Nat) : Nat :=
  if permuteA c then
    bit / bChunkWidth c chunk * bTotalWidth c + bChunkOffset c chunk + bit % bChunkWidth c chunk
  else aChunkOffset c chunk + bit

/-- Input word bit of tile `chunk`'s B data bit `bit` (`pack_b` with `permute_b`). -/
def bWordBit (c : Config) (chunk bit : Nat) : Nat :=
  if permuteB c then
    bit / aChunkWidth c chunk * totalWidth c + aChunkOffset c chunk + bit % aChunkWidth c chunk
  else bChunkOffset c chunk + bit

/-- The tile and tile bit holding A word bit `i` (the `unpack_a` map). -/
def aLaneOf (c : Config) (i : Nat) : Nat × Nat :=
  if permuteA c then
    ((locate (bChunkWidths c) (i % bTotalWidth c)).1,
      i / bTotalWidth c * bChunkWidth c (locate (bChunkWidths c) (i % bTotalWidth c)).1 +
        (locate (bChunkWidths c) (i % bTotalWidth c)).2)
  else locate (chunkWidths c) i

/-- The tile and tile bit holding B word bit `j` (the `unpack_b` map). -/
def bLaneOf (c : Config) (j : Nat) : Nat × Nat :=
  if permuteB c then
    ((locate (chunkWidths c) (j % totalWidth c)).1,
      j / totalWidth c * aChunkWidth c (locate (chunkWidths c) (j % totalWidth c)).1 +
        (locate (chunkWidths c) (j % totalWidth c)).2)
  else locate (bChunkWidths c) j

structure PublicInput (Metadata : Type) where
  addra : Nat
  dina : Nat
  wea : Bool
  addrb : Nat
  dinb : Nat
  web : Bool
  ena : Bool
  enb : Bool
  misc : Metadata

section Pins

variable {M : Type} (c : Config) (input : Nat → PublicInput M)

/-- Bank selector: `amsbs_slice` (bank bits above the row bits), then `bank_a`
registered by `addra_latency`. -/
def bankSelectA (time : Nat) : Nat :=
  clockDelay 0 (aAddressDelay c) (fun t => (input t).addra / 2 ^ aRowBits c % 2 ^ bankBits c) time
def bankSelectB (time : Nat) : Nat :=
  clockDelay 0 (bAddressDelay c) (fun t => (input t).addrb / 2 ^ bRowBits c % 2 ^ bankBits c) time

/-- RAM row address: `local_address` (the low row bits, or the constant zero
with no row bits), then `rep_addra` registered by `addra_latency`. -/
def rowAddressA (time : Nat) : Nat :=
  clockDelay 0 (aAddressDelay c) (fun t => (input t).addra % 2 ^ aRowBits c) time
def rowAddressB (time : Nat) : Nat :=
  clockDelay 0 (bAddressDelay c) (fun t => (input t).addrb % 2 ^ bRowBits c) time

/-- `legal_addr_a`: the inverted, zero-initialized `invalid_addr_da` register of
`addra > depth-1`. -/
def legalA (time : Nat) : Bool :=
  !(clockDelay false (aAddressDelay c)
    (fun t => relational .greater (input t).addra (c.depth - 1)) time)
def legalB (time : Nat) : Bool :=
  !(clockDelay false (bAddressDelay c)
    (fun t => relational .greater (input t).addrb (depthB c - 1)) time)

def weA (time : Nat) : Bool := clockDelay false (aWriteDelay c) (fun t => (input t).wea) time
def weB (time : Nat) : Bool := clockDelay false (bWriteDelay c) (fun t => (input t).web) time
def enA (time : Nat) : Bool := clockDelay false (aEnableDelay c) (fun t => (input t).ena) time
def enB (time : Nat) : Bool := clockDelay false (bEnableDelay c) (fun t => (input t).enb) time

/-- The bank-independent part of a write strobe: WE, the range flag and, on an
asynchronous port, EN. -/
def qualifiedWriteA (time : Nat) : Bool :=
  weA c input time && legalA c input time && (!c.asyncA || enA c input time)
def qualifiedWriteB (time : Nat) : Bool :=
  weB c input time && legalB c input time && (!c.asyncB || enB c input time)

/-- `write_en_a<bank>_<group>` (`bank_write_controls`): with several banks the
qualified write is decoded by the `a=b` comparison of the registered selector
with the bank constant. -/
def writeStrobeA (bank time : Nat) : Bool :=
  if multibank c then bankWrite (bankSelectA c input time) (qualifiedWriteA c input time) bank
  else qualifiedWriteA c input time
/-- Port B writes only with Block RAM (`write_b`). -/
def writeStrobeB (bank time : Nat) : Bool :=
  if c.memory = .block then
    if multibank c then bankWrite (bankSelectB c input time) (qualifiedWriteB c input time) bank
    else qualifiedWriteB c input time
  else false

/-- Every physical RAM pin. Both RAM ports are free running (`en_a`/`en_b`
off); each write port is driven by its group's strobe. -/
def ramPins (bank chunk time : Nat) : RamPins (aChunkWidth c chunk) (bChunkWidth c chunk) :=
  { clock := time
    a :=
      { address := rowAddressA c input time
        data := fun bit => (clockDelay 0 (aDataDelay c) (fun t => (input t).dina) time).testBit
          (aWordBit c chunk bit.val)
        write := writeStrobeA c input bank time
        enable := true
        addressCycle := portCycle (aAddressDelay c) time
        dataCycle := portCycle (aDataDelay c) time
        writeCycle := portCycle (aWriteDelay c) time
        enableCycle := none }
    b :=
      { address := rowAddressB c input time
        data := fun bit => (clockDelay 0 (bDataDelay c) (fun t => (input t).dinb) time).testBit
          (bWordBit c chunk bit.val)
        write := writeStrobeB c input bank time
        enable := true
        addressCycle := portCycle (bAddressDelay c) time
        dataCycle := portCycle (bDataDelay c) time
        writeCycle := if c.memory = .block then portCycle (bWriteDelay c) time else none
        enableCycle := none } }

/-- `accepted_a`: the registered EN (`read_en_a`) AND the range flag. -/
def readTokenA (time : Nat) : Bool := enA c input time && legalA c input time
def readTokenB (time : Nat) : Bool := enB c input time && legalB c input time

/-- `damsbs`/`dbmsbs`: the registered bank selector delayed by `bram_latency`. -/
def readSelectA (time : Nat) : Nat := clockDelay 0 c.ramLatency (bankSelectA c input) time
def readSelectB (time : Nat) : Nat := clockDelay 0 c.ramLatency (bankSelectB c input) time

end Pins

theorem bankSelectA_eq {M : Type} (c : Config) (input : Nat → PublicInput M) :
    bankSelectA c input =
      clockDelay 0 (aAddressDelay c) (fun t => (input t).addra / 2 ^ aRowBits c % 2 ^ bankBits c) := by
  funext t
  rfl

theorem bankSelectB_eq {M : Type} (c : Config) (input : Nat → PublicInput M) :
    bankSelectB c input =
      clockDelay 0 (bAddressDelay c) (fun t => (input t).addrb / 2 ^ bRowBits c % 2 ^ bankBits c) := by
  funext t
  rfl

abbrev InitialMemory := Nat → Nat → Nat → Cell

def bankRun {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank chunk time : Nat) : RamState :=
  run c.ramLatency (initial bank chunk) (ramPins c input bank chunk) time

def bankOutputA {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank chunk time : Nat) : Option ReadResponse :=
  outputA c.ramLatency (bankRun c initial input bank chunk time) (ramPins c input bank chunk time)
def bankOutputB {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank chunk time : Nat) : Option ReadResponse :=
  outputB c.ramLatency (bankRun c initial input bank chunk time) (ramPins c input bank chunk time)

def bankSpecA {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank chunk time : Nat) : Option ReadResponse :=
  specifiedOutputA c.ramLatency (initial bank chunk)
    (eventHistory (ramPins c input bank chunk) time) (ramPins c input bank chunk time)
def bankSpecB {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank chunk time : Nat) : Option ReadResponse :=
  specifiedOutputB c.ramLatency (initial bank chunk)
    (eventHistory (ramPins c input bank chunk) time) (ramPins c input bank chunk time)

/-- `A_bussify`/`B_bussify`: bus bit `i` is bit `q` of tile `k` with
`(k, q) = locate widths i`; the bus is present once every tile response is. -/
def busCreate (widths : List Nat) (responses : List (Option ReadResponse)) :
    Option (Nat → Option Bool) :=
  if responses.all Option.isSome then
    some (fun i => (responses.getD (locate widths i).1 none).bind
      (fun response => (response.cells[(locate widths i).2]?).bind Cell.value))
  else none

def bankBusA {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank time : Nat) : Option (Nat → Option Bool) :=
  busCreate (chunkWidths c)
    ((List.range (chunkCount c)).map (fun chunk => bankOutputA c initial input bank chunk time))
def bankBusB {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank time : Nat) : Option (Nat → Option Bool) :=
  busCreate (bChunkWidths c)
    ((List.range (chunkCount c)).map (fun chunk => bankOutputB c initial input bank chunk time))
def bankBusSpecA {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank time : Nat) : Option (Nat → Option Bool) :=
  busCreate (chunkWidths c)
    ((List.range (chunkCount c)).map (fun chunk => bankSpecA c initial input bank chunk time))
def bankBusSpecB {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank time : Nat) : Option (Nat → Option Bool) :=
  busCreate (bChunkWidths c)
    ((List.range (chunkCount c)).map (fun chunk => bankSpecB c initial input bank chunk time))

/-- The `mux_zero` constant of an incomplete multiplexer group. -/
def zeroBus : Option (Nat → Option Bool) := some (fun _ => some false)

/-- Port data before `unpack`: bank 0 directly, or `bank_read_mux` over all
banks with the zero-padded radix-16 tree. -/
def portBus (c : Config) (selector : Nat) (banks : Nat → Option (Nat → Option Bool)) :
    Option (Nat → Option Bool) :=
  if multibank c then radixMux zeroBus (bankBits c) selector ((List.range (bankCount c)).map banks)
  else banks 0

/-- `unpack_a` (`permute_a`): output bit `i` is bus bit `offA_k + q` with
`(k, q) = aLaneOf i`; without `permute_a` the bus is the output. -/
def unpackA (c : Config) (bus : Nat → Option Bool) : Nat → Option Bool :=
  if permuteA c then fun i => bus (aChunkOffset c (aLaneOf c i).1 + (aLaneOf c i).2) else bus
def unpackB (c : Config) (bus : Nat → Option Bool) : Nat → Option Bool :=
  if permuteB c then fun j => bus (bChunkOffset c (bLaneOf c j).1 + (bLaneOf c j).2) else bus

/-- MSB-first public word of `width` bits. -/
def msbWord (width : Nat) (bits : Nat → Option Bool) : List (Option Bool) :=
  (List.range width).reverse.map bits

/-- Proof instrumentation. Tile order is the bus_create input order, even
when the final transpose interleaves lanes. A padding constant has no origin. -/
structure ResponseOrigin where
  bank : Nat
  tiles : List ReadResponse
  deriving Repr, DecidableEq

def ResponseOrigin.identities (o : ResponseOrigin) : List ReadIdentity :=
  o.tiles.map ReadResponse.identity

def ResponseOrigin.cell (o : ResponseOrigin) (lane : Nat × Nat) : Option Cell :=
  o.tiles[lane.1]?.bind fun r => r.cells[lane.2]?

def ResponseOrigin.word (o : ResponseOrigin) (width : Nat) (lane : Nat → Nat × Nat) :
    List (Option Bool) := msbWord width (fun i => (o.cell (lane i)).bind Cell.value)

def collectOrigin (c : Config) (bank : Nat) (response : Nat → Option ReadResponse) :
    Option ResponseOrigin :=
  let rs := (List.range (chunkCount c)).map response
  if bank < bankCount c ∧ rs.all Option.isSome then some ⟨bank, rs.filterMap id⟩ else none

def responseOriginA {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (t : Nat) : Option ResponseOrigin :=
  let b := readSelectA c input t
  collectOrigin c b fun k => bankOutputA c initial input b k t

def responseOriginB {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (t : Nat) : Option ResponseOrigin :=
  let b := readSelectB c input t
  collectOrigin c b fun k => bankOutputB c initial input b k t

structure PublicOutput (Metadata : Type) where
  a : Option (List (Option Bool))
  b : Option (List (Option Bool))
  dvalidA : Option Bool
  dvalidB : Option Bool
  misc : Option Metadata

/-- Executable represented circuit (a hand-written interpreter; it does NOT
consume `generatedNodes` or `generatedWires`). -/
def execute {M : Type} (c : Config) (miscZero : M) (initial : InitialMemory)
    (input : Nat → PublicInput M) (time : Nat) : PublicOutput M :=
  { a := (portBus c (readSelectA c input time) (fun bank => bankBusA c initial input bank time)).map
      (fun bus => msbWord (totalWidth c) (unpackA c bus))
    b := (portBus c (readSelectB c input time) (fun bank => bankBusB c initial input bank time)).map
      (fun bus => msbWord (bTotalWidth c) (unpackB c bus))
    dvalidA := if c.asyncA then
      some (clockDelay false c.ramLatency (readTokenA c input) time) else none
    dvalidB := if c.asyncB then
      some (clockDelay false c.ramLatency (readTokenB c input) time) else none
    misc := if c.misc then some (clockDelay miscZero c.ramLatency
      (clockDelay miscZero (miscLatency c) (fun t => (input t).misc)) time) else none }

/-- Event-history specification with closed-form sideband timing. It never
calls `execute`, `run`, `step` or `updateMemory`, but SHARES `ramPins`,
`busCreate`, `portBus` and the lane maps with `execute`. -/
def publicSpec {M : Type} (c : Config) (miscZero : M) (initial : InitialMemory)
    (input : Nat → PublicInput M) (time : Nat) : PublicOutput M :=
  { a := (portBus c (clockDelay 0 (selectorDelayA c)
        (fun t => (input t).addra / 2 ^ aRowBits c % 2 ^ bankBits c) time)
        (fun bank => bankBusSpecA c initial input bank time)).map
      (fun bus => msbWord (totalWidth c) (unpackA c bus))
    b := (portBus c (clockDelay 0 (selectorDelayB c)
        (fun t => (input t).addrb / 2 ^ bRowBits c % 2 ^ bankBits c) time)
        (fun bank => bankBusSpecB c initial input bank time)).map
      (fun bus => msbWord (bTotalWidth c) (unpackB c bus))
    dvalidA := if c.asyncA then some (clockDelay false (validDelayA c) (fun t => (input t).ena) time &&
      clockDelay true c.ramLatency (legalA c input) time) else none
    dvalidB := if c.asyncB then some (clockDelay false (validDelayB c) (fun t => (input t).enb) time &&
      clockDelay true c.ramLatency (legalB c input) time) else none
    misc := if c.misc then some (clockDelay miscZero (miscDelay c) (fun t => (input t).misc) time)
      else none }

theorem bankOutputA_eq_spec {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank chunk time : Nat) :
    bankOutputA c initial input bank chunk time = bankSpecA c initial input bank chunk time :=
  run_outputA_exact _ _ _ _

theorem bankOutputB_eq_spec {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank chunk time : Nat) :
    bankOutputB c initial input bank chunk time = bankSpecB c initial input bank chunk time :=
  run_outputB_exact _ _ _ _

theorem token_delay_closed (L dE : Nat) (en legal : Nat → Bool) (time : Nat) :
    clockDelay false L (fun t => clockDelay false dE en t && legal t) time =
      (clockDelay false (dE + L) en time && clockDelay true L legal time) := by
  by_cases h : time < L
  · have h' : time < dE + L := by omega
    simp [clockDelay, h, h']
  · rw [← clockDelay_comp]
    simp [clockDelay, h]

/-- All public data and sideband outputs, for every time, arbitrary initial
memory and arbitrary input history. -/
theorem execute_eq_publicSpec {M : Type} (c : Config) (miscZero : M) (initial : InitialMemory)
    (input : Nat → PublicInput M) (time : Nat) :
    execute c miscZero initial input time = publicSpec c miscZero initial input time := by
  have hA : (fun bank => bankBusA c initial input bank time) =
      (fun bank => bankBusSpecA c initial input bank time) := by
    funext bank
    simp only [bankBusA, bankBusSpecA, bankOutputA_eq_spec]
  have hB : (fun bank => bankBusB c initial input bank time) =
      (fun bank => bankBusSpecB c initial input bank time) := by
    funext bank
    simp only [bankBusB, bankBusSpecB, bankOutputB_eq_spec]
  have sA : readSelectA c input time = clockDelay 0 (selectorDelayA c)
      (fun t => (input t).addra / 2 ^ aRowBits c % 2 ^ bankBits c) time := by
    simp only [readSelectA, bankSelectA_eq, clockDelay_comp, selectorDelayA]
  have sB : readSelectB c input time = clockDelay 0 (selectorDelayB c)
      (fun t => (input t).addrb / 2 ^ bRowBits c % 2 ^ bankBits c) time := by
    simp only [readSelectB, bankSelectB_eq, clockDelay_comp, selectorDelayB]
  have vA : clockDelay false c.ramLatency (readTokenA c input) time =
      (clockDelay false (validDelayA c) (fun t => (input t).ena) time &&
        clockDelay true c.ramLatency (legalA c input) time) :=
    token_delay_closed _ _ _ _ _
  have vB : clockDelay false c.ramLatency (readTokenB c input) time =
      (clockDelay false (validDelayB c) (fun t => (input t).enb) time &&
        clockDelay true c.ramLatency (legalB c input) time) :=
    token_delay_closed _ _ _ _ _
  have m : clockDelay miscZero c.ramLatency
      (clockDelay miscZero (miscLatency c) (fun t => (input t).misc)) time =
      clockDelay miscZero (miscDelay c) (fun t => (input t).misc) time := by
    rw [clockDelay_comp, miscLatency_add]
  simp only [execute, publicSpec, hA, hB, sA, sB, vA, vB, m]

/-- State of every physical bank/tile and the public contract, for every
width, aspect ratio, data order, delay, enable history and finite prefix. -/
theorem complete_family_contract {M : Type} (c : Config) (miscZero : M) (initial : InitialMemory)
    (input : Nat → PublicInput M) (time : Nat) :
    execute c miscZero initial input time = publicSpec c miscZero initial input time ∧
    ∀ bank chunk,
      StateContract c.ramLatency (initial bank chunk)
        (eventHistory (ramPins c input bank chunk) time) (bankRun c initial input bank chunk time) :=
  ⟨execute_eq_publicSpec c miscZero initial input time, fun _ _ => run_refines_history _ _ _ _⟩

/-- Valid is the read token of `port_valid` (registered EN AND the registered
range flag) delayed by the RAM latency; misc is delayed by `miscDelay`. -/
theorem independent_sideband_timing {M : Type} (c : Config) (miscZero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (time : Nat) :
    (execute c miscZero initial input time).dvalidA =
      (if c.asyncA then some (clockDelay false c.ramLatency (readTokenA c input) time) else none) ∧
    (execute c miscZero initial input time).dvalidB =
      (if c.asyncB then some (clockDelay false c.ramLatency (readTokenB c input) time) else none) ∧
    (execute c miscZero initial input time).misc =
      (if c.misc then some (clockDelay miscZero (miscDelay c)
        (fun t => (input t).misc) time) else none) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [execute_eq_publicSpec]
  simp [publicSpec]

theorem public_port_presence {M : Type} (c : Config) (miscZero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (time : Nat) :
    (execute c miscZero initial input time).dvalidA.isSome = c.asyncA ∧
    (execute c miscZero initial input time).dvalidB.isSome = c.asyncB ∧
    (execute c miscZero initial input time).misc.isSome = c.misc := by
  cases ha : c.asyncA <;> cases hb : c.asyncB <;> cases hm : c.misc <;>
    simp [execute, ha, hb, hm]

/-- Both RAM ports are free running: no RAM read is ever stalled. -/
theorem free_running_ports {M : Type} (c : Config) (input : Nat → PublicInput M)
    (bank chunk time : Nat) :
    (ramPins c input bank chunk time).a.enable = true ∧
    (ramPins c input bank chunk time).b.enable = true := ⟨rfl, rfl⟩

theorem distributed_portB_read_only {M : Type} (c : Config) (h : c.memory = .distributed)
    (input : Nat → PublicInput M) (bank chunk time : Nat) :
    (ramPins c input bank chunk time).b.write = false := by
  simp [ramPins, writeStrobeB, h]

theorem pin_event_identity {M : Type} (c : Config) (input : Nat → PublicInput M)
    (bank chunk time : Nat) :
    (ramPins c input bank chunk time).clock = time ∧
    (ramPins c input bank chunk time).a.addressCycle = portCycle (aAddressDelay c) time ∧
    (ramPins c input bank chunk time).a.dataCycle = portCycle (aDataDelay c) time ∧
    (ramPins c input bank chunk time).b.addressCycle = portCycle (bAddressDelay c) time ∧
    (ramPins c input bank chunk time).b.dataCycle = portCycle (bDataDelay c) time := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Write decode (CASPER-039, CASPER-040) -/

/-- CASPER-040: the strobe of every bank is the qualified write (WE, range,
EN) decoded by the Boolean bank comparison. -/
theorem bank_write_decode {M : Type} (c : Config) (input : Nat → PublicInput M)
    (bank chunk time : Nat) :
    (ramPins c input bank chunk time).a.write =
      (weA c input time && legalA c input time && (!c.asyncA || enA c input time) &&
        (!multibank c || decide (bankSelectA c input time = bank))) ∧
    (ramPins c input bank chunk time).b.write =
      (decide (c.memory = .block) &&
        (weB c input time && legalB c input time && (!c.asyncB || enB c input time) &&
          (!multibank c || decide (bankSelectB c input time = bank)))) := by
  constructor
  · simp only [ramPins, writeStrobeA, qualifiedWriteA, bankWrite]
    cases multibank c <;> simp
  · simp only [ramPins, writeStrobeB, qualifiedWriteB, bankWrite]
    cases hm : c.memory <;> cases multibank c <;> simp

/-- CASPER-040: with WE low no tile of any bank is written. -/
theorem no_write_when_we_low {M : Type} (c : Config) (input : Nat → PublicInput M)
    (time : Nat) :
    (weA c input time = false → ∀ bank chunk, (ramPins c input bank chunk time).a.write = false) ∧
    (weB c input time = false → ∀ bank chunk, (ramPins c input bank chunk time).b.write = false) := by
  refine ⟨fun h bank chunk => ?_, fun h bank chunk => ?_⟩
  · rw [(bank_write_decode c input bank chunk time).1, h]
    simp
  · rw [(bank_write_decode c input bank chunk time).2, h]
    simp

/-- CASPER-040: an enabled write reaches only the bank its selector names. -/
theorem enabled_write_hits_selected_bank_only {M : Type} (c : Config)
    (input : Nat → PublicInput M) (h : multibank c = true) (bank chunk time : Nat) :
    ((ramPins c input bank chunk time).a.write = true → bank = bankSelectA c input time) ∧
    ((ramPins c input bank chunk time).b.write = true → bank = bankSelectB c input time) := by
  constructor
  · intro hw
    rw [(bank_write_decode c input bank chunk time).1, h] at hw
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.2.symm
  · intro hw
    rw [(bank_write_decode c input bank chunk time).2, h] at hw
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.2.2.symm

/-- CASPER-039: on an asynchronous port the registered EN is decoded per bank
by the same comparison (`bankEnable`), for every bank count. -/
theorem bank_enable_decode {M : Type} (c : Config) (input : Nat → PublicInput M)
    (h : multibank c = true) (bank chunk time : Nat) :
    (c.asyncA = true → (ramPins c input bank chunk time).a.write =
      (weA c input time && legalA c input time &&
        bankEnable (bankSelectA c input time) (enA c input time) bank)) ∧
    (c.asyncB = true → c.memory = .block → (ramPins c input bank chunk time).b.write =
      (weB c input time && legalB c input time &&
        bankEnable (bankSelectB c input time) (enB c input time) bank)) := by
  constructor
  · intro ha
    rw [(bank_write_decode c input bank chunk time).1, h, ha]
    simp [bankEnable, Bool.and_assoc]
  · intro hb hm
    rw [(bank_write_decode c input bank chunk time).2, h, hb, hm]
    simp [bankEnable, Bool.and_assoc]

/-! ## Selector and misc timing (CASPER-013, CASPER-078) -/

/-- CASPER-013: the read selector is the bank of the address registered by
the same port's address latency, then delayed by the RAM latency. -/
theorem read_select_aligned_with_address {M : Type} (c : Config) (input : Nat → PublicInput M)
    (time : Nat) :
    readSelectA c input time = clockDelay 0 (aAddressDelay c + c.ramLatency)
      (fun t => (input t).addra / 2 ^ aRowBits c % 2 ^ bankBits c) time ∧
    readSelectB c input time = clockDelay 0 (bAddressDelay c + c.ramLatency)
      (fun t => (input t).addrb / 2 ^ bRowBits c % 2 ^ bankBits c) time := by
  constructor <;> simp only [readSelectA, readSelectB, bankSelectA_eq, bankSelectB_eq, clockDelay_comp]

/-- CASPER-078: with equal address register settings, misc carries exactly the
delay of the read address path of both ports. -/
theorem misc_tracks_read_path {M : Type} (c : Config) (miscZero : M) (initial : InitialMemory)
    (input : Nat → PublicInput M) (h : c.registers.addra = c.registers.addrb) (time : Nat) :
    (execute c miscZero initial input time).misc =
      (if c.misc then some (clockDelay miscZero (selectorDelayA c)
        (fun t => (input t).misc) time) else none) ∧
    selectorDelayA c = selectorDelayB c := by
  refine ⟨?_, ?_⟩
  · rw [(independent_sideband_timing c miscZero initial input time).2.2,
      misc_delay_matches_address_path c h]
    rfl
  · simp [selectorDelayA, selectorDelayB, aAddressDelay, bAddressDelay, h]

/-! ## Valid (CASPER-024, CASPER-077) -/

/-- CASPER-077. Either port can be compared without assumptions about the
peer. The registered in-range trace and EN trace determine its entire valid trace. -/
theorem port_valid_independent_of_bank {M N : Type} (c : Config) (h : c.Legal)
    (miscZero : M) (miscZero' : N) (initial initial' : InitialMemory)
    (input : Nat → PublicInput M) (input' : Nat → PublicInput N) (time : Nat) :
    ((∀ t, (input t).ena = (input' t).ena) →
     (∀ t, ((input t).addra < c.depth ↔ (input' t).addra < c.depth)) →
     (execute c miscZero initial input time).dvalidA =
       (execute c miscZero' initial' input' time).dvalidA) ∧
    ((∀ t, (input t).enb = (input' t).enb) →
     (∀ t, ((input t).addrb < depthB c ↔ (input' t).addrb < depthB c)) →
     (execute c miscZero initial input time).dvalidB =
       (execute c miscZero' initial' input' time).dvalidB) := by
  have hg (x y d : Nat) (hd : 0 < d) (hr : x < d ↔ y < d) :
      relational .greater x (d - 1) = relational .greater y (d - 1) := by
    simp only [relational, decide_eq_decide]
    omega
  have hd : 0 < depthB c := by
    have hp := h.1
    have hr := ratioUp_pos c
    have hl := laneCount_pos c
    have hm := h.2.2.2.2.2.1
    have hle : ratioUp c ≤ c.depth := by
      apply Nat.le_of_not_lt
      intro hf
      rw [Nat.mod_eq_of_lt hf] at hm
      omega
    exact Nat.div_pos (Nat.le_trans hle (Nat.le_mul_of_pos_right _ hl)) hr
  constructor
  · intro hen hrange
    have he := fun t => hg _ _ _ h.1 (hrange t)
    simp only [execute, readTokenA, enA, legalA, clockDelay, hen, he]
  · intro hen hrange
    have he := fun t => hg _ _ _ hd (hrange t)
    simp only [execute, readTokenB, enB, legalB, clockDelay, hen, he]

/-! ## Productive reads -/

def readOnlyEvent (wa wb clock : Nat) : RamPins wa wb :=
  { clock := clock
    a := ⟨0, fun _ => false, false, true, some clock, some clock, some clock, some clock⟩
    b := ⟨0, fun _ => false, false, true, some clock, some clock, some clock, some clock⟩ }

theorem all_enabled_countA (wa wb time : Nat) :
    ((eventHistory (readOnlyEvent wa wb) time).filter (fun e => e.a.enable)).length = time := by
  induction time with
  | zero => rfl
  | succ t ih => simp [eventHistory, readOnlyEvent, ih]

theorem all_enabled_countB (wa wb time : Nat) :
    ((eventHistory (readOnlyEvent wa wb) time).filter (fun e => e.b.enable)).length = time := by
  induction time with
  | zero => rfl
  | succ t ih => simp [eventHistory, readOnlyEvent, ih]

theorem productive_dual_read_witness (wa wb latency : Nat) (hl : 0 < latency)
    (initial : Nat → Cell) (time : Nat) (ht : latency ≤ time) :
    (∃ a, outputA latency (run latency initial (readOnlyEvent wa wb) time)
      (readOnlyEvent wa wb time) = some a) ∧
    (∃ b, outputB latency (run latency initial (readOnlyEvent wa wb) time)
      (readOnlyEvent wa wb time) = some b) := by
  constructor
  · apply portA_service_progress _ hl
    simpa [all_enabled_countA] using ht
  · apply portB_service_progress _ hl
    simpa [all_enabled_countB] using ht

theorem zero_latency_reads_exist {wa wb : Nat} (state : RamState) (event : RamPins wa wb) :
    (outputA 0 state event).isSome = true ∧ (outputB 0 state event).isSome = true := by
  simp [outputA, outputB]

end Casper.BusDualPortRam

namespace Casper.BusDualPortRam
namespace Simulink
open Casper.Simulink Casper.HW

variable (c : Config) (miscTy : Ty)

/-- Only synchronous ports with the same address delay share a read clock. -/
def aligned : Bool := !c.asyncA && !c.asyncB && selectorDelayA c == selectorDelayB c

def inputs : Ports :=
  ⟨{p // p ∈ inputPorts c}, fun p => match p.val with
    | "addra" => unsignedTy (max 1 (ceilLog2 c.depth))
    | "addrb" => unsignedTy (max 1 (ceilLog2 (depthB c)))
    | "dina" => packed (totalWidth c)
    | "dinb" => packed (bTotalWidth c)
    | "misci" => miscTy
    | _ => flagTy, aligned c⟩

def outputs : Ports :=
  ⟨{p // p ∈ outputPorts c}, fun p => match p.val with
    | "A" => packed (totalWidth c)
    | "B" => packed (bTotalWidth c)
    | "misco" => miscTy
    | _ => flagTy, aligned c⟩

def encode (x : Stream (inputs c miscTy)) (t : Nat) : PublicInput Nat :=
  let pin := fun p => if h : p ∈ inputPorts c then ((x t).data ⟨p, h⟩).toNat else 0
  ⟨pin "addra", pin "dina", pin "wea" == 1, pin "addrb", pin "dinb", pin "web" == 1,
    !c.asyncA || pin "ena" == 1, !c.asyncB || pin "enb" == 1, pin "misci"⟩

/-- Read the MSB first, with zero for pending or undefined bits. -/
def bits (word : Option (List (Option Bool))) : Nat :=
  (word.getD []).foldl (fun n b => 2 * n + (b.getD false).toNat) 0

def decode (x : Stream (inputs c miscTy)) (t : Nat) (y : PublicOutput Nat) :
    PortFrame (outputs c miscTy) :=
  ⟨fun i => BitVec.ofNat _ (match i.val with
    | "A" => bits y.a
    | "B" => bits y.b
    | "dvalida" => (y.dvalidA.getD false).toNat
    | "dvalidb" => (y.dvalidB.getD false).toNat
    | _ => y.misc.getD 0), shift (selectorDelayA c) false (pulses x) t⟩

def block (initial : InitialMemory) : SimulinkBlock (inputs c miscTy) (outputs c miscTy) :=
  ⟨fun x t => decode c miscTy x t (execute c 0 initial (encode c miscTy x) t)⟩

theorem spec (initial : InitialMemory) :
    Spec (block c miscTy initial) (fun x t =>
      decode c miscTy x t (publicSpec c 0 initial (encode c miscTy x) t)) := by
  intro x
  funext t
  exact congrArg (decode c miscTy x t) (complete_family_contract c 0 initial _ t).1

theorem sync (initial : InitialMemory) (h : aligned c = true) :
    SyncContract (block c miscTy initial) (selectorDelayA c) := by
  refine ⟨h, h, fun x => ?_⟩
  funext t
  simp only [pulses, PortFrame.sync, block, decode, outputs, inputs, h, Bool.true_and]

end Simulink
end Casper.BusDualPortRam
