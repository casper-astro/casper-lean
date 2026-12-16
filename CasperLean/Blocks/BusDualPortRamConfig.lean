import Std

/-!
# Pinned configuration and generated structure of bus_dual_port_ram

Exact entry: `casper_library_bus/bus_dual_port_ram`, initializer
`casper_library/bus_dual_port_ram_init.m` (drawing version 5) at
`xzackli/mlib_devel@399af2dbf3766648359443b6389f79f72bb1368b`.

The fixed initializer banks the array by `banks = ceil(riv/maxa)` with a
zero-padded final bank, qualifies every write by a registered address range
check, decodes every bank write strobe from Boolean `a=b` comparisons (no
ROM), carries each port's bank selector through that port's own address
latency, forms one read token per asynchronous port (`port_valid`), keeps the
misc tag on the address path whenever both address latencies agree, and
reduces the bank outputs through zero-padded radix-16 multiplexers. Every
validation failure is a source `error(...)`; the layout search can no longer
diverge. Raw parameters keep their invalid cases; `classify` routes each to
the outcome the initializer produces, in source order.
-/

namespace Casper.BusDualPortRam

inductive MemoryKind where
  | distributed | block
  deriving Repr, DecidableEq

inductive Optimization where
  | area | speed
  deriving Repr, DecidableEq

inductive Implementation where
  | core | behavioral
  deriving Repr, DecidableEq

/-- `b_data_order` (drawing version 5). With `word`, a wide-port word is a
whole number of narrow-port words, lowest address in the least-significant
bits; `tile` keeps the legacy per-tile lane split of drawings before the
word packer. -/
inductive DataOrder where
  | word | tile
  deriving Repr, DecidableEq

structure Registers where
  addra : Bool := true
  dina : Bool := true
  wea : Bool := true
  ena : Bool := true
  addrb : Bool := true
  dinb : Bool := true
  web : Bool := true
  enb : Bool := true
  deriving Repr, DecidableEq

structure Implementations where
  addra : Implementation := .behavioral
  dina : Implementation := .behavioral
  wea : Implementation := .behavioral
  ena : Implementation := .behavioral
  addrb : Implementation := .behavioral
  dinb : Implementation := .behavioral
  web : Implementation := .behavioral
  enb : Implementation := .behavioral
  deriving Repr, DecidableEq

/-- Resolved parameters: expanded width and binary-point rows, the
initializer depth `riv` in A words, the integral `max_fanout`, the integral
signed `b_to_a_ratio_bits`, and the persisted `b_data_order`. -/
structure Config where
  widths : List Nat
  binaryPoints : List Int
  depth : Nat
  fanLatency : Int
  ramLatency : Nat
  maxFanout : Nat
  ratioBits : Int
  memory : MemoryKind
  optimization : Optimization
  asyncA : Bool
  asyncB : Bool
  misc : Bool
  registers : Registers
  implementations : Implementations
  bDataOrder : DataOrder
  deriving Repr, DecidableEq

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1
def totalWidth (c : Config) : Nat := c.widths.sum

/-- `ratio = 2^b_to_a_ratio_bits`. A B word holds `ratioUp` A words when the
ratio bits are nonnegative; `laneCount = max(1, 1/ratio)` B words fill one A
word when they are negative. At least one of the two is 1. -/
def ratioUp (c : Config) : Nat := 2 ^ c.ratioBits.toNat
def laneCount (c : Config) : Nat := 2 ^ (-c.ratioBits).toNat

/-- `maxa = 2^17*min(1,ratio)` when port B writes (Block RAM), else `2^16`. -/
def maxA (c : Config) : Nat := if c.memory = .block then 2 ^ 17 / laneCount c else 2 ^ 16
/-- `min_depth = max(2, 2*ratio)` when port B writes, else 16. -/
def minDepth (c : Config) : Nat := if c.memory = .block then max 2 (2 * ratioUp c) else 16
/-- `banks = ceil(riv/maxa)`: a partially filled final bank is kept. -/
def bankCount (c : Config) : Nat := ceilDiv c.depth (maxA c)
def bankBits (c : Config) : Nat := ceilLog2 (bankCount c)
def rowsPerBank (c : Config) : Nat := min c.depth (maxA c)
def aRowBits (c : Config) : Nat := ceilLog2 (rowsPerBank c)
/-- `rows_per_bank/ratio`, the B rows of one bank. -/
def bRowsPerBank (c : Config) : Nat := rowsPerBank c * laneCount c / ratioUp c
def bRowBits (c : Config) : Nat := ceilLog2 (bRowsPerBank c)
def baseBankDepth (c : Config) : Nat := max (rowsPerBank c) (minDepth c)
def aPhysBits (c : Config) : Nat := ceilLog2 (baseBankDepth c)
def bPhysBits (c : Config) : Nat := ceilLog2 (baseBankDepth c * laneCount c / ratioUp c)
/-- Physical depth of every bank in A words: `max(rows_per_bank, min_depth)`,
rounded to a power of two for distributed memory or an asynchronous port. -/
def bankDepth (c : Config) : Nat :=
  if c.memory = .distributed ∨ c.asyncA = true ∨ c.asyncB = true then 2 ^ aPhysBits c
  else baseBankDepth c
/-- `padded = banks*bank_depth > riv`. -/
def padded (c : Config) : Bool := decide (c.depth < bankCount c * bankDepth c)
/-- Port B depth in B words, `riv/ratio`. -/
def depthB (c : Config) : Nat := c.depth * laneCount c / ratioUp c

def signalDelay (c : Config) (registered : Bool) : Nat :=
  if registered then c.fanLatency.toNat else 0
def aAddressDelay (c : Config) : Nat := signalDelay c c.registers.addra
def aDataDelay (c : Config) : Nat := signalDelay c c.registers.dina
def aWriteDelay (c : Config) : Nat := signalDelay c c.registers.wea
def aEnableDelay (c : Config) : Nat := signalDelay c c.registers.ena
def bAddressDelay (c : Config) : Nat := signalDelay c c.registers.addrb
def bDataDelay (c : Config) : Nat := signalDelay c c.registers.dinb
def bWriteDelay (c : Config) : Nat := signalDelay c c.registers.web
def bEnableDelay (c : Config) : Nat := signalDelay c c.registers.enb
/-- `bank_a` is delayed by `addra_latency`, then `damsbs` by `bram_latency`. -/
def selectorDelayA (c : Config) : Nat := aAddressDelay c + c.ramLatency
/-- `bank_b` is delayed by `addrb_latency`, then `dbmsbs` by `bram_latency`. -/
def selectorDelayB (c : Config) : Nat := bAddressDelay c + c.ramLatency
/-- `misc_latency`: the address latency when both ports' address latencies
agree, otherwise the legacy `fan_latency`; then `dmisc1` adds `bram_latency`. -/
def miscLatency (c : Config) : Nat :=
  if aAddressDelay c = bAddressDelay c then aAddressDelay c else c.fanLatency.toNat
def miscDelay (c : Config) : Nat :=
  (if aAddressDelay c = bAddressDelay c then aAddressDelay c else c.fanLatency.toNat) + c.ramLatency
/-- `read_en_a` delays `ena` by `ena_latency`; `dena` delays the token by `bram_latency`. -/
def validDelayA (c : Config) : Nat := aEnableDelay c + c.ramLatency
def validDelayB (c : Config) : Nat := bEnableDelay c + c.ramLatency
def retiming : Implementation → Bool | .core => false | .behavioral => true

theorem signal_delay_cases (c : Config) (r : Bool) :
    signalDelay c r = 0 ∨ signalDelay c r = c.fanLatency.toNat := by
  cases r <;> simp [signalDelay]

/-- CASPER-013: each port's bank selector follows its own address path. -/
theorem selector_delay_per_port (c : Config) :
    selectorDelayA c = aAddressDelay c + c.ramLatency ∧
      selectorDelayB c = bAddressDelay c + c.ramLatency := ⟨rfl, rfl⟩

theorem miscLatency_add (c : Config) : miscDelay c = miscLatency c + c.ramLatency := rfl

/-- CASPER-078: with equal address register settings the misc tag tracks the
address path, so it stays aligned with both reads. -/
theorem misc_delay_matches_address_path (c : Config) (h : c.registers.addra = c.registers.addrb) :
    miscDelay c = aAddressDelay c + c.ramLatency := by
  simp [miscDelay, aAddressDelay, bAddressDelay, h]

/-- Unequal address delays keep the legacy `fan_latency` timing of the tag. -/
theorem misc_delay_asymmetric_legacy (c : Config) (h : aAddressDelay c ≠ bAddressDelay c) :
    miscDelay c = c.fanLatency.toNat + c.ramLatency := by
  simp [miscDelay, h]

/-- Per-bank write strobe of `bank_write_controls`: the qualified write AND
the `a=b` comparison of the registered selector with the bank's constant. -/
def bankWrite (sel : Nat) (we : Bool) (bank : Nat) : Bool := we && decide (sel = bank)
/-- The enable term of the same AND, decoded per bank. -/
def bankEnable (sel : Nat) (en : Bool) (bank : Nat) : Bool := en && decide (sel = bank)

theorem bankWrite_low (sel bank : Nat) : bankWrite sel false bank = false := rfl
theorem bankWrite_selected (sel : Nat) (we : Bool) : bankWrite sel we sel = we := by
  simp [bankWrite]
theorem bankWrite_other (sel bank : Nat) (we : Bool) (h : sel ≠ bank) :
    bankWrite sel we bank = false := by
  simp [bankWrite, h]

theorem countP_range_eq (n sel : Nat) :
    (List.range n).countP (fun bank => decide (sel = bank)) = if sel < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases hs : sel = n
    · subst hs; simp
    · by_cases hl : sel < n
      · have : sel < n + 1 := by omega
        simp [hs, hl, this]
      · have : ¬ sel < n + 1 := by omega
        simp [hs, hl, this]

/-- CASPER-347 (structure shared with the PFB RAMs): the Boolean decode is
defined for every bank count and selector. It writes exactly the selected
bank when the qualified write is high and the selector names a bank, and no
bank otherwise; an unused selector code writes nothing. -/
theorem decode_defined_for_every_bank_count (banks sel : Nat) (we : Bool) :
    (List.range banks).countP (bankWrite sel we) =
      if we = true ∧ sel < banks then 1 else 0 := by
  cases we
  · simp [bankWrite]
  · have hf : bankWrite sel true = fun bank => decide (sel = bank) := by
      funext bank
      simp [bankWrite]
    rw [hf, countP_range_eq]
    simp

theorem bankEnable_eq_bankWrite (sel : Nat) (en : Bool) (bank : Nat) :
    bankEnable sel en bank = bankWrite sel en bank := rfl

def inputPorts (c : Config) : List String :=
  ["addra", "dina", "wea", "addrb"] ++
  (if c.memory = .block then ["dinb", "web"] else []) ++
  (if c.asyncA then ["ena"] else []) ++ (if c.asyncB then ["enb"] else []) ++
  (if c.misc then ["misci"] else [])
def outputPorts (c : Config) : List String :=
  ["A", "B"] ++ (if c.asyncA then ["dvalida"] else []) ++
  (if c.asyncB then ["dvalidb"] else []) ++ (if c.misc then ["misco"] else [])

theorem port_counts (c : Config) :
    (inputPorts c).length = 4 + (if c.memory = .block then 2 else 0) +
      (if c.asyncA then 1 else 0) + (if c.asyncB then 1 else 0) + (if c.misc then 1 else 0) ∧
    (outputPorts c).length = 2 + (if c.asyncA then 1 else 0) +
      (if c.asyncB then 1 else 0) + (if c.misc then 1 else 0) := by
  cases hm : c.memory <;> cases ha : c.asyncA <;> cases hb : c.asyncB <;>
    cases hx : c.misc <;> simp [inputPorts, outputPorts, hm, ha, hb, hx]

/-! ## Layout search (`bus_dual_port_ram_init.m`, the candidate loop) -/

def initialWordSize (rows : Nat) (optimization : Optimization) : Nat :=
  match optimization with
  | .area => if 4096 ≤ rows then 9 else if 2048 ≤ rows then 18 else 36
  | .speed => if 32768 ≤ rows then 1 else if 16384 ≤ rows then 2 else
      if 8192 ≤ rows then 4 else if 4096 ≤ rows then 9 else
      if 2048 ≤ rows then 18 else 36

def baseCandidates (rows : Nat) (optimization : Optimization) : List Nat :=
  [1, 2, 4, 9, 18, 36].filter (fun w => initialWordSize rows optimization ≤ w)

/-- `max(lane_count, floor(c/lane_count)*lane_count)`. -/
def alignCandidate (lanes w : Nat) : Nat := max lanes (w / lanes * lanes)

/-- MATLAB `unique` of the aligned candidates. The aligned list is already
ascending (`alignCandidate` is monotone), so `unique` removes adjacent
repetitions. -/
def dedupAdjacent : List Nat → List Nat
  | [] => []
  | x :: rest =>
    match rest with
    | [] => [x]
    | y :: _ => if x = y then dedupAdjacent rest else x :: dedupAdjacent rest

def layoutCandidates (rows lanes : Nat) (optimization : Optimization) : List Nat :=
  dedupAdjacent ((baseCandidates rows optimization).map (alignCandidate lanes))

/-- One loop iteration's acceptance test, with the source's drawing
constants (`bram_d = 55`, `maxy = 2^15`, `bank_top = 8000`, `tile_rows = 128`,
`tile_pitch = 220`, `stride = 95`, `bus_expand_d = 10`, `yinc = 40`). -/
def layoutFits (total maxFanout banks w : Nat) : Bool :=
  let ctiv := ceilDiv total w
  let replication := ceilDiv ctiv maxFanout
  let span := max ctiv replication
  let bankWidth := 560 + 220 * ((span - 1) / 128)
  let inputPorts := 2 * ctiv + 6 * replication
  let spacing := min 10 (max 1 (4096 / inputPorts))
  let bankHeight := 20 + max (max (400 + spacing * inputPorts) (40 + 95 * min 128 span))
    (2 * (10 * ctiv + 40))
  decide (ctiv * 55 ≤ 32768) && decide (banks ≤ (24767 / bankHeight) * (32317 / bankWidth))

/-- The loop's result: the first accepted candidate, or `none` when the last
candidate is rejected (the source then raises `layoutInfeasible`). -/
def layoutWordSize? (c : Config) : Option Nat :=
  (layoutCandidates (rowsPerBank c) (laneCount c) c.optimization).find?
    (fun w => layoutFits (totalWidth c) c.maxFanout (bankCount c) w)

def wordSize (c : Config) : Nat := (layoutWordSize? c).getD 36
def splitWidths (bits w : Nat) : List Nat :=
  (if bits % w = 0 then [] else [bits % w]) ++ List.replicate (bits / w) w
/-- `outputWidth`: the MSB-first A widths of the physical tiles. -/
def chunkWidths (c : Config) : List Nat := splitWidths (totalWidth c) (wordSize c)
def chunkCount (c : Config) : Nat := ceilDiv (totalWidth c) (wordSize c)
def replicaCount (c : Config) : Nat := ceilDiv (chunkCount c) c.maxFanout
def replicaFor (c : Config) (chunk : Nat) : Nat := chunk % replicaCount c
/-- B width of one A tile width (`outputWidth*ratio`). -/
def scaleB (c : Config) (w : Nat) : Nat := w * ratioUp c / laneCount c
def bChunkWidths (c : Config) : List Nat := (chunkWidths c).map (scaleB c)
def bTotalWidth (c : Config) : Nat := scaleB c (totalWidth c)

/-- `permute_a = word_order && ratio < 1`, `permute_b = word_order && ratio > 1`,
where `word_order = strcmp(b_data_order,'word') && ctiv > 1`. -/
def permuteA (c : Config) : Bool :=
  decide (c.bDataOrder = .word) && decide (1 < chunkCount c) && decide (c.ratioBits < 0)
def permuteB (c : Config) : Bool :=
  decide (c.bDataOrder = .word) && decide (1 < chunkCount c) && decide (0 < c.ratioBits)

/-- Shape of the `doubles2unsigned` result: the helper always ends with
`result = 0` and a `[riv, ceil(sum(n_bits)/max_word_size)]` array. -/
def translationShape (c : Config) : Nat × Nat := (c.depth, ceilDiv (totalWidth c) (wordSize c))

theorem translation_shape_exact (c : Config) : translationShape c = (c.depth, chunkCount c) := rfl

/-! ## Raw parameters and classification -/

/-- Every `error(...)` the initializer (or a helper it calls) can raise, in
source order. `invalidDataOrder` is raised by `saved_b_data_order` before
`same_state`; `helperColumnMismatch` inside `doubles2unsigned`. -/
inductive SourceError where
  | invalidDataOrder | emptyInit | outerColumnMismatch | nonIntegerFanout | nonIntegerRatio
  | ratioOutOfRange | distributedWidthMismatch | fractionalBRows | wordSplit
  | layoutInfeasible | negativeLaneWidth | helperColumnMismatch | unsupportedFixedPointFormat | translationFailed
  deriving Repr, DecidableEq

/-- Inputs whose MATLAB/vendor meaning the model does not represent. A
negative delay reaching an `xbsIndex_r4/Delay` block is a vendor boundary;
negative replicate latencies are exactly zero (`bus_replicate_init` draws no
stage) and are represented. -/
inductive ModelBoundary where
  | rawExpression | nonRowParameters | negativeRamLatency | negativeDirectDelay
  deriving Repr, DecidableEq

/-- The order string after `saved_b_data_order` resolved the explicit init
argument, the persisted drawing state or the legacy-layout inference. -/
inductive RawDataOrder where
  | word | tile | other
  deriving Repr, DecidableEq

/-- Resolved scalar/row MATLAB inputs. `max_fanout` is the rational
`fanoutNum/fanoutDen` and `b_to_a_ratio_bits` is `ratioBitsNum/ratioBitsDen`;
a zero denominator stands for a non-finite value. -/
structure RawConfig where
  widths : List Int
  binaryPoints : List Int
  widthRows : Nat := 1
  binaryPointRows : Nat := 1
  depth : Nat
  initColumns : Nat
  fanLatency : Int
  ramLatency : Int
  fanoutNum : Int
  fanoutDen : Nat := 1
  ratioBitsNum : Int
  ratioBitsDen : Nat := 1
  memory : MemoryKind
  optimization : Optimization
  asyncA : Bool
  asyncB : Bool
  misc : Bool
  registers : Registers
  implementations : Implementations
  bDataOrder : RawDataOrder := .word
  /-- Boundary for subsequent parameter evaluation and numeric resolution.
  A successful same_state return bypasses this work in the initializer. -/
  expressionsResolved : Bool := true
  /-- The helper actually returned true after its own checks. -/
  cachedSameState : Bool := false
  deriving Repr, DecidableEq

inductive Classification where
  | cached | empty
  | sourceError (error : SourceError)
  | boundary (reason : ModelBoundary)
  | resolved (config : Config)
  deriving Repr, DecidableEq

/-- `if cnb == 1, n_bits = repmat(n_bits, 1, civ); ...`. -/
def expandScalar (values : List Int) (columns : Nat) : List Int :=
  if values.length = 1 then List.replicate columns (values.headD 0) else values

def rawRatioBits (r : RawConfig) : Int := r.ratioBitsNum / (r.ratioBitsDen : Int)
def resolvedDataOrder : RawDataOrder → DataOrder | .tile => .tile | _ => .word

def resolvedConfig (r : RawConfig) : Config where
  widths := (expandScalar r.widths r.initColumns).map Int.toNat
  binaryPoints := expandScalar r.binaryPoints r.initColumns
  depth := r.depth
  fanLatency := r.fanLatency
  ramLatency := r.ramLatency.toNat
  maxFanout := r.fanoutNum.toNat / r.fanoutDen
  ratioBits := rawRatioBits r
  memory := r.memory
  optimization := r.optimization
  asyncA := r.asyncA
  asyncB := r.asyncB
  misc := r.misc
  registers := r.registers
  implementations := r.implementations
  bDataOrder := resolvedDataOrder r.bDataOrder

/-- Does a negative `fan_latency` reach an `xbsIndex_r4/Delay` block? Those
are `ddina`, `ddinb`, the `invalid_addr_d` range registers, `bank_a`/`bank_b`,
`read_en_a`/`read_en_b` and `dmisc0`. -/
def negativeDelayReached (c : Config) : Bool :=
  c.registers.dina || (decide (c.memory = .block) && c.registers.dinb) || c.registers.addra ||
  (c.registers.addrb &&
    (decide (1 < bankCount c) || decide (c.memory = .block) || c.asyncB || padded c)) ||
  (c.asyncA && c.registers.ena) || (c.asyncB && c.registers.enb) ||
  (c.misc && (c.registers.addra || c.registers.addrb))

/-- The PR-02 translation helper only accepts exactly addressable bit offsets.
The guard on the total is strict even at the exactly representable 2^53. -/
def unsupportedFormat (bits : Nat) (points : List Int) : Bool :=
  decide (2^53 ≤ bits) || points.any (fun p => decide (2^53 ≤ p.natAbs))

theorem supported_format_iff (bits : Nat) (points : List Int) :
    unsupportedFormat bits points = false ↔
    bits < 2^53 ∧ ∀ p ∈ points, p.natAbs < 2^53 := by
  simp [unsupportedFormat, List.any_eq_false]

/-- A negative lane cannot reach a drawing. The dual-port initializer first
tests the *signed* total for a legal split and a fitting layout. Only then
does the translation helper require nonnegative individual widths. -/
def negativeWidthError (r : RawConfig) : SourceError :=
  let bits := (expandScalar r.widths r.initColumns).sum.toNat
  let c := resolvedConfig r
  if bits = 0 ∨ bits % laneCount c ≠ 0 then .wordSplit
  else if layoutWordSize? { c with widths := [bits] } = none then .layoutInfeasible
  else .negativeLaneWidth

def classify (r : RawConfig) : Classification :=
  if r.bDataOrder = .other then .sourceError .invalidDataOrder else
  if r.cachedSameState then .cached else
  if !r.expressionsResolved then .boundary .rawExpression else
  if r.widths.head? = some 0 then .empty else
  if r.widths = [] ∨ r.depth = 0 ∨ r.initColumns = 0 then .sourceError .emptyInit else
  if r.widths.length ≠ 1 ∧ r.binaryPoints.length ≠ 1 ∧
      (r.initColumns ≠ r.widths.length ∨ r.initColumns ≠ r.binaryPoints.length)
    then .sourceError .outerColumnMismatch else
  if r.fanoutDen = 0 ∨ r.fanoutNum < r.fanoutDen ∨ r.fanoutNum.toNat % r.fanoutDen ≠ 0
    then .sourceError .nonIntegerFanout else
  if r.ratioBitsDen = 0 ∨ r.ratioBitsNum % (r.ratioBitsDen : Int) ≠ 0
    then .sourceError .nonIntegerRatio else
  if r.memory = .block ∧ 5 < (rawRatioBits r).natAbs then .sourceError .ratioOutOfRange else
  if r.memory = .distributed ∧ rawRatioBits r ≠ 0 then .sourceError .distributedWidthMismatch else
  if r.depth % 2 ^ (rawRatioBits r).toNat ≠ 0 then .sourceError .fractionalBRows else
  if r.widthRows ≠ 1 ∨ r.binaryPointRows ≠ 1 then .boundary .nonRowParameters else
  if r.widths.any (fun w => w < 0) then .sourceError (negativeWidthError r) else
  if totalWidth (resolvedConfig r) = 0 ∨
      totalWidth (resolvedConfig r) % laneCount (resolvedConfig r) ≠ 0
    then .sourceError .wordSplit else
  if layoutWordSize? (resolvedConfig r) = none then .sourceError .layoutInfeasible else
  if r.widths.length ≠ r.binaryPoints.length then .sourceError .helperColumnMismatch else
  if unsupportedFormat (totalWidth (resolvedConfig r)) r.binaryPoints then
    .sourceError .unsupportedFixedPointFormat else
  if translationShape (resolvedConfig r) ≠
      ((resolvedConfig r).depth, chunkCount (resolvedConfig r))
    then .sourceError .translationFailed else
  if r.ramLatency < 0 then .boundary .negativeRamLatency else
  if r.fanLatency < 0 ∧ negativeDelayReached (resolvedConfig r) = true
    then .boundary .negativeDirectDelay else
  .resolved (resolvedConfig r)

/-- The resolved domain established by the ordered source checks. -/
def Config.Legal (c : Config) : Prop :=
  1 ≤ c.depth ∧ c.widths.length = c.binaryPoints.length ∧ 0 < c.maxFanout ∧
  (c.memory = .block → c.ratioBits.natAbs ≤ 5) ∧
  (c.memory = .distributed → c.ratioBits = 0) ∧
  c.depth % ratioUp c = 0 ∧
  0 < totalWidth c ∧ totalWidth c % laneCount c = 0 ∧
  (layoutWordSize? c).isSome = true ∧
  (c.fanLatency < 0 → negativeDelayReached c = false)

theorem expandScalar_length_congr (left right : List Int) (columns : Nat)
    (h : left.length = right.length) :
    (expandScalar left columns).length = (expandScalar right columns).length := by
  unfold expandScalar
  rw [h]
  split <;> simp_all

/-- Every resolved frontend outcome satisfies the complete resolved-domain
predicate; it is derived from the ordered checks, not assumed. -/
theorem classify_resolved_checked (r : RawConfig) (c : Config)
    (h : classify r = .resolved c) :
    c.Legal ∧ totalWidth c < 2^53 ∧ ∀ p ∈ r.binaryPoints, p.natAbs < 2^53 := by
  unfold classify at h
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
  by_cases h8 : r.memory = .block ∧ 5 < (rawRatioBits r).natAbs
  · rw [ite_eq_left h8] at h; cases h
  rw [ite_eq_right h8] at h
  by_cases h9 : r.memory = .distributed ∧ rawRatioBits r ≠ 0
  · rw [ite_eq_left h9] at h; cases h
  rw [ite_eq_right h9] at h
  by_cases h10 : r.depth % 2 ^ (rawRatioBits r).toNat ≠ 0
  · rw [ite_eq_left h10] at h; cases h
  rw [ite_eq_right h10] at h
  by_cases h11 : r.widthRows ≠ 1 ∨ r.binaryPointRows ≠ 1
  · rw [ite_eq_left h11] at h; cases h
  rw [ite_eq_right h11] at h
  by_cases h12 : r.widths.any (fun w => w < 0) = true
  · rw [ite_eq_left h12] at h; cases h
  rw [ite_eq_right h12] at h
  by_cases h13 : totalWidth (resolvedConfig r) = 0 ∨
      totalWidth (resolvedConfig r) % laneCount (resolvedConfig r) ≠ 0
  · rw [ite_eq_left h13] at h; cases h
  rw [ite_eq_right h13] at h
  by_cases h14 : layoutWordSize? (resolvedConfig r) = none
  · rw [ite_eq_left h14] at h; cases h
  rw [ite_eq_right h14] at h
  by_cases h15 : r.widths.length ≠ r.binaryPoints.length
  · rw [ite_eq_left h15] at h; cases h
  rw [ite_eq_right h15] at h
  by_cases hfmt : unsupportedFormat (totalWidth (resolvedConfig r)) r.binaryPoints = true
  · rw [ite_eq_left hfmt] at h; cases h
  rw [ite_eq_right hfmt] at h
  rw [ite_eq_right (by simp [translation_shape_exact])] at h
  by_cases h16 : r.ramLatency < 0
  · rw [ite_eq_left h16] at h; cases h
  rw [ite_eq_right h16] at h
  by_cases h17 : r.fanLatency < 0 ∧ negativeDelayReached (resolvedConfig r) = true
  · rw [ite_eq_left h17] at h; cases h
  rw [ite_eq_right h17] at h
  cases h
  refine ⟨?_, (supported_format_iff _ _).mp (by simpa using hfmt)⟩
  have hlen : r.widths.length = r.binaryPoints.length := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 1 ≤ r.depth
    omega
  · change ((expandScalar r.widths r.initColumns).map Int.toNat).length =
      (expandScalar r.binaryPoints r.initColumns).length
    simpa only [List.length_map] using
      expandScalar_length_congr r.widths r.binaryPoints r.initColumns hlen
  · change 0 < r.fanoutNum.toNat / r.fanoutDen
    apply Nat.div_pos _ (by omega)
    omega
  · intro hb
    have := h8
    simp only [not_and, Nat.not_lt] at this
    exact this hb
  · intro hd
    have := h9
    simp only [not_and, Classical.not_not] at this
    exact this hd
  · change r.depth % 2 ^ (rawRatioBits r).toNat = 0
    omega
  · omega
  · omega
  · cases hs : layoutWordSize? (resolvedConfig r) with
    | none => exact absurd hs h14
    | some w => rfl
  · intro hn
    cases hd : negativeDelayReached (resolvedConfig r)
    · rfl
    · exact absurd ⟨hn, hd⟩ h17

theorem classify_resolved_legal (r : RawConfig) (c : Config)
    (h : classify r = .resolved c) : c.Legal := (classify_resolved_checked r c h).1

/-- Exhaustive raw-family partition. No divergence outcome exists: every
input is cached, empty, a source error, an explicit model boundary, or a
resolved circuit satisfying the full legality predicate. -/
theorem configuration_coverage (r : RawConfig) :
    classify r = .cached ∨ classify r = .empty ∨
    (∃ error, classify r = .sourceError error) ∨
    (∃ reason, classify r = .boundary reason) ∨
    (∃ c, classify r = .resolved c ∧ c.Legal) := by
  cases h : classify r with
  | cached => exact Or.inl rfl
  | empty => exact Or.inr (Or.inl rfl)
  | sourceError error => exact Or.inr (Or.inr (Or.inl ⟨error, rfl⟩))
  | boundary reason => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨reason, rfl⟩)))
  | resolved c =>
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl, classify_resolved_legal r c h⟩)))

def noRegisters : Registers := ⟨false, false, false, false, false, false, false, false⟩
def coreImplementations : Implementations := ⟨.core, .core, .core, .core, .core, .core, .core, .core⟩

/-- The initializer's `defaults` cell array (`b_data_order` resolves to
`word` for a fresh instance). -/
def initializerDefaults : Config where
  widths := List.replicate 8 10
  binaryPoints := List.replicate 8 0
  depth := 8192
  fanLatency := 1
  ramLatency := 1
  maxFanout := 3
  ratioBits := 0
  memory := .block
  optimization := .speed
  asyncA := false
  asyncB := true
  misc := false
  registers := {}
  implementations := {}
  bDataOrder := .word

def rawInitializerDefaults : RawConfig where
  widths := List.replicate 8 10
  binaryPoints := List.replicate 8 0
  depth := 8192
  initColumns := 8
  fanLatency := 1
  ramLatency := 1
  fanoutNum := 3
  ratioBitsNum := 0
  memory := .block
  optimization := .speed
  asyncA := false
  asyncB := true
  misc := false
  registers := {}
  implementations := {}

/-- The library mask: a zero first width, so the block draws empty. -/
def rawMaskDefaults : RawConfig where
  widths := [0]
  binaryPoints := [17]
  depth := 4096
  initColumns := 1
  fanLatency := 1
  ramLatency := 2
  fanoutNum := 4
  ratioBitsNum := 0
  memory := .block
  optimization := .area
  asyncA := false
  asyncB := false
  misc := false
  registers := noRegisters
  implementations := coreImplementations

theorem raw_defaults_resolve : classify rawInitializerDefaults = .resolved initializerDefaults := by
  decide
theorem mask_is_empty : classify rawMaskDefaults = .empty := by decide

theorem default_interfaces :
    inputPorts initializerDefaults = ["addra", "dina", "wea", "addrb", "dinb", "web", "enb"] ∧
    outputPorts initializerDefaults = ["A", "B", "dvalidb"] := by decide

theorem zero_sentinel_all_remaining_parameters (r : RawConfig) (rest : List Int) :
    classify { r with widths := 0 :: rest, bDataOrder := .word, expressionsResolved := true, cachedSameState := false } = .empty := by
  simp [classify]

theorem unchanged_state_precedes_regeneration (r : RawConfig) (h : r.bDataOrder ≠ .other) :
    classify { r with cachedSameState := true } = .cached := by
  simp [classify, h]

/-- `saved_b_data_order` runs before `same_state`: an invalid order string
fails even when the drawing state is unchanged. -/
theorem data_order_precedes_cache (r : RawConfig) :
    classify { r with bDataOrder := .other } = .sourceError .invalidDataOrder := by
  simp [classify]

theorem zero_sentinel_precedes_shape_and_latency_errors :
    classify { rawMaskDefaults with binaryPoints := [], ramLatency := -7, fanoutNum := 0, depth := 0 } = .empty := by decide

theorem empty_init_errors :
    classify { rawMaskDefaults with widths := [] } = .sourceError .emptyInit ∧
    classify { rawInitializerDefaults with depth := 0 } = .sourceError .emptyInit := by decide

theorem dimension_validation_order :
    classify { rawInitializerDefaults with widths := [8, 8], binaryPoints := [0, 0, 0], initColumns := 4 } = .sourceError .outerColumnMismatch ∧
    classify { rawInitializerDefaults with widths := [8], binaryPoints := [0, 0], initColumns := 2 } = .sourceError .helperColumnMismatch := by decide

theorem exact_offset_examples :
    classify { rawInitializerDefaults with widths := [1], binaryPoints := [2^53], initColumns := 1 } =
      .sourceError .unsupportedFixedPointFormat ∧
    classify { rawInitializerDefaults with widths := [1], binaryPoints := [-(2^53)], initColumns := 1 } =
      .sourceError .unsupportedFixedPointFormat ∧
    classify { rawInitializerDefaults with widths := [1], binaryPoints := [2^53-1], initColumns := 1 } =
      .resolved (resolvedConfig { rawInitializerDefaults with widths := [1], binaryPoints := [2^53-1], initColumns := 1 }) ∧
    classify { rawInitializerDefaults with widths := [21421], binaryPoints := [2^53], initColumns := 1 } =
      .sourceError .layoutInfeasible ∧
    classify { rawInitializerDefaults with widths := [-1], binaryPoints := [0], initColumns := 1 } =
      .sourceError .wordSplit ∧
    classify { rawInitializerDefaults with widths := [3,-1], binaryPoints := [0,0], initColumns := 2 } =
      .sourceError .negativeLaneWidth := by decide

/-- Fanout must be a finite positive integer and the ratio bits a finite
integer; a negative ratio within range is supported. -/
theorem fanout_and_ratio_validation :
    classify { rawInitializerDefaults with fanoutNum := 3, fanoutDen := 2 } =
      .sourceError .nonIntegerFanout ∧
    classify { rawInitializerDefaults with fanoutNum := 0 } = .sourceError .nonIntegerFanout ∧
    classify { rawInitializerDefaults with fanoutDen := 0 } = .sourceError .nonIntegerFanout ∧
    classify { rawInitializerDefaults with ratioBitsNum := 1, ratioBitsDen := 2 } =
      .sourceError .nonIntegerRatio ∧
    classify { rawInitializerDefaults with ratioBitsNum := 6 } = .sourceError .ratioOutOfRange ∧
    classify { rawInitializerDefaults with ratioBitsNum := -6 } = .sourceError .ratioOutOfRange ∧
    classify { rawInitializerDefaults with memory := .distributed, ratioBitsNum := 1 } =
      .sourceError .distributedWidthMismatch := by decide

theorem negative_ratio_supported :
    classify { rawInitializerDefaults with widths := [8], binaryPoints := [-3], initColumns := 1, depth := 16, ratioBitsNum := -1 } =
      .resolved { initializerDefaults with widths := [8], binaryPoints := [-3], depth := 16, ratioBits := -1 } := by decide

theorem b_rows_and_word_split_validation :
    classify { rawInitializerDefaults with depth := 6, ratioBitsNum := 2 } =
      .sourceError .fractionalBRows ∧
    classify { rawInitializerDefaults with widths := [7], binaryPoints := [0], initColumns := 1, ratioBitsNum := -1 } = .sourceError .wordSplit := by decide

theorem negative_unused_fan_latency_supported :
    classify { rawInitializerDefaults with fanLatency := -3, registers := noRegisters } =
      .resolved { initializerDefaults with fanLatency := -3, registers := noRegisters } := by decide

theorem negative_direct_delay_boundary :
    classify { rawInitializerDefaults with fanLatency := -3 } = .boundary .negativeDirectDelay ∧
    classify { rawInitializerDefaults with ramLatency := -1 } = .boundary .negativeRamLatency := by
  decide

/-- CASPER-188: one-row memories resolve on both memory kinds, and both port
addresses then have no row bits (the RAM address is the constant zero). -/
theorem depth_one_port_ready :
    classify { rawInitializerDefaults with depth := 1 } =
      .resolved { initializerDefaults with depth := 1 } ∧
    classify { rawInitializerDefaults with depth := 1, memory := .distributed } =
      .resolved { initializerDefaults with depth := 1, memory := .distributed } ∧
    aRowBits { initializerDefaults with depth := 1 } = 0 ∧
    bRowBits { initializerDefaults with depth := 1 } = 0 := by decide

/-- CASPER-240: a depth one row past a bank boundary resolves to
`ceil(riv/maxa)` banks with a zero-padded final bank. -/
theorem partial_final_bank_examples :
    classify { rawInitializerDefaults with depth := 131073 } =
      .resolved { initializerDefaults with depth := 131073 } ∧
    bankCount { initializerDefaults with depth := 131073 } = 2 ∧
    padded { initializerDefaults with depth := 131073 } = true ∧
    classify { rawInitializerDefaults with depth := 393217 } =
      .resolved { initializerDefaults with depth := 393217 } ∧
    bankCount { initializerDefaults with depth := 393217 } = 4 := by decide

theorem all_memory_enable_modes_have_resolved_witness (memory : MemoryKind) (a b : Bool) :
    classify { rawInitializerDefaults with memory := memory, asyncA := a, asyncB := b } =
      .resolved { initializerDefaults with memory := memory, asyncA := a, asyncB := b } := by
  cases memory <;> cases a <;> cases b <;> decide

/-- The RAMs are free running, so zero RAM latency is supported with enables. -/
theorem zero_latency_with_enables_supported :
    classify { rawInitializerDefaults with asyncA := true, ramLatency := 0 } =
      .resolved { initializerDefaults with asyncA := true, ramLatency := 0 } := by decide

theorem multibank_mode_witnesses :
    bankCount { initializerDefaults with depth := 262144 } = 2 ∧
    bankCount { initializerDefaults with depth := 393216 } = 3 ∧
    bankCount { initializerDefaults with depth := 524288 } = 4 ∧
    bankCount { initializerDefaults with depth := 2228224 } = 17 ∧
    classify { rawInitializerDefaults with depth := 393216 } =
      .resolved { initializerDefaults with depth := 393216 } := by decide

/-! ## Layout totality (CASPER-330) -/

/-- CASPER-330: the fixed loop is a bounded search. It returns the first
candidate that fits, or reports that no candidate fits (the source raises
`layoutInfeasible`); no width makes it repeat. -/
theorem layout_search_total (c : Config) :
    (∃ w, layoutWordSize? c = some w ∧
      w ∈ layoutCandidates (rowsPerBank c) (laneCount c) c.optimization ∧
      layoutFits (totalWidth c) c.maxFanout (bankCount c) w = true) ∨
    (layoutWordSize? c = none ∧
      ∀ w ∈ layoutCandidates (rowsPerBank c) (laneCount c) c.optimization,
        layoutFits (totalWidth c) c.maxFanout (bankCount c) w = false) := by
  cases h : layoutWordSize? c with
  | some w =>
    left
    refine ⟨w, rfl, List.mem_of_find?_eq_some h, ?_⟩
    exact List.find?_some h
  | none =>
    right
    refine ⟨rfl, ?_⟩
    intro w hw
    have hn := List.find?_eq_none.mp h w hw
    simpa using hn

/-- No divergence outcome remains: a resolved configuration always carries a
layout the bounded search accepted, and every other input is cached, empty,
a source error or an explicit model boundary. -/
theorem classify_never_nonterminating (r : RawConfig) :
    (∃ c, classify r = .resolved c ∧ (layoutWordSize? c).isSome = true) ∨
    classify r = .cached ∨ classify r = .empty ∨
    (∃ e, classify r = .sourceError e) ∨ (∃ b, classify r = .boundary b) := by
  rcases configuration_coverage r with h | h | h | h | ⟨c, h, hl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inl ⟨c, h, hl.2.2.2.2.2.2.2.2.1⟩

/-- The width that made the a56efef5 loop repeat forever at 36-bit tiles is
now the source error `layoutInfeasible`; the widest accepted word fits. -/
theorem former_divergences_are_source_errors :
    classify { rawInitializerDefaults with widths := [21421], binaryPoints := [0], initColumns := 1 } =
      .sourceError .layoutInfeasible ∧
    classify { rawInitializerDefaults with widths := [21420], binaryPoints := [0], initColumns := 1 } =
      .resolved { initializerDefaults with widths := [21420], binaryPoints := [0] } := by decide

theorem dedupAdjacent_mem (l : List Nat) (w : Nat) (h : w ∈ dedupAdjacent l) : w ∈ l := by
  induction l with
  | nil => simp [dedupAdjacent] at h
  | cons x rest ih =>
    cases rest with
    | nil => simpa [dedupAdjacent] using h
    | cons y tail =>
      simp only [dedupAdjacent] at h
      split at h
      · exact List.mem_cons_of_mem x (ih h)
      · rcases List.mem_cons.mp h with h | h
        · exact h ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem x (ih h)

theorem candidate_shape (rows lanes : Nat) (optimization : Optimization) (w : Nat)
    (hl : 0 < lanes) (hl32 : lanes ≤ 32)
    (h : w ∈ layoutCandidates rows lanes optimization) :
    0 < w ∧ w ≤ 36 ∧ w % lanes = 0 := by
  have hm := dedupAdjacent_mem _ w h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  have hv36 : v ≤ 36 := by
    have := (List.mem_filter.mp hv).1
    simp at this
    omega
  unfold alignCandidate
  refine ⟨by omega, ?_, ?_⟩
  · have : v / lanes * lanes ≤ v := Nat.div_mul_le_self v lanes
    omega
  · by_cases hc : lanes ≤ v / lanes * lanes
    · rw [Nat.max_eq_right hc]
      exact Nat.mul_mod_left _ _
    · rw [Nat.max_eq_left (by omega)]
      exact Nat.mod_self lanes

theorem ratioUp_pos (c : Config) : 0 < ratioUp c := Nat.two_pow_pos _
theorem laneCount_pos (c : Config) : 0 < laneCount c := Nat.two_pow_pos _

theorem laneCount_le (c : Config) (h : c.Legal) : laneCount c ≤ 32 := by
  rcases h with ⟨_, _, _, hb, hd, _⟩
  unfold laneCount
  cases hm : c.memory
  · rw [hd hm]; decide
  · have h5 := hb hm
    have : (-c.ratioBits).toNat ≤ 5 := by omega
    calc 2 ^ (-c.ratioBits).toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) this
      _ = 32 := by decide

theorem ratioUp_le (c : Config) (h : c.Legal) : ratioUp c ≤ 32 := by
  rcases h with ⟨_, _, _, hb, hd, _⟩
  unfold ratioUp
  cases hm : c.memory
  · rw [hd hm]; decide
  · have h5 := hb hm
    have : c.ratioBits.toNat ≤ 5 := by omega
    calc 2 ^ c.ratioBits.toNat ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) this
      _ = 32 := by decide

theorem ratio_one_side (c : Config) : ratioUp c = 1 ∨ laneCount c = 1 := by
  unfold ratioUp laneCount
  by_cases h : 0 ≤ c.ratioBits
  · right
    have : (-c.ratioBits).toNat = 0 := by omega
    simp [this]
  · left
    have : c.ratioBits.toNat = 0 := by omega
    simp [this]

theorem wordSize_spec (c : Config) (h : c.Legal) :
    layoutWordSize? c = some (wordSize c) ∧
    0 < wordSize c ∧ wordSize c ≤ 36 ∧ wordSize c % laneCount c = 0 ∧
    layoutFits (totalWidth c) c.maxFanout (bankCount c) (wordSize c) = true := by
  have hs := h.2.2.2.2.2.2.2.2.1
  cases hw : layoutWordSize? c with
  | none => simp [hw] at hs
  | some w =>
    have hw' : wordSize c = w := by simp [wordSize, hw]
    rw [hw']
    have hm := List.mem_of_find?_eq_some hw
    have hf := List.find?_some hw
    have hshape := candidate_shape _ _ _ w (laneCount_pos c) (laneCount_le c h) hm
    exact ⟨rfl, hshape.1, hshape.2.1, hshape.2.2, by simpa using hf⟩

theorem layoutFits_tiles (total maxFanout banks w : Nat)
    (h : layoutFits total maxFanout banks w = true) : ceilDiv total w * 55 ≤ 32768 := by
  simp only [layoutFits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem layoutFits_banks (total maxFanout banks w : Nat)
    (h : layoutFits total maxFanout banks w = true) : banks ≤ 24767 * 32317 := by
  simp only [layoutFits, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := h.2
  have ha := Nat.div_le_self 24767 (20 + max (max (400 + min 10 (max 1 (4096 /
      (2 * ceilDiv total w + 6 * ceilDiv (ceilDiv total w) maxFanout))) *
      (2 * ceilDiv total w + 6 * ceilDiv (ceilDiv total w) maxFanout))
      (40 + 95 * min 128 (max (ceilDiv total w) (ceilDiv (ceilDiv total w) maxFanout))))
      (2 * (10 * ceilDiv total w + 40)))
  have hb := Nat.div_le_self 32317 (560 + 220 * ((max (ceilDiv total w)
      (ceilDiv (ceilDiv total w) maxFanout) - 1) / 128))
  exact Nat.le_trans h2 (Nat.mul_le_mul ha hb)

theorem splitWidths_sum (bits w : Nat) : (splitWidths bits w).sum = bits := by
  have h := Nat.mod_add_div bits w
  by_cases hz : bits % w = 0
  · simpa [splitWidths, hz, Nat.mul_comm] using h
  · simpa [splitWidths, hz, Nat.mul_comm] using h

theorem splitWidths_positive (bits w : Nat) (hw : 0 < w) :
    ∀ v ∈ splitWidths bits w, 0 < v := by
  intro v hv
  by_cases hz : bits % w = 0
  · simp [splitWidths, hz] at hv
    omega
  · simp [splitWidths, hz] at hv
    rcases hv with rfl | ⟨_, rfl⟩ <;> omega

theorem splitWidths_length (bits w : Nat) (hw : 0 < w) :
    (splitWidths bits w).length = ceilDiv bits w := by
  have hm := Nat.mod_lt bits hw
  have hd := Nat.mod_add_div bits w
  rw [Nat.mul_comm w] at hd
  by_cases hz : bits % w = 0
  · simp only [splitWidths, hz, ↓reduceIte, List.nil_append, List.length_replicate]
    unfold ceilDiv
    symm
    apply (Nat.div_eq_iff hw).2
    constructor <;> omega
  · simp only [splitWidths, hz, ↓reduceIte, List.length_append, List.length_singleton,
      List.length_replicate]
    unfold ceilDiv
    symm
    apply (Nat.div_eq_iff hw).2
    simp only [Nat.add_mul, Nat.one_mul]
    constructor <;> omega

theorem splitWidths_multiple (bits w lanes : Nat) (hb : bits % lanes = 0) (hw : w % lanes = 0) :
    ∀ v ∈ splitWidths bits w, v % lanes = 0 := by
  intro v hv
  by_cases hz : bits % w = 0
  · simp [splitWidths, hz] at hv
    rw [hv.2]; exact hw
  · simp [splitWidths, hz] at hv
    rcases hv with rfl | ⟨_, rfl⟩
    · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hw)]; exact hb
    · exact hw

theorem ceilDiv_positive (bits w : Nat) (hb : 0 < bits) (hw : 0 < w) : 0 < ceilDiv bits w := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) hw

/-- The physical tile partition of every legal configuration: exact in
width, MSB-first, positive, aligned to whole B words, and within the
55-pixel drawing bound. -/
theorem configuration_chunk_partition (c : Config) (h : c.Legal) :
    (chunkWidths c).sum = totalWidth c ∧
    (chunkWidths c).length = chunkCount c ∧
    (∀ w ∈ chunkWidths c, 0 < w ∧ w % laneCount c = 0) ∧
    0 < chunkCount c ∧ chunkCount c ≤ 595 := by
  obtain ⟨_, hw, _, hl, hf⟩ := wordSize_spec c h
  have ht := h.2.2.2.2.2.2.1
  have hm := h.2.2.2.2.2.2.2.1
  refine ⟨splitWidths_sum _ _, splitWidths_length _ _ hw, ?_, ceilDiv_positive _ _ ht hw, ?_⟩
  · intro v hv
    exact ⟨splitWidths_positive _ _ hw v hv, splitWidths_multiple _ _ _ hm hl v hv⟩
  · have := layoutFits_tiles _ _ _ _ hf
    unfold chunkCount
    omega

theorem replica_assignment_in_range (c : Config) (h : c.Legal) (chunk : Nat) :
    replicaFor c chunk < replicaCount c := by
  have hc := (configuration_chunk_partition c h).2.2.2.1
  have hr : 0 < replicaCount c := ceilDiv_positive _ _ hc h.2.2.1
  exact Nat.mod_lt _ hr

/-! ## Bank geometry (CASPER-240) -/

theorem maxA_pos (c : Config) (h : c.Legal) : 0 < maxA c := by
  unfold maxA
  split
  · have hl := laneCount_le c h
    have hp := laneCount_pos c
    apply Nat.div_pos _ hp
    calc laneCount c ≤ 32 := hl
      _ ≤ 2 ^ 17 := by decide
  · decide

/-- CASPER-240: the bank count is the ceiling of the depth over the
per-bank limit; the final bank holds the remainder and is padded. -/
theorem bank_count_is_ceil (c : Config) (h : c.Legal) :
    bankCount c = ceilDiv c.depth (maxA c) ∧
    maxA c * (bankCount c - 1) < c.depth ∧ c.depth ≤ maxA c * bankCount c := by
  have hm := maxA_pos c h
  have hd := h.1
  have h1 := Nat.div_mul_le_self (c.depth + maxA c - 1) (maxA c)
  have h2 := Nat.lt_div_mul_add (a := c.depth + maxA c - 1) hm
  have hb : bankCount c = (c.depth + maxA c - 1) / maxA c := rfl
  rw [← hb] at h1 h2
  refine ⟨rfl, ?_, ?_⟩
  · rw [Nat.mul_sub_one, Nat.mul_comm (maxA c) (bankCount c)]
    omega
  · rw [Nat.mul_comm (maxA c) (bankCount c)]
    omega

/-- A depth that is not a multiple of the bank limit is supported: one more
bank holds the remainder, and that bank is only partly occupied. -/
theorem partial_final_bank_geometry (c : Config) (h : c.Legal)
    (hr : c.depth % maxA c ≠ 0) :
    bankCount c = c.depth / maxA c + 1 ∧ c.depth < maxA c * bankCount c := by
  obtain ⟨_, hlo, hhi⟩ := bank_count_is_ceil c h
  have hm := maxA_pos c h
  have hmod := Nat.mod_add_div c.depth (maxA c)
  have hlt := Nat.mod_lt c.depth hm
  have hq1 : c.depth / maxA c < bankCount c := by
    apply Nat.lt_of_mul_lt_mul_left (a := maxA c)
    omega
  have hq2 : bankCount c - 1 < c.depth / maxA c + 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := maxA c)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hB : bankCount c = c.depth / maxA c + 1 := by omega
  refine ⟨hB, ?_⟩
  rw [hB, Nat.mul_add, Nat.mul_one]
  omega

/-! ## Comparators and the bank read multiplexer (`compare_address`, `bank_read_mux`) -/

/-- `xbsIndex_r4/Relational` modes drawn by `compare_address`. -/
inductive RelationalMode where
  | equal | greater
  deriving Repr, DecidableEq

/-- Unsigned `a=b` and `a>b`, the two comparisons the initializer draws. -/
def relational : RelationalMode → Nat → Nat → Bool
  | .equal, a, b => decide (a = b)
  | .greater, a, b => decide (b < a)

/-- One stage of `bank_read_mux`: `ceil(numel(data)/2^bits)` multiplexers,
the incomplete final group padded with `zero`; group `g` passes input
`g*2^bits + field`, where `field` is the `bits`-wide slice of the selector at
bit `offset` (`mux_bits_<port>_<offset>`). -/
def radixStage {A : Type} (zero : A) (bits offset selector : Nat) (data : List A) : List A :=
  (List.range (ceilDiv data.length (2 ^ bits))).map
    (fun group => data.getD (group * 2 ^ bits + selector / 2 ^ offset % 2 ^ bits) zero)

def radixReduce {A : Type} (zero : A) (selectorBits selector : Nat) :
    Nat → Nat → List A → List A
  | 0, _, data => data
  | stages + 1, offset, data =>
    radixReduce zero selectorBits selector stages (offset + 4)
      (radixStage zero (min 4 (selectorBits - offset)) offset selector data)

/-- `for offset = 0:4:bank_bits-1`: radix-16 stages over the low selector
bits first; the result is the single remaining output `data{1}`. -/
def radixMux {A : Type} (zero : A) (selectorBits selector : Nat) (data : List A) : A :=
  (radixReduce zero selectorBits selector (ceilDiv selectorBits 4) 0 data).getD 0 zero

theorem getD_range_map {A : Type} (n g : Nat) (f : Nat → A) (zero : A) :
    ((List.range n).map f).getD g zero = if g < n then f g else zero := by
  by_cases h : g < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem getD_past_length {A : Type} (data : List A) (index : Nat) (zero : A)
    (h : data.length ≤ index) : data.getD index zero = zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem radixStage_getD {A : Type} (zero : A) (bits offset selector : Nat) (data : List A)
    (group : Nat) :
    (radixStage zero bits offset selector data).getD group zero =
      data.getD (group * 2 ^ bits + selector / 2 ^ offset % 2 ^ bits) zero := by
  unfold radixStage
  rw [getD_range_map]
  split
  · rfl
  · rename_i h
    symm
    apply getD_past_length
    have hp : 0 < 2 ^ bits := Nat.two_pow_pos bits
    have hlt : (data.length + 2 ^ bits - 1) / 2 ^ bits < group + 1 := by
      unfold ceilDiv at h
      omega
    have := (Nat.div_lt_iff_lt_mul hp).mp hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem radix_stage_index (bits offset selector group : Nat) :
    (group * 2 ^ min 4 (bits - offset) + selector / 2 ^ offset % 2 ^ min 4 (bits - offset)) *
        2 ^ min offset bits + selector % 2 ^ min offset bits =
      group * 2 ^ min (offset + 4) bits + selector % 2 ^ min (offset + 4) bits := by
  by_cases ho : offset ≤ bits
  · have hm : min offset bits = offset := Nat.min_eq_left ho
    have hs : min (offset + 4) bits = offset + min 4 (bits - offset) := by omega
    rw [hm, hs, Nat.pow_add, Nat.mod_mul (a := 2 ^ offset)]
    simp only [Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (2 ^ min 4 (bits - offset)) (2 ^ offset), Nat.mul_comm (selector / 2 ^ offset % _)]
    omega
  · have hm : min offset bits = bits := by omega
    have hs : min (offset + 4) bits = bits := by omega
    have hz : min 4 (bits - offset) = 0 := by omega
    rw [hm, hs, hz]
    simp [Nat.mod_one]

theorem radixReduce_getD {A : Type} (zero : A) (bits selector : Nat) (data : List A) :
    ∀ stages offset (current : List A),
      (∀ j, current.getD j zero =
        data.getD (j * 2 ^ min offset bits + selector % 2 ^ min offset bits) zero) →
      ∀ j, (radixReduce zero bits selector stages offset current).getD j zero =
        data.getD (j * 2 ^ min (offset + 4 * stages) bits +
          selector % 2 ^ min (offset + 4 * stages) bits) zero := by
  intro stages
  induction stages with
  | zero =>
    intro offset current h j
    simpa [radixReduce] using h j
  | succ stages ih =>
    intro offset current h j
    simp only [radixReduce]
    have hnext : ∀ g, (radixStage zero (min 4 (bits - offset)) offset selector current).getD g zero =
        data.getD (g * 2 ^ min (offset + 4) bits + selector % 2 ^ min (offset + 4) bits) zero := by
      intro g
      rw [radixStage_getD, h, radix_stage_index]
    have := ih (offset + 4) _ hnext j
    rw [this]
    have he : offset + 4 + 4 * stages = offset + 4 * (stages + 1) := by omega
    rw [he]

/-- The multiplexer tree selects bank `selector` for every selector code
representable in `bank_bits`, and reads `zero` past the last bank. -/
theorem radix_mux_selects {A : Type} (zero : A) (bits selector : Nat) (data : List A)
    (h : selector < 2 ^ bits) : radixMux zero bits selector data = data.getD selector zero := by
  unfold radixMux
  have h0 : ∀ j, data.getD j zero =
      data.getD (j * 2 ^ min 0 bits + selector % 2 ^ min 0 bits) zero := by
    intro j
    simp [Nat.mod_one]
  rw [radixReduce_getD zero bits selector data _ 0 data h0 0]
  have hm : min (0 + 4 * ceilDiv bits 4) bits = bits := by
    unfold ceilDiv
    omega
  rw [hm, Nat.mod_eq_of_lt h]
  simp

/-- An unused bank code (`banks ≤ selector < 2^bank_bits`) reads zero. -/
theorem radix_mux_unused_code_reads_zero {A : Type} (zero : A) (bits selector : Nat)
    (data : List A) (h : selector < 2 ^ bits) (hu : data.length ≤ selector) :
    radixMux zero bits selector data = zero := by
  rw [radix_mux_selects zero bits selector data h]
  exact getD_past_length data selector zero hu

/-! ## Generated structure (drawing version 5)

A structural record of the blocks and lines the initializer draws. Zero-latency
`fanout_sources` relay trees are omitted (a wire stands for the relayed
branch), and each `transpose_wide_data` network is one `transpose` node. -/

inductive SourcePort where
  | a | b
  deriving Repr, DecidableEq, Hashable

inductive SourceSignal where
  | addra | dina | wea | ena | addrb | dinb | web | enb
  deriving Repr, DecidableEq, Hashable

def signalName : SourceSignal → String
  | .addra => "addra" | .dina => "dina" | .wea => "wea" | .ena => "ena"
  | .addrb => "addrb" | .dinb => "dinb" | .web => "web" | .enb => "enb"
def signalIsData : SourceSignal → Bool | .dina | .dinb => true | _ => false
def signalIsAddress : SourceSignal → Bool | .addra | .addrb => true | _ => false
def signalRegistered (c : Config) : SourceSignal → Bool
  | .addra => c.registers.addra | .dina => c.registers.dina
  | .wea => c.registers.wea | .ena => c.registers.ena
  | .addrb => c.registers.addrb | .dinb => c.registers.dinb
  | .web => c.registers.web | .enb => c.registers.enb
def signalImplementation (c : Config) : SourceSignal → Implementation
  | .addra => c.implementations.addra | .dina => c.implementations.dina
  | .wea => c.implementations.wea | .ena => c.implementations.ena
  | .addrb => c.implementations.addrb | .dinb => c.implementations.dinb
  | .web => c.implementations.web | .enb => c.implementations.enb

structure RamParameters where
  aWidth : Nat
  bWidth : Nat
  depth : Nat
  readBeforeWriteA : Bool
  readBeforeWriteB : Bool
  /-- `en_a`/`en_b`: the fixed initializer always draws `'off'`. -/
  enablePortA : Bool
  enablePortB : Bool
  latency : Nat
  memory : MemoryKind
  optimization : Optimization
  controlReplica : Nat
  /-- `first_row - 1 = bank*maxa`. -/
  initialRowOffset : Nat
  /-- `last_row - first_row + 1`; the remaining rows of `initVector` are zero. -/
  initializedRows : Nat
  deriving Repr, DecidableEq

def ramParameters (c : Config) (bank chunk : Nat) : RamParameters where
  aWidth := ((chunkWidths c)[chunk]?).getD 0
  bWidth := ((bChunkWidths c)[chunk]?).getD 0
  depth := bankDepth c
  readBeforeWriteA := true
  readBeforeWriteB := true
  enablePortA := false
  enablePortB := false
  latency := c.ramLatency
  memory := c.memory
  optimization := c.optimization
  controlReplica := replicaFor c chunk
  initialRowOffset := bank * maxA c
  initializedRows := min (bankDepth c) (c.depth - bank * maxA c)

/-- Every RAM is free running (`en_a`/`en_b` off) and read-before-write. -/
theorem ram_parameters_match_source (c : Config) (bank chunk : Nat) :
    (ramParameters c bank chunk).readBeforeWriteA = true ∧
    (ramParameters c bank chunk).readBeforeWriteB = true ∧
    (ramParameters c bank chunk).enablePortA = false ∧
    (ramParameters c bank chunk).enablePortB = false ∧
    (ramParameters c bank chunk).latency = c.ramLatency ∧
    (ramParameters c bank chunk).depth = bankDepth c ∧
    (ramParameters c bank chunk).controlReplica = chunk % replicaCount c ∧
    (ramParameters c bank chunk).initialRowOffset = bank * maxA c := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive SourceNodeId where
  | input (name : String) | output (name : String)
  | unsignedAddress (port : SourcePort)
  | bankSlice (port : SourcePort)
  | controlSlice (signal : SourceSignal)
  | bankRegister (port : SourcePort)
  | rowSlice (port : SourcePort) | unusedAddress (port : SourcePort)
  | addressZero (port : SourcePort) | addressExtend (port : SourcePort)
  | invalidValue (port : SourcePort) | invalidCompare (port : SourcePort)
  | invalidRegister (port : SourcePort) | legalAddress (port : SourcePort)
  | simulationGateway (port : SourcePort) | simulationAssertion (port : SourcePort)
  | transpose (name : String)
  | replicate (bank : Nat) (signal : SourceSignal)
  | dataDelay (bank : Nat) (signal : SourceSignal)
  | expand (bank : Nat) (signal : SourceSignal)
  | selectValue (port : SourcePort) (bank group : Nat)
  | selectCompare (port : SourcePort) (bank group : Nat)
  | writeStrobe (port : SourcePort) (bank group : Nat)
  | ram (bank chunk : Nat) | bussify (bank : Nat) (port : SourcePort)
  | readSelector (port : SourcePort)
  | muxBits (port : SourcePort) (stage : Nat) | muxZero (port : SourcePort) (stage : Nat)
  | mux (port : SourcePort) (stage group : Nat)
  | readEnable (port : SourcePort) | accepted (port : SourcePort)
  | validDelay (port : SourcePort)
  | miscDelay0 | miscDelay1
  deriving Repr, DecidableEq, Hashable

inductive SourcePrimitive where
  | input (port : Nat) | output (port : Nat)
  | reinterpretUnsigned
  /-- `Lower Bit Location + Width`: `width` bits from bit `offset`. -/
  | sliceLower (width offset : Nat)
  /-- `nbits = 1`, `boolean_output = on`, `Upper Bit Location + Width`, `bit1 = 0`. -/
  | sliceTopBit
  | constant (value width : Nat)
  | terminator
  | convertUnsigned (width : Nat)
  | relational (mode : RelationalMode)
  | logicalAnd (inputs : Nat)
  | inverter
  /-- Vocabulary only: the fixed initializer draws no ROM. -/
  | rom (depth width : Nat)
  | replicate (copies latency : Nat) (implementation : Implementation)
  | delay (latency : Nat) (retiming : Bool)
  | expand (widths : List Nat) (boolean : Bool)
  /-- `transpose_wide_data`: row-major widths, MSB-first rows and columns. -/
  | transpose (widths : List (List Nat))
  | memory (parameters : RamParameters)
  | create (inputs : Nat)
  | mux (inputs latency : Nat)
  | gatewayOut | assertion
  deriving Repr, DecidableEq

structure SourceNode where
  id : SourceNodeId
  primitive : SourcePrimitive
  deriving Repr, DecidableEq

/-- Ports remain one-based, as in MATLAB `add_line`. -/
structure SourceWire where
  source : SourceNodeId
  sourcePort : Nat
  target : SourceNodeId
  targetPort : Nat
  deriving Repr, DecidableEq

def isRom : SourcePrimitive → Bool
  | .rom _ _ => true
  | _ => false

def multibank (c : Config) : Bool := decide (1 < bankCount c)
/-- `range_b` is drawn when B writes, has an enable, or checks padding. -/
def hasRangeB (c : Config) : Bool := decide (c.memory = .block) || c.asyncB || padded c
def checkSyncA (c : Config) : Bool := padded c && !c.asyncA
def checkSyncB (c : Config) : Bool := padded c && !c.asyncB

def controlSignals (c : Config) : List SourceSignal :=
  [.wea] ++ (if c.memory = .block then [.web] else []) ++
  (if c.asyncA then [.ena] else []) ++ (if c.asyncB then [.enb] else [])

/-- Per-bank registered inputs (`rep_*` replicates, `ddin*` delays); `rep_enb`
only exists for Block RAM, where port B writes. -/
def bankSignals (c : Config) : List SourceSignal :=
  [.addrb, .addra, .dina, .wea] ++ (if c.memory = .block then [.dinb, .web] else []) ++
  (if c.asyncA then [.ena] else []) ++
  (if c.asyncB && decide (c.memory = .block) then [.enb] else [])

def expansionWidths (c : Config) : SourceSignal → List Nat
  | .dina => chunkWidths c
  | .dinb => bChunkWidths c
  | .addra => List.replicate (replicaCount c) (aPhysBits c)
  | .addrb => List.replicate (replicaCount c) (bPhysBits c)
  | _ => List.replicate (replicaCount c) 1

def registerNode (c : Config) (bank : Nat) (s : SourceSignal) : SourceNode :=
  if signalIsData s then
    ⟨.dataDelay bank s,
      .delay (signalDelay c (signalRegistered c s)) (retiming (signalImplementation c s))⟩
  else
    ⟨.replicate bank s,
      .replicate (replicaCount c) (signalDelay c (signalRegistered c s)) (signalImplementation c s)⟩

def expandNode (c : Config) (bank : Nat) (s : SourceSignal) : SourceNode :=
  ⟨.expand bank s, .expand (expansionWidths c s) (!(signalIsData s || signalIsAddress s))⟩

/-- `bank_write_controls`, one write group: with more than one bank the
registered selector is compared (`a=b`) with the bank constant; the AND takes
the group's WE bit, the registered address range flag, that comparison, and
the group's EN bit when the port is asynchronous. -/
def writeControlNodes (c : Config) (port : SourcePort) (async : Bool) (bank group : Nat) :
    List SourceNode :=
  (if multibank c then
    [⟨.selectValue port bank group, .constant bank (bankBits c)⟩,
     ⟨.selectCompare port bank group, .relational .equal⟩] else []) ++
  [⟨.writeStrobe port bank group,
    .logicalAnd (2 + (if multibank c then 1 else 0) + (if async then 1 else 0))⟩]

def ramNode (c : Config) (bank chunk : Nat) : SourceNode :=
  ⟨.ram bank chunk, .memory (ramParameters c bank chunk)⟩

def bankNodes (c : Config) (bank : Nat) : List SourceNode :=
  (bankSignals c).map (registerNode c bank) ++
  (bankSignals c).map (expandNode c bank) ++
  (List.range (replicaCount c)).flatMap (fun g => writeControlNodes c .a c.asyncA bank (g + 1)) ++
  (if c.memory = .block then
    (List.range (replicaCount c)).flatMap (fun g => writeControlNodes c .b c.asyncB bank (g + 1))
   else []) ++
  (List.range (chunkCount c)).map (ramNode c bank) ++
  [⟨.bussify bank .a, .create (chunkCount c)⟩, ⟨.bussify bank .b, .create (chunkCount c)⟩]

/-- `local_address`: a constant zero (`addr_zero_<p>`, the raw address
terminated) when a bank has one row, else the low row bits, zero-extended to
the physical address width. -/
def localAddressNodes (port : SourcePort) (rowBits physBits : Nat) : List SourceNode :=
  if rowBits = 0 then
    [⟨.unusedAddress port, .terminator⟩, ⟨.addressZero port, .constant 0 physBits⟩]
  else
    [⟨.rowSlice port, .sliceLower rowBits 0⟩] ++
    (if rowBits < physBits then [⟨.addressExtend port, .convertUnsigned physBits⟩] else [])

def localAddressSource (port : SourcePort) (rowBits physBits : Nat) : SourceNodeId :=
  if rowBits = 0 then .addressZero port
  else if rowBits < physBits then .addressExtend port else .rowSlice port

/-- `address_in_range`: `a>b` against `depth-1` on the full unsigned address,
registered through the port's address latency, then inverted. -/
def rangeNodes (port : SourcePort) (depth latency : Nat) : List SourceNode :=
  [⟨.invalidValue port, .constant (depth - 1) (max 1 (ceilLog2 depth))⟩,
   ⟨.invalidCompare port, .relational .greater⟩,
   ⟨.invalidRegister port, .delay latency true⟩,
   ⟨.legalAddress port, .inverter⟩]

def assertionNodes (port : SourcePort) : List SourceNode :=
  [⟨.simulationGateway port, .gatewayOut⟩, ⟨.simulationAssertion port, .assertion⟩]

/-- `port_valid`: `read_en_<p>` registers EN by its own latency, `accepted_<p>`
ANDs it with the registered range flag, `den<p>` delays the token by
`bram_latency`. -/
def validNodes (c : Config) (port : SourcePort) (enableLatency : Nat) : List SourceNode :=
  [⟨.readEnable port, .delay enableLatency true⟩,
   ⟨.accepted port, .logicalAnd 2⟩,
   ⟨.validDelay port, .delay c.ramLatency true⟩]

/-- Number of inputs entering stage `stage` of `bank_read_mux`. -/
def muxStageInputs (banks bankBits : Nat) : Nat → Nat
  | 0 => banks
  | stage + 1 => ceilDiv (muxStageInputs banks bankBits stage) (2 ^ min 4 (bankBits - 4 * stage))

def muxStageNodes (port : SourcePort) (width bankBits banks stage : Nat) : List SourceNode :=
  [⟨.muxBits port stage, .sliceLower (min 4 (bankBits - 4 * stage)) (4 * stage)⟩] ++
  (if muxStageInputs banks bankBits stage <
      2 ^ min 4 (bankBits - 4 * stage) *
        ceilDiv (muxStageInputs banks bankBits stage) (2 ^ min 4 (bankBits - 4 * stage))
    then [⟨.muxZero port stage, .constant 0 width⟩] else []) ++
  (List.range (ceilDiv (muxStageInputs banks bankBits stage) (2 ^ min 4 (bankBits - 4 * stage)))).map
    (fun group => ⟨.mux port stage (group + 1), .mux (2 ^ min 4 (bankBits - 4 * stage)) 0⟩)

def muxNodes (port : SourcePort) (width bankBits banks : Nat) : List SourceNode :=
  (List.range (ceilDiv bankBits 4)).flatMap (muxStageNodes port width bankBits banks)

def transposeNodes (c : Config) : List SourceNode :=
  (if permuteA c then
    [⟨.transpose "pack_a", .transpose ((bChunkWidths c).map (List.replicate (laneCount c)))⟩,
     ⟨.transpose "unpack_a", .transpose (List.replicate (laneCount c) (bChunkWidths c))⟩]
   else []) ++
  (if permuteB c then
    [⟨.transpose "pack_b", .transpose ((chunkWidths c).map (List.replicate (ratioUp c)))⟩,
     ⟨.transpose "unpack_b", .transpose (List.replicate (ratioUp c) (chunkWidths c))⟩]
   else [])

def miscNodes (c : Config) : List SourceNode :=
  [⟨.miscDelay0, .delay (miscLatency c) true⟩, ⟨.miscDelay1, .delay c.ramLatency true⟩]

def generatedNodes (c : Config) : List SourceNode :=
  (inputPorts c).mapIdx (fun i n => ⟨.input n, .input (i + 1)⟩) ++
  (outputPorts c).mapIdx (fun i n => ⟨.output n, .output (i + 1)⟩) ++
  [⟨.unsignedAddress .b, .reinterpretUnsigned⟩, ⟨.unsignedAddress .a, .reinterpretUnsigned⟩] ++
  (if multibank c then
    [⟨.bankSlice .b, .sliceLower (bankBits c) (bRowBits c)⟩,
     ⟨.bankSlice .a, .sliceLower (bankBits c) (aRowBits c)⟩,
     ⟨.bankRegister .a, .delay (aAddressDelay c) true⟩,
     ⟨.bankRegister .b, .delay (bAddressDelay c) true⟩] else []) ++
  (controlSignals c).map (fun s => ⟨.controlSlice s, .sliceTopBit⟩) ++
  localAddressNodes .b (bRowBits c) (bPhysBits c) ++
  localAddressNodes .a (aRowBits c) (aPhysBits c) ++
  rangeNodes .a c.depth (aAddressDelay c) ++
  (if hasRangeB c then rangeNodes .b (depthB c) (bAddressDelay c) else []) ++
  (if checkSyncA c then assertionNodes .a else []) ++
  (if checkSyncB c then assertionNodes .b else []) ++
  transposeNodes c ++
  (List.range (bankCount c)).flatMap (bankNodes c) ++
  (if c.asyncA then validNodes c .a (aEnableDelay c) else []) ++
  (if c.asyncB then validNodes c .b (bEnableDelay c) else []) ++
  (if multibank c then
    [⟨.readSelector .a, .delay c.ramLatency true⟩, ⟨.readSelector .b, .delay c.ramLatency true⟩] ++
    muxNodes .a (totalWidth c) (bankBits c) (bankCount c) ++
    muxNodes .b (bTotalWidth c) (bankBits c) (bankCount c) else []) ++
  (if c.misc then miscNodes c else [])

def addressWires (port : SourcePort) (rowBits physBits : Nat) : List SourceWire :=
  [⟨.input (if port = .a then "addra" else "addrb"), 1, .unsignedAddress port, 1⟩] ++
  (if rowBits = 0 then [⟨.unsignedAddress port, 1, .unusedAddress port, 1⟩]
   else [⟨.unsignedAddress port, 1, .rowSlice port, 1⟩] ++
     (if rowBits < physBits then [⟨.rowSlice port, 1, .addressExtend port, 1⟩] else []))

def rangeWires (port : SourcePort) : List SourceWire :=
  [⟨.unsignedAddress port, 1, .invalidCompare port, 1⟩,
   ⟨.invalidValue port, 1, .invalidCompare port, 2⟩,
   ⟨.invalidCompare port, 1, .invalidRegister port, 1⟩,
   ⟨.invalidRegister port, 1, .legalAddress port, 1⟩]

def signalSource (c : Config) (s : SourceSignal) : SourceNodeId :=
  match s with
  | .addra => localAddressSource .a (aRowBits c) (aPhysBits c)
  | .addrb => localAddressSource .b (bRowBits c) (bPhysBits c)
  | .dina => if permuteA c then .transpose "pack_a" else .input "dina"
  | .dinb => if permuteB c then .transpose "pack_b" else .input "dinb"
  | _ => .controlSlice s

def writeGroupWires (c : Config) (port : SourcePort) (async : Bool) (bank group : Nat) :
    List SourceWire :=
  let we : SourceSignal := if port = .a then .wea else .web
  let en : SourceSignal := if port = .a then .ena else .enb
  [⟨.expand bank we, group, .writeStrobe port bank group, 1⟩,
   ⟨.legalAddress port, 1, .writeStrobe port bank group, 2⟩] ++
  (if multibank c then
    [⟨.bankRegister port, 1, .selectCompare port bank group, 1⟩,
     ⟨.selectValue port bank group, 1, .selectCompare port bank group, 2⟩,
     ⟨.selectCompare port bank group, 1, .writeStrobe port bank group, 3⟩] else []) ++
  (if async then
    [⟨.expand bank en, group, .writeStrobe port bank group, 3 + (if multibank c then 1 else 0)⟩]
   else [])

def ramWires (c : Config) (bank chunk : Nat) : List SourceWire :=
  [⟨.expand bank .addra, replicaFor c chunk + 1, .ram bank chunk, 1⟩,
   ⟨.expand bank .dina, chunk + 1, .ram bank chunk, 2⟩,
   ⟨.writeStrobe .a bank (replicaFor c chunk + 1), 1, .ram bank chunk, 3⟩,
   ⟨.expand bank .addrb, replicaFor c chunk + 1, .ram bank chunk, 4⟩,
   ⟨.ram bank chunk, 1, .bussify bank .a, chunk + 1⟩,
   ⟨.ram bank chunk, 2, .bussify bank .b, chunk + 1⟩] ++
  (if c.memory = .block then
    [⟨.expand bank .dinb, chunk + 1, .ram bank chunk, 5⟩,
     ⟨.writeStrobe .b bank (replicaFor c chunk + 1), 1, .ram bank chunk, 6⟩] else [])

def bankWires (c : Config) (bank : Nat) : List SourceWire :=
  (bankSignals c).flatMap (fun s =>
    [⟨signalSource c s, 1, (registerNode c bank s).id, 1⟩,
     ⟨(registerNode c bank s).id, 1, .expand bank s, 1⟩]) ++
  (List.range (replicaCount c)).flatMap (fun g => writeGroupWires c .a c.asyncA bank (g + 1)) ++
  (if c.memory = .block then
    (List.range (replicaCount c)).flatMap (fun g => writeGroupWires c .b c.asyncB bank (g + 1))
   else []) ++
  (List.range (chunkCount c)).flatMap (ramWires c bank)

def validWires (port : SourcePort) : List SourceWire :=
  [⟨.controlSlice (if port = .a then .ena else .enb), 1, .readEnable port, 1⟩,
   ⟨.readEnable port, 1, .accepted port, 1⟩,
   ⟨.legalAddress port, 1, .accepted port, 2⟩,
   ⟨.accepted port, 1, .validDelay port, 1⟩,
   ⟨.validDelay port, 1, .output (if port = .a then "dvalida" else "dvalidb"), 1⟩]

/-- One-based output pin. The position in a driver's list is the destination
input number minus one. Relay trees and transpose internals remain collapsed. -/
abbrev Drive := SourceNodeId × Nat

def muxRadix (c : Config) (s : Nat) : Nat := 2 ^ min 4 (bankBits c - 4 * s)
def stageSize (c : Config) (s : Nat) : Nat := muxStageInputs (bankCount c) (bankBits c) s

def stageData (p : SourcePort) : Nat → Nat → SourceNodeId
  | 0, i => .bussify i p
  | s + 1, i => .mux p s (i + 1)

def selectedData (c : Config) (p : SourcePort) : SourceNodeId :=
  if multibank c then stageData p (ceilDiv (bankBits c) 4) 0 else .bussify 0 p

def muxData (c : Config) (p : SourcePort) (s group index : Nat) : Drive :=
  let i := (group - 1) * muxRadix c s + index
  if i < stageSize c s then (stageData p s i, 1) else (.muxZero p s, 1)

def portAsync (c : Config) : SourcePort → Bool
  | .a => c.asyncA | .b => c.asyncB

def strobeDrivers (c : Config) (p : SourcePort) (bank group : Nat) : List Drive :=
  [(.expand bank (if p = .a then .wea else .web), group), (.legalAddress p, 1)] ++
  (if multibank c then [(.selectCompare p bank group, 1)] else []) ++
  (if portAsync c p then [(.expand bank (if p = .a then .ena else .enb), group)] else [])

/-- Pin order follows the consumers of add_line. Both sides of a transpose
are explicit. The read mux takes its selector first and data low group first. -/
def nodeDrivers (c : Config) : SourceNodeId → List Drive
  | .input _ | .addressZero _ | .invalidValue _ | .selectValue .. | .muxZero .. => []
  | .output "A" => [(if permuteA c then .transpose "unpack_a" else selectedData c .a, 1)]
  | .output "B" => [(if permuteB c then .transpose "unpack_b" else selectedData c .b, 1)]
  | .output "dvalida" => [(.validDelay .a, 1)]
  | .output "dvalidb" => [(.validDelay .b, 1)]
  | .output "misco" => [(.miscDelay1, 1)]
  | .output _ => []
  | .unsignedAddress p => [(.input (if p = .a then "addra" else "addrb"), 1)]
  | .bankSlice p | .rowSlice p | .unusedAddress p => [(.unsignedAddress p, 1)]
  | .controlSlice s => [(.input (signalName s), 1)]
  | .bankRegister p => [(.bankSlice p, 1)]
  | .addressExtend p => [(.rowSlice p, 1)]
  | .invalidCompare p => [(.unsignedAddress p, 1), (.invalidValue p, 1)]
  | .invalidRegister p => [(.invalidCompare p, 1)]
  | .legalAddress p => [(.invalidRegister p, 1)]
  | .simulationGateway p => [(.legalAddress p, 1)]
  | .simulationAssertion p => [(.simulationGateway p, 1)]
  | .transpose "pack_a" => [(.input "dina", 1)]
  | .transpose "pack_b" => [(.input "dinb", 1)]
  | .transpose "unpack_a" => [(selectedData c .a, 1)]
  | .transpose "unpack_b" => [(selectedData c .b, 1)]
  | .transpose _ => []
  | .replicate _ s | .dataDelay _ s => [(signalSource c s, 1)]
  | .expand bank s => [((registerNode c bank s).id, 1)]
  | .selectCompare p bank g => [(.bankRegister p, 1), (.selectValue p bank g, 1)]
  | .writeStrobe p bank g => strobeDrivers c p bank g
  | .ram bank k =>
      let g := replicaFor c k + 1
      [(.expand bank .addra, g), (.expand bank .dina, k + 1), (.writeStrobe .a bank g, 1),
       (.expand bank .addrb, g)] ++
      (if c.memory = .block then [(.expand bank .dinb, k + 1), (.writeStrobe .b bank g, 1)] else [])
  | .bussify bank p => (List.range (chunkCount c)).map fun k => (.ram bank k, if p = .a then 1 else 2)
  | .readSelector p => [(.bankRegister p, 1)]
  | .muxBits p _ => [(.readSelector p, 1)]
  | .mux p s group => (.muxBits p s, 1) :: (List.range (muxRadix c s)).map (muxData c p s group)
  | .readEnable p => [(.controlSlice (if p = .a then .ena else .enb), 1)]
  | .accepted p => [(.readEnable p, 1), (.legalAddress p, 1)]
  | .validDelay p => [(.accepted p, 1)]
  | .miscDelay0 => [(.input "misci", 1)]
  | .miscDelay1 => [(.miscDelay0, 1)]

def connectInputs (id : SourceNodeId) (ds : List Drive) : List SourceWire :=
  ds.mapIdx fun i d => ⟨d.1, d.2, id, i + 1⟩

/-- Enumerate the device addresses once, then emit every driver in pin order.
No filtering or deduplication is performed on the wires. -/
def generatedWires (c : Config) : List SourceWire :=
  (Std.HashSet.ofList ((generatedNodes c).map SourceNode.id)).toList.flatMap
    fun id => connectInputs id (nodeDrivers c id)

def incoming (c : Config) (id : SourceNodeId) : List SourceWire :=
  (generatedWires c).filter fun w => w.target == id

theorem distinct_flatMap {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (ids : List α) (id : α)
    (ds : List β) (ht : id ∈ ids) (hd : ids.Pairwise fun a b => (a == b) = false) :
    (ids.flatMap fun x => if x = id then ds else []) = ds := by
  induction ids with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hn, hd⟩ := List.pairwise_cons.mp hd
    by_cases he : x = id
    · subst x
      have hz : ∀ y ∈ xs, y ≠ id := by
        intro y hy he
        subst y
        simpa using hn _ hy
      simp only [List.flatMap_cons, ↓reduceIte]
      rw [List.flatMap_eq_nil_iff.mpr (fun y hy => ite_eq_right (hz y hy)), List.append_nil]
    · simp only [List.flatMap_cons, he, ↓reduceIte, List.nil_append]
      exact ih ((List.mem_cons.mp ht).resolve_left (Ne.symm he)) hd

theorem incoming_exact (c : Config) (id : SourceNodeId)
    (h : id ∈ (generatedNodes c).map SourceNode.id) :
    incoming c id = connectInputs id (nodeDrivers c id) := by
  let targets := Std.HashSet.ofList ((generatedNodes c).map SourceNode.id)
  have ht : id ∈ targets.toList := by simpa [targets, Std.HashSet.mem_ofList] using h
  have hd := targets.distinct_toList
  unfold incoming generatedWires
  rw [List.filter_flatMap]
  have one (x : SourceNodeId) :
      (connectInputs x (nodeDrivers c x)).filter (fun w => w.target == id) =
        if x = id then connectInputs id (nodeDrivers c id) else [] := by
    split
    · subst x
      apply List.filter_eq_self.mpr
      intro w hw
      obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.mp hw
      simp
    · rename_i hx
      apply List.filter_eq_nil_iff.mpr
      intro w hw
      obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.mp hw
      simpa using hx
  simp only [one]
  exact distinct_flatMap targets.toList id _ ht hd

/-- A literal singleton, including multiplicity and both pin numbers. -/
def SoleDriver (c : Config) (id : SourceNodeId) (pin : Nat) (d : Drive) : Prop :=
  ((incoming c id).filter fun w => w.targetPort == pin) = [⟨d.1, d.2, id, pin⟩]

theorem sole_of_index (c : Config) (id : SourceNodeId)
    (h : id ∈ (generatedNodes c).map SourceNode.id) (i : Nat) (d : Drive)
    (hi : (nodeDrivers c id)[i]? = some d) : SoleDriver c id (i+1) d := by
  unfold SoleDriver
  rw [incoming_exact c id h]
  have uniq : ∀ w ∈ connectInputs id (nodeDrivers c id), w.targetPort == i + 1 →
      w = ⟨d.1, d.2, id, i + 1⟩ := by
    intro w hw he
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hw
    have : j = i := by simpa using he
    subst j
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hi
    rw [hi]
  have pw : (connectInputs id (nodeDrivers c id)).Pairwise
      (fun a b => a.targetPort < b.targetPort) := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    simpa [connectInputs] using hab
  have mem : (⟨d.1, d.2, id, i + 1⟩ : SourceWire) ∈ connectInputs id (nodeDrivers c id) :=
    List.mem_of_getElem? (i := i) (by simp [connectInputs, hi])
  have hf := pw.filter (fun w => w.targetPort == i + 1)
  have hm := (List.mem_filter (p := fun w => w.targetPort == i + 1)).mpr ⟨mem, by simp⟩
  have all : ∀ w ∈ (connectInputs id (nodeDrivers c id)).filter (fun w => w.targetPort == i + 1),
      w = ⟨d.1, d.2, id, i + 1⟩ := fun w hw => (List.mem_filter.mp hw).elim (uniq w)
  generalize List.filter _ _ = ws at hf hm all ⊢
  cases ws with
  | nil => cases hm
  | cons a ws =>
    obtain rfl := all a (by simp)
    cases ws with
    | nil => rfl
    | cons b ws =>
      have hb := all b (by simp)
      subst b
      exact False.elim (Nat.lt_irrefl _ ((List.pairwise_cons.mp hf).1 _ List.mem_cons_self))

theorem SoleDriver.mem {c : Config} {id : SourceNodeId} {i : Nat} {d : Drive}
    (h : SoleDriver c id i d) : (⟨d.1, d.2, id, i⟩ : SourceWire) ∈ generatedWires c := by
  have hm : (⟨d.1, d.2, id, i⟩ : SourceWire) ∈
      (incoming c id).filter (fun w => w.targetPort == i) := by rw [h]; simp
  exact (List.mem_filter.mp (List.mem_filter.mp hm).1).1



/-! ## Connectivity against primitive arities -/

def inputCount : SourcePrimitive → Nat
  | .input _ | .constant .. => 0
  | .relational _ => 2
  | .logicalAnd n | .create n => n
  | .mux n _ => n + 1
  | .memory r => if r.memory = .block then 6 else 4
  | _ => 1

def outputCount : SourcePrimitive → Nat
  | .output _ | .terminator | .assertion => 0
  | .memory _ => 2
  | .expand widths _ => widths.length
  | _ => 1

def Available (c : Config) (d : Drive) : Prop :=
  ∃ prim, (⟨d.1, prim⟩ : SourceNode) ∈ generatedNodes c ∧ 0 < d.2 ∧ d.2 ≤ outputCount prim

def Wired (c : Config) (ns : List SourceNode) : Prop :=
  ∀ n ∈ ns, (nodeDrivers c n.id).length = inputCount n.primitive ∧
    ∀ d ∈ nodeDrivers c n.id, Available c d

theorem Available.present {c : Config} {id : SourceNodeId} {pin : Nat}
    (h : Available c (id, pin)) : id ∈ (generatedNodes c).map SourceNode.id := by
  obtain ⟨prim, h, _⟩ := h
  exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem source_one {c : Config} {id : SourceNodeId} {prim : SourcePrimitive}
    (hm : (⟨id, prim⟩ : SourceNode) ∈ generatedNodes c)
    (hc : outputCount prim = 1) : Available c (id, 1) :=
  ⟨prim, hm, Nat.zero_lt_one, Nat.le_of_eq hc.symm⟩

theorem input_available (c : Config) (name : String) (h : name ∈ inputPorts c) :
    Available c (.input name, 1) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  apply source_one (prim := .input (i+1)) _ rfl
  have hm : (⟨.input (inputPorts c)[i], .input (i+1)⟩ : SourceNode) ∈
      (inputPorts c).mapIdx (fun j n => (⟨.input n, .input (j+1)⟩ : SourceNode)) :=
    List.mem_mapIdx.mpr ⟨i, hi, rfl⟩
  simp only [generatedNodes, List.mem_append, hm, true_or]

theorem output_present (c : Config) (name : String) (h : name ∈ outputPorts c) :
    SourceNodeId.output name ∈ (generatedNodes c).map SourceNode.id := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have hm : (⟨.output (outputPorts c)[i], .output (i+1)⟩ : SourceNode) ∈
      (outputPorts c).mapIdx (fun j n => (⟨.output n, .output (j+1)⟩ : SourceNode)) :=
    List.mem_mapIdx.mpr ⟨i, hi, rfl⟩
  refine List.mem_map.mpr ⟨⟨.output (outputPorts c)[i], .output (i+1)⟩, ?_, rfl⟩
  simp only [generatedNodes, List.mem_append, hm, or_true, true_or]

theorem unsigned_available (c : Config) (p : SourcePort) :
    Available c (.unsignedAddress p, 1) := by
  apply source_one (prim := .reinterpretUnsigned) _ rfl
  cases p <;> simp [generatedNodes]

theorem local_available (c : Config) (p : SourcePort) (r w : Nat)
    (hs : localAddressNodes p r w ⊆ generatedNodes c) :
    Available c (localAddressSource p r w, 1) ∧ Wired c (localAddressNodes p r w) := by
  have hu := unsigned_available c p
  unfold localAddressNodes at hs ⊢
  unfold localAddressSource
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte] at hs ⊢
    refine ⟨source_one (hs (by exact List.mem_cons_of_mem _ List.mem_cons_self)) rfl, ?_⟩
    simp [Wired, nodeDrivers, inputCount, hu]
  · simp only [hr, ↓reduceIte] at hs ⊢
    have hy : Available c (.rowSlice p, 1) :=
      source_one (prim := .sliceLower r 0) (hs (by simp)) rfl
    by_cases hlt : r < w <;> simp only [hlt, ↓reduceIte] at hs ⊢
    · refine ⟨source_one (prim := .convertUnsigned w) (hs (by simp)) rfl, ?_⟩
      simp [Wired, nodeDrivers, inputCount, hu, hy]
    · exact ⟨hy, by simp [Wired, nodeDrivers, inputCount, hu]⟩

theorem range_available (c : Config) (p : SourcePort) (d l : Nat)
    (hs : rangeNodes p d l ⊆ generatedNodes c) :
    Available c (.legalAddress p, 1) ∧ Wired c (rangeNodes p d l) := by
  have hv := source_one (id := .invalidValue p) (prim := .constant (d-1) (max 1 (ceilLog2 d)))
    (hs (by simp [rangeNodes])) rfl
  have hc := source_one (id := .invalidCompare p) (prim := .relational .greater)
    (hs (by simp [rangeNodes])) rfl
  have hr := source_one (id := .invalidRegister p) (prim := .delay l true)
    (hs (by simp [rangeNodes])) rfl
  exact ⟨source_one (prim := .inverter) (hs (by simp [rangeNodes])) rfl,
    by simp [Wired, rangeNodes, nodeDrivers, inputCount, -Prod.forall, hv, hc, hr, unsigned_available]⟩

theorem assertion_wired (c : Config) (p : SourcePort)
    (hs : assertionNodes p ⊆ generatedNodes c) (hr : Available c (.legalAddress p, 1)) :
    Wired c (assertionNodes p) := by
  have hg := source_one (id := .simulationGateway p) (prim := .gatewayOut)
    (hs (by simp [assertionNodes])) rfl
  simp [Wired, assertionNodes, nodeDrivers, inputCount, hg, hr]

theorem valid_available (c : Config) (p : SourcePort) (l : Nat)
    (hs : validNodes c p l ⊆ generatedNodes c) (hr : Available c (.legalAddress p, 1))
    (he : Available c (.controlSlice (if p = .a then .ena else .enb), 1)) :
    Available c (.validDelay p, 1) ∧ Wired c (validNodes c p l) := by
  have hen := source_one (id := .readEnable p) (prim := .delay l true)
    (hs (by simp [validNodes])) rfl
  have ha := source_one (id := .accepted p) (prim := .logicalAnd 2)
    (hs (by simp [validNodes])) rfl
  exact ⟨source_one (prim := .delay c.ramLatency true) (hs (by simp [validNodes])) rfl,
    by simp [Wired, validNodes, nodeDrivers, inputCount, -Prod.forall, he, hen, ha, hr]⟩

theorem bank_subset (c : Config) (b : Nat) (hb : b < bankCount c) :
    bankNodes c b ⊆ generatedNodes c := by
  intro n hn
  have hm : n ∈ (List.range (bankCount c)).flatMap (bankNodes c) :=
    List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, hn⟩
  simp only [generatedNodes, List.mem_append, hm, or_true, true_or]

theorem bus_available (c : Config) (b : Nat) (hb : b < bankCount c) (p : SourcePort) :
    Available c (.bussify b p, 1) := by
  apply source_one (prim := .create (chunkCount c)) (bank_subset c b hb ?_) rfl
  cases p <;> simp [bankNodes]

theorem multi_available (c : Config) (h : multibank c = true) (p : SourcePort) :
    Available c (.bankRegister p, 1) ∧ Available c (.readSelector p, 1) ∧
    Available c (.bankSlice p, 1) := by
  cases p
  · exact ⟨source_one (prim := .delay (aAddressDelay c) true) (by simp [generatedNodes, h]) rfl,
      source_one (prim := .delay c.ramLatency true) (by simp [generatedNodes, h]) rfl,
      source_one (prim := .sliceLower (bankBits c) (aRowBits c)) (by simp [generatedNodes, h]) rfl⟩
  · exact ⟨source_one (prim := .delay (bAddressDelay c) true) (by simp [generatedNodes, h]) rfl,
      source_one (prim := .delay c.ramLatency true) (by simp [generatedNodes, h]) rfl,
      source_one (prim := .sliceLower (bankBits c) (bRowBits c)) (by simp [generatedNodes, h]) rfl⟩


theorem wired_append (c : Config) (xs ys : List SourceNode) :
    Wired c (xs ++ ys) ↔ Wired c xs ∧ Wired c ys := by
  simp only [Wired, List.forall_mem_append]

theorem wired_if (c : Config) (P : Prop) [Decidable P] (xs : List SourceNode) :
    Wired c (if P then xs else []) ↔ (P → Wired c xs) := by
  split <;> simp_all [Wired]

theorem wired_flat (c : Config) (n : Nat) (f : Nat → List SourceNode) :
    Wired c ((List.range n).flatMap f) ↔ (∀ i, i < n → Wired c (f i)) := by
  simp only [Wired, List.forall_mem_flatMap, List.mem_range]

theorem stage_subset (c : Config) (p : SourcePort) (hm : multibank c = true)
    (s : Nat) (hs : s < ceilDiv (bankBits c) 4) :
    muxStageNodes p (if p = .a then totalWidth c else bTotalWidth c) (bankBits c)
      (bankCount c) s ⊆ generatedNodes c := by
  intro n hn
  have hx : n ∈ muxNodes p (if p = .a then totalWidth c else bTotalWidth c)
      (bankBits c) (bankCount c) := List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, hn⟩
  cases p <;> simp only [↓reduceIte, reduceCtorEq] at hx <;>
    simp only [generatedNodes, List.mem_append, hm, ↓reduceIte, hx, or_true, true_or]

theorem stage_next (c : Config) (s : Nat) :
    stageSize c (s + 1) = ceilDiv (stageSize c s) (muxRadix c s) := rfl

theorem stage_pos (c : Config) (h : c.Legal) (s : Nat) : 0 < stageSize c s := by
  induction s with
  | zero => exact ceilDiv_positive _ _ h.1 (maxA_pos c h)
  | succ s ih => exact ceilDiv_positive _ _ ih (Nat.two_pow_pos _)

theorem stage_available (c : Config) (p : SourcePort) (hm : multibank c = true)
    (s : Nat) (hs : s ≤ ceilDiv (bankBits c) 4) (i : Nat) (hi : i < stageSize c s) :
    Available c (stageData p s i, 1) := by
  cases s with
  | zero => exact bus_available c i hi p
  | succ s =>
    apply source_one (prim := .mux (muxRadix c s) 0) (stage_subset c p hm s hs ?_) rfl
    unfold muxStageNodes
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem selected_available (c : Config) (h : c.Legal) (p : SourcePort) :
    Available c (selectedData c p, 1) := by
  unfold selectedData
  split
  · rename_i hm
    exact stage_available c p hm _ (Nat.le_refl _) 0 (stage_pos c h _)
  · exact bus_available c 0 (stage_pos c h 0) p

theorem mux_slice_available (c : Config) (p : SourcePort) (hm : multibank c = true)
    (s : Nat) (hs : s < ceilDiv (bankBits c) 4) : Available c (.muxBits p s, 1) := by
  apply source_one (prim := .sliceLower (min 4 (bankBits c - 4*s)) (4*s))
    (stage_subset c p hm s hs ?_) rfl
  simp [muxStageNodes]

theorem mux_data_available (c : Config) (p : SourcePort) (hm : multibank c = true)
    (s : Nat) (hs : s < ceilDiv (bankBits c) 4) (g i : Nat)
    (hg : g < stageSize c (s+1)) (hi : i < muxRadix c s) :
    Available c (muxData c p s (g+1) i) := by
  simp only [muxData, Nat.add_sub_cancel]
  split
  · rename_i h
    exact stage_available c p hm s (by omega) _ h
  · rename_i h
    have hpad : stageSize c s < muxRadix c s * stageSize c (s+1) := by
      have := Nat.mul_le_mul_right (muxRadix c s) hg
      rw [Nat.succ_mul, Nat.mul_comm (stageSize c (s+1))] at this
      omega
    apply source_one (prim := .constant 0 (if p = .a then totalWidth c else bTotalWidth c))
      (stage_subset c p hm s hs ?_) rfl
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_ite_nil_right.mpr ⟨hpad, List.mem_cons_self⟩))

theorem mux_wired (c : Config) (p : SourcePort) (hm : multibank c = true) (width : Nat) :
    Wired c (muxNodes p width (bankBits c) (bankCount c)) := by
  apply (wired_flat _ _ _).mpr
  intro s hs
  unfold muxStageNodes
  rw [wired_append, wired_append, wired_if]
  refine ⟨⟨?_, fun _ => ?_⟩, ?_⟩
  · simp [Wired, nodeDrivers, inputCount, (multi_available c hm p).2.1]
  · simp [Wired, nodeDrivers, inputCount]
  · intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hn
    refine ⟨by simp [nodeDrivers, inputCount, muxRadix], ?_⟩
    intro d hd
    rw [nodeDrivers] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact mux_slice_available c p hm s hs
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
      exact mux_data_available c p hm s hs g i (List.mem_range.mp hg) (List.mem_range.mp hi)

/-- All stages, including low-first indexing and the partially filled group. -/
theorem mux_connectivity (c : Config) (p : SourcePort) (hm : multibank c = true)
    (s : Nat) (hs : s < ceilDiv (bankBits c) 4) (g : Nat) (hg : g < stageSize c (s+1)) :
    SoleDriver c (.muxBits p s) 1 (.readSelector p, 1) ∧
    SoleDriver c (.mux p s (g+1)) 1 (.muxBits p s, 1) ∧
    ∀ i < muxRadix c s, SoleDriver c (.mux p s (g+1)) (i+2)
      (if g * muxRadix c s + i < stageSize c s then (stageData p s (g * muxRadix c s + i), 1)
       else (.muxZero p s, 1)) := by
  have hx := (stage_available c p hm (s+1) hs g hg).present
  refine ⟨sole_of_index _ _ (mux_slice_available c p hm s hs).present 0 _ rfl,
    sole_of_index _ _ hx 0 _ rfl, fun i hi => sole_of_index _ _ hx (i+1) _ ?_⟩
  simp [stageData, nodeDrivers, hi, muxData]


theorem legalA_available (c : Config) :
    Available c (.legalAddress .a, 1) ∧ Wired c (rangeNodes .a c.depth (aAddressDelay c)) :=
  range_available c _ _ _ (by
    intro n hn
    simp only [generatedNodes, List.mem_append, hn, or_true, true_or])

theorem legalB_available (c : Config) (h : hasRangeB c = true) :
    Available c (.legalAddress .b, 1) ∧ Wired c (rangeNodes .b (depthB c) (bAddressDelay c)) :=
  range_available c _ _ _ (by
    intro n hn
    simp only [generatedNodes, List.mem_append, h, ↓reduceIte, hn, or_true, true_or])

theorem transpose_subset (c : Config) : transposeNodes c ⊆ generatedNodes c := by
  intro n hn
  simp only [generatedNodes, List.mem_append, hn, or_true, true_or]

theorem permuteB_block (c : Config) (h : c.Legal) (hp : permuteB c = true) : c.memory = .block := by
  cases hm : c.memory with
  | block => rfl
  | distributed => simp [permuteB, h.2.2.2.2.1 hm] at hp

theorem control_available (c : Config) (s : SourceSignal) (hs : s ∈ controlSignals c) :
    Available c (.controlSlice s, 1) := by
  apply source_one (prim := .sliceTopBit) _ rfl
  have hx : (⟨.controlSlice s, .sliceTopBit⟩ : SourceNode) ∈
      (controlSignals c).map (fun t => (⟨.controlSlice t, .sliceTopBit⟩ : SourceNode)) :=
    List.mem_map.mpr ⟨s, hs, rfl⟩
  simp only [generatedNodes, List.mem_append, hx, or_true, true_or]

theorem signal_available (c : Config) (s : SourceSignal) (hs : s ∈ bankSignals c) :
    Available c (signalSource c s, 1) := by
  cases s with
  | addra => exact (local_available c .a (aRowBits c) (aPhysBits c) (by
      intro n hn
      simp only [generatedNodes, List.mem_append, hn, or_true, true_or])).1
  | addrb => exact (local_available c .b (bRowBits c) (bPhysBits c) (by
      intro n hn
      simp only [generatedNodes, List.mem_append, hn, or_true, true_or])).1
  | dina =>
    rw [signalSource]
    split
    · rename_i hp
      exact source_one (prim := .transpose ((bChunkWidths c).map (List.replicate (laneCount c))))
        (transpose_subset c (by simp [transposeNodes, hp])) rfl
    · exact input_available c _ (by simp [inputPorts])
  | dinb =>
    rw [signalSource]
    split
    · rename_i hp
      exact source_one (prim := .transpose ((chunkWidths c).map (List.replicate (ratioUp c))))
        (transpose_subset c (by simp [transposeNodes, hp])) rfl
    · have hm : c.memory = .block := by simpa [bankSignals] using hs
      exact input_available c _ (by simp [inputPorts, hm])
  | wea | web | ena | enb =>
    apply control_available
    simp [controlSignals, bankSignals] at hs ⊢ <;> first | exact hs | exact hs.1

theorem expand_available (c : Config) (b : Nat) (hb : b < bankCount c)
    (s : SourceSignal) (hs : s ∈ bankSignals c) (i : Nat) (hi : i < (expansionWidths c s).length) :
    Available c (.expand b s, i+1) := by
  have hm : expandNode c b s ∈ (bankSignals c).map (expandNode c b) := List.mem_map_of_mem hs
  exact ⟨(expandNode c b s).primitive, bank_subset c b hb (by
    change expandNode c b s ∈ _
    simp only [bankNodes, List.mem_append, hm, or_true, true_or]), Nat.succ_pos _, hi⟩

def writable (c : Config) (p : SourcePort) : Prop := p = .a ∨ c.memory = .block

theorem group_subset (c : Config) (b g : Nat) (hb : b < bankCount c) (hg : g < replicaCount c)
    (p : SourcePort) (hw : writable c p) :
    writeControlNodes c p (portAsync c p) b (g+1) ⊆ generatedNodes c := by
  intro n hn
  have hm : n ∈ (List.range (replicaCount c)).flatMap
      (fun j => writeControlNodes c p (portAsync c p) b (j+1)) :=
    List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, hn⟩
  apply bank_subset c b hb
  cases p with
  | a =>
    rw [portAsync] at hm
    simp only [bankNodes, List.mem_append, hm, or_true, true_or]
  | b =>
    have he := hw.resolve_left (by decide)
    rw [portAsync] at hm
    simp only [bankNodes, List.mem_append, he, ↓reduceIte, hm, or_true, true_or]

theorem strobe_available (c : Config) (b g : Nat) (hb : b < bankCount c) (hg : g < replicaCount c)
    (p : SourcePort) (hw : writable c p) : Available c (.writeStrobe p b (g+1), 1) := by
  apply source_one (prim := .logicalAnd (2 + (if multibank c then 1 else 0) +
    (if portAsync c p then 1 else 0))) (group_subset c b g hb hg p hw ?_) rfl
  simp [writeControlNodes]

theorem group_wired (c : Config) (b g : Nat) (hb : b < bankCount c) (hg : g < replicaCount c)
    (p : SourcePort) (hw : writable c p) :
    Wired c (writeControlNodes c p (portAsync c p) b (g+1)) := by
  have hs := group_subset c b g hb hg p hw
  have hr : Available c (.legalAddress p, 1) := by
    cases p with
    | a => exact (legalA_available c).1
    | b => exact (legalB_available c (by simp [hasRangeB, hw.resolve_left (by decide)])).1
  have ha : Available c (.expand b (if p = .a then .wea else .web), g+1) := by
    apply expand_available _ _ hb
    · cases p <;> simp_all [bankSignals, writable]
    · cases p <;> simpa [expansionWidths] using hg
  have he : portAsync c p = true →
      Available c (.expand b (if p = .a then .ena else .enb), g+1) := by
    intro hen
    apply expand_available _ _ hb
    · cases p <;> simp_all [bankSignals, writable, portAsync]
    · cases p <;> simpa [expansionWidths] using hg
  have hc (hm : multibank c = true) := source_one (id := .selectCompare p b (g+1))
    (prim := .relational .equal) (hs (by simp [writeControlNodes, hm])) rfl
  unfold writeControlNodes
  rw [wired_append, wired_if]
  constructor
  · intro hm
    have hv := source_one (id := .selectValue p b (g+1)) (prim := .constant b (bankBits c))
      (hs (by simp [writeControlNodes, hm])) rfl
    simp [Wired, nodeDrivers, inputCount, -Prod.forall, hv, (multi_available c hm p).1]
  · cases hm : multibank c <;> cases hen : portAsync c p <;>
      simp_all [Wired, nodeDrivers, inputCount, strobeDrivers, -Prod.forall]

theorem ram_wired (c : Config) (h : c.Legal) (b : Nat) (hb : b < bankCount c) :
    Wired c ((List.range (chunkCount c)).map (ramNode c b)) := by
  intro n hn
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
  have hr := replica_assignment_in_range c h k
  have hc := List.mem_range.mp hk
  have hl := (configuration_chunk_partition c h).2.1
  have a := expand_available c b hb .addra (by simp [bankSignals]) (replicaFor c k)
    (by simpa [expansionWidths] using hr)
  have d := expand_available c b hb .dina (by simp [bankSignals]) k
    (by simpa [expansionWidths, hl] using hc)
  have y := expand_available c b hb .addrb (by simp [bankSignals]) (replicaFor c k)
    (by simpa [expansionWidths] using hr)
  have w := strobe_available c b _ hb hr .a (Or.inl rfl)
  by_cases hm : c.memory = .block
  · have e := expand_available c b hb .dinb (by simp [bankSignals, hm]) k
      (by simpa [expansionWidths, bChunkWidths, hl] using hc)
    have v := strobe_available c b _ hb hr .b (Or.inr hm)
    simp [ramNode, ramParameters, nodeDrivers, inputCount, hm, -Prod.forall, a, d, w, y, e, v]
  · simp [ramNode, ramParameters, nodeDrivers, inputCount, hm, -Prod.forall, a, d, w, y]

theorem bank_wired (c : Config) (h : c.Legal) (b : Nat) (hb : b < bankCount c) :
    Wired c (bankNodes c b) := by
  unfold bankNodes
  simp only [wired_append, wired_if, wired_flat]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, fun g hg => group_wired c b g hb hg .a (Or.inl rfl)⟩,
    fun hm g hg => group_wired c b g hb hg .b (Or.inr hm)⟩, ram_wired c h b hb⟩, ?_⟩
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
    unfold registerNode
    split <;> simp [nodeDrivers, inputCount, signal_available c s hs]
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
    have hm : registerNode c b s ∈ (bankSignals c).map (registerNode c b) := List.mem_map_of_mem hs
    have hr : registerNode c b s ∈ generatedNodes c := bank_subset c b hb (by
      simp only [bankNodes, List.mem_append, hm, true_or])
    have hv : Available c ((registerNode c b s).id, 1) := by
      refine ⟨(registerNode c b s).primitive, hr, Nat.zero_lt_one, ?_⟩
      unfold registerNode
      split <;> exact Nat.le_refl _
    simp [expandNode, nodeDrivers, inputCount, hv]
  · have hr (k : Nat) (hk : k < chunkCount c) : ramNode c b k ∈ generatedNodes c := by
      have hm : ramNode c b k ∈ (List.range (chunkCount c)).map (ramNode c b) :=
        List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
      exact bank_subset c b hb (by simp only [bankNodes, List.mem_append, hm, or_true, true_or])
    simp only [Wired, List.forall_mem_cons, nodeDrivers, inputCount, List.length_map,
      List.length_range, List.forall_mem_map, List.mem_range, List.not_mem_nil, false_implies,
      true_and]

    exact ⟨fun k hk => ⟨_, hr k hk, Nat.zero_lt_one, Nat.le_succ _⟩,
      ⟨fun k hk => ⟨_, hr k hk, Nat.succ_pos _, Nat.le_refl _⟩, fun _ => trivial⟩⟩


theorem valid_drawn (c : Config) (p : SourcePort) (h : portAsync c p = true) :
    validNodes c p (if p = .a then aEnableDelay c else bEnableDelay c) ⊆ generatedNodes c := by
  intro n hn
  cases p <;> simp only [portAsync, ↓reduceIte, reduceCtorEq] at hn h <;>
    simp only [generatedNodes, List.mem_append, h, ↓reduceIte, hn, or_true, true_or]

theorem validA_available (c : Config) (ha : c.asyncA = true) :
    Available c (.validDelay .a, 1) ∧ Wired c (validNodes c .a (aEnableDelay c)) :=
  valid_available c _ _ (valid_drawn c .a ha) (legalA_available c).1
    (control_available c .ena (by simp [controlSignals, ha]))

theorem validB_available (c : Config) (hb : c.asyncB = true) :
    Available c (.validDelay .b, 1) ∧ Wired c (validNodes c .b (bEnableDelay c)) :=
  valid_available c _ _ (valid_drawn c .b hb) (legalB_available c (by simp [hasRangeB, hb])).1
    (control_available c .enb (by simp [controlSignals, hb]))

theorem misc_available (c : Config) (hm : c.misc = true) :
    Available c (.miscDelay1, 1) ∧ Wired c (miscNodes c) := by
  have hs : miscNodes c ⊆ generatedNodes c := by
    intro n hn
    simp only [generatedNodes, hm, ↓reduceIte, List.mem_append, hn, or_true]
  have h0 := source_one (id := .miscDelay0) (prim := .delay (miscLatency c) true)
    (hs (by simp [miscNodes])) rfl
  have hi := input_available c "misci" (by simp [inputPorts, hm])
  exact ⟨source_one (prim := .delay c.ramLatency true) (hs (by simp [miscNodes])) rfl,
    by simp [Wired, miscNodes, nodeDrivers, inputCount, h0, hi]⟩

theorem data_outputs_wired (c : Config) (h : c.Legal) :
    Wired c ((outputPorts c).mapIdx fun i n => ⟨.output n, .output (i+1)⟩) := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hn
  have hx := List.getElem_mem (l := outputPorts c) hi
  generalize (outputPorts c)[i] = name at hx ⊢
  simp only [outputPorts, List.mem_append, List.mem_ite_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with (((rfl | rfl) | ⟨ha, rfl⟩) | ⟨hb, rfl⟩) | ⟨hm, rfl⟩
  · change 1 = 1 ∧ ∀ d ∈ [(if permuteA c then SourceNodeId.transpose "unpack_a"
        else selectedData c .a, 1)], Available c d
    rw [List.forall_mem_singleton]
    refine ⟨rfl, ?_⟩
    split
    · rename_i hp
      exact source_one (prim := .transpose (List.replicate (laneCount c) (bChunkWidths c)))
        (transpose_subset c (by simp [transposeNodes, hp])) rfl
    · exact selected_available c h .a
  · change 1 = 1 ∧ ∀ d ∈ [(if permuteB c then SourceNodeId.transpose "unpack_b"
        else selectedData c .b, 1)], Available c d
    rw [List.forall_mem_singleton]
    refine ⟨rfl, ?_⟩
    split
    · rename_i hp
      exact source_one (prim := .transpose (List.replicate (ratioUp c) (chunkWidths c)))
        (transpose_subset c (by simp [transposeNodes, hp])) rfl
    · exact selected_available c h .b
  · simp [nodeDrivers, inputCount, (validA_available c ha).1]
  · simp [nodeDrivers, inputCount, (validB_available c hb).1]
  · simp [nodeDrivers, inputCount, (misc_available c hm).1]

theorem generated_inputs_wired (c : Config) (h : c.Legal) : Wired c (generatedNodes c) := by
  unfold generatedNodes
  simp only [wired_append, wired_if, wired_flat]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, data_outputs_wired c h⟩, ?_⟩, ?_⟩, ?_⟩,
    (local_available c _ _ _ ?_).2⟩, (local_available c _ _ _ ?_).2⟩,
    (legalA_available c).2⟩, fun hb => (legalB_available c hb).2⟩,
    fun ha => assertion_wired c _ ?_ (legalA_available c).1⟩,
    fun hb => assertion_wired c _ ?_ (legalB_available c ?_).1⟩, ?_⟩,
    bank_wired c h⟩, fun ha => (validA_available c ha).2⟩, fun hb => (validB_available c hb).2⟩,
    fun hm => ⟨⟨?_, mux_wired c .a hm _⟩, mux_wired c .b hm _⟩⟩,
    fun hm => (misc_available c hm).2⟩
  · intro n hn
    obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.mp hn
    simp [nodeDrivers, inputCount]
  · have a := input_available c "addra" (by simp [inputPorts])
    have b := input_available c "addrb" (by simp [inputPorts])
    simp [Wired, nodeDrivers, inputCount, a, b]
  · intro hm
    simp [Wired, nodeDrivers, inputCount, unsigned_available,
      (multi_available c hm .a).2.2, (multi_available c hm .b).2.2]
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
    have hi := input_available c (signalName s) (by
      cases s <;> simp [controlSignals, signalName, inputPorts] at hs ⊢ <;> assumption)
    simp [nodeDrivers, inputCount, hi]
  · intro n hn
    simp only [generatedNodes, List.mem_append, hn, or_true, true_or]
  · intro n hn
    simp only [generatedNodes, List.mem_append, hn, or_true, true_or]
  · intro n hn
    simp only [generatedNodes, List.mem_append, ha, ↓reduceIte, hn, or_true, true_or]
  · intro n hn
    simp only [generatedNodes, List.mem_append, hb, ↓reduceIte, hn, or_true, true_or]
  · simp [checkSyncB] at hb
    simp [hasRangeB, hb.1]
  · unfold transposeNodes
    rw [wired_append, wired_if, wired_if]
    constructor
    · intro _
      have hi := input_available c "dina" (by simp [inputPorts])
      simp [Wired, nodeDrivers, inputCount, hi, selected_available c h]
    · intro hp
      have hi := input_available c "dinb" (by simp [inputPorts, permuteB_block c h hp])
      simp [Wired, nodeDrivers, inputCount, hi, selected_available c h]
  · simp [Wired, nodeDrivers, inputCount, (multi_available c hm .a).1, (multi_available c hm .b).1]

/-- Every required input of every actual primitive has exactly one driver
at its specified position. This includes public outports, which are sinks. -/
theorem generated_single_driver (c : Config) (h : c.Legal) (n : SourceNode)
    (hn : n ∈ generatedNodes c) (i : Nat) (hi : i < inputCount n.primitive) :
    ∃ d, (nodeDrivers c n.id)[i]? = some d ∧ Available c d ∧ SoleDriver c n.id (i+1) d := by
  obtain ⟨hl, hv⟩ := generated_inputs_wired c h n hn
  rw [← hl] at hi
  exact ⟨_, List.getElem?_eq_getElem hi, hv _ (List.getElem_mem hi),
    sole_of_index _ _ (List.mem_map_of_mem hn) i _ (List.getElem?_eq_getElem hi)⟩

/-- Conversely every emitted wire connects existing endpoints and both
one-based port indices are in range. -/
theorem generated_endpoints (c : Config) (h : c.Legal) (w : SourceWire) (hw : w ∈ generatedWires c) :
    Available c (w.source, w.sourcePort) ∧
    ∃ prim, (⟨w.target, prim⟩ : SourceNode) ∈ generatedNodes c ∧
      0 < w.targetPort ∧ w.targetPort ≤ inputCount prim := by
  obtain ⟨id, hm, hw⟩ := List.mem_flatMap.mp hw
  rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem] at hm
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hw
  obtain ⟨hl, hv⟩ := generated_inputs_wired c h n hn
  exact ⟨hv _ (List.getElem_mem hi), n.primitive, hn, Nat.succ_pos _, hl ▸ hi⟩

theorem public_data_drivers (c : Config) :
    SoleDriver c (.output "A") 1 (if permuteA c then .transpose "unpack_a" else selectedData c .a, 1) ∧
    SoleDriver c (.output "B") 1 (if permuteB c then .transpose "unpack_b" else selectedData c .b, 1) :=
  ⟨sole_of_index c _ (output_present c "A" (by simp [outputPorts])) 0 _ rfl,
   sole_of_index c _ (output_present c "B" (by simp [outputPorts])) 0 _ rfl⟩


/-- Every raw validation constraint other than the bank count. In particular
neither resolution nor divisibility by maxA is assumed. -/
structure RawReady (r : RawConfig) : Prop where
  order : r.bDataOrder ≠ .other
  fresh : r.cachedSameState = false
  expressions : r.expressionsResolved = true
  active : r.widths.head? ≠ some 0
  nonempty : r.widths ≠ [] ∧ r.depth ≠ 0 ∧ r.initColumns ≠ 0
  columns : r.widths.length = 1 ∨
    (r.initColumns = r.widths.length ∧ r.initColumns = r.binaryPoints.length)
  fanout : r.fanoutDen ≠ 0 ∧ ¬r.fanoutNum < r.fanoutDen ∧ r.fanoutNum.toNat % r.fanoutDen = 0
  integral : r.ratioBitsDen ≠ 0 ∧ r.ratioBitsNum % (r.ratioBitsDen : Int) = 0
  ratio : r.memory = .block → (rawRatioBits r).natAbs ≤ 5
  distributed : r.memory = .distributed → rawRatioBits r = 0
  rows : r.depth % 2 ^ (rawRatioBits r).toNat = 0
  vectors : r.widthRows = 1 ∧ r.binaryPointRows = 1
  widths : r.widths.any (fun w => w < 0) = false
  split : totalWidth (resolvedConfig r) ≠ 0 ∧
    totalWidth (resolvedConfig r) % laneCount (resolvedConfig r) = 0
  layout : layoutWordSize? (resolvedConfig r) ≠ none
  helper : r.widths.length = r.binaryPoints.length
  offsets : totalWidth (resolvedConfig r) < 2^53 ∧ ∀ p ∈ r.binaryPoints, p.natAbs < 2^53
  latency : ¬r.ramLatency < 0
  delay : r.fanLatency < 0 → negativeDelayReached (resolvedConfig r) = false

theorem ready_resolves (r : RawConfig) (h : RawReady r) :
    classify r = .resolved (resolvedConfig r) := by
  have hc : ¬(r.widths.length ≠ 1 ∧ r.binaryPoints.length ≠ 1 ∧
      (r.initColumns ≠ r.widths.length ∨ r.initColumns ≠ r.binaryPoints.length)) := by
    have := h.columns
    omega
  have hr : ¬(r.memory = .block ∧ 5 < (rawRatioBits r).natAbs) :=
    fun hm => Nat.not_lt.mpr (h.ratio hm.1) hm.2
  have hd : ¬(r.memory = .distributed ∧ rawRatioBits r ≠ 0) :=
    fun hm => hm.2 (h.distributed hm.1)
  have hn : ¬(r.fanLatency < 0 ∧ negativeDelayReached (resolvedConfig r) = true) := by
    intro hm
    simp [h.delay hm.1] at hm
  unfold classify
  rw [ite_eq_right hc]
  simp only [h.order, h.fresh, h.expressions, h.active, h.nonempty.1, h.nonempty.2.1,
    h.nonempty.2.2, h.fanout.1, h.fanout.2.1, h.fanout.2.2, h.integral.1, h.integral.2,
    hr, hd, h.rows, h.vectors.1, h.vectors.2, h.widths, h.split.1, h.split.2, h.layout, h.helper,
    (supported_format_iff _ _).mpr h.offsets,
    translation_shape_exact, h.latency, hn, ne_eq, not_true_eq_false, Bool.not_true,
    Bool.false_eq_true, or_self, ↓reduceIte]

/-- CASPER-240 for arbitrary otherwise admissible raw parameters. -/
theorem partial_final_bank_ready (r : RawConfig) (h : RawReady r)
    (deep : maxA (resolvedConfig r) < r.depth) (rem : r.depth % maxA (resolvedConfig r) ≠ 0) :
    classify r = .resolved (resolvedConfig r) ∧
    bankCount (resolvedConfig r) = r.depth / maxA (resolvedConfig r) + 1 ∧
    1 < bankCount (resolvedConfig r) ∧
    r.depth < maxA (resolvedConfig r) * bankCount (resolvedConfig r) := by
  have hr := ready_resolves r h
  have hg := partial_final_bank_geometry _ (classify_resolved_legal _ _ hr) rem
  refine ⟨hr, hg.1, ?_, hg.2⟩
  have hp := maxA_pos _ (classify_resolved_legal _ _ hr)
  rw [hg.1]
  exact Nat.succ_lt_succ (Nat.div_pos (Nat.le_of_lt deep) hp)

/-- The four transpose boundary connections per enabled wide port. -/
theorem transpose_connectivity (c : Config) (b : Nat) (hb : b < bankCount c) :
    (permuteA c = true →
      SoleDriver c (.transpose "pack_a") 1 (.input "dina", 1) ∧
      SoleDriver c (.dataDelay b .dina) 1 (.transpose "pack_a", 1) ∧
      SoleDriver c (.transpose "unpack_a") 1 (selectedData c .a, 1) ∧
      SoleDriver c (.output "A") 1 (.transpose "unpack_a", 1)) ∧
    (permuteB c = true → c.memory = .block →
      SoleDriver c (.transpose "pack_b") 1 (.input "dinb", 1) ∧
      SoleDriver c (.dataDelay b .dinb) 1 (.transpose "pack_b", 1) ∧
      SoleDriver c (.transpose "unpack_b") 1 (selectedData c .b, 1) ∧
      SoleDriver c (.output "B") 1 (.transpose "unpack_b", 1)) := by
  have reg (s : SourceSignal) (hs : s ∈ bankSignals c) :
      (registerNode c b s).id ∈ (generatedNodes c).map SourceNode.id := by
    have hm : registerNode c b s ∈ (bankSignals c).map (registerNode c b) := List.mem_map_of_mem hs
    exact List.mem_map_of_mem (bank_subset c b hb (by simp only [bankNodes, List.mem_append, hm, true_or]))
  constructor
  · intro hp
    have hs := transpose_subset c
    have hx := hs (a := ⟨.transpose "pack_a",
      .transpose ((bChunkWidths c).map (List.replicate (laneCount c)))⟩) (by simp [transposeNodes, hp])
    have hy := hs (a := ⟨.transpose "unpack_a",
      .transpose (List.replicate (laneCount c) (bChunkWidths c))⟩) (by simp [transposeNodes, hp])
    refine ⟨sole_of_index c _ (List.mem_map_of_mem hx) 0 _ rfl,
      sole_of_index c _ (reg .dina (by simp [bankSignals])) 0 _ ?_,
      sole_of_index c _ (List.mem_map_of_mem hy) 0 _ rfl, ?_⟩
    · simp [registerNode, signalIsData, nodeDrivers, signalSource, hp]
    · simpa [hp] using (public_data_drivers c).1
  · intro hp hw
    have hs := transpose_subset c
    have hx := hs (a := ⟨.transpose "pack_b",
      .transpose ((chunkWidths c).map (List.replicate (ratioUp c)))⟩) (by simp [transposeNodes, hp])
    have hy := hs (a := ⟨.transpose "unpack_b",
      .transpose (List.replicate (ratioUp c) (chunkWidths c))⟩) (by simp [transposeNodes, hp])
    refine ⟨sole_of_index c _ (List.mem_map_of_mem hx) 0 _ rfl,
      sole_of_index c _ (reg .dinb (by simp [bankSignals, hw])) 0 _ ?_,
      sole_of_index c _ (List.mem_map_of_mem hy) 0 _ rfl, ?_⟩
    · simp [registerNode, signalIsData, nodeDrivers, signalSource, hp]
    · simpa [hp] using (public_data_drivers c).2

theorem assertion_connectivity (c : Config) (p : SourcePort)
    (h : (if p = .a then checkSyncA c else checkSyncB c) = true) :
    SoleDriver c (.simulationGateway p) 1 (.legalAddress p, 1) ∧
    SoleDriver c (.simulationAssertion p) 1 (.simulationGateway p, 1) := by
  have hs : assertionNodes p ⊆ generatedNodes c := by
    intro n hn
    cases p <;> simp only [reduceCtorEq, ↓reduceIte] at h <;>
      simp only [generatedNodes, List.mem_append, h, ↓reduceIte, hn, or_true, true_or]
  have hg : (⟨.simulationGateway p, .gatewayOut⟩ : SourceNode) ∈ generatedNodes c :=
    hs (by simp [assertionNodes])
  have ha : (⟨.simulationAssertion p, .assertion⟩ : SourceNode) ∈ generatedNodes c :=
    hs (by simp [assertionNodes])
  exact ⟨sole_of_index c _ (List.mem_map_of_mem hg) 0 _ rfl,
    sole_of_index c _ (List.mem_map_of_mem ha) 0 _ rfl⟩

/-- No node of the list is a ROM primitive. -/
def NoRom (nodes : List SourceNode) : Prop := ∀ node ∈ nodes, isRom node.primitive = false

theorem noRom_nil : NoRom [] := by
  intro n h
  cases h

theorem noRom_cons (n : SourceNode) (l : List SourceNode) (h1 : isRom n.primitive = false)
    (h2 : NoRom l) : NoRom (n :: l) := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h1
  · exact h2 m hm

theorem noRom_append (a b : List SourceNode) (ha : NoRom a) (hb : NoRom b) : NoRom (a ++ b) := by
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · exact ha n h
  · exact hb n h

theorem noRom_ite (p : Prop) [Decidable p] (a b : List SourceNode) (ha : NoRom a) (hb : NoRom b) :
    NoRom (if p then a else b) := by
  split
  · exact ha
  · exact hb

theorem noRom_flatMap {α : Type} (l : List α) (f : α → List SourceNode) (h : ∀ x, NoRom (f x)) :
    NoRom (l.flatMap f) := by
  intro n hn
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hn
  exact h x n hx

theorem noRom_map {α : Type} (l : List α) (f : α → SourceNode)
    (h : ∀ x, isRom (f x).primitive = false) : NoRom (l.map f) := by
  intro n hn
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
  exact h x

theorem noRom_mapIdx {α : Type} (l : List α) (f : Nat → α → SourceNode)
    (h : ∀ i x, isRom (f i x).primitive = false) : NoRom (l.mapIdx f) := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hn
  exact h _ _

theorem registerNode_noRom (c : Config) (bank : Nat) (s : SourceSignal) :
    isRom (registerNode c bank s).primitive = false := by
  unfold registerNode
  split <;> rfl


theorem writeControlNodes_noRom (c : Config) (port : SourcePort) (async : Bool) (bank group : Nat) :
    NoRom (writeControlNodes c port async bank group) := by
  unfold writeControlNodes
  refine noRom_append _ _ (noRom_ite _ _ _ ?_ noRom_nil) ?_
  · exact noRom_cons _ _ rfl (noRom_cons _ _ rfl noRom_nil)
  · exact noRom_cons _ _ rfl noRom_nil

theorem bankNodes_noRom (c : Config) (bank : Nat) : NoRom (bankNodes c bank) := by
  unfold bankNodes
  refine noRom_append _ _ (noRom_append _ _ (noRom_append _ _ (noRom_append _ _
    (noRom_append _ _ ?_ ?_) ?_) ?_) ?_) ?_
  · exact noRom_map _ _ (registerNode_noRom c bank)
  · exact noRom_map _ _ (fun _ => rfl)
  · exact noRom_flatMap _ _ (fun _ => writeControlNodes_noRom _ _ _ _ _)
  · exact noRom_ite _ _ _ (noRom_flatMap _ _ (fun _ => writeControlNodes_noRom _ _ _ _ _)) noRom_nil
  · exact noRom_map _ _ (fun _ => rfl)
  · exact noRom_cons _ _ rfl (noRom_cons _ _ rfl noRom_nil)

theorem muxNodes_noRom (port : SourcePort) (width bankBits banks : Nat) :
    NoRom (muxNodes port width bankBits banks) := by
  unfold muxNodes
  refine noRom_flatMap _ _ (fun stage => ?_)
  unfold muxStageNodes
  refine noRom_append _ _ (noRom_append _ _ (noRom_cons _ _ rfl noRom_nil)
    (noRom_ite _ _ _ (noRom_cons _ _ rfl noRom_nil) noRom_nil)) (noRom_map _ _ (fun _ => rfl))

theorem localAddressNodes_noRom (port : SourcePort) (rowBits physBits : Nat) :
    NoRom (localAddressNodes port rowBits physBits) := by
  unfold localAddressNodes
  refine noRom_ite _ _ _ (noRom_cons _ _ rfl (noRom_cons _ _ rfl noRom_nil))
    (noRom_append _ _ (noRom_cons _ _ rfl noRom_nil)
      (noRom_ite _ _ _ (noRom_cons _ _ rfl noRom_nil) noRom_nil))

theorem literal_noRom (nodes : List SourceNode) (h : nodes.all (fun n => !isRom n.primitive) = true) :
    NoRom nodes := by
  intro n hn
  have := List.all_eq_true.mp h n hn
  simpa using this

/-- CASPER-039/040/347: no generated block is a ROM. Every bank strobe is a
Boolean `a=b` comparison and an AND, for every bank count. -/
theorem generated_decode_has_no_rom (c : Config) :
    ∀ node ∈ generatedNodes c, isRom node.primitive = false := by
  show NoRom _
  unfold generatedNodes
  refine noRom_append _ _ (noRom_append _ _ (noRom_append _ _ (noRom_append _ _
    (noRom_append _ _ (noRom_append _ _ (noRom_append _ _ (noRom_append _ _
    (noRom_append _ _ (noRom_append _ _ (noRom_append _ _ (noRom_append _ _
    (noRom_append _ _ (noRom_append _ _ (noRom_append _ _ (noRom_append _ _
    ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact noRom_mapIdx _ _ (fun _ _ => rfl)
  · exact noRom_mapIdx _ _ (fun _ _ => rfl)
  · exact literal_noRom _ rfl
  · exact noRom_ite _ _ _ (literal_noRom _ rfl) noRom_nil
  · exact noRom_map _ _ (fun _ => rfl)
  · exact localAddressNodes_noRom _ _ _
  · exact localAddressNodes_noRom _ _ _
  · exact literal_noRom _ rfl
  · exact noRom_ite _ _ _ (literal_noRom _ rfl) noRom_nil
  · exact noRom_ite _ _ _ (literal_noRom _ rfl) noRom_nil
  · exact noRom_ite _ _ _ (literal_noRom _ rfl) noRom_nil
  · unfold transposeNodes
    exact noRom_append _ _ (noRom_ite _ _ _ (literal_noRom _ rfl) noRom_nil)
      (noRom_ite _ _ _ (literal_noRom _ rfl) noRom_nil)
  · exact noRom_flatMap _ _ (fun bank => bankNodes_noRom c bank)
  · exact noRom_ite _ _ _ (literal_noRom _ rfl) noRom_nil
  · exact noRom_ite _ _ _ (literal_noRom _ rfl) noRom_nil
  · exact noRom_ite _ _ _ (noRom_append _ _ (noRom_append _ _ (literal_noRom _ rfl)
      (muxNodes_noRom _ _ _ _)) (muxNodes_noRom _ _ _ _)) noRom_nil
  · exact noRom_ite _ _ _ (literal_noRom _ rfl) noRom_nil


/-- The control slices are single-bit Boolean slices of the input MSB. -/
theorem control_slices_single_bit (c : Config) (s : SourceSignal) (h : s ∈ controlSignals c) :
    (⟨.controlSlice s, .sliceTopBit⟩ : SourceNode) ∈ generatedNodes c := by
  have hm : (⟨.controlSlice s, .sliceTopBit⟩ : SourceNode) ∈
      (controlSignals c).map (fun s => (⟨.controlSlice s, .sliceTopBit⟩ : SourceNode)) :=
    List.mem_map.mpr ⟨s, h, rfl⟩
  simp only [generatedNodes, List.mem_append, hm, true_or, or_true]

/-- CASPER-013: each port's bank register carries that port's own address
latency, and the read selector adds exactly the RAM latency. -/
theorem selector_nodes_follow_address (c : Config) (h : multibank c = true) :
    (⟨.bankRegister .a, .delay (aAddressDelay c) true⟩ : SourceNode) ∈ generatedNodes c ∧
    (⟨.bankRegister .b, .delay (bAddressDelay c) true⟩ : SourceNode) ∈ generatedNodes c ∧
    (⟨.readSelector .a, .delay c.ramLatency true⟩ : SourceNode) ∈ generatedNodes c ∧
    (⟨.readSelector .b, .delay c.ramLatency true⟩ : SourceNode) ∈ generatedNodes c ∧
    (⟨.bankRegister .a, 1, .readSelector .a, 1⟩ : SourceWire) ∈ generatedWires c ∧
    (⟨.bankRegister .b, 1, .readSelector .b, 1⟩ : SourceWire) ∈ generatedWires c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [generatedNodes, h]
  · simp [generatedNodes, h]
  · simp [generatedNodes, h]
  · simp [generatedNodes, h]
  · exact (sole_of_index c _ (multi_available c h .a).2.1.present 0 (.bankRegister .a, 1) rfl).mem
  · exact (sole_of_index c _ (multi_available c h .b).2.1.present 0 (.bankRegister .b, 1) rfl).mem

/-- CASPER-188: with one row per bank the RAM address is the constant zero
`addr_zero_<p>`; the raw address only reaches a terminator (and the range
check). -/
theorem depth_one_address_tied_zero_structure (c : Config) (h : aRowBits c = 0) :
    localAddressSource .a (aRowBits c) (aPhysBits c) = .addressZero .a ∧
    (⟨.addressZero .a, .constant 0 (aPhysBits c)⟩ : SourceNode) ∈ generatedNodes c ∧
    (⟨.unsignedAddress .a, 1, .unusedAddress .a, 1⟩ : SourceWire) ∈ generatedWires c := by
  refine ⟨by simp [localAddressSource, h], ?_, ?_⟩
  · have hl : (⟨.addressZero .a, .constant 0 (aPhysBits c)⟩ : SourceNode) ∈
        localAddressNodes .a (aRowBits c) (aPhysBits c) := by
      simp [localAddressNodes, h]
    simp only [generatedNodes, List.mem_append, hl, true_or, or_true]
  · have hm : (⟨.unusedAddress .a, .terminator⟩ : SourceNode) ∈
        localAddressNodes .a (aRowBits c) (aPhysBits c) := by simp [localAddressNodes, h]
    have ht : (⟨.unusedAddress .a, .terminator⟩ : SourceNode) ∈ generatedNodes c := by
      simp only [generatedNodes, List.mem_append, hm, true_or, or_true]
    exact (sole_of_index c _ (List.mem_map_of_mem ht) 0 (.unsignedAddress .a, 1) rfl).mem

/-- Valid comes only from a port's range and registered EN, for either port. -/
theorem port_valid_structure (c : Config) (p : SourcePort) (h : portAsync c p = true) :
    validWires p ⊆ generatedWires c ∧
    ∀ wire ∈ validWires p, ∀ bank signal, wire.source ≠ .expand bank signal ∧
      wire.source ≠ .replicate bank signal := by
  have hs := valid_drawn c p h
  have he : SourceNodeId.readEnable p ∈ (generatedNodes c).map SourceNode.id :=
    List.mem_map.mpr ⟨_, hs List.mem_cons_self, rfl⟩
  have ha : SourceNodeId.accepted p ∈ (generatedNodes c).map SourceNode.id :=
    List.mem_map.mpr ⟨_, hs (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
  have hd : SourceNodeId.validDelay p ∈ (generatedNodes c).map SourceNode.id :=
    List.mem_map.mpr ⟨_, hs (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
  have ho := output_present c (if p = .a then "dvalida" else "dvalidb")
    (by cases p <;> simp [portAsync] at h <;> simp [outputPorts, h])
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [validWires, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact (sole_of_index c _ he 0 (.controlSlice (if p = .a then .ena else .enb), 1) rfl).mem
    · exact (sole_of_index c _ ha 0 (.readEnable p, 1) rfl).mem
    · exact (sole_of_index c _ ha 1 (.legalAddress p, 1) rfl).mem
    · exact (sole_of_index c _ hd 0 (.accepted p, 1) rfl).mem
    · exact (sole_of_index c _ ho 0 (.validDelay p, 1) (by cases p <;> rfl)).mem
  · intro wire hw bank signal
    simp only [validWires, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp

theorem generated_ram_present (c : Config) (bank chunk : Nat)
    (hb : bank < bankCount c) (hc : chunk < chunkCount c) :
    ramNode c bank chunk ∈ generatedNodes c := by
  have hc' : ramNode c bank chunk ∈ (List.range (chunkCount c)).map (ramNode c bank) :=
    List.mem_map.mpr ⟨chunk, List.mem_range.mpr hc, rfl⟩
  have hbn : ramNode c bank chunk ∈ bankNodes c bank := by
    simp only [bankNodes, List.mem_append, hc', or_true, true_or]
  have hg : ramNode c bank chunk ∈ (List.range (bankCount c)).flatMap (bankNodes c) :=
    List.mem_flatMap.mpr ⟨bank, List.mem_range.mpr hb, hbn⟩
  simp only [generatedNodes, List.mem_append, hg, or_true, true_or]

theorem generated_ram_wiring (c : Config) (bank chunk : Nat)
    (hb : bank < bankCount c) (hc : chunk < chunkCount c)
    (wire : SourceWire) (hw : wire ∈ ramWires c bank chunk) :
    wire ∈ generatedWires c := by
  have hr : SourceNodeId.ram bank chunk ∈ (generatedNodes c).map SourceNode.id :=
    List.mem_map.mpr ⟨ramNode c bank chunk, generated_ram_present c bank chunk hb hc, rfl⟩
  simp only [ramWires, List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨hm, rfl | rfl⟩
  · exact (sole_of_index c _ hr 0 (.expand bank .addra, replicaFor c chunk + 1) rfl).mem
  · exact (sole_of_index c _ hr 1 (.expand bank .dina, chunk + 1) rfl).mem
  · exact (sole_of_index c _ hr 2 (.writeStrobe .a bank (replicaFor c chunk + 1), 1) rfl).mem
  · exact (sole_of_index c _ hr 3 (.expand bank .addrb, replicaFor c chunk + 1) rfl).mem
  · exact (sole_of_index c _ (bus_available c bank hb .a).present chunk (.ram bank chunk, 1)
      (by simp [nodeDrivers, hc])).mem
  · exact (sole_of_index c _ (bus_available c bank hb .b).present chunk (.ram bank chunk, 2)
      (by simp [nodeDrivers, hc])).mem
  · exact (sole_of_index c _ hr 4 (.expand bank .dinb, chunk + 1) (by simp [nodeDrivers, hm])).mem
  · exact (sole_of_index c _ hr 5 (.writeStrobe .b bank (replicaFor c chunk + 1), 1)
      (by simp [nodeDrivers, hm])).mem

/-- Both writable ports, every replica. The AND inputs are listed in
their MATLAB order, including both optional controls. -/
theorem write_strobe_wiring (c : Config) (h : c.Legal) (bank chunk : Nat)
    (hb : bank < bankCount c) (hk : chunk < chunkCount c) (p : SourcePort) (hw : writable c p) :
    let g := replicaFor c chunk + 1
    SoleDriver c (.ram bank chunk) (if p = .a then 3 else 6) (.writeStrobe p bank g, 1) ∧
    incoming c (.writeStrobe p bank g) = connectInputs (.writeStrobe p bank g)
      ([(.expand bank (if p = .a then .wea else .web), g), (.legalAddress p, 1)] ++
       (if multibank c then [(.selectCompare p bank g, 1)] else []) ++
       (if portAsync c p then [(.expand bank (if p = .a then .ena else .enb), g)] else [])) := by
  have hr : SourceNodeId.ram bank chunk ∈ (generatedNodes c).map SourceNode.id :=
    List.mem_map.mpr ⟨ramNode c bank chunk, generated_ram_present c bank chunk hb hk, rfl⟩
  refine ⟨?_, incoming_exact c _ (strobe_available c bank _
    hb (replica_assignment_in_range c h chunk) p hw).present⟩
  cases p with
  | a => exact sole_of_index c _ hr 2 _ rfl
  | b => exact sole_of_index c _ hr 5 _ (by simp [nodeDrivers, hw.resolve_left (by decide)])

/-- Independent forward view of the radix tree. Every real input, including
the last bank of an incomplete group, reaches its own pin in the next stage. -/
theorem stage_forward (c : Config) (p : SourcePort) (hm : multibank c = true)
    (s : Nat) (hs : s < ceilDiv (bankBits c) 4) (i : Nat) (hi : i < stageSize c s) :
    SoleDriver c (.mux p s (i / muxRadix c s + 1)) (i % muxRadix c s + 2)
      (stageData p s i, 1) := by
  have hp : 0 < muxRadix c s := Nat.two_pow_pos _
  have hg : i / muxRadix c s < stageSize c (s+1) := by
    rw [stage_next, ceilDiv, Nat.div_lt_iff_lt_mul hp]
    have ht := Nat.lt_div_mul_add (a := stageSize c s + muxRadix c s - 1) hp
    omega
  have hx := (mux_connectivity c p hm s hs _ hg).2.2 _ (Nat.mod_lt i hp)
  rw [Nat.div_add_mod' i (muxRadix c s), ite_eq_left hi] at hx
  exact hx

theorem read_path_root (c : Config) (p : SourcePort) :
    (multibank c = false → selectedData c p = .bussify 0 p) ∧
    (multibank c = true → selectedData c p = .mux p (ceilDiv (bankBits c) 4 - 1) 1) := by
  refine ⟨fun h => by simp [selectedData, h], fun h => ?_⟩
  have hh : 1 < bankCount c := by simpa [multibank] using h
  have hb : 0 < bankBits c := by simp [bankBits, ceilLog2, Nat.not_le.mpr hh]
  have hs := ceilDiv_positive (bankBits c) 4 hb (by decide)
  rw [selectedData, ite_eq_left h]
  cases he : ceilDiv (bankBits c) 4 with
  | zero => omega
  | succ s => rfl

theorem generated_group_wiring (c : Config) (p : SourcePort) (hw : writable c p)
    (b g : Nat) (hb : b < bankCount c) (hg : g < replicaCount c) :
    writeGroupWires c p (portAsync c p) b (g+1) ⊆ generatedWires c := by
  have hs := (strobe_available c b g hb hg p hw).present
  intro w h
  simp only [writeGroupWires, List.mem_append, List.mem_ite_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ((rfl | rfl) | ⟨hm, rfl | rfl | rfl⟩) | ⟨he, rfl⟩
  · exact (sole_of_index c _ hs 0 (.expand b (if p = .a then .wea else .web), g+1) rfl).mem
  · exact (sole_of_index c _ hs 1 (.legalAddress p, 1) rfl).mem
  · have hx := source_one (id := .selectCompare p b (g+1)) (prim := .relational .equal)
      (group_subset c b g hb hg p hw (by simp [writeControlNodes, hm])) rfl
    exact (sole_of_index c _ hx.present 0 (.bankRegister p, 1) rfl).mem
  · have hx := source_one (id := .selectCompare p b (g+1)) (prim := .relational .equal)
      (group_subset c b g hb hg p hw (by simp [writeControlNodes, hm])) rfl
    exact (sole_of_index c _ hx.present 1 (.selectValue p b (g+1), 1) rfl).mem
  · exact (sole_of_index c _ hs 2 (.selectCompare p b (g+1), 1)
      (by simp [nodeDrivers, strobeDrivers, hm])).mem
  · cases hm : multibank c
    · exact (sole_of_index c _ hs 2 (.expand b (if p = .a then .ena else .enb), g+1)
        (by simp [nodeDrivers, strobeDrivers, hm, he])).mem
    · exact (sole_of_index c _ hs 3 (.expand b (if p = .a then .ena else .enb), g+1)
        (by simp [nodeDrivers, strobeDrivers, hm, he])).mem

theorem generated_bank_wiring (c : Config) (b : Nat) (hb : b < bankCount c) :
    bankWires c b ⊆ generatedWires c := by
  intro w hw
  simp only [bankWires, List.mem_append, List.mem_ite_nil_right, List.mem_flatMap,
    List.mem_range] at hw
  rcases hw with ((⟨s, hs, hw⟩ | ⟨g, hg, hw⟩) | ⟨hm, g, hg, hw⟩) | ⟨k, hk, hw⟩
  · have hr : registerNode c b s ∈ (bankSignals c).map (registerNode c b) := List.mem_map_of_mem hs
    have he : expandNode c b s ∈ (bankSignals c).map (expandNode c b) := List.mem_map_of_mem hs
    have hr' := bank_subset c b hb (a := registerNode c b s) (by
      simp only [bankNodes, List.mem_append, hr, true_or])
    have he' := bank_subset c b hb (a := expandNode c b s) (by
      simp only [bankNodes, List.mem_append, he, true_or, or_true])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (sole_of_index c (registerNode c b s).id (List.mem_map_of_mem hr') 0
        (signalSource c s, 1) (by unfold registerNode; split <;> rfl)).mem
    · exact (sole_of_index c (expandNode c b s).id (List.mem_map_of_mem he') 0
        ((registerNode c b s).id, 1) rfl).mem
  · exact generated_group_wiring c .a (Or.inl rfl) b g hb hg hw
  · exact generated_group_wiring c .b (Or.inr hm) b g hb hg hw
  · exact generated_ram_wiring c b k hb hk w hw

/-! ## Default data and arithmetic bounds retained across the layout change -/

def maskInitialScaled (row : Nat) : Int := Int.ofNat row - 2048
def initializerInitialScaled (_row _lane : Nat) : Int := 0

theorem two_pow_div_two_pow_mod_two (e k : Nat) :
    (2 ^ e / 2 ^ k) % 2 = if k = e then 1 else 0 := by
  by_cases hke : k = e
  · subst hke; simp [Nat.div_self (Nat.two_pow_pos k)]
  · rw [ite_eq_right hke]
    by_cases hlt : k < e
    · rw [Nat.pow_div (Nat.le_of_lt hlt) (by decide)]
      have hpos : e - k = (e - k - 1) + 1 := by omega
      rw [hpos, Nat.pow_succ, Nat.mul_mod_left]
    · have hek : e < k := by omega
      rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hek)]

theorem two_pow_ceilLog2_lt_double (banks : Nat) (hb : 2 ≤ banks) :
    2 ^ ceilLog2 banks < 2 * banks := by
  have hn : ¬ banks ≤ 1 := by omega
  have hl := @Nat.log2_self_le (banks - 1) (by omega)
  simp only [ceilLog2, hn, ite_false, Nat.pow_succ]
  omega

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

theorem expanded_head_positive (first : Int) (rest : List Int) (columns : Nat)
    (hf : 0 < first)
    (ht : 0 < ((expandScalar (first :: rest) columns).map Int.toNat).sum) :
    0 < (((expandScalar (first :: rest) columns).map Int.toNat).headD 0) := by
  have hn : 0 < first.toNat := by omega
  by_cases hs : (first :: rest).length = 1
  · rw [expandScalar, ite_eq_left hs] at ht ⊢
    simp only [List.headD_cons, List.map_replicate] at ht ⊢
    cases columns with
    | zero => simp at ht
    | succ n => simpa only [List.replicate_succ, List.headD_cons] using hn
  · rw [expandScalar, ite_eq_right hs]
    simpa only [List.map_cons, List.headD_cons] using hn

theorem zero_latency_without_enable_witness :
    classify { rawInitializerDefaults with asyncA := false, asyncB := false, ramLatency := 0 } =
      .resolved { initializerDefaults with asyncA := false, asyncB := false, ramLatency := 0 } := by decide

theorem log2_plus_two_le (n : Nat) (h : 3 ≤ n) : Nat.log2 n + 2 ≤ n := by
  by_cases hs : n < 6
  · have hc : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · have htwo : 2 ≤ n := by omega
    rw [Nat.log2_def, ite_eq_left htwo]
    have hl := Nat.log2_le_self (n / 2)
    omega

theorem defaults_are_distinct : rawMaskDefaults ≠ rawInitializerDefaults := by
  intro he
  have hx := congrArg RawConfig.depth he
  exact absurd hx (by decide)

theorem wordSize_total_width_bound (c : Config) (h : c.Legal) : totalWidth c ≤ 21420 := by
  obtain ⟨_, hp, hw, _⟩ := wordSize_spec c h
  have hc := (configuration_chunk_partition c h).2.2.2.2
  have hl : (totalWidth c + wordSize c - 1) / wordSize c < 596 := Nat.lt_succ_of_le hc
  have ht := (Nat.div_lt_iff_lt_mul hp).mp hl
  omega

/-! ## Typed redraw keys after evaluation (CASPER-006)

A key records the ordered defaults and explicit arguments after MATLAB
evaluation, including names, classes, array sizes and nested cell boundaries.
Each scalar is supplied in canonical isequaln form, with none for NaN.
Producing these tokens from MATLAB objects and computing hashcell are external.
No injectivity of the supplied 27-bit hash is needed. -/

inductive CacheToken where
  | beginCell (shape : List Nat)
  | endCell
  | leaf (className : String) (shape : List Nat) (values : List (Option String))
  deriving Repr, DecidableEq

structure DrawingKey where
  defaults : List CacheToken
  drawingVersion : Nat
  arguments : List CacheToken
  order : Option DataOrder
  deriving Repr, DecidableEq

abbrev KeyHash := DrawingKey → Fin (2^27)

structure DrawingCache where
  version : Option Nat
  marker : Option (Fin (2^27))
  snapshot : Option DrawingKey
  deriving Repr, DecidableEq

/-- Non-library state persisted by save_state after a completed redraw. -/
def saveDrawing (hash : KeyHash) (key : DrawingKey) : DrawingCache :=
  ⟨some 3, some (hash key), some key⟩

def cacheHit (hash : KeyHash) (cache : DrawingCache) (key : DrawingKey) : Bool :=
  decide (cache.version = some 3) && decide (cache.marker = some (hash key)) &&
    decide (cache.snapshot = some key)

theorem cache_hit_iff (hash : KeyHash) (cache : DrawingCache) (k : DrawingKey) :
    cacheHit hash cache k = true ↔
      cache.version = some 3 ∧ cache.marker = some (hash k) ∧ cache.snapshot = some k := by
  simp [cacheHit, and_assoc]

theorem saved_hit_iff (hash : KeyHash) (saved requested : DrawingKey) :
    cacheHit hash (saveDrawing hash saved) requested = true ↔ saved = requested := by
  rw [cache_hit_iff]
  constructor
  · exact fun h => Option.some.inj h.2.2
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

theorem collision_rejected (hash : KeyHash) (saved requested : DrawingKey)
    (changed : saved ≠ requested) :
    cacheHit hash (saveDrawing hash saved) requested = false := by
  simpa using (mt (saved_hit_iff hash saved requested).mp changed)

theorem legacy_or_invalidated_miss (hash : KeyHash) (c : DrawingCache) (k : DrawingKey)
    (expired : c.version ≠ some 3 ∨ c.marker = none ∨ c.snapshot = none) :
    cacheHit hash c k = false := by
  have miss : cacheHit hash c k ≠ true := by
    intro hit
    obtain ⟨v, m, s⟩ := (cache_hit_iff _ _ _).mp hit
    rcases expired with old | bad | missing
    · exact old v
    · rw [bad] at m
      cases m
    · rw [missing] at s
      cases s
  simpa using miss

def coreKey (r : RawConfig) (defaults arguments : List CacheToken) : DrawingKey :=
  ⟨defaults, 5, arguments, some (resolvedDataOrder r.bDataOrder)⟩

/-- The input flag is the outcome of the versioned test. An invalid
saved data order remains an error before that test. -/
theorem checked_core_hit (hash : KeyHash) (cache : DrawingCache)
    (r : RawConfig) (defaults arguments : List CacheToken) :
    classify { r with cachedSameState := cacheHit hash cache (coreKey r defaults arguments) } =
      .cached ↔ r.bDataOrder ≠ .other ∧
        cache.version = some 3 ∧ cache.marker = some (hash (coreKey r defaults arguments)) ∧
        cache.snapshot = some (coreKey r defaults arguments) := by
  rw [← cache_hit_iff]
  by_cases bad : r.bDataOrder = .other
  · simp [bad, classify]
  by_cases hit : cacheHit hash cache (coreKey r defaults arguments) = true
  · simp [bad, hit, classify]
  rw [and_iff_right bad, iff_false_intro hit, iff_false]
  unfold classify
  simp only [bad, hit, Bool.false_eq_true, ↓reduceIte]
  generalize { r with cachedSameState := cacheHit hash cache (coreKey r defaults arguments) } = raw
  have nextStep {α : Type} {p : Prop} [Decidable p] {a b c : α} (ha : a ≠ c) (hb : b ≠ c) :
      (if p then a else b) ≠ c := by
    split <;> assumption
  repeat (first | apply nextStep (by simp) | simp)

/-- Hash collisions on changes of class, shape, or nested defaults all miss.
The function returning 0 for every key maximizes collisions. -/
theorem typed_cache_examples :
    let hash : KeyHash := fun _ => 0
    let k : DrawingKey := ⟨[.beginCell [1,1], .leaf "double" [1,1] [none], .endCell],
      5, [.leaf "double" [1,2] [some "1", some "2"]], some .word⟩
    let c := saveDrawing hash k
    cacheHit hash c k = true ∧
    cacheHit hash c { k with arguments := [.leaf "single" [1,2] [some "1", some "2"]] } = false ∧
    cacheHit hash c { k with arguments := [.leaf "double" [2,1] [some "1", some "2"]] } = false ∧
    cacheHit hash c { k with defaults := [.beginCell [1,1], .leaf "double" [1,1] [some "0"], .endCell] } = false ∧
    cacheHit hash c { k with order := some .tile } = false ∧
    cacheHit hash { c with marker := none } k = false ∧
    cacheHit hash { c with version := some 2 } k = false := by decide

end Casper.BusDualPortRam
