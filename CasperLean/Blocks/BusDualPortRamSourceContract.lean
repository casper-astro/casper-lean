import CasperLean.Blocks.BusDualPortRamContract
import CasperLean.Blocks.BusDualPortRamPacking
import CasperLean.Blocks.BusDualPortRamInitialization
import CasperLean.Blocks.BusDualPortRamPublicShape

/-!
# Source-domain execution, initialization and output timing

`rawExecute` is the complete frontend entry point: cached, empty, actual source
errors, explicitly unresolved boundaries and active resolved circuits remain
separate outcomes. There is no nontermination outcome: the layout search is
total (`classify_never_nonterminating`). A resolved configuration executes on
every input history. There is no input-domain, ROM-lookup or child-correctness
premise, because the fixed decode has no ROM (`generated_decode_has_no_rom`).

The source initial memory gives RAM `bram<bank>_<chunk>` the resolved rows
`bank*maxa ..` (`first_row`). The rows past `last_row` of a partly filled final
bank are zero.
-/

namespace Casper.BusDualPortRam

/-- Register-tree execution for the reachable `bus_replicate` children. Parent
indices may vary by level and output; every root is the same source signal.
No fanout-tree correctness condition is assumed. -/
def replicaEval {A : Type} (parent : Nat → Nat → Nat) (input : Nat → A) :
    Nat → Nat → Nat → Option A
  | 0, time, _ => some (input time)
  | _ + 1, 0, _ => none
  | stages + 1, time + 1, copy => replicaEval parent input stages time (parent stages copy)

theorem replicaEval_exact {A : Type} (parent : Nat → Nat → Nat) (input : Nat → A)
    (stages time copy : Nat) :
    replicaEval parent input stages time copy =
      if time < stages then none else some (input (time - stages)) := by
  induction stages generalizing time copy with
  | zero => simp [replicaEval]
  | succ stages ih =>
    cases time with
    | zero => simp [replicaEval]
    | succ time => simpa [replicaEval] using ih time (parent stages copy)

/-- Resolving startup absence to the zero-initialized register value yields
the clock-delay semantics used at every registered pin. -/
theorem replica_matches_clockDelay {A : Type} (zero : A) (parent : Nat → Nat → Nat)
    (input : Nat → A) (stages time copy : Nat) :
    (replicaEval parent input stages time copy).getD zero =
      clockDelay zero stages input time := by
  rw [replicaEval_exact]
  by_cases h : time < stages <;> simp [clockDelay, h]

/-- The `bus_replicate` trees of the local address, WE and EN reach every tile
of every bank with the signal delayed by its own register latency, for every
parent-index assignment. -/
theorem ram_pin_child_composition {M : Type} (c : Config) (input : Nat → PublicInput M)
    (parent : Nat → Nat → Nat) (bank chunk time : Nat) :
    (replicaEval parent (fun t => (input t).addra % 2 ^ aRowBits c)
      (aAddressDelay c) time (replicaFor c chunk)).getD 0 =
        (ramPins c input bank chunk time).a.address ∧
    (replicaEval parent (fun t => (input t).addrb % 2 ^ bRowBits c)
      (bAddressDelay c) time (replicaFor c chunk)).getD 0 =
        (ramPins c input bank chunk time).b.address ∧
    (replicaEval parent (fun t => (input t).wea) (aWriteDelay c) time
      (replicaFor c chunk)).getD false = weA c input time ∧
    (replicaEval parent (fun t => (input t).web) (bWriteDelay c) time
      (replicaFor c chunk)).getD false = weB c input time ∧
    (replicaEval parent (fun t => (input t).ena) (aEnableDelay c) time
      (replicaFor c chunk)).getD false = enA c input time ∧
    (replicaEval parent (fun t => (input t).enb) (bEnableDelay c) time
      (replicaFor c chunk)).getD false = enB c input time := by
  exact ⟨replica_matches_clockDelay _ _ _ _ _ _, replica_matches_clockDelay _ _ _ _ _ _,
    replica_matches_clockDelay _ _ _ _ _ _, replica_matches_clockDelay _ _ _ _ _ _,
    replica_matches_clockDelay _ _ _ _ _ _, replica_matches_clockDelay _ _ _ _ _ _⟩

/-- The executed tile is the generated `Dual Port RAM`: tile widths, depth,
latency, Read Before Write on both ports, and no RAM enable ports. -/
theorem generated_ram_execution_parameters {M : Type} (c : Config) (bank chunk : Nat) :
    (ramParameters c bank chunk).aWidth = aChunkWidth c chunk ∧
    (ramParameters c bank chunk).bWidth = bChunkWidth c chunk ∧
    (ramParameters c bank chunk).depth = bankDepth c ∧
    (ramParameters c bank chunk).latency = c.ramLatency ∧
    (ramParameters c bank chunk).readBeforeWriteA = true ∧
    (ramParameters c bank chunk).readBeforeWriteB = true ∧
    (ramParameters c bank chunk).enablePortA = false ∧
    (ramParameters c bank chunk).enablePortB = false ∧
    ∀ (input : Nat → PublicInput M) time,
      (ramPins c input bank chunk time).a.enable = true ∧
      (ramPins c input bank chunk time).b.enable = true := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · simp [ramParameters, aChunkWidth, List.getD_eq_getElem?_getD]
  · simp [ramParameters, bChunkWidth, List.getD_eq_getElem?_getD]

/-! ## Raw frontend execution -/

inductive RawExecution (M : Type) where
  | cached
  | empty
  | sourceError (reason : SourceError)
  | boundary (reason : ModelBoundary)
  | active (config : Config) (value : PublicOutput M)

def rawExecute {M : Type} (raw : RawConfig) (miscZero : M) (initial : InitialMemory)
    (input : Nat → PublicInput M) (time : Nat) : RawExecution M :=
  match classify raw with
  | .cached => .cached
  | .empty => .empty
  | .sourceError reason => .sourceError reason
  | .boundary reason => .boundary reason
  | .resolved c => .active c (execute c miscZero initial input time)

/-- The frontend contract keeps every classified outcome and uses the
event-history semantics for active configurations. -/
def rawSpec {M : Type} (raw : RawConfig) (miscZero : M) (initial : InitialMemory)
    (input : Nat → PublicInput M) (time : Nat) : RawExecution M :=
  match classify raw with
  | .cached => .cached
  | .empty => .empty
  | .sourceError reason => .sourceError reason
  | .boundary reason => .boundary reason
  | .resolved c => .active c (publicSpec c miscZero initial input time)

/-- Exhaustive raw-family refinement, including every empty, error and
boundary class. There is no parameter, history, child-correctness or output
premise. -/
theorem rawExecute_eq_spec {M : Type} (raw : RawConfig) (miscZero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (time : Nat) :
    rawExecute raw miscZero initial input time = rawSpec raw miscZero initial input time := by
  unfold rawExecute rawSpec
  cases classify raw <;> simp only [execute_eq_publicSpec]

def rawInputPorts (raw : RawConfig) : List String :=
  match classify raw with | .resolved c => inputPorts c | _ => []
def rawOutputPorts (raw : RawConfig) : List String :=
  match classify raw with | .resolved c => outputPorts c | _ => []

/-- Successful empty initialization really clears the interface. Cached and
failed invocations are outcomes, not newly generated zero-port hardware. -/
theorem empty_family_contract {M : Type} (raw : RawConfig) (h : classify raw = .empty)
    (miscZero : M) (initial : InitialMemory) (input : Nat → PublicInput M) (time : Nat) :
    rawExecute raw miscZero initial input time = .empty ∧
    rawInputPorts raw = [] ∧ rawOutputPorts raw = [] := by
  simp [rawExecute, rawInputPorts, rawOutputPorts, h]

/-- Main source-scoped theorem. The only hypothesis is the source
classification. Legality is derived, and there is no input-domain, child
correctness, state-invariant or output premise. -/
theorem source_domain_contract {M : Type} (raw : RawConfig) (c : Config)
    (resolved : classify raw = .resolved c)
    (miscZero : M) (initial : InitialMemory) (input : Nat → PublicInput M) (time : Nat) :
    c.Legal ∧
    rawExecute raw miscZero initial input time = .active c (publicSpec c miscZero initial input time) ∧
    rawInputPorts raw = inputPorts c ∧ rawOutputPorts raw = outputPorts c ∧
    ∀ bank chunk,
      StateContract c.ramLatency (initial bank chunk)
        (eventHistory (ramPins c input bank chunk) time) (bankRun c initial input bank chunk time) := by
  refine ⟨classify_resolved_legal raw c resolved, ?_, ?_, ?_, ?_⟩
  · simp [rawExecute, resolved, execute_eq_publicSpec]
  · simp [rawInputPorts, resolved]
  · simp [rawOutputPorts, resolved]
  · intro bank chunk
    exact run_refines_history _ _ _ _

/-! ## Initialization -/

/-- The `initVector` of `bram<bank>_<chunk>`: physical bit `address` is tile
row `address / wA` and tile bit `address % wA`, i.e. resolved row
`bank*maxa + address / wA` (`first_row`) and A word bit
`aWordBit chunk (address % wA)` (the `pack_a_init` transpose). Rows at or past
`initializedRows` (past `last_row`) are zero. -/
def sourceInitialMemory (c : Config) (rows : Nat → Nat) : InitialMemory :=
  fun bank chunk address =>
    ⟨if address / aChunkWidth c chunk < (ramParameters c bank chunk).initializedRows then
        some ((rows ((ramParameters c bank chunk).initialRowOffset + address / aChunkWidth c chunk)).testBit
          (aWordBit c chunk (address % aChunkWidth c chunk)))
      else some false,
      .initialized (((ramParameters c bank chunk).initialRowOffset + address / aChunkWidth c chunk) *
        totalWidth c + aWordBit c chunk (address % aChunkWidth c chunk))⟩

theorem source_initial_memory_exact (c : Config) (rows : Nat → Nat) (bank chunk address : Nat) :
    (sourceInitialMemory c rows bank chunk address).value =
      if address / aChunkWidth c chunk < min (bankDepth c) (c.depth - bank * maxA c) then
        some ((rows (bank * maxA c + address / aChunkWidth c chunk)).testBit
          (aWordBit c chunk (address % aChunkWidth c chunk)))
      else some false := rfl

/-- The padded rows of a partly filled final bank start at zero. -/
theorem padded_rows_initialized_zero (c : Config) (rows : Nat → Nat) (bank chunk address : Nat)
    (h : c.depth ≤ bank * maxA c + address / aChunkWidth c chunk) :
    (sourceInitialMemory c rows bank chunk address).value = some false := by
  rw [source_initial_memory_exact]
  generalize address / aChunkWidth c chunk = row at h ⊢
  have : ¬ row < min (bankDepth c) (c.depth - bank * maxA c) := by
    rw [Nat.lt_min]
    omega
  simp [this]

theorem initialized_source_contract {M : Type} (raw : RawConfig) (c : Config)
    (resolved : classify raw = .resolved c) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (time : Nat) :
    rawExecute raw miscZero (sourceInitialMemory c rows) input time =
      .active c (publicSpec c miscZero (sourceInitialMemory c rows) input time) :=
  (source_domain_contract raw c resolved miscZero (sourceInitialMemory c rows) input time).2.1

/-- Exact resolved lane conversion, including the source's zero-width skip.
For a positive total width, `encode` receives the number of bits below the
sign bit. This is rational arithmetic; correspondence to MATLAB binary64
expression evaluation and uint64 conversion remains an external boundary. -/
def initialLaneWord : Nat → Int → Initialization.RationalMagnitude → Nat
  | 0, _, _ => 0
  | width + 1, binaryPoint, value => (Initialization.encode width binaryPoint value).toNat

theorem initialLaneWord_bound (width : Nat) (binaryPoint : Int)
    (value : Initialization.RationalMagnitude) :
    initialLaneWord width binaryPoint value < 2 ^ width := by
  cases width with
  | zero => simp [initialLaneWord]
  | succ width =>
    have h := Initialization.resolved_initialization_contract width binaryPoint value
    have lo := h.1
    have hi := h.2.1
    simp only [Initialization.halfRange] at hi
    simp only [initialLaneWord, Nat.pow_succ]
    apply (Int.toNat_lt lo).mpr
    simpa [Int.natCast_mul, Int.mul_comm] using hi

/-- MSB-first source-lane concatenation after rounding, saturation, and
unsigned encoding. Zero-width lanes contribute no bits. -/
def packInitialRow : List Nat → (Nat → Int) → (Nat → Initialization.RationalMagnitude) → Nat → Nat
  | [], _, _, _ => 0
  | width :: widths, binaryPoints, values, lane =>
    initialLaneWord width (binaryPoints lane) (values lane) * 2 ^ widths.sum +
      packInitialRow widths binaryPoints values (lane + 1)

theorem packInitialRow_bound (widths : List Nat) (binaryPoints : Nat → Int)
    (values : Nat → Initialization.RationalMagnitude) (lane : Nat) :
    packInitialRow widths binaryPoints values lane < 2 ^ widths.sum := by
  induction widths generalizing lane with
  | nil => simp [packInitialRow]
  | cons width widths ih =>
    have high := initialLaneWord_bound width (binaryPoints lane) (values lane)
    have low := ih (lane + 1)
    simp only [packInitialRow, List.sum_cons]
    calc
      _ < initialLaneWord width (binaryPoints lane) (values lane) * 2 ^ widths.sum +
          2 ^ widths.sum := Nat.add_lt_add_left low _
      _ = (initialLaneWord width (binaryPoints lane) (values lane) + 1) *
          2 ^ widths.sum := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ width * 2 ^ widths.sum := Nat.mul_le_mul_right _ high
      _ = _ := (Nat.pow_add 2 width widths.sum).symm

/-- Resolved rational initialization packed into A words: the row matrix of
`sourceInitialMemory`. -/
def rationalRows (c : Config) (values : Nat → Nat → Initialization.RationalMagnitude) :
    Nat → Nat :=
  fun row => packInitialRow c.widths (fun lane => (c.binaryPoints[lane]?).getD 0) (values row) 0

/-- Composition of the exact resolved rational initializer with physical
bank/tile partitioning. Raw binary64/uint64 numerical correspondence is not
assumed or claimed by this constructor. -/
def rationalSourceInitialMemory (c : Config)
    (values : Nat → Nat → Initialization.RationalMagnitude) : InitialMemory :=
  sourceInitialMemory c (rationalRows c values)

theorem rationalRows_bound (c : Config) (values : Nat → Nat → Initialization.RationalMagnitude)
    (row : Nat) : rationalRows c values row < 2 ^ totalWidth c :=
  packInitialRow_bound _ _ _ _

/-- End-to-end resolved rational initialization, lane packing, bank/tile
selection, and arbitrary-prefix execution refine the event-history contract
without a child-correctness or output hypothesis. -/
theorem initialized_rational_source_contract {M : Type} (raw : RawConfig) (c : Config)
    (resolved : classify raw = .resolved c) (miscZero : M)
    (values : Nat → Nat → Initialization.RationalMagnitude)
    (input : Nat → PublicInput M) (time : Nat) :
    rawExecute raw miscZero (rationalSourceInitialMemory c values) input time =
      .active c (publicSpec c miscZero (rationalSourceInitialMemory c values) input time) :=
  (source_domain_contract raw c resolved miscZero
    (rationalSourceInitialMemory c values) input time).2.1

/-! ## Free-running read timing -/

theorem readLogA_free_running {wa wb : Nat} (initial : Nat → Cell) (events : Nat → RamPins wa wb)
    (enabled : ∀ s, (events s).a.enable = true) (time index : Nat) :
    (readLogA initial (eventHistory events time))[index]? =
      if index < time then
        some (specifiedReadA initial (eventHistory events (time - 1 - index)) (events (time - 1 - index)))
      else none := by
  induction time generalizing index with
  | zero => simp [eventHistory, readLogA]
  | succ t ih =>
    simp only [eventHistory, readLogA, enabled t, ↓reduceIte]
    cases index with
    | zero => simp
    | succ i =>
      rw [List.getElem?_cons_succ, ih i]
      have e : t + 1 - 1 - (i + 1) = t - 1 - i := by omega
      rw [e]
      by_cases h : i < t
      · have h' : i + 1 < t + 1 := by omega
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ i + 1 < t + 1 := by omega
        simp only [h, h', ↓reduceIte]

theorem readLogB_free_running {wa wb : Nat} (initial : Nat → Cell) (events : Nat → RamPins wa wb)
    (enabled : ∀ s, (events s).b.enable = true) (time index : Nat) :
    (readLogB initial (eventHistory events time))[index]? =
      if index < time then
        some (specifiedReadB initial (eventHistory events (time - 1 - index)) (events (time - 1 - index)))
      else none := by
  induction time generalizing index with
  | zero => simp [eventHistory, readLogB]
  | succ t ih =>
    simp only [eventHistory, readLogB, enabled t, ↓reduceIte]
    cases index with
    | zero => simp
    | succ i =>
      rw [List.getElem?_cons_succ, ih i]
      have e : t + 1 - 1 - (i + 1) = t - 1 - i := by omega
      rw [e]
      by_cases h : i < t
      · have h' : i + 1 < t + 1 := by omega
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ i + 1 < t + 1 := by omega
        simp only [h, h', ↓reduceIte]

/-- A free-running port returns, `latency` clocks later, the read of exactly
the event that is `latency` clocks old; before that it is empty. -/
theorem free_running_outputA {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (events : Nat → RamPins wa wb) (enabled : ∀ s, (events s).a.enable = true) (time : Nat) :
    specifiedOutputA latency initial (eventHistory events time) (events time) =
      if time < latency then none
      else some (specifiedReadA initial (eventHistory events (time - latency)) (events (time - latency))) := by
  by_cases hz : latency = 0
  · subst hz
    simp [specifiedOutputA]
  · simp only [specifiedOutputA, hz, ↓reduceIte, readLogA_free_running initial events enabled]
    by_cases h : time < latency
    · have : ¬ latency - 1 < time := by omega
      simp [h, this]
    · have : latency - 1 < time := by omega
      have e : time - 1 - (latency - 1) = time - latency := by omega
      simp [h, this, e]

theorem free_running_outputB {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (events : Nat → RamPins wa wb) (enabled : ∀ s, (events s).b.enable = true) (time : Nat) :
    specifiedOutputB latency initial (eventHistory events time) (events time) =
      if time < latency then none
      else some (specifiedReadB initial (eventHistory events (time - latency)) (events (time - latency))) := by
  by_cases hz : latency = 0
  · subst hz
    simp [specifiedOutputB]
  · simp only [specifiedOutputB, hz, ↓reduceIte, readLogB_free_running initial events enabled]
    by_cases h : time < latency
    · have : ¬ latency - 1 < time := by omega
      simp [h, this]
    · have : latency - 1 < time := by omega
      have e : time - 1 - (latency - 1) = time - latency := by omega
      simp [h, this, e]

/-- Every tile output of every bank, on both ports: the RAM read of the cycle
`bram_latency` clocks earlier, from the first full pipeline onwards. -/
theorem bank_output_timing {M : Type} (c : Config) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank chunk time : Nat) :
    bankOutputA c initial input bank chunk time =
      (if time < c.ramLatency then none
        else some (specifiedReadA (initial bank chunk)
          (eventHistory (ramPins c input bank chunk) (time - c.ramLatency))
          (ramPins c input bank chunk (time - c.ramLatency)))) ∧
    bankOutputB c initial input bank chunk time =
      (if time < c.ramLatency then none
        else some (specifiedReadB (initial bank chunk)
          (eventHistory (ramPins c input bank chunk) (time - c.ramLatency))
          (ramPins c input bank chunk (time - c.ramLatency)))) := by
  constructor
  · rw [bankOutputA_eq_spec]
    exact free_running_outputA _ _ _ (fun _ => rfl) _
  · rw [bankOutputB_eq_spec]
    exact free_running_outputB _ _ _ (fun _ => rfl) _

theorem busCreate_isSome (widths : List Nat) (responses : List (Option ReadResponse)) :
    (busCreate widths responses).isSome = responses.all Option.isSome := by
  unfold busCreate
  split <;> simp_all

theorem bankBus_isSome {M : Type} (c : Config) (h : 0 < chunkCount c) (initial : InitialMemory)
    (input : Nat → PublicInput M) (bank time : Nat) :
    (bankBusA c initial input bank time).isSome = decide (c.ramLatency ≤ time) ∧
    (bankBusB c initial input bank time).isSome = decide (c.ramLatency ≤ time) := by
  constructor
  · rw [bankBusA, busCreate_isSome]
    by_cases ht : time < c.ramLatency
    · have hn : ¬ c.ramLatency ≤ time := by omega
      simp only [hn, decide_false, List.all_eq_false]
      refine ⟨bankOutputA c initial input bank 0 time, ?_, ?_⟩
      · simp only [List.mem_map, List.mem_range]
        exact ⟨0, h, rfl⟩
      · simp [(bank_output_timing c initial input bank 0 time).1, ht]
    · have hn : c.ramLatency ≤ time := by omega
      simp only [hn, decide_true, List.all_eq_true, List.mem_map, List.mem_range]
      rintro x ⟨k, _, rfl⟩
      simp [(bank_output_timing c initial input bank k time).1, ht]
  · rw [bankBusB, busCreate_isSome]
    by_cases ht : time < c.ramLatency
    · have hn : ¬ c.ramLatency ≤ time := by omega
      simp only [hn, decide_false, List.all_eq_false]
      refine ⟨bankOutputB c initial input bank 0 time, ?_, ?_⟩
      · simp only [List.mem_map, List.mem_range]
        exact ⟨0, h, rfl⟩
      · simp [(bank_output_timing c initial input bank 0 time).2, ht]
    · have hn : c.ramLatency ≤ time := by omega
      simp only [hn, decide_true, List.all_eq_true, List.mem_map, List.mem_range]
      rintro x ⟨k, _, rfl⟩
      simp [(bank_output_timing c initial input bank k time).2, ht]

/-! ## Read multiplexer -/

theorem readSelect_lt {M : Type} (c : Config) (input : Nat → PublicInput M) (time : Nat) :
    readSelectA c input time < 2 ^ bankBits c ∧ readSelectB c input time < 2 ^ bankBits c := by
  constructor
  · simp only [readSelectA, bankSelectA, clockDelay]
    split
    · exact Nat.two_pow_pos _
    · split
      · exact Nat.two_pow_pos _
      · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · simp only [readSelectB, bankSelectB, clockDelay]
    split
    · exact Nat.two_pow_pos _
    · split
      · exact Nat.two_pow_pos _
      · exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- `bank_read_mux` selects bank `selector`, and an unused selector code reads
the zero constant. -/
theorem portBus_select (c : Config) (selector : Nat) (banks : Nat → Option (Nat → Option Bool))
    (h : selector < 2 ^ bankBits c) :
    portBus c selector banks =
      if multibank c then (if selector < bankCount c then banks selector else zeroBus) else banks 0 := by
  unfold portBus
  split
  · rw [radix_mux_selects _ _ _ _ h, getD_range_map]
  · rfl

theorem bankCount_pos (c : Config) (h : c.Legal) : 0 < bankCount c := by
  have h2 := (bank_count_is_ceil c h).2.2
  have hd := h.1
  rcases Nat.eq_zero_or_pos (bankCount c) with h0 | h0
  · rw [h0, Nat.mul_zero] at h2
    omega
  · exact h0

/-- CASPER-039: every resolved configuration (any bank count, enable mode,
memory kind and latency) produces both data outputs from the first full
pipeline onwards, and neither before. -/
theorem public_output_timing {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (time : Nat) :
    (execute c miscZero initial input time).a.isSome = decide (c.ramLatency ≤ time) ∧
    (execute c miscZero initial input time).b.isSome = decide (c.ramLatency ≤ time) := by
  have hc := (chunk_facts c h).2.2.2
  have hb := bankCount_pos c h
  have hs := readSelect_lt c input time
  by_cases ht : time < c.ramLatency
  · have hn : ¬ c.ramLatency ≤ time := by omega
    have s0 : readSelectA c input time = 0 ∧ readSelectB c input time = 0 := by
      simp [readSelectA, readSelectB, clockDelay, ht]
    constructor
    · simp only [execute, Option.isSome_map]
      rw [portBus_select c _ _ hs.1, s0.1]
      simp only [hb, ↓reduceIte]
      split <;> simp [(bankBus_isSome c hc initial input _ time).1, hn]
    · simp only [execute, Option.isSome_map]
      rw [portBus_select c _ _ hs.2, s0.2]
      simp only [hb, ↓reduceIte]
      split <;> simp [(bankBus_isSome c hc initial input _ time).2, hn]
  · have hn : c.ramLatency ≤ time := by omega
    constructor
    · simp only [execute, Option.isSome_map]
      rw [portBus_select c _ _ hs.1]
      simp only [hn, decide_true]
      split
      · split
        · simp [(bankBus_isSome c hc initial input _ time).1, hn]
        · simp [zeroBus]
      · simp [(bankBus_isSome c hc initial input _ time).1, hn]
    · simp only [execute, Option.isSome_map]
      rw [portBus_select c _ _ hs.2]
      simp only [hn, decide_true]
      split
      · split
        · simp [(bankBus_isSome c hc initial input _ time).2, hn]
        · simp [zeroBus]
      · simp [(bankBus_isSome c hc initial input _ time).2, hn]

/-- CASPER-024: a high `dvalid` always accompanies a present data word. -/
theorem valid_implies_output_present {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (initial : InitialMemory) (input : Nat → PublicInput M) (time : Nat) :
    ((execute c miscZero initial input time).dvalidA = some true →
      (execute c miscZero initial input time).a.isSome = true) ∧
    ((execute c miscZero initial input time).dvalidB = some true →
      (execute c miscZero initial input time).b.isSome = true) := by
  have ho := public_output_timing c h miscZero initial input time
  constructor
  · intro hv
    rw [ho.1]
    simp only [execute] at hv
    split at hv
    · simp only [Option.some.injEq, clockDelay] at hv
      split at hv
      · cases hv
      · simp
        omega
    · cases hv
  · intro hv
    rw [ho.2]
    simp only [execute] at hv
    split at hv
    · simp only [Option.some.injEq, clockDelay] at hv
      split at hv
      · cases hv
      · simp
        omega
    · cases hv

end Casper.BusDualPortRam
