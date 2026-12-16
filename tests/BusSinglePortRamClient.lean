import CasperLean.Candidates

/-! Public client: uses only the generated candidate import surface. The
statements below restate the public contract of the 399af2db (drawing
version 6) circuit, so a weakened or substituted certificate theorem fails to
elaborate here. -/
namespace Casper.BusSinglePortRamFamily.Client

open Casper.BusSinglePortRamFamily

/-! ## Frontend: total classification (CASPER-330, CASPER-188) -/

example : classify libraryMaskDefaults = .empty := library_mask_empty

example (raw : RawConfig) :
    (classify raw = .cached ∨ ∃ saved, classify raw = .reusedCore saved) ∨
    classify raw = .empty ∨ (∃ error, classify raw = .sourceError error) ∨
    (∃ boundary, classify raw = .modelBoundary boundary) ∨
    (∃ c, c.Legal ∧ ((classify raw = .ready (.shallow c) ∧ isBanked c = false) ∨
      (classify raw = .ready (.banked (toDual c)) ∧ isBanked c = true))) :=
  configuration_coverage raw

example (depth bits : Nat) (optimization : Optimization) :
    (∃ w, layoutSearch depth bits optimization = .fits w ∧ 0 < bits ∧
      w ∈ wordCandidates depth optimization ∧ bankCount bits w * 40 ≤ 8192 ∧
      wordSize? depth bits optimization = some w) ∨
    (layoutSearch depth bits optimization = .emptyLayout ∧ bits = 0) ∨
    (layoutSearch depth bits optimization = .infeasible ∧ 7344 < bits ∧
      ∀ w ∈ wordCandidates depth optimization, 8192 < bankCount bits w * 40) :=
  layout_search_total depth bits optimization

example : classify { initializerFallbackDefaults with widths := [7345] } =
    .sourceError .layoutInfeasible := oversized_layout_rejected.1

example : classify { initializerFallbackDefaults with depth := 1 } =
    .ready (.shallow (resolvedConfig { initializerFallbackDefaults with depth := 1 })) :=
  depth_one_ready.1

example : classify { initializerFallbackDefaults with depth := 3 } =
    .ready (.shallow (resolvedConfig { initializerFallbackDefaults with depth := 3 })) :=
  depth_three_supported

example : classify { initializerFallbackDefaults with fanoutNum := 3, fanoutDen := 2 } =
    .sourceError .nonIntegerFanout := fractional_fanout_rejected.2.1

example : classify { initializerFallbackDefaults with depth := 65537 } =
    .ready (.banked (toDual (resolvedConfig { initializerFallbackDefaults with depth := 65537 }))) :=
  deep_arrays_banked.1

example (width depth fanLatency ramLatency : Nat) (binaryPoint : Int)
    (memory : MemoryKind) (optimization : Optimization) (registers : Registers)
    (implementations : Implementations) (asyncMode misc : Bool)
    (positive : 0 < width) (bounded : width ≤ 7344) (depthOk : 1 ≤ depth)
    (shallow : depth ≤ maxDepthOf memory) :
    (usefulConfig width depth fanLatency ramLatency binaryPoint memory optimization
      registers implementations asyncMode misc).Legal :=
  usefulConfig_legal width depth fanLatency ramLatency binaryPoint memory optimization
    registers implementations asyncMode misc positive bounded depthOk shallow

/-! ## Geometry and packing -/

example (c : Config) : 0 < rowBits c ∧ c.depth ≤ 2 ^ rowBits c :=
  ⟨row_bits_pos c, depth_le_two_pow_rowBits c⟩

example (c : Config) : c.depth ≤ ramDepth c := (ram_depth_eq c).2.1

example (c : Config) (legal : c.Legal) (shallow : isBanked c = false) :
    (chunkWidths c).sum = totalWidth c := (chunk_partition c legal shallow).1

example (c : Config) (legal : c.Legal) (shallow : isBanked c = false) (bank : Nat) :
    replicaFor c bank < replicaCount c := replica_assignment_in_range c legal shallow bank

example (widths : List Nat) (word : BitWord widths.sum) :
    joinBanks widths (splitBanks widths word) = word := join_splitBanks widths word

example (Addr : Type) (widths : List Nat)
    (memory : Addr → BitWord widths.sum) (address : Addr) :
    joinBanks widths (readBanks widths (splitMemory widths memory) address) =
      memory address := bank_initialization_exact widths memory address

/-! ## The free-running RAM -/

example (Addr : Type) [DecidableEq Addr] (widths : List Nat) (latency : Nat)
    (initial : Addr → BitWord widths.sum)
    (events : Nat → RamEvent Addr widths.sum) (t : Nat) :
    HistoryContract widths latency initial (eventHistory events t)
      (physicalRun widths latency initial events t) :=
  run_refines_history widths latency initial events t

example (Addr : Type) [DecidableEq Addr] (widths : List Nat) (latency : Nat)
    (initial : Addr → BitWord widths.sum)
    (events : Nat → RamEvent Addr widths.sum)
    (enabled : ∀ t, (events t).enable = true) (t : Nat) :
    physicalOutput widths latency (physicalRun widths latency initial events t) (events t) =
      if t < latency then none
      else some (specifiedRead initial (eventHistory events (t - latency)) (events (t - latency))) :=
  free_running_output widths latency initial events enabled t

example (Addr : Type) [DecidableEq Addr] (width : Nat) (initial : Addr → BitWord width)
    (events : Nat → RamEvent Addr width) (clocks : ∀ t, (events t).clock = t) (t : Nat) :
    ((readLog initial (eventHistory events t)).map (fun response => response.clock)).Nodup :=
  readLog_clock_no_duplicates initial events clocks t

example {A : Type} (zero : A) (parent : Nat → Nat → Nat) (input : Nat → A)
    (stages t copy : Nat) :
    (replicaEval parent input stages t copy).getD zero = clockDelay zero stages input t :=
  replica_matches_clockDelay zero parent input stages t copy

/-! ## Source-composed execution -/

example {M : Type} (c : Config) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (s : Nat) :
    (shallowExecute c miscZero rows input (s + c.ramLatency)).identity =
      some (readResponses c rows input s) :=
  every_read_delivered c miscZero rows input s

-- CASPER-024: dvalid is the read token of the free-running RAM.
example {M : Type} (c : Config) (legal : c.Legal) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) :
    (execute c miscZero rows input t).dvalid = some true ↔
      c.asyncMode = true ∧ c.ramLatency ≤ t ∧ regEn c input (t - c.ramLatency) = true ∧
        regAddr c input (t - c.ramLatency) < c.depth ∧
        slicesLegal c (regAddr c input (t - c.ramLatency)) = true :=
  valid_iff_read_token c legal miscZero rows input t

-- CASPER-079: data, dvalid and the misc tag are aligned.
example {M : Type} (c : Config) (legal : c.Legal) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) :
    (execute c miscZero rows input t).data.isSome = decide (c.ramLatency ≤ t) ∧
    (execute c miscZero rows input t).dvalid =
      (if c.asyncMode then some (clockDelay false c.ramLatency (readToken c input) t) else none) ∧
    (execute c miscZero rows input t).misc =
      (if c.misc then some (clockDelay miscZero (miscDelay c) (fun k => (input k).misc) t)
        else none) :=
  aligned_port_timing c legal miscZero rows input t

example (c : Config) : miscDelay c = addrDelay c + c.ramLatency :=
  (misc_delay_eq_address_delay c).1

example {M : Type} (c : Config) (legal : c.Legal) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (hm : c.misc = true) (s : Nat) :
    (execute c miscZero rows input (s + miscDelay c)).misc = some (input s).misc ∧
    regAddr c input (s + miscDelay c - c.ramLatency) = (input s).address ∧
    (execute c miscZero rows input (s + miscDelay c)).data.isSome = true :=
  misc_tag_aligned_with_data c legal miscZero rows input hm s

example {M : Type} (c : Config) (depthOk : 1 ≤ c.depth) (input : Nat → PublicInput M)
    (t : Nat) :
    writeStrobe c input t = true ↔ regWe c input t = true ∧ accepted c input t = true :=
  (write_iff_we_and_accepted c depthOk input t).2.1

-- CASPER-188: a one-row array addresses row zero.
example {M : Type} (c : Config) (one : c.depth = 1) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) :
    ∀ i, (shallowPins c input i t).address = 0 :=
  (depth_one_reads_row_zero c one miscZero rows input t).2.2.1

-- CASPER-013/039/040/077/078/240/347: a deep array is the repaired dual-port core, B idle.
example {M : Type} (c : Config) (banked : isBanked c = true) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    execute c miscZero rows input t =
      projectA (BusDualPortRam.execute (toDual c) miscZero
        (BusDualPortRam.sourceInitialMemory (toDual c) rows) (idleB input) t) :=
  (banked_single_eq_dual_idle_b c banked miscZero rows input t).1

example (c : Config) (hs : isBanked c = false) (i : Nat) (hi : i < chunkCount c) :
    (⟨.ram i, .memory (bankParameters c i)⟩ : Node) ∈ generatedNodes c ∧
    bankWires c i ⊆ generatedWires c :=
  ⟨generated_bank_present c hs i hi, generated_bank_wiring c hs i hi⟩

example (c : Config) (hb : isBanked c = true) :
    (⟨.bankedCore, 1, .dout, 1⟩ : Wire) ∈ generatedWires c :=
  (banked_wrapper_connected c hb).2.2.2.2.2.2.2.2.2.2.2.2.1

example (r : RawConfig) (hit : r.cachedSameState = true) : classify r = .cached :=
  parent_cache_hit r hit

example (r : RawConfig) (saved : BusDualPortRam.Config)
    (present : r.existingCore = some saved) (hit : r.coreCachedSameState = true) :
    bankedOutcome r (BusDualPortRam.classify (toDualRaw r)) = .reusedCore saved :=
  banked_core_reuses_saved r saved present hit

example {M : Type} (c : Config) (hs : isBanked c = false) (ha : c.asyncMode = true)
    (zero : M) (rows : Nat → Nat) (input : Nat → PublicInput M) (u g : Nat)
    (hg : g < replicaCount c) (bad : c.depth ≤ replicaSlice c (regAddr c input u) g) :
    accepted c input u = false ∧ writeStrobe c input u = false ∧
    (execute c zero rows input (u + c.ramLatency)).dvalid = some false :=
  wide_address_rejects_word c hs ha zero rows input u g hg bad

example {M : Type} (c : Config) (h : c.Legal) (zero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat)
    (valid : (execute c zero rows input t).dvalid = some true) :
    ∃ o, responseOrigin c zero rows input t = some o ∧
      (execute c zero rows input t).data = some o.word ∧ o.At rows input (t - c.ramLatency) :=
  (valid_implies_identity c h zero rows input t valid).2.2.2

example : replicatedRows (resolvedConfig wideRaw) 3 = [0, 6] ∧
    (execute (resolvedConfig wideRaw) 0 (fun _ => 0) wideInput 1).dvalid = some false := by
  decide

/-! ## The logical RAM -/

example {M : Type} (c : Config) (legal : c.Legal) (width : c.addrWidth = rowBits c)
    (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) :
    observe c input t (execute c miscZero rows input t) = logicalOutput c miscZero rows input t :=
  refines_logical_ram c legal width miscZero rows input t

example {M : Type} (raw : RawConfig) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) (c : Config)
    (ready : classify raw = .ready (.shallow c)) (width : c.addrWidth = rowBits c) :
    observe c input t (execute c miscZero rows input t) = logicalOutput c miscZero rows input t :=
  (source_refines_logical_ram raw miscZero rows input t).1 c ready width

example {M : Type} (c : Config) (legal : c.Legal) (width : c.addrWidth = rowBits c)
    (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat)
    (valid : (execute c miscZero rows input t).dvalid = some true) :
    (logicalEvent c input (t - c.ramLatency)).token = true :=
  (valid_read_is_logical_word c legal width miscZero rows input t valid).1

/-! ## Witnesses -/

example : (execute (witnessConfig 2) 0 (fun _ => 1) sparseEnable 2).dvalid = some true :=
  sparse_enable_reads_every_clock.1

example : (execute (witnessConfig 1) 0 (fun _ => 0) writeThenRead 1).data = some [some false] ∧
    (execute (witnessConfig 1) 0 (fun _ => 0) writeThenRead 2).data = some [some true] :=
  ⟨read_before_write_witness.1, read_before_write_witness.2.1⟩

example (r : RawConfig) (c : Config) (h : classify r = .ready (.shallow c)) :
    totalWidth c < 2^53 ∧ ∀ p ∈ r.binPoints, p.natAbs < 2^53 :=
  ((classify_ready_checked r).1 c h).2.2.2

example : classify { initializerFallbackDefaults with depth := 65537, binPoints := [2^53] } =
    .sourceError (.banked .unsupportedFixedPointFormat) := by decide

example (r : RawConfig) (hash : BusDualPortRam.KeyHash) (parent child : BusDualPortRam.DrawingKey)
    (defaults args coreDefaults coreArgs : List BusDualPortRam.CacheToken) :
    let req := checkedRequest r hash (BusDualPortRam.saveDrawing hash parent)
      (BusDualPortRam.saveDrawing hash child) defaults args coreDefaults coreArgs
    BusDualPortRam.classify (toDualRaw req) = .cached ↔ r.existingCore.isSome = true ∧
      child = BusDualPortRam.coreKey (toDualRaw r) coreDefaults coreArgs :=
  (independent_typed_hits r hash parent child defaults args coreDefaults coreArgs).2

end Casper.BusSinglePortRamFamily.Client
