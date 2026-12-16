import CasperLean.Blocks.BusSinglePortRamFamilyContract
import CasperLean.Core.Ports

/-!
# The logical single-port RAM and the refinement of the generated circuit

`logicalOutput` (`LogicalRam`) is the specification a user of
`bus_single_port_ram` relies on. It is one flat array of `depth * totalWidth`
bits; word `x` is bits `x*W .. x*W+W-1`. Every control passes through its
own input register (`clockDelay`, zero initialized). A write happens when the
registered WE is high, the registered address is in range and, when `async`
is on, the registered EN is high. A read happens every clock, before that
clock's write, and arrives `bram_latency` clocks later. `dvalid` is the
registered EN AND the range flag, delayed by `bram_latency`. The misc tag is
delayed by the address register and then `bram_latency`.

The specification does not use `shallowPins`, `physicalRun`, bank memories,
read logs, `ramAddress`, `toDual`, `idleB` or any part of the dual-port
circuit. It shares `clockDelay`, the register delays, the widths, and the
`LogicalRead`/`observeRead` result type of the dual-port specification.

`refines_logical_ram` proves that the source-composed circuit `execute`
equals this specification at every clock for every legal configuration with
addrWidth = rowBits —
shallow arrays directly, deep arrays through
`BusDualPortRam.refines_logical_dual_ram` — and every input history. The data
of a read whose registered address is out of range is not constrained
(`LogicalRead.outOfRange`).
-/

namespace Casper.BusSinglePortRamFamily

/-! ## The specification -/

/-- Registered controls of one clock. -/
structure LogicalEvent where
  addr : Nat
  data : Nat
  write : Bool
  token : Bool

def logicalEvent {M : Type} (c : Config) (input : Nat → PublicInput M) (u : Nat) : LogicalEvent :=
  { addr := clockDelay 0 (addrDelay c) (fun t => (input t).address) u
    data := clockDelay 0 (dinDelay c) (fun t => (input t).data) u
    write := clockDelay false (weDelay c) (fun t => (input t).write) u &&
      decide (clockDelay 0 (addrDelay c) (fun t => (input t).address) u < c.depth) &&
      (!c.asyncMode || clockDelay false (enDelay c) (fun t => (input t).enable) u)
    token := clockDelay false (enDelay c) (fun t => (input t).enable) u &&
      decide (clockDelay 0 (addrDelay c) (fun t => (input t).address) u < c.depth) }

/-- Flat memory before the write of clock `u`. Row `x` starts as `rows x`. -/
def memoryAt {M : Type} (c : Config) (rows : Nat → Nat) (input : Nat → PublicInput M) :
    Nat → Nat → Bool
  | 0, z => (rows (z / totalWidth c)).testBit (z % totalWidth c)
  | u + 1, z =>
    if (logicalEvent c input u).write && decide (z / totalWidth c = (logicalEvent c input u).addr)
    then (logicalEvent c input u).data.testBit (z % totalWidth c)
    else memoryAt c rows input u z

structure LogicalOutput (M : Type) where
  data : BusDualPortRam.LogicalRead
  dvalid : Option Bool
  misc : Option M

/-- Read of clock `t - bram_latency`, MSB first. -/
def logicalRead {M : Type} (c : Config) (rows : Nat → Nat) (input : Nat → PublicInput M)
    (t : Nat) : BusDualPortRam.LogicalRead :=
  if t < c.ramLatency then .pending
  else if (logicalEvent c input (t - c.ramLatency)).addr < c.depth then
    .word ((List.range (totalWidth c)).reverse.map (fun i =>
      some (memoryAt c rows input (t - c.ramLatency)
        ((logicalEvent c input (t - c.ramLatency)).addr * totalWidth c + i))))
  else .outOfRange

/-- `LogicalRam`: the complete public behaviour. -/
def logicalOutput {M : Type} (c : Config) (miscZero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) : LogicalOutput M :=
  { data := logicalRead c rows input t
    dvalid := if c.asyncMode then
      some (clockDelay false c.ramLatency (fun u => (logicalEvent c input u).token) t) else none
    misc := if c.misc then some (clockDelay miscZero (miscDelay c) (fun u => (input u).misc) t)
      else none }

/-- What a user observes of a public output: a present word is a read result
when the registered address of its clock was in range. -/
def observe {M : Type} (c : Config) (input : Nat → PublicInput M) (t : Nat)
    (out : PublicOutput M) : LogicalOutput M :=
  { data := BusDualPortRam.observeRead
      (decide ((logicalEvent c input (t - c.ramLatency)).addr < c.depth)) out.data
    dvalid := out.dvalid
    misc := out.misc }

/-! ## Shallow arrays -/

theorem readToken_eq {M : Type} (c : Config) (h : 1 ≤ c.depth) (hw : c.addrWidth = rowBits c)
    (input : Nat → PublicInput M) :
    readToken c input = fun u => (logicalEvent c input u).token := by
  funext u
  simp only [readToken, wordInRange_exact c h hw]
  rfl

theorem writeStrobe_eq {M : Type} (c : Config) (h : 1 ≤ c.depth) (hw : c.addrWidth = rowBits c)
    (input : Nat → PublicInput M)
    (u : Nat) : writeStrobe c input u = (logicalEvent c input u).write := by
  simp only [writeStrobe, accepted, wordInRange_exact c h hw, logicalEvent, Bool.and_assoc]
  rfl

/-- The shallow RAM row `x < depth` holds the logical word `x` at every clock. -/
theorem shallow_memory {M : Type} (c : Config) (h : c.Legal) (hw : c.addrWidth = rowBits c)
    (rows : Nat → Nat)
    (input : Nat → PublicInput M) (u x i : Nat) (hx : x < c.depth) (hi : i < totalWidth c) :
    wordBit (specWord (shallowInitial c rows) (eventHistory (shallowPins c input 0) u) x) i =
      memoryAt c rows input u (x * totalWidth c + i) := by
  have hW := chunkWidths_sum c
  have hpos : 0 < totalWidth c := by omega
  have hdiv : (x * totalWidth c + i) / totalWidth c = x := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hmod : (x * totalWidth c + i) % totalWidth c = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  induction u with
  | zero =>
    simp only [eventHistory, specWord, lastWrite, shallowInitial, hx, ↓reduceIte, memoryAt,
      hdiv, hmod]
    exact wordBit_natWord _ _ _ (by omega)
  | succ u ih =>
    simp only [eventHistory]
    rw [specWord_cons]
    simp only [memoryAt, hdiv, hmod]
    have hcond : ((shallowPins c input 0 u).enable && (shallowPins c input 0 u).write &&
        decide (x = (shallowPins c input 0 u).address)) =
        ((logicalEvent c input u).write && decide (x = (logicalEvent c input u).addr)) := by
      show (true && writeStrobe c input u && decide (x = replicaSlice c (regAddr c input u) (replicaFor c 0))) = _
      rw [writeStrobe_eq c h.1 hw, replicaSlice_exact c hw]
      cases hw : (logicalEvent c input u).write
      · rfl
      · have hlt : regAddr c input u < c.depth := by
          simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq] at hw
          exact hw.1.2
        rw [ramAddress_of_lt c _ hlt]
        rfl
    rw [hcond]
    by_cases hc : ((logicalEvent c input u).write &&
        decide (x = (logicalEvent c input u).addr)) = true
    · simp only [hc, ↓reduceIte]
      exact wordBit_natWord _ _ _ (by omega)
    · simp only [hc]
      exact ih

theorem shallow_word {M : Type} (c : Config) (h : c.Legal) (hw : c.addrWidth = rowBits c)
    (rows : Nat → Nat)
    (input : Nat → PublicInput M) (u x : Nat) (hx : x < c.depth) :
    wordBits (specWord (shallowInitial c rows) (eventHistory (shallowPins c input 0) u) x) =
      (List.range (totalWidth c)).reverse.map
        (fun i => some (memoryAt c rows input u (x * totalWidth c + i))) := by
  unfold wordBits
  rw [show List.range (chunkWidths c).sum = List.range (totalWidth c) by rw [chunkWidths_sum]]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  rw [shallow_memory c h hw rows input u x i hx hi]

theorem shallow_refines {M : Type} (c : Config) (h : c.Legal) (hw : c.addrWidth = rowBits c)
    (hs : isBanked c = false)
    (miscZero : M) (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    observe c input t (execute c miscZero rows input t) =
      logicalOutput c miscZero rows input t := by
  have ht := aligned_port_timing c h miscZero rows input t
  have hdata : BusDualPortRam.observeRead
      (decide ((logicalEvent c input (t - c.ramLatency)).addr < c.depth))
      (execute c miscZero rows input t).data = logicalRead c rows input t := by
    rw [shallow_data c hs (replicaSlice_exact c hw)]
    unfold logicalRead
    by_cases hlt : t < c.ramLatency
    · simp [hlt, BusDualPortRam.observeRead]
    · by_cases hin : (logicalEvent c input (t - c.ramLatency)).addr < c.depth
      · have hin' : regAddr c input (t - c.ramLatency) < c.depth := hin
        simp only [hlt, hin, ↓reduceIte, decide_true, BusDualPortRam.observeRead]
        rw [ramAddress_of_lt c _ hin', shallow_word c h hw rows input _ _ hin']
        rfl
      · simp [hlt, hin, BusDualPortRam.observeRead]
  simp only [observe, logicalOutput]
  rw [hdata, ht.2.1, ht.2.2, readToken_eq c h.1 hw]

/-! ## Deep arrays: the dual-port core with port B idle -/

theorem toDual_ramLatency (c : Config) : (toDual c).ramLatency = c.ramLatency := rfl
theorem toDual_depth (c : Config) : (toDual c).depth = c.depth := rfl
theorem toDual_asyncA (c : Config) : (toDual c).asyncA = c.asyncMode := rfl
theorem toDual_misc (c : Config) : (toDual c).misc = c.misc := rfl
theorem idleB_misc {M : Type} (input : Nat → PublicInput M) (u : Nat) :
    (idleB input u).misc = (input u).misc := rfl

theorem dual_addrA {M : Type} (c : Config) (input : Nat → PublicInput M) (u : Nat) :
    (BusDualPortRam.logicalEvent (toDual c) (idleB input) u).addrA =
      (logicalEvent c input u).addr := rfl

theorem dual_tokenA {M : Type} (c : Config) (input : Nat → PublicInput M) (u : Nat) :
    (BusDualPortRam.logicalEvent (toDual c) (idleB input) u).tokenA =
      (logicalEvent c input u).token := rfl

/-- The core's registered port-A controls are the single-port controls, and
its idle port B never writes. -/
theorem dual_event {M : Type} (c : Config) (input : Nat → PublicInput M) (u : Nat) :
    (BusDualPortRam.logicalEvent (toDual c) (idleB input) u).addrA =
      (logicalEvent c input u).addr ∧
    (BusDualPortRam.logicalEvent (toDual c) (idleB input) u).dataA =
      (logicalEvent c input u).data ∧
    (BusDualPortRam.logicalEvent (toDual c) (idleB input) u).writeA =
      (logicalEvent c input u).write ∧
    (BusDualPortRam.logicalEvent (toDual c) (idleB input) u).tokenA =
      (logicalEvent c input u).token ∧
    (BusDualPortRam.logicalEvent (toDual c) (idleB input) u).writeB = false := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [BusDualPortRam.logicalEvent, BusDualPortRam.clockDelay, idleB]

/-- The core's logical memory is the single-port logical memory; no bit is
ever unknown, because port B never writes. -/
theorem dual_memory {M : Type} (c : Config) (rows : Nat → Nat) (input : Nat → PublicInput M)
    (u z : Nat) :
    BusDualPortRam.memoryAt (toDual c) rows (idleB input) u z =
      some (memoryAt c rows input u z) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    obtain ⟨ha, hd, hw, _, hwB⟩ := dual_event c input u
    have hA : BusDualPortRam.coverA (toDual c)
        (BusDualPortRam.logicalEvent (toDual c) (idleB input) u) z =
        ((logicalEvent c input u).write &&
          decide (z / totalWidth c = (logicalEvent c input u).addr)) := by
      simp only [BusDualPortRam.coverA, hw, ha, toDual_totalWidth]
    have hB : BusDualPortRam.coverB (toDual c)
        (BusDualPortRam.logicalEvent (toDual c) (idleB input) u) z = false := by
      simp only [BusDualPortRam.coverB, hwB, Bool.false_and]
    simp only [BusDualPortRam.memoryAt, memoryAt, hA, hB, hwB, hd, ih, toDual_totalWidth,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hc : ((logicalEvent c input u).write &&
        decide (z / totalWidth c = (logicalEvent c input u).addr)) = true
    · simp [hc]
    · simp [hc]

theorem dual_read {M : Type} (c : Config) (rows : Nat → Nat) (input : Nat → PublicInput M)
    (t : Nat) :
    BusDualPortRam.logicalReadA (toDual c) rows (idleB input) t = logicalRead c rows input t := by
  have hcol : ∀ u, BusDualPortRam.collision (toDual c)
      (BusDualPortRam.logicalEvent (toDual c) (idleB input) u) = false := fun u => by
    simp [BusDualPortRam.collision, (dual_event c input u).2.2.2.2]
  simp only [BusDualPortRam.logicalReadA, logicalRead, toDual_ramLatency, toDual_depth,
    toDual_totalWidth, hcol, dual_addrA, dual_memory, Bool.false_eq_true, ↓reduceIte]

theorem banked_refines {M : Type} (c : Config) (h : c.Legal) (hb : isBanked c = true)
    (miscZero : M) (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    observe c input t (execute c miscZero rows input t) =
      logicalOutput c miscZero rows input t := by
  have hd : (toDual c).Legal := h.2.2.2.2.2 ((isBanked_iff c).mp hb)
  have hr := BusDualPortRam.refines_logical_dual_ram (toDual c) hd miscZero rows (idleB input) t
  have hdata := congrArg BusDualPortRam.LogicalOutput.a hr
  have hvalid := congrArg BusDualPortRam.LogicalOutput.dvalidA hr
  have hmisc := congrArg BusDualPortRam.LogicalOutput.misc hr
  simp only [BusDualPortRam.observe, BusDualPortRam.logicalOutput, toDual_ramLatency,
    toDual_depth, dual_addrA, dual_tokenA, dual_read, toDual_asyncA, toDual_misc,
    dual_miscDelay, dual_clockDelay, idleB_misc] at hdata hvalid hmisc
  rw [(banked_single_eq_dual_idle_b c hb miscZero rows input t).1]
  simp only [observe, logicalOutput, projectA]
  exact congr (congr (congrArg LogicalOutput.mk hdata) hvalid) hmisc

/-! ## Public response provenance, independent of the flat-width hypothesis -/

/-- Ghost data from the actual RAM pipelines. The wrapper retains all
ordered A tiles of the selected child bank, even for equal payloads. -/
inductive ResponseOrigin (c : Config) where
  | shallow (banks : ShallowResponses c)
  | banked (core : BusDualPortRam.ResponseOrigin)

def responseOrigin {M : Type} (c : Config) (zero : M) (rows : Nat → Nat)
    (input : Nat → PublicInput M) (t : Nat) : Option (ResponseOrigin c) :=
  if isBanked c then
    (BusDualPortRam.responseOriginA (toDual c) (BusDualPortRam.sourceInitialMemory (toDual c) rows)
      (idleB input) t).map ResponseOrigin.banked
  else (shallowExecute c zero rows input t).identity.map ResponseOrigin.shallow

def ResponseOrigin.word {c : Config} : ResponseOrigin c → List (Option Bool)
  | .shallow banks => responseBits c banks
  | .banked core => core.word (totalWidth c) (BusDualPortRam.aLaneOf (toDual c))

/-- Actual event identities in bus order. Shallow slices can name
different rows. Deep port A has one selected bank and a common local row. -/
def ResponseOrigin.At {M : Type} {c : Config} (o : ResponseOrigin c)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (u : Nat) : Prop :=
  match o with
  | .shallow banks =>
    isBanked c = false ∧ ∀ i < chunkCount c,
      banks i = specifiedRead (shallowInitial c rows) (eventHistory (shallowPins c input i) u)
        (shallowPins c input i u) ∧
      (banks i).clock = u ∧ (banks i).addressCycle = portCycle (addrDelay c) u ∧
      (banks i).address = replicaSlice c (regAddr c input u) (replicaFor c i)
  | .banked core =>
    let d := toDual c
    isBanked c = true ∧ core.bank = regAddr c input u / BusDualPortRam.maxA d ∧
      core.identities.length = BusDualPortRam.chunkCount d ∧
      ∀ k < BusDualPortRam.chunkCount d,
        core.identities[k]? = some ⟨u, regAddr c input u % BusDualPortRam.maxA d,
          portCycle (addrDelay c) u, portCycle (dinDelay c) u, portCycle (weDelay c) u, none⟩

/-- Every present origin reconstructs the actual public bit list, in order.
An unused selector code can select a padding constant without an origin. -/
theorem public_output_shape {M : Type} (c : Config) (h : c.Legal) (zero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) (o : ResponseOrigin c)
    (ho : responseOrigin c zero rows input t = some o) :
    (execute c zero rows input t).data = some o.word ∧ o.word.length = totalWidth c := by
  cases hb : isBanked c
  · simp only [responseOrigin, hb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at ho
    obtain ⟨banks, he, rfl⟩ := ho
    simp [execute, hb, ShallowOutput.toPublic, he, ResponseOrigin.word, responseBits,
      wordBits, chunkWidths_sum]
  · simp only [responseOrigin, hb, ↓reduceIte, Option.map_eq_some_iff] at ho
    obtain ⟨core, he, rfl⟩ := ho
    have hd := h.2.2.2.2.2 ((isBanked_iff c).mp hb)
    obtain ⟨hw, hl, _⟩ := BusDualPortRam.public_outputA_shape _ hd zero _ _ _ _ he
    rw [(banked_single_eq_dual_idle_b c hb zero rows input t).1]
    exact ⟨hw, hl⟩

/-- In-range reads have an origin even in a bubble or without a valid port.
The identity is recovered from the selected pipelines, independently of
the returned data bits. -/
theorem read_origin {M : Type} (c : Config) (h : c.Legal) (zero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) (ht : c.ramLatency ≤ t)
    (hin : regAddr c input (t - c.ramLatency) < c.depth) :
    ∃ o, responseOrigin c zero rows input t = some o ∧
      (execute c zero rows input t).data = some o.word ∧
      o.At rows input (t - c.ramLatency) := by
  cases hb : isBanked c
  · let o : ResponseOrigin c := .shallow (readResponses c rows input (t - c.ramLatency))
    have ho : responseOrigin c zero rows input t = some o := by
      simp [responseOrigin, hb, shallow_identity, Nat.not_lt.mpr ht, o]
    exact ⟨o, ho, (public_output_shape c h zero rows input t o ho).1,
      hb, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hd := h.2.2.2.2.2 ((isBanked_iff c).mp hb)
    obtain ⟨core, ho, hw, hbank, hn, hi⟩ :=
      BusDualPortRam.read_originA (toDual c) hd zero
        (BusDualPortRam.sourceInitialMemory (toDual c) rows) (idleB input) t ht hin
    refine ⟨.banked core, by simp [responseOrigin, hb, ho], ?_, hb, hbank, hn, hi⟩
    rw [(banked_single_eq_dual_idle_b c hb zero rows input t).1]
    exact hw

/-- Direct port-A projection of the child's validity and ordered tile clocks. -/
theorem banked_valid_projection {M : Type} (c : Config) (h : c.Legal) (hb : isBanked c = true)
    (zero : M) (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat)
    (hv : (execute c zero rows input t).dvalid = some true) :
    ∃ core, responseOrigin c zero rows input t = some (.banked core) ∧
      (execute c zero rows input t).data =
        some (core.word (totalWidth c) (BusDualPortRam.aLaneOf (toDual c))) ∧
      core.bank = regAddr c input (t - c.ramLatency) / BusDualPortRam.maxA (toDual c) ∧
      core.identities.length = BusDualPortRam.chunkCount (toDual c) ∧
      ∀ i < BusDualPortRam.chunkCount (toDual c),
        (core.identities[i]?).map BusDualPortRam.ReadIdentity.clock = some (t - c.ramLatency) := by
  have hd := h.2.2.2.2.2 ((isBanked_iff c).mp hb)
  rw [(banked_single_eq_dual_idle_b c hb zero rows input t).1] at hv ⊢
  obtain ⟨core, ho, hw, hbank, hn, hi⟩ :=
    (BusDualPortRam.valid_implies_identity (toDual c) hd zero
      (BusDualPortRam.sourceInitialMemory (toDual c) rows) (idleB input) t).1 hv
  exact ⟨core, by simp [responseOrigin, hb, ho], hw, hbank, hn, hi⟩

theorem valid_implies_identity {M : Type} (c : Config) (h : c.Legal) (zero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat)
    (hv : (execute c zero rows input t).dvalid = some true) :
    let u := t - c.ramLatency
    c.ramLatency ≤ t ∧ accepted c input u = true ∧ regAddr c input u < c.depth ∧
    ∃ o, responseOrigin c zero rows input t = some o ∧
      (execute c zero rows input t).data = some o.word ∧ o.At rows input u := by
  obtain ⟨ha, ht, hen, hin, hs⟩ := (valid_iff_read_token c h zero rows input t).mp hv
  refine ⟨ht, ?_, hin, read_origin c h zero rows input t ht hin⟩
  simp [accepted, wordInRange, legal_iff c h.1, ha, hen, hin, hs]

/-! ## The refinement -/

/-- The source-composed circuit refines `LogicalRam` at every clock, for
every legal configuration with exact address width and every history: shallow arrays directly,
deep arrays through the dual-port refinement of the private banked core. -/
theorem refines_logical_ram {M : Type} (c : Config) (h : c.Legal) (hw : c.addrWidth = rowBits c)
    (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    observe c input t (execute c miscZero rows input t) =
      logicalOutput c miscZero rows input t := by
  cases hb : isBanked c
  · exact shallow_refines c h hw hb miscZero rows input t
  · exact banked_refines c h hb miscZero rows input t

/-- Source-scoped refinement: legality follows from classification. Only the
shallow branch requires exact width. -/
theorem source_refines_logical_ram {M : Type} (raw : RawConfig) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    (∀ c, classify raw = .ready (.shallow c) → c.addrWidth = rowBits c →
      observe c input t (execute c miscZero rows input t) =
        logicalOutput c miscZero rows input t) ∧
    (∀ d, classify raw = .ready (.banked d) →
      d = toDual (resolvedConfig raw) ∧
      observe (resolvedConfig raw) input t (execute (resolvedConfig raw) miscZero rows input t) =
        logicalOutput (resolvedConfig raw) miscZero rows input t) := by
  obtain ⟨hs, hb⟩ := classify_ready_legal raw
  refine ⟨fun c hc hw => refines_logical_ram c (hs c hc).2.1 hw miscZero rows input t, fun d hd => ?_⟩
  obtain ⟨hdeq, hlegal, hdeep⟩ := hb d hd
  exact ⟨hdeq, banked_refines _ hlegal hdeep miscZero rows input t⟩

/-- CASPER-024, CASPER-039, CASPER-077: whenever `dvalid` is high, the read
token of clock `t - bram_latency` was high and the data output is the logical
word of its address, for shallow and deep arrays alike. -/
theorem valid_read_is_logical_word {M : Type} (c : Config) (h : c.Legal) (hw : c.addrWidth = rowBits c)
    (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat)
    (hv : (execute c miscZero rows input t).dvalid = some true) :
    (logicalEvent c input (t - c.ramLatency)).token = true ∧
    (execute c miscZero rows input t).data =
      some ((List.range (totalWidth c)).reverse.map (fun i =>
        some (memoryAt c rows input (t - c.ramLatency)
          ((logicalEvent c input (t - c.ramLatency)).addr * totalWidth c + i)))) := by
  obtain ⟨_, hL, hen, hin, _⟩ := (valid_iff_read_token c h miscZero rows input t).mp hv
  have hin' : (logicalEvent c input (t - c.ramLatency)).addr < c.depth := hin
  have hr := congrArg LogicalOutput.data (refines_logical_ram c h hw miscZero rows input t)
  have hlt : ¬ t < c.ramLatency := by omega
  simp only [observe, logicalOutput, logicalRead, hlt, hin', ↓reduceIte, decide_true] at hr
  refine ⟨?_, ?_⟩
  · simp only [logicalEvent, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hen, hin⟩
  · cases hd : (execute c miscZero rows input t).data with
    | none =>
      rw [hd] at hr
      simp [BusDualPortRam.observeRead] at hr
    | some bits =>
      rw [hd] at hr
      simp only [BusDualPortRam.observeRead, ↓reduceIte,
        BusDualPortRam.LogicalRead.word.injEq] at hr
      rw [hr]

/-- CASPER-079: the misc tag at clock `s + miscDelay` is the tag of input
clock `s`, and the logical read delivered with it is the read of the address
presented at input clock `s`. -/
theorem misc_tag_names_logical_read {M : Type} (c : Config) (h : c.Legal) (miscZero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (hm : c.misc = true) (s : Nat) :
    (logicalOutput c miscZero rows input (s + miscDelay c)).misc = some (input s).misc ∧
    (logicalEvent c input (s + miscDelay c - c.ramLatency)).addr = (input s).address ∧
    (observe c input (s + miscDelay c) (execute c miscZero rows input (s + miscDelay c))).misc =
      some (input s).misc := by
  obtain ⟨hmisc, haddr, _⟩ := misc_tag_aligned_with_data c h miscZero rows input hm s
  refine ⟨?_, haddr, hmisc⟩
  simp [logicalOutput, hm, clockDelay, show ¬ s + miscDelay c < miscDelay c by omega]

/-- A constant enabled input exercises every legal configuration. Even
a wider address wire gives only row zero in this experiment. -/
def constantInput {M : Type} (tag : M) (_ : Nat) : PublicInput M :=
  ⟨0, 0, false, true, tag⟩

theorem parameterized_input_witness {M : Type} (c : Config) (h : c.Legal) (tag : M) :
    ∃ input : Nat → PublicInput M, ∀ t, (input t).address < c.depth ∧ (input t).enable = true :=
  ⟨constantInput tag, fun _ => ⟨h.1, rfl⟩⟩

theorem constant_input_enabled_after {M : Type} (c : Config) (h : c.Legal)
    (tag : M) (s : Nat) (hen : enDelay c ≤ s) :
    accepted c (constantInput tag) s = true := by
  have hr : regAddr c (constantInput tag) s = 0 := by simp [regAddr, clockDelay, constantInput]
  have hp : 0 < c.depth := h.1
  have hs : slicesLegal c 0 = true := by
    simp [slicesLegal, replicatedRows, List.all_eq_true, replicaSlice, rowBus, hp]
  simp [accepted, wordInRange, legal_iff c h.1, hr, hs, hp, regEn, clockDelay,
    constantInput, Nat.not_lt.mpr hen]

theorem productive_all_enabled {M : Type} (c : Config) (h : c.Legal) (zero : M)
    (rows : Nat → Nat) (s : Nat) (hen : enDelay c ≤ s) :
    let input := constantInput zero
    accepted c input s = true ∧
    (execute c zero rows input (s + c.ramLatency)).dvalid =
      (if c.asyncMode then some true else none) ∧
    ∃ o, responseOrigin c zero rows input (s + c.ramLatency) = some o ∧
      (execute c zero rows input (s + c.ramLatency)).data = some o.word ∧ o.At rows input s := by
  have ha := constant_input_enabled_after c h zero s hen
  refine ⟨ha, ?_, ?_⟩
  · rw [(aligned_port_timing c h zero rows (constantInput zero) _).2.1]
    cases hm : c.asyncMode
    · rfl
    · rw [← accepted_eq_readToken c hm]
      simp [clockDelay, ha]
  · have hin := ((write_iff_we_and_accepted c h.1 _ _).2.2.1.mp ha).1
    simpa only [Nat.add_sub_cancel] using
      read_origin c h zero rows (constantInput zero) (s + c.ramLatency) (by omega)
        (by simpa only [Nat.add_sub_cancel] using hin)

/-- All widths have physical history, public timing and response identity.
The flat-memory specialization requires exact width only in shallow mode. -/
theorem complete_family_contract {M : Type} (c : Config) (h : c.Legal) (zero : M)
    (rows : Nat → Nat) (input : Nat → PublicInput M) (t : Nat) :
    ((c.addrWidth = rowBits c ∨ isBanked c = true) →
      observe c input t (execute c zero rows input t) = logicalOutput c zero rows input t) ∧
    (isBanked c = false →
      (execute c zero rows input t).data =
        (if t < c.ramLatency then none
         else some (responseBits c (readResponses c rows input (t - c.ramLatency)))) ∧
      ∀ i < chunkCount c, HistoryContract (chunkWidths c) c.ramLatency (shallowInitial c rows)
        (eventHistory (shallowPins c input i) t)
        (physicalRun (chunkWidths c) c.ramLatency (shallowInitial c rows)
          (shallowPins c input i) t)) ∧
    (execute c zero rows input t).data.isSome = decide (c.ramLatency ≤ t) ∧
    (execute c zero rows input t).dvalid =
      (if c.asyncMode then some (clockDelay false c.ramLatency (readToken c input) t) else none) ∧
    (execute c zero rows input t).misc =
      (if c.misc then some (clockDelay zero (miscDelay c) (fun k => (input k).misc) t) else none) ∧
    ((execute c zero rows input t).dvalid = some true →
      ∃ o, responseOrigin c zero rows input t = some o ∧
        (execute c zero rows input t).data = some o.word ∧ o.At rows input (t - c.ramLatency)) := by
  obtain ⟨hd, hv, hm⟩ := aligned_port_timing c h zero rows input t
  refine ⟨?_, fun hs => ⟨shallow_data_by_group c hs zero rows input t,
    fun i _ => shallow_history_contract c rows input i t⟩, hd, hv, hm,
    fun valid => (valid_implies_identity c h zero rows input t valid).2.2.2⟩
  rintro (hw | hb)
  · exact refines_logical_ram c h hw zero rows input t
  · exact banked_refines c h hb zero rows input t

end Casper.BusSinglePortRamFamily

namespace Casper.BusSinglePortRamFamily
namespace Simulink
open Casper.Simulink Casper.HW

variable (c : Config) (miscTy : Ty)

def inputs : Ports :=
  ⟨{p // p ∈ inputPorts c}, fun p => match p.val with
    | "addr" => unsignedTy c.addrWidth
    | "din" => packed (totalWidth c)
    | "misci" => miscTy
    | _ => flagTy, !c.asyncMode⟩

def outputs : Ports :=
  ⟨{p // p ∈ outputPorts c}, fun p => match p.val with
    | "dout" => packed (totalWidth c)
    | "misco" => miscTy
    | _ => flagTy, !c.asyncMode⟩

def encode (x : Stream (inputs c miscTy)) (t : Nat) : PublicInput Nat :=
  let pin := fun p => if h : p ∈ inputPorts c then ((x t).data ⟨p, h⟩).toNat else 0
  ⟨pin "addr", pin "din", pin "we" == 1, !c.asyncMode || pin "en" == 1, pin "misci"⟩

def decode (x : Stream (inputs c miscTy)) (t : Nat) (y : PublicOutput Nat) :
    PortFrame (outputs c miscTy) :=
  ⟨fun i => BitVec.ofNat _ (match i.val with
    | "dout" => BusDualPortRam.Simulink.bits y.data
    | "dvalid" => (y.dvalid.getD false).toNat
    | _ => y.misc.getD 0), shift (miscDelay c) false (pulses x) t⟩

def block (rows : Nat → Nat) : SimulinkBlock (inputs c miscTy) (outputs c miscTy) :=
  ⟨fun x t => decode c miscTy x t (execute c 0 rows (encode c miscTy x) t)⟩

theorem spec (h : c.Legal) (rows : Nat → Nat) (x : Stream (inputs c miscTy)) (t : Nat) :
    let ins := encode c miscTy x
    ∃ y, (block c miscTy rows).run x t = decode c miscTy x t y ∧
      ((c.addrWidth = rowBits c ∨ isBanked c = true) →
        observe c ins t y = logicalOutput c 0 rows ins t) ∧
      y.data.isSome = decide (c.ramLatency ≤ t) ∧
      y.dvalid = (if c.asyncMode then some (clockDelay false c.ramLatency (readToken c ins) t)
        else none) ∧
      y.misc = (if c.misc then some (clockDelay 0 (miscDelay c) (fun k => (ins k).misc) t)
        else none) := by
  intro ins
  obtain ⟨ho, _, hd, hv, hm, _⟩ := complete_family_contract c h 0 rows ins t
  exact ⟨_, rfl, ho, hd, hv, hm⟩

theorem sync (rows : Nat → Nat) (h : c.asyncMode = false) :
    SyncContract (block c miscTy rows) (addrDelay c + c.ramLatency) := by
  have hs : (!c.asyncMode) = true := by simp [h]
  refine ⟨hs, hs, fun x => ?_⟩
  funext t
  simp only [pulses, PortFrame.sync, block, decode, outputs, inputs, hs, Bool.true_and, miscDelay]

end Simulink
end Casper.BusSinglePortRamFamily
