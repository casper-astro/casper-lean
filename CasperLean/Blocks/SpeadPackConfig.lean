import Std

namespace Casper.SpeadPack

/-- Resolved mask values; raw MATLAB expression evaluation is outside this datatype. -/
structure Parameters where
  maxPktLenBits : Int
  msw : Int
  lsw : Int
  version : Int
  bytesPerWord : Int
  directIds : List Int
  indirectIds : List Int
  deriving DecidableEq, Repr

/-- A generated value-port name after sorting ports by their numeric Port property.
Only the leaf name is decoded; a parent subsystem name cannot set directName. -/
structure ExistingPort where
  portNumber : Int
  nameValue : Int
  directName : Bool
  deriving DecidableEq, Repr

/-- Cache observations of the active generated branch. padBits and idHighWidth
describe that branch; disconnected stale padding/high Constant nodes are not
asserted to have been inspected by the initializer. -/
structure Graph where
  ports : List ExistingPort
  constants : List Int
  itemCount : Nat
  payloadStages : Nat
  muxInputs : Nat
  padBits : Nat
  wordBits : Int := 64
  castBits : Int := 37
  castLatency : Nat := 0
  castPipelineOff : Bool := true
  idLowWidth : Nat := 24
  idHighWidth : Nat := 0
  canonicalPorts : Bool := true
  idFormatsValid : Bool := true
  idRoutesIntact : Bool := true
  lengthRoutesIntact : Bool := true
  payloadMuxConnected : Bool := true
  deriving DecidableEq, Repr

inductive InitResult where
  | bytesError
  | widthError
  | idError
  | insufficientHeaders
  | retained (graph : Graph)
  | redrawn (graph : Graph)
  deriving DecidableEq, Repr

inductive PortComparison where
  | equal
  | different
  | oddOrder
  deriving DecidableEq, Repr

def padBits (p : Parameters) : Nat := Nat.log2 p.bytesPerWord.toNat

def directMask (p : Parameters) : Int := (2 ^ (p.msw - p.lsw - 1).toNat : Nat)

def encodedIds (p : Parameters) : List Int :=
  ([1, 2, 3, 4] ++ p.directIds).map (fun x => x + directMask p) ++ p.indirectIds

def extraIds (p : Parameters) : List Int :=
  p.directIds.map (fun x => x + directMask p) ++ p.indirectIds

/-- Legacy canonical sequence comparison retained as a standalone API helper.
The repaired initializer uses cacheMatches after sorting ports, not this traversal. -/
def comparePorts (mask : Int) : Nat → List Int → List ExistingPort → PortComparison
  | _, [], [] => .equal
  | i, value :: values, port :: ports =>
    if port.portNumber != (i : Int) + 7 then .oddOrder
    else if port.nameValue + (if port.directName then mask else 0) != value then .different
    else comparePorts mask (i + 1) values ports
  | _, _, _ => .different

/-- Generated names classify the resulting ID bit, including indirect IDs. -/
def generatedPort (mask : Int) (i : Nat) (id : Int) : ExistingPort :=
  let direct := id / mask % 2 = 1
  { portNumber := (i : Int) + 8
    nameValue := if direct then id % mask else id
    directName := decide direct }

/-- Source validation at 399af2db: integer values have already been resolved. -/
def widthsValid (p : Parameters) : Bool :=
  decide (0 < p.lsw ∧ p.lsw < p.msw ∧ p.msw ≤ 64)

def idsValid (p : Parameters) : Bool :=
  (([1, 2, 3, 4] ++ p.directIds) ++ p.indirectIds).all
    (fun id => decide (0 ≤ id ∧ id < directMask p))

def bytesValid (p : Parameters) : Bool :=
  decide (0 < p.bytesPerWord ∧ p.bytesPerWord < (2^63 : Nat) ∧
    p.bytesPerWord = (2 ^ padBits p : Nat) ∧ (padBits p : Int) < p.lsw)

/-- All integer configurations admitted by the repaired initializer, before vendor
primitive-format resolution. Numeric expression evaluation is an explicit external bridge. -/
structure SourceLegal (p : Parameters) : Prop where
  widths : widthsValid p = true
  ids : idsValid p = true
  nonempty : p.directIds.length + p.indirectIds.length ≠ 0
  bytes : bytesValid p = true

def redraw (p : Parameters) : Graph :=
  { ports := (extraIds p).zipIdx |>.map (fun x => generatedPort (directMask p) x.2 x.1)
    constants := encodedIds p
    itemCount := (encodedIds p).length
    payloadStages := (encodedIds p).length + 1
    muxInputs := (encodedIds p).length + 2
    padBits := padBits p
    wordBits := p.msw
    castBits := p.lsw - (padBits p : Int)
    castLatency := 0
    castPipelineOff := true
    idLowWidth := min (p.msw - p.lsw).toNat 32
    idHighWidth := (p.msw - p.lsw).toNat - 32 }

/-- Precisely the repaired cache's inspected projection. The flags represent the
conjunctions of has_params/connected calls, not a claim about uninspected graph edges.
constants is the exact assembled unsigned value of each checked low/high ID pair. -/
def cacheMatches (p : Parameters) (g : Graph) : Bool :=
  decide (g.ports = (redraw p).ports ∧ g.constants = encodedIds p ∧
    g.wordBits = p.msw ∧ g.castBits = p.lsw - (padBits p : Int) ∧
    g.castLatency = 0 ∧ g.padBits = padBits p ∧
    g.idLowWidth = min (p.msw - p.lsw).toNat 32 ∧
    g.idHighWidth = (p.msw - p.lsw).toNat - 32) &&
    g.castPipelineOff && g.canonicalPorts && g.idFormatsValid &&
    g.idRoutesIntact && g.lengthRoutesIntact && g.payloadMuxConnected

/-- Source guard order: widths, unsigned IDs, nonempty extension, byte-size validation,
then the inspected cache projection. Malformed cached ports cause redraw, not an error. -/
def initializeResolved (p : Parameters) (old : Graph) : InitResult :=
  if !widthsValid p then .widthError
  else if !idsValid p then .idError
  else if p.directIds.length + p.indirectIds.length = 0 then .insufficientHeaders
  else if !bytesValid p then .bytesError
  else if cacheMatches p old then .retained old else .redrawn (redraw p)

/-- Default ID values are unsigned exact integers for both decimal and hex spelling. -/
def defaultParameters : Parameters :=
  { maxPktLenBits := 10, msw := 64, lsw := 40, version := 4
    bytesPerWord := 8, directIds := [5632, 4660], indirectIds := [6144] }

theorem configuration_partition (p : Parameters) (g : Graph) :
    initializeResolved p g = .bytesError ∨ initializeResolved p g = .widthError ∨
    initializeResolved p g = .idError ∨ initializeResolved p g = .insufficientHeaders ∨
    (∃ r, initializeResolved p g = .retained r) ∨ (∃ r, initializeResolved p g = .redrawn r) := by
  cases h : initializeResolved p g <;> simp [h]

theorem encodedIds_length (p : Parameters) :
    (encodedIds p).length = 4 + p.directIds.length + p.indirectIds.length := by
  simp [encodedIds]
  omega

theorem legal_initialization (p : Parameters) (g : Graph) (h : SourceLegal p) :
    initializeResolved p g =
      if cacheMatches p g then .retained g else .redrawn (redraw p) := by
  simp only [initializeResolved, h.widths, h.ids, h.nonempty, h.bytes,
    Bool.not_true, Bool.false_eq_true, ite_false]

theorem redraw_cache_matches (p : Parameters) : cacheMatches p (redraw p) = true := by
  simp [cacheMatches, redraw]

theorem legal_redraw_reused (p : Parameters) (h : SourceLegal p) :
    initializeResolved p (redraw p) = .retained (redraw p) := by
  simp [legal_initialization p (redraw p) h, redraw_cache_matches]

theorem stale_constants_force_redraw (p : Parameters) (g : Graph) (h : SourceLegal p)
    (hc : g.constants ≠ encodedIds p) :
    initializeResolved p g = .redrawn (redraw p) := by
  rw [legal_initialization p g h]
  simp [cacheMatches, hc]

theorem retained_ids_exact (p : Parameters) (g : Graph)
    (h : initializeResolved p g = .retained g) : g.constants = encodedIds p := by
  by_cases hm : cacheMatches p g = true
  · simp only [cacheMatches, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1.1.1.1.1.1.2.1
  · simp [initializeResolved, hm] at h
    split at h <;> simp_all
    split at h <;> simp_all
    split at h <;> simp_all
    split at h <;> simp_all

theorem empty_extra_rejected (p : Parameters) (g : Graph)
    (hw : widthsValid p = true) (hi : idsValid p = true)
    (hd : p.directIds = []) (hind : p.indirectIds = []) :
    initializeResolved p g = .insufficientHeaders := by
  simp [initializeResolved, hw, hi, hd, hind]

/-- The port comparison utility works on canonical leaf-name records. A mismatch
is a cache miss, never a scan of the containing subsystem path. -/
theorem first_id_mismatch_skips_tail (mask value : Int) (i : Nat)
    (port : ExistingPort) (values : List Int) (ports : List ExistingPort)
    (ho : port.portNumber = (i : Int) + 7)
    (hv : port.nameValue + (if port.directName then mask else 0) ≠ value) :
    comparePorts mask i (value :: values) (port :: ports) = .different := by
  simp [comparePorts, ho, hv]

inductive Narrowing where
  | wrap
  | saturate
  deriving DecidableEq, Repr

/-- Executable resolved primitive configuration. No vendor default is asserted by this record.
The documented interpretation has zero-filled delays and reset-dominant registers/counters. -/
structure Config where
  wordBits : Nat
  valueBits : Nat
  counterBits : Nat
  version : Nat
  padBits : Nat
  convertLatency : Nat
  narrowing : Narrowing
  headerIds : List Nat
  deriving DecidableEq, Repr

def Config.headers (c : Config) : Nat := c.headerIds.length

def Config.slots (c : Config) : Nat := c.headers + 1

def Config.payloadDelay (c : Config) : Nat := c.headers + 2

def Config.counterModulus (c : Config) : Nat := 2 ^ c.counterBits

def Config.outputLatency (c : Config) : Nat := c.headers + 3

/-- Encodable integer domain. The raw initializer's error partition is separate. -/
def Encodable (c : Config) : Prop :=
  64 ≤ c.wordBits ∧ 5 ≤ c.headers ∧ 0 < c.counterBits ∧ c.padBits < c.valueBits ∧
  c.valueBits < c.wordBits ∧ c.wordBits % 8 = 0 ∧ c.valueBits % 8 = 0 ∧
  (c.wordBits - c.valueBits) / 8 < 256 ∧ c.valueBits / 8 < 256 ∧
  c.version < 256 ∧ c.headers < 65536 ∧
  ∀ id ∈ c.headerIds, id < 2 ^ (c.wordBits - c.valueBits)

def defaultConfig : Config :=
  { wordBits := 64, valueBits := 40, counterBits := 11, version := 4, padBits := 3
    convertLatency := 0, narrowing := .wrap
    headerIds := [8388609, 8388610, 8388611, 8388612, 8394240, 8393268, 6144] }

theorem default_encodable : Encodable defaultConfig := by
  simp [Encodable, defaultConfig, Config.headers]

theorem family_positive (c : Config) (h : Encodable c) :
    5 ≤ c.headers ∧ 6 ≤ c.slots ∧ 7 ≤ c.payloadDelay ∧ 8 ≤ c.outputLatency := by
  rcases h with ⟨_, hh, _⟩
  simp only [Config.slots, Config.payloadDelay, Config.outputLatency]
  omega

/-- Whole-source graph plan after redraw or compatible cache retention. -/
structure Layout where
  inputPorts : Nat
  outputPorts : Nat
  itemCount : Nat
  headerLimit : Nat
  headerCounterBits : Nat
  payloadStages : List Nat
  itemStages : List (Nat × Nat)
  muxInputs : Nat
  muxLatency : Nat
  validityLatency : Nat
  eofLatency : Nat
  deriving DecidableEq, Repr

def layout (c : Config) : Layout :=
  { inputPorts := c.headers + 3, outputPorts := 4, itemCount := c.headers
    headerLimit := c.slots, headerCounterBits := Nat.log2 c.slots + 1
    payloadStages := [1, c.headers + 1]
    itemStages := (List.range c.headers).map (fun j => (j + 1, j + 2))
    muxInputs := c.headers + 2, muxLatency := 1, validityLatency := 1, eofLatency := 1 }

inductive ResolutionIssue where
  | scalarFormat
  | graphShape
  | constantFormat
  deriving DecidableEq, Repr

inductive Resolution where
  | vendorBoundary (issue : ResolutionIssue)
  | ready (config : Config)
  deriving DecidableEq, Repr

/-- Integer/format compatibility required by the represented typed primitive interpretation.
These conditions are not attributed to the MATLAB initializer as explicit validation. -/
def scalarCompatible (p : Parameters) : Bool :=
  decide (64 ≤ p.msw ∧ 0 < p.lsw ∧ p.lsw < p.msw ∧ p.msw % 8 = 0 ∧ p.lsw % 8 = 0 ∧
    (p.msw - p.lsw) / 8 < 256 ∧ p.lsw / 8 < 256 ∧
    0 ≤ p.maxPktLenBits ∧ 0 ≤ p.version ∧ p.version < 256 ∧
    p.bytesPerWord = (2 ^ padBits p : Nat) ∧ padBits p < p.lsw.toNat)

def graphCompatible (p : Parameters) (g : Graph) : Bool :=
  decide (g.constants.length = (encodedIds p).length ∧
    g.ports.length = (extraIds p).length ∧ g.itemCount = g.constants.length ∧
    g.payloadStages = g.itemCount + 1 ∧ g.muxInputs = g.itemCount + 2 ∧
    5 ≤ g.itemCount ∧ g.itemCount < 65536 ∧ g.padBits = padBits p)

def constantsCompatible (p : Parameters) (g : Graph) : Bool :=
  g.constants.all (fun i => decide (0 ≤ i ∧ i < (2 ^ (p.msw - p.lsw).toNat : Nat)))

def resolvedConfig (p : Parameters) (g : Graph) (latency : Nat) (narrowing : Narrowing) : Config :=
  { wordBits := p.msw.toNat, valueBits := p.lsw.toNat
    counterBits := (p.maxPktLenBits + 1).toNat, version := p.version.toNat
    padBits := g.padBits, convertLatency := 0, narrowing := narrowing
    headerIds := g.constants.map Int.toNat }

/-- Connect current mask values and actually retained/generated constants to execution.
Convert latency is fixed to zero by the repaired initializer. The legacy latency argument
is ignored; overflow/quantization remain explicit resolved vendor choices. -/
def resolveGraph (p : Parameters) (g : Graph) (latency : Nat) (narrowing : Narrowing) : Resolution :=
  if !scalarCompatible p then .vendorBoundary .scalarFormat
  else if !graphCompatible p g then .vendorBoundary .graphShape
  else if !constantsCompatible p g then .vendorBoundary .constantFormat
  else .ready (resolvedConfig p g latency narrowing)

theorem resolution_partition (p : Parameters) (g : Graph) (latency : Nat) (mode : Narrowing) :
    (∃ issue, resolveGraph p g latency mode = .vendorBoundary issue) ∨
    resolveGraph p g latency mode = .ready (resolvedConfig p g latency mode) := by
  simp only [resolveGraph]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem source_graph_to_model (p : Parameters) (g : Graph) (latency : Nat) (mode : Narrowing)
    (hs : scalarCompatible p = true) (hg : graphCompatible p g = true)
    (hc : constantsCompatible p g = true) :
    resolveGraph p g latency mode = .ready (resolvedConfig p g latency mode) ∧
    (resolvedConfig p g latency mode).headerIds = g.constants.map Int.toNat ∧
    (resolvedConfig p g latency mode).counterBits = (p.maxPktLenBits + 1).toNat ∧
    (layout (resolvedConfig p g latency mode)).payloadStages = [1, g.constants.length + 1] := by
  simp [resolveGraph, hs, hg, hc, resolvedConfig, layout, Config.headers]

theorem generated_layout (c : Config) :
    (layout c).inputPorts = c.headers + 3 ∧ (layout c).outputPorts = 4 ∧
    (layout c).headerLimit = c.headers + 1 ∧
    (layout c).payloadStages = [1, c.headers + 1] ∧
    (layout c).itemStages = (List.range c.headers).map (fun j => (j + 1, j + 2)) ∧
    (layout c).muxInputs = c.headers + 2 ∧ (layout c).muxLatency = 1 ∧
    (layout c).validityLatency = 1 ∧ (layout c).eofLatency = 1 := by
  simp [layout, Config.slots]

/-- Every compatibility check discharges its corresponding typed-model obligation.
In particular, integer parameters are converted only after their signed bounds are checked. -/
theorem compatible_config_encodable (p : Parameters) (g : Graph) (latency : Nat)
    (mode : Narrowing) (hs : scalarCompatible p = true)
    (hg : graphCompatible p g = true) (hc : constantsCompatible p g = true) :
    Encodable (resolvedConfig p g latency mode) := by
  simp only [scalarCompatible, decide_eq_true_eq] at hs
  simp only [graphCompatible, decide_eq_true_eq] at hg
  simp only [constantsCompatible, List.all_eq_true, decide_eq_true_eq] at hc
  rcases hs with ⟨hm, hl, hlm, hmd, hld, hmdiv, hldiv, hk, hv0, hv, hb, hp⟩
  rcases hg with ⟨hlen, hports, hcount, hdelay, hmux, hmin, hmax, hpad⟩
  have hdiff : (p.msw - p.lsw).toNat = p.msw.toNat - p.lsw.toNat := by omega
  simp only [Encodable, resolvedConfig, Config.headers, List.length_map]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro id hid
  rcases List.mem_map.mp hid with ⟨original, horiginal, rfl⟩
  have hi := hc original horiginal
  rw [hdiff] at hi
  omega

/-- A successful resolver result is sufficient to establish the complete encodable domain;
the caller does not assume Encodable as an unexplained output hypothesis. -/
theorem resolveGraph_ready_encodable {p : Parameters} {g : Graph} {latency : Nat}
    {mode : Narrowing} {c : Config}
    (h : resolveGraph p g latency mode = .ready c) : Encodable c := by
  cases hs : scalarCompatible p <;>
    cases hg : graphCompatible p g <;>
    cases hc : constantsCompatible p g <;>
    simp [resolveGraph, hs, hg, hc] at h
  subst c
  exact compatible_config_encodable p g latency mode hs hg hc

def resolveGraphOption (p : Parameters) (g : Graph) (latency : Nat)
    (mode : Narrowing) : Option Config :=
  match resolveGraph p g latency mode with
  | .ready c => some c
  | .vendorBoundary _ => none

/-- Executable entry point from resolved signed mask inputs and the actual cached graph.
Both retained and redrawn graphs are checked; raw/error outcomes produce no circuit. -/
def initializeCircuit (p : Parameters) (old : Graph) (latency : Nat)
    (mode : Narrowing) : Option Config :=
  match initializeResolved p old with
  | .retained g => resolveGraphOption p g latency mode
  | .redrawn g => resolveGraphOption p g latency mode
  | _ => none

theorem resolveGraphOption_encodable {p : Parameters} {g : Graph} {latency : Nat}
    {mode : Narrowing} {c : Config}
    (h : resolveGraphOption p g latency mode = some c) : Encodable c := by
  cases hr : resolveGraph p g latency mode with
  | vendorBoundary issue => simp [resolveGraphOption, hr] at h
  | ready result =>
    have he : result = c := by simpa [resolveGraphOption, hr] using h
    subst c
    exact resolveGraph_ready_encodable hr

theorem initializeCircuit_encodable {p : Parameters} {old : Graph} {latency : Nat}
    {mode : Narrowing} {c : Config}
    (h : initializeCircuit p old latency mode = some c) : Encodable c := by
  cases hi : initializeResolved p old <;> simp [initializeCircuit, hi] at h
  all_goals exact resolveGraphOption_encodable h

/-- Input-side arithmetic/format conditions for a fresh generated graph. SourceLegal
requires unsigned IDs below the direct-address bit; the additional format conditions
connect the generated graph to the represented typed register machine. -/
structure ParameterDomain (p : Parameters) : Prop where
  scalars : scalarCompatible p = true
  extraNonempty : 0 < p.directIds.length + p.indirectIds.length
  itemCapacity : 4 + p.directIds.length + p.indirectIds.length < 65536
  constants : ∀ id ∈ encodedIds p,
    0 ≤ id ∧ id < (2 ^ (p.msw - p.lsw).toNat : Nat)
  source : SourceLegal p

theorem redraw_graph_compatible {p : Parameters} (h : ParameterDomain p) :
    graphCompatible p (redraw p) = true := by
  have hmin : 5 ≤ (encodedIds p).length := by
    rw [encodedIds_length]
    have := h.extraNonempty
    omega
  have hmax : (encodedIds p).length < 65536 := by
    rw [encodedIds_length]
    exact h.itemCapacity
  simp [graphCompatible, redraw, hmin, hmax]

theorem redraw_constants_compatible {p : Parameters} (h : ParameterDomain p) :
    constantsCompatible p (redraw p) = true := by
  simpa only [constantsCompatible, redraw, List.all_eq_true, decide_eq_true_eq]
    using h.constants

theorem redraw_resolves {p : Parameters} (h : ParameterDomain p)
    (latency : Nat) (mode : Narrowing) :
    resolveGraph p (redraw p) latency mode =
      .ready (resolvedConfig p (redraw p) latency mode) := by
  simp [resolveGraph, h.scalars, redraw_graph_compatible h, redraw_constants_compatible h]

/-- A source template without extension ports must be redrawn for any legal
nonempty extension list, independently of arbitrary stale constants or parameters. -/
theorem fresh_graph_redrawn {p : Parameters} (h : ParameterDomain p)
    (old : Graph) (hempty : old.ports = []) :
    initializeResolved p old = .redrawn (redraw p) := by
  rw [legal_initialization p old h.source]
  have hn : (redraw p).ports ≠ [] := by
    intro he
    have heq := congrArg List.length he
    simp only [redraw, List.length_map, List.length_zipIdx, extraIds,
      List.length_append, List.length_map, List.length_nil] at heq
    have := h.extraNonempty
    omega
  simp [cacheMatches, hempty, Ne.symm hn]

/-- Constructive family-wide initialization witness: all narrowing choices (legacy latency argument ignored),
all positive extra-list sizes in the domain, and arbitrary stale graphs without extra ports. -/
theorem parameterized_initialization {p : Parameters} (h : ParameterDomain p)
    (old : Graph) (hempty : old.ports = []) (latency : Nat) (mode : Narrowing) :
    initializeCircuit p old latency mode =
      some (resolvedConfig p (redraw p) latency mode) ∧
    Encodable (resolvedConfig p (redraw p) latency mode) := by
  have hi := fresh_graph_redrawn h old hempty
  have hr := redraw_resolves h latency mode
  constructor
  · simp [initializeCircuit, hi, resolveGraphOption, hr]
  · exact resolveGraph_ready_encodable hr

/-- Exact unchanged saved-template facts. The repaired initializer replaces these
stale 65535 constants because the template has no extension ports. -/
def savedTemplate : Graph :=
  { ports := [], constants := [65535, 65535, 65535, 65535], itemCount := 7
    payloadStages := 8, muxInputs := 9, padBits := 3 }

/-- The repaired default initializer uses exact integer IDs and combinational length conversion. -/
theorem default_initialization :
    initializeCircuit defaultParameters savedTemplate 1 .wrap = some defaultConfig ∧
    Encodable defaultConfig := by
  constructor
  · decide
  · exact default_encodable

/-- Exact low/high Constant values, each safely representable as a double, are concatenated
in hardware. No addition of a wide direct bit in floating-point arithmetic occurs. -/
def idLow32 (id : Nat) : Nat := id % 2^32

def idHigh32 (id : Nat) : Nat := id / 2^32

theorem split_id_reconstruct (id : Nat) :
    idHigh32 id * 2^32 + idLow32 id = id := by
  simpa [idHigh32, idLow32, Nat.mul_comm] using Nat.div_add_mod id (2^32)

theorem split_id_low_bound (id : Nat) : idLow32 id < 2^32 := by
  exact Nat.mod_lt _ (by decide)

theorem split_id_high_bound (id : Nat) (h : id < 2^64) : idHigh32 id < 2^32 := by
  unfold idHigh32
  omega

/-- Width-bounded split: an ID below 2^w has a low Constant that fits min(w,32) bits and a
(possibly empty) high Constant that fits w-32 bits. -/
theorem split_id_fits (n w : Nat) (hn : n < 2 ^ w) :
    idLow32 n < 2 ^ (min w 32) ∧ idHigh32 n < 2 ^ (w - 32) := by
  unfold idLow32 idHigh32
  by_cases hw : w ≤ 32
  · have h32 : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hw
    have hn' : n < 2 ^ 32 := Nat.lt_of_lt_of_le hn h32
    have hmin : min w 32 = w := Nat.min_eq_left hw
    have hsub : w - 32 = 0 := by omega
    have hdiv : n / 2 ^ 32 = 0 := Nat.div_eq_of_lt hn'
    rw [hmin, hsub, Nat.mod_eq_of_lt hn', hdiv]
    exact ⟨hn, by decide⟩
  · have hmin : min w 32 = 32 := Nat.min_eq_right (by omega)
    rw [hmin]
    refine ⟨Nat.mod_lt _ (by decide), ?_⟩
    have hpow : 2 ^ w = 2 ^ (w - 32) * 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow] at hn
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hn

/-- Resolved unsigned parser values. MATLAB expression evaluation is outside this
function; the checked conversion preserves every admitted uint64 value exactly. -/
def normalizeIds (ids : List Int) : Option (List Nat) :=
  if ids.all (fun id => decide (0 ≤ id ∧ id < (2^64 : Nat))) then
    some (ids.map Int.toNat)
  else none

theorem normalized_ids_exact (ids : List Int)
    (h : ∀ id ∈ ids, 0 ≤ id ∧ id < (2^64 : Nat)) :
    normalizeIds ids = some (ids.map Int.toNat) ∧
    (ids.map Int.toNat).map Int.ofNat = ids := by
  constructor
  · have ha : ids.all (fun id => decide (0 ≤ id ∧ id < (2^64 : Nat))) = true :=
      List.all_eq_true.mpr (fun id hi => decide_eq_true (h id hi))
    simp only [normalizeIds, ha, ite_true]
  · rw [List.map_map]
    have hh : ids.map (fun id => Int.ofNat id.toNat) = ids.map (fun id => id) := by
      apply List.map_inj_left.mpr
      intro id hi
      exact Int.toNat_of_nonneg (h id hi).1
    exact hh.trans (List.map_id ids)

theorem fixed_default_ids_exact :
    encodedIds defaultParameters =
      [8388609, 8388610, 8388611, 8388612, 8394240, 8393268, 6144] ∧
    normalizeIds [5632, 4660, 6144] = some [5632, 4660, 6144] := by decide

/-- Positional unsigned literal semantics, valid for decimal and hexadecimal. -/
def literalValue (base : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun value digit => value * base + digit) 0

def parseLiteral (base : Nat) (digits : List Nat) : Option Nat :=
  if (base = 10 ∨ base = 16) ∧ digits.all (fun d => decide (d < base)) ∧
      literalValue base digits < 2^64 then some (literalValue base digits) else none

theorem literal_exact (base : Nat) (digits : List Nat)
    (hb : base = 10 ∨ base = 16) (hd : ∀ d ∈ digits, d < base)
    (hv : literalValue base digits < 2^64) :
    parseLiteral base digits = some (literalValue base digits) := by
  have ha : digits.all (fun d => decide (d < base)) = true :=
    List.all_eq_true.mpr (fun d h => decide_eq_true (hd d h))
  simp only [parseLiteral, hb, ha, hv, and_self, ite_true]

theorem hex_decimal_default_agree :
    parseLiteral 16 [1, 6, 0, 0] = parseLiteral 10 [5, 6, 3, 2] ∧
    parseLiteral 16 [1, 6, 0, 0] = some 5632 := by decide

theorem wide_id_low_bits_preserved :
    idHigh32 (2^54 + 1) * 2^32 + idLow32 (2^54 + 1) = 2^54 + 1 ∧
    idLow32 (2^54 + 1) = 1 := by decide

/-- Every source-legal encoded ID lies below 2^(msw-lsw). -/
theorem encodedIds_bounds (p : Parameters) (h : SourceLegal p) :
    ∀ id ∈ encodedIds p, 0 ≤ id ∧ id < ((2 ^ (p.msw - p.lsw).toNat : Nat) : Int) := by
  have hw := h.widths
  simp only [widthsValid, decide_eq_true_eq] at hw
  have hwpos : 0 < (p.msw - p.lsw).toNat := by omega
  have powstep : (2 : Nat) ^ (p.msw - p.lsw).toNat =
      2 ^ ((p.msw - p.lsw - 1).toNat) * 2 := by
    calc
      (2 : Nat) ^ (p.msw - p.lsw).toNat =
          2 ^ ((p.msw - p.lsw - 1).toNat + 1) :=
        congrArg (fun k => (2 : Nat) ^ k) (by omega)
      _ = _ := Nat.pow_succ _ _
  have hpow : ((2 ^ (p.msw - p.lsw).toNat : Nat) : Int) = 2 * directMask p := by
    rw [powstep]
    simp [directMask, Int.mul_comm]
  have raw := List.all_eq_true.mp h.ids
  intro id hid
  change id ∈ (([1, 2, 3, 4] ++ p.directIds).map (fun x => x + directMask p)) ++
    p.indirectIds at hid
  rcases List.mem_append.mp hid with hd | hi
  · rcases List.mem_map.mp hd with ⟨value, hv, rfl⟩
    have hr := raw value (List.mem_append_left _ hv)
    simp only [decide_eq_true_eq] at hr
    rw [hpow]
    omega
  · have hr := raw id (List.mem_append_right _ hi)
    simp only [decide_eq_true_eq] at hr
    rw [hpow]
    omega

/-- CASPER-371 width binding: each encoded ID is split into the low Constant of
`idLowWidth` bits and the high Constant of `idHighWidth` bits recorded by the redraw
graph; both halves fit those declared widths and reassemble the ID exactly. For
w <= 32 the high half is forced to zero and the low half is the whole ID. -/
theorem encoded_id_split_fits (p : Parameters) (h : SourceLegal p) :
    ∀ id ∈ encodedIds p,
      idLow32 id.toNat < 2 ^ (redraw p).idLowWidth ∧
      idHigh32 id.toNat < 2 ^ (redraw p).idHighWidth ∧
      idHigh32 id.toNat * 2 ^ 32 + idLow32 id.toNat = id.toNat := by
  intro id hid
  obtain ⟨h0, h1⟩ := encodedIds_bounds p h id hid
  have hlt : id.toNat < 2 ^ (p.msw - p.lsw).toNat := by omega
  obtain ⟨hl, hh⟩ := split_id_fits id.toNat _ hlt
  exact ⟨hl, hh, split_id_reconstruct _⟩

theorem resolved_convert_combinational (p : Parameters) (g : Graph)
    (latency : Nat) (mode : Narrowing) :
    (resolvedConfig p g latency mode).convertLatency = 0 := rfl

def directOnlyParameters (ids : List Int) : Parameters :=
  { defaultParameters with directIds := ids, indirectIds := [] }

def indirectOnlyParameters (ids : List Int) : Parameters :=
  { defaultParameters with directIds := [], indirectIds := ids }

theorem default_scalar_compatible : scalarCompatible defaultParameters = true := by decide

theorem mandatory_id_bounds (id : Int) (h : id ∈ [1, 2, 3, 4]) :
    0 ≤ id ∧ id ≤ 4 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem direct_only_constants (ids : List Int)
    (hids : ∀ id ∈ ids, 0 ≤ id ∧ id < 8388608) :
    ∀ id ∈ encodedIds (directOnlyParameters ids),
      0 ≤ id ∧ id < (2 ^ ((directOnlyParameters ids).msw -
        (directOnlyParameters ids).lsw).toNat : Nat) := by
  intro id hid
  change id ∈ (([1, 2, 3, 4] ++ ids).map (fun x : Int => x + 8388608)) ++ [] at hid
  simp only [List.append_nil, List.mem_map] at hid
  rcases hid with ⟨raw, hraw, rfl⟩
  change 0 ≤ raw + 8388608 ∧ raw + 8388608 < (16777216 : Int)
  have hr : -8388608 ≤ raw ∧ raw < 8388608 := by
    rcases List.mem_append.mp hraw with hfixed | hcustom
    · have := mandatory_id_bounds raw hfixed
      omega
    · have := hids raw hcustom
      omega
  omega

theorem indirect_only_constants (ids : List Int)
    (hids : ∀ id ∈ ids, 0 ≤ id ∧ id < 8388608) :
    ∀ id ∈ encodedIds (indirectOnlyParameters ids),
      0 ≤ id ∧ id < (2 ^ ((indirectOnlyParameters ids).msw -
        (indirectOnlyParameters ids).lsw).toNat : Nat) := by
  intro id hid
  change id ∈ ((([1, 2, 3, 4] : List Int) ++ []).map (fun x : Int => x + 8388608)) ++ ids at hid
  rcases List.mem_append.mp hid with hfixed | hcustom
  · simp only [List.append_nil, List.mem_map] at hfixed
    rcases hfixed with ⟨raw, hraw, rfl⟩
    change 0 ≤ raw + 8388608 ∧ raw + 8388608 < (16777216 : Int)
    have := mandatory_id_bounds raw hraw
    omega
  · have := hids id hcustom
    change 0 ≤ id ∧ id < (16777216 : Int)
    omega

/-- Direct-only configurations require unsigned raw IDs below the direct-address bit. -/
theorem direct_only_domain (ids : List Int) (hne : 0 < ids.length)
    (hcount : ids.length < 65532)
    (hids : ∀ id ∈ ids, 0 ≤ id ∧ id < 8388608) :
    ParameterDomain (directOnlyParameters ids) := by
  constructor
  · exact default_scalar_compatible
  · simpa [directOnlyParameters, defaultParameters] using hne
  · simp only [directOnlyParameters, List.length_nil, Nat.add_zero]
    omega
  · exact direct_only_constants ids hids
  · constructor
    · change widthsValid defaultParameters = true
      decide
    · change (([1, 2, 3, 4] ++ ids) ++ []).all
        (fun id : Int => decide (0 ≤ id ∧ id < 8388608)) = true
      have ha : ids.all (fun id : Int => decide (0 ≤ id ∧ id < 8388608)) = true :=
        List.all_eq_true.mpr (fun id hi => decide_eq_true (hids id hi))
      simp only [List.all_append, List.all_cons, List.all_nil, ha]
      decide
    · simp only [directOnlyParameters, List.length_nil, Nat.add_zero, Nat.zero_add]
      omega
    · change bytesValid defaultParameters = true
      decide

theorem indirect_only_domain (ids : List Int) (hne : 0 < ids.length)
    (hcount : ids.length < 65532)
    (hids : ∀ id ∈ ids, 0 ≤ id ∧ id < 8388608) :
    ParameterDomain (indirectOnlyParameters ids) := by
  constructor
  · exact default_scalar_compatible
  · simpa [indirectOnlyParameters, defaultParameters] using hne
  · simp only [indirectOnlyParameters, List.length_nil, Nat.add_zero]
    omega
  · exact indirect_only_constants ids hids
  · constructor
    · change widthsValid defaultParameters = true
      decide
    · change (([1, 2, 3, 4] ++ []) ++ ids).all
        (fun id : Int => decide (0 ≤ id ∧ id < 8388608)) = true
      have ha : ids.all (fun id : Int => decide (0 ≤ id ∧ id < 8388608)) = true :=
        List.all_eq_true.mpr (fun id hi => decide_eq_true (hids id hi))
      simp only [List.all_append, List.all_cons, List.all_nil, ha]
      decide
    · simp only [indirectOnlyParameters, List.length_nil, Nat.add_zero, Nat.zero_add]
      omega
    · change bytesValid defaultParameters = true
      decide

theorem direct_only_initialization (ids : List Int) (hne : 0 < ids.length)
    (hcount : ids.length < 65532)
    (hids : ∀ id ∈ ids, 0 ≤ id ∧ id < 8388608)
    (latency : Nat) (mode : Narrowing) :
    initializeCircuit (directOnlyParameters ids) savedTemplate latency mode =
      some (resolvedConfig (directOnlyParameters ids) (redraw (directOnlyParameters ids))
        latency mode) :=
  (parameterized_initialization (direct_only_domain ids hne hcount hids)
    savedTemplate rfl latency mode).1

theorem indirect_only_initialization (ids : List Int) (hne : 0 < ids.length)
    (hcount : ids.length < 65532)
    (hids : ∀ id ∈ ids, 0 ≤ id ∧ id < 8388608)
    (latency : Nat) (mode : Narrowing) :
    initializeCircuit (indirectOnlyParameters ids) savedTemplate latency mode =
      some (resolvedConfig (indirectOnlyParameters ids) (redraw (indirectOnlyParameters ids))
        latency mode) :=
  (parameterized_initialization (indirect_only_domain ids hne hcount hids)
    savedTemplate rfl latency mode).1

theorem negative_direct_rejected (id : Int) (hhi : id < 0)
    (g : Graph) :
    initializeResolved (directOnlyParameters [id]) g = .idError := by
  have hid : idsValid (directOnlyParameters [id]) = false := by
    simp [idsValid, directOnlyParameters, defaultParameters, directMask, show ¬0 ≤ id by omega]
  simp [initializeResolved, directOnlyParameters, defaultParameters, widthsValid, hid,
    idsValid, directMask, show ¬0 ≤ id by omega]


/-- Source bitor has the exact arithmetic interpretation used by encodedIds when
an unsigned ID fits below the direct bit. -/
theorem direct_flag_exact (bits id : Nat) (h : id < 2^bits) :
    id ||| 2^bits = id + 2^bits := Nat.or_two_pow_eq_add_of_lt h

theorem direct_flag_preserves_id (bits id : Nat) (h : id < 2^bits) :
    (id ||| 2^bits) % 2^bits = id ∧ (id ||| 2^bits) / 2^bits = 1 := by
  rw [direct_flag_exact bits id h]
  have hp : 0 < (2 : Nat)^bits := Nat.pow_pos (by decide)
  constructor
  · simp [Nat.add_mod, Nat.mod_eq_of_lt h]
  · simp [Nat.add_div hp, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h,
      Nat.ne_of_gt hp, Nat.not_le.mpr h]
    exact Nat.div_self hp

/-- MaskWSVariables resolves the expression before bytesValid/padBits consume it. -/
structure ByteExpression where
  text : String
  evaluated : Int
  deriving DecidableEq, Repr

def applyBytesExpression (p : Parameters) (expression : ByteExpression) : Parameters :=
  { p with bytesPerWord := expression.evaluated }

theorem evaluated_bytes_expression_invariant (p : Parameters) (g : Graph)
    (a b : ByteExpression) (h : a.evaluated = b.evaluated) :
    initializeResolved (applyBytesExpression p a) g =
      initializeResolved (applyBytesExpression p b) g := by
  simp only [applyBytesExpression, h]

theorem legal_bytes_power_of_two (p : Parameters) (h : SourceLegal p) :
    p.bytesPerWord = (2 ^ padBits p : Nat) ∧ (padBits p : Int) < p.lsw := by
  have hb := h.bytes
  simp only [bytesValid, decide_eq_true_eq] at hb
  exact hb.2.2

/-- The name returned by get_param(port, Name) is separate from its containing path. -/
structure ScopedPortName where
  parentPath : String
  leafName : String
  deriving DecidableEq, Repr

def leafLayoutMatches (expected : List String) (ports : List ScopedPortName) : Bool :=
  decide (ports.map ScopedPortName.leafName = expected)

def reparentPorts (parent : String) (ports : List ScopedPortName) : List ScopedPortName :=
  ports.map (fun p => { p with parentPath := parent })

theorem leaf_name_parent_invariant (expected : List String)
    (ports : List ScopedPortName) (parent : String) :
    leafLayoutMatches expected (reparentPorts parent ports) = leafLayoutMatches expected ports := by
  simp [leafLayoutMatches, reparentPorts, List.map_map, Function.comp_def]

/-- Resolved find_system result used by reuse_block's direct-child filter. -/
structure BlockCandidate where
  handle : Nat
  parentPath : String
  leafName : String
  deriving DecidableEq, Repr

def directChildren (parent name : String) (blocks : List BlockCandidate) : List BlockCandidate :=
  blocks.filter (fun b => decide (b.parentPath = parent ∧ b.leafName = name))

theorem direct_child_reuse_only (parent name : String) (blocks : List BlockCandidate)
    (b : BlockCandidate) (h : b ∈ directChildren parent name blocks) :
    b ∈ blocks ∧ b.parentPath = parent ∧ b.leafName = name := by
  simpa only [directChildren, List.mem_filter, decide_eq_true_eq] using h

theorem parent_block_excluded (parent name : String) (b : BlockCandidate)
    (h : b.parentPath ≠ parent) : directChildren parent name [b] = [] := by
  simp [directChildren, h]

end Casper.SpeadPack
