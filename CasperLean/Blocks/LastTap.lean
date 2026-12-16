import CasperLean.Core.Ports
import CasperLean.Blocks.LastTapConfig

/-!
# Complete complex last-tap register-circuit contract

The entry point is `runCircuit`, a composition of finite register primitives,
full-width multipliers, source-shaped adjacent-pair adder trees, and signed
saturating conversions. It is not `Casper.HW.Netlist.run`. The independent
`Contract` uses raw integer bit coordinates, an ordered mathematical sum,
quantization intervals, and direct clock indices; it never invokes this circuit.

The taps input is not delayed by the multiplier latency. Every clock supplies
all four ports. Sync is an arbitrary Boolean sideband, never a reset or gate.
Startup zeros and optional ghost event labels are model initialization choices,
not claims about vendor register power-up values or physical valid signals.
-/

namespace CasperLean.LastTap

structure Metadata where
  signed : Bool
  binaryPoint : Int
  deriving DecidableEq, Repr

structure PortWord (width : Nat) where
  bits : BitVec width
  metadata : Metadata
  deriving DecidableEq, Repr

structure Input (c : Config) where
  din : PortWord c.dinWidth
  sync : Bool
  coeff : PortWord c.k
  taps : PortWord c.tapsWidth
  deriving DecidableEq

structure Output (c : Config) where
  dout : PortWord (c.o + c.o)
  syncOut : Bool
  freshEvent : Option Nat
  tapsEvent : Option Nat
  deriving DecidableEq

structure Graph where
  inputs : List (String × Nat)
  outputs : List (String × Nat)
  nodes : List (String × String)
  wires : List (String × Nat × String × Nat)
  multiplierLatency : Nat
  adderStageLatency : Nat
  convertLatency : Nat
  depth : Nat
  lanes : Nat
  sliceWidth : Nat
  productWidth : Nat
  outputComponentWidth : Nat
  productBinaryPoint : Nat
  outputBinaryPoint : Nat
  scaleExponent : Int
  useHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

def generatedGraph (c : Config) : Graph :=
  { inputs := [("din", 1), ("sync", 2), ("coeff", 3), ("taps", 4)]
    outputs := [("dout", 1), ("sync_out", 2)]
    nodes := [("Concat", "xbsIndex_r4/Concat"), ("Delay", "xbsIndex_r4/Delay"),
      ("Mult", "xbsIndex_r4/Mult"), ("Mult1", "xbsIndex_r4/Mult"),
      ("Reinterpret", "xbsIndex_r4/Reinterpret"),
      ("c_to_ri", "casper_library_misc/c_to_ri"),
      ("pfb_add_tree", "pfb_add_tree"), ("ri_to_c", "ri_to_c")]
    wires := [("ri_to_c", 1, "Concat", 1), ("Mult", 1, "ri_to_c", 2),
      ("Mult1", 1, "ri_to_c", 1), ("din", 1, "c_to_ri", 1),
      ("c_to_ri", 2, "Mult", 1), ("c_to_ri", 1, "Mult1", 1),
      ("Delay", 1, "pfb_add_tree", 2), ("pfb_add_tree", 2, "sync_out", 1),
      ("pfb_add_tree", 1, "dout", 1), ("sync", 1, "Delay", 1),
      ("taps", 1, "Concat", 2), ("Concat", 1, "pfb_add_tree", 1),
      ("coeff", 1, "Reinterpret", 1), ("Reinterpret", 1, "Mult1", 2),
      ("Reinterpret", 1, "Mult", 2)]
    multiplierLatency := c.m
    adderStageLatency := c.a
    convertLatency := c.a
    depth := c.depth
    lanes := c.n
    sliceWidth := c.w
    productWidth := c.productWidth
    outputComponentWidth := c.o
    productBinaryPoint := c.w - 2
    outputBinaryPoint := c.o - 1
    scaleExponent := -((c.depth : Int) + 1)
    useHDL := c.raw.useHDL
    useEmbedded := c.raw.useEmbedded }

theorem graph_structure (c : Config) :
    (generatedGraph c).inputs = [("din", 1), ("sync", 2), ("coeff", 3), ("taps", 4)] ∧
    (generatedGraph c).outputs = [("dout", 1), ("sync_out", 2)] ∧
    (generatedGraph c).wires.length = 15 ∧ (generatedGraph c).nodes.length = 8 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem child_parameters (c : Config) :
    (generatedGraph c).multiplierLatency = c.m ∧
    (generatedGraph c).adderStageLatency = c.a ∧
    (generatedGraph c).convertLatency = c.a ∧
    (generatedGraph c).lanes = c.n ∧
    (generatedGraph c).sliceWidth = c.i + c.coefficientMask ∧
    (generatedGraph c).productWidth = c.i + c.k ∧
    (generatedGraph c).scaleExponent = -((Tree.ceilDepth c.n : Int) + 1) ∧
    (generatedGraph c).useHDL = c.raw.useHDL ∧
    (generatedGraph c).useEmbedded = c.raw.useEmbedded := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def product (c : Config) (x : Input c) : ComplexWord c.productWidth :=
  realProduct (unpackEnds c.i x.din.bits) x.coeff.bits

def zeroProduct (c : Config) : ComplexWord c.productWidth := ⟨0, 0⟩

/-- Two equally clocked multiplier register arrays; no incoming-taps register. -/
def productAt (c : Config) (input : Nat → Input c) (t : Nat) : ComplexWord c.productWidth :=
  ⟨Pipeline.delay c.m 0 (fun s => (product c (input s)).re) t,
   Pipeline.delay c.m 0 (fun s => (product c (input s)).im) t⟩

def combinedAt (c : Config) (input : Nat → Input c) (t : Nat) : BitVec c.combinedWidth :=
  pack (productAt c input t) ++ (input t).taps.bits

def laneWord (c : Config) (input : Nat → Input c) (imag : Bool) (lane t : Nat) : BitVec c.w :=
  sliceMSB (combinedAt c input t) ((2 * lane + if imag then 1 else 0) * c.w) c.w

def laneValue (c : Config) (input : Nat → Input c) (imag : Bool) (lane t : Nat) : Int :=
  (laneWord c input imag lane t).toInt

def component (c : Config) (input : Nat → Input c) (imag : Bool) (t : Nat) : BitVec c.o :=
  Pipeline.delay c.a 0
    (fun s => convert c.quantization c.o c.shift
      (Tree.execute c.n c.a (laneValue c input imag) s)) t

def syncAt (c : Config) (input : Nat → Input c) (t : Nat) : Bool :=
  Pipeline.delay c.a false
    (Pipeline.delay c.treeLatency false
      (Pipeline.delay c.m false (fun s => (input s).sync))) t

/-- Executed ghost tokens distinguish clocks even when every physical payload is equal. -/
def freshToken (c : Config) (t : Nat) : Option Nat :=
  Pipeline.delay c.a none (Pipeline.delay c.treeLatency none
    (Pipeline.delay c.m none (fun s => some s))) t

def tapsToken (c : Config) (t : Nat) : Option Nat :=
  Pipeline.delay c.a none (Pipeline.delay c.treeLatency none (fun s => some s)) t

def runCircuit (c : Config) (input : Nat → Input c) (t : Nat) : Output c :=
  { dout := ⟨pack ⟨component c input false t, component c input true t⟩, ⟨false, 0⟩⟩
    syncOut := syncAt c input t
    freshEvent := freshToken c t
    tapsEvent := tapsToken c t }

def run (c : Config) (input : Nat → Input c) (clocks : Nat) : List (Output c) :=
  (List.range clocks).map (runCircuit c input)

/-- A closed mathematical packed product from public input bits only. -/
def productCode (c : Config) (x : Input c) : Nat :=
  let re := ((x.din.bits.toNat >>> (c.dinWidth - c.i)) : Int).bmod (2 ^ c.i)
  let im := (x.din.bits.toNat : Int).bmod (2 ^ c.i)
  ((re * x.coeff.bits.toInt) % (2 : Int) ^ c.productWidth).toNat * 2 ^ c.productWidth +
    ((im * x.coeff.bits.toInt) % (2 : Int) ^ c.productWidth).toNat

/-- Independent public-bus value at the adder-tree input clock. -/
def inputCode (c : Config) (input : Nat → Input c) (t : Nat) : Nat :=
  (if c.m ≤ t then productCode c (input (t - c.m)) else 0) * 2 ^ c.tapsWidth +
    (input t).taps.bits.toNat

/-- Mathematical signed decoding of the fixed source bit interval. -/
def chunkCode (c : Config) (bits : Nat) (imag : Bool) (lane : Nat) : Int :=
  ((bits >>> (c.combinedWidth - (2 * lane + if imag then 1 else 0) * c.w - c.w)) : Int).bmod
    (2 ^ c.w)

def sumCode (c : Config) (input : Nat → Input c) (imag : Bool) (t : Nat) : Int :=
  Tree.sumFirst c.n (fun lane => chunkCode c (inputCode c input t) imag lane)

/--
The independent complete public contract. It specifies physical data and sync,
packed metadata, both separately timed event identities, and startup/fill.
`Converted` is the interval/tie/clipping relation, not the conversion executable.
-/
def Contract (c : Config) (input : Nat → Input c) (t : Nat) (out : Output c) : Prop :=
  (if c.tailLatency ≤ t then
    Converted c.quantization c.o c.shift (sumCode c input false (t - c.tailLatency))
      (unpack out.dout.bits).re ∧
    Converted c.quantization c.o c.shift (sumCode c input true (t - c.tailLatency))
      (unpack out.dout.bits).im
   else out.dout.bits = 0) ∧
  out.dout.metadata = ⟨false, 0⟩ ∧
  out.syncOut = (if c.latency ≤ t then (input (t - c.latency)).sync else false) ∧
  out.freshEvent = (if c.latency ≤ t then some (t - c.latency) else none) ∧
  out.tapsEvent = (if c.tailLatency ≤ t then some (t - c.tailLatency) else none)

theorem productCode_correct (c : Config) (x : Input c) :
    (pack (product c x)).toNat = productCode c x := by
  exact packed_raw_product_toNat c.i x.din.bits x.coeff.bits

theorem productAt_correct (c : Config) (input : Nat → Input c) (t : Nat) :
    productAt c input t = if c.m ≤ t then product c (input (t - c.m)) else zeroProduct c := by
  simp only [productAt, Pipeline.delay_eq]
  split <;> rfl

theorem combinedAt_correct (c : Config) (input : Nat → Input c) (t : Nat) :
    (combinedAt c input t).toNat = inputCode c input t := by
  change (pack (productAt c input t) ++ (input t).taps.bits).toNat = inputCode c input t
  rw [append_toNat, productAt_correct]
  by_cases h : c.m ≤ t
  · simp only [h, ↓reduceIte, inputCode, productCode_correct]
  · simp [h, inputCode, zeroProduct, pack]

theorem laneValue_correct (c : Config) (input : Nat → Input c)
    (imag : Bool) (lane t : Nat) :
    laneValue c input imag lane t = chunkCode c (inputCode c input t) imag lane := by
  rw [laneValue, laneWord, sliceMSB_toInt, combinedAt_correct]
  rfl

theorem component_correct (c : Config) (input : Nat → Input c) (imag : Bool) (t : Nat) :
    component c input imag t =
      if c.tailLatency ≤ t then
        convert c.quantization c.o c.shift (sumCode c input imag (t - c.tailLatency))
      else 0 := by
  rw [component, Pipeline.delay_eq]
  by_cases ha : c.a ≤ t
  · simp only [ha, ↓reduceIte]
    rw [Tree.execute_correct c.n c.positive.1 c.a]
    by_cases ht : c.depth * c.a ≤ t - c.a
    · have htail : c.tailLatency ≤ t := by
        simp only [Config.tailLatency, Config.treeLatency]; omega
      have hi : t - c.a - Tree.ceilDepth c.n * c.a = t - c.tailLatency := by
        simp only [Config.tailLatency, Config.treeLatency, Config.depth]; omega
      simp only [Config.depth] at ht
      simp only [ht, htail, ↓reduceIte, hi]
      congr 1
      apply Tree.sumFirst_congr
      intro lane _
      exact laneValue_correct c input imag lane _
    · have htail : ¬ c.tailLatency ≤ t := by
        simp only [Config.tailLatency, Config.treeLatency]; omega
      simp only [Config.depth] at ht
      simp [ht, htail, convert_zero]
  · have htail : ¬ c.tailLatency ≤ t := by
      simp only [Config.tailLatency]; omega
    simp [ha, htail]

theorem sync_correct (c : Config) (input : Nat → Input c) (t : Nat) :
    syncAt c input t = if c.latency ≤ t then (input (t - c.latency)).sync else false := by
  simp only [syncAt, Pipeline.delay_add]
  have h : c.a + c.treeLatency + c.m = c.latency := by
    simp only [Config.latency, Config.tailLatency]; omega
  rw [h, Pipeline.delay_eq]

theorem freshToken_correct (c : Config) (t : Nat) :
    freshToken c t = if c.latency ≤ t then some (t - c.latency) else none := by
  simp only [freshToken, Pipeline.delay_add]
  have h : c.a + c.treeLatency + c.m = c.latency := by
    simp only [Config.latency, Config.tailLatency]; omega
  rw [h, Pipeline.delay_eq]

theorem tapsToken_correct (c : Config) (t : Nat) :
    tapsToken c t = if c.tailLatency ≤ t then some (t - c.tailLatency) else none := by
  simp only [tapsToken, Pipeline.delay_add]
  have h : c.a + c.treeLatency = c.tailLatency := by
    simp only [Config.tailLatency]; omega
  rw [h, Pipeline.delay_eq]

/-- Principal theorem: no behavioral premises, all resolved configurations and histories. -/
theorem full_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    Contract c input t (runCircuit c input t) := by
  unfold Contract
  constructor
  · by_cases h : c.tailLatency ≤ t
    · simp only [h, ↓reduceIte, runCircuit, unpack_pack]
      rw [component_correct, component_correct]
      simp only [h, ↓reduceIte]
      exact ⟨convert_refines c.quantization c.positive.2.2.1 _ _,
        convert_refines c.quantization c.positive.2.2.1 _ _⟩
    · simp [h, runCircuit, component_correct, pack]
  · exact ⟨rfl, sync_correct c input t, freshToken_correct c t, tapsToken_correct c t⟩

/-- The public contract determines all outputs, including startup and ghost identities. -/
theorem contract_unique (c : Config) (input : Nat → Input c) (t : Nat)
    (x y : Output c) (hx : Contract c input t x) (hy : Contract c input t y) : x = y := by
  have hbits : x.dout.bits = y.dout.bits := by
    by_cases h : c.tailLatency ≤ t
    · simp only [Contract, h, ↓reduceIte] at hx hy
      have hr := converted_unique hx.1.1 hy.1.1
      have hi := converted_unique hx.1.2 hy.1.2
      have he : unpack x.dout.bits = unpack y.dout.bits := by
        cases ha : unpack x.dout.bits
        cases hb : unpack y.dout.bits
        simp_all
      have hp := congrArg pack he
      simpa only [pack_unpack] using hp
    · simp only [Contract, h, ↓reduceIte] at hx hy
      exact hx.1.trans hy.1.symm
  cases x with
  | mk xd xs xf xt =>
    cases y with
    | mk yd ys yf yt =>
      cases xd with
      | mk xb xm =>
        cases yd with
        | mk yb ym =>
          simp only [Contract] at hx hy
          simp only at hbits hx hy
          have hm := hx.2.1.trans hy.2.1.symm
          have hs := hx.2.2.1.trans hy.2.2.1.symm
          have hf := hx.2.2.2.1.trans hy.2.2.2.1.symm
          have ht := hx.2.2.2.2.trans hy.2.2.2.2.symm
          cases hbits; cases hm; cases hs; cases hf; cases ht
          rfl

/-- Every input-clock token is delivered once at its own port's exact latency. -/
theorem delivery (c : Config) (input : Nat → Input c) (event : Nat) :
    (runCircuit c input (event + c.latency)).freshEvent = some event ∧
    (runCircuit c input (event + c.latency)).syncOut = (input event).sync ∧
    (runCircuit c input (event + c.tailLatency)).tapsEvent = some event := by
  simp [runCircuit, freshToken_correct, tapsToken_correct, sync_correct]

theorem event_identity (c : Config) (input : Nat → Input c) (t event : Nat) :
    ((runCircuit c input t).freshEvent = some event ↔ t = event + c.latency) ∧
    ((runCircuit c input t).tapsEvent = some event ↔ t = event + c.tailLatency) := by
  simp only [runCircuit, freshToken_correct, tapsToken_correct]
  constructor <;> split <;> simp_all <;> omega

theorem order_and_no_duplication (c : Config) (a b : Nat) :
    (a + c.latency < b + c.latency ↔ a < b) ∧
    (a + c.tailLatency < b + c.tailLatency ↔ a < b) ∧
    (a + c.latency = b + c.latency ↔ a = b) ∧
    (a + c.tailLatency = b + c.tailLatency ↔ a = b) := by omega

theorem source_alignment (c : Config) (input : Nat → Input c) (event : Nat) :
    (runCircuit c input (event + c.latency)).freshEvent = some event ∧
    (runCircuit c input (event + c.latency)).tapsEvent = some (event + c.m) := by
  constructor
  · exact (delivery c input event).1
  · simp only [runCircuit, tapsToken_correct]
    have h : c.tailLatency ≤ event + c.latency := by
      simp only [Config.latency]; omega
    rw [ite_eq_left h]
    congr 1
    simp only [Config.latency]
    omega

/-- Every legal configuration has an infinite legal serviced trace, even if quantization is zero. -/
def zeroInput (c : Config) : Input c :=
  ⟨⟨0, ⟨false, 0⟩⟩, false, ⟨0, ⟨false, 0⟩⟩, ⟨0, ⟨false, 0⟩⟩⟩

theorem productive_history (c : Config) :
    ∃ input : Nat → Input c, ∀ event,
      Contract c input event (runCircuit c input event) ∧
      (runCircuit c input (event + c.latency)).freshEvent = some event ∧
      (runCircuit c input (event + c.tailLatency)).tapsEvent = some event := by
  refine ⟨fun _ => zeroInput c, ?_⟩
  intro event
  exact ⟨full_contract c _ event, (delivery c _ event).1, (delivery c _ event).2.2⟩

theorem run_length (c : Config) (input : Nat → Input c) (clocks : Nat) :
    (run c input clocks).length = clocks := by simp [run]

theorem finite_prefix_contract (c : Config) (input : Nat → Input c) (clocks t : Nat)
    (h : t < clocks) : Contract c input t ((run c input clocks)[t]'(by simpa [run] using h)) := by
  simpa [run] using full_contract c input t

/-- Rebuild the same physical ports under either multiplier implementation hint. -/
def reflagInput (c : Config) (h e : Bool) (x : Input c) : Input (c.withImplementation h e) :=
  ⟨x.din, x.sync, x.coeff, x.taps⟩

theorem implementation_invariant (c : Config) (h e : Bool)
    (input : Nat → Input c) (t : Nat) :
    (runCircuit (c.withImplementation h e) (fun s => reflagInput c h e (input s)) t).dout.bits =
      (runCircuit c input t).dout.bits ∧
    (runCircuit (c.withImplementation h e) (fun s => reflagInput c h e (input s)) t).syncOut =
      (runCircuit c input t).syncOut := ⟨rfl, rfl⟩

/-- Replace incoming metadata. The source's Slice/Reinterpret primitives erase `din` and
`coeff` metadata; `taps` feeds Concat directly, whose documented vendor domain is unsigned
binary point 0, so `taps` metadata invariance is a model convention outside that domain. -/
def withMetadata (x : Input c) (din coeff taps : Metadata) : Input c :=
  ⟨⟨x.din.bits, din⟩, x.sync, ⟨x.coeff.bits, coeff⟩, ⟨x.taps.bits, taps⟩⟩

theorem metadata_invariant (c : Config) (input : Nat → Input c)
    (din coeff taps : Nat → Metadata) (t : Nat) :
    runCircuit c (fun s => withMetadata (input s) (din s) (coeff s) (taps s)) t =
      runCircuit c input t := rfl

/-- Arbitrary sync changes never gate or reset data or its input-clock identity. -/
theorem sync_not_enable (c : Config) (input : Nat → Input c) (sync : Nat → Bool) (t : Nat) :
    (runCircuit c (fun s => { input s with sync := sync s }) t).dout =
      (runCircuit c input t).dout ∧
    (runCircuit c (fun s => { input s with sync := sync s }) t).freshEvent =
      (runCircuit c input t).freshEvent := ⟨rfl, rfl⟩

/-- Only the prefix up through the observed clock can affect the circuit. -/
theorem prefix_consistency (c : Config) (x y : Nat → Input c) (t : Nat)
    (same : ∀ s, s ≤ t → x s = y s) : runCircuit c x t = runCircuit c y t := by
  have hi : ∀ s, s ≤ t → inputCode c x s = inputCode c y s := by
    intro s hs
    unfold inputCode
    rw [same s hs]
    by_cases hm : c.m ≤ s
    · simp only [hm, ↓reduceIte]
      rw [same (s - c.m) (by omega)]
    · simp [hm]
  have hc : ∀ imag, component c x imag t = component c y imag t := by
    intro imag
    rw [component_correct, component_correct]
    split
    · unfold sumCode
      rw [hi (t - c.tailLatency) (by omega)]
    · rfl
  have hs : syncAt c x t = syncAt c y t := by
    rw [sync_correct, sync_correct]
    split
    · rw [same (t - c.latency) (by omega)]
    · rfl
  simp only [runCircuit, hc false, hc true, hs]

/-- Source binary points and scale determine exactly this signed conversion exponent. -/
theorem scale_shift (c : Config) :
    ((c.w - 2 : Nat) : Int) + ((c.depth : Int) + 1) - ((c.o - 1 : Nat) : Int) = c.shift := by
  have h := c.positive
  simp only [Config.shift, Config.w]
  omega

/-- Every component adder tree has sufficient full-precision signed headroom. -/
theorem tree_headroom (c : Config) (input : Nat → Input c) (imag : Bool) (t : Nat) :
    -(2 : Int) ^ (c.w + c.depth - 1) ≤
      Tree.sumFirst c.n (fun lane => laneValue c input imag lane t) ∧
    Tree.sumFirst c.n (fun lane => laneValue c input imag lane t) <
      (2 : Int) ^ (c.w + c.depth - 1) := by
  apply Tree.sumFirst_word_bounds c.n c.positive.1 c.w
  · have h := c.positive
    simp only [Config.w]
    omega
  · intro lane _
    exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩

/-- A completed zero-latency circuit is combinational, including sync. -/
theorem zero_latency (c : Config) (input : Nat → Input c) (t : Nat)
    (ha : c.a = 0) (hm : c.m = 0) :
    (runCircuit c input t).freshEvent = some t ∧
    (runCircuit c input t).tapsEvent = some t ∧
    (runCircuit c input t).syncOut = (input t).sync := by
  simp [runCircuit, freshToken_correct, tapsToken_correct, sync_correct,
    Config.latency, Config.tailLatency, Config.treeLatency, ha, hm]

theorem positive_latency_startup (c : Config) (input : Nat → Input c) (t : Nat)
    (h : t < c.tailLatency) : (runCircuit c input t).dout.bits = 0 := by
  simp [runCircuit, component_correct, show ¬ c.tailLatency ≤ t by omega, pack]

theorem finite_drain (c : Config) (input : Nat → Input c) (clocks event : Nat)
    (h : event < clocks) :
    event + c.latency < clocks + c.latency ∧
    (runCircuit c input (event + c.latency)).freshEvent = some event :=
  ⟨by omega, (delivery c input event).1⟩

/-- Concrete changing payloads expose the two different public input-clock origins. -/
def alignmentRaw : RawConfig :=
  ⟨2, 4, 8, 4, 1, 2, "Truncate", false, true, 8, 4, 16⟩
def alignmentConfig : Config := ⟨alignmentRaw, by decide⟩

def alignmentInput (t : Nat) : Input alignmentConfig :=
  { din := ⟨pack ⟨BitVec.ofInt 4 3, BitVec.ofInt 4 (-2)⟩, ⟨false, 99⟩⟩
    coeff := ⟨BitVec.ofInt 4 1, ⟨false, 99⟩⟩
    sync := t == 0
    taps := ⟨if t = 0 then pack ⟨BitVec.ofInt 8 10, BitVec.ofInt 8 8⟩
      else if t = 2 then pack ⟨BitVec.ofInt 8 6, BitVec.ofInt 8 (-4)⟩
      else 0, ⟨false, 0⟩⟩ }

/-- Early nonzero taps and later mixed fresh/taps values distinguish an erroneous extra delay. -/
theorem asymmetric_nonzero_witness :
    (unpack (runCircuit alignmentConfig alignmentInput 2).dout.bits).re.toInt = 5 ∧
    (unpack (runCircuit alignmentConfig alignmentInput 2).dout.bits).im.toInt = 4 ∧
    (runCircuit alignmentConfig alignmentInput 2).freshEvent = none ∧
    (runCircuit alignmentConfig alignmentInput 2).tapsEvent = some 0 ∧
    (unpack (runCircuit alignmentConfig alignmentInput 4).dout.bits).re.toInt = 4 ∧
    (unpack (runCircuit alignmentConfig alignmentInput 4).dout.bits).im.toInt = -3 ∧
    (runCircuit alignmentConfig alignmentInput 4).syncOut = true ∧
    (runCircuit alignmentConfig alignmentInput 4).freshEvent = some 0 ∧
    (runCircuit alignmentConfig alignmentInput 4).tapsEvent = some 2 := by
  have hd : alignmentConfig.depth = 1 := by
    simp [Config.depth, Config.n, alignmentConfig, alignmentRaw, Tree.ceilDepth]
  simp only [runCircuit, unpack_pack, component_correct, sync_correct,
    freshToken_correct, tapsToken_correct, Config.latency, Config.tailLatency,
    Config.treeLatency, Config.shift, hd]
  decide

/-- One tap keeps the mandatory taps port; a positive-width dummy is supported. -/
def singleTapRaw : RawConfig :=
  ⟨1, 4, 8, 4, 0, 0, "Truncate", true, true, 4, 4, 1⟩
def singleTapConfig : Config := ⟨singleTapRaw, by decide⟩

def singleTapInput (dummy : BitVec 1) : Input singleTapConfig :=
  ⟨⟨BitVec.ofInt 4 (-2), ⟨false, 0⟩⟩, true,
   ⟨BitVec.ofInt 4 3, ⟨false, 0⟩⟩, ⟨dummy, ⟨false, 0⟩⟩⟩

/-- Overlapping input end-slices, one-tap scaling, and an ignored dummy bit are observable. -/
theorem single_tap_dummy_overlap_witness :
    (unpack (runCircuit singleTapConfig (fun _ => singleTapInput 1) 0).dout.bits).re.toInt = -6 ∧
    (unpack (runCircuit singleTapConfig (fun _ => singleTapInput 1) 0).dout.bits).im.toInt = -6 ∧
    (runCircuit singleTapConfig (fun _ => singleTapInput 1) 0).dout =
      (runCircuit singleTapConfig (fun _ => singleTapInput 0) 0).dout ∧
    (runCircuit singleTapConfig (fun _ => singleTapInput 1) 0).freshEvent = some 0 := by
  have hd : singleTapConfig.depth = 0 := by
    simp [Config.depth, Config.n, singleTapConfig, singleTapRaw, Tree.ceilDepth]
  have ha : singleTapConfig.a = 0 := rfl
  have hm : singleTapConfig.m = 0 := rfl
  have hw : singleTapConfig.w = 8 := rfl
  have ho : singleTapConfig.o = 8 := rfl
  simp only [runCircuit, unpack_pack, component_correct, freshToken_correct,
    Config.latency, Config.tailLatency, Config.treeLatency, Config.shift, hd]
  simp only [ha, hm, hw, ho, Nat.mul_zero, Nat.add_zero,
    Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · have hr1 : sumCode singleTapConfig (fun _ => singleTapInput 1) false 0 = -6 := by decide
    have hi1 : sumCode singleTapConfig (fun _ => singleTapInput 1) true 0 = -6 := by decide
    have hr0 : sumCode singleTapConfig (fun _ => singleTapInput 0) false 0 = -6 := by decide
    have hi0 : sumCode singleTapConfig (fun _ => singleTapInput 0) true 0 = -6 := by decide
    rw [hr1, hi1, hr0, hi0]
  · trivial

end CasperLean.LastTap

namespace CasperLean.LastTap
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  join (single (packed c.dinWidth))
    (join (single (packed c.k)) (single (packed c.tapsWidth)))

def outputs (c : Config) : Ports := single (packed (c.o + c.o))

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input c :=
  ⟨⟨(x t).data (.inl ()), ⟨false, 0⟩⟩, (x t).sync,
   ⟨(x t).data (.inr (.inl ())), ⟨false, 0⟩⟩,
   ⟨(x t).data (.inr (.inr ())), ⟨false, 0⟩⟩⟩

def decode (c : Config) (y : Output c) : PortFrame (outputs c) :=
  ⟨fun _ => y.dout.bits, y.syncOut⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (runCircuit c (encode c x) t)⟩

theorem spec (c : Config) (x : Stream (inputs c)) (t : Nat) :
    ∃ y, (block c).run x t = decode c y ∧ Contract c (encode c x) t y :=
  ⟨_, rfl, full_contract c (encode c x) t⟩

theorem sync (c : Config) : SyncContract (block c) c.latency :=
  ⟨rfl, rfl, fun x => funext fun t => (full_contract c (encode c x) t).2.2.1⟩

end Simulink
end CasperLean.LastTap
