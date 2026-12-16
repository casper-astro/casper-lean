import CasperLean.Core.Ports
import CasperLean.Blocks.FirTapAsync
import CasperLean.Blocks.LastTapAsyncPipeline

/-!
# Source-grounded last_tap_async represented circuit

Executable semantics: two full multipliers, the source's undelayed taps_in
concatenation, paired/odd-lane clocked adder levels, scaling and saturation,
and the three separate source sideband delay chains. `specification` uses
independent input-clock indexing and a flat sum. This is a family interpreter,
not `Netlist.run`, recursive `eval`, MATLAB, or vendor execution.

Both async settings retain all ports and advance on every clock. The child
delays valid through all adder stages and one full conversion stage.
-/

namespace Casper.Blocks.LastTapAsync

namespace Config

def treeDelay (c : Config) : Nat := c.levels * c.addDelay
def dataDelay (c : Config) : Nat := c.treeDelay + c.addDelay
def leadingLatency (c : Config) : Nat := c.multDelay + c.dataDelay
def validLatency (c : Config) : Nat := c.multDelay + (c.levels + 1) * c.addDelay

theorem latency_alignment (c : Config) : c.leadingLatency = c.validLatency := by
  simp only [leadingLatency, validLatency, dataDelay, treeDelay, Nat.add_mul, Nat.one_mul]

theorem latency_formula (c : Config) :
    c.leadingLatency = c.raw.multLatency.toNat +
      (ceilLog2 c.raw.totalTaps.toNat + 1) * c.raw.addLatency.toNat := c.latency_alignment

end Config

/-- Typed decoded public inputs. `packComplex` supplies the bit-exact din bus
adapter. Each taps_in lane is an arbitrary physical product-width word. -/
structure Input (c : Config) where
  dinRe : BitVec c.dataWidth
  dinIm : BitVec c.dataWidth
  coeff : BitVec c.coeffWidth
  taps : Fin (c.taps - 1) → BitVec c.productWidth × BitVec c.productWidth
  sync : Bool
  dvin : Bool

def inputBus (c : Config) (x : Input c) : BitVec (c.dataWidth + c.dataWidth) :=
  packComplex x.dinRe x.dinIm

theorem input_bus_roundtrip (c : Config) (x : Input c) :
    splitComplex (inputBus c x) = (x.dinRe, x.dinIm) := split_packComplex _ _

def tailPairs (c : Config) (x : Input c) : List Pair :=
  List.ofFn (fun i : Fin (c.taps - 1) => tapPair c (x.taps i).1 (x.taps i).2)

theorem tailPairs_length (c : Config) (x : Input c) :
    (tailPairs c x).length = c.taps - 1 := by simp [tailPairs]

def multiplierStream (c : Config) (input : Nat → Input c) : Nat → Pair :=
  clockPipe c.multDelay zeroPair
    (fun n => product c (input n).dinRe (input n).dinIm (input n).coeff)

def treeInput (c : Config) (input : Nat → Input c) (t : Nat) : List Pair :=
  multiplierStream c input t :: tailPairs c (input t)

theorem treeInput_shape (c : Config) (input : Nat → Input c) (t : Nat) :
    (treeInput c input t).length = c.taps := by
  have hp := c.taps_pos
  simp only [treeInput, List.length_cons, tailPairs_length]
  omega

def accumulatorSpec (c : Config) (input : Nat → Input c) (s : Nat) : Pair :=
  addPair
    (if c.multDelay ≤ s then
      productSpec c (input (s - c.multDelay)).dinRe
        (input (s - c.multDelay)).dinIm (input (s - c.multDelay)).coeff
    else zeroPair)
    (sumPairs (tailPairs c (input s)))

theorem treeInput_flat_sum (c : Config) (input : Nat → Input c) (t : Nat) :
    sumPairs (treeInput c input t) = accumulatorSpec c input t := by
  simp only [treeInput, sumPairs, multiplierStream, clockPipe_contract, accumulatorSpec]
  split <;> simp [product_exact]

def treeOutput (c : Config) (input : Nat → Input c) (t : Nat) : Pair :=
  (treeExecute c.taps c.levels c.addDelay (treeInput c input) t).headD zeroPair

theorem treeOutput_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    treeOutput c input t =
      if c.treeDelay ≤ t then accumulatorSpec c input (t - c.treeDelay) else zeroPair := by
  rw [treeOutput, treeExecute_output c.levels c.taps c.addDelay c.taps_pos
    c.taps_fit_levels (treeInput c input) (treeInput_shape c input)]
  simp only [Config.treeDelay, treeInput_flat_sum]
  rfl

def dataOut (c : Config) (input : Nat → Input c) (t : Nat) : Pair :=
  clockPipe c.addDelay zeroPair (fun n => convertPair c (treeOutput c input n)) t

def syncOut (c : Config) (input : Nat → Input c) (t : Nat) : Bool :=
  clockPipe c.addDelay false
    (clockPipe c.treeDelay false (clockPipe c.multDelay false (fun n => (input n).sync))) t

def validOut (c : Config) (input : Nat → Input c) (t : Nat) : Bool :=
  clockPipe ((c.levels + 1) * c.addDelay) false (clockPipe c.multDelay false (fun n => (input n).dvin)) t

structure Output where
  data : Pair
  sync : Bool
  valid : Bool
  deriving DecidableEq, Repr

def runCircuit (c : Config) (input : Nat → Input c) (t : Nat) : Output :=
  ⟨dataOut c input t, syncOut c input t, validOut c input t⟩

def convertedSpec (c : Config) (x : Pair) : Pair :=
  ⟨conversionSpec c x.re, conversionSpec c x.im⟩

theorem convertPair_exact (c : Config) (x : Pair) :
    convertPair c x = convertedSpec c x := by
  simp [convertPair, convertedSpec, convertLane_exact]

/-- Direct history specification. It calls no register, tree, or circuit runner. -/
def specification (c : Config) (input : Nat → Input c) (t : Nat) : Output :=
  { data := if c.dataDelay ≤ t then
      convertedSpec c (accumulatorSpec c input (t - c.dataDelay)) else zeroPair
    sync := if c.leadingLatency ≤ t then (input (t - c.leadingLatency)).sync else false
    valid := if c.validLatency ≤ t then (input (t - c.validLatency)).dvin else false }

theorem dataOut_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    dataOut c input t = (specification c input t).data := by
  simp only [dataOut, clockPipe_contract, specification]
  by_cases ha : c.addDelay ≤ t
  · simp only [ha, ↓reduceIte, treeOutput_contract]
    by_cases ht : c.treeDelay ≤ t - c.addDelay
    · have hd : c.dataDelay ≤ t := by simp only [Config.dataDelay]; omega
      have hi : t - c.addDelay - c.treeDelay = t - c.dataDelay := by
        simp only [Config.dataDelay]; omega
      simp [ht, hd, hi, convertPair_exact]
    · have hd : ¬ c.dataDelay ≤ t := by simp only [Config.dataDelay]; omega
      simp [ht, hd, convertPair_zero]
  · have hd : ¬ c.dataDelay ≤ t := by simp only [Config.dataDelay]; omega
    simp [ha, hd]

theorem syncOut_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    syncOut c input t = (specification c input t).sync := by
  unfold syncOut
  rw [clockPipe_compose c.treeDelay c.addDelay,
    clockPipe_compose c.multDelay (c.treeDelay + c.addDelay)]
  simp only [clockPipe_contract, specification, Config.leadingLatency, Config.dataDelay]
  rfl

theorem validOut_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    validOut c input t = (specification c input t).valid := by
  unfold validOut
  rw [clockPipe_compose c.multDelay ((c.levels + 1) * c.addDelay)]
  simp only [clockPipe_contract, specification, Config.validLatency]
  rfl

/-- Complete public-output refinement for every legal configuration, every
infinite history, and every clock, including all startup and zero-delay cases. -/
theorem stream_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    runCircuit c input t = specification c input t := by
  simp only [runCircuit, dataOut_contract, syncOut_contract, validOut_contract]

def run (c : Config) (input : Nat → Input c) (clocks : Nat) : List Output :=
  (List.range clocks).map (runCircuit c input)

theorem run_length (c : Config) (input : Nat → Input c) (clocks : Nat) :
    (run c input clocks).length = clocks := by simp [run]

/-- Ghost input-clock identities are independent of payload equality. -/
def origin (delay t : Nat) : Option Nat := if delay ≤ t then some (t - delay) else none

def origins (c : Config) (t : Nat) : Option Nat × Option Nat × Option Nat :=
  (origin c.leadingLatency t, origin c.dataDelay t, origin c.validLatency t)

theorem origin_identity (delay t n : Nat) :
    origin delay t = some n ↔ t = n + delay := by
  simp only [origin]
  by_cases h : delay ≤ t <;> simp [h] <;> omega

theorem origin_no_loss (delay n : Nat) : origin delay (n + delay) = some n := by
  simp [origin]

theorem origin_no_duplication (delay s t n : Nat)
    (hs : origin delay s = some n) (ht : origin delay t = some n) : s = t := by
  have := (origin_identity delay s n).mp hs
  have := (origin_identity delay t n).mp ht
  omega

theorem origin_order (delay s t n m : Nat) (hs : origin delay s = some n)
    (ht : origin delay t = some m) (hst : s < t) : n < m := by
  have := (origin_identity delay s n).mp hs
  have := (origin_identity delay t m).mp ht
  omega

theorem data_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.leadingLatency)).data =
      convertedSpec c (addPair
        (productSpec c (input n).dinRe (input n).dinIm (input n).coeff)
        (sumPairs (tailPairs c (input (n + c.multDelay))))) := by
  rw [stream_contract]
  have hd : c.dataDelay ≤ n + c.leadingLatency := by
    simp only [Config.leadingLatency]; omega
  have hi : n + c.leadingLatency - c.dataDelay = n + c.multDelay := by
    simp only [Config.leadingLatency]; omega
  simp [specification, hd, hi, accumulatorSpec]

theorem sync_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.leadingLatency)).sync = (input n).sync := by
  rw [stream_contract]
  simp [specification]

theorem valid_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.validLatency)).valid = (input n).dvin := by
  rw [stream_contract]
  simp [specification]

theorem pipeline_startup (c : Config) (input : Nat → Input c) (t : Nat) :
    (t < c.dataDelay → (runCircuit c input t).data = zeroPair) ∧
    (t < c.leadingLatency → (runCircuit c input t).sync = false) ∧
    (t < c.validLatency → (runCircuit c input t).valid = false) := by
  rw [stream_contract]
  simp only [specification]
  constructor
  · intro h; simp [show ¬ c.dataDelay ≤ t by omega]
  constructor
  · intro h; simp [show ¬ c.leadingLatency ≤ t by omega]
  · intro h; simp [show ¬ c.validLatency ≤ t by omega]

theorem output_range (c : Config) (input : Nat → Input c) (t : Nat) :
    c.format.Contains (runCircuit c input t).data.re ∧
    c.format.Contains (runCircuit c input t).data.im := by
  simp only [runCircuit, dataOut, clockPipe_contract]
  split
  · exact convertPair_range c _
  · exact ⟨c.format.zero_in_range, c.format.zero_in_range⟩

def outputBus (c : Config) (output : Output) : BitVec (c.outputWidth + c.outputWidth) :=
  packComplex (BitVec.ofInt c.outputWidth output.data.re)
    (BitVec.ofInt c.outputWidth output.data.im)

theorem output_bus_roundtrip (c : Config) (output : Output) :
    splitComplex (outputBus c output) =
      (BitVec.ofInt c.outputWidth output.data.re, BitVec.ofInt c.outputWidth output.data.im) :=
  split_packComplex _ _

theorem prefix_consistency (c : Config) (x y : Nat → Input c) (t : Nat)
    (h : ∀ n, n ≤ t → x n = y n) : runCircuit c x t = runCircuit c y t := by
  rw [stream_contract, stream_contract]
  have ha : ∀ s, s ≤ t → accumulatorSpec c x s = accumulatorSpec c y s := by
    intro s hs
    simp only [accumulatorSpec]
    rw [h s hs]
    split
    · rw [h (s - c.multDelay) (by omega)]
    · rfl
  simp only [specification]
  congr 1
  · split
    · rw [ha _ (by omega)]
    · rfl
  · split
    · rw [h _ (by omega)]
    · rfl
  · split
    · rw [h _ (by omega)]
    · rfl

/-- dvin and sync are independent delayed sidebands; neither stalls arithmetic. -/
theorem controls_do_not_gate_data (c : Config) (input : Nat → Input c)
    (sync valid : Nat → Bool) (t : Nat) :
    (runCircuit c (fun n => { input n with sync := sync n, dvin := valid n }) t).data =
      (runCircuit c input t).data := by
  rw [stream_contract, stream_contract]
  rfl

/-- CASPER-109. Input clocks agree even during fill, independently of bit values. -/
theorem sideband_origins_aligned (c : Config) (t : Nat) :
    (origins c t).1 = (origins c t).2.2 ∧
    (origins c t).2.2 = origin (c.multDelay + (ceilLog2 c.taps + 1) * c.addDelay) t := by
  simp only [origins, c.latency_alignment, Config.validLatency, Config.levels, and_self]

/-- A single deadline for the leading sample and both sidebands.
The packed tail still enters at the later, tree-input clock. -/
theorem aligned_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    runCircuit c input (n + (c.multDelay + (ceilLog2 c.taps + 1) * c.addDelay)) =
      ⟨convertedSpec c (addPair
        (productSpec c (input n).dinRe (input n).dinIm (input n).coeff)
        (sumPairs (tailPairs c (input (n + c.multDelay))))),
       (input n).sync, (input n).dvin⟩ := by
  have hv := valid_delivery c input n
  rw [← c.latency_alignment] at hv
  change runCircuit c input (n + c.validLatency) = _
  rw [← c.latency_alignment, ← data_delivery c input n, ← sync_delivery c input n, ← hv]

theorem aligned_startup (c : Config) (input : Nat → Input c) (t : Nat)
    (h : t < c.multDelay + (ceilLog2 c.taps + 1) * c.addDelay) :
    (runCircuit c input t).sync = false ∧ (runCircuit c input t).valid = false := by
  have hs := (pipeline_startup c input t).2
  rw [c.latency_alignment] at hs
  exact ⟨hs.1 h, hs.2 h⟩

def zeroInput (c : Config) : Input c :=
  ⟨0, 0, 0, fun _ => (0, 0), false, false⟩

/-- A legal infinite productive service history exists for every configuration.
Clock delivery is unconditional; no output-side service premise is assumed. -/
theorem productive_history (c : Config) (n : Nat) :
    (runCircuit c (fun _ => { zeroInput c with dvin := true, sync := true })
      (n + c.leadingLatency)).sync = true ∧
    (runCircuit c (fun _ => { zeroInput c with dvin := true, sync := true })
      (n + c.validLatency)).valid = true ∧
    origin c.leadingLatency (n + c.leadingLatency) = some n ∧
    origin c.dataDelay (n + c.dataDelay) = some n := by
  simp [sync_delivery, valid_delivery, origin]

def twoCycleConfig : Config :=
  standardConfig 1 7 17 7 2 2 1 false true true false .truncate

def pulseInput (c : Config) (n : Nat) : Input c :=
  { zeroInput c with sync := decide (n = 0), dvin := decide (n = 0) }

/-- The baseline pulse now arrives on both lanes at clock six. -/
theorem aligned_pulse_execution :
    twoCycleConfig.leadingLatency = 6 ∧ twoCycleConfig.validLatency = 6 ∧
    (runCircuit twoCycleConfig (pulseInput twoCycleConfig) 5).valid = false ∧
    (runCircuit twoCycleConfig (pulseInput twoCycleConfig) 5).sync = false ∧
    (runCircuit twoCycleConfig (pulseInput twoCycleConfig) 6).sync = true ∧
    (runCircuit twoCycleConfig (pulseInput twoCycleConfig) 6).valid = true := by
  simp only [stream_contract]
  simp [specification, Config.leadingLatency, Config.validLatency, Config.dataDelay,
    Config.treeDelay, Config.levels, Config.taps, Config.multDelay, Config.addDelay,
    twoCycleConfig, standardConfig, ceilLog2, pulseInput]

theorem equal_payload_distinct_events :
    origin 3 10 = some 7 ∧ origin 3 11 = some 8 ∧ (7 : Nat) ≠ 8 := by decide

structure Graph where
  inputPorts : List (String × Nat)
  outputPorts : List (String × Nat)
  nodes : List (String × String)
  wires : List (String × Nat × String × Nat)
  tapCount : Nat
  adderLevels : Nat
  multiplierLatency : Nat
  adderLatency : Nat
  convertLatency : Nat
  validChildLatency : Nat
  scaleShift : Int
  debugLogger : Bool
  asyncMetadata : Bool
  useHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

def generatedGraph (c : Config) : Graph :=
  { inputPorts := [("din",1),("sync",2),("coeff",3),("dvin",4),("taps_in",5)]
    outputPorts := [("dout",1),("sync_out",2),("dv_out",3)]
    nodes := [("split_data","bus_expand"),("interpret_coeff","Reinterpret"),
      ("Mult1","Mult"),("Mult","Mult"),("ri_to_c","ri_to_c"),
      ("Concat","Concat"),("Delay","Delay"),("Delay1","Delay"),
      ("pfb_add_tree_async","pfb_add_tree_async")]
    wires := [("din",1,"split_data",1),("coeff",1,"interpret_coeff",1),
      ("split_data",1,"Mult1",1),("split_data",2,"Mult",1),
      ("interpret_coeff",1,"Mult1",2),("interpret_coeff",1,"Mult",2),
      ("Mult1",1,"ri_to_c",1),("Mult",1,"ri_to_c",2),
      ("ri_to_c",1,"Concat",1),("taps_in",1,"Concat",2),
      ("Concat",1,"pfb_add_tree_async",1),("sync",1,"Delay",1),
      ("Delay",1,"pfb_add_tree_async",2),("dvin",1,"Delay1",1),
      ("Delay1",1,"pfb_add_tree_async",3),
      ("pfb_add_tree_async",1,"dout",1),("pfb_add_tree_async",2,"sync_out",1),
      ("pfb_add_tree_async",3,"dv_out",1)]
    tapCount := c.taps
    adderLevels := c.levels
    multiplierLatency := c.multDelay
    adderLatency := c.addDelay
    convertLatency := c.addDelay
    validChildLatency := (c.levels + 1) * c.addDelay
    scaleShift := -(1 + (c.levels : Int))
    debugLogger := c.raw.debug
    asyncMetadata := c.raw.async
    useHDL := c.raw.useHDL
    useEmbedded := c.raw.useEmbedded }

theorem public_interface (c : Config) :
    (generatedGraph c).inputPorts =
      [("din",1),("sync",2),("coeff",3),("dvin",4),("taps_in",5)] ∧
    (generatedGraph c).outputPorts = [("dout",1),("sync_out",2),("dv_out",3)] :=
  ⟨rfl,rfl⟩

/-- The nine internal blocks of the parent, independently of the public ports. -/
theorem generated_nodes (c : Config) :
    (generatedGraph c).nodes =
      [("split_data","bus_expand"), ("interpret_coeff","Reinterpret"),
       ("Mult1","Mult"), ("Mult","Mult"), ("ri_to_c","ri_to_c"),
       ("Concat","Concat"), ("Delay","Delay"), ("Delay1","Delay"),
       ("pfb_add_tree_async","pfb_add_tree_async")] :=
  rfl

/-- Every endpoint and port number in the parent graph, including both fanouts. -/
theorem generated_wires (c : Config) :
    (generatedGraph c).wires =
      [("din",1,"split_data",1), ("coeff",1,"interpret_coeff",1),
       ("split_data",1,"Mult1",1), ("split_data",2,"Mult",1),
       ("interpret_coeff",1,"Mult1",2), ("interpret_coeff",1,"Mult",2),
       ("Mult1",1,"ri_to_c",1), ("Mult",1,"ri_to_c",2),
       ("ri_to_c",1,"Concat",1), ("taps_in",1,"Concat",2),
       ("Concat",1,"pfb_add_tree_async",1), ("sync",1,"Delay",1),
       ("Delay",1,"pfb_add_tree_async",2), ("dvin",1,"Delay1",1),
       ("Delay1",1,"pfb_add_tree_async",3),
       ("pfb_add_tree_async",1,"dout",1), ("pfb_add_tree_async",2,"sync_out",1),
       ("pfb_add_tree_async",3,"dv_out",1)] :=
  rfl

/-- The second Concat input comes directly from the undelayed prior taps. -/
theorem tail_wiring (c : Config) :
    (generatedGraph c).wires.filter (fun w => w.1 == "Concat" || w.2.2.1 == "Concat") =
      [("ri_to_c",1,"Concat",1), ("taps_in",1,"Concat",2),
       ("Concat",1,"pfb_add_tree_async",1)] :=
  by rw [generated_wires]; rfl

/-- Even when their deadlines coincide, sync and valid use distinct output ports. -/
theorem output_wiring (c : Config) :
    (generatedGraph c).wires.filter (fun w => w.1 == "pfb_add_tree_async") =
      [("pfb_add_tree_async",1,"dout",1), ("pfb_add_tree_async",2,"sync_out",1),
       ("pfb_add_tree_async",3,"dv_out",1)] :=
  by rw [generated_wires]; rfl

theorem generated_flags (c : Config) :
    (generatedGraph c).debugLogger = c.raw.debug ∧
    (generatedGraph c).asyncMetadata = c.raw.async ∧
    (generatedGraph c).useHDL = c.raw.useHDL ∧
    (generatedGraph c).useEmbedded = c.raw.useEmbedded :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem generated_child_parameters (c : Config) :
    (generatedGraph c).tapCount = c.taps ∧
    (generatedGraph c).adderLevels = ceilLog2 c.taps ∧
    (generatedGraph c).multiplierLatency = c.multDelay ∧
    (generatedGraph c).adderLatency = c.addDelay ∧
    (generatedGraph c).convertLatency = c.addDelay ∧
    (generatedGraph c).validChildLatency = (ceilLog2 c.taps + 1) * c.addDelay ∧
    (generatedGraph c).scaleShift = -(1 + (c.levels : Int)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def debugSamples (c : Config) (input : Nat → Input c) (t : Nat) : Option (List Pair) :=
  if c.raw.debug then some (treeInput c input t) else none

theorem debug_capture (c : Config) (input : Nat → Input c) (t : Nat) :
    (c.raw.debug = true → debugSamples c input t = some (treeInput c input t)) ∧
    (c.raw.debug = false → debugSamples c input t = none) := by
  constructor <;> intro h <;> simp [debugSamples, h]

end Casper.Blocks.LastTapAsync

namespace Casper.Blocks.LastTapAsync

/-- Physical output encoding preserves the represented saturated signed or
unsigned value, not merely the bit pattern. -/
theorem public_output_decoding (c : Config) (input : Nat → Input c) (t : Nat) :
    let lanes := splitComplex (outputBus c (runCircuit c input t))
    Pair.mk (decode c lanes.1) (decode c lanes.2) = (runCircuit c input t).data := by
  simp only [output_bus_roundtrip]
  have h := output_range c input t
  change Pair.mk (decode c (encodeLane c (runCircuit c input t).data.re))
    (decode c (encodeLane c (runCircuit c input t).data.im)) = _
  rw [decode_encodeLane c _ h.1, decode_encodeLane c _ h.2]

namespace Config

def withFlags (c : Config) (async hdl embedded : Bool) : Config :=
  ⟨{ c.raw with async := async, useHDL := hdl, useEmbedded := embedded }, c.legal⟩

end Config

def Input.withFlags (x : Input c) (async hdl embedded : Bool) :
    Input (c.withFlags async hdl embedded) :=
  ⟨x.dinRe, x.dinIm, x.coeff, x.taps, x.sync, x.dvin⟩

/-- The source only forwards implementation flags and retains async metadata;
all clocked arithmetic and public sidebands have identical mathematical behavior. -/
theorem implementation_async_invariance (c : Config) (input : Nat → Input c)
    (async hdl embedded : Bool) (t : Nat) :
    runCircuit (c.withFlags async hdl embedded)
      (fun n => (input n).withFlags async hdl embedded) t = runCircuit c input t := by
  rw [stream_contract, stream_contract]
  rfl

/-- Logger address before MATLAB string formatting: input number, reversed
one-based lane suffix, and unsigned interpreted code in debug mode. -/
def debugField (c : Config) (input : Nat → Input c) (t : Nat)
    (tap : Fin c.taps) (imag : Bool) : Int × Nat × Int :=
  let pair := (treeInput c input t).getD tap.val zeroPair
  (c.raw.inputNum, 2 * c.taps - (2 * tap.val + if imag then 1 else 0),
    if imag then pair.im else pair.re)

theorem debug_field_numbering (c : Config) (input : Nat → Input c) (t : Nat)
    (tap : Fin c.taps) :
    (debugField c input t tap false).1 = c.raw.inputNum ∧
    (debugField c input t tap false).2.1 = 2 * c.taps - 2 * tap.val ∧
    (debugField c input t tap true).2.1 = 2 * c.taps - (2 * tap.val + 1) := by
  simp [debugField]

theorem debug_suffix_positive (c : Config) (input : Nat → Input c) (t : Nat)
    (tap : Fin c.taps) (imag : Bool) :
    0 < (debugField c input t tap imag).2.1 ∧
      (debugField c input t tap imag).2.1 ≤ 2 * c.taps := by
  have h := tap.isLt
  cases imag <;> simp only [debugField, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega

def arithmeticWitnessInput (c : Config) : Input c :=
  { zeroInput c with dinRe := BitVec.ofNat c.dataWidth 255, dinIm := BitVec.ofNat c.dataWidth 2, coeff := BitVec.ofNat c.coeffWidth 2 }

def debugWitnessConfig : Config :=
  standardConfig 1 7 17 7 1 2 1 true true true false .truncate

/-- Data continues to move with valid permanently low; signed and unsigned
interpretation and debug scaling are distinguished through the full runner. -/
theorem signed_nonzero_execution :
    (runCircuit defaultConfig (fun _ => arithmeticWitnessInput defaultConfig) 4).data =
      ⟨-4,8⟩ ∧
    (runCircuit defaultConfig (fun _ => arithmeticWitnessInput defaultConfig) 4).valid = false := by
  simp only [stream_contract]
  simp only [specification, convertedSpec, conversionSpec, Config.sourcePoint,
    Config.outputPoint, Config.format, Config.productWidth, Config.outputWidth,
    Config.coeffWidth, Config.dataWidth, Config.multDelay, Config.addDelay,
    Config.leadingLatency, Config.validLatency, Config.dataDelay, Config.treeDelay,
    Config.levels, Config.taps, defaultConfig, defaultRaw]
  simp [ceilLog2] <;> decide

theorem debug_nonzero_execution :
    (runCircuit debugWitnessConfig (fun _ => arithmeticWitnessInput debugWitnessConfig) 4).data =
      ⟨127,1⟩ ∧
    (runCircuit debugWitnessConfig (fun _ => arithmeticWitnessInput debugWitnessConfig) 4).valid = false := by
  simp only [stream_contract]
  simp only [specification, convertedSpec, conversionSpec, Config.sourcePoint,
    Config.outputPoint, Config.format, Config.productWidth, Config.outputWidth,
    Config.coeffWidth, Config.dataWidth, Config.multDelay, Config.addDelay,
    Config.leadingLatency, Config.validLatency, Config.dataDelay, Config.treeDelay,
    Config.levels, Config.taps,
    debugWitnessConfig, standardConfig]
  simp [ceilLog2] <;> decide

def singleCombinationalConfig : Config :=
  standardConfig 0 1 3 1 0 0 0 false false false false .truncate

def singleCombinationalInput : Input singleCombinationalConfig :=
  { zeroInput singleCombinationalConfig with dinRe := BitVec.ofNat 2 3, dinIm := BitVec.ofNat 2 1, coeff := BitVec.ofNat 2 1, sync := true, dvin := true }

theorem one_tap_zero_latency_execution :
    singleCombinationalConfig.levels = 0 ∧
    (runCircuit singleCombinationalConfig (fun _ => singleCombinationalInput) 0).data = ⟨-1,1⟩ ∧
    (runCircuit singleCombinationalConfig (fun _ => singleCombinationalInput) 0).sync = true ∧
    (runCircuit singleCombinationalConfig (fun _ => singleCombinationalInput) 0).valid = true ∧
    (runCircuit singleCombinationalConfig (fun _ => singleCombinationalInput) 1).valid = true := by
  simp only [stream_contract]
  simp only [specification, convertedSpec, conversionSpec, Config.sourcePoint,
    Config.outputPoint, Config.format, Config.productWidth, Config.outputWidth,
    Config.coeffWidth, Config.dataWidth, Config.multDelay, Config.addDelay,
    Config.leadingLatency, Config.validLatency, Config.dataDelay, Config.treeDelay,
    Config.levels, Config.taps,
    singleCombinationalConfig, standardConfig]
  simp [ceilLog2] <;> decide

def tailClockInput (n : Nat) : Input defaultConfig :=
  { zeroInput defaultConfig with taps := fun _ => (BitVec.ofNat 16 n, 0) }

theorem undelayed_tail_execution :
    (runCircuit defaultConfig tailClockInput 4).data = ⟨4,0⟩ ∧
    (origins defaultConfig 4).1 = some 0 ∧
    (origins defaultConfig 4).2.1 = some 2 := by
  simp only [stream_contract]
  simp only [specification, convertedSpec, conversionSpec, Config.sourcePoint,
    Config.outputPoint, Config.format, Config.productWidth, Config.outputWidth,
    Config.coeffWidth, Config.dataWidth, Config.multDelay, Config.addDelay,
    Config.leadingLatency, Config.validLatency, Config.dataDelay, Config.treeDelay,
    Config.levels, Config.taps, origins, origin, defaultConfig, defaultRaw]
  simp [ceilLog2] <;> decide

end Casper.Blocks.LastTapAsync

namespace Casper.Blocks.LastTapAsync.Frontend

/-- Evaluated integral doubles, literal strings and normalized typed arrays.
For array cells the class and dimensions participate in equality, and none
denotes a NaN. The outer cell of defaults is retained separately in Key. -/
inductive Value where
  | num (n : Int)
  | text (s : String)
  | array (className : String) (dimensions : List Nat) (cells : List (Option Int))
  deriving DecidableEq

abbrev Args := List (String × Value)

inductive Mask where
  | parent | child | adder | bus
  deriving DecidableEq

def defaults : Mask → Args
  | .parent => []
  | .child => [("block_version", .num 2)]
  | .adder => [("n_inputs", .num 3), ("csp_latency", .num 1),
      ("first_stage_hdl", .text "off"), ("adder_imp", .text "Fabric"),
      ("dvalid_en", .text "off"), ("floating_point", .text "off"),
      ("float_type", .text "single"), ("exp_width", .num 8), ("frac_width", .num 24)]
  | .bus => [("mode", .text "divisions of equal size"), ("outputNum", .num 2),
      ("outputWidth", .num 8), ("outputBinaryPt", .num 7), ("outputArithmeticType", .num 1),
      ("outputToWorkspace", .text "off"), ("variablePrefix", .text "out"),
      ("outputToModelAsWell", .text "off"), ("block_version", .num 1), ("draw_version", .num 3)]

/-- First matching name, followed by the initializer defaults. None denotes
the get_var missing-value sentinel. Values never participate as names. -/
def getVar (m : Mask) (xs : Args) (k : String) : Option Value :=
  (xs.lookup k).or ((defaults m).lookup k)

theorem first_key (m : Mask) (xs : Args) (k : String) (v : Value) :
    getVar m ((k,v) :: xs) k = some v := by simp [getVar, List.lookup]

theorem skip_value (m : Mask) (xs : Args) (k j : String) (h : k ≠ j) :
    getVar m ((j,.text k) :: xs) k = getVar m xs k := by
  simp [getVar, List.lookup, show (k == j) = false from beq_eq_false_iff_ne.mpr h]

theorem fallback (m : Mask) (k : String) :
    getVar m [] k = (defaults m).lookup k := rfl

theorem parent_child_fallbacks (k : String) :
    getVar .parent [] k = none ∧
    getVar .child [] k = (if k = "block_version" then some (.num 2) else none) := by
  by_cases h : k = "block_version"
  · subst k; exact ⟨rfl, by simp [getVar, defaults]⟩
  · simp [getVar, defaults, List.lookup, h, show (k == "block_version") = false from beq_eq_false_iff_ne.mpr h]

theorem adder_fallbacks :
    defaults .adder = [("n_inputs", .num 3), ("csp_latency", .num 1),
      ("first_stage_hdl", .text "off"), ("adder_imp", .text "Fabric"),
      ("dvalid_en", .text "off"), ("floating_point", .text "off"),
      ("float_type", .text "single"), ("exp_width", .num 8), ("frac_width", .num 24)] := rfl

theorem bus_fallbacks :
    defaults .bus = [("mode", .text "divisions of equal size"), ("outputNum", .num 2),
      ("outputWidth", .num 8), ("outputBinaryPt", .num 7), ("outputArithmeticType", .num 1),
      ("outputToWorkspace", .text "off"), ("variablePrefix", .text "out"),
      ("outputToModelAsWell", .text "off"), ("block_version", .num 1), ("draw_version", .num 3)] ∧
    getVar .bus [] "show_format" = none := ⟨rfl, rfl⟩

def latencyArg (xs : Args) : Option Value :=
  match xs.lookup "csp_latency", xs.lookup "latency" with
  | none, some v => some v
  | _, _ => getVar .adder xs "csp_latency"

theorem latency_precedence (xs : Args) :
    latencyArg xs = (xs.lookup "csp_latency").or ((xs.lookup "latency").or (some (.num 1))) := by
  unfold latencyArg getVar
  cases xs.lookup "csp_latency" <;> cases xs.lookup "latency" <;> rfl

def onOff (b : Bool) : String := if b then "on" else "off"

def quantName : Quantization → String
  | .truncate => "Truncate"
  | .nearestAway => "Round  (unbiased: +/- Inf)"
  | .nearestEven => "Round  (unbiased: Even Values)"

theorem quantization_choices :
    quantName .truncate = "Truncate" ∧ quantName .nearestAway = "Round  (unbiased: +/- Inf)" ∧
    quantName .nearestEven = "Round  (unbiased: Even Values)" ∧
    sourceQuantization .truncate = .truncate ∧ sourceQuantization .nearestAway = .nearestAway ∧
    sourceQuantization .nearestEven = .nearestEven := by decide

/-- Visibility in mask order. The GUI callback clears embedded before hiding it.
The initializer itself uses the supplied flags verbatim. -/
def hdlCallback (r : RawConfig) : RawConfig × List Bool :=
  (if r.useHDL then { r with useEmbedded := false } else r,
   List.replicate 9 true ++ [!r.useHDL, true, true])

theorem hdl_callback_branches (r : RawConfig) :
    hdlCallback { r with useHDL := true } =
      ({ r with useHDL := true, useEmbedded := false },
       [true,true,true,true,true,true,true,true,true,false,true,true]) ∧
    hdlCallback { r with useHDL := false } =
      ({ r with useHDL := false }, List.replicate 12 true) := ⟨rfl,rfl⟩

def parentArgs (r : RawConfig) : Args :=
  [("input_num", .num r.inputNum), ("total_taps", .num r.totalTaps),
   ("data_in_bits", .num r.dataInBits), ("data_out_bits", .num r.dataOutBits),
   ("coeff_bits", .num r.coeffBits), ("add_latency", .num r.addLatency),
   ("mult_latency", .num r.multLatency), ("quantization", .text (quantName r.quantization)),
   ("use_hdl", .text (onOff r.useHDL)), ("use_embedded", .text (onOff r.useEmbedded)),
   ("async", .text (onOff r.async)), ("debug_mode", .text (onOff r.debug))]

def propagate (xs : Args) (fields : List String) : Args :=
  fields.filterMap (fun k => (getVar .parent xs k).map (fun v => (k,v)))

def childArgs (r : RawConfig) : Args :=
  propagate (parentArgs r) ["input_num","total_taps","data_in_bits","data_out_bits",
    "coeff_bits","add_latency","quantization","debug_mode"]

theorem propagate_missing (xs : Args) (k : String) (ks : List String)
    (h : xs.lookup k = none) : propagate xs (k :: ks) = propagate xs ks := by
  simp [propagate, getVar, h, defaults]

theorem parent_callback (r : RawConfig) :
    parentArgs r =
      [("input_num", .num r.inputNum), ("total_taps", .num r.totalTaps),
       ("data_in_bits", .num r.dataInBits), ("data_out_bits", .num r.dataOutBits),
       ("coeff_bits", .num r.coeffBits), ("add_latency", .num r.addLatency),
       ("mult_latency", .num r.multLatency), ("quantization", .text (quantName r.quantization)),
       ("use_hdl", .text (onOff r.useHDL)), ("use_embedded", .text (onOff r.useEmbedded)),
       ("async", .text (onOff r.async)), ("debug_mode", .text (onOff r.debug))] := rfl

theorem child_callback (r : RawConfig) :
    childArgs r =
      [("input_num", .num r.inputNum), ("total_taps", .num r.totalTaps),
       ("data_in_bits", .num r.dataInBits), ("data_out_bits", .num r.dataOutBits),
       ("coeff_bits", .num r.coeffBits), ("add_latency", .num r.addLatency),
       ("quantization", .text (quantName r.quantization)), ("debug_mode", .text (onOff r.debug))] := rfl

theorem library_defaults :
    parentArgs defaultRaw =
      [("input_num", .num 1), ("total_taps", .num 2), ("data_in_bits", .num 8),
       ("data_out_bits", .num 18), ("coeff_bits", .num 8), ("add_latency", .num 1),
       ("mult_latency", .num 2), ("quantization", .text "Truncate"),
       ("use_hdl", .text "on"), ("use_embedded", .text "off"),
       ("async", .text "on"), ("debug_mode", .text "off")] ∧
    childArgs defaultRaw =
      [("input_num", .num 1), ("total_taps", .num 2), ("data_in_bits", .num 8),
       ("data_out_bits", .num 18), ("coeff_bits", .num 8), ("add_latency", .num 1),
       ("quantization", .text "Truncate"), ("debug_mode", .text "off")] := ⟨rfl,rfl⟩

/-- Mask initialization order differs from both dialog and get_var order.
Checkbox and radio values in evaluated fields use zero and index one. -/
def adderArgs (n a : Int) (fresh : Bool) : Args :=
  [("n_inputs", .num n), ("csp_latency", .num a), ("adder_imp", .text "Fabric"),
   ("dvalid_en", .num 0), ("floating_point", .num 0), ("float_type", .num 1),
   ("exp_width", .num 0), ("frac_width", .num 0), ("first_stage_hdl", .text (onOff fresh))]

theorem adder_callback (n a : Int) (fresh : Bool) :
    adderArgs n a fresh =
      [("n_inputs", .num n), ("csp_latency", .num a), ("adder_imp", .text "Fabric"),
       ("dvalid_en", .num 0), ("floating_point", .num 0), ("float_type", .num 1),
       ("exp_width", .num 0), ("frac_width", .num 0),
       ("first_stage_hdl", .text (if fresh then "on" else "off"))] ∧
    latencyArg (adderArgs n a fresh) = some (.num a) := ⟨rfl,rfl⟩

def busArgs (n w bp arith : Int) (log : Bool) (label : String) (model : Bool) : Args :=
  [("mode", .text "divisions of equal size"), ("outputNum", .num n), ("outputWidth", .num w),
   ("outputBinaryPt", .num bp), ("outputArithmeticType", .num arith),
   ("show_format", .text "off"), ("outputToWorkspace", .text (onOff log)),
   ("variablePrefix", .text label), ("outputToModelAsWell", .text (onOff model))]

def splitArgs (r : RawConfig) : Args :=
  busArgs 2 r.dataInBits (if r.debug then 0 else r.dataInBits - 1)
    (if r.debug then 0 else 1) false "out" true

def workspaceArgs (r : RawConfig) : Option Args :=
  if r.debug then some (busArgs (r.totalTaps * 2) (r.coeffBits + r.dataInBits)
    0 0 true ("lasttap" ++ toString r.inputNum) false) else none

theorem split_callback (r : RawConfig) :
    splitArgs r = [("mode", .text "divisions of equal size"), ("outputNum", .num 2),
      ("outputWidth", .num r.dataInBits), ("outputBinaryPt", .num (if r.debug then 0 else r.dataInBits - 1)),
      ("outputArithmeticType", .num (if r.debug then 0 else 1)), ("show_format", .text "off"),
      ("outputToWorkspace", .text "off"), ("variablePrefix", .text "out"),
      ("outputToModelAsWell", .text "on")] := rfl

theorem workspace_callback (r : RawConfig) :
    workspaceArgs { r with debug := false } = none ∧
    workspaceArgs { r with debug := true } = some
      [("mode", .text "divisions of equal size"), ("outputNum", .num (r.totalTaps * 2)),
       ("outputWidth", .num (r.coeffBits + r.dataInBits)), ("outputBinaryPt", .num 0),
       ("outputArithmeticType", .num 0), ("show_format", .text "off"),
       ("outputToWorkspace", .text "on"), ("variablePrefix", .text ("lasttap" ++ toString r.inputNum)),
       ("outputToModelAsWell", .text "off")] := ⟨rfl,rfl⟩

/-- Textual dialog values, before callback evaluation. -/
def adderDialog (saved : Bool) : List (String × String) :=
  [("n_inputs","2"), ("csp_latency",if saved then "add_latency" else "1"),
   ("adder_imp","Fabric"), ("first_stage_hdl",onOff (!saved)), ("floating_point","off"),
   ("dvalid_en","off"), ("float_type","single"), ("frac_width","0"), ("exp_width","0")]

def busDialog (saved : Bool) : List (String × String) :=
  [("mode","divisions of equal size"), ("outputNum","2"),
   ("outputWidth",if saved then "data_in_bits" else "16"),
   ("outputBinaryPt",if saved then "data_in_bits - 1" else "0"),
   ("outputArithmeticType",if saved then "1" else "0"), ("show_format","off"),
   ("outputToWorkspace","off"), ("variablePrefix","out"), ("outputToModelAsWell","on")]

theorem adder_dialogs :
    adderDialog true = [("n_inputs","2"), ("csp_latency","add_latency"), ("adder_imp","Fabric"),
      ("first_stage_hdl","off"), ("floating_point","off"), ("dvalid_en","off"),
      ("float_type","single"), ("frac_width","0"), ("exp_width","0")] ∧
    adderDialog false = [("n_inputs","2"), ("csp_latency","1"), ("adder_imp","Fabric"),
      ("first_stage_hdl","on"), ("floating_point","off"), ("dvalid_en","off"),
      ("float_type","single"), ("frac_width","0"), ("exp_width","0")] := ⟨rfl,rfl⟩

theorem bus_dialogs :
    busDialog true = [("mode","divisions of equal size"), ("outputNum","2"),
      ("outputWidth","data_in_bits"), ("outputBinaryPt","data_in_bits - 1"),
      ("outputArithmeticType","1"), ("show_format","off"), ("outputToWorkspace","off"),
      ("variablePrefix","out"), ("outputToModelAsWell","on")] ∧
    busDialog false = [("mode","divisions of equal size"), ("outputNum","2"),
      ("outputWidth","16"), ("outputBinaryPt","0"), ("outputArithmeticType","0"),
      ("show_format","off"), ("outputToWorkspace","off"), ("variablePrefix","out"),
      ("outputToModelAsWell","on")] := ⟨rfl,rfl⟩

/-- The first pair holds one nested defaults cell. The adder alone inserts
two drawing versions between that cell and the evaluated callback arguments. -/
abbrev Key := List (String × (Args ⊕ Value))

def ordered (xs : Args) : Key := xs.map (fun p => (p.1, .inr p.2))

def stateArgs (m : Mask) (xs : Args) : Key :=
  ("defaults", .inl (defaults m)) :: (match m with
    | .adder => [("adder_tree_draw_version", .inr (.num 5)), ("draw_version", .inr (.num 3))]
    | _ => []) ++ ordered xs

theorem ordered_pairs (k : String) (v : Value) (xs : Args) :
    ordered ((k,v) :: xs) = (k, .inr v) :: ordered xs ∧ ordered [] = [] := ⟨rfl,rfl⟩

theorem state_keys (xs : Args) :
    stateArgs .parent xs = ("defaults", .inl []) :: ordered xs ∧
    stateArgs .child xs = ("defaults", .inl [("block_version", .num 2)]) :: ordered xs ∧
    stateArgs .adder xs = ("defaults", .inl (defaults .adder)) ::
      ("adder_tree_draw_version", .inr (.num 5)) ::
      ("draw_version", .inr (.num 3)) :: ordered xs ∧
    stateArgs .bus xs = ("defaults", .inl (defaults .bus)) :: ordered xs := ⟨rfl,rfl,rfl,rfl⟩

abbrev Hash := Key → Nat

/-- Missing or unreadable snapshot fields miss. Parameters are an assignment
log, read from the right for setfield semantics. -/
structure Cache where
  version : Option Nat := none
  state : Option Nat := none
  snapshot : Option Key := none
  parameters : Option Key := none
  persistent : Bool := false

def sameState (hash : Hash) (old : Cache) (key : Key) : Bool :=
  decide (old.version = some 3 ∧ old.state = some (hash key) ∧ old.snapshot = some key)

def exactFields (params : Option Key) (key : Key) : Bool :=
  match params with
  | none => false
  | some ps => (ps.map Prod.fst).eraseDups.length == key.length &&
      key.all (fun p => decide (ps.reverse.lookup p.1 = some p.2))

def hit (m : Mask) (hash : Hash) (old : Cache) (xs : Args) : Bool :=
  let key := stateArgs m xs
  sameState hash old key && (m != .bus || exactFields old.parameters key)

theorem hit_iff (m : Mask) (hash : Hash) (old : Cache) (xs : Args) :
    hit m hash old xs = true ↔
      old.version = some 3 ∧ old.state = some (hash (stateArgs m xs)) ∧
      old.snapshot = some (stateArgs m xs) ∧
      (m = .bus → exactFields old.parameters (stateArgs m xs) = true) := by
  cases m <;> simp [hit, sameState, and_assoc]

theorem exact_fields_iff (ps key : Key) :
    exactFields (some ps) key = true ↔
      (ps.map Prod.fst).eraseDups.length = key.length ∧
      ∀ p ∈ key, ps.reverse.lookup p.1 = some p.2 := by
  simp [exactFields, List.all_eq_true]

theorem stale_or_collision (m : Mask) (hash : Hash) (old : Cache) (xs : Args)
    (h : old.version ≠ some 3 ∨ old.state ≠ some (hash (stateArgs m xs)) ∨
      old.snapshot ≠ some (stateArgs m xs)) : hit m hash old xs = false := by
  apply Bool.eq_false_iff.mpr
  intro hitTrue
  obtain ⟨a,b,c,_⟩ := (hit_iff m hash old xs).mp hitTrue
  exact h.elim (· a) (fun x => x.elim (· b) (· c))

def saveState (hash : Hash) (library : Bool) (key : Key) : Cache :=
  if library then { parameters := some key, persistent := true }
  else ⟨some 3, some (hash key), some key, some key, true⟩

def invalidate (old : Cache) : Cache :=
  if old.parameters.isSome && old.state.isSome then { old with state := none } else old

theorem save_branches (hash : Hash) (key : Key) :
    saveState hash false key = ⟨some 3, some (hash key), some key, some key, true⟩ ∧
    saveState hash true key = ⟨none,none,none,some key,true⟩ := ⟨rfl,rfl⟩

theorem save_then_lookup (hash : Hash) (m : Mask) (xs : Args) :
    hit m hash (saveState hash true (stateArgs m xs)) xs = false ∧
    (hit m hash (saveState hash false (stateArgs m xs)) xs = true ↔
      (m = .bus → exactFields (some (stateArgs m xs)) (stateArgs m xs) = true)) := by
  simp [Bool.eq_false_iff, hit_iff, saveState]

theorem bus_exact_cases (hash : Hash) :
    hit .bus hash (saveState hash false (stateArgs .bus (splitArgs defaultRaw)))
      (splitArgs defaultRaw) = true ∧
    hit .bus hash { saveState hash false (stateArgs .bus []) with parameters := none } [] = false ∧
    exactFields (some (stateArgs .bus [])) (stateArgs .bus [("n", .num 1)]) = false ∧
    exactFields (some (ordered [("n",.num 1)])) (ordered [("n",.num 2)]) = false := by
  refine ⟨(save_then_lookup hash .bus _).2.mpr (fun _ => ?_), ?_, ?_, ?_⟩
  · decide
  · simp [hit, exactFields]
  · decide
  · decide

theorem typed_snapshot_cases :
    sameState (fun _ => 0) (saveState (fun _ => 0) false
      (ordered [("k",.array "uint8" [1,2] [some 0,none])]))
      (ordered [("k",.array "int8" [1,2] [some 0,none])]) = false ∧
    sameState (fun _ => 0) (saveState (fun _ => 0) false
      (ordered [("k",.array "uint8" [1,2] [some 0,none])]))
      (ordered [("k",.array "uint8" [2,1] [some 0,none])]) = false ∧
    sameState (fun _ => 0) (saveState (fun _ => 0) false
      (ordered [("a",.num 1),("b",.num 2)]))
      (ordered [("b",.num 2),("a",.num 1)]) = false := by decide

theorem invalidation_cases (old : Cache) :
    invalidate old =
      (if old.parameters = none ∨ old.state = none then old else { old with state := none }) := by
  cases old with
  | mk v s k p b => cases p <;> cases s <;> rfl

inductive Error where
  | wrongMask | unresolved | emptyValue | count | latency | exponent | fraction | normalization
  | vectorLength | outputs | width | total | point | arithmetic | boolean | identifier
  deriving DecidableEq

/-- Evaluated field with an empty supplied value. Resolution is needed only
for a nonempty expression. The result records whether the resolved value was empty. -/
def emptyCheck (empty evaluated hasText : Bool) (resolvedEmpty : Option Bool) : Option Error :=
  if empty && evaluated && hasText then
    match resolvedEmpty with
    | none => some .unresolved
    | some false => some .emptyValue
    | some true => none
  else none

theorem empty_check_cases (e a t : Bool) (r : Option Bool) :
    emptyCheck e a t r =
      (if e ∧ a ∧ t then
        if r = none then some .unresolved else if r = some false then some .emptyValue else none
       else none) := by
  cases e <;> cases a <;> cases t <;> cases r with
  | none => rfl
  | some b => cases b <;> rfl

inductive Plan where
  | reject (e : Error) | retain | draw
  deriving DecidableEq

/-- Parent and summing child call same_state before checking the mask.
The two lower initializers validate before touching the cache. -/
def plan (m : Mask) (maskOK : Bool) (validation emptyError : Option Error) (cached : Bool) : Plan :=
  match m with
  | .parent | .child =>
    if let some e := emptyError then .reject e
    else if cached then .retain else if maskOK then .draw else .reject .wrongMask
  | .adder | .bus =>
    if !maskOK then .reject .wrongMask
    else if let some e := validation then .reject e
    else if let some e := emptyError then .reject e
    else if cached then .retain else .draw

theorem cache_first (ok cached : Bool) (v e : Option Error) :
    let result : Plan := e.elim (if cached then .retain else if ok then .draw else .reject .wrongMask) Plan.reject
    plan .parent ok v e cached = result ∧ plan .child ok v e cached = result := by
  cases e <;> exact ⟨rfl,rfl⟩

theorem validation_first (ok cached : Bool) (v e : Option Error) :
    let result : Plan := if ok then (v.or e).elim (if cached then .retain else .draw) Plan.reject
                          else .reject .wrongMask
    plan .adder ok v e cached = result ∧ plan .bus ok v e cached = result := by
  cases ok <;> cases v <;> cases e <;> exact ⟨rfl,rfl⟩

def trace (m : Mask) (hash : Hash) (old : Cache) (xs : Args) (library completed : Bool)
    (action : Plan) : Cache × Cache :=
  if action = .draw then
    let before := if m = .parent then old else invalidate old
    (before, if completed then saveState hash library (stateArgs m xs) else before)
  else (old,old)

theorem trace_cases (m : Mask) (hash : Hash) (old : Cache) (xs : Args) (lib done : Bool) (e : Error) :
    let before := if m = .parent then old else invalidate old
    trace m hash old xs lib done .retain = (old,old) ∧
    trace m hash old xs lib done (.reject e) = (old,old) ∧
    trace m hash old xs lib false .draw = (before,before) ∧
    trace m hash old xs lib true .draw = (before,saveState hash lib (stateArgs m xs)) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The resolved integer checks precede the versioned adder cache probe. -/
def adderCheck (n a : Int) (custom : Bool) (exp frac : Int) : Option Error :=
  if n ≤ 0 ∨ 9007199254740992 < n then some .count
  else if a < 0 ∨ 9007199254740992 < a then some .latency
  else if custom then
    if exp ≤ 0 ∨ 2147483647 < exp then some .exponent
    else if frac ≤ 0 ∨ 2147483647 < frac then some .fraction
    else if n > 1 then
      if exp < 4 ∨ 16 < exp then some .exponent
      else if frac < 4 ∨ 64 < frac then some .fraction
      else if exp < (ceilLog2 (frac.toNat + 3) : Int) + 1 then some .normalization else none
    else none
  else none

theorem fixed_adder_validation (n a e f : Int) :
    adderCheck n a false e f =
      (if 0 < n ∧ n ≤ 2^53 then
        if 0 ≤ a ∧ a ≤ 2^53 then none else some .latency
       else some .count) := by
  unfold adderCheck
  simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' first | rfl | omega | split

theorem custom_adder_validation :
    adderCheck 1 0 true 1 1 = none ∧ adderCheck 1 0 true 0 1 = some .exponent ∧
    adderCheck 1 1 true 1 2147483648 = some .fraction ∧
    adderCheck 2 1 true 3 4 = some .exponent ∧ adderCheck 2 1 true 17 4 = some .exponent ∧
    adderCheck 3 1 true 8 3 = some .fraction ∧ adderCheck 3 1 true 8 65 = some .fraction ∧
    adderCheck 2 0 true 4 6 = some .normalization ∧ adderCheck 2 0 true 4 5 = none ∧
    adderCheck 2 1 true 16 64 = none ∧ adderCheck 1 1 true 2147483648 8 = some .exponent ∧
    adderCheck 1 0 true 4 0 = some .fraction := by
  simp [adderCheck, ceilLog2]

def laneCheck (used w bp ar : Int) : Option Error :=
  if w ≤ 0 then some .width
  else if 9007199254740992 - used < w then some .total
  else if bp > w then some .point
  else if ar ≠ 9 ∧ ar ≠ 2 ∧ ar ≠ 1 ∧ ar ≠ 0 then some .arithmetic
  else if ar = 2 ∧ (w ≠ 1 ∨ bp ≠ 0) then some .boolean
  else none

theorem lane_cases (used w bp ar : Int) :
    laneCheck used w bp ar =
      (if w ≤ 0 then some .width else if used + w > 2^53 then some .total
       else if bp > w then some .point
       else if ar = 0 ∨ ar = 1 ∨ ar = 2 ∨ ar = 9 then
         if ar = 2 ∧ ¬ (w = 1 ∧ bp = 0) then some .boolean else none
       else some .arithmetic) := by
  unfold laneCheck
  repeat' first | rfl | omega | split

def busCheck (n w bp ar : Int) (log nameOK : Bool) : Option Error :=
  if n ≤ 0 then some .outputs
  else if let some e := laneCheck 0 w bp ar then some e
  else if 9007199254740992 / w < n then some .total
  else if log && !nameOK then some .identifier else none

theorem bus_validation (n w bp ar : Int) (log nameOK : Bool) :
    busCheck n w bp ar log nameOK =
      (if 0 < n then (laneCheck 0 w bp ar).or
        (if n ≤ 2^53 / w then if log ∧ ¬ nameOK then some .identifier else none
         else some .total) else some .outputs) := by
  unfold busCheck
  by_cases hn : n ≤ 0
  · rw [ite_eq_left hn, ite_eq_right (by omega : ¬ 0 < n)]
  rw [ite_eq_right hn, ite_eq_left (by omega : 0 < n)]
  cases laneCheck 0 w bp ar with
  | some e => rfl
  | none =>
    cases log <;> cases nameOK <;> simp only [Option.or, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, not_true_eq_false,
      not_false_eq_true, true_and, false_and, ↓reduceIte]
    all_goals rw [show (2:Int)^53 = 9007199254740992 by decide]
    all_goals split <;> split <;> first | rfl | omega

def broadcast (n : Nat) (values : List Int) : List Int :=
  match values with
  | [x] => List.replicate n x
  | _ => values

def laneErrors (used : Int) : List (Int × Int × Int) → Option Error
  | [] => none
  | (w,b,a) :: rest => (laneCheck used w b a).orElse (fun _ => laneErrors (used + w) rest)

def arbitraryBus (ws bs ars : List Int) (log nameOK : Bool) : Option Error :=
  let points := broadcast ws.length bs
  let kinds := broadcast ws.length ars
  if points.length ≠ ws.length ∨ kinds.length ≠ ws.length then some .vectorLength
  else (laneErrors 0 (ws.zip (points.zip kinds))).or
    (if log && !nameOK then some .identifier else none)

theorem arbitrary_bus_cases :
    arbitraryBus [1,2] [0] [0] true true = none ∧
    arbitraryBus [1,2] [0,1,2] [0] false true = some .vectorLength ∧
    arbitraryBus [1,2] [0] [] false true = some .vectorLength ∧
    arbitraryBus [1,2] [0] [2] true false = some .boolean ∧
    arbitraryBus [1,2] [0,3] [2,9] false true = some .point ∧
    arbitraryBus [1,2] [0] [2,9] true false = some .identifier ∧
    arbitraryBus [9007199254740992,1] [0] [9,1] false true = some .total := by decide

/-- Each lane advances the bit cursor even if discarded. -/
def route (ar : Int) (log also : Bool) : Bool × Bool × Bool :=
  (ar ≠ 9 && ar ≠ 2, ar ≠ 9 && log, ar ≠ 9 && (!log || also))

theorem lane_routes (log also : Bool) :
    route 0 log also = (true, log, !log || also) ∧
    route 1 log also = (true, log, !log || also) ∧
    route 2 log also = (false, log, !log || also) ∧
    route 9 log also = (false,false,false) := by cases log <;> cases also <;> decide

def splitCheck (r : RawConfig) : Option Error :=
  busCheck 2 r.dataInBits (if r.debug then 0 else r.dataInBits - 1)
    (if r.debug then 0 else 1) false true

def workspaceCheck (r : RawConfig) (nameOK : Bool) : Option Error :=
  if r.debug then busCheck (r.totalTaps * 2) (r.coeffBits + r.dataInBits) 0 0 true nameOK else none

/-- Both the mask argument and validation use unsigned, point-zero fields in debug. -/
theorem debug_split_validation :
    (splitArgs { defaultRaw with debug := true }).lookup "outputArithmeticType" = some (.num 0) ∧
    splitCheck { defaultRaw with debug := true } = none ∧
    ∀ r : RawConfig, splitCheck { r with debug := true } =
      busCheck 2 r.dataInBits 0 0 false true :=
  ⟨rfl,rfl,fun _ => rfl⟩

/-- Two 16-bit fields per tap reach the exact Slice offset limit at 2^48 taps. -/
theorem workspace_width_limit :
    (2 : Int) * 281474976710656 * (defaultRaw.coeffBits + defaultRaw.dataInBits) = 2^53 ∧
    workspaceCheck { defaultRaw with debug := true, totalTaps := 281474976710656 } true = none ∧
    workspaceCheck { defaultRaw with debug := true, totalTaps := 281474976710657 } true =
      some .total :=
  by decide

theorem child_validation_cases :
    splitCheck defaultRaw = none ∧ splitCheck { defaultRaw with dataInBits := 0 } = some .width ∧
    splitCheck { defaultRaw with dataInBits := 4503599627370496 } = none ∧
    splitCheck { defaultRaw with dataInBits := 4503599627370497 } = some .total ∧
    workspaceCheck defaultRaw false = none ∧
    workspaceCheck { defaultRaw with debug := true } false = some .identifier ∧
    workspaceCheck { defaultRaw with debug := true } true = none ∧
    workspaceCheck { defaultRaw with debug := true, totalTaps := 0 } false = some .outputs ∧
    workspaceCheck { defaultRaw with debug := true, totalTaps := 281474976710657 } true =
      some .total := by decide

/-- The accepted FIR helper implements the name search and handle selection.
Here the link fields are already unwrapped from singleton cells. -/
def builtinSource (kind : String) : String :=
  if kind = "SubSystem" ∨ kind = "S-Function" then "" else "built-in/" ++ kind

def template (status ancestor reference kind : String) : String :=
  if status = "inactive" then ancestor
  else if status = "resolved" then reference
  else if status = "none" then builtinSource kind
  else if status = "implicit" then if ancestor = "" then builtinSource kind else ancestor
  else ""

def templateMatches (source ref : String) : Bool :=
  (source.toList.map (fun c => if c = '\n' then ' ' else c.toLower)) ==
    ref.toList.map Char.toLower

def reuse (parent name ref : String) (hits : List CasperLean.FirTapAsync.SearchHit)
    (source : Nat → String) (force : Bool) : CasperLean.FirTapAsync.ReuseAction :=
  CasperLean.FirTapAsync.reuseChild parent name hits (fun h => templateMatches (source h) ref) force

theorem template_cases (a r k : String) (ha : a ≠ "") :
    template "inactive" a r k = a ∧ template "resolved" a r k = r ∧
    template "none" a r k = builtinSource k ∧ template "implicit" a r k = a ∧
    template "implicit" "" r k = builtinSource k ∧ template "unresolved" a r k = "" ∧
    builtinSource "SubSystem" = "" ∧ builtinSource "S-Function" = "" ∧
    builtinSource "Inport" = "built-in/Inport" := by
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  simp [template, ha]

theorem reuse_decision (p name ref : String) (id : Nat) (source : Nat → String) (force : Bool) :
    reuse p name ref [⟨true,p,id⟩] source force =
      if templateMatches (source id) ref || force then .configure id
      else .replace id (p ++ "/" ++ name.replace "/" "//") := by
  simp [reuse, CasperLean.FirTapAsync.reuseChild, List.eraseDups]
  rfl

/-- The mixed-case Xilinx reference reuses the existing handle without forcing. -/
theorem delay_template_match :
    templateMatches "xbsIndex_r4/Delay" "xbsIndex_r4/Delay" = true ∧
    templateMatches "xbsindex_r4/delay" "xbsIndex_r4/Delay" = true ∧
    reuse "tree" "delay_dv" "xbsIndex_r4/Delay" [⟨true,"tree",7⟩]
      (fun _ => "xbsIndex_r4/Delay") false = .configure 7 :=
  ⟨rfl,rfl,rfl⟩

theorem reuse_paths :
    reuse "P" "a/b" "x" [⟨false,"P",3⟩,⟨true,"Q",4⟩] (fun _ => "x") true = .create ("P/" ++ "a/b".replace "/" "//") ∧
    reuse "P" "a/b" "x" [⟨true,"P",3⟩,⟨true,"P",3⟩] (fun _ => "X") false = .configure 3 ∧
    reuse "P" "a/b" "x" [⟨true,"P",3⟩,⟨true,"P",4⟩] (fun _ => "x") true = .multiple ∧
    reuse "P" "a/b" "x" [⟨true,"P",3⟩] (fun _ => "y") true = .configure 3 ∧
    reuse "P" "a/b" "x" [⟨true,"P",3⟩] (fun _ => "y") false = .replace 3 ("P/" ++ "a/b".replace "/" "//") ∧
    templateMatches "A\nB" "a b" = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def probe (m : Mask) (hash : Hash) (old : Cache) (xs : Args) (maskOK : Bool)
    (validation emptyError : Option Error) : Plan :=
  plan m maskOK validation emptyError (hit m hash old xs)

theorem probe_contract (m : Mask) (hash : Hash) (old : Cache) (xs : Args) (ok : Bool)
    (v e : Option Error) :
    let decision := if hit m hash old xs then Plan.retain else if ok then .draw else .reject .wrongMask
    probe m hash old xs ok v e =
      if m = .parent ∨ m = .child then e.elim decision Plan.reject
      else if ok then (v.or e).elim decision Plan.reject else .reject .wrongMask := by
  cases m <;> cases ok <;> cases v <;> cases e <;> rfl

/-- Parent metadata changes miss even if the child key and arithmetic agree. -/
theorem callback_cache (hash : Hash) (r : RawConfig) :
    probe .parent hash (saveState hash false (stateArgs .parent (parentArgs r)))
      (parentArgs r) false none none = .retain ∧
    probe .child hash (saveState hash false (stateArgs .child (childArgs r)))
      (childArgs { r with async := !r.async }) true none none = .retain ∧
    probe .parent hash (saveState hash false (stateArgs .parent (parentArgs r)))
      (parentArgs { r with async := !r.async }) true none none = .draw := by
  have parentHit := (save_then_lookup hash .parent (parentArgs r)).2.mpr (by simp)
  have childHit := (save_then_lookup hash .child (childArgs r)).2.mpr (by simp)
  have changed : stateArgs .parent (parentArgs r) ≠
      stateArgs .parent (parentArgs { r with async := !r.async }) := by
    cases h : r.async <;> simp [stateArgs, ordered, parentArgs, onOff, h]
  have miss := stale_or_collision .parent hash
    (saveState hash false (stateArgs .parent (parentArgs r)))
    (parentArgs { r with async := !r.async }) (Or.inr (Or.inr (by simpa [saveState] using changed)))
  have same : childArgs { r with async := !r.async } = childArgs r := rfl
  simp only [probe, same, parentHit, childHit, miss]
  exact ⟨rfl,rfl,rfl⟩

theorem lower_probes (hash : Hash) (old : Cache) (r : RawConfig) (fresh : Bool) :
    let a := adderArgs r.totalTaps r.addLatency fresh
    probe .adder hash old a true (adderCheck r.totalTaps r.addLatency false 0 0) none =
      (adderCheck r.totalTaps r.addLatency false 0 0).elim
        (if hit .adder hash old a then .retain else .draw) Plan.reject ∧
    probe .bus hash old (splitArgs r) true (splitCheck r) none =
      (splitCheck r).elim (if hit .bus hash old (splitArgs r) then .retain else .draw) Plan.reject := by
  cases adderCheck r.totalTaps r.addLatency false 0 0 <;> cases splitCheck r <;> exact ⟨rfl,rfl⟩

def multiplierWrites (r : RawConfig) : List (String × String × String) :=
  ["Mult","Mult1"].flatMap (fun name =>
    [(name,"use_embedded",onOff r.useEmbedded),(name,"use_behavioral_HDL",onOff r.useHDL)])

theorem multiplier_order (r : RawConfig) :
    multiplierWrites r =
      [("Mult","use_embedded",onOff r.useEmbedded), ("Mult","use_behavioral_HDL",onOff r.useHDL),
       ("Mult1","use_embedded",onOff r.useEmbedded), ("Mult1","use_behavioral_HDL",onOff r.useHDL)] := rfl

def adderControls (n a : Nat) (dv : Bool) : Bool × Bool × Bool :=
  let latency := ceilLog2 n * a
  (latency == 0, dv && latency == 0, dv && a > 0)

theorem fixed_sync (c : Config) :
    adderControls c.taps c.addDelay false = (c.treeDelay == 0,false,false) ∧
    adderControls c.taps c.addDelay true =
      (c.treeDelay == 0,c.treeDelay == 0,decide (0 < c.addDelay)) := by
  simp [adderControls, Config.treeDelay, Config.levels]

def drawDelays (c : Config) : List (String × String × String) :=
  let g := generatedGraph c
  let stage := toString g.adderLatency
  [("delay_dv","latency",toString g.validChildLatency),
   ("adder_tree1","csp_latency",stage), ("adder_tree2","csp_latency",stage),
   ("convert1","latency",toString g.convertLatency), ("convert2","latency",toString g.convertLatency),
   ("delay_convert","latency",stage)]

theorem drawn_alignment (c : Config) :
    (generatedGraph c).validChildLatency = c.dataDelay ∧
    (generatedGraph c).multiplierLatency + (generatedGraph c).validChildLatency = c.leadingLatency ∧
    drawDelays c =
      [("delay_dv","latency",toString ((ceilLog2 c.taps + 1) * c.addDelay)),
       ("adder_tree1","csp_latency",toString c.addDelay), ("adder_tree2","csp_latency",toString c.addDelay),
       ("convert1","latency",toString c.addDelay), ("convert2","latency",toString c.addDelay),
       ("delay_convert","latency",toString c.addDelay)] := by
  refine ⟨?_, c.latency_alignment.symm, rfl⟩
  simp [generatedGraph, Config.dataDelay, Config.treeDelay, Nat.add_mul]

def laneSettings (c : Config) (p : Nat) (imag : Bool) : Nat × Int × Int × String × String :=
  let w := c.coeffWidth + c.dataWidth
  let offset := (2 * p + if imag then 1 else 0) * w
  (w, -(offset : Int), if c.raw.debug then 0 else (w : Int) - 2,
    if c.raw.debug then "Unsigned" else "Signed  (2's comp)",
    if c.raw.debug then "0" else "double(data_out_bits)-1")

theorem lane_settings (c : Config) (p : Nat) (imag : Bool) :
    laneSettings c p imag =
      (c.productWidth, -(((2*p + if imag then 1 else 0) * c.productWidth : Nat) : Int),
       if c.raw.debug then 0 else (c.productWidth : Int) - 2,
       if c.raw.debug then "Unsigned" else "Signed  (2's comp)",
       if c.raw.debug then "0" else "double(data_out_bits)-1") := by
  unfold laneSettings Config.productWidth
  rw [Nat.add_comm c.coeffWidth]

def floatControls (floating custom : Bool) : Bool × Bool × Bool :=
  (floating, floating && custom, floating && custom)

theorem float_callback (custom : Bool) :
    floatControls false custom = (false,false,false) ∧
    floatControls true custom = (true,custom,custom) := by cases custom <;> decide

def munge (library : Bool) (setting : String) : Bool × Bool × Bool :=
  (!library, !library && setting == "dumbdown", !library && setting == "unmask")

theorem munge_cases (s : String) (h : s ≠ "dumbdown") (h' : s ≠ "unmask") :
    munge true s = (false,false,false) ∧ munge false s = (true,false,false) ∧
    munge false "dumbdown" = (true,true,false) ∧ munge false "unmask" = (true,false,true) := by
  refine ⟨rfl,?_,rfl,rfl⟩
  simp [munge, h, h']


/-- Optional leading cell in save_state, independent of the parameter log.
The three draws and the parent all use the ordinary (none) form. The two
equality flags describe the previous struct and retained parameter classes. -/
def saveAction (hash : Hash) (old : Cache) (lib even : Bool) (separate : Option Key)
    (params : Key) (equalStruct sameClasses : Bool) : Option Cache :=
  let key := separate.getD params
  if !even then none
  else if separate.isSome && old.persistent && equalStruct && sameState hash old key && sameClasses
    then none
  else some { saveState hash lib key with parameters := some params }

theorem ordinary_save (hash : Hash) (old : Cache) (lib : Bool) (params : Key) (eq cls : Bool) :
    saveAction hash old lib false none params eq cls = none ∧
    saveAction hash old lib true none params eq cls = some (saveState hash lib params) := by
  cases lib <;> exact ⟨rfl,rfl⟩

theorem separate_save (hash : Hash) (old : Cache) (lib : Bool) (key params : Key) (eq cls : Bool) :
    saveAction hash old lib false (some key) params eq cls = none ∧
    saveAction hash old lib true (some key) params eq cls =
      (if old.persistent ∧ eq ∧ sameState hash old key ∧ cls then none
       else some { saveState hash lib key with parameters := some params }) := by
  simp [saveAction, and_assoc]

def adderImplementation (imp first : String) : String × String × String :=
  (if imp = "on" then "on" else first,
   if imp = "Behavioral" then "on" else "off",
   if imp = "Behavioral" then "Fabric" else imp)

theorem adder_implementation (first : String) :
    adderImplementation "on" first = ("on","off","on") ∧
    adderImplementation "Behavioral" first = (first,"on","Fabric") ∧
    adderImplementation "Fabric" first = (first,"off","Fabric") ∧
    adderImplementation "DSP48" first = (first,"off","DSP48") := ⟨rfl,rfl,rfl,rfl⟩

def captureSink (builtInOK fallbackOK : Bool) : Option String :=
  if builtInOK then some "built-in/To Workspace"
  else if fallbackOK then some "simulink/Sinks/To Workspace" else none

theorem workspace_sink (ok : Bool) :
    captureSink true ok = some "built-in/To Workspace" ∧
    captureSink false true = some "simulink/Sinks/To Workspace" ∧
    captureSink false false = none := ⟨rfl,rfl,rfl⟩

/-- Mask display code is blank throughout. Only the bus displays have
transparent icons. The fresh flow-control callbacks are commented out. -/
def display (m : Mask) : String × Bool := ("", m == .bus)

def busEdits (saved : Bool) : List (String × String) :=
  ["mode","outputWidth","outputToWorkspace"].map (fun k =>
    (k,if saved then "bus_expand_callback();" else "%bus_expand_callback();"))

theorem mask_disclosures :
    display .parent = ("",false) ∧ display .child = ("",false) ∧
    display .adder = ("",false) ∧ display .bus = ("",true) ∧
    busEdits true = [("mode","bus_expand_callback();"),("outputWidth","bus_expand_callback();"),
      ("outputToWorkspace","bus_expand_callback();")] ∧
    busEdits false = [("mode","%bus_expand_callback();"),("outputWidth","%bus_expand_callback();"),
      ("outputToWorkspace","%bus_expand_callback();")] := by decide

end Casper.Blocks.LastTapAsync.Frontend

namespace Casper.Blocks.LastTapAsync
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  join (join (single (packed (c.dataWidth + c.dataWidth))) (single (packed c.coeffWidth)))
    (join (single flagTy) (single (packed ((c.productWidth + c.productWidth) * (c.taps - 1)))))

def outputs (c : Config) : Ports :=
  join (single (packed (c.outputWidth + c.outputWidth))) (single flagTy)

/-- The prior tap pairs are MSB first, with real above imaginary. -/
def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input c :=
  let d := splitComplex (width := c.dataWidth) ((x t).data (.inl (.inl ())))
  let tail := (x t).data (.inr (.inr ()))
  let w := c.productWidth + c.productWidth
  ⟨d.1, d.2, (x t).data (.inl (.inr ())),
    fun i => splitComplex (tail.extractLsb' ((c.taps - 2 - i.val) * w) w),
    (x t).sync, ((x t).data (.inr (.inl ()))).getLsbD 0⟩

def decode (c : Config) (y : Output) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => outputBus c y) (fun _ => BitVec.ofBool y.valid), y.sync⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (runCircuit c (encode c x) t)⟩

theorem spec (c : Config) :
    Spec (block c) (fun x t => decode c (specification c (encode c x) t)) :=
  fun x => funext fun t => congrArg (decode c) (stream_contract c (encode c x) t)

theorem sync (c : Config) : SyncContract (block c) c.leadingLatency :=
  ⟨rfl, rfl, fun x => funext fun t => syncOut_contract c (encode c x) t⟩

end Simulink
end Casper.Blocks.LastTapAsync
