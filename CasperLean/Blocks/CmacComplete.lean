import CasperLean.Core.Ports
import CasperLean.Blocks.CmacModel
import CasperLean.Blocks.CmacHistory
import CasperLean.Blocks.CmacSource
import CasperLean.Blocks.CmacNumerics

namespace Casper.Cmac

/-- MSB-first real/imaginary decomposition of the physical packed port. -/
def splitWord (w : Nat) (x : BitVec (w + w)) : BitVec w × BitVec w :=
  (BitVec.ofNat w (x.toNat / 2 ^ w), BitVec.ofNat w x.toNat)

/-- All five public input ports. There is no enable or ready port. -/
structure Input (c : Config) where
  a : BitVec (c.aWidth + c.aWidth)
  b : BitVec (c.bWidth + c.bWidth)
  accIn : BitVec (accumulatorWidth c + accumulatorWidth c)
  sync : Bool
  validIn : Bool
  deriving DecidableEq, Repr

structure Output (c : Config) where
  accOut : BitVec (outputWidth c + outputWidth c)
  validOut : Bool
  deriving DecidableEq, Repr

/-- Arbitrary unresolved data-register contents are explicit. Counter start is
the saved zero; sync delay/comparator cold false are declared model conventions. -/
structure Startup (c : Config) where
  productFill : Nat → Int × Int
  accumulatorReal : Int
  accumulatorImag : Int
  mux0 : Output c
  mux1 : Output c

def inputProduct (c : Config) (input : Input c) : Int × Int :=
  decodeComplex (productWords c (splitWord c.aWidth input.a) (splitWord c.bWidth input.b))

def products (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → Int × Int :=
  pipeline (productLatency c) initial.productFill (fun t => inputProduct c (input t))

def effectiveSync (c : Config) (input : Nat → Input c) : Nat → Bool :=
  History.delayBool (productLatency c - 1) (fun t => (input t).sync)

def resetStream (c : Config) (input : Nat → Input c) : Nat → Bool :=
  History.boundary c.accLen (effectiveSync c input)

def localOutput (c : Config) (re im : BitVec (accumulatorWidth c)) : Output c :=
  ⟨packedLocal c (re, im), true⟩

def forwardOutput (c : Config) (input : Input c) : Output c :=
  ⟨packedChain c (splitWord (accumulatorWidth c) input.accIn), input.validIn⟩

/-- Primitive composition consumes the generated counter, accumulator width,
multiplier/addition stages and sync delay. The multiplier and addition pipelines
are distinct stages; their unresolved initial data are an arbitrary total fill
stream. Fixed one-clock accumulator/comparator and two-clock mux semantics are
the declared primitives checked against Source and generated_parameters. -/
def runPlanned (plan : Plan) {α : Type}
    (emitLocal : BitVec plan.signedWidth → BitVec plan.signedWidth → α)
    (initialRe initialIm : Int) (initialMux0 initialMux1 : α)
    (productFill sourceProducts : Nat → Int × Int)
    (sync : Nat → Bool) (forwarded : Nat → α) :
    Nat → History.CircuitState plan.signedWidth α :=
  History.runCircuit plan.signedWidth emitLocal initialRe initialIm initialMux0 initialMux1
    (History.boundary plan.countPeriod (History.delayBool plan.syncDelay sync))
    (fun t => pipeline plan.addDelay productFill
      (pipeline plan.multDelay (fun k => productFill (k + plan.addDelay)) sourceProducts) t)
    forwarded

/-- Actual executable entry point instantiates the generated plan. It uses the
source's old-state mux phase, two finite accumulator words and two public mux
registers. Primitive product/sync delay semantics are clock-indexed. -/
def run (c : Config) (initial : Startup c) (input : Nat → Input c) :
    Nat → History.CircuitState (accumulatorWidth c) (Output c) :=
  runPlanned (generate c) (localOutput c)
    initial.accumulatorReal initial.accumulatorImag initial.mux0 initial.mux1
    initial.productFill (fun t => inputProduct c (input t))
    (fun t => (input t).sync) (fun t => forwardOutput c (input t))

/-- Child composition reduces the separate generated stages to the sum of their
latencies without losing startup contents or changing any clock's product. -/
theorem run_refines_components (c : Config) (initial : Startup c) (input : Nat → Input c) :
    run c initial input =
      History.runCircuit (accumulatorWidth c) (localOutput c)
        initial.accumulatorReal initial.accumulatorImag initial.mux0 initial.mux1
        (resetStream c input) (products c initial input) (fun t => forwardOutput c (input t)) := by
  unfold run runPlanned
  simp only [generate, pipeline_compose]
  rfl

def execute (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Output c :=
  (run c initial input t).mux.stage1

/-- Independent input-only control schedule and mathematical visibility stream.
Neither definition calls run, execute, the circuit transition, or multiplyNetwork. -/
def specifiedReset (c : Config) (input : Nat → Input c) : Nat → Bool :=
  History.boundarySpec c.accLen (fun t =>
    if t < productLatency c - 1 then false else (input (t - (productLatency c - 1))).sync)

def specifiedInputProduct (c : Config) (input : Input c) : Int × Int :=
  let p := visibility (decodeComplex (splitWord c.aWidth input.a))
    (decodeComplex (splitWord c.bWidth input.b))
  ((BitVec.ofInt (accumulatorWidth c) p.1).toInt,
   (BitVec.ofInt (accumulatorWidth c) p.2).toInt)

def specifiedProducts (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Int × Int :=
  if t < productLatency c then initial.productFill t
  else specifiedInputProduct c (input (t - productLatency c))

def specifiedSums (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Int × Int :=
  (History.historySpec initial.accumulatorReal (specifiedReset c input)
      (fun k => (specifiedProducts c initial input k).1) t,
   History.historySpec initial.accumulatorImag (specifiedReset c input)
      (fun k => (specifiedProducts c initial input k).2) t)

/-- Mathematical public observation: signed modular sum at the last sync-derived
boundary, independently aligned integer codes, or the current chain payload.
This contract accounts for every output clock, not only complete local frames. -/
def specification (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Output c :=
  if specifiedReset c input t then
    ⟨pack
      (BitVec.ofInt (outputWidth c)
        ((BitVec.ofInt (accumulatorWidth c) (specifiedSums c initial input t).1).toInt *
          (2 : Int) ^ localShift c))
      (BitVec.ofInt (outputWidth c)
        ((BitVec.ofInt (accumulatorWidth c) (specifiedSums c initial input t).2).toInt *
          (2 : Int) ^ localShift c)), true⟩
  else
    ⟨pack
      (BitVec.ofInt (outputWidth c)
        ((splitWord (accumulatorWidth c) (input t).accIn).1.toInt * (2 : Int) ^ chainShift c))
      (BitVec.ofInt (outputWidth c)
        ((splitWord (accumulatorWidth c) (input t).accIn).2.toInt * (2 : Int) ^ chainShift c)),
      (input t).validIn⟩

theorem reset_refines_specification (c : Config) (input : Nat → Input c) :
    resetStream c input = specifiedReset c input := by
  funext t
  exact History.boundary_spec _ _ _

theorem product_refines_specification (c : Config) (initial : Startup c) (input : Nat → Input c) :
    products c initial input = specifiedProducts c initial input := by
  funext t
  simp [products, pipeline, specifiedProducts, specifiedInputProduct, inputProduct,
    product_word_contract, decodeComplex]

theorem state_contract (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    (run c initial input t).realAcc = BitVec.ofInt (accumulatorWidth c) (specifiedSums c initial input t).1 ∧
    (run c initial input t).imagAcc = BitVec.ofInt (accumulatorWidth c) (specifiedSums c initial input t).2 := by
  have h := History.circuit_accumulators (accumulatorWidth c) (localOutput c)
    initial.accumulatorReal initial.accumulatorImag initial.mux0 initial.mux1
    (resetStream c input) (products c initial input) (fun k => forwardOutput c (input k)) t
  simpa [run_refines_components, History.accumulator_contract, specifiedSums, reset_refines_specification,
    product_refines_specification] using h

theorem public_output_contract (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    execute c initial input (t + 2) = specification c initial input t := by
  have h := History.circuit_output (accumulatorWidth c) (localOutput c)
    initial.accumulatorReal initial.accumulatorImag initial.mux0 initial.mux1
    (resetStream c input) (products c initial input) (fun k => forwardOutput c (input k)) t
  simpa [execute, run_refines_components, specification, localOutput, forwardOutput, packedLocal, packedChain,
    alignLocal, alignChain, alignCode, specifiedSums, reset_refines_specification,
    product_refines_specification] using h

theorem startup_contract (c : Config) (initial : Startup c) (input : Nat → Input c) :
    execute c initial input 0 = initial.mux1 ∧ execute c initial input 1 = initial.mux0 := by
  simp [execute, run_refines_components, History.runCircuit, History.circuitStep, History.muxStep]

/-- Extending a finite public input history cannot change the state already
reached. No future data, sync, validity or chain payload can affect this prefix. -/
theorem run_prefix (c : Config) (initial : Startup c) (a b : Nat → Input c) (t : Nat)
    (same : ∀ k, k < t → a k = b k) : run c initial a t = run c initial b t := by
  simp only [run_refines_components]
  apply History.circuit_prefix
  · intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      change decide (History.counter c.accLen (effectiveSync c a) k = 0) =
        decide (History.counter c.accLen (effectiveSync c b) k = 0)
      apply congrArg (fun n : Nat => decide (n = 0))
      apply History.counter_prefix
      intro j hj
      dsimp [effectiveSync, History.delayBool]
      split
      · rfl
      · exact congrArg (fun x : Input c => x.sync) (same _ (by omega))
  · intro k hk
    apply pipeline_prefix
    intro j hj
    rw [same j (by omega)]
  · intro k hk
    rw [same k hk]

theorem execute_prefix (c : Config) (initial : Startup c) (a b : Nat → Input c) (t : Nat)
    (same : ∀ k, k < t → a k = b k) : execute c initial a t = execute c initial b t := by
  exact congrArg (fun state => state.mux.stage1) (run_prefix c initial a b t same)

structure FamilyContract (c : Config) (initial : Startup c) (input : Nat → Input c) : Prop where
  startup : execute c initial input 0 = initial.mux1 ∧ execute c initial input 1 = initial.mux0
  all_outputs : ∀ t, execute c initial input (t + 2) = specification c initial input t
  all_states : ∀ t,
    (run c initial input t).realAcc = BitVec.ofInt (accumulatorWidth c) (specifiedSums c initial input t).1 ∧
    (run c initial input t).imagAcc = BitVec.ofInt (accumulatorWidth c) (specifiedSums c initial input t).2
  control : ∀ t, resetStream c input t = specifiedReset c input t
  products : ∀ t, products c initial input t = specifiedProducts c initial input t

/-- Full represented-model contract for every configuration and arbitrary
unbounded histories. Legal marks source-admissible resolved configurations;
the theorem itself additionally describes the totalized degenerate model. -/
theorem family_contract (c : Config) (initial : Startup c) (input : Nat → Input c) :
    FamilyContract c initial input := by
  exact ⟨startup_contract c initial input, public_output_contract c initial input,
    state_contract c initial input, fun t => congrFun (reset_refines_specification c input) t,
    fun t => congrFun (product_refines_specification c initial input) t⟩

theorem local_boundary_valid (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat)
    (h : resetStream c input t = true) : (execute c initial input (t + 2)).validOut = true := by
  rw [public_output_contract]
  have hs : specifiedReset c input t = true := by simpa [reset_refines_specification] using h
  simp [specification, hs]

theorem chain_slot_contract (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat)
    (h : resetStream c input t = false) :
    execute c initial input (t + 2) = forwardOutput c (input t) := by
  rw [public_output_contract]
  have hs : specifiedReset c input t = false := by simpa [reset_refines_specification] using h
  simp [specification, hs, forwardOutput, packedChain, alignChain, alignCode]

theorem input_product_delivery (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    products c initial input (t + productLatency c) =
      specifiedInputProduct c (input t) := by
  rw [products, pipeline_delivery]
  simp [inputProduct, specifiedInputProduct, product_word_contract, decodeComplex]

theorem sync_to_local_delivery (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat)
    (h : (input t).sync = true) :
    (execute c initial input (t + (productLatency c - 1) + 2 + 2)).validOut = true := by
  apply local_boundary_valid
  exact History.delayed_sync_boundary _ _ _ _ h

/-- Upstream validity is a chain sideband only; it cannot change products,
control, or accumulator state. This complements Source's graph reachability proof. -/
theorem valid_does_not_gate_state (c : Config) (initial : Startup c) (input : Nat → Input c)
    (valid : Nat → Bool) (t : Nat) :
    let altered := fun k => {input k with validIn := valid k}
    (run c initial altered t).realAcc = (run c initial input t).realAcc ∧
    (run c initial altered t).imagAcc = (run c initial input t).imagAcc := by
  dsimp
  have h1 := History.circuit_accumulators (accumulatorWidth c) (localOutput c)
    initial.accumulatorReal initial.accumulatorImag initial.mux0 initial.mux1
    (resetStream c input) (products c initial input)
    (fun k => forwardOutput c {input k with validIn := valid k}) t
  have h2 := History.circuit_accumulators (accumulatorWidth c) (localOutput c)
    initial.accumulatorReal initial.accumulatorImag initial.mux0 initial.mux1
    (resetStream c input) (products c initial input) (fun k => forwardOutput c (input k)) t
  simpa only [run_refines_components] using ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

theorem no_sync_periodic_delivery (c : Config) (initial : Startup c) (input : Nat → Input c)
    (hn : 0 < c.accLen) (quiet : ∀ t, (input t).sync = false) (frame : Nat) :
    execute c initial input (1 + c.accLen * (frame + 1) + 2) =
      localOutput c
        (BitVec.ofInt (accumulatorWidth c)
          (History.intervalSum (fun j => (products c initial input j).1) (1 + c.accLen * frame) c.accLen))
        (BitVec.ofInt (accumulatorWidth c)
          (History.intervalSum (fun j => (products c initial input j).2) (1 + c.accLen * frame) c.accLen)) := by
  have hs : effectiveSync c input = fun _ => false := by
    funext t
    simp [effectiveSync, History.delayBool, quiet]
  simpa [execute, run_refines_components, resetStream, hs] using
    History.circuit_periodic_output (accumulatorWidth c) c.accLen hn (localOutput c)
      initial.accumulatorReal initial.accumulatorImag initial.mux0 initial.mux1
      (products c initial input) (fun t => forwardOutput c (input t)) frame

theorem unbounded_local_progress (c : Config) (initial : Startup c) (input : Nat → Input c)
    (hn : 0 < c.accLen) (quiet : ∀ t, (input t).sync = false) (deadline : Nat) :
    ∃ frame, deadline ≤ 1 + c.accLen * (frame + 1) + 2 ∧
      (execute c initial input (1 + c.accLen * (frame + 1) + 2)).validOut = true := by
  obtain ⟨f, hf⟩ := History.periodic_progress_clock c.accLen hn deadline
  exact ⟨f, hf, by rw [no_sync_periodic_delivery c initial input hn quiet]; rfl⟩

def zeroInput (c : Config) : Input c := ⟨0, 0, 0, false, false⟩
def zeroStartup (c : Config) : Startup c := ⟨fun _ => (0, 0), 0, 0, ⟨0, false⟩, ⟨0, false⟩⟩

theorem productive_witness (n a b m d : Nat) (i : MultiplierImplementation)
    (hn : 0 < n) (hl : 0 < m + d) (deadline : Nat) :
    Legal (witnessConfig n a b m d i) ∧
    ∃ frame, deadline ≤ 1 + n * (frame + 1) + 2 ∧
      (execute (witnessConfig n a b m d i) (zeroStartup _) (fun _ => zeroInput _)
        (1 + n * (frame + 1) + 2)).validOut = true := by
  refine ⟨legal_witness n a b m d i hn hl, ?_⟩
  exact unbounded_local_progress (witnessConfig n a b m d i) (zeroStartup _)
    (fun _ => zeroInput _) hn (fun _ => rfl) deadline

/-- Independent original-input visibility, before product or accumulator
encoding. Every source word is decoded as signed upper-real/lower-imaginary. -/
def inputVisibility (c : Config) (input : Input c) : Int × Int :=
  visibility (decodeComplex (splitWord c.aWidth input.a))
    (decodeComplex (splitWord c.bWidth input.b))

/-- Exact ordered visibility sum of original public input clocks. -/
def inputWindow (c : Config) (input : Nat → Input c) (first length : Nat) : Int × Int :=
  (History.intervalSum (fun t => (inputVisibility c (input t)).1) first length,
   History.intervalSum (fun t => (inputVisibility c (input t)).2) first length)

def decodeOutput (c : Config) (output : Output c) : Int × Int :=
  decodeComplex (splitWord (outputWidth c) output.accOut)

theorem local_output_decode (c : Config) (re im : BitVec (accumulatorWidth c)) :
    decodeOutput c (localOutput c re im) =
      (re.toInt * (2 : Int) ^ localShift c, im.toInt * (2 : Int) ^ localShift c) := by
  exact Numerics.local_packed_decode c (re, im)

theorem input_product_no_loss (c : Config) (h : Legal c) (input : Input c) :
    inputProduct c input = inputVisibility c input := by
  exact Numerics.product_conversion_no_loss c h _ _

/-- Pipeline fill and the explicit multiplier Convert are both discharged;
each delayed product is attributed to its actual original input clock. -/
theorem products_original_interval (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (first length : Nat) (component : Int × Int → Int)
    (filled : productLatency c ≤ first) :
    History.intervalSum (fun t => component (products c initial input t)) first length =
      History.intervalSum (fun t => component (inputVisibility c (input t)))
        (first - productLatency c) length := by
  unfold products
  rw [Numerics.interval_pipeline_postfill (project := component) (latency := productLatency c)
    (fill := initial.productFill) (values := fun t => inputProduct c (input t))
    (start := first) (n := length) filled]
  apply History.intervalSum_congr
  intro j _
  rw [input_product_no_loss c h]

theorem effective_sync_at_input (c : Config) (input : Nat → Input c) (start : Nat)
    (pulse : (input start).sync = true) :
    effectiveSync c input (start + (productLatency c - 1)) = true := by
  simpa only [effectiveSync, History.delayBool_exact] using pulse

theorem effective_sync_quiet_after_input (c : Config) (input : Nat → Input c) (start : Nat)
    (quiet : ∀ k, (input (start + 1 + k)).sync = false) (k : Nat) :
    effectiveSync c input (start + (productLatency c - 1) + 1 + k) = false := by
  have hn : ¬start + (productLatency c - 1) + 1 + k < productLatency c - 1 := by omega
  have ht : start + (productLatency c - 1) + 1 + k - (productLatency c - 1) = start + 1 + k := by
    omega
  simp only [effectiveSync, History.delayBool, hn, ite_false, ht]
  exact quiet k

/-- The first full integration after a public sync uses samples strictly after
that sync: start+1,...,start+N. Every later frame contains exactly the next N
samples in order. Arbitrary preceding history, initial pipeline/accumulator/mux
contents and upstream validity disappear from the completed local result. -/
theorem after_sync_input_window (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (start : Nat)
    (pulse : (input start).sync = true)
    (quiet : ∀ k, (input (start + 1 + k)).sync = false) (frame : Nat) :
    execute c initial input (start + productLatency c + c.accLen * (frame + 1) + 3) =
      localOutput c
        (BitVec.ofInt (accumulatorWidth c) (inputWindow c input (start + 1 + c.accLen * frame) c.accLen).1)
        (BitVec.ofInt (accumulatorWidth c) (inputWindow c input (start + 1 + c.accLen * frame) c.accLen).2) := by
  have hl : 0 < productLatency c := h.2.2.2.2.2
  have result := History.circuit_after_sync_output (accumulatorWidth c) c.accLen h.1
    (localOutput c) initial.accumulatorReal initial.accumulatorImag initial.mux0 initial.mux1
    (products c initial input) (fun t => forwardOutput c (input t))
    (effectiveSync c input) (start + (productLatency c - 1))
    (effective_sync_at_input c input start pulse)
    (effective_sync_quiet_after_input c input start quiet) frame
  have filled : productLatency c ≤ start + (productLatency c - 1) + 2 + c.accLen * frame := by omega
  have re := products_original_interval c h initial input
    (start + (productLatency c - 1) + 2 + c.accLen * frame) c.accLen Prod.fst filled
  have im := products_original_interval c h initial input
    (start + (productLatency c - 1) + 2 + c.accLen * frame) c.accLen Prod.snd filled
  have first : start + (productLatency c - 1) + 2 + c.accLen * frame - productLatency c =
      start + 1 + c.accLen * frame := by omega
  have clock : start + (productLatency c - 1) + 2 + c.accLen * (frame + 1) + 2 =
      start + productLatency c + c.accLen * (frame + 1) + 3 := by omega
  rw [re, im, first, clock] at result
  simpa only [execute, run_refines_components, resetStream, inputWindow] using result

theorem input_window_encoding_exact (c : Config) (h : Legal c) (input : Nat → Input c)
    (first length : Nat) (lengthBound : length ≤ c.accLen) :
    (BitVec.ofInt (accumulatorWidth c) (inputWindow c input first length).1).toInt =
        (inputWindow c input first length).1 ∧
    (BitVec.ofInt (accumulatorWidth c) (inputWindow c input first length).2).toInt =
        (inputWindow c input first length).2 := by
  simpa only [inputWindow, inputVisibility] using
    Numerics.input_window_no_loss c h (fun t => splitWord c.aWidth (input t).a)
      (fun t => splitWord c.bWidth (input t).b) first length lengthBound

/-- Both decoded public output fields equal the exact original-input sum,
scaled into the actual common output binary point. Product conversion,
accumulation, packing and mux alignment lose no information in these windows. -/
theorem after_sync_decoded_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (start : Nat)
    (pulse : (input start).sync = true)
    (quiet : ∀ k, (input (start + 1 + k)).sync = false) (frame : Nat) :
    (execute c initial input (start + productLatency c + c.accLen * (frame + 1) + 3)).validOut = true ∧
    decodeOutput c (execute c initial input (start + productLatency c + c.accLen * (frame + 1) + 3)) =
      ((inputWindow c input (start + 1 + c.accLen * frame) c.accLen).1 * (2 : Int) ^ localShift c,
       (inputWindow c input (start + 1 + c.accLen * frame) c.accLen).2 * (2 : Int) ^ localShift c) ∧
    productPoint c + (localShift c : Int) = outputPoint c := by
  rw [after_sync_input_window c h initial input start pulse quiet frame]
  refine ⟨rfl, ?_, (binary_point_alignment c).1⟩
  have capacity := input_window_encoding_exact c h input (start + 1 + c.accLen * frame) c.accLen
    (Nat.le_refl _)
  rw [local_output_decode]
  simp only [capacity.1, capacity.2]

/-- Arbitrary resynchronization may shorten an integration. Once its most
recent reset is after product-pipeline fill, a selected local result consists
of precisely the corresponding original input interval, independently of all
earlier data and initialization. -/
theorem arbitrary_sync_input_window (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t first : Nat)
    (selected : resetStream c input t = true)
    (latest : History.lastReset (resetStream c input) t = some first)
    (filled : productLatency c ≤ first) :
    execute c initial input (t + 2) = localOutput c
      (BitVec.ofInt (accumulatorWidth c)
        (inputWindow c input (first - productLatency c) (t - first)).1)
      (BitVec.ofInt (accumulatorWidth c)
        (inputWindow c input (first - productLatency c) (t - first)).2) := by
  have result := History.circuit_output (accumulatorWidth c) (localOutput c)
    initial.accumulatorReal initial.accumulatorImag initial.mux0 initial.mux1
    (resetStream c input) (products c initial input) (fun k => forwardOutput c (input k)) t
  rw [selected] at result
  simp only [ite_true, History.historySpec, latest] at result
  rw [products_original_interval c h initial input first (t - first) Prod.fst filled,
    products_original_interval c h initial input first (t - first) Prod.snd filled] at result
  simpa only [execute, run_refines_components, inputWindow] using result

/-- Every arbitrary-sync, post-fill local window fits without wrap. The length
bound is proved from the counter and latest-reset history, rather than supplied
as a scheduling or numerical assumption. -/
theorem arbitrary_sync_decoded_contract (c : Config) (h : Legal c) (initial : Startup c)
    (input : Nat → Input c) (t first : Nat)
    (selected : resetStream c input t = true)
    (latest : History.lastReset (resetStream c input) t = some first)
    (filled : productLatency c ≤ first) :
    0 < t - first ∧ t - first ≤ c.accLen ∧
    (execute c initial input (t + 2)).validOut = true ∧
    decodeOutput c (execute c initial input (t + 2)) =
      ((inputWindow c input (first - productLatency c) (t - first)).1 * (2 : Int) ^ localShift c,
       (inputWindow c input (first - productLatency c) (t - first)).2 * (2 : Int) ^ localShift c) := by
  have lengthBound : t - first ≤ c.accLen :=
    History.active_window_bound c.accLen h.1 (effectiveSync c input) t first latest
  have recent := History.lastReset_lt (resetStream c input) t first latest
  have capacity := input_window_encoding_exact c h input (first - productLatency c)
    (t - first) lengthBound
  rw [arbitrary_sync_input_window c h initial input t first selected latest filled]
  refine ⟨by omega, lengthBound, rfl, ?_⟩
  rw [local_output_decode]
  simp only [capacity.1, capacity.2]

/-- Frame/slot identities remain distinct even when all payload values agree. -/
def frameInputClock (c : Config) (start frame : Nat) (slot : Fin c.accLen) : Nat :=
  start + 1 + c.accLen * frame + slot.val

theorem frame_input_identity (c : Config) (hn : 0 < c.accLen) (start f g : Nat)
    (i j : Fin c.accLen) :
    frameInputClock c start f i = frameInputClock c start g j ↔ f = g ∧ i = j := by
  constructor
  · intro equal
    have sums : c.accLen * f + i.val = c.accLen * g + j.val := by
      simp only [frameInputClock] at equal
      omega
    have mods := congrArg (fun x => x % c.accLen) sums
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod,
      Nat.zero_add, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at mods
    have index : i = j := Fin.ext mods
    have productsEqual : c.accLen * f = c.accLen * g := by omega
    exact ⟨Nat.eq_of_mul_eq_mul_left hn productsEqual, index⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem frame_input_order (c : Config) (start frame : Nat) (i j : Fin c.accLen) :
    frameInputClock c start frame i < frameInputClock c start frame j ↔ i.val < j.val := by
  simp [frameInputClock]

theorem frame_input_total (c : Config) (hn : 0 < c.accLen) (start t : Nat)
    (afterSync : start < t) :
    ∃ frame, ∃ slot : Fin c.accLen, frameInputClock c start frame slot = t := by
  refine ⟨(t - (start + 1)) / c.accLen,
    ⟨(t - (start + 1)) % c.accLen, Nat.mod_lt _ hn⟩, ?_⟩
  simp only [frameInputClock]
  have decomp := Nat.div_add_mod (t - (start + 1)) c.accLen
  omega

theorem frame_output_order (c : Config) (hn : 0 < c.accLen) (start f g : Nat) :
    start + productLatency c + c.accLen * (f + 1) + 3 <
      start + productLatency c + c.accLen * (g + 1) + 3 ↔ f < g := by
  have mul : c.accLen * (f + 1) < c.accLen * (g + 1) ↔ f + 1 < g + 1 :=
    Nat.mul_lt_mul_left hn
  omega

/-- No input-side fairness restriction is needed for a local valid pulse:
arbitrary repeated sync can shorten windows but cannot suppress their delivery. -/
theorem all_sync_local_progress (c : Config) (initial : Startup c) (input : Nat → Input c)
    (hn : 0 < c.accLen) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧
      (execute c initial input (t + 2)).validOut = true := by
  obtain ⟨t, future, bound, result⟩ := History.circuit_all_sync_progress (accumulatorWidth c)
    c.accLen hn (localOutput c) initial.accumulatorReal initial.accumulatorImag
    initial.mux0 initial.mux1 (effectiveSync c input) (products c initial input)
    (fun t => forwardOutput c (input t)) deadline
  refine ⟨t, future, bound, ?_⟩
  have observation := congrArg Output.validOut result
  simpa only [execute, run_refines_components, resetStream, localOutput] using observation

/-- Translate explicit multiplier/add-stage startup registers to the independent
total product-fill stream. Accumulator and public mux startup remain unchanged. -/
def stagedStartup (c : Config) (initial : Startup c)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int) : Startup c :=
  {initial with productFill := stagedProductFill c initialFour initialAdd}

/-- Expanded child interpreter places addition/subtraction between the actual
M-clock four-product pipelines and D-clock result pipelines, then applies the
explicit zero-latency W-bit conversion before the two accumulators. -/
def runStaged (c : Config) (initial : Startup c)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int) (input : Nat → Input c) :
    Nat → History.CircuitState (accumulatorWidth c) (Output c) :=
  History.runCircuit (accumulatorWidth c) (localOutput c)
    initial.accumulatorReal initial.accumulatorImag initial.mux0 initial.mux1
    (resetStream c input)
    (stagedProducts c initialFour initialAdd
      (fun t => splitWord c.aWidth (input t).a) (fun t => splitWord c.bWidth (input t).b))
    (fun t => forwardOutput c (input t))

/-- Internal child obligations are discharged for every clock and every initial
register value; the initialization translation uses no input/output assumption. -/
theorem staged_execution_refines_run (c : Config) (initial : Startup c)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int) (input : Nat → Input c) :
    runStaged c initial initialFour initialAdd input =
      run c (stagedStartup c initial initialFour initialAdd) input := by
  have hp : stagedProducts c initialFour initialAdd
      (fun t => splitWord c.aWidth (input t).a) (fun t => splitWord c.bWidth (input t).b) =
      products c (stagedStartup c initial initialFour initialAdd) input := by
    funext t
    exact stagedProducts_refines_pipeline c initialFour initialAdd _ _ t
  rw [run_refines_components]
  unfold runStaged
  rw [hp]
  rfl

theorem staged_public_contract (c : Config) (initial : Startup c)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int) (input : Nat → Input c) (t : Nat) :
    (runStaged c initial initialFour initialAdd input (t + 2)).mux.stage1 =
      specification c (stagedStartup c initial initialFour initialAdd) input t := by
  rw [staged_execution_refines_run]
  exact public_output_contract c _ input t

end Casper.Cmac

namespace Casper.Cmac
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  join (join (single (packed (c.aWidth + c.aWidth)))
             (single (packed (c.bWidth + c.bWidth))))
       (join (single (packed (accumulatorWidth c + accumulatorWidth c))) (single flagTy))

/-- Validity is a separate output. The sync input controls accumulation. -/
def outputs (c : Config) : Ports :=
  noSync (join (single (packed (outputWidth c + outputWidth c))) (single flagTy))

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input c :=
  ⟨(x t).data (.inl (.inl ())), (x t).data (.inl (.inr ())),
   (x t).data (.inr (.inl ())), (x t).sync, ((x t).data (.inr (.inr ()))).getLsbD 0⟩

def decode (c : Config) (y : Output c) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => y.accOut) (fun _ => BitVec.ofBool y.validOut), false⟩

def block (c : Config) (initial : Startup c) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (execute c initial (encode c x) t)⟩

theorem spec (c : Config) (initial : Startup c) :
    Spec (block c initial) (fun x t => decode c (match t with
      | 0 => initial.mux1
      | 1 => initial.mux0
      | k + 2 => specification c initial (encode c x) k)) := by
  intro x
  have h := family_contract c initial (encode c x)
  funext t
  match t with
  | 0 => exact congrArg (decode c) h.startup.1
  | 1 => exact congrArg (decode c) h.startup.2
  | k + 2 => exact congrArg (decode c) (h.all_outputs k)

end Simulink
end Casper.Cmac
