import CasperLean.Core.Ports
import CasperLean.Blocks.TapArithmetic
import CasperLean.Blocks.TapMemory
import CasperLean.Blocks.TapStructure
import CasperLean.Blocks.TapSync
import CasperLean.Blocks.TapGeometry

/-! Complete four-output composition for the pinned PFB tap.

The runner executes finite read-before-write memory, finite multiplier registers,
and the source countdown. The public contract independently indexes input clocks
and states signed arithmetic, packed fields, metadata and event identities.
No Netlist.run, MATLAB or vendor equivalence is claimed by this interpreter. -/

namespace CasperLean.Tap

abbrev Word := LastTapReal.TaggedWord

structure PortMetadata where
  signed : Bool
  binaryPoint : Int
  deriving DecidableEq, Repr

/-- Arbitrary resolved fixed input types. Coefficient/taps metadata is discarded by slices. -/
structure InputMetadata where
  din : PortMetadata
  coeff : PortMetadata
  taps : PortMetadata
  deriving DecidableEq, Repr

structure Input (c : Config) where
  din : BitVec c.dinWidth
  sync : Bool
  coeff : BitVec c.coeffBusWidth
  taps : BitVec c.tapsWidth

/-- The first four fields are physical ports; the remaining fields are ghost clock tags. -/
structure Output (c : Config) where
  dout : Word c.dinWidth
  syncOut : Bool
  coeffOut : Word c.coeffOutWidth
  tapsOut : Word c.tapsOutWidth
  dataEvent : Option Nat
  productEvent : Option Nat
  syncEvent : Option Nat
  coeffEvent : Nat
  tapsEvent : Nat

def memoryParams (c : Config) (hd : 0 < c.delay) : Memory.Params :=
  ⟨c.capacity, c.capacity_ge_two hd, c.bramLatency⟩

theorem memory_delay (c : Config) (hd : 0 < c.delay) : Memory.delay (memoryParams c hd) = c.delay :=
  c.capacity_add_latency hd

abbrev ProductPair (c : Config) := BitVec c.productWidth × BitVec c.productWidth

def datapath (c : Config) (i : Input c) : ProductPair c :=
  Arithmetic.products c.dataWidth c.coeffWidth i.din i.coeff

def dataSample (c : Config) (input : Nat → Input c) (t : Nat) :
    Option (Nat × BitVec c.dinWidth) :=
  if hd : 0 < c.delay then Memory.run (memoryParams c hd) (fun n => (input n).din) t
  else some (t, (input t).din)

def productSample (c : Config) (input : Nat → Input c) (t : Nat) :
    Option (Nat × ProductPair c) :=
  LastTapReal.Pipeline.read
    (LastTapReal.Pipeline.states c.multLatency (fun n => (n, datapath c (input n))) t)
    (t, datapath c (input t))

def productValue (c : Config) (input : Nat → Input c) (t : Nat) : ProductPair c :=
  (productSample c input t).elim (0, 0) Prod.snd

structure State (c : Config) where
  memory : (hd : 0 < c.delay) → Memory.State (memoryParams c hd) (BitVec c.dinWidth)
  mult : LastTapReal.Pipeline.Registers c.multLatency (Nat × ProductPair c)
  counter : Nat
  lastSync : Option Nat

def initialState (c : Config) : State c :=
  ⟨fun hd => Memory.initial (memoryParams c hd), LastTapReal.Pipeline.initial, 0, none⟩

def transition (c : Config) (s : State c) (t : Nat) (i : Input c) : State c :=
  ⟨fun hd => Memory.transition (memoryParams c hd) (s.memory hd) t i.din,
   LastTapReal.Pipeline.shift s.mult (t, datapath c i),
   Sync.step c.delay s.counter i.sync,
   if i.sync then some t else s.lastSync⟩

def stateAfter (c : Config) (input : Nat → Input c) (t : Nat) : State c :=
  ⟨fun hd => Memory.states (memoryParams c hd) (fun n => (input n).din) t,
   LastTapReal.Pipeline.states c.multLatency (fun n => (n, datapath c (input n))) t,
   Sync.count c.delay (fun n => (input n).sync) t,
   Sync.latest (fun n => (input n).sync) t⟩

theorem state_zero (c : Config) (input : Nat → Input c) :
    stateAfter c input 0 = initialState c := rfl

theorem state_succ (c : Config) (input : Nat → Input c) (t : Nat) :
    stateAfter c input (t+1) = transition c (stateAfter c input t) t (input t) := rfl

def emit (c : Config) (types : InputMetadata) (t : Nat) (current : Input c)
    (data : Option (Nat × BitVec c.dinWidth)) (product : Option (Nat × ProductPair c))
    (sync : Bool) (syncEvent : Option Nat) : Output c :=
  let pair := product.elim (0, 0) Prod.snd
  { dout := ⟨data.elim 0 Prod.snd, types.din.signed, types.din.binaryPoint⟩
    syncOut := sync
    coeffOut := Arithmetic.remainingCoefficients c.coeffWidth current.coeff
    tapsOut := Arithmetic.packedOutput c.dataWidth c.coeffWidth
      (Arithmetic.packProducts c.dataWidth c.coeffWidth pair) current.taps
    dataEvent := data.map Prod.fst
    productEvent := product.map Prod.fst
    syncEvent := syncEvent
    coeffEvent := t
    tapsEvent := t }

def observe (c : Config) (types : InputMetadata) (s : State c) (t : Nat)
    (current : Input c) : Output c :=
  emit c types t current
    (if hd : 0 < c.delay then Memory.observe (memoryParams c hd) (s.memory hd) else some (t, current.din))
    (LastTapReal.Pipeline.read s.mult (t, datapath c current))
    (if c.delay = 0 then current.sync else decide (s.counter = 1))
    (if c.delay = 0 then (if current.sync then some t else none)
     else if s.counter = 1 then s.lastSync else none)

def runCircuit (c : Config) (types : InputMetadata) (input : Nat → Input c) (t : Nat) : Output c :=
  emit c types t (input t) (dataSample c input t) (productSample c input t)
    (Sync.output c.delay (fun n => (input n).sync) t)
    (Sync.event c.delay (fun n => (input n).sync) t)

theorem run_is_state_execution (c : Config) (types : InputMetadata)
    (input : Nat → Input c) (t : Nat) :
    runCircuit c types input t = observe c types (stateAfter c input t) t (input t) := rfl

theorem dataSample_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    dataSample c input t =
      if c.delay ≤ t then some (t-c.delay, (input (t-c.delay)).din) else none := by
  by_cases hd : 0 < c.delay
  · rw [dataSample, dite_eq_left hd, Memory.run_contract, memory_delay]
  · simp [dataSample, show c.delay = 0 by omega]

/-- The independently executed full-depth source RAM supplies the composed data path. -/
theorem physical_data_agrees (c : Config) (hd : 0 < c.delay) (input : Nat → Input c) (t : Nat) :
    Geometry.fullObserve (Geometry.fullStates (memoryParams c hd)
      (Geometry.source_depth_fits (memoryParams c hd)) (fun n => (input n).din) t) =
        dataSample c input t := by
  rw [Geometry.source_ram_contract, dataSample_contract, memory_delay]

/-- The source sync-counter width represents every reachable combined state exactly. -/
theorem sync_counter_no_wrap (c : Config) (input : Nat → Input c) (t : Nat) :
    (BitVec.ofNat (Geometry.syncWidth c.delay) (stateAfter c input t).counter).toNat =
      (stateAfter c input t).counter :=
  Geometry.sync_counter_word_exact c.delay _ (Sync.count_bound _ _ _)

theorem productSample_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    productSample c input t =
      if c.multLatency ≤ t then some (t-c.multLatency, datapath c (input (t-c.multLatency)))
      else none := LastTapReal.Pipeline.read_states _ _ _

theorem productValue_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    productValue c input t =
      if c.multLatency ≤ t then datapath c (input (t-c.multLatency)) else (0, 0) := by
  rw [productValue, productSample_contract]
  split <;> rfl

/-- Independent signed arithmetic formulas on the physical bus words. -/
def realFormula (c : Config) (i : Input c) : Int :=
  ((i.din.toNat >>> (c.dinWidth-c.dataWidth) : Nat) : Int).bmod (2^c.dataWidth) *
    (i.coeff.toNat : Int).bmod (2^c.coeffWidth)

def imagFormula (c : Config) (i : Input c) : Int :=
  (i.din.toNat : Int).bmod (2^c.dataWidth) * (i.coeff.toNat : Int).bmod (2^c.coeffWidth)

theorem datapath_numerical (c : Config) (i : Input c) :
    (datapath c i).1.toInt = realFormula c i ∧
    (datapath c i).2.toInt = imagFormula c i :=
  Arithmetic.products_source_formula _ _ _ _

/-- Every clause refers to public inputs/time/arithmetic, never to runCircuit or stateAfter. -/
structure PublicContract (c : Config) (types : InputMetadata) (input : Nat → Input c)
    (t : Nat) (out : Output c) : Prop where
  data_value : out.dout.bits = if c.delay ≤ t then (input (t-c.delay)).din else 0
  data_type : out.dout.signed = types.din.signed ∧ out.dout.binaryPoint = types.din.binaryPoint
  data_event : out.dataEvent = if c.delay ≤ t then some (t-c.delay) else none
  sync_value : out.syncOut = true ↔ ∃ n, Sync.Pulse c.delay (fun k => (input k).sync) t n
  sync_event : ∀ n, out.syncEvent = some n ↔ Sync.Pulse c.delay (fun k => (input k).sync) t n
  coefficient_value : out.coeffOut.bits.toNat =
    ((input t).coeff.toNat >>> c.coeffWidth) % 2^c.coeffOutWidth
  coefficient_type : out.coeffOut.signed = false ∧ out.coeffOut.binaryPoint = 0
  current_coefficient : out.coeffEvent = t
  taps_low : out.tapsOut.bits.extractLsb' 0 c.tapsWidth = (input t).taps
  taps_real : (out.tapsOut.bits.extractLsb' (c.tapsWidth+c.productWidth) c.productWidth).toInt =
    if c.multLatency ≤ t then realFormula c (input (t-c.multLatency)) else 0
  taps_imag : (out.tapsOut.bits.extractLsb' c.tapsWidth c.productWidth).toInt =
    if c.multLatency ≤ t then imagFormula c (input (t-c.multLatency)) else 0
  taps_type : out.tapsOut.signed = false ∧ out.tapsOut.binaryPoint = 0
  product_event : out.productEvent = if c.multLatency ≤ t then some (t-c.multLatency) else none
  current_taps : out.tapsEvent = t

theorem output_fields (c : Config) (types : InputMetadata) (input : Nat → Input c) (t : Nat) :
    (runCircuit c types input t).tapsOut.bits.extractLsb' 0 c.tapsWidth = (input t).taps ∧
    (runCircuit c types input t).tapsOut.bits.extractLsb' (c.tapsWidth+c.productWidth) c.productWidth =
      (productValue c input t).1 ∧
    (runCircuit c types input t).tapsOut.bits.extractLsb' c.tapsWidth c.productWidth =
      (productValue c input t).2 := by
  exact ⟨Arithmetic.appendTaps_taps _ _ _ _, Arithmetic.appendTaps_real _ _ _ _,
    Arithmetic.appendTaps_imag _ _ _ _⟩

/-- Principal full family theorem: arbitrary legal parameters, types, histories and clocks. -/
theorem complete_contract (c : Config) (types : InputMetadata) (input : Nat → Input c) (t : Nat) :
    PublicContract c types input t (runCircuit c types input t) := by
  have hf := output_fields c types input t
  refine ⟨?_, ⟨rfl,rfl⟩, ?_, Sync.output_iff _ _ _, Sync.event_iff _ _ _,
    Arithmetic.coeffRest_toNat _ _, ⟨rfl,rfl⟩, rfl, hf.1, ?_, ?_, ⟨rfl,rfl⟩, ?_, rfl⟩
  · change (dataSample c input t).elim 0 Prod.snd = _
    rw [dataSample_contract]
    split <;> rfl
  · change (dataSample c input t).map Prod.fst = _
    rw [dataSample_contract]
    split <;> rfl
  · rw [hf.2.1, productValue_contract]
    split
    · exact (datapath_numerical _ _).1
    · simp
  · rw [hf.2.2, productValue_contract]
    split
    · exact (datapath_numerical _ _).2
    · simp
  · change (productSample c input t).map Prod.fst = _
    rw [productSample_contract]
    split <;> rfl

theorem data_event_iff (c : Config) (types : InputMetadata) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c types input t).dataEvent = some n ↔ t = n+c.delay := by
  rw [(complete_contract c types input t).data_event]
  split <;> simp_all <;> omega

theorem product_event_iff (c : Config) (types : InputMetadata) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c types input t).productEvent = some n ↔ t = n+c.multLatency := by
  rw [(complete_contract c types input t).product_event]
  split <;> simp_all <;> omega

theorem data_delivery (c : Config) (types : InputMetadata) (input : Nat → Input c) (n : Nat) :
    (runCircuit c types input (n+c.delay)).dout.bits = (input n).din ∧
    (runCircuit c types input (n+c.delay)).dataEvent = some n := by
  have h := complete_contract c types input (n+c.delay)
  simp only [h.data_value, h.data_event, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right]
  trivial

theorem product_delivery (c : Config) (types : InputMetadata) (input : Nat → Input c) (n : Nat) :
    ((runCircuit c types input (n+c.multLatency)).tapsOut.bits.extractLsb'
      (c.tapsWidth+c.productWidth) c.productWidth).toInt = realFormula c (input n) ∧
    ((runCircuit c types input (n+c.multLatency)).tapsOut.bits.extractLsb'
      c.tapsWidth c.productWidth).toInt = imagFormula c (input n) ∧
    (runCircuit c types input (n+c.multLatency)).productEvent = some n := by
  have h := complete_contract c types input (n+c.multLatency)
  simp only [h.taps_real, h.taps_imag, h.product_event, Nat.le_add_left, ↓reduceIte,
    Nat.add_sub_cancel_right]
  trivial

theorem zero_multiplier_delivery (c : Config) (types : InputMetadata)
    (input : Nat → Input c) (t : Nat) (h : c.multLatency = 0) :
    (runCircuit c types input t).productEvent = some t ∧
      ((runCircuit c types input t).tapsOut.bits.extractLsb'
        (c.tapsWidth+c.productWidth) c.productWidth).toInt = realFormula c (input t) ∧
      ((runCircuit c types input t).tapsOut.bits.extractLsb'
        c.tapsWidth c.productWidth).toInt = imagFormula c (input t) := by
  have hp := product_delivery c types input t
  rw [h, Nat.add_zero] at hp
  exact ⟨hp.2.2,hp.1,hp.2.1⟩

/-- Default data/product/bypass origins differ; equal payloads cannot mask this fact. -/
theorem default_distinct_origins (types : InputMetadata) (input : Nat → Input defaultExample) :
    (runCircuit defaultExample types input 4).dataEvent = some 0 ∧
    (runCircuit defaultExample types input 4).productEvent = some 2 ∧
    (runCircuit defaultExample types input 4).coeffEvent = 4 ∧
    (runCircuit defaultExample types input 4).tapsEvent = 4 := by
  exact ⟨(data_event_iff defaultExample types input 4 0).mpr (by decide),
    (product_event_iff defaultExample types input 4 2).mpr (by decide),rfl,rfl⟩

theorem no_duplicate_data (c : Config) (types : InputMetadata) (input : Nat → Input c)
    (t u n : Nat) (ht : (runCircuit c types input t).dataEvent = some n)
    (hu : (runCircuit c types input u).dataEvent = some n) : t = u := by
  have := (data_event_iff c types input t n).mp ht
  have := (data_event_iff c types input u n).mp hu
  omega

theorem no_duplicate_product (c : Config) (types : InputMetadata) (input : Nat → Input c)
    (t u n : Nat) (ht : (runCircuit c types input t).productEvent = some n)
    (hu : (runCircuit c types input u).productEvent = some n) : t = u := by
  have := (product_event_iff c types input t n).mp ht
  have := (product_event_iff c types input u n).mp hu
  omega

theorem ordering (c : Config) (n m : Nat) :
    (n+c.delay < m+c.delay ↔ n < m) ∧
    (n+c.multLatency < m+c.multLatency ↔ n < m) := by omega

theorem sync_marks_correct_data (c : Config) (types : InputMetadata) (input : Nat → Input c)
    (t n : Nat) (h : (runCircuit c types input t).syncEvent = some n) :
    (runCircuit c types input t).dataEvent = some n ∧
    (runCircuit c types input t).dout.bits = (input n).din := by
  have hp := ((complete_contract c types input t).sync_event n).mp h
  have ht := hp.2.1
  rw [ht]
  exact ⟨(data_delivery c types input n).2,(data_delivery c types input n).1⟩

/-- The undelayed paths really use the current event, even during multiplier startup. -/
theorem bypass_timing (c : Config) (types : InputMetadata) (input : Nat → Input c) (t : Nat) :
    (runCircuit c types input t).coeffEvent = t ∧
    (runCircuit c types input t).tapsEvent = t ∧
    (runCircuit c types input t).tapsOut.bits.extractLsb' 0 c.tapsWidth = (input t).taps := by
  exact ⟨rfl,rfl,(output_fields c types input t).1⟩

theorem positive_multiplier_is_not_current (c : Config) (types : InputMetadata)
    (input : Nat → Input c) (t : Nat) (h : 0 < c.multLatency) :
    (runCircuit c types input t).productEvent ≠ some t := by
  intro hh
  have he := (product_event_iff c types input t t).mp hh
  omega

theorem startup (c : Config) (hd : 0 < c.delay) (types : InputMetadata) (input : Nat → Input c) :
    (runCircuit c types input 0).dout.bits = 0 ∧
    (runCircuit c types input 0).dataEvent = none ∧
    (runCircuit c types input 0).syncOut = false := by
  have h := complete_contract c types input 0
  exact ⟨by simpa [Nat.ne_of_gt hd] using h.data_value, by simpa [Nat.ne_of_gt hd] using h.data_event,
    Sync.positive_startup _ _ hd⟩

def run (c : Config) (types : InputMetadata) (input : Nat → Input c) (clocks : Nat) :
    List (Output c) := (List.range clocks).map (runCircuit c types input)

theorem run_length (c : Config) (types : InputMetadata) (input : Nat → Input c) (clocks : Nat) :
    (run c types input clocks).length = clocks := by simp [run]

/-- Full combined state: every RAM cell, readout/multiplier register and countdown. -/
theorem state_contract (c : Config) (hd : 0 < c.delay) (input : Nat → Input c) (t : Nat) :
    ((stateAfter c input t).memory hd).ram.address.val = t % c.capacity ∧
    (∀ i, ((stateAfter c input t).memory hd).ram.cells i =
      Memory.memorySpec (memoryParams c hd) (fun n => (input n).din) t i) ∧
    (∀ i : Fin c.bramLatency, ((stateAfter c input t).memory hd).readout i =
      if i.val < t then
        some (if c.capacity ≤ t-1-i.val then
          some (t-1-i.val-c.capacity, (input (t-1-i.val-c.capacity)).din) else none)
      else none) ∧
    (∀ i : Fin c.multLatency, (stateAfter c input t).mult i =
      if i.val < t then some (t-1-i.val, datapath c (input (t-1-i.val))) else none) ∧
    (stateAfter c input t).counter =
      Sync.remaining c.delay t (Sync.latest (fun n => (input n).sync) t) ∧
    (stateAfter c input t).counter ≤ c.delay ∧
    (∀ n, (stateAfter c input t).lastSync = some n ↔
      Sync.LastEvent (fun k => (input k).sync) t n) := by
  have hm := Memory.state_contract (memoryParams c hd) (fun n => (input n).din) t
  exact ⟨hm.1,hm.2.1,hm.2.2,LastTapReal.Pipeline.states_closed _ _ _,
    Sync.count_latest _ _ _,Sync.count_bound _ _ _,Sync.latest_eq_some_iff _ _⟩

theorem state_prefix_consistency (c : Config) (a b : Nat → Input c) (n : Nat)
    (h : ∀ k, k < n → a k = b k) : stateAfter c a n = stateAfter c b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state_succ, state_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

/-- Current input plus the finite pre-edge state determine the current observation. -/
theorem output_prefix_consistency (c : Config) (types : InputMetadata)
    (a b : Nat → Input c) (t : Nat) (h : ∀ k, k ≤ t → a k = b k) :
    runCircuit c types a t = runCircuit c types b t := by
  rw [run_is_state_execution, run_is_state_execution,
    state_prefix_consistency c a b t (fun k hk => h k (by omega)), h t (by omega)]

theorem drain (c : Config) (types : InputMetadata) (input : Nat → Input c) (count : Nat) :
    ∀ n, n < count →
      (runCircuit c types input (n+c.delay)).dataEvent = some n ∧
      (runCircuit c types input (n+c.multLatency)).productEvent = some n := by
  intro n _
  exact ⟨(data_delivery c types input n).2,(product_delivery c types input n).2.2⟩

/-- Useful nonzero operation exists for every legal size, binary point, latency and flags. -/
theorem productive_witness (c : Config) (types : InputMetadata) :
    ∃ input : Nat → Input c,
      ((runCircuit c types input c.multLatency).tapsOut.bits.extractLsb'
        (c.tapsWidth+c.productWidth) c.productWidth).toInt = 1 ∧
      ((runCircuit c types input c.multLatency).tapsOut.bits.extractLsb'
        c.tapsWidth c.productWidth).toInt = 1 ∧
      (runCircuit c types input c.delay).dataEvent = some 0 ∧
      (runCircuit c types input c.delay).syncOut = true := by
  have hd := c.dimensions
  obtain ⟨din,coeff,hr,hi⟩ := Arithmetic.productive_products c.dinWidth c.coeffBusWidth
    c.dataWidth c.coeffWidth hd.1 hd.2.2.1 hd.2.1 (by omega)
  let input : Nat → Input c := fun n => ⟨din,Sync.singlePulse 0 n,coeff,0⟩
  have hf := output_fields c types input c.multLatency
  refine ⟨input, ?_, ?_, ?_, ?_⟩
  · rw [hf.2.1,productValue_contract]
    simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]
    exact hr
  · rw [hf.2.2,productValue_contract]
    simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]
    exact hi
  · simpa using (data_delivery c types input 0).2
  · change Sync.output c.delay (Sync.singlePulse 0) c.delay = true
    simpa using (Sync.productive_witness c.delay 0).2

def Input.withImplementation (i : Input c) (hdl embedded : Bool) :
    Input (c.withImplementation hdl embedded) := ⟨i.din,i.sync,i.coeff,i.taps⟩

def Output.withImplementation (o : Output c) (hdl embedded : Bool) :
    Output (c.withImplementation hdl embedded) :=
  ⟨o.dout,o.syncOut,o.coeffOut,o.tapsOut,o.dataEvent,o.productEvent,o.syncEvent,o.coeffEvent,o.tapsEvent⟩

theorem implementation_invariant (c : Config) (types : InputMetadata)
    (input : Nat → Input c) (t : Nat) (h e : Bool) :
    runCircuit (c.withImplementation h e) types (fun n => (input n).withImplementation h e) t =
      (runCircuit c types input t).withImplementation h e := rfl

/-- This family interpreter checks the exact graph before running its primitive composition. -/
def executeGraph (c : Config) (g : Graph) (types : InputMetadata)
    (input : Nat → Input c) (t : Nat) : Option (Output c) :=
  if compileGraph g = some c then some (runCircuit c types input t) else none

theorem execute_source (c : Config) (types : InputMetadata) (input : Nat → Input c) (t : Nat) :
    executeGraph c (sourceGraph c.raw) types input t = some (runCircuit c types input t) := by
  simp [executeGraph, compile_source]

/-- Public compiler-to-contract bridge; all internal child obligations are discharged. -/
theorem execute_source_contract (c : Config) (types : InputMetadata)
    (input : Nat → Input c) (t : Nat) :
    ∃ out, executeGraph c (sourceGraph c.raw) types input t = some out ∧
      PublicContract c types input t out :=
  ⟨runCircuit c types input t,execute_source c types input t,complete_contract c types input t⟩

/-- Zero uses both live inputs on the same clock. The product and tail paths
continue to satisfy the entire public contract, including during startup. -/
theorem zero_delay_execution (c : Config) (hz : c.delay = 0) (types : InputMetadata)
    (input : Nat → Input c) (t : Nat) :
    ∃ out, executeGraph c (sourceGraph c.raw) types input t = some out ∧
      out.dout.bits = (input t).din ∧ out.dataEvent = some t ∧
      out.syncOut = (input t).sync ∧
      out.syncEvent = (if (input t).sync then some t else none) ∧
      PublicContract c types input t out := by
  have p := complete_contract c types input t
  refine ⟨_, execute_source c types input t, ?_, ?_, ?_, ?_, p⟩
  · simpa [hz] using p.data_value
  · simpa [hz] using p.data_event
  · simp [runCircuit, emit, Sync.output, hz]
  · simp [runCircuit, emit, Sync.event, hz]

theorem zero_delay_state (c : Config) (hz : c.delay = 0) (input : Nat → Input c) (t : Nat) :
    (stateAfter c input t).memory = (initialState c).memory ∧
    (stateAfter c input t).counter = 0 ∧
    (∀ i : Fin c.multLatency, (stateAfter c input t).mult i =
      if i.val < t then some (t-1-i.val, datapath c (input (t-1-i.val))) else none) ∧
    (∀ n, (stateAfter c input t).lastSync = some n ↔ Sync.LastEvent (fun k => (input k).sync) t n) := by
  refine ⟨?_, ?_, LastTapReal.Pipeline.states_closed _ _ _, Sync.latest_eq_some_iff _ _⟩
  · funext h
    omega
  · exact Nat.eq_zero_of_le_zero (hz ▸ Sync.count_bound c.delay (fun n => (input n).sync) t :
      (stateAfter c input t).counter ≤ 0)

/-- Diagnosis and refusal concern the same graph, regardless of the graph's
other primitive parameters, editor history or cached hash. -/
theorem short_delay_refused (g : Graph) (hash : Mask.Hash) (e : Mask.Editor)
    (ok : e.correctMask = true) (first : e.active = false) (dc bc : String)
    (depth : dc ∈ Mask.scalarClasses) (latency : bc ∈ Mask.scalarClasses)
    (hd : 0 < g.raw.delay) (hd' : g.raw.delay ≤ 9007199254740992)
    (hb : 0 < g.raw.bramLatency) (hb' : g.raw.bramLatency ≤ 9007199254740992)
    (short : g.raw.delay ≤ g.raw.bramLatency + 1) :
    let reason := Diagnostic.shortRing ("delay_bram_init: delay value (" ++ toString g.raw.delay ++
      ") must exceed BRAM latency (" ++ toString g.raw.bramLatency ++ ") by at least two clocks.")
    Mask.initializeTap hash e g.raw.delay g.raw.bramLatency dc bc = [.invalid reason] ∧
    resolve g.raw = .sourceError reason ∧ compileGraph g = none := by
  have hr := short_ring_diagnostic _ _ hd hd' hb hb' short
  exact ⟨Mask.diagnostic_before_cache hash e ok first _ _ dc bc depth latency hd hd' hb hb' short,
    source_error_priority g.raw _ hr, compile_source_error g _ hr⟩

/-- The version-one archived defaults cannot short-circuit the repair.
With missing or dangling parent lines this single contract includes the
actual edit trace, the compiled child and both live output values. -/
theorem zero_from_legacy (c : Config) (hz : c.raw.delay = 0) (hash : Mask.Hash)
    (e : Mask.Editor) (ok : e.correctMask = true) (first : e.active = false)
    (valid : e.emptyError = false) (restored : e.stillPending = false)
    (legacy : e.previous.version = none)
    (left : e.left = .dangling) (right : e.right = .absent)
    (types : InputMetadata) (input : Nat → Input c) (t : Nat) :
    Mask.initializeTap hash e c.raw.delay c.raw.bramLatency "double" "double" =
      [.checkGraph,.munge,.invalidate,.deleteLines,.place bypassChild,
       .restore [.remove "delay_bram/1", .connect "din/1" "delay_bram/1",
         .connect "delay_bram/1" "dout/1"],.clean,
       .save (Mask.tapKey 0 c.raw.bramLatency "double" "double")] ∧
    (sourceGraph c.raw).children[1]? = some bypassChild ∧
    compileGraph (sourceGraph c.raw) = some c ∧
    ∃ out, executeGraph c (sourceGraph c.raw) types input t = some out ∧
      out.dout.bits = (input t).din ∧ out.syncOut = (input t).sync ∧
      PublicContract c types input t out := by
  have miss : Mask.bramHit hash e.previous (Mask.tapKey 0 c.raw.bramLatency "double" "double")
      (Mask.num 0) = false := by simp [Mask.bramHit, Mask.sameState, legacy]
  obtain ⟨out,exec,data,_,sync,_,contract⟩ :=
    zero_delay_execution c (by simp [Config.delay,hz]) types input t
  refine ⟨?_, ?_, compile_source c, out, exec, data, sync, contract⟩
  · rw [hz, Mask.zero_redraw hash e _ "double" "double" (by decide) ok first valid (.inl miss) restored, left, right]
    rfl
  · simp [sourceGraph,childInventory,hz]

/-- An operand or class edit invalidates the cached drawing even if the
legacy hash collides and the timing field in isolation would compare equal. -/
theorem tap_collision_miss (hash : Mask.Hash) (d b d' b' : Int) (dc bc dc' bc' : String)
    (changed : d ≠ d' ∨ b ≠ b' ∨ dc ≠ dc' ∨ bc ≠ bc') :
    Mask.bramHit hash (Mask.saveState hash false (Mask.tapKey d b dc bc))
      (Mask.tapKey d' b' dc' bc') (Mask.timing d' b' dc' bc') = false := by
  apply Mask.collision_miss
  rw [Mask.tap_key_order, Mask.tap_key_order]
  intro h
  simp only [Mask.encode, Mask.row, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.foldr_cons, Mask.Value.cell.injEq,
    Mask.Value.cons.injEq, Mask.Value.array.injEq, List.cons.injEq, Option.some.injEq] at h
  rcases changed with a|a|a|a <;> simp_all

/-- Position and multiplicity are part of the canonical compiler input. -/
theorem reject_wire_or_parameter (r : RawConfig) (w : List Wire) (settings : List Setting)
    (bad : w ≠ sourceWires ∨ settings ≠ sourceSettings ++ parentExtras) :
    compileGraph { sourceGraph r with wires := w, settings := settings } = none := by
  apply compile_rejects_drift
  cases bad with
  | inl hw => exact .inr (.inl hw)
  | inr hs => exact .inr (.inr (.inl hs))

theorem invalid_ports :
    wellRouted { sourceGraph defaultExampleRaw with wires := [("din", 0, "dout", 1)] } = false ∧
    wellRouted { sourceGraph defaultExampleRaw with wires := [("din", 1, "dout", 0)] } = false ∧
    wellRouted { sourceGraph defaultExampleRaw with wires := [("din", 2, "dout", 1)] } = false ∧
    wellRouted { sourceGraph defaultExampleRaw with wires := [("din", 1, "dout", 2)] } = false ∧
    wellRouted { sourceGraph defaultExampleRaw with wires := [("missing", 1, "dout", 1)] } = false ∧
    wellRouted { sourceGraph defaultExampleRaw with wires := [("din", 1, "missing", 1)] } = false := by
  decide

namespace Mask

theorem array_comparison (ca cb : String) (sa sb : List Nat) (a b : List (Option Int)) :
    (isequaln (.array ca sa a) (.array cb sb b) = true ↔ sa = sb ∧ a = b) ∧
    (isequal (.array ca sa a) (.array cb sb b) = true ↔ sa = sb ∧ a = b ∧ none ∉ a) ∧
    (sameValues (.array ca sa a) (.array cb sb b) = true ↔ ca = cb ∧ sa = sb ∧ a = b) := by
  simp [isequal,isequaln,eraseClasses,hasNaN,sameValues,and_assoc]

theorem cell_comparison (sa sb : List Nat) (a b : Value) :
    (sameValues (.cell sa a) (.cell sb b) = true ↔ sa = sb ∧ a = b) ∧
    (isequaln (.cell sa a) (.cell sb b) = true ↔ sa = sb ∧ eraseClasses a = eraseClasses b) := by
  simp [isequaln, eraseClasses, sameValues]

theorem numeric_timing_field (hash : Hash) (xs : Args) (cls : String) (v : Int) :
    bramHit hash { saveState hash false xs with
      parameters := [("exact_bram_timing",scalar cls v)] } xs (num 0) = true ↔ v = 0 := by
  rw [hit_iff]
  simp [saveState,num, scalar, isequal,
    isequaln, eraseClasses, hasNaN]

theorem exact_version_gate (hash : Hash) (xs : Args) (cls : String) (v : Int) :
    sameState hash { saveState hash false xs with version := some (scalar cls v) } xs = true ↔
      v = 3 := by
  simp [sameState,saveState,num,scalar,isequal,isequaln,eraseClasses,hasNaN,sameValues]

theorem recursive_defaults (k : String) (xs : Args) (other : chars "defaults" ≠ chars k) :
    getVar k [("defaults",encode xs)] = getVar k xs := by
  have lists : (xs.flatMap fun (name,v) => [chars name,v]).foldr Value.cons .nil =
      xs.foldr (fun (key,v) rest => Value.cons (chars key) (.cons v rest)) .nil := by
    induction xs with
    | nil => rfl
    | cons p xs ih => simp [ih]
  have one (inner : Value) (shape : List Nat) :
      scan (chars k) (.cons (chars "defaults") (.cons (.cell shape inner) .nil)) =
        (if chars "defaults" = chars k then some (.cell shape inner) else none,
          (scan (chars k) inner).1.or (scan (chars k) inner).2) := rfl
  simp only [getVar, encode, row, List.foldr_cons, List.foldr_nil, one, ite_eq_right other, lists]
  rfl

end Mask

end CasperLean.Tap

namespace CasperLean.Tap
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  join (single (packed c.dinWidth))
    (join (single (packed c.coeffBusWidth)) (single (packed c.tapsWidth)))

def outputs (c : Config) : Ports :=
  join (single (packed c.dinWidth))
    (join (single (packed c.coeffOutWidth)) (single (packed c.tapsOutWidth)))

def metadata : InputMetadata := ⟨⟨false, 0⟩, ⟨false, 0⟩, ⟨false, 0⟩⟩

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input c :=
  ⟨(x t).data (.inl ()), (x t).sync, (x t).data (.inr (.inl ())),
    (x t).data (.inr (.inr ()))⟩

def decode (c : Config) (y : Output c) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => y.dout.bits) (Casper.Simulink.sumCase (fun _ => y.coeffOut.bits)
    (fun _ => y.tapsOut.bits)), y.syncOut⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (runCircuit c metadata (encode c x) t)⟩

theorem spec (c : Config) (x : Stream (inputs c)) (t : Nat) :
    ∃ y, (block c).run x t = decode c y ∧ PublicContract c metadata (encode c x) t y :=
  ⟨_, rfl, complete_contract c metadata (encode c x) t⟩

/-- The bypass has no retrigger interval. -/
theorem sync (c : Config) (h : c.delay = 0) : SyncContract (block c) 0 := by
  refine ⟨rfl, rfl, fun x => funext fun t => ?_⟩
  change Sync.output c.delay (fun k => (x k).sync) t = (x t).sync
  rw [h]
  rfl

end Simulink
end CasperLean.Tap
