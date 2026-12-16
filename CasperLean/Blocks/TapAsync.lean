import CasperLean.Core.Ports
import CasperLean.Blocks.TapAsyncArithmetic
import CasperLean.Blocks.TapAsyncMemory
import CasperLean.Blocks.TapAsyncStructure

/-!
# Complete represented circuit contract for `casper_library_pfbs/tap_async`

`runCircuit` observes a finite primitive-state composition; `execute` iterates
its simultaneous transition. `Specification` instead states direct clock,
bit-slice, arithmetic and latest-write predicates. Neither Netlist.run nor a
MATLAB/vendor execution equivalence is claimed. Optional events are ghost
origins; physical initialized values are zero, independently of `dvOut`.
-/

namespace CasperLean.TapAsync

open Arithmetic

def ramParams (c : Config) : Memory.Params :=
  ⟨(primitivePlan c).ramDepth, c.capacity_pos, (primitivePlan c).ramLatency⟩

structure Input (c : Config) where
  din : BitVec c.dinWidth
  sync : Bool
  coeffs : BitVec c.coeffBusWidth
  dvin : Bool
  prior : BitVec c.tapsWidth
  deriving DecidableEq

abbrev ProductEvent (c : Config) := Option (Nat × PairWord c)

def currentProduct (c : Config) (input : Nat → Input c) (t : Nat) : ProductEvent c :=
  some (t, productPair c (input t).din (input t).coeffs)

def multiplierOutput (c : Config) (input : Nat → Input c) (t : Nat) : ProductEvent c :=
  Memory.Pipeline.run (primitivePlan c).multiplierLatency none (currentProduct c input) t

structure CircuitState (c : Config) where
  ram : Memory.State (ramParams c) (BitVec c.dinWidth)
  coeff : Memory.Pipeline.Registers c.bramLatency (BitVec c.coeffOutWidth)
  valid : Memory.Pipeline.Registers c.bramLatency Bool
  mult : Memory.Pipeline.Registers c.multLatency (ProductEvent c)
  aligned : Memory.Pipeline.Registers c.alignmentLatency (ProductEvent c)
  marker : Sync.State c.capacity c.bramLatency

def initial (c : Config) : CircuitState c :=
  ⟨Memory.initial (ramParams c), Memory.Pipeline.initial c.bramLatency 0,
   Memory.Pipeline.initial c.bramLatency false,
   Memory.Pipeline.initial c.multLatency none,
   Memory.Pipeline.initial c.alignmentLatency none, Sync.initial c.capacity c.bramLatency⟩

/-- RAM writes and address increments share dvin. Return pipelines drain every clock. -/
def transition (c : Config) (s : CircuitState c) (t : Nat) (x : Input c) : CircuitState c :=
  { ram := Memory.transition (ramParams c) s.ram x.dvin t x.din
    coeff := Memory.Pipeline.shift s.coeff (coeffTail c x.coeffs)
    valid := Memory.Pipeline.shift s.valid x.dvin
    mult := Memory.Pipeline.shift s.mult (some (t, productPair c x.din x.coeffs))
    aligned := Memory.Pipeline.shift s.aligned
      (Memory.Pipeline.read s.mult (some (t, productPair c x.din x.coeffs)))
    marker := Sync.step s.marker c.interior x.sync x.dvin }

def states (c : Config) (input : Nat → Input c) (t : Nat) : CircuitState c :=
  { ram := Memory.states (ramParams c) (fun n => (input n).dvin) (fun n => (input n).din) t
    coeff := Memory.Pipeline.states c.bramLatency 0 (fun n => coeffTail c (input n).coeffs) t
    valid := Memory.Pipeline.states c.bramLatency false (fun n => (input n).dvin) t
    mult := Memory.Pipeline.states c.multLatency none (currentProduct c input) t
    aligned := Memory.Pipeline.states c.alignmentLatency none (multiplierOutput c input) t
    marker := Sync.state c.capacity c.bramLatency c.interior
      (fun n => (input n).sync) (fun n => (input n).dvin) t }

theorem states_initial (c : Config) (input : Nat → Input c) : states c input 0 = initial c := by
  unfold states
  rw [Sync.initial_state]
  rfl

theorem states_transition (c : Config) (input : Nat → Input c) (t : Nat) :
    states c input (t + 1) = transition c (states c input t) t (input t) := by
  unfold states
  rw [← Sync.state_step]
  rfl

/-- An ordinary recursive execution of the whole simultaneous state machine. -/
def execute (c : Config) (input : Nat → Input c) : Nat → CircuitState c
  | 0 => initial c
  | t + 1 => transition c (execute c input t) t (input t)

theorem execute_eq_states (c : Config) (input : Nat → Input c) (t : Nat) :
    execute c input t = states c input t := by
  induction t with
  | zero => exact (states_initial c input).symm
  | succ t ih => rw [execute, ih, ← states_transition]

structure Output (c : Config) where
  dout : BitVec c.dinWidth
  syncOut : Bool
  coeffOut : BitVec c.coeffOutWidth
  dvOut : Bool
  tapsOut : BitVec ((c.productWidth + c.productWidth) + c.tapsWidth)
  dataEvent : Option (Nat × BitVec c.dinWidth)
  productEvent : ProductEvent c
  syncEvent : Option Nat
  deriving DecidableEq

def observeProduct (c : Config) (s : CircuitState c) (t : Nat) (x : Input c) : ProductEvent c :=
  Memory.Pipeline.read s.aligned
    (Memory.Pipeline.read s.mult (some (t, productPair c x.din x.coeffs)))

def observe (c : Config) (s : CircuitState c) (t : Nat) (x : Input c) : Output c :=
  { dout := Memory.payload 0 (Memory.observe (ramParams c) s.ram)
    syncOut := Sync.observe s.marker c.interior x.sync x.dvin
    coeffOut := Memory.Pipeline.read s.coeff (coeffTail c x.coeffs)
    dvOut := Memory.Pipeline.read s.valid x.dvin
    tapsOut := appendPrior (Memory.payload 0 (observeProduct c s t x)) x.prior
    dataEvent := Memory.observe (ramParams c) s.ram
    productEvent := observeProduct c s t x
    syncEvent := if Sync.observe s.marker c.interior x.sync x.dvin then some s.marker.ordinal else none }

def runCircuit (c : Config) (input : Nat → Input c) (t : Nat) : Output c :=
  observe c (states c input t) t (input t)

theorem recursive_execution (c : Config) (input : Nat → Input c) (t : Nat) :
    observe c (execute c input t) t (input t) = runCircuit c input t := by
  rw [execute_eq_states]
  rfl

theorem pipeline_series (a b : Nat) (zero : α) (input : Nat → α) (t : Nat) :
    Memory.Pipeline.run b zero (Memory.Pipeline.run a zero input) t =
      if a + b ≤ t then input (t - (a + b)) else zero := by
  rw [Memory.Pipeline.run_contract]
  by_cases hb : b ≤ t
  · rw [ite_eq_left hb, Memory.Pipeline.run_contract]
    have h : (a ≤ t - b) ↔ (a + b ≤ t) := by omega
    have hi : t - b - a = t - (a + b) := by omega
    simp only [h, hi]
  · rw [ite_eq_right hb, ite_eq_right (by omega)]

theorem data_events (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).dataEvent =
      Memory.run (ramParams c) (fun n => (input n).dvin) (fun n => (input n).din) t := rfl

theorem product_events (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).productEvent =
      if c.latency ≤ t then
        some (t - c.latency, productPair c (input (t - c.latency)).din
          (input (t - c.latency)).coeffs) else none := by
  change Memory.Pipeline.run c.alignmentLatency none
    (Memory.Pipeline.run c.multLatency none (currentProduct c input)) t = _
  exact pipeline_series c.multLatency c.alignmentLatency none (currentProduct c input) t

def validStream (input : Nat → Input c) := fun n => (input n).dvin

def markerStream (c : Config) (input : Nat → Input c) :=
  Sync.output c.capacity c.bramLatency
    (Sync.mark c.interior (fun n => (input n).sync) (validStream input)) (validStream input)

theorem sync_output (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).syncOut = markerStream c input t :=
  Sync.output_exact _ _ _ _ _ _

/-- syncEvent labels pulses with their zero-based output ordinal. A gap can
coalesce several requests, so this is deliberately not a request clock. -/
theorem sync_events (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).syncEvent =
      if markerStream c input t then some (Memory.accepted (markerStream c input) t) else none := by
  rw [← sync_output c input t]
  rfl

theorem coeff_output (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).coeffOut =
      if c.bramLatency ≤ t then (input (t - c.bramLatency)).coeffs.extractLsb'
        c.coeffWidth c.coeffOutWidth else 0 :=
  Memory.Pipeline.read_states c.bramLatency 0 (fun n => coeffTail c (input n).coeffs) t

theorem valid_output (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).dvOut =
      if c.bramLatency ≤ t then (input (t - c.bramLatency)).dvin else false :=
  Memory.Pipeline.read_states c.bramLatency false (fun n => (input n).dvin) t

theorem physical_data (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).dout = Memory.payload 0 (runCircuit c input t).dataEvent := rfl

theorem local_product_field (c : Config) (input : Nat → Input c) (t : Nat) :
    localField (runCircuit c input t).tapsOut =
      Memory.payload 0 (runCircuit c input t).productEvent := local_append _ _

theorem prior_taps_current (c : Config) (input : Nat → Input c) (t : Nat) :
    priorField (runCircuit c input t).tapsOut = (input t).prior := prior_append _ _

theorem numerical_output (c : Config) (input : Nat → Input c) (t : Nat) :
    decodePair c.raw.debugMode (localField (runCircuit c input t).tapsOut) =
      if c.latency ≤ t then numericalSpec c (input (t - c.latency)).din
        (input (t - c.latency)).coeffs else (0, 0) := by
  rw [local_product_field, product_events]
  by_cases h : c.latency ≤ t
  · simp only [ite_eq_left h, Memory.payload, product_contract]
  · simp only [ite_eq_right h, Memory.payload, zero_pair]

/-- Independent, exhaustive public contract. The memory clause quantifies over
all prior clocks, and numerical clauses use direct bit slices and integer products.
There is no execution function, child correctness assumption, or output equality
among the inputs to this proposition. -/
structure Specification (c : Config) (input : Nat → Input c) (t : Nat) (out : Output c) : Prop where
  data_history : ∀ k x, out.dataEvent = some (k, x) ↔
    c.bramLatency ≤ t ∧ (input k).dvin = true ∧
    Memory.accepted (validStream input) (t-c.bramLatency) =
      Memory.accepted (validStream input) k + c.capacity ∧ x = (input k).din
  data_absence : out.dataEvent = none ↔ t < c.bramLatency ∨
    Memory.accepted (validStream input) (t-c.bramLatency) < c.capacity
  data_bits : out.dout = Memory.payload 0 out.dataEvent
  coefficients : out.coeffOut = if c.bramLatency ≤ t then
    (input (t - c.bramLatency)).coeffs.extractLsb' c.coeffWidth c.coeffOutWidth else 0
  validity : out.dvOut = if c.bramLatency ≤ t then (input (t - c.bramLatency)).dvin else false
  sync_history : out.syncOut = markerStream c input t
  sync_identity : out.syncEvent =
    if markerStream c input t then some (Memory.accepted (markerStream c input) t) else none
  local_numbers : decodePair c.raw.debugMode (localField out.tapsOut) =
    if c.latency ≤ t then numericalSpec c (input (t - c.latency)).din
      (input (t - c.latency)).coeffs else (0, 0)
  local_bits : localField out.tapsOut = Memory.payload 0 out.productEvent
  local_identity : out.productEvent.map Prod.fst =
    if c.latency ≤ t then some (t - c.latency) else none
  prior_bits : priorField out.tapsOut = (input t).prior

/-- Every resolved configuration, arbitrary unbounded input histories and clock.
The entire specification is proved from the executable primitive composition. -/
theorem complete_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    Specification c input t (runCircuit c input t) := by
  constructor
  · intro k x
    rw [data_events,Memory.run_readout]
    change (if c.bramLatency ≤ t then Memory.preedgeRead (ramParams c) (validStream input)
        (fun n => (input n).din) (t-c.bramLatency) else none) = some (k,x) ↔ _
    split
    · next h => rw [Memory.rank_iff,and_iff_right h]; rfl
    · next h => simp [h]
  · rw [data_events,Memory.run_readout]
    change (if c.bramLatency ≤ t then Memory.preedgeRead (ramParams c) (validStream input)
        (fun n => (input n).din) (t-c.bramLatency) else none) = none ↔ _
    split
    · next h => rw [Memory.fill_iff,or_iff_right (by omega : ¬t < c.bramLatency)]; rfl
    · next h => simp [show t < c.bramLatency by omega]
  · exact physical_data c input t
  · exact coeff_output c input t
  · exact valid_output c input t
  · exact sync_output c input t
  · exact sync_events c input t
  · exact numerical_output c input t
  · exact local_product_field c input t
  · rw [product_events]
    by_cases h : c.latency ≤ t <;> simp [h]
  · exact prior_taps_current c input t

/-- The checked source graph compiles to the parameters used by recursive execution. -/
theorem compiled_source_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    compileGraph (sourceGraph c.raw) = some c ∧
    Specification c input t (observe c (execute c input t) t (input t)) := by
  refine ⟨compile_source c, ?_⟩
  rw [recursive_execution]
  exact complete_contract c input t

theorem accepted_address (c : Config) (input : Nat → Input c) (t : Nat) :
    (states c input t).ram.ram.address.val = Memory.accepted (validStream input) t % c.capacity :=
  Memory.ring_address (ramParams c) _ _ t

theorem address_counter_word (c : Config) (input : Nat → Input c) (t : Nat) :
    (BitVec.ofNat c.addressWidth (Memory.accepted (validStream input) t)).toNat =
      (states c input t).ram.ram.address.val := (accepted_address c input t).symm

theorem address_state_word_exact (c : Config) (input : Nat → Input c) (t : Nat) :
    (BitVec.ofNat c.addressWidth (states c input t).ram.ram.address.val).toNat =
      (states c input t).ram.ram.address.val := by
  rw [accepted_address]
  simp only [BitVec.toNat_ofNat, Config.capacity, Nat.mod_mod]

/-- Transport the physical input words along unchanged dimensions. -/
def reflagInput (c : Config) (hdl embedded async : Bool) (fwidth : Int)
    (x : Input c) : Input (c.withFlags hdl embedded async fwidth) :=
  ⟨x.din, x.sync, x.coeffs, x.dvin, x.prior⟩

/-- All eight observable fields are invariant under source implementation flags
and the two ignored mask parameters; this is a represented execution result. -/
theorem execution_flags_invariant (c : Config) (hdl embedded async : Bool) (fwidth : Int)
    (input : Nat → Input c) (t : Nat) :
    (runCircuit (c.withFlags hdl embedded async fwidth)
      (fun n => reflagInput c hdl embedded async fwidth (input n)) t).dout =
        (runCircuit c input t).dout ∧
    (runCircuit (c.withFlags hdl embedded async fwidth)
      (fun n => reflagInput c hdl embedded async fwidth (input n)) t).syncOut =
        (runCircuit c input t).syncOut ∧
    (runCircuit (c.withFlags hdl embedded async fwidth)
      (fun n => reflagInput c hdl embedded async fwidth (input n)) t).coeffOut =
        (runCircuit c input t).coeffOut ∧
    (runCircuit (c.withFlags hdl embedded async fwidth)
      (fun n => reflagInput c hdl embedded async fwidth (input n)) t).dvOut =
        (runCircuit c input t).dvOut ∧
    (runCircuit (c.withFlags hdl embedded async fwidth)
      (fun n => reflagInput c hdl embedded async fwidth (input n)) t).tapsOut =
        (runCircuit c input t).tapsOut ∧
    (runCircuit (c.withFlags hdl embedded async fwidth)
      (fun n => reflagInput c hdl embedded async fwidth (input n)) t).dataEvent =
        (runCircuit c input t).dataEvent ∧
    (runCircuit (c.withFlags hdl embedded async fwidth)
      (fun n => reflagInput c hdl embedded async fwidth (input n)) t).productEvent =
        (runCircuit c input t).productEvent ∧
    (runCircuit (c.withFlags hdl embedded async fwidth)
      (fun n => reflagInput c hdl embedded async fwidth (input n)) t).syncEvent =
        (runCircuit c input t).syncEvent :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def withControls (input : Nat → Input c) (sync valid : Nat → Bool) : Nat → Input c :=
  fun t => {input t with sync := sync t, dvin := valid t}

/-- No input control stalls local multiplication, coefficient forwarding or prior taps. -/
theorem controls_do_not_gate_data (c : Config) (input : Nat → Input c)
    (sync valid : Nat → Bool) (t : Nat) :
    (runCircuit c (withControls input sync valid) t).productEvent =
        (runCircuit c input t).productEvent ∧
    (runCircuit c (withControls input sync valid) t).coeffOut =
        (runCircuit c input t).coeffOut ∧
    priorField (runCircuit c (withControls input sync valid) t).tapsOut =
        (input t).prior := by
  constructor
  · rw [product_events, product_events]
    rfl
  constructor
  · rw [coeff_output, coeff_output]
    rfl
  · exact prior_taps_current c _ t

theorem data_delivery (c : Config) (input : Nat → Input c) (n t : Nat)
    (h : (input n).dvin = true) (hr : Memory.accepted (validStream input) t =
       Memory.accepted (validStream input) n + c.capacity) :
    (runCircuit c input (t + c.bramLatency)).dataEvent = some (n, (input n).din) ∧
    (runCircuit c input (t + c.bramLatency)).dout = (input n).din := by
  have he : (runCircuit c input (t+c.bramLatency)).dataEvent = some (n,(input n).din) :=
    Memory.enabled_delivery (ramParams c) (validStream input) (fun k => (input k).din) n t h hr
  exact ⟨he, by rw [physical_data,he]; rfl⟩

theorem marked_delivery (c : Config) (input : Nat → Input c) (n t : Nat)
    (hwrite : (input n).dvin = true) (hservice : (input t).dvin = true)
    (hr : Memory.accepted (validStream input) t = Memory.accepted (validStream input) n + c.capacity) :
    (runCircuit c input (t+c.bramLatency)).dout = (input n).din ∧
    (runCircuit c input (t+c.bramLatency)).dvOut = true := by
  refine ⟨(data_delivery c input n t hwrite hr).2, ?_⟩
  rw [valid_output, ite_eq_left (by omega)]
  simpa using hservice

theorem marked_fill (c : Config) (input : Nat → Input c) (t : Nat)
    (service : (input t).dvin = true) :
    (runCircuit c input (t+c.bramLatency)).dvOut = true ∧
    ((runCircuit c input (t+c.bramLatency)).dataEvent = none ↔
      Memory.accepted (validStream input) t < c.capacity) ∧
    (Memory.accepted (validStream input) t < c.capacity →
      (runCircuit c input (t+c.bramLatency)).dout = 0) := by
  have h := Memory.accepted_read_contract (ramParams c) (validStream input) (fun k => (input k).din) t service
  refine ⟨h.1,h.2.1,?_⟩
  intro ht
  have hn : (runCircuit c input (t+c.bramLatency)).dataEvent = none := h.2.1.mpr ht
  rw [physical_data,hn]; rfl

theorem marked_unique (c : Config) (input : Nat → Input c) (t u n : Nat)
    (ht : (runCircuit c input t).dvOut = true) (hu : (runCircuit c input u).dvOut = true)
    (a : (runCircuit c input t).dataEvent.map Prod.fst = some n)
    (b : (runCircuit c input u).dataEvent.map Prod.fst = some n) : t = u := by
  rw [valid_output] at ht hu
  split at ht <;> try contradiction
  split at hu <;> try contradiction
  obtain ⟨⟨k,x⟩,hk,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨⟨j,y⟩,hj,he⟩ := Option.map_eq_some_iff.mp b
  change j = k at he
  subst j
  have ta := ((complete_contract c input t).data_history k x).mp hk
  have ub := ((complete_contract c input u).data_history k y).mp hj
  by_cases h : t < u
  · have := Memory.accepted_strict (validStream input) (i := t-c.bramLatency)
      (j := u-c.bramLatency) ht (by omega)
    omega
  by_cases g : u < t
  · have := Memory.accepted_strict (validStream input) (i := u-c.bramLatency)
      (j := t-c.bramLatency) hu (by omega)
    omega
  omega

theorem product_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.latency)).productEvent =
      some (n, productPair c (input n).din (input n).coeffs) := by
  rw [product_events, ite_eq_left (by omega)]
  simp

theorem product_identity (c : Config) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c input t).productEvent.map Prod.fst = some n ↔ t = n + c.latency := by
  rw [(complete_contract c input t).local_identity]
  by_cases h : c.latency ≤ t
  · simp only [ite_eq_left h, Option.some.injEq]
    omega
  · simp only [ite_eq_right h]
    constructor
    · intro hn; cases hn
    · intro ht; exact False.elim (h (by omega))

theorem product_no_duplication (c : Config) (input : Nat → Input c) (t u n : Nat)
    (ht : (runCircuit c input t).productEvent.map Prod.fst = some n)
    (hu : (runCircuit c input u).productEvent.map Prod.fst = some n) : t = u := by
  have := (product_identity c input t n).mp ht
  have := (product_identity c input u n).mp hu
  omega

theorem product_order (c : Config) (input : Nat → Input c) (n m : Nat) (h : n < m) :
    (runCircuit c input (n + c.latency)).productEvent.map Prod.fst = some n ∧
    (runCircuit c input (m + c.latency)).productEvent.map Prod.fst = some m ∧
    n + c.latency < m + c.latency := by
  simp only [product_delivery, Option.map_some]
  exact ⟨True.intro, True.intro, by omega⟩

theorem sync_delivery (c : Config) (input : Nat → Input c) (n : Nat)
    (h : ∀ t, (input t).dvin = true) :
    (runCircuit c input (n+c.capacity)).syncOut = (input n).sync := by
  have he : validStream input = fun _ => true := funext h
  rw [sync_output,markerStream,he,Sync.dense_output,Sync.delayed,ite_eq_left (by omega),Nat.add_sub_cancel]

theorem execute_prefix (c : Config) (a b : Nat → Input c) (t : Nat)
    (h : ∀ k, k < t → a k = b k) : execute c a t = execute c b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [execute,execute,ih (fun k hk => h k (by omega)),h t (by omega)]

theorem input_prefix (c : Config) (a b : Nat → Input c) (t : Nat)
    (h : ∀ k, k ≤ t → a k = b k) : runCircuit c a t = runCircuit c b t := by
  rw [← recursive_execution,← recursive_execution,execute_prefix c a b t
    (fun k hk => h k (by omega)),h t (by omega)]

def run (c : Config) (input : Nat → Input c) (length : Nat) : List (Output c) :=
  (List.range length).map (runCircuit c input)

theorem run_length (c : Config) (input : Nat → Input c) (n : Nat) :
    (run c input n).length = n := by simp [run]

theorem run_contract (c : Config) (input : Nat → Input c) (n t : Nat) (ht : t < n) :
    Specification c input t ((run c input n)[t]'(by simpa [run] using ht)) := by
  simpa [run] using complete_contract c input t

def productiveInput (c : Config) (din : BitVec c.dinWidth)
    (coeff : BitVec c.coeffBusWidth) (prior : BitVec c.tapsWidth) (pulse : Nat) : Nat → Input c :=
  fun t => ⟨din, decide (t = pulse), coeff, true, prior⟩

theorem productive_witness (c : Config) (din : BitVec c.dinWidth)
    (coeff : BitVec c.coeffBusWidth) (prior : BitVec c.tapsWidth) (n : Nat) :
    (runCircuit c (productiveInput c din coeff prior n)
      (n + c.capacity + c.bramLatency)).dout = din ∧
    (runCircuit c (productiveInput c din coeff prior n)
      (n + c.capacity + c.bramLatency)).dvOut = true ∧
    (runCircuit c (productiveInput c din coeff prior n) (n + c.capacity)).syncOut = true ∧
    (runCircuit c (productiveInput c din coeff prior n) (n + c.latency)).productEvent =
      some (n, productPair c din coeff) := by
  let xs := productiveInput c din coeff prior n
  have hd := marked_delivery c xs n (n+c.capacity) rfl rfl (by
    change Memory.accepted (fun _ => true) _ = Memory.accepted (fun _ => true) _ + _
    rw [Memory.accepted_dense,Memory.accepted_dense])
  refine ⟨hd.1,hd.2,?_,product_delivery c _ n⟩
  rw [sync_delivery c _ n (fun _ => rfl)]
  simp [productiveInput]

end CasperLean.TapAsync

namespace CasperLean.TapAsync.Mask

/-- Editor inputs at the parent and at the embedded split_data mask.
Physical interface widths and the evaluated mask fields referenced by
expressions in the diagram are supplied by the caller. -/
structure Editor where
  parent : String
  maskType : String
  ws : Workspace
  library : Bool
  cache : Saved
  prior : Graph
  legacy : Option (String × String)
  splitMask : String
  splitCache : Saved
  splitWidth : Value
  ports : RawConfig
  search : String → List (String × Nat)
  matchesSource : String → Bool
  force : Bool

def guard (xs : Args) :=
  validate (getVar "total_taps" (withDefaults xs)) (getVar "this_tap" (withDefaults xs))

def flag (v : Value) := decide (v = chars "on")

def resolved (ctx : Editor) (args : Args) (i t : Nat) : Option RawConfig := do
  let read := fun name => getVar name (withDefaults args)
  let p ← integer (read "pfb_bits")
  let s ← integer (read "simul_bits")
  let b ← integer (read "bram_latency")
  let w ← integer ctx.splitWidth
  return {ctx.ports with
          thisTap := i, totalTaps := t, dataWidth := w,
          pfbBits := p, simulBits := s, bramLatency := b,
          useHDL := flag (read "use_hdl"), useEmbedded := flag (read "use_embedded"),
          debugMode := flag (read "debug_mode")}

def splitKey (ctx : Editor) (r : RawConfig) :=
  busKey ctx.splitWidth (num (if r.debugMode then 0 else r.dataWidth-1))
    (num (if r.debugMode then 0 else 1))

def splitValid (v : Value) : Bool :=
  cls v != "logical" && (integer v).any fun w => decide (0 < w ∧ 2*w ≤ 9007199254740992)

inductive SplitAction where
  | wrongMask
  | error
  | retain (old : Drawing)
  | rebuild (beforeDelete : Saved) (new : Drawing) (afterSave : Saved)

def splitInit (hash : Hash) (ctx : Editor) (r : RawConfig) : SplitAction :=
  let xs := splitKey ctx r
  if ctx.splitMask != "bus_expand" then .wrongMask
  else if !splitValid ctx.splitWidth then .error
  else if sameStateExact hash ctx.splitCache xs then .retain ctx.prior.split
  else .rebuild (invalidate ctx.splitCache) (splitDrawing r.dataWidth.toNat r.debugMode)
      (saveState hash ctx.library xs)

theorem split_validation (hash : Hash) (ctx : Editor) (r : RawConfig)
    (mask : ctx.splitMask = "bus_expand") (bad : splitValid ctx.splitWidth = false) :
    splitInit hash ctx r = .error := by simp [splitInit,mask,bad]

theorem split_limits :
    splitValid (num 4503599627370496) = true ∧ splitValid (num 4503599627370497) = false ∧
    splitValid (scalar "logical" 1) = false ∧ splitValid (num 0) = false ∧
    splitValid (num (-1)) = false ∧ splitValid nan = false := by decide +kernel

theorem child_lifecycle (hash : Hash) (ctx : Editor) (r : RawConfig)
    (mask : ctx.splitMask = "bus_expand") (valid : splitValid ctx.splitWidth = true) :
    splitInit hash ctx r =
    if sameStateExact hash ctx.splitCache (splitKey ctx r) then .retain ctx.prior.split
    else .rebuild (invalidate ctx.splitCache) (splitDrawing r.dataWidth.toNat r.debugMode)
      (saveState hash ctx.library (splitKey ctx r)) := by simp [splitInit,mask,valid]

def obsolete (r : RawConfig) : List String :=
  let d := 2^(r.pfbBits-r.simulBits).toNat
  let b := r.bramLatency.toNat
  ["sync_fill_one","sync_fill","sync_enable","accepted_sync_delay","accepted_sync",
   "held_data","held_coeff","read_filled","read_valid","product_valid","held_product",
   "sync_read_delay","shallow_sync"] ++
  (if r.thisTap = 1 then [] else ["sync_request","sync_pending","input_sync"]) ++
  (if d > b then [] else ["sync_history","sync_read"]) ++
  (if d < b then ["sync_ram_delay"] else []) ++
  if 1 < r.thisTap then [] else ["tapcat","taps_in"]

def reuseNames (r : RawConfig) : List String :=
  let d := 2^(r.pfbBits-r.simulBits).toNat
  let b := r.bramLatency.toNat
  (if r.thisTap = 1 then ["sync_request","sync_pending","input_sync"] else []) ++
  (if d > b then ["sync_history","sync_read"] else []) ++
  (if d < b then [] else ["sync_ram_delay"]) ++
  if 1 < r.thisTap then ["taps_in","tapcat"] else []

def actions (ctx : Editor) (r : RawConfig) :=
  (reuseNames r).map fun name =>
    (name,reuse ctx.parent name (ctx.search name) (ctx.matchesSource name) ctx.force)

def unexpected (ctx : Editor) :=
  ctx.legacy.any fun (p,m) => p != ctx.parent || m != "sync_delay"

inductive Result where
  | wrongMask
  | rejected (why : Guard)
  | evaluationError
  | cached (old : Graph)
  | unexpectedChild
  | unresolved
  | multiple
  | childError
  | drawn (removed : List String) (edits : List (String × Action)) (graph : Graph)
      (child : SplitAction) (saved : Saved)

def commitDraw (hash : Hash) (ctx : Editor) (args : Args) (r : RawConfig)
    (child : SplitAction) (actual : Drawing) : Result :=
  .drawn ((if ctx.legacy.isSome then ["sync_delay"] else []) ++ obsolete r)
    (actions ctx r) {sourceGraph r with split := actual} child
    (saveState hash ctx.library (withDefaults args))

def redraw (hash : Hash) (ctx : Editor) (args : Args) (i t : Nat) : Result :=
  if unexpected ctx then .unexpectedChild
  else match resolved ctx args i t with
  | none => .unresolved
  | some r =>
    if (actions ctx r).any (fun p => p.2 == .multiple) then .multiple
    else
      let child := splitInit hash ctx r
      match child with
      | .retain drawing | .rebuild _ drawing _ => commitDraw hash ctx args r child drawing
      | _ => .childError

def dispatch (hash : Hash) (ctx : Editor) (args : Args) (i t : Nat) : Result :=
  let key := withDefaults args
  if !emptyOK ctx.ws key then .evaluationError
  else if sameState hash ctx.cache key then .cached ctx.prior
  else redraw hash ctx args i t

def initializeTap (hash : Hash) (ctx : Editor) (xs : Args) : Result :=
  if ctx.maskType != "tap_async" then .wrongMask
  else match guard xs with
    | .ok i t =>
      match completeGeometry ctx.ws xs with
      | none => .evaluationError
      | some args => dispatch hash ctx args i t
    | why => .rejected why

theorem validation_before_cache (hash : Hash) (ctx : Editor) (xs : Args)
    (mask : ctx.maskType = "tap_async") (bad : ∀ i t, guard xs ≠ .ok i t) :
    initializeTap hash ctx xs = .rejected (guard xs) := by
  cases h : guard xs <;> simp [initializeTap,mask,h]
  exact False.elim (bad _ _ h)

theorem typed_dispatch (hash : Hash) (ctx : Editor) (xs : Args) (i t : Nat)
    (mask : ctx.maskType = "tap_async") (ok : guard xs = .ok i t) :
    initializeTap hash ctx xs =
      match completeGeometry ctx.ws xs with
      | none => .evaluationError
      | some args =>
        if emptyOK ctx.ws (withDefaults args) = false then .evaluationError
        else if sameState hash ctx.cache (withDefaults args) then .cached ctx.prior
        else redraw hash ctx args i t := by
  simp [initializeTap,mask,ok,dispatch]

theorem cache_hit (hash : Hash) (ctx : Editor) (xs args : Args) (i t : Nat)
    (mask : ctx.maskType = "tap_async") (ok : guard xs = .ok i t)
    (geo : completeGeometry ctx.ws xs = some args) (valid : emptyOK ctx.ws (withDefaults args) = true)
    (saved : ctx.cache = saveState hash false (withDefaults args)) :
    initializeTap hash ctx xs = .cached ctx.prior := by
  rw [typed_dispatch hash ctx xs i t mask ok,geo]
  simp only [valid,saved,(save_contract hash (withDefaults args)).2.2.2]
  rfl

theorem collision_redraw (hash : Hash) (ctx : Editor) (xs args old : Args) (i t : Nat)
    (mask : ctx.maskType = "tap_async") (ok : guard xs = .ok i t)
    (geo : completeGeometry ctx.ws xs = some args) (valid : emptyOK ctx.ws (withDefaults args) = true)
    (saved : ctx.cache = saveState hash false old)
    (changed : canonical true (encode old) ≠ canonical true (encode (withDefaults args))) :
    initializeTap hash ctx xs = redraw hash ctx args i t := by
  rw [typed_dispatch hash ctx xs i t mask ok,geo]
  simp only [valid,saved,(collision_miss hash old (withDefaults args) changed).1]
  rfl

theorem redraw_contract (hash : Hash) (ctx : Editor) (args : Args) (i t : Nat)
    (r : RawConfig) (safe : unexpected ctx = false)
    (hr : resolved ctx args i t = some r)
    (unique : (actions ctx r).any (fun p => p.2 == .multiple) = false)
    (mask : ctx.splitMask = "bus_expand") (valid : splitValid ctx.splitWidth = true) :
    redraw hash ctx args i t =
      let xs := splitKey ctx r
      if sameStateExact hash ctx.splitCache xs then
        commitDraw hash ctx args r (.retain ctx.prior.split) ctx.prior.split
      else commitDraw hash ctx args r
        (.rebuild (invalidate ctx.splitCache) (splitDrawing r.dataWidth.toNat r.debugMode)
          (saveState hash ctx.library xs)) (splitDrawing r.dataWidth.toNat r.debugMode) := by
  simp only [redraw,safe,hr,unique,child_lifecycle hash ctx r mask valid,Bool.false_eq_true,↓reduceIte]
  cases h : sameStateExact hash ctx.splitCache (splitKey ctx r) <;> rfl

theorem draw_graph (hash : Hash) (ctx : Editor) (args : Args) (c : Config) (child : SplitAction) :
    commitDraw hash ctx args c.raw child (splitDrawing c.dataWidth c.raw.debugMode) =
      .drawn ((if ctx.legacy.isSome then ["sync_delay"] else []) ++ obsolete c.raw) (actions ctx c.raw)
        (sourceGraph c.raw) child (saveState hash ctx.library (withDefaults args)) ∧
      compileGraph (sourceGraph c.raw) = some c := ⟨rfl,compile_source c⟩

theorem guard_examples :
    guard libraryArgs = .ok 1 2 ∧ guard [] = .invalidTotal ∧
    guard [("total_taps",num 2),("this_tap",num (-1))] = .invalidTap ∧
    guard [("total_taps",num 2),("this_tap",num 0),("this_tap",num 1)] = .invalidTap ∧
    guard [("total_taps",num 2),("this_tap",num 2)] = .endpoint := by decide +kernel

end CasperLean.TapAsync.Mask

namespace CasperLean.TapAsync.Mask

theorem resolve_fields (ctx : Editor) (args : Args) (i t : Nat) (p s b w : Int)
    (hp : integer (getVar "pfb_bits" (withDefaults args)) = some p)
    (hs : integer (getVar "simul_bits" (withDefaults args)) = some s)
    (hb : integer (getVar "bram_latency" (withDefaults args)) = some b)
    (hw : integer ctx.splitWidth = some w) :
    resolved ctx args i t = some {ctx.ports with
      thisTap := i, totalTaps := t, dataWidth := w, pfbBits := p, simulBits := s, bramLatency := b,
      useHDL := decide (getVar "use_hdl" (withDefaults args) = chars "on"),
      useEmbedded := decide (getVar "use_embedded" (withDefaults args) = chars "on"),
      debugMode := decide (getVar "debug_mode" (withDefaults args) = chars "on")} := by
  simp [resolved,hp,hs,hb,hw,flag]

theorem wrong_mask_first (hash : Hash) (ctx : Editor) (args : Args) (h : ctx.maskType ≠ "tap_async") :
    initializeTap hash ctx args = .wrongMask := by simp [initializeTap,h]

theorem guarded_legacy (hash : Hash) (ctx : Editor) (args : Args) (i t : Nat) (p m : String)
    (hit : ctx.legacy = some (p,m)) (bad : p ≠ ctx.parent ∨ m ≠ "sync_delay") :
    redraw hash ctx args i t = .unexpectedChild := by simp [redraw,unexpected,hit,bad]

theorem removal_inventory (r : RawConfig) :
    obsolete r =
      ["sync_fill_one","sync_fill","sync_enable","accepted_sync_delay","accepted_sync",
       "held_data","held_coeff","read_filled","read_valid","product_valid","held_product",
       "sync_read_delay","shallow_sync"] ++
      (if r.thisTap = 1 then [] else ["sync_request","sync_pending","input_sync"]) ++
      (if r.bramLatency.toNat < 2^(r.pfbBits-r.simulBits).toNat then [] else ["sync_history","sync_read"]) ++
      (if 2^(r.pfbBits-r.simulBits).toNat < r.bramLatency.toNat then ["sync_ram_delay"] else []) ++
      (if 1 < r.thisTap then [] else ["tapcat","taps_in"]) := rfl

theorem edit_inventory (ctx : Editor) (c : Config) :
    actions ctx c.raw =
      ((if c.raw.thisTap = 1 then ["sync_request","sync_pending","input_sync"] else []) ++
       (if c.bramLatency < c.capacity then ["sync_history","sync_read"] else []) ++
       (if c.capacity < c.bramLatency then [] else ["sync_ram_delay"]) ++
       (if 1 < c.raw.thisTap then ["taps_in","tapcat"] else [])).map
       (fun n => (n,reuse ctx.parent n (ctx.search n) (ctx.matchesSource n) ctx.force)) := rfl

theorem callback_guards (i p c t w m b s f h u a debug : Value) :
    guard (callbackArgs i p c t w m b s f h u a debug) = validate t i := by
  have step (name : String) (v : Value) (xs : Args) (key : String) :
      (scan (chars key) (entries ((name,v)::xs))).1 =
        if chars name = chars key then some v else (scan (chars key) (entries xs)).1 := by
    cases v <;> rfl
  have direct (name : String) (xs : Args) (v : Value)
      (h : (scan (chars name) (entries xs)).1 = some v) : getVar name xs = v := by
    unfold getVar; simp only [h]; rfl
  unfold guard
  congr 1
  · apply direct
    rw [withDefaults,callbackArgs,step,ite_eq_right (by decide +kernel),
      step,ite_eq_right (by decide +kernel),step,ite_eq_right (by decide +kernel),
      step,ite_eq_right (by decide +kernel),step,ite_eq_left rfl]
  · apply direct
    rw [withDefaults,callbackArgs,step,ite_eq_right (by decide +kernel),step,ite_eq_left rfl]

/-- A correct redraw and compilation are connected even on a child cache hit.
The retained child is checked, never silently replaced by an ideal one. -/
theorem stale_split_rejected (c : Config) (old : Drawing)
    (stale : old ≠ splitDrawing c.dataWidth c.raw.debugMode) :
    compileGraph {sourceGraph c.raw with split := old} = none := by
  apply reject_any_edit
  intro h
  exact stale (congrArg Graph.split h)

theorem split_key (ctx : Editor) (r : RawConfig) :
    splitKey ctx r = busKey ctx.splitWidth
      (num (if r.debugMode then 0 else r.dataWidth-1))
      (num (if r.debugMode then 0 else 1)) := rfl

/-- On a cold start, pass the validated indices all the way to the new graph.
Both versionless records miss, including at a hash collision. -/
theorem initialize_compiles (hash : Hash) (ctx : Editor) (xs args : Args) (i t : Nat)
    (c : Config) (mask : ctx.maskType = "tap_async") (ok : guard xs = .ok i t)
    (geometry : completeGeometry ctx.ws xs = some args)
    (checked : emptyOK ctx.ws (withDefaults args) = true)
    (parent : ctx.cache.version = none) (safe : unexpected ctx = false)
    (resolvedArgs : resolved ctx args i t = some c.raw)
    (unique : (actions ctx c.raw).any (fun p => p.2 == .multiple) = false)
    (child : ctx.splitMask = "bus_expand") (valid : splitValid ctx.splitWidth = true)
    (version : ctx.splitCache.version = none) :
    initializeTap hash ctx xs =
      .drawn ((if ctx.legacy.isSome then ["sync_delay"] else []) ++ obsolete c.raw) (actions ctx c.raw)
        (sourceGraph c.raw)
        (.rebuild (invalidate ctx.splitCache) (splitDrawing c.dataWidth c.raw.debugMode)
          (saveState hash ctx.library (splitKey ctx c.raw)))
        (saveState hash ctx.library (withDefaults args)) ∧
      compileGraph (sourceGraph c.raw) = some c := by
  rw [typed_dispatch hash ctx xs i t mask ok,geometry]
  simp only [checked,legacy_miss hash ctx.cache _ parent, Bool.false_eq_true,↓reduceIte]
  rw [redraw_contract hash ctx args i t c.raw safe resolvedArgs unique child valid]
  have miss : sameStateExact hash ctx.splitCache (splitKey ctx c.raw) = false := by
    simp [sameStateExact,legacy_miss hash ctx.splitCache _ version]
  simp only [miss,Bool.false_eq_true,↓reduceIte]
  exact draw_graph hash ctx args c _

theorem retained_drawing (hash : Hash) (ctx : Editor) (args : Args) (c : Config) :
    commitDraw hash ctx args c.raw (.retain ctx.prior.split) ctx.prior.split =
      .drawn ((if ctx.legacy.isSome then ["sync_delay"] else []) ++ obsolete c.raw)
        (actions ctx c.raw) {sourceGraph c.raw with split := ctx.prior.split}
        (.retain ctx.prior.split) (saveState hash ctx.library (withDefaults args)) := rfl

end CasperLean.TapAsync.Mask

namespace CasperLean.TapAsync
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  Casper.Simulink.join (Casper.Simulink.join (single (packed c.dinWidth)) (single (packed c.coeffBusWidth)))
    (Casper.Simulink.join (single flagTy) (bus (Fin c.interior.toNat) (packed c.tapsWidth)))

def outputs (c : Config) : Ports :=
  Casper.Simulink.join (Casper.Simulink.join (single (packed c.dinWidth)) (single (packed c.coeffOutWidth)))
    (Casper.Simulink.join (single flagTy) (single (packed ((c.productWidth + c.productWidth) + c.tapsWidth))))

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input c :=
  ⟨(x t).data (.inl (.inl ())), (x t).sync, (x t).data (.inl (.inr ())),
   ((x t).data (.inr (.inl ()))).getLsbD 0,
   if h : 0 < c.interior.toNat then (x t).data (.inr (.inr ⟨0, h⟩)) else 0⟩

def decode (c : Config) (y : Output c) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (Casper.Simulink.sumCase (fun _ => y.dout) (fun _ => y.coeffOut))
    (Casper.Simulink.sumCase (fun _ => BitVec.ofBool y.dvOut) (fun _ => y.tapsOut)), y.syncOut⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (runCircuit c (encode c x) t)⟩

/-- The marker stream depends on accepted samples and can coalesce requests. -/
theorem spec (c : Config) (x : Stream (inputs c)) (t : Nat) :
    ∃ y, (block c).run x t = decode c y ∧ Specification c (encode c x) t y :=
  ⟨_, rfl, complete_contract c (encode c x) t⟩

end Simulink
end CasperLean.TapAsync
