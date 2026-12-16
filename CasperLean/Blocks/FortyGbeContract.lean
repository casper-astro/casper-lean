import CasperLean.Blocks.FortyGbe

namespace Casper.Blocks.FortyGbe

/-- The independent outgoing contract is the literal source port assignment:
valid is all four lane bits or no lane bits, and every other wire is unchanged. -/
def txSpec (i : PublicInput) : TxGatewayOutput where
  rst := i.rst
  txData := i.txData
  txValid := if i.txValid then 15 else 0
  txDestIp := i.txDestIp
  txDestPort := i.txDestPort
  txEof := i.txEof
  rxAck := i.rxAck
  rxOverrunAck := i.rxOverrunAck

/-- The public receive interface retains every data/metadata bit. Its single
valid bit records whether at least one of the four incoming lane bits is set. -/
def receiveSpec (g : GatewayInput) : PublicOutput where
  ledUp := g.ledUp
  ledRx := g.ledRx
  ledTx := g.ledTx
  txAfull := g.txAfull
  txOverflow := g.txOverflow
  rxData := g.rxData
  rxValid := g.rxValid != 0
  rxSourceIp := g.rxSourceIp
  rxSourcePort := g.rxSourcePort
  rxEof := g.rxEof
  rxBadFrame := g.rxBadFrame
  rxOverrun := g.rxOverrun
  rxDestIp := g.rxDestIp
  rxDestPort := g.rxDestPort

/-- Independent history indexing; no register interpreter, runRx or decodeRx is
called here. The startup samples are the chosen resolved zero initialization. -/
def rxSpec (d : Nat) (u : Nat → GatewayInput) (t : Nat) : PublicOutput :=
  if d ≤ t then receiveSpec (u (t-d)) else outputZero

def traceSpec (d : Nat) (input : Nat → PublicInput) (gateway : Nat → GatewayInput)
    (n : Nat) : List (TxGatewayOutput × PublicOutput) :=
  (List.range n).map fun t => (txSpec (input t), rxSpec d gateway t)

theorem replicate_valid (b : Bool) : replicateValid b = if b then 15 else 0 := by
  cases b <;> rfl

theorem replicate_lane (b : Bool) (lane : Fin 4) :
    (replicateValid b).getLsbD lane.val = b := by
  rcases lane with ⟨k,hk⟩
  show (replicateValid b).getLsbD k = b
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;> cases b <;> decide

theorem reduce_valid_nonzero : ∀ v : BitVec 4, reduceValid v = (v != 0) := by
  decide

theorem decode_refinement (g : GatewayInput) : decodeRx g = receiveSpec g := by
  simp only [decodeRx, receiveSpec, reduce_valid_nonzero]

theorem decode_zero : decodeRx gatewayZero = outputZero := by rfl

theorem receive_zero : receiveSpec gatewayZero = outputZero := by rfl

theorem tx_contract (i : PublicInput) : runTx i = txSpec i := by
  simp only [runTx, txSpec, replicate_valid]

theorem runTx_refines (i : PublicInput) : runTx i = txSpec i := tx_contract i

/-- Every public receive output, including all status flags, addresses and
ports, comes from the same input clock. The statement includes latency zero,
startup and every arbitrary unbounded gateway history. -/
theorem rx_contract (d : Nat) (u : Nat → GatewayInput) (t : Nat) :
    runRx d u t = rxSpec d u t := by
  rw [runRx, pipelineValue, Casper.SoftwareRegister.delay_history]
  by_cases h : d ≤ t
  · simp only [h, ↓reduceIte, rxSpec, decode_refinement]
  · simp only [h, ↓reduceIte, rxSpec, decode_zero]

theorem runRx_refines (d : Nat) (u : Nat → GatewayInput) (t : Nat) :
    runRx d u t = rxSpec d u t := rx_contract d u t

/-- The principal datapath result connects the register interpreter and lane
logic to an independently defined public history contract on every clock. -/
theorem datapath_contract (d : Nat) (input : Nat → PublicInput)
    (gateway : Nat → GatewayInput) (t : Nat) :
    runAt d input gateway t = (txSpec (input t), rxSpec d gateway t) := by
  simp only [runAt, tx_contract, rx_contract]

theorem datapath_prefix (d : Nat) (input : Nat → PublicInput)
    (gateway : Nat → GatewayInput) (n : Nat) :
    runTrace d input gateway n = traceSpec d input gateway n := by
  unfold runTrace traceSpec
  apply List.map_congr_left
  intro t _
  exact datapath_contract d input gateway t

/-- All represented pipeline state, not only the final output, is indexed by
the exact contributing gateway clock. Registers are updated unconditionally. -/
theorem pipeline_state_history (u : Nat → GatewayInput) (t j : Nat) :
    pipelineCell u t j = if j < t then u (t-(j+1)) else gatewayZero :=
  Casper.SoftwareRegister.registerState_history gatewayZero u t j

theorem pipeline_state_initial (u : Nat → GatewayInput) (j : Nat) :
    pipelineCell u 0 j = gatewayZero := rfl

theorem pipeline_state_shift (u : Nat → GatewayInput) (t j : Nat) :
    pipelineCell u (t+1) (j+1) = pipelineCell u t j := rfl

theorem rx_zero_delay (u : Nat → GatewayInput) (t : Nat) :
    runRx 0 u t = receiveSpec (u t) := by
  simp [rx_contract, rxSpec]

theorem rx_startup (d : Nat) (u : Nat → GatewayInput) (t : Nat) (h : t < d) :
    runRx d u t = outputZero := by
  simp [rx_contract, rxSpec, show ¬ d ≤ t by omega]

theorem rx_delivery (d : Nat) (u : Nat → GatewayInput) (k : Nat) :
    runRx d u (k+d) = receiveSpec (u k) := by
  simp [rx_contract, rxSpec]

/-- No current TX control, reset or acknowledgement is consulted by the RX
pipelines. An external core may react to those signals; this theorem concerns
the wrapper with the gateway history fixed. -/
theorem rx_controls_independent (d : Nat) (input other : Nat → PublicInput)
    (gateway : Nat → GatewayInput) (t : Nat) :
    (runAt d input gateway t).2 = (runAt d other gateway t).2 := rfl

theorem tx_controls_forwarded (i : PublicInput) :
    (runTx i).rst = i.rst ∧
    (runTx i).rxAck = i.rxAck ∧
    (runTx i).rxOverrunAck = i.rxOverrunAck ∧
    (runTx i).txEof = i.txEof := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem tx_debug_reset_independent (i : PublicInput) (b : Bool) :
    runTx {i with debugRst := b} = runTx i := rfl

/-- The outgoing fabric wires have no dependency on incoming almost-full,
overflow or any other status. The upstream client/core handshake is external. -/
theorem tx_backpressure_independent (d : Nat) (input : Nat → PublicInput)
    (gateway other : Nat → GatewayInput) (t : Nat) :
    (runAt d input gateway t).1 = (runAt d input other t).1 := rfl

theorem rx_prefix_causality (d : Nat) (u v : Nat → GatewayInput)
    (n : Nat) (same : ∀ k, k < n → u k = v k) (t : Nat) (ht : t < n) :
    runRx d u t = runRx d v t := by
  unfold runRx pipelineValue
  rw [Casper.SoftwareRegister.delay_prefix d gatewayZero u v n same t ht]

theorem datapath_prefix_causality (d : Nat) (input otherInput : Nat → PublicInput)
    (gateway otherGateway : Nat → GatewayInput) (n : Nat)
    (sameInput : ∀ k, k < n → input k = otherInput k)
    (sameGateway : ∀ k, k < n → gateway k = otherGateway k) :
    runTrace d input gateway n = runTrace d otherInput otherGateway n := by
  unfold runTrace
  apply List.map_congr_left
  intro t ht
  have htn : t < n := List.mem_range.mp ht
  unfold runAt
  rw [sameInput t htn,rx_prefix_causality d gateway otherGateway n sameGateway t htn]

/-- Constant-zero simulation drivers cannot model network receive traffic. -/
theorem simulation_zero (d t : Nat) :
    runRx d (fun _ => gatewayZero) t = outputZero := by
  rw [rx_contract]
  simp [rxSpec, receive_zero]

theorem simulation_interface (d : Nat) (input : Nat → PublicInput) (t : Nat) :
    runAt d input (fun _ => gatewayZero) t = (txSpec (input t),outputZero) := by
  simp only [runAt,tx_contract,simulation_zero]

theorem origin_history (d t : Nat) :
    rxOrigin d t = if d ≤ t then some (t-d) else none :=
  Casper.SoftwareRegister.delay_history d none (fun k => some k) t

theorem origin_delivery (d k : Nat) : rxOrigin d (k+d) = some k := by
  simp [origin_history]

/-- An identity can occur at exactly one output clock. This remains useful
when all packet data values happen to be equal. -/
theorem origin_exact (d t k : Nat) : rxOrigin d t = some k ↔ t = k+d := by
  constructor
  · intro h
    rw [origin_history] at h
    split at h
    · have hk := Option.some.inj h
      omega
    · cases h
  · intro h
    subst t
    exact origin_delivery d k

theorem rx_event_delivery (d : Nat) (u : Nat → GatewayInput) (k : Nat) :
    rxEvent d u (k+d) =
      if (u k).rxValid != 0 then some ⟨k,receiveSpec (u k)⟩ else none := by
  simp only [rxEvent, origin_delivery, rx_delivery, Option.bind_some, receiveSpec]

theorem rx_event_origin (d : Nat) (u : Nat → GatewayInput)
    (t k : Nat) (o : PublicOutput) (event : rxEvent d u t = some ⟨k,o⟩) :
    rxOrigin d t = some k := by
  unfold rxEvent at event
  cases ho : rxOrigin d t with
  | none => simp only [ho,Option.bind_none] at event; cases event
  | some j =>
    simp only [ho,Option.bind_some] at event
    split at event
    · have hk := congrArg RxEvent.origin (Option.some.inj event)
      exact congrArg some hk
    · cases event

theorem rx_event_exact (d : Nat) (u : Nat → GatewayInput)
    (t k : Nat) (o : PublicOutput) :
    rxEvent d u t = some ⟨k,o⟩ ↔
      t = k+d ∧ (u k).rxValid ≠ 0 ∧ o = receiveSpec (u k) := by
  constructor
  · intro event
    have ht := (origin_exact d t k).1 (rx_event_origin d u t k o event)
    subst t
    rw [rx_event_delivery] at event
    split at event
    next valid =>
      have hn : (u k).rxValid ≠ 0 := by simpa using valid
      have ho := congrArg RxEvent.output (Option.some.inj event)
      exact ⟨rfl,hn,ho.symm⟩
    next invalid => cases event
  · rintro ⟨rfl,valid,rfl⟩
    have hv : ((u k).rxValid != 0) = true := by simpa using valid
    rw [rx_event_delivery, ite_cond_eq_true _ _ (eq_true hv)]

theorem rx_no_loss (d : Nat) (u : Nat → GatewayInput) (k : Nat)
    (valid : (u k).rxValid ≠ 0) :
    rxEvent d u (k+d) = some ⟨k,receiveSpec (u k)⟩ :=
  (rx_event_exact d u (k+d) k (receiveSpec (u k))).2 ⟨rfl,valid,rfl⟩

theorem rx_no_duplication (d : Nat) (u : Nat → GatewayInput)
    (s t k : Nat) (a b : PublicOutput)
    (first : rxEvent d u s = some ⟨k,a⟩)
    (second : rxEvent d u t = some ⟨k,b⟩) : s = t ∧ a = b := by
  obtain ⟨hs,_,ha⟩ := (rx_event_exact d u s k a).1 first
  obtain ⟨ht,_,hb⟩ := (rx_event_exact d u t k b).1 second
  exact ⟨hs.trans ht.symm,ha.trans hb.symm⟩

theorem rx_preserves_order (d : Nat) (u : Nat → GatewayInput)
    (s t j k : Nat) (a b : PublicOutput)
    (first : rxEvent d u s = some ⟨j,a⟩)
    (second : rxEvent d u t = some ⟨k,b⟩) : s < t ↔ j < k := by
  have hs := ((rx_event_exact d u s j a).1 first).1
  have ht := ((rx_event_exact d u t k b).1 second).1
  omega

theorem rx_progress (d : Nat) (u : Nat → GatewayInput) (k : Nat)
    (valid : (u k).rxValid ≠ 0) :
    ∃ t, t = k+d ∧ rxEvent d u t = some ⟨k,receiveSpec (u k)⟩ :=
  ⟨k+d,rfl,rx_no_loss d u k valid⟩

/-- A productive gateway history exists for every pipeline length and every
source clock. No reset-free, nonstalling or fairness premise is needed. -/
theorem rx_productive_witness (d k : Nat) :
    rxEvent d (fun _ => {gatewayZero with rxValid := 1}) (k+d) =
      some ⟨k,receiveSpec {gatewayZero with rxValid := 1}⟩ := by
  apply rx_no_loss
  decide

theorem tx_event_contract (input : Nat → PublicInput) (t : Nat) :
    txEvent input t =
      if (input t).txValid then some (t,txSpec (input t)) else none := by
  simp only [txEvent,tx_contract]

/-- The single public RX valid flag deliberately discards lane-mask identity:
two different partial masks are indistinguishable at this flag. -/
theorem partial_valid_witness :
    (1 : BitVec 4) ≠ 2 ∧ reduceValid 1 = true ∧ reduceValid 2 = true ∧
    reduceValid 0 = false ∧ reduceValid 15 = true := by
  decide

/-- Distinguishes exact pipeline latency from an immediate bypass, including
arbitrarily large positive pipeline depths. -/
theorem positive_latency_witness (d : Nat) :
    (runRx (d+1) (fun _ => {gatewayZero with rxValid := 1}) 0).rxValid = false ∧
    (runRx (d+1) (fun _ => {gatewayZero with rxValid := 1}) (d+1)).rxValid = true := by
  constructor
  · rw [rx_startup (d+1) _ 0 (by omega)]
    rfl
  · have delivery := rx_delivery (d+1) (fun _ => {gatewayZero with rxValid := 1}) 0
    simpa [receiveSpec] using congrArg PublicOutput.rxValid delivery

end Casper.Blocks.FortyGbe
