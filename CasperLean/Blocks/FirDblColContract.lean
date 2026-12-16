/-
  Resolved tap streams, multi-lane column composition and fixed tree geometry.
  Every theorem is parametric in explicit arithmetic/template resolution and
  arbitrary independent optional input histories.  No child-correctness premise
  appears: the accepted child's interpreter-to-contract theorem is applied.
-/
import CasperLean.Blocks.FirDblCol
import CasperLean.Blocks.FirDblColSource
import CasperLean.Core.Ports

namespace Casper.FirDblCol

theorem lift_forward_spec (inputs : Inputs) (pin : Casper.FirDblTap.Lane) (t : Nat) :
    (Casper.FirDblTap.forwardSpec (tapInputs inputs) pin t).map liftToken =
      forwardSpec inputs (parentLane pin) t := by
  by_cases ht : t = 0
  · simp [Casper.FirDblTap.forwardSpec, forwardSpec, ht]
  · cases hx : inputs (parentLane pin) (t - 1) <;>
      simp [Casper.FirDblTap.forwardSpec, forwardSpec, ht, tap_inputs_routed,
        hx, liftToken, liftEvent]

theorem lift_pair_spec_at (cfg : Config) (inputs : Inputs) (pair : Pair) (n : Nat) :
    (Casper.FirDblTap.pairSpecAt cfg (tapInputs inputs) (tapPair pair) n).map liftToken =
      pairAt cfg inputs pair n := by
  have hl : parentLane (Casper.FirDblTap.pairLeft (tapPair pair)) = pairLeft pair := by
    cases pair <;> rfl
  have hr : parentLane (Casper.FirDblTap.pairRight (tapPair pair)) = pairRight pair := by
    cases pair <;> rfl
  cases hx : inputs (pairLeft pair) n <;>
    cases hy : inputs (pairRight pair) n <;>
    simp [Casper.FirDblTap.pairSpecAt, pairAt, tap_inputs_routed, hl, hr,
      hx, hy, liftToken, liftEvent, pairValueSpec]

theorem lift_sum_spec (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat) :
    (Casper.FirDblTap.pairSpec cfg (tapInputs inputs) (tapPair pair) t).map liftToken =
      sumSpec cfg inputs pair t := by
  unfold Casper.FirDblTap.pairSpec sumSpec
  have hlatency : Casper.FirDblTap.totalLatency cfg = sumLatency cfg := rfl
  rw [hlatency]
  split
  · rename_i ht
    simp_all
  · rename_i ht
    exact lift_pair_spec_at cfg inputs pair (t - sumLatency cfg)

theorem lift_child_spec (cfg : Config) (inputs : Inputs) (port : OutputPort) (t : Nat) :
    (Casper.FirDblTap.specification cfg (tapInputs inputs) (tapPort port) t).map liftToken =
      specification cfg inputs port t := by
  cases port <;> simp only [tapPort, Casper.FirDblTap.specification, specification]
  · exact lift_forward_spec inputs .a t
  · exact lift_forward_spec inputs .b t
  · exact lift_forward_spec inputs .c t
  · exact lift_forward_spec inputs .d t
  · exact lift_sum_spec cfg inputs .real t
  · exact lift_sum_spec cfg inputs .imag t

/-- Principal contract.  The left side follows the parent source wires and
    child interpreter; the right side is the independent public input-index
    and arithmetic contract.  There are no assumptions on the input histories. -/
theorem complete_contract (cfg : Config) (inputs : Inputs) (port : OutputPort) (t : Nat) :
    execute cfg inputs port t = specification cfg inputs port t := by
  rw [execute_child_composition, Casper.FirDblTap.complete_contract]
  exact lift_child_spec cfg inputs port t

theorem public_contract (cfg : Config) (inputs : Inputs) (port : OutputPort) (t : Nat) :
    publicOutput cfg inputs port t =
      (specification cfg inputs port t).map Token.value := by
  rw [publicOutput, complete_contract]

theorem source_graph_contract (cfg : Config) (inputs : Inputs)
    (port : OutputPort) (t : Nat) :
    (Casper.FirDblTap.eval (tapInputs inputs)
      (Casper.FirDblTap.nodeExpr cfg
        (Casper.FirDblTap.outputNode (tapPort port))) t).map liftToken =
      specification cfg inputs port t := by
  rw [parent_child_graph_execution, complete_contract]

theorem forward_output_spec (cfg : Config) (inputs : Inputs) (port : InputPort) (t : Nat) :
    specification cfg inputs (forwardOutput port) t = forwardSpec inputs port t := by
  cases port <;> rfl

theorem pair_output_spec (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat) :
    specification cfg inputs (pairOutput pair) t = sumSpec cfg inputs pair t := by
  cases pair <;> rfl

theorem forward_latency (cfg : Config) (port : InputPort) :
    latency cfg (forwardOutput port) = 1 := by cases port <;> rfl

theorem pair_latency (cfg : Config) (pair : Pair) :
    latency cfg (pairOutput pair) = cfg.addLatency + cfg.multLatency := by
  cases pair <;> rfl

theorem forward_delivery (cfg : Config) (inputs : Inputs) (port : InputPort) (n : Nat) :
    execute cfg inputs (forwardOutput port) (n + 1) =
      (inputs port n).map (fun word => ⟨word,[⟨port,n⟩]⟩) := by
  rw [complete_contract, forward_output_spec]
  simp [forwardSpec]

theorem forward_initial (cfg : Config) (inputs : Inputs) (port : InputPort) :
    execute cfg inputs (forwardOutput port) 0 = none := by
  rw [complete_contract, forward_output_spec]
  rfl

/-- Both configurable stages may have zero length; no extra clock is inserted. -/
theorem sum_delivery (cfg : Config) (inputs : Inputs) (pair : Pair) (n : Nat) :
    execute cfg inputs (pairOutput pair) (n + sumLatency cfg) = pairAt cfg inputs pair n := by
  rw [complete_contract, pair_output_spec]
  have ht : ¬ n + sumLatency cfg < sumLatency cfg := by omega
  simp [sumSpec, ht]

theorem sum_startup (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat)
    (ht : t < sumLatency cfg) : execute cfg inputs (pairOutput pair) t = none := by
  rw [complete_contract, pair_output_spec]
  simp [sumSpec, ht]

/-- Present input-side operands suffice for delivery.  There is no fairness,
    output-ready, child-correctness, or current-output-clock input hypothesis. -/
theorem sum_productive (cfg : Config) (inputs : Inputs) (pair : Pair) (n : Nat)
    (x y : Word) (hx : inputs (pairLeft pair) n = some x)
    (hy : inputs (pairRight pair) n = some y) :
    execute cfg inputs (pairOutput pair) (n + sumLatency cfg) =
      some ⟨pairValueSpec cfg pair x y, [⟨pairLeft pair,n⟩,⟨pairRight pair,n⟩]⟩ := by
  rw [sum_delivery]
  simp [pairAt, hx, hy]

theorem sum_gap (cfg : Config) (inputs : Inputs) (pair : Pair) (n : Nat)
    (h : inputs (pairLeft pair) n = none ∨ inputs (pairRight pair) n = none) :
    execute cfg inputs (pairOutput pair) (n + sumLatency cfg) = none := by
  rw [sum_delivery]
  rcases h with h | h
  · simp [pairAt, h]
  · simp [pairAt, h]

theorem forward_origins (cfg : Config) (inputs : Inputs) (port : InputPort)
    (t : Nat) (token : Token)
    (h : execute cfg inputs (forwardOutput port) t = some token) :
    1 ≤ t ∧ token.origins = [⟨port,t-1⟩] := by
  rw [complete_contract, forward_output_spec] at h
  by_cases ht : t = 0
  · simp [forwardSpec, ht] at h
  · refine ⟨by omega, ?_⟩
    cases hx : inputs port (t - 1) with
    | none => simp [forwardSpec, ht, hx] at h
    | some word =>
      simp [forwardSpec, ht, hx] at h
      subst token
      rfl

theorem sum_origins (cfg : Config) (inputs : Inputs) (pair : Pair)
    (t : Nat) (token : Token)
    (h : execute cfg inputs (pairOutput pair) t = some token) :
    sumLatency cfg ≤ t ∧ token.origins =
      [⟨pairLeft pair,t-sumLatency cfg⟩,⟨pairRight pair,t-sumLatency cfg⟩] := by
  rw [complete_contract, pair_output_spec] at h
  by_cases ht : t < sumLatency cfg
  · simp [sumSpec, ht] at h
  · refine ⟨by omega, ?_⟩
    simp only [sumSpec, ite_eq_right ht] at h
    cases hx : inputs (pairLeft pair) (t - sumLatency cfg) <;>
      cases hy : inputs (pairRight pair) (t - sumLatency cfg) <;>
      simp [pairAt, hx, hy] at h
    subst token
    rfl

/-- Every public output retains its exact input-port and clock identities. -/
theorem output_origins (cfg : Config) (inputs : Inputs) (port : OutputPort)
    (t : Nat) (token : Token) (h : execute cfg inputs port t = some token) :
    latency cfg port ≤ t ∧
      token.origins = eventIdentity port (t - latency cfg port) := by
  cases port with
  | frontReal =>
    exact forward_origins cfg inputs .frontReal t token h
  | frontImag =>
    exact forward_origins cfg inputs .frontImag t token h
  | backReal =>
    exact forward_origins cfg inputs .backReal t token h
  | backImag =>
    exact forward_origins cfg inputs .backImag t token h
  | realSum =>
    exact sum_origins cfg inputs .real t token h
  | imagSum =>
    exact sum_origins cfg inputs .imag t token h

theorem output_event_time (cfg : Config) (inputs : Inputs) (port : OutputPort)
    (t n : Nat) (token : Token) (h : execute cfg inputs port t = some token)
    (ho : token.origins = eventIdentity port n) : t = n + latency cfg port := by
  obtain ⟨hl, he⟩ := output_origins cfg inputs port t token h
  rw [he] at ho
  have hc : t - latency cfg port = n := by
    cases port <;>
      simpa [eventIdentity, contributors] using
        congrArg (fun es : List Event => (es.map Event.clock).head?) ho
  omega

/-- This is per output path: intentional forwarding/sum fanout is not called
    duplication. Equal payloads do not erase the contributing event identity. -/
theorem no_duplicate_events (cfg : Config) (inputs : Inputs) (port : OutputPort)
    (t₁ t₂ : Nat) (a b : Token)
    (ha : execute cfg inputs port t₁ = some a)
    (hb : execute cfg inputs port t₂ = some b)
    (same : a.origins = b.origins) : t₁ = t₂ := by
  obtain ⟨hl₁, ho₁⟩ := output_origins cfg inputs port t₁ a ha
  obtain ⟨hl₂, ho₂⟩ := output_origins cfg inputs port t₂ b hb
  rw [ho₁, ho₂] at same
  have hc : t₁ - latency cfg port = t₂ - latency cfg port := by
    cases port <;>
      simpa [eventIdentity, contributors] using
        congrArg (fun es : List Event => (es.map Event.clock).head?) same
  omega

theorem event_order (cfg : Config) (inputs : Inputs) (port : OutputPort)
    (t₁ t₂ n₁ n₂ : Nat) (a b : Token)
    (ha : execute cfg inputs port t₁ = some a)
    (hb : execute cfg inputs port t₂ = some b)
    (hoa : a.origins = eventIdentity port n₁)
    (hob : b.origins = eventIdentity port n₂) : (t₁ < t₂ ↔ n₁ < n₂) := by
  have ea := output_event_time cfg inputs port t₁ n₁ a ha hoa
  have eb := output_event_time cfg inputs port t₂ n₂ b hb hob
  omega

/-- Finite observations do not depend on an arbitrarily chosen continuation. -/
theorem prefix_causality (cfg : Config) (x y : Inputs) (port : OutputPort) (t : Nat)
    (h : ∀ input n, n ≤ t → x input n = y input n) :
    execute cfg x port t = execute cfg y port t := by
  rw [execute_child_composition, execute_child_composition]
  have hc : ∀ pin n, n ≤ t → tapInputs x pin n = tapInputs y pin n := by
    intro pin n hn
    rw [tap_inputs_routed, tap_inputs_routed]
    exact h (parentLane pin) n hn
  exact congrArg (Option.map liftToken)
    (Casper.FirDblTap.contract_prefix cfg (tapInputs x) (tapInputs y) t hc (tapPort port))

theorem finite_prefix_contract (cfg : Config) (inputs : Inputs) (port : OutputPort) (n : Nat) :
    runPrefix cfg inputs port n = (List.range n).map (specification cfg inputs port) := by
  unfold runPrefix
  congr 1
  funext t
  exact complete_contract cfg inputs port t

theorem finite_prefix_length (cfg : Config) (inputs : Inputs) (port : OutputPort) (n : Nat) :
    (runPrefix cfg inputs port n).length = n := by simp [runPrefix]

theorem output_shape (cfg : Config) (inputs : Inputs) (t : Nat) :
    (outputsAt cfg inputs t).length = 6 := by simp [outputsAt, allOutputs]

theorem initialized_pipeline_state (cfg : Config) (inputs : Inputs) :
    (∀ port, forwardState inputs port 0 = fun _ => none) ∧
    (∀ pair, addState cfg inputs pair 0 = fun _ => none) ∧
    (∀ pair, multState cfg inputs pair 0 = fun _ => none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro port
    exact Casper.FirDblTap.stageState_initial _ _ _
  · intro pair
    exact Casper.FirDblTap.stageState_initial _ _ _
  · intro pair
    exact Casper.FirDblTap.stageState_initial _ _ _

/-- Every represented storage element updates by its actual predecessor,
    simultaneously at the next clock.  Zero-length groups have empty state. -/
theorem pipeline_state_step (cfg : Config) (inputs : Inputs) (t : Nat) :
    (∀ port, forwardState inputs port (t+1) =
      Casper.FirDblTap.nextStageState
        (Casper.FirDblTap.eval (tapInputs inputs) (.input (tapLane port)) t)
        (forwardState inputs port t)) ∧
    (∀ pair, addState cfg inputs pair (t+1) =
      Casper.FirDblTap.nextStageState (addInput cfg inputs pair t)
        (addState cfg inputs pair t)) ∧
    (∀ pair, multState cfg inputs pair (t+1) =
      Casper.FirDblTap.nextStageState (multInput cfg inputs pair t)
        (multState cfg inputs pair t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro port
    exact Casper.FirDblTap.stageState_step _ _ _ _
  · intro pair
    exact Casper.FirDblTap.stageState_step _ _ _ _
  · intro pair
    exact Casper.FirDblTap.stageState_step _ _ _ _

theorem add_state_connection (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat) :
    Casper.FirDblTap.pipeline none cfg.addLatency (addInput cfg inputs pair) t =
      Casper.FirDblTap.eval (tapInputs inputs)
        (Casper.FirDblTap.addNodeExpr cfg (tapPair pair)) t := by
  cases pair <;> rfl

theorem mult_state_connection (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat) :
    (Casper.FirDblTap.pipeline none cfg.multLatency (multInput cfg inputs pair) t).map liftToken =
      execute cfg inputs (pairOutput pair) t := by
  cases pair <;> rfl

theorem forward_state_connection (cfg : Config) (inputs : Inputs) (port : InputPort) (t : Nat) :
    (forwardState inputs port t ⟨0, by decide⟩).map liftToken =
      execute cfg inputs (forwardOutput port) t := by
  cases port <;> rfl

/-- Positive-latency addition exposes the actual last storage cell at the
    exact node consumed by the multiplier. -/
theorem add_last_state_connection (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat)
    (ha : 0 < cfg.addLatency) :
    addState cfg inputs pair t ⟨cfg.addLatency - 1, by omega⟩ =
      Casper.FirDblTap.eval (tapInputs inputs)
        (Casper.FirDblTap.addNodeExpr cfg (tapPair pair)) t := by
  calc
    addState cfg inputs pair t ⟨cfg.addLatency - 1, by omega⟩ =
        Casper.FirDblTap.pipeline none cfg.addLatency (addInput cfg inputs pair) t :=
      (Casper.FirDblTap.pipeline_lastStage none cfg.addLatency
        (addInput cfg inputs pair) t ha).symm
    _ = _ := add_state_connection cfg inputs pair t

/-- Positive-latency multiplication exposes the actual last storage cell at
    the public output, including the child-to-parent event relabeling. -/
theorem mult_last_state_connection (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat)
    (hm : 0 < cfg.multLatency) :
    (multState cfg inputs pair t ⟨cfg.multLatency - 1, by omega⟩).map liftToken =
      execute cfg inputs (pairOutput pair) t := by
  calc
    (multState cfg inputs pair t ⟨cfg.multLatency - 1, by omega⟩).map liftToken =
        (Casper.FirDblTap.pipeline none cfg.multLatency (multInput cfg inputs pair) t).map
          liftToken :=
      congrArg (Option.map liftToken)
        (Casper.FirDblTap.pipeline_lastStage none cfg.multLatency
          (multInput cfg inputs pair) t hm).symm
    _ = _ := mult_state_connection cfg inputs pair t

/-- A zero-length addition pipeline contributes no state and no hidden cycle. -/
theorem add_zero_latency_bypass (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat)
    (ha : cfg.addLatency = 0) :
    Casper.FirDblTap.eval (tapInputs inputs)
      (Casper.FirDblTap.addNodeExpr cfg (tapPair pair)) t = addInput cfg inputs pair t := by
  rw [← add_state_connection]
  simp [ha, Casper.FirDblTap.pipeline]

/-- A zero-length multiplication pipeline directly exposes its arithmetic
    input result; it does not borrow the forwarding register's clock delay. -/
theorem mult_zero_latency_bypass (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat)
    (hm : cfg.multLatency = 0) :
    execute cfg inputs (pairOutput pair) t = (multInput cfg inputs pair t).map liftToken := by
  rw [← mult_state_connection]
  simp [hm, Casper.FirDblTap.pipeline]

/-- Bit normalization and metadata hold for every resolved rounding/overflow
    mode, including signed/unsigned multiplier output and Full precision. -/
theorem pair_numerical_contract (cfg : Config) (pair : Pair) (x y : Word) :
    (pairValueSpec cfg pair x y).bits <
      2 ^ (pairValueSpec cfg pair x y).format.width ∧
    (pairValueSpec cfg pair x y).format =
      (match Casper.FirDblTap.multPrecision cfg.resolution (tapPair pair) with
      | .full => Casper.FirDblTap.fullMulFormat (Casper.FirDblTap.coeff cfg)
          (Casper.FirDblTap.addSpec (cfg.resolution.subtract (tapPair pair))
            (Casper.FirDblTap.addPrecision cfg.resolution (tapPair pair)) x y)
      | .user format _ _ => format) := by
  constructor
  · simpa only [pairValueSpec, Casper.FirDblTap.mulValue_eq_spec] using
      Casper.FirDblTap.mulValue_canonical
        (Casper.FirDblTap.multPrecision cfg.resolution (tapPair pair))
        (Casper.FirDblTap.coeff cfg)
        (Casper.FirDblTap.addSpec (cfg.resolution.subtract (tapPair pair))
          (Casper.FirDblTap.addPrecision cfg.resolution (tapPair pair)) x y)
  · unfold pairValueSpec
    cases Casper.FirDblTap.multPrecision cfg.resolution (tapPair pair) <;> rfl

theorem coefficient_numerical_contract (cfg : Config) :
    (Casper.FirDblTap.coeff cfg).format = Casper.FirDblTap.coeffFormat cfg ∧
    (Casper.FirDblTap.coeff cfg).bits < 2 ^ cfg.coeffWidth ∧
    Casper.FirDblTap.decode (Casper.FirDblTap.coeff cfg) =
      Casper.FirDblTap.wrap (Casper.FirDblTap.coeffFormat cfg)
        (Casper.FirDblTap.fit (Casper.FirDblTap.coeffFormat cfg)
          cfg.resolution.coefficientOverflow
          (Casper.FirDblTap.factorCode (Casper.FirDblTap.coeffFormat cfg)
            cfg.resolution.coefficientQuant cfg.factor)) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact Casper.FirDblTap.coefficient_canonical _ _ _ _
  · exact Casper.FirDblTap.coefficient_decode _ _ _ _

/-- Exact full-precision signed arithmetic, with binary-point alignment and
    sufficient headroom already discharged by the accepted child arithmetic. -/
theorem full_precision_exact (cfg : Config) (pair : Pair) (x y : Word)
    (ha : cfg.resolution.addMode (tapPair pair) = .full)
    (hm : cfg.resolution.multMode (tapPair pair) = .full) :
    Casper.FirDblTap.decode (pairValueSpec cfg pair x y) =
      Casper.FirDblTap.decode (Casper.FirDblTap.coeff cfg) *
      (if cfg.resolution.subtract (tapPair pair) then
        Casper.FirDblTap.alignedCode x (Casper.FirDblTap.fullAddFormat x y).bp -
          Casper.FirDblTap.alignedCode y (Casper.FirDblTap.fullAddFormat x y).bp
       else Casper.FirDblTap.alignedCode x (Casper.FirDblTap.fullAddFormat x y).bp +
          Casper.FirDblTap.alignedCode y (Casper.FirDblTap.fullAddFormat x y).bp) := by
  simp only [pairValueSpec, Casper.FirDblTap.multPrecision, hm,
    Casper.FirDblTap.addPrecision, ha]
  rw [← Casper.FirDblTap.mulValue_eq_spec, Casper.FirDblTap.mulValue_full_exact,
    ← Casper.FirDblTap.addValue_eq_spec, Casper.FirDblTap.addValue_full_exact]
  simp only [Casper.FirDblTap.fullAddFormat]

open Casper.FirDblTap (Scalar Factor Resolution scalarValue selectFeed)

/-- The factor is obtained from the column expression, then reconstructed by
the accepted tap. Its Constant/Convert is signed and saturating. -/
def configFromSource (p : SourcePlan) (x : Scalar) (r : Resolution) : Config :=
  ⟨scalarValue x,(p.fields.width.number.getD 0).toNat,p.fields.bp.number.getD 0,
   (p.fields.addLatency.number.getD 0).toNat,(p.fields.multLatency.number.getD 0).toNat,
   {r with coefficientSigned := true, coefficientOverflow := .saturate, coefficientQuant := match selectFeed (emitted x) with
       | .split .. => .roundInf | _ => r.coefficientQuant}⟩

def sourceChildRaw (p : SourcePlan) (x : Scalar) (r : Resolution) : Option Casper.FirDblTap.Plan :=
  let m := tapMask p x
  Casper.FirDblTap.sourcePlan m (selectFeed m.factor) r

theorem config_fields (p : SourcePlan) (x : Scalar) (r : Resolution) :
    configFromSource p x r =
      ⟨scalarValue x,(p.fields.width.number.getD 0).toNat,p.fields.bp.number.getD 0,
       (p.fields.addLatency.number.getD 0).toNat,(p.fields.multLatency.number.getD 0).toNat,
       {r with
         coefficientSigned := true
         coefficientOverflow := .saturate
         coefficientQuant := match selectFeed (emitted x) with
           | .split .. => .roundInf | _ => r.coefficientQuant}⟩ ∧
    sourceChildRaw p x r = Casper.FirDblTap.sourcePlan (tapMask p x) (selectFeed (emitted x)) r :=
  ⟨rfl,rfl⟩

theorem resolved_tap (p : SourcePlan) (x : Scalar) (r : Resolution) (a m w : Nat) (b : Int)
    (ha : p.fields.addLatency.number = some (a : Int))
    (hm : p.fields.multLatency.number = some (m : Int))
    (hw : p.fields.width.number = some (w : Int)) (hp : p.fields.bp.number = some b)
    (pos : 0 < w) (hd : (scalarValue x).den ≠ 0)
    (bounds : ∀ hi lo, selectFeed (emitted x) = .split hi lo →
      -9223372036854775808 ≤ (scalarValue x).num ∧ (scalarValue x).num < 18446744073709551616) :
    sourceChildRaw p x r = some (.built (configFromSource p x r)) ∧
    configFromSource p x r =
      ⟨scalarValue x,w,b,a,m,{r with coefficientSigned := true, coefficientOverflow := .saturate, coefficientQuant := match selectFeed (emitted x) with
          | .split .. => .roundInf | _ => r.coefficientQuant}⟩ := by
  have e := (exact_coefficient x).2.1
  have he : (scalarValue (emitted x)).den ≠ 0 := by rw [e]; exact hd
  have hb : ∀ hi lo, selectFeed (emitted x) = .split hi lo →
      -9223372036854775808 ≤ (scalarValue (emitted x)).num ∧
      (scalarValue (emitted x)).num < 18446744073709551616 := by rw [e]; exact bounds
  have resolved := Casper.FirDblTap.fixed_mask_latencies (tapMask p x) r a m w b ha hm hw hp pos he hb
  rw [sourceChildRaw, resolved]
  simp only [tapMask, e, configFromSource, ha, hm, hw, hp,
    Option.getD_some, Int.toNat_natCast]
  exact ⟨rfl,trivial⟩

theorem source_single_lane_complete (plan : SourcePlan) (x : Scalar) (resolution : Resolution)
    (hn : plan.laneCount = 1) (hw : plan.fields.width.number ≠ some 0)
    (inputs : Inputs) (port : OutputPort) (t : Nat) :
    sourceTapPortCounts plan = (4,6) ∧ sourcePlanTreeKeys plan = [] ∧
    sourceInputCount plan.laneCount = allInputs.length ∧
    sourceOutputCount plan.laneCount = allOutputs.length ∧
    execute (configFromSource plan x resolution) inputs port t =
      specification (configFromSource plan x resolution) inputs port t := by
  obtain ⟨hs,ht,hi,ho⟩ := source_single_lane_plan_shape plan hn hw
  exact ⟨hs,ht,hi,ho,complete_contract _ _ _ _⟩

theorem single_lane_tree_choices_irrelevant (p : SourcePlan)
    (x : Scalar) (r : Resolution) (hdl implementation : String) :
    configFromSource {p with fields := {p.fields with firstStageHDL := hdl, adderImplementation := implementation}} x r = configFromSource p x r := rfl

theorem source_args_single_lane_complete (c : SourceControl) (args : SourceArgs)
    (x : Scalar) (r : Resolution) (a m w : Nat) (b : Int)
    (hmask : c.maskType = "fir_dbl_col") (ev : c.evaluation = .ok)
    (miss : cacheHit c.hash c.saved (callback args) args = false)
    (hn : args.lanes.number = some 1) (v : args.coeff.realVector = true)
    (hc : args.coeff.values = [x])
    (ha : args.addLatency.number = some (a : Int)) (hm : args.multLatency.number = some (m : Int))
    (hw : args.width.number = some (w : Int)) (hp : args.bp.number = some b)
    (pos : 0 < w) (wide : needsSplit x = true → w ≤ 4096)
    (hd : (scalarValue x).den ≠ 0)
    (bounds : ∀ hi lo, selectFeed (emitted x) = .split hi lo →
      -9223372036854775808 ≤ (scalarValue x).num ∧ (scalarValue x).num < 18446744073709551616)
    (inputs : Inputs) (port : OutputPort) (t : Nat) :
    let p := sourceBuildPlan args
    sourceDispatch c (callback args) = .graphPlan p ∧
    sourceChildRaw p x r = some (.built (configFromSource p x r)) ∧
    execute (configFromSource p x r) inputs port t =
      specification (configFromSource p x r) inputs port t := by
  have h := source_positive_matched_plan args 1 w hn (by decide) hw (by omega) v
    (by rw [hc]; rfl) (by
      intro hs
      rw [hc] at hs
      have h' : needsSplit x = true := by simpa using hs
      exact ⟨by have := wide h'; omega, by simp [hp]⟩)
  have pa := callback_reads args []
  rw [List.append_nil] at pa
  refine ⟨?_,(resolved_tap (sourceBuildPlan args) x r a m w b ha hm hw hp pos hd bounds).1,
    complete_contract _ _ _ _⟩
  simp [sourceDispatch,pa,hmask,h,checkedReuse,ev,miss]

/- Fixed-tree execution. Each row consumes adjacent pairs. An unpaired leaf
crosses the same pipeline as its neighbours. All lanes share a clock. -/
def combineRow : List (Option Word) → List (Option Word)
  | [] => []
  | [x] => [x]
  | x::y::xs => (do
      let a ← x
      let b ← y
      pure (Casper.FirDblTap.addValue false .full a b)) :: combineRow xs

def rowSpec : List (Option Word) → List (Option Word)
  | x::y::xs => (x.bind fun a => y.map (Casper.FirDblTap.addSpec false .full a)) :: rowSpec xs
  | xs => xs

theorem row_contract (xs : List (Option Word)) :
    combineRow xs = rowSpec xs ∧ (combineRow xs).length = (xs.length+1)/2 := by
  induction xs using combineRow.induct with
  | case1 | case2 => simp [combineRow,rowSpec]
  | case3 x y xs ih =>
    have hr := ih.2
    rw [ih.1] at hr
    cases x <;> cases y <;>
      simp [combineRow,rowSpec,Casper.FirDblTap.addValue_eq_spec,ih.1] <;> omega

def treeRun (lat : Nat) : Nat → (Nat → List (Option Word)) → Nat → Option Word
  | 0, leaves, t => (leaves t).head?.join
  | d+1, leaves, t =>
    if t < lat then none else treeRun lat d (fun i => combineRow (leaves i)) (t-lat)

def treeSpec : Nat → List (Option Word) → Option Word
  | 0, leaves => leaves.head?.join
  | d+1, leaves => treeSpec d (rowSpec leaves)

theorem reduction_contract (lat d : Nat) (leaves : Nat → List (Option Word)) (t : Nat) :
    treeRun lat d leaves t =
    if t < d*lat then none else treeSpec d (leaves (t-d*lat)) := by
  induction d generalizing leaves t with
  | zero => simp [treeRun,treeSpec]
  | succ d ih =>
    rw [treeRun, Nat.succ_mul]
    by_cases h : t < lat
    · simp [h, show t < d*lat + lat by omega]
    rw [ite_eq_right h, ih]
    have e : t-lat < d*lat ↔ t < d*lat+lat := by omega
    simp only [e, treeSpec, (row_contract _).1, show t-lat-d*lat = t-(d*lat+lat) by omega]

abbrev ColumnInputs (n : Nat) := Fin n → Inputs

def routed {n : Nat} (x : ColumnInputs n) (i : Fin n) : Inputs
  | .frontReal => x i .frontReal
  | .frontImag => x i .frontImag
  | .backReal => x (sourceBackLane i) .backReal
  | .backImag => x (sourceBackLane i) .backImag

theorem lane_inputs {n : Nat} (x : ColumnInputs n) (i : Fin n) :
    routed x i .frontReal = x i .frontReal ∧ routed x i .frontImag = x i .frontImag ∧
    routed x i .backReal = x (sourceBackLane i) .backReal ∧
    routed x i .backImag = x (sourceBackLane i) .backImag := ⟨rfl,rfl,rfl,rfl⟩

def forwardLane {n : Nat} (i : Fin n) : InputPort → Fin n
  | .frontReal | .frontImag => i
  | .backReal | .backImag => sourceBackLane i

theorem column_forward {n : Nat} (cfg : Fin n → Config) (x : ColumnInputs n)
    (i : Fin n) (port : InputPort) (t : Nat) :
    let j := forwardLane i port
    publicOutput (cfg j) (routed x j) (forwardOutput port) t =
      if t = 0 then none else x i port (t-1) := by
  cases port <;> simp [forwardLane,public_contract,forward_output_spec,forwardSpec,routed,source_back_involution]
    <;> split <;> simp [Function.comp_def]

def columnSum {n : Nat} (cfg : Fin n → Config) (x : ColumnInputs n) (pair : Pair)
    (lat t : Nat) : Option Word :=
  treeRun lat (depth n) (fun k => List.ofFn fun i =>
    publicOutput (cfg i) (routed x i) (pairOutput pair) k) t

theorem column_sum_contract {n : Nat} (cfg : Fin n → Config) (x : ColumnInputs n)
    (pair : Pair) (lat t : Nat) :
    columnSum cfg x pair lat t =
    if t < depth n*lat then none else
      treeSpec (depth n) (List.ofFn fun i =>
        (sumSpec (cfg i) (routed x i) pair (t-depth n*lat)).map Token.value) := by
  simp only [columnSum,reduction_contract,public_contract,pair_output_spec]

theorem column_delivery {n : Nat} (cfg : Fin n → Config) (x : ColumnInputs n)
    (pair : Pair) (lat a m t : Nat)
    (ha : ∀ i, (cfg i).addLatency = a) (hm : ∀ i, (cfg i).multLatency = m) :
    columnSum cfg x pair lat (t+(a+m)+depth n*lat) =
      treeSpec (depth n) (List.ofFn fun i =>
        (pairAt (cfg i) (routed x i) pair t).map Token.value) := by
  rw [column_sum_contract, ite_eq_right (by omega)]
  simp [sumSpec,sumLatency,ha,hm,show ¬t + (a + m) < a + m by omega]

/-- General column, indexed by the validated vector. A lane uses the same
element for the source binding, the tap configuration and both products. -/
def laneConfigs (a : SourceArgs) (r : Resolution) (i : Fin a.coeff.values.length) : Config :=
  configFromSource (sourceBuildPlan a) (a.coeff.values.get i) r

theorem planned_column (a : SourceArgs) (r : Resolution)
    (h : sourceResolve a = .graphPlan (sourceBuildPlan a))
    (add mult : Nat) (ha : a.addLatency.number = some (add : Int))
    (hm : a.multLatency.number = some (mult : Int))
    (x : ColumnInputs a.coeff.values.length) (pair : Pair) (t : Nat) :
    let n := a.coeff.values.length
    let cfg := laneConfigs a r
    sourceTapPortCounts (sourceBuildPlan a) = (4,6) ∧
    (∀ i, (cfg i).factor = scalarValue (a.coeff.values.get i)) ∧
    columnSum cfg x pair add (t+(add+mult)+depth n*add) =
      treeSpec (depth n) (List.ofFn fun i =>
        (pairAt (cfg i) (routed x i) pair t).map Token.value) := by
  refine ⟨planned_taps_have_ports a _ h, fun _ => rfl, column_delivery _ _ _ _ _ _ _ ?_ ?_⟩
  · intro i
    simp [laneConfigs,configFromSource,sourceBuildPlan,ha]
  · intro i
    simp [laneConfigs,configFromSource,sourceBuildPlan,hm]

theorem row_spec_contract (x y : Option Word) (xs : List (Option Word)) :
    rowSpec [] = [] ∧ rowSpec [x] = [x] ∧
    rowSpec (x::y::xs) =
      (x.bind fun a => y.map (Casper.FirDblTap.addSpec false .full a)) :: rowSpec xs := ⟨rfl,rfl,rfl⟩

theorem forward_lane_contract {n : Nat} (i : Fin n) :
    forwardLane i .frontReal = i ∧ forwardLane i .frontImag = i ∧
    forwardLane i .backReal = sourceBackLane i ∧ forwardLane i .backImag = sourceBackLane i :=
  ⟨rfl,rfl,rfl,rfl⟩

def alwaysInputs (word : Word) : Inputs := fun _ _ => some word
def pulseInputs (n : Nat) (word : Word) : Inputs :=
  fun _ t => if t = n then some word else none

/-- A productive history for every coefficient, binary point, precision mode,
    rounding mode, overflow choice, and pair of nonnegative pipeline lengths. -/
theorem productive_configuration_witness (cfg : Config) (pair : Pair) (n : Nat) (word : Word) :
    ∃ token, execute cfg (alwaysInputs word) (pairOutput pair)
      (n + sumLatency cfg) = some token ∧
      token.origins = [⟨pairLeft pair,n⟩,⟨pairRight pair,n⟩] := by
  refine ⟨⟨pairValueSpec cfg pair word word,
    [⟨pairLeft pair,n⟩,⟨pairRight pair,n⟩]⟩, ?_, rfl⟩
  exact sum_productive cfg (alwaysInputs word) pair n word word rfl rfl

/-- Gaps model absent values, not clock enables. An admitted pair is delivered
    after its exact clock latency even while current inputs are absent. -/
theorem current_gap_delivery (cfg : Config) (pair : Pair) (n : Nat) (word : Word)
    (hL : 0 < sumLatency cfg) :
    pulseInputs n word (pairLeft pair) (n + sumLatency cfg) = none ∧
    pulseInputs n word (pairRight pair) (n + sumLatency cfg) = none ∧
    execute cfg (pulseInputs n word) (pairOutput pair) (n + sumLatency cfg) =
      some ⟨pairValueSpec cfg pair word word,
        [⟨pairLeft pair,n⟩,⟨pairRight pair,n⟩]⟩ := by
  have hne : n + sumLatency cfg ≠ n := by omega
  have hne0 : sumLatency cfg ≠ 0 := by omega
  refine ⟨by simp [pulseInputs, hne0], by simp [pulseInputs, hne0], ?_⟩
  exact sum_productive cfg (pulseInputs n word) pair n word word
    (by simp [pulseInputs]) (by simp [pulseInputs])

def witnessConfig (a m : Nat) : Config := Casper.FirDblTap.witnessConfig a m
def witnessInputs : Inputs :=
  fun port t => Casper.FirDblTap.routedWitnessInputs (tapLane port) t
def witnessPulse : Inputs := fun port t => if t = 0 then witnessInputs port 0 else none

/-- Distinguishes sign, real/imag pairing, all four public forwarding lanes,
    and the separate forwarding and arithmetic latencies by actual execution. -/
theorem negative_routing_latency_witness :
    (publicOutput (witnessConfig 1 2) witnessInputs .realSum 3).map Casper.FirDblTap.decode = some (-8) ∧
    (publicOutput (witnessConfig 1 2) witnessInputs .imagSum 3).map Casper.FirDblTap.decode = some (-12) ∧
    (publicOutput (witnessConfig 1 2) witnessInputs .frontReal 1).map Casper.FirDblTap.decode = some 1 ∧
    (publicOutput (witnessConfig 1 2) witnessInputs .frontImag 1).map Casper.FirDblTap.decode = some 2 ∧
    (publicOutput (witnessConfig 1 2) witnessInputs .backReal 1).map Casper.FirDblTap.decode = some 3 ∧
    (publicOutput (witnessConfig 1 2) witnessInputs .backImag 1).map Casper.FirDblTap.decode = some 4 ∧
    publicOutput (witnessConfig 1 2) witnessInputs .realSum 0 = none ∧
    publicOutput (witnessConfig 1 2) witnessInputs .realSum 1 = none ∧
    publicOutput (witnessConfig 1 2) witnessInputs .realSum 2 = none := by decide

theorem zero_latency_witness :
    (publicOutput (witnessConfig 0 0) witnessInputs .realSum 0).map Casper.FirDblTap.decode = some (-8) ∧
    (publicOutput (witnessConfig 0 0) witnessInputs .imagSum 0).map Casper.FirDblTap.decode = some (-12) ∧
    publicOutput (witnessConfig 0 0) witnessInputs .frontReal 0 = none := by decide

theorem current_gap_witness :
    witnessPulse .frontReal 3 = none ∧ witnessPulse .backReal 3 = none ∧
    (publicOutput (witnessConfig 1 2) witnessPulse .realSum 3).map Casper.FirDblTap.decode = some (-8) ∧
    (publicOutput (witnessConfig 1 2) witnessPulse .imagSum 3).map Casper.FirDblTap.decode = some (-12) ∧
    publicOutput (witnessConfig 1 2) witnessPulse .realSum 4 = none := by decide

/-- Two identical payloads retain two distinct clocks in their ghost identities. -/
theorem equal_payload_distinct_event_witness :
    publicOutput (witnessConfig 1 2) witnessInputs .realSum 3 =
      publicOutput (witnessConfig 1 2) witnessInputs .realSum 4 ∧
    (execute (witnessConfig 1 2) witnessInputs .realSum 3).map Token.origins =
      some [⟨.frontReal,0⟩,⟨.backReal,0⟩] ∧
    (execute (witnessConfig 1 2) witnessInputs .realSum 4).map Token.origins =
      some [⟨.frontReal,1⟩,⟨.backReal,1⟩] := by decide

/-- Least number of pairwise reduction stages, including non-power-of-two arities. -/
theorem depth_minimal (n d : Nat) :
    depth n ≤ d ↔ n ≤ 2^d := by
  unfold depth
  by_cases h : n ≤ 1
  · have := Nat.two_pow_pos d
    rw [ite_eq_left h]
    omega
  rw [ite_eq_right h, Nat.succ_le_iff, Nat.log2_lt (by omega)]
  omega

theorem depth_step (n : Nat) (h : 1 < n) :
    depth n = depth ((n+1)/2) + 1 := by
  have eq (k : Nat) : depth n ≤ k+1 ↔ depth ((n+1)/2) ≤ k := by
    rw [depth_minimal,depth_minimal,Nat.pow_succ]
    omega
  have e := (eq _).mpr (Nat.le_refl _)
  have pos : 0 < depth n := by
    have := depth_minimal n 0
    simp at this
    omega
  have e' := (eq (depth n-1)).mp (by omega)
  omega

theorem stage_has_drivers (p : SourcePlan) (stage offset latency : Nat) (prev : List String)
    (j : Nat) (hj : j < (prev.length+1)/2) :
    let c := stageCell p stage offset latency prev j
    prev[2*j]? = some c.left ∧ c.right = prev[2*j+1]? ∧
    (c.right = none ↔ 2*j+1 = prev.length) := by
  have hl : 2*j < prev.length := by omega
  have left : prev[2*j]? = some prev[2*j] := by simp [hl]
  by_cases h : 2*j+1 < prev.length
  · simp [stage_cell_contract,h,left]
    omega
  · simp [stage_cell_contract,h,left]
    omega

theorem tree_last_cell (p : SourcePlan) (lat d stage offset : Nat) (prev : List String)
    (h : depth prev.length = d) (hd : 0 < d) :
    (levels p lat d stage offset prev).getLast?.isSome = true := by
  cases d with
  | zero => omega
  | succ d =>
    have hp : 1 < prev.length := by
      have := depth_minimal prev.length 0
      simp at this
      omega
    rw [(level_contract p lat d stage offset prev).2]
    simp
    omega

theorem row_present (xs : List (Option Word)) (h : none ∉ xs) :
    none ∉ rowSpec xs := by
  induction xs using combineRow.induct with
  | case1 => simp [rowSpec]
  | case2 => simpa [rowSpec] using h
  | case3 x y xs ih =>
    cases x <;> cases y <;> simp_all [rowSpec]

theorem tree_productive (d : Nat) (xs : List (Option Word))
    (n : 0 < xs.length) (hd : depth xs.length = d) (h : none ∉ xs) :
    ∃ w, treeSpec d xs = some w := by
  induction d generalizing xs with
  | zero =>
    have e : xs.length ≤ 1 := by simpa using (depth_minimal xs.length 0).mp (by omega)
    cases xs with
    | nil => simp at n
    | cons x tail => cases x <;> simp_all [treeSpec]
  | succ d ih =>
    have hp : 1 < xs.length := by
      have := depth_minimal xs.length 0
      simp at this
      omega
    have he := depth_step xs.length hp
    obtain ⟨er,el⟩ := row_contract xs
    rw [er] at el
    rw [treeSpec]
    exact ih _ (by omega) (by rw [el]; omega) (row_present xs h)

theorem column_productive {n : Nat} (cfg : Fin n → Config) (x : ColumnInputs n)
    (pair : Pair) (lat a m t : Nat) (hn : 0 < n)
    (ha : ∀ i, (cfg i).addLatency = a) (hm : ∀ i, (cfg i).multLatency = m)
    (present : ∀ i port, x i port t ≠ none) :
    ∃ w, columnSum cfg x pair lat (t+(a+m)+depth n*lat) = some w := by
  rw [column_delivery cfg x pair lat a m t ha hm]
  apply tree_productive
  · simpa using hn
  · simp
  · intro bad
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp bad
    have ok (port : InputPort) : routed x i port t ≠ none := by
      cases port <;> simp only [routed] <;> exact present _ _
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp (ok (pairLeft pair))
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (ok (pairRight pair))
    simp [pairAt,hu,hv] at hi

/-- Re-evaluate the column callback with an arbitrary prior drawing. No
assumption about the legacy hash or saved scalar coefficient text is needed. -/
theorem changed_callback_draws (c : SourceControl) (prior a : SourceArgs)
    (left right : Option (List String)) (p : SourcePlan)
    (hm : c.maskType = "fir_dbl_col") (ev : c.evaluation = .ok) (ok : c.fault = .none)
    (hs : c.saved = saveColumn c.hash false (callback prior) prior)
    (changed : prior ≠ a) (valid : sourceResolve a = .graphPlan p) :
    runColumn c (callback a) left right =
      (.drawn (pruneTrees p.laneCount left right) (generatedNodes p) (generatedWires p),
       saveColumn c.hash c.library (callback a) a) := by
  have pa := callback_reads a []
  rw [List.append_nil] at pa
  exact (draw_on_miss c (callback a) a left right p hm pa valid ev
    (by rw [hs]; exact collision_misses _ _ _ changed) ok).1

theorem empty_callback_clears (c : SourceControl) (a : SourceArgs) (left right : Option (List String))
    (hm : c.maskType = "fir_dbl_col") (ev : c.evaluation = .ok) (ok : c.fault = .none)
    (hn : a.lanes.number = some 0) (miss : cacheHit c.hash c.saved (callback a) a = false) :
    runColumn c (callback a) left right = (.cleared,saveColumn c.hash c.library (callback a) a) := by
  have pa := callback_reads a []
  rw [List.append_nil] at pa
  simp [runColumn,sourceDispatch,hm,pa,source_zero_bypasses_coefficient_count a hn,
    checkedReuse,ev,miss,redraw,ok]

/-- Every active planned lane survives the tap's own validation. Only int64
and uint64 can use the split path, so the scalar expression's conversion
to double for smaller classes cannot introduce a new width or point error. -/
theorem planned_tap_prepares (a : SourceArgs) (p : SourcePlan) (x : Scalar)
    (h : sourceResolve a = .graphPlan p) (hx : x ∈ a.coeff.values) :
    Casper.FirDblTap.prepare (Casper.FirDblTap.maskArgs (tapMask p x)) =
      .draw (selectFeed (emitted x)) := by
  rw [Casper.FirDblTap.preparation_contract]
  obtain ⟨_,e,_,w,hw,hp⟩ := accepted_plan_width a p h
  have wide : needsSplit x = true → w ≤ 4096 ∧ a.bp.number ≠ none := by
    intro split
    have existsWide := List.any_eq_true.mpr ⟨x,hx,split⟩
    rw [show sourceResolve a = validationSpec a from source_resolve_complete a] at h
    unfold validationSpec at h
    split at h <;> try contradiction
    simp only [hw,existsWide] at h
    grind
  simp only [tapMask,e,hw,Option.some.injEq,Int.ne_of_gt hp,↓reduceIte]
  cases feed : selectFeed (emitted x) with
  | direct | asDouble => rfl
  | split hi lo =>
    have need : needsSplit x = true := by
      cases x <;> simp [emitted,selectFeed] at feed
      all_goals simp [needsSplit,selectFeed,feed]
    obtain ⟨le,point⟩ := wide need
    simp [hp,le,point]

/-- Each public wire reaches the generated graph at the validated arity. -/
theorem lane_connected (a : SourceArgs) (p : SourcePlan) (h : sourceResolve a = .graphPlan p)
    (j : Fin p.laneCount) :
    (∃ x, p.fields.coeff.values[j.val]? = some x ∧
       (∀ b ∈ front j.val x, b ∈ generatedNodes p)) ∧
    (∀ b ∈ back p.laneCount j.val, b ∈ generatedNodes p) ∧
    (∀ wire ∈ laneWires p.laneCount j.val, wire ∈ generatedWires p) := by
  obtain ⟨pos,fields,count,_⟩ := accepted_plan_width a p h
  have idx : j.val < p.fields.coeff.values.length := by rw [fields,← count]; exact j.isLt
  have mem : j.val ∈ List.range p.laneCount := List.mem_range.mpr j.isLt
  let x := p.fields.coeff.values[j.val]
  have get : p.fields.coeff.values[j.val]? = some x := by simp [idx,x]
  have zipped : (x,j.val) ∈ p.fields.coeff.values.zipIdx := by
    simp [List.mem_zipIdx_iff_getElem?,get]
  refine ⟨⟨x,get,?_⟩,?_,?_⟩
  · intro b hb
    rw [generatedNodes]
    simp only [Nat.ne_of_gt pos,↓reduceIte,List.mem_append]
    exact .inl (.inl (.inl (List.mem_flatMap.mpr ⟨(x,j.val),zipped,hb⟩)))
  · intro b hb
    rw [generatedNodes]
    simp only [Nat.ne_of_gt pos,↓reduceIte,List.mem_append]
    exact .inl (.inl (.inr (List.mem_flatMap.mpr ⟨j.val,mem,hb⟩)))
  · intro wire hw
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j.val,mem,hw⟩)

/-- Bind every lane's actual coefficient, typed feed, signed arithmetic adapter,
and productive column result in a single resolved execution theorem. -/
theorem resolved_column (a : SourceArgs) (r : Resolution)
    (valid : sourceResolve a = .graphPlan (sourceBuildPlan a))
    (add mult w : Nat) (b : Int)
    (ha : a.addLatency.number = some (add : Int)) (hm : a.multLatency.number = some (mult : Int))
    (hw : a.width.number = some (w : Int)) (hp : a.bp.number = some b)
    (hd : ∀ v ∈ a.coeff.values, (scalarValue v).den ≠ 0)
    (bounds : ∀ v ∈ a.coeff.values, ∀ hi lo, selectFeed (emitted v) = .split hi lo →
      -9223372036854775808 ≤ (scalarValue v).num ∧ (scalarValue v).num < 18446744073709551616)
    (x : ColumnInputs a.coeff.values.length) (pair : Pair) (t : Nat)
    (present : ∀ i port, x i port t ≠ none) :
    let n := a.coeff.values.length
    let cfg := laneConfigs a r
    (∀ i, sourceChildRaw (sourceBuildPlan a) (a.coeff.values.get i) r = some (.built (cfg i))) ∧
    ∃ y, columnSum cfg x pair add (t+(add+mult)+depth n*add) = some y ∧
      treeSpec (depth n) (List.ofFn fun i =>
        (pairAt (cfg i) (routed x i) pair t).map Token.value) = some y := by
  obtain ⟨pos,_,_,width,ew,pw⟩ := accepted_plan_width a _ valid
  rw [hw] at ew
  simp only [Option.some.injEq] at ew
  have wpos : 0 < w := by omega
  constructor
  · intro i
    have mem := List.get_mem a.coeff.values i
    exact (resolved_tap (sourceBuildPlan a) _ r add mult w b ha hm hw hp wpos
      (hd _ mem) (bounds _ mem)).1
  · obtain ⟨y,hy⟩ := column_productive (laneConfigs a r) x pair add add mult t pos
      (fun i => by simp [laneConfigs,configFromSource,sourceBuildPlan,ha])
      (fun i => by simp [laneConfigs,configFromSource,sourceBuildPlan,hm]) present
    exact ⟨y,hy,(planned_column a r valid add mult ha hm x pair t).2.2.symm.trans hy⟩

/-- Flatten the fixed tree's typed cells to named primitive requests. An
AddSub records the effective HDL selection after the stage-one override.
The enable port is absent throughout the column's DV-off configuration. -/
inductive TreeKind
  | input (index : Nat)
  | output (index : Nat)
  | delay (latency : Nat) (retime enable : Bool)
  | add (latency : Nat) (hdl hardware : String) (pipeline rpm enable : Bool)

abbrev TreeBlock := String × TreeKind × List Nat

def cellBlock (c : Cell) : TreeBlock :=
  (c.name,if c.right.isSome then .add c.latency c.hdl c.hardware true true false
          else .delay c.latency true false,c.rect)

def cellEdges (c : Cell) : List Wire :=
  ⟨c.left,1,c.name,1⟩ :: c.right.toList.map (fun src => ⟨src,1,c.name,2⟩)

theorem cell_connections (c : Cell) :
    (cellBlock c,cellEdges c) = match c.right with
    | none => ((c.name,.delay c.latency true false,c.rect),[⟨c.left,1,c.name,1⟩])
    | some src => ((c.name,.add c.latency c.hdl c.hardware true true false,c.rect),
        [⟨c.left,1,c.name,1⟩,⟨src,1,c.name,2⟩]) := by
  cases c with
  | mk _ _ right _ _ _ _ => cases right <;> rfl

def treeBlocks (p : SourcePlan) (latency : Nat) : List TreeBlock :=
  let g := fixedTree p latency
  let xpos := 30+(depth p.laneCount+1)*100
  [("sync",.input 1,[30,10,60,25])] ++
    (List.range p.laneCount).map (fun j =>
      ("din" ++ toString (j+1),.input (j+2),[30,(j+1)*40+20,60,35+40*(j+1)])) ++
    [("sync_out",.output 1,[xpos,10,xpos+30,25])] ++
    g.syncDelay.toList.map (fun t => ("sync_delay",.delay t true false,[80,10,110,40])) ++
    [("dout",.output 2,[xpos,40,xpos+30,55])] ++
    g.cells.map cellBlock

def treeEdges (p : SourcePlan) (latency : Nat) : List Wire :=
  let g := fixedTree p latency
  g.sync ++ g.cells.flatMap cellEdges ++ [g.output]

theorem fixed_tree_geometry (p : SourcePlan) (latency : Nat) :
    let g := fixedTree p latency
    let dx := (depth p.laneCount+1)*100
    treeBlocks p latency =
      [("sync",.input 1,[30,10,60,25])] ++
      (List.range p.laneCount).map (fun j =>
        ("din" ++ toString (j+1),.input (j+2),[30,(j+1)*40+20,60,35+40*(j+1)])) ++
      [("sync_out",.output 1,[30+dx,10,60+dx,25])] ++
      (if depth p.laneCount*latency = 0 then [] else
        [("sync_delay",.delay (depth p.laneCount*latency) true false,[80,10,110,40])]) ++
      [("dout",.output 2,[30+dx,40,60+dx,55])] ++ g.cells.map cellBlock ∧
    treeEdges p latency = g.sync ++ g.cells.flatMap cellEdges ++ [g.output] := by
  have pos (x : Nat) : 30+x+30 = 60+x := by omega
  by_cases h : depth p.laneCount * latency = 0 <;> simp [treeBlocks,treeEdges,fixedTree,h,pos]

end Casper.FirDblCol

namespace Casper.FirDblCol
namespace Simulink
open Casper.Simulink

open Casper.FirDblTap (Format)

def inputs (f : InputPort → Format) : Ports := ⟨InputPort, fun i => FirDblTap.Simulink.pin (f i), true⟩

def outputs (c : Config) (f : InputPort → Format) : Ports :=
  let z := fun i => (⟨f i, 0⟩ : Word)
  let result := fun p => pairValueSpec c p (z (pairLeft p)) (z (pairRight p))
  let fmt : OutputPort → Format
    | .frontReal => f .frontReal
    | .frontImag => f .frontImag
    | .backReal => f .backReal
    | .backImag => f .backImag
    | .realSum => (result .real).format
    | .imagSum => (result .imag).format
  ⟨OutputPort, fun o => FirDblTap.Simulink.pin (fmt o), true⟩

variable {f : InputPort → Format}

def encode (x : Casper.Simulink.Stream (inputs f)) : Inputs :=
  fun i t => some ⟨f i, ((x t).data i).toNat⟩

/-- The marker follows the paired arithmetic result. Forward pins retain
their independent one-cycle delay. -/
def frame (c : Config) (x : Casper.Simulink.Stream (inputs f))
    (y : OutputPort → Option Token) : PortFrame (outputs c f) :=
  ⟨fun o => BitVec.ofNat _ (((y o).map fun v => v.value.bits).getD 0),
   (((y .realSum).bind fun v => v.origins.head?).map fun e => (x e.clock).sync).getD false⟩

def block (c : Config) (f : InputPort → Format) : SimulinkBlock (inputs f) (outputs c f) :=
  ⟨fun x t => frame c x (fun o => execute c (encode x) o t)⟩

theorem spec (c : Config) (f : InputPort → Format) :
    Spec (block c f) (fun x t => frame c x (fun o => specification c (encode x) o t)) := by
  intro x
  funext t
  exact congrArg (frame c x) (funext fun o => complete_contract c (encode x) o t)

theorem sync (c : Config) (f : InputPort → Format) : SyncContract (block c f) (sumLatency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c f x]
  funext t
  simp only [pulses, PortFrame.sync, frame, specification, sumSpec, shift]
  repeat (first | split | rfl | omega)

end Simulink
end Casper.FirDblCol
