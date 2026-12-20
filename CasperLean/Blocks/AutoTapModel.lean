import CasperLean.Blocks.DualPolCmacComplete

/-!
Resolved integral configuration and retriggerable synchronization of
`casper_library_correlator/auto_tap` at the certificate source pin.
The integral resolver follows the fixed initializer guard order. MATLAB expression
resolution is represented separately below; primitive/vendor execution is external.
-/
namespace Casper.AutoTap

structure RawConfig where
  ants : Int
  width : Int
  accLen : Int
  addLatency : Int
  mulLatency : Int
  bramLatency : Int
  multType : Int
  useBram : Int
  nSimultan : Int
  deriving DecidableEq, Repr

structure Config where
  ants : Int
  width : Nat
  accLen : Nat
  addLatency : Nat
  mulLatency : Nat
  bramLatency : Int
  multType : Int
  useBram : Bool
  nSimultan : Int
  deriving DecidableEq, Repr

def implementation (code : Int) : Cmac.MultiplierImplementation :=
  if code = 2 then .standard else if code = 1 then .embedded else .behavioral

def childConfig (c : Config) : DualPolCmac.Config :=
  ⟨c.accLen, c.width, (c.width : Int) - 1,
    c.mulLatency, c.addLatency, implementation c.multType⟩

def halfCeil (c : Config) : Int := (c.ants + 1) / 2
def halfFloor (c : Config) : Int := c.ants / 2
def loopLength (c : Config) : Int := (c.accLen : Int) * halfCeil c - halfFloor c
def loopDelay (c : Config) : Nat := (loopLength c).toNat

def ramLatency (c : Config) : Nat := c.bramLatency.toNat
def ringSlots (c : Config) : Nat := loopDelay c - ramLatency c

def syncLength (c : Config) : Int :=
  c.addLatency + c.mulLatency + c.accLen + halfFloor c + 2
def syncDelay (c : Config) : Nat := (syncLength c).toNat

/-- The delegated validator checks both integers against MATLAB flintmax.
The wrapper resolver does not perform these checks. -/
def BramBounds (c : Config) : Prop :=
  c.useBram = true → loopLength c ≤ 2^53 ∧ c.bramLatency ≤ 2^53

/-- Legal configurations satisfy the wrapper and selected child guards. Derived length
facts are retained explicitly to expose the obligations used by the stream proofs. -/
def Legal (c : Config) : Prop :=
  DualPolCmac.Legal (childConfig c) ∧ 0 < loopLength c ∧ 0 ≤ syncLength c ∧
    (c.useBram = true → 1 ≤ c.bramLatency ∧ ramLatency c + 1 < loopDelay c) ∧
    0 < c.ants ∧ 2 ≤ c.accLen ∧ BramBounds c

instance instDecidableLegal (c : Config) : Decidable (Legal c) := by
  unfold Legal BramBounds; infer_instance

def configOfRaw (r : RawConfig) : Config :=
  ⟨r.ants, r.width.toNat, r.accLen.toNat, r.addLatency.toNat,
    r.mulLatency.toNat, r.bramLatency, r.multType, decide (r.useBram ≠ 0), r.nSimultan⟩

/-- Each rejected branch is an active auto_tap error before cache reuse/redraw. -/
inductive Resolution where
  | cmacLatencyRejected
  | bitWidthRejected
  | antennaCountRejected
  | accumulationLengthRejected
  | bramDelayRejected
  | resolved (config : Config)
  deriving DecidableEq, Repr

def resolve (r : RawConfig) : Resolution :=
  if r.addLatency < 0 ∨ r.mulLatency < 0 ∨ r.addLatency + r.mulLatency < 1 then
    .cmacLatencyRejected
  else if r.width < 1 then .bitWidthRejected
  else if r.ants < 1 then .antennaCountRejected
  else if r.accLen < 2 then .accumulationLengthRejected
  else if r.useBram ≠ 0 ∧
      (r.bramLatency < 1 ∨ loopLength (configOfRaw r) ≤ r.bramLatency + 1) then
    .bramDelayRejected
  else .resolved (configOfRaw r)

def maskDefault : RawConfig := ⟨4, 4, 64, 1, 2, 2, 0, 1, 2⟩
/-- nSimultan is inert; the initializer has no fallback for it. -/
def fallbackDefault : RawConfig := ⟨4, 4, 32, 1, 2, 2, 1, 1, 2⟩
def defaultConfig : Config := configOfRaw maskDefault

/-- The actual antenna/period guards make both derived delays positive. -/
theorem guarded_lengths_positive (c : Config) (ha : 0 < c.ants) (hn : 2 ≤ c.accLen) :
    0 < loopLength c ∧ 0 < syncLength c := by
  have hu : 1 ≤ halfCeil c := by unfold halfCeil; omega
  have hq : 0 ≤ halfFloor c ∧ halfFloor c ≤ halfCeil c := by
    unfold halfFloor halfCeil; omega
  have hm : 2 * halfCeil c ≤ (c.accLen : Int) * halfCeil c :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  simp only [loopLength, syncLength]
  omega

theorem configurations_exhaustive (r : RawConfig) :
    resolve r = .cmacLatencyRejected ∨ resolve r = .bitWidthRejected ∨
    resolve r = .antennaCountRejected ∨ resolve r = .accumulationLengthRejected ∨
    resolve r = .bramDelayRejected ∨ ∃ c, resolve r = .resolved c := by
  cases h : resolve r <;> simp [h]

theorem resolved_config_legal (r : RawConfig) (c : Config)
    (h : resolve r = .resolved c) (bounds : BramBounds c) : Legal c := by
  unfold resolve at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  have ha : 0 < (configOfRaw r).ants := by simp only [configOfRaw]; omega
  have hn : 2 ≤ (configOfRaw r).accLen := by simp only [configOfRaw]; omega
  have hd := guarded_lengths_positive (configOfRaw r) ha hn
  refine ⟨?_, hd.1, by omega, ?_, ha, hn, bounds⟩
  · simp only [DualPolCmac.Legal, DualPolCmac.latency, childConfig, configOfRaw]
    omega
  · intro hb
    have hr : r.useBram ≠ 0 := by simpa [configOfRaw] using hb
    change 1 ≤ r.bramLatency ∧ r.bramLatency.toNat + 1 < loopDelay (configOfRaw r)
    unfold loopDelay
    omega

def rawOfConfig (c : Config) : RawConfig :=
  ⟨c.ants, c.width, c.accLen, c.addLatency, c.mulLatency,
    c.bramLatency, c.multType, if c.useBram then 1 else 0, c.nSimultan⟩

theorem config_roundtrip (c : Config) : configOfRaw (rawOfConfig c) = c := by
  cases c with
  | mk a w n d m b k use sim =>
    cases use <;> simp [configOfRaw, rawOfConfig]

theorem legal_config_resolves (c : Config) (h : Legal c) :
    resolve (rawOfConfig c) = .resolved c := by
  rcases h with ⟨⟨hn, hw, hl, _, _⟩, hd, hs, hb, ha, hperiod, _⟩
  have hl' : 0 < c.addLatency + c.mulLatency := by
    simpa [DualPolCmac.latency, childConfig, Nat.add_comm] using hl
  have hw' : 0 < c.width := hw
  unfold resolve
  rw [config_roundtrip]
  have hlat : ¬((c.addLatency : Int) < 0 ∨ (c.mulLatency : Int) < 0 ∨
      (c.addLatency : Int) + (c.mulLatency : Int) < 1) := by omega
  cases hu : c.useBram
  · simp [rawOfConfig, hu, hlat, show ¬(c.width : Int) < 1 by omega,
      show ¬c.ants < 1 by omega, show ¬(c.accLen : Int) < 2 by omega]
  · have hbr := hb hu
    have hg : ¬(c.bramLatency < 1 ∨ loopLength c ≤ c.bramLatency + 1) := by
      unfold ramLatency loopDelay at hbr
      omega
    simp [rawOfConfig, hu, hlat, show ¬(c.width : Int) < 1 by omega,
      show ¬c.ants < 1 by omega, show ¬(c.accLen : Int) < 2 by omega, hg]

theorem mask_default_resolves : resolve maskDefault = .resolved defaultConfig := by decide
theorem fallback_default_resolves :
    resolve fallbackDefault = .resolved (configOfRaw fallbackDefault) := by decide

theorem default_distinction :
    maskDefault.accLen = 64 ∧ fallbackDefault.accLen = 32 ∧
    implementation maskDefault.multType = .behavioral ∧
    implementation fallbackDefault.multType = .embedded ∧
    loopDelay defaultConfig = 126 ∧ syncDelay defaultConfig = 71 ∧
    loopDelay (configOfRaw fallbackDefault) = 62 ∧
    syncDelay (configOfRaw fallbackDefault) = 39 := by decide

theorem implementation_partition (code : Int) :
    (code = 2 ∧ implementation code = .standard) ∨
    (code = 1 ∧ implementation code = .embedded) ∨
    (code ≠ 2 ∧ code ≠ 1 ∧ implementation code = .behavioral) := by
  by_cases h2 : code = 2
  · simp [h2, implementation]
  · by_cases h1 : code = 1
    · simp [h1, implementation]
    · simp [h2, h1, implementation]

theorem child_legal (c : Config) (h : Legal c) : DualPolCmac.Legal (childConfig c) := h.1

theorem loop_delay_positive (c : Config) (h : Legal c) : 0 < loopDelay c := by
  unfold loopDelay
  have hp := h.2.1
  omega

theorem ring_slots_positive (c : Config) (h : Legal c) (hb : c.useBram = true) :
    1 < ringSlots c ∧ ringSlots c + ramLatency c = loopDelay c := by
  have hr := h.2.2.2.1 hb
  unfold ringSlots
  omega

theorem source_loop_formula (c : Config) :
    loopLength c = ((c.accLen : Int) - 1) * halfCeil c + halfCeil c - halfFloor c := by
  simp only [loopLength, Int.sub_mul, Int.one_mul]
  omega

theorem half_parity (c : Config) :
    halfCeil c = halfFloor c + c.ants % 2 := by
  unfold halfCeil halfFloor
  omega

theorem sync_source_formula (c : Config) :
    syncLength c = (c.addLatency : Int) + c.mulLatency + c.accLen + (c.ants / 2 + 1) + 1 := by
  simp only [syncLength, halfFloor]
  omega

theorem dormant_parameter_invariant (c : Config) (n : Int) :
    childConfig {c with nSimultan := n} = childConfig c ∧
    loopDelay {c with nSimultan := n} = loopDelay c ∧
    syncDelay {c with nSimultan := n} = syncDelay c := by
  exact ⟨rfl, rfl, rfl⟩

/-- Algebraic identity outside the legal period domain; not a legal wrapper case. -/
theorem singleton_loop_parity (c : Config) (h : c.accLen = 1) :
    loopLength c = c.ants % 2 := by
  simp only [loopLength, h, Int.ofNat_one, Int.one_mul, half_parity]
  omega

def slrWitness (n width m d : Nat) (code : Int) : Config :=
  ⟨1, width + 1, n + 2, d, m, -7, code, false, -9⟩
def bramWitness (b width m d : Nat) (code : Int) : Config :=
  ⟨1, width + 1, b + 3, d, m, b + 1, code, true, 123⟩

theorem slr_witness_legal (n width m d : Nat) (code : Int) (hl : 0 < m + d) :
    Legal (slrWitness n width m d code) := by
  simp [Legal, BramBounds, slrWitness, DualPolCmac.Legal, childConfig, DualPolCmac.latency,
    loopLength, halfCeil, halfFloor, syncLength, hl] <;> omega

theorem bram_witness_legal (b width m d : Nat) (code : Int) (hl : 0 < m + d)
    (bound : b + 3 ≤ 2^53) : Legal (bramWitness b width m d code) := by
  simp [Legal, BramBounds, bramWitness, DualPolCmac.Legal, childConfig, DualPolCmac.latency,
    loopLength, loopDelay, halfCeil, halfFloor, syncLength, ramLatency]
  omega

/-- CASPER-193: the exact caller guard rejects zero or negative arithmetic timing. -/
theorem arithmetic_guard_rejects (r : RawConfig)
    (h : r.addLatency < 0 ∨ r.mulLatency < 0 ∨ r.addLatency + r.mulLatency < 1) :
    resolve r = .cmacLatencyRejected := by simp [resolve, h]

theorem zero_arithmetic_rejected (r : RawConfig)
    (h : r.addLatency = 0 ∧ r.mulLatency = 0) :
    resolve r = .cmacLatencyRejected := arithmetic_guard_rejects r (by omega)

/-- Universal positive contract for the text-half fix. The standalone CMAC SLX
mask retains its separate boundary; auto_tap reaches it only with a valid guard. -/
theorem cmac_sync_delay_nonnegative (c : Config) (h : Legal c) :
    DualPolCmac.latencyGuard c.addLatency c.mulLatency = true ∧
    0 ≤ (c.addLatency : Int) + c.mulLatency - 1 ∧
    (c.addLatency : Int) + c.mulLatency - 1 = (DualPolCmac.latency (childConfig c) - 1 : Nat) := by
  have hl := (child_legal c h).2.2
  simp only [DualPolCmac.latency, childConfig] at hl ⊢
  refine ⟨(DualPolCmac.latency_guard_contract _ _).2 (by omega), by omega, by omega⟩

/-- CASPER-283: accepted configurations cannot take either empty-child branch. -/
theorem legal_loop_nonempty (c : Config) (h : Legal c) :
    0 < c.ants ∧ 2 ≤ c.accLen ∧ 0 < loopLength c ∧ 0 < loopDelay c ∧
    (c.useBram = true → 1 ≤ c.bramLatency ∧ 1 < ringSlots c) := by
  refine ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.1, loop_delay_positive c h, ?_⟩
  intro hb
  exact ⟨(h.2.2.2.1 hb).1, (ring_slots_positive c h hb).1⟩

theorem legal_sync_positive (c : Config) (h : Legal c) : 0 < syncDelay c := by
  have hs := (guarded_lengths_positive c h.2.2.2.2.1 h.2.2.2.2.2.1).2
  unfold syncDelay
  omega

/-- Restated boundary witnesses record explicit wrapper errors, never successful
empty graph installation. SLR still ignores an otherwise arbitrary BRAM latency. -/
theorem boundary_witnesses :
    resolve {maskDefault with ants := 0} = .antennaCountRejected ∧
    resolve {maskDefault with ants := -4} = .antennaCountRejected ∧
    resolve {maskDefault with accLen := 0} = .accumulationLengthRejected ∧
    resolve {maskDefault with width := 0} = .bitWidthRejected ∧
    resolve {maskDefault with width := -1} = .bitWidthRejected ∧
    resolve {maskDefault with addLatency := -1} = .cmacLatencyRejected ∧
    resolve {maskDefault with addLatency := 0, mulLatency := 0} = .cmacLatencyRejected ∧
    resolve {maskDefault with ants := 2, accLen := 1} = .accumulationLengthRejected ∧
    resolve {maskDefault with ants := 1, accLen := 1} = .accumulationLengthRejected ∧
    resolve {maskDefault with bramLatency := -1} = .bramDelayRejected ∧
    resolve {maskDefault with bramLatency := 0} = .bramDelayRejected ∧
    resolve {maskDefault with ants := -1, useBram := 0} = .antennaCountRejected ∧
    resolve {maskDefault with ants := 1, accLen := 2, useBram := 0, bramLatency := -9} =
      .resolved (configOfRaw {maskDefault with ants := 1, accLen := 2, useBram := 0, bramLatency := -9}) := by decide

/-! The mask frontend records exactly which resolver is called. The environment
supplies the result of MATLAB/Simulink resolution; Lean does not parse MATLAB or
assert a theorem about `slResolve` implementation. Invalid includes nonnumeric,
nonscalar, complex, nonfinite, and noninteger values rejected by validateattributes. -/
namespace Mask

inductive Field where
  | ants | width | accLen | addLatency | mulLatency | bramLatency | multType | useBram
  deriving DecidableEq, BEq, Repr

def fieldName : Field → String
  | .ants => "n_ants" | .width => "n_bits" | .accLen => "acc_len"
  | .addLatency => "add_latency" | .mulLatency => "mult_latency"
  | .bramLatency => "bram_latency" | .multType => "mult_type" | .useBram => "use_bram_delay"

def fields : List Field :=
  [.ants, .width, .accLen, .addLatency, .mulLatency, .bramLatency, .multType, .useBram]

theorem every_behavior_parameter (f : Field) : f ∈ fields := by cases f <;> simp [fields]

inductive Value where
  | integer (value : Int)
  | logical (value : Bool)
  | invalid
  deriving DecidableEq, Repr

inductive Argument where
  | value (v : Value)
  | expression (text : String)
  deriving DecidableEq, Repr

structure Context where
  rootMask : Bool
  savedExpression : Field → Option String
  maskWorkspace : Field → Option Value
  blockResolve : String → Option Value

def normalize : Value → Option Int
  | .integer n => some n
  | .logical b => some (if b then 1 else 0)
  | .invalid => none

/-- An existing root mask variable is used only for the matching saved dialog
expression. Every other expression uses slResolve at the block, including direct
overrides and non-root masks. The initializer's locals are never consulted. -/
def resolveExpression (ctx : Context) (field : Field) (text : String) : Option Value :=
  if ctx.rootMask = true ∧ ctx.savedExpression field = some text then
    match ctx.maskWorkspace field with
    | some value => some value
    | none => ctx.blockResolve text
  else ctx.blockResolve text

inductive Error where
  | unresolvedExpression
  | invalidScalar
  deriving DecidableEq, Repr

def resolveArgument (ctx : Context) (_initializerLocals : String → Option Value)
    (field : Field) (arg : Argument) : Except Error Int :=
  let result := match arg with
    | .value v => some v
    | .expression text => resolveExpression ctx field text
  match result with
  | none => .error .unresolvedExpression
  | some value => match normalize value with
    | none => .error .invalidScalar
    | some n => .ok n

def rawValue (r : RawConfig) : Field → Int
  | .ants => r.ants | .width => r.width | .accLen => r.accLen
  | .addLatency => r.addLatency | .mulLatency => r.mulLatency
  | .bramLatency => r.bramLatency | .multType => r.multType | .useBram => r.useBram

/-- `overrides` is the first matching varargin pair, matching MATLAB find(...,1).
Unrecognized option pairs are outside these eight behavior fields. -/
def parameter (ctx : Context) (locals : String → Option Value)
    (overrides : Field → Option Argument) (field : Field) : Except Error Int :=
  resolveArgument ctx locals field
    ((overrides field).getD (.value (.integer (rawValue fallbackDefault field))))

/-- Parameters are resolved and validated in defaults-list order, before the
configuration guard or any parent/child cache decision. -/
def resolveParameters (ctx : Context) (locals : String → Option Value)
    (overrides : Field → Option Argument) (nSimultan : Int) : Except Error RawConfig := do
  let ants ← parameter ctx locals overrides .ants
  let width ← parameter ctx locals overrides .width
  let accLen ← parameter ctx locals overrides .accLen
  let addLatency ← parameter ctx locals overrides .addLatency
  let mulLatency ← parameter ctx locals overrides .mulLatency
  let bramLatency ← parameter ctx locals overrides .bramLatency
  let multType ← parameter ctx locals overrides .multType
  let useBram ← parameter ctx locals overrides .useBram
  pure ⟨ants, width, accLen, addLatency, mulLatency, bramLatency, multType, useBram, nSimultan⟩

def configure (ctx : Context) (locals : String → Option Value)
    (overrides : Field → Option Argument) (nSimultan : Int) : Except Error Resolution := do
  let raw ← resolveParameters ctx locals overrides nSimultan
  pure (resolve raw)

/-- CASPER-222, universally for every argument and every initializer environment. -/
theorem local_workspace_independent (ctx : Context) (a b : String → Option Value)
    (field : Field) (arg : Argument) :
    resolveArgument ctx a field arg = resolveArgument ctx b field arg := rfl

theorem all_parameters_local_workspace_independent (ctx : Context)
    (a b : String → Option Value) (overrides : Field → Option Argument) (n : Int) :
    configure ctx a overrides n = configure ctx b overrides n := rfl

theorem enclosing_scope_expression (ctx : Context) (locals : String → Option Value)
    (field : Field) (text : String) (value : Int)
    (enclosing : ctx.rootMask = false)
    (resolved : ctx.blockResolve text = some (.integer value)) :
    resolveArgument ctx locals field (.expression text) = .ok value := by
  simp [resolveArgument, resolveExpression, enclosing, resolved, normalize]

theorem saved_root_expression (ctx : Context) (locals : String → Option Value)
    (field : Field) (text : String) (value : Int)
    (root : ctx.rootMask = true) (saved : ctx.savedExpression field = some text)
    (resolved : ctx.maskWorkspace field = some (.integer value)) :
    resolveArgument ctx locals field (.expression text) = .ok value := by
  simp [resolveArgument, resolveExpression, root, saved, resolved, normalize]

theorem override_uses_block_scope (ctx : Context) (locals : String → Option Value)
    (field : Field) (text : String) (value : Int)
    (different : ctx.savedExpression field ≠ some text)
    (resolved : ctx.blockResolve text = some (.integer value)) :
    resolveArgument ctx locals field (.expression text) = .ok value := by
  simp [resolveArgument, resolveExpression, different, resolved, normalize]

theorem missing_root_value_uses_block_scope (ctx : Context)
    (locals : String → Option Value) (field : Field) (text : String) (value : Int)
    (missing : ctx.maskWorkspace field = none)
    (resolved : ctx.blockResolve text = some (.integer value)) :
    resolveArgument ctx locals field (.expression text) = .ok value := by
  simp [resolveArgument, resolveExpression, missing, resolved, normalize]

theorem unresolved_expression_rejected (ctx : Context) (locals : String → Option Value)
    (field : Field) (text : String) (unresolved : resolveExpression ctx field text = none) :
    resolveArgument ctx locals field (.expression text) = .error .unresolvedExpression := by
  simp [resolveArgument, unresolved]

theorem numeric_override_preserved (ctx : Context) (locals : String → Option Value)
    (field : Field) (value : Int) :
    resolveArgument ctx locals field (.value (.integer value)) = .ok value := rfl

theorem invalid_scalar_rejected (ctx : Context) (locals : String → Option Value) (field : Field) :
    resolveArgument ctx locals field (.value .invalid) = .error .invalidScalar := rfl

theorem logical_normalization (ctx : Context) (locals : String → Option Value)
    (field : Field) (value : Bool) :
    resolveArgument ctx locals field (.value (.logical value)) = .ok (if value then 1 else 0) := rfl

def literalOverrides (r : RawConfig) (field : Field) : Option Argument :=
  some (.value (.integer (rawValue r field)))

theorem literal_parameters_roundtrip (ctx : Context) (locals : String → Option Value) (r : RawConfig) :
    resolveParameters ctx locals (literalOverrides r) r.nSimultan = .ok r := by
  cases r
  rfl

/-- Every legal configuration is reached by the represented integral frontend, regardless of
initializer-local bindings. No behavior-correctness premise is assumed. -/
theorem legal_configuration_reachable (ctx : Context) (locals : String → Option Value)
    (c : Config) (h : Legal c) :
    configure ctx locals (literalOverrides (rawOfConfig c)) c.nSimultan = .ok (.resolved c) := by
  unfold configure
  change (resolveParameters ctx locals (literalOverrides (rawOfConfig c))
    (rawOfConfig c).nSimultan >>= fun raw => pure (resolve raw)) = _
  rw [literal_parameters_roundtrip]
  change Except.ok (resolve (rawOfConfig c)) = Except.ok (.resolved c)
  exact congrArg (Except.ok (ε := Error)) (legal_config_resolves c h)

/-- Equal resolved numeric parameter values produce the same construction, even
if the original mask expressions or numeric/logical input forms differ. -/
theorem equal_resolved_parameters_same_configuration (ctx : Context)
    (locals : String → Option Value) (a b : Field → Option Argument) (n : Int)
    (same : resolveParameters ctx locals a n = resolveParameters ctx locals b n) :
    configure ctx locals a n = configure ctx locals b n := by
  simp only [configure, same]

end Mask

/-! Independent parent and delegated BRAM cache decisions. Observations are the
results of the named source predicates, not assumptions that arbitrary stale
Simulink editor state is a normalized drawing. The structural theorem below is
about successful normalized construction. -/
namespace Lifecycle

structure ParentCache where
  managedChildren : Bool := true
  stateKeyMatch : Bool := true
  syncParameters : Bool := true
  syncWiring : Bool := true
  cmacCompatible : Bool := true
  cmacParameters : Bool := true
  cmacPorts : Bool := true
  cmacWiring : Bool := true
  loopWiring : Bool := true
  deriving DecidableEq, Repr

def parentCacheCandidate (s : ParentCache) : Bool :=
  s.stateKeyMatch && s.syncParameters && s.syncWiring && s.cmacCompatible && s.cmacParameters

inductive ParentAction where
  | reentrantReturn
  | parameterError (reason : Resolution)
  | missingChildrenError
  | cmacPortsError
  | cachedReturn
  | redraw
  deriving DecidableEq, Repr

/-- check_mask_type precedes entry. For an entered callback the guard runs before
same_state; a cache candidate still checks CMAC ports and CMAC/loop wiring. -/
def parentAction (entered : Bool) (raw : RawConfig) (s : ParentCache) : ParentAction :=
  if !entered then .reentrantReturn
  else match resolve raw with
  | .resolved _ =>
      if !s.managedChildren then .missingChildrenError
      else if parentCacheCandidate s then
        if !s.cmacPorts then .cmacPortsError
        else if s.cmacWiring && s.loopWiring then .cachedReturn else .redraw
      else .redraw
  | rejected => .parameterError rejected

inductive ChildChoice where
  | create | reuse | replace
  deriving DecidableEq, Repr

/-- The caller selects the expected BRAM/SLR type and evaluated mask bindings.
A matching child is reused; missing and incompatible children stay distinct. -/
def delayChoice (present typeMatches evaluatedParameters executionControls : Bool) : ChildChoice :=
  if !present then .create
  else if !typeMatches || !evaluatedParameters || executionControls then .replace
  else .reuse

structure BramCache where
  cached : Bool := false
  rollbackBefore : Bool := false
  graphMatches : Bool := false
  canResize : Bool := false
  rollbackAfter : Bool := false
  deriving DecidableEq, Repr

inductive BramAction where
  | reentrantReturn | cachedReturn | matchedReturn | resizeReturn
  | recoveryError | clearZero | redraw
  deriving DecidableEq, Repr

/-- Called after validate_delay_bram. The parent's guarded domain always has
positiveDepth=true; the helper's zero branch is kept as an external diagnostic.
Rollback state is re-read after graph inspection and can differ from entry. -/
def bramAction (entered positiveDepth : Bool) (s : BramCache) : BramAction :=
  if !entered then .reentrantReturn
  else if s.cached && !s.rollbackBefore then .cachedReturn
  else if positiveDepth && (s.graphMatches || s.canResize) then
    if s.graphMatches then .matchedReturn else .resizeReturn
  else if s.rollbackAfter then .recoveryError
  else if positiveDepth then .redraw else .clearZero

theorem parent_cache_requires_all_routes (raw : RawConfig) (s : ParentCache)
    (cached : parentAction true raw s = .cachedReturn) :
    s.syncWiring = true ∧ s.cmacWiring = true ∧ s.loopWiring = true := by
  cases hr : resolve raw <;> simp [parentAction, hr] at cached
  split at cached <;> try contradiction
  split at cached <;> try contradiction
  split at cached <;> try contradiction
  split at cached <;> try contradiction
  simp only [parentCacheCandidate, Bool.and_eq_true] at *
  grind

theorem broken_loop_cannot_reuse (raw : RawConfig) (s : ParentCache)
    (broken : s.loopWiring = false) : parentAction true raw s ≠ .cachedReturn := by
  intro cached
  have connected := (parent_cache_requires_all_routes raw s cached).2.2
  simp [broken] at connected

theorem guard_precedes_parent_cache (raw : RawConfig) (s : ParentCache)
    (bad : raw.addLatency < 0 ∨ raw.mulLatency < 0 ∨ raw.addLatency + raw.mulLatency < 1) :
    parentAction true raw s = .parameterError .cmacLatencyRejected := by
  simp [parentAction, arithmetic_guard_rejects raw bad]

theorem reentrant_returns_before_cache (raw : RawConfig) (s : ParentCache) :
    parentAction false raw s = .reentrantReturn := rfl

theorem missing_matching_and_replaced_children :
    delayChoice false true true false = .create ∧
    delayChoice true true true false = .reuse ∧
    delayChoice true false true false = .replace ∧
    delayChoice true true false false = .replace ∧
    delayChoice true true true true = .replace := by decide

/-- Independent observations: a parent miss can coexist with a child cache hit.
A parent hit skips the child callback; it does not assert a child-cache hit. -/
theorem parent_child_caches_independent :
    parentAction true maskDefault { stateKeyMatch := false } = .redraw ∧
    bramAction true true { cached := true } = .cachedReturn ∧
    parentAction true maskDefault {} = .cachedReturn ∧
    bramAction true true {} = .redraw := by decide

theorem bram_recovery_is_rechecked :
    bramAction true true { cached := true, rollbackBefore := true, rollbackAfter := true } = .recoveryError ∧
    bramAction true true { rollbackBefore := true, graphMatches := true } = .matchedReturn ∧
    bramAction true true { canResize := true } = .resizeReturn ∧
    bramAction true true { rollbackBefore := true, rollbackAfter := false } = .redraw := by decide

inductive SlrAction where
  | cachedReturn | clearZero | redraw
  deriving DecidableEq, Repr

/-- The SLR child has its own same_state return before mutation and checks
DelayLen == 0 only on a cache miss. This cache is independent of the parent. -/
def slrAction (cached zeroDepth : Bool) : SlrAction :=
  if cached then .cachedReturn else if zeroDepth then .clearZero else .redraw

theorem slr_cache_precedes_zero_check (zeroDepth : Bool) :
    slrAction true zeroDepth = .cachedReturn := rfl

theorem parent_slr_caches_independent :
    parentAction true { maskDefault with useBram := 0 } { stateKeyMatch := false } = .redraw ∧
    slrAction true false = .cachedReturn ∧
    parentAction true { maskDefault with useBram := 0 } {} = .cachedReturn ∧
    slrAction false false = .redraw ∧ slrAction false true = .clearZero := by decide

end Lifecycle

/- The sync child is a retriggerable counter, not a transport pipeline. -/
namespace Sync

def step (delay count : Nat) (pulse : Bool) : Nat :=
  if pulse then delay else count - 1

def run (delay : Nat) (input : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => step delay (run delay input t) (input t)

def execute (delay : Nat) (input : Nat → Bool) (t : Nat) : Bool :=
  if delay = 0 then input t else decide (run delay input t = 1)

/-- Independent latest-event formula, with subtraction saturated at zero. -/
def specifiedCount (delay : Nat) (input : Nat → Bool) (t : Nat) : Nat :=
  match Cmac.History.lastReset input t with
  | none => 0
  | some k => delay - (t - (k + 1))

def specification (delay : Nat) (input : Nat → Bool) (t : Nat) : Bool :=
  if delay = 0 then input t else decide (specifiedCount delay input t = 1)

theorem count_contract (delay : Nat) (input : Nat → Bool) (t : Nat) :
    run delay input t = specifiedCount delay input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases hi : input t
    · cases hl : Cmac.History.lastReset input t with
      | none => simp [run, step, specifiedCount, Cmac.History.lastReset, hi, hl, ih]
      | some k =>
        have hk := Cmac.History.lastReset_lt input t k hl
        simp only [run, step, hi, Bool.false_eq_true, ite_false, ih, specifiedCount,
          Cmac.History.lastReset, hl]
        omega
    · simp [run, step, specifiedCount, Cmac.History.lastReset, hi]

theorem output_contract (delay : Nat) (input : Nat → Bool) (t : Nat) :
    execute delay input t = specification delay input t := by
  simp only [execute, specification, count_contract]

theorem bounded_count (delay : Nat) (input : Nat → Bool) (t : Nat) :
    run delay input t ≤ delay := by
  rw [count_contract]
  unfold specifiedCount
  cases Cmac.History.lastReset input t with
  | none => exact Nat.zero_le delay
  | some k => exact Nat.sub_le delay (t - (k + 1))

theorem last_event_complete (input : Nat → Bool) (t k : Nat)
    (before : k < t) (pulse : input k = true)
    (quiet : ∀ j, k < j → j < t → input j = false) :
    Cmac.History.lastReset input t = some k := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hk : k = t
    · subst k
      simp [Cmac.History.lastReset, pulse]
    · have ht : k < t := by omega
      have hfalse := quiet t ht (by omega)
      simp only [Cmac.History.lastReset, hfalse, Bool.false_eq_true, ite_false]
      exact ih ht (fun j hj hjt => quiet j hj (by omega))

/-- Output identifies the unique most recent earlier pulse, even when payloads
are equal. A pulse at the output clock is allowed and starts the next countdown. -/
theorem event_contract (delay : Nat) (positive : 0 < delay) (input : Nat → Bool) (t : Nat) :
    execute delay input t = true ↔
      ∃ k, k < t ∧ input k = true ∧ t = k + delay ∧
        ∀ j, k < j → j < t → input j = false := by
  simp only [execute, show delay ≠ 0 by omega, ite_false, decide_eq_true_eq, count_contract]
  constructor
  · intro h
    cases hl : Cmac.History.lastReset input t with
    | none => simp [specifiedCount, hl] at h
    | some k =>
      have hk := Cmac.History.lastReset_lt input t k hl
      have latest := Cmac.History.lastReset_latest input t k hl
      simp only [specifiedCount, hl] at h
      exact ⟨k, hk, latest.1, by omega, latest.2⟩
  · rintro ⟨k, hk, hp, heq, hq⟩
    have latest := last_event_complete input t k hk hp hq
    simp only [specifiedCount, latest]
    omega

theorem isolated_delivery (delay : Nat) (positive : 0 < delay)
    (input : Nat → Bool) (k : Nat) (pulse : input k = true)
    (quiet : ∀ j, k < j → j < k + delay → input j = false) :
    execute delay input (k + delay) = true := by
  exact (event_contract delay positive input (k + delay)).2
    ⟨k, by omega, pulse, rfl, quiet⟩

theorem no_early_output (delay : Nat) (positive : 0 < delay)
    (input : Nat → Bool) (t : Nat) (early : t < delay) :
    execute delay input t = false := by
  cases h : execute delay input t
  · rfl
  · obtain ⟨k, _, _, eq, _⟩ := (event_contract delay positive input t).1 h
    omega

theorem reload_priority (delay : Nat) (input : Nat → Bool) (t : Nat)
    (pulse : input t = true) : run delay input (t + 1) = delay := by
  simp [run, step, pulse]

/-- Source enable is pulse OR nonzero count; loading wins when enabled. -/
def sourceStep (delay count : Nat) (pulse : Bool) : Nat :=
  if pulse || decide (count ≠ 0) then
    if pulse then delay else count - 1
  else count

theorem source_step_refines (delay count : Nat) (pulse : Bool) :
    sourceStep delay count pulse = step delay count pulse := by
  cases pulse
  · by_cases hz : count = 0 <;> simp [sourceStep, step, hz]
  · simp [sourceStep, step]

def counterWidth (delay : Nat) : Nat := max 2 (Cmac.bitGrowth (delay + 1))

theorem counter_capacity (delay : Nat) (input : Nat → Bool) (t : Nat) :
    run delay input t < 2 ^ counterWidth delay := by
  have bounded := bounded_count delay input t
  have fits := Cmac.Numerics.count_fits_growth (delay + 1) (by omega)
  have wider := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
    (Nat.le_max_right 2 (Cmac.bitGrowth (delay + 1)))
  unfold counterWidth
  omega

theorem counter_word_roundtrip (delay : Nat) (input : Nat → Bool) (t : Nat) :
    (BitVec.ofNat (counterWidth delay) (run delay input t)).toNat = run delay input t := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (counter_capacity delay input t)]

theorem simultaneous_emit_reload (delay : Nat) (positive : 0 < delay)
    (input : Nat → Bool) (t : Nat) (old : run delay input t = 1)
    (pulse : input t = true) :
    execute delay input t = true ∧ run delay input (t + 1) = delay := by
  exact ⟨by simp [execute, show delay ≠ 0 by omega, old], reload_priority delay input t pulse⟩

theorem repeated_pulses_starve (delay : Nat) (long : 1 < delay) (t : Nat) :
    execute delay (fun _ => true) t = false := by
  cases t with
  | zero => simp [execute, show delay ≠ 0 by omega, run]
  | succ t => simp [execute, show delay ≠ 0 by omega, run, step, show delay ≠ 1 by omega]

theorem history_prefix (delay : Nat) (a b : Nat → Bool) (t : Nat)
    (same : ∀ k, k < t → a k = b k) : run delay a t = run delay b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run, same t (by omega), ih (fun k hk => same k (by omega))]

theorem retrigger_witness :
    execute 3 (fun t => decide (t = 0 ∨ t = 1)) 3 = false ∧
    execute 3 (fun t => decide (t = 0 ∨ t = 1)) 4 = true ∧
    execute 2 (fun t => decide (t = 0 ∨ t = 2)) 2 = true ∧
    run 2 (fun t => decide (t = 0 ∨ t = 2)) 3 = 2 := by decide

end Sync
end Casper.AutoTap
