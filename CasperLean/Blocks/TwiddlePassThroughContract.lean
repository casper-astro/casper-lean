/-
  Complete resolved model contract for m2025a twiddle_pass_through.

  Source pin: a56efef5066d816749dc5829c07173ad4dae4bdf,
  casper_library/twiddle_pass_through_init.m and the SID 10 library mask.
  The count is used ONLY by its resolved zero test. The string test is exactly
  `strcmp(async, 'on')`. Raw MATLAB evaluation and editor/cache effects are not
  asserted to be implemented by Lean. All runtime results concern Netlist.run,
  through Netlist.sem; they do not assume equivalence with recursive eval.
-/
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.TwiddleSimpleProofs

namespace Casper.Blocks.TwiddlePassThrough

open Casper.HW Casper.HW.Netlist

/-- The complete branch information after the source's count zero test resolves.
It represents negative, fractional, and other successfully resolved nonzero
values without coercing them to a natural number. -/
structure ResolvedParams where
  countIsZero : Bool
  async : String
  deriving DecidableEq, Repr

/-- Exact integer adapter; negative counts are retained as nonzero. -/
def ofInt (n : Int) (async : String) : ResolvedParams := ⟨decide (n = 0), async⟩

/-- Exact rational adapter, including nonintegral resolved counts. -/
def ofRat (n : Rat) (async : String) : ResolvedParams := ⟨decide (n = 0), async⟩

/-- Checkbox normalization is exact and case-sensitive. -/
def validEnabled (p : ResolvedParams) : Bool := p.async == "on"

def portCount (p : ResolvedParams) : Nat :=
  if p.countIsZero then 0 else if validEnabled p then 4 else 3

/-- Library mask defaults, distinct from initializer fallback defaults. -/
def maskDefault : ResolvedParams := ofInt 0 "off"

def fallbackDefault : ResolvedParams := ofInt 1 "off"

/-- A representative for the old generator: count magnitude has no wiring use. -/
def legacyParams (p : ResolvedParams) : TwiddleP :=
  { nInputs := if p.countIsZero then 0 else 1, async := validEnabled p }

/-- The executable initializer reuses the repository's actual family generator. -/
def generate (p : ResolvedParams) : Except String (Netlist TW) :=
  twiddlePassThrough (legacyParams p)

/-- Canonical generated structure; this is not the stream specification. -/
def graph (p : ResolvedParams) : Netlist TW :=
  if p.countIsZero then ⟨[], [], twName⟩ else twiddlePassDrawing (validEnabled p)

/-- Actual optimized runner, through the repository's generator semantics. -/
def execute (p : ResolvedParams) (ins : Array (Array (Option TV))) (T : Nat) :
    Array (Array (Option TV)) := Netlist.sem 0 (generate p) ins T

/-- Optional input at a zero-based public port and wallclock instant. -/
def sample {α : Type} (ins : Array (Array (Option α))) (k t : Nat) : Option α :=
  (ins[k]?.bind (·[t]?)).getD none

/-- Independent interface contract: an array indexed by public port and instant,
with no circuit, generator, scheduler, primitive, or implementation call. -/
def spec {α : Type} (p : ResolvedParams) (ins : Array (Array (Option α))) (T : Nat) :
    Array (Array (Option α)) :=
  Array.ofFn fun k : Fin (portCount p) =>
    Array.ofFn fun t : Fin (T + 1) => sample ins k.val t.val

theorem parameter_space_exhaustive (p : ResolvedParams) :
    (p.countIsZero = true ∧ portCount p = 0) ∨
    (p.countIsZero = false ∧ p.async = "on" ∧ portCount p = 4) ∨
    (p.countIsZero = false ∧ p.async ≠ "on" ∧ portCount p = 3) := by
  cases hz : p.countIsZero <;> by_cases ha : p.async = "on" <;>
    simp [portCount, validEnabled, hz, ha]

theorem generate_eq_graph (p : ResolvedParams) : generate p = .ok (graph p) := by
  cases hz : p.countIsZero
  · simpa [generate, legacyParams, graph, hz] using
      twiddlePassThrough_generate (legacyParams p) (by simp [legacyParams, hz])
  · simpa [generate, legacyParams, graph, hz] using
      twiddlePassThrough_zero (legacyParams p) (by simp [legacyParams, hz])

theorem integer_partition (n : Int) (async : String) :
    (ofInt n async).countIsZero = true ↔ n = 0 := by simp [ofInt]

theorem rational_partition (n : Rat) (async : String) :
    (ofRat n async).countIsZero = true ↔ n = 0 := by simp [ofRat]

theorem integer_nonzero_equivalence (n m : Int) (hn : n ≠ 0) (hm : m ≠ 0)
    (async : String) : generate (ofInt n async) = generate (ofInt m async) := by
  simp [ofInt, hn, hm]

theorem rational_nonzero_equivalence (n m : Rat) (hn : n ≠ 0) (hm : m ≠ 0)
    (async : String) : generate (ofRat n async) = generate (ofRat m async) := by
  simp [ofRat, hn, hm]

/-- Every original Nat/Bool configuration, with arbitrary unused fields, is
represented by the full resolved adapter and the same actual generator. -/
theorem legacy_generator_agreement (p : TwiddleP) :
    generate (ofInt p.nInputs (if p.async then "on" else "off")) =
      twiddlePassThrough p := by
  by_cases hz : p.nInputs = 0
  · rw [twiddlePassThrough_zero p hz, generate_eq_graph]
    simp [graph, ofInt, hz]
  · rw [twiddlePassThrough_generate p (by omega), generate_eq_graph]
    cases ha : p.async <;> simp [graph, ofInt, hz, validEnabled, ha]

theorem graph_structure (p : ResolvedParams) (hz : p.countIsZero = false) :
    (graph p).blocks =
      [(.ai, .inport 1), (.bi, .inport 2), (.syncIn, .inport 3),
       (.ao, .outport 1), (.bwo, .outport 2), (.syncOut, .outport 3)] ++
      (if validEnabled p then [(.dvi, .inport 4), (.dvo, .outport 4)] else []) ∧
    (graph p).wires =
      [⟨.ai, 1, .ao, 1⟩, ⟨.syncIn, 1, .syncOut, 1⟩, ⟨.bi, 1, .bwo, 1⟩] ++
      (if validEnabled p then [⟨.dvi, 1, .dvo, 1⟩] else []) ∧
    (graph p).name = twName := by simp [graph, hz, twiddlePassDrawing]

/-- The runtime child closure consists only of ports: no hidden state, delay,
coefficient, arithmetic, FIFO, reset, or clock-enable primitive. -/
theorem primitive_closure (p : ResolvedParams) (b : TW) (prim : Prim)
    (h : (b, prim) ∈ (graph p).blocks) :
    (∃ n, prim = .inport n ∨ prim = .outport n) ∧
      prim.stateful = false ∧ prim.latency = 0 := by
  cases hz : p.countIsZero
  · cases hv : validEnabled p
    · simp [graph, hz, hv, twiddlePassDrawing] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Prim.stateful, Prim.latency]
    · simp [graph, hz, hv, twiddlePassDrawing] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Prim.stateful, Prim.latency]
  · simp [graph, hz] at h

private theorem simpleInput_eq_ofFn (ins : Array (Array (Option TV))) (T k : Nat) :
    twiddleSimpleInput ins T k =
      Array.ofFn (fun t : Fin (T + 1) => sample ins k t.val) := by
  apply Array.ext
  · simp [twiddleSimpleInput]
  · intro i hi hj
    simp [twiddleSimpleInput, sample]

private theorem drawing_streams_eq_spec (p : ResolvedParams)
    (hz : p.countIsZero = false) (ins : Array (Array (Option TV))) (T : Nat) :
    twiddlePassStreams (validEnabled p) ins T = spec p ins T := by
  cases hv : validEnabled p
  · apply Array.ext
    · simp [twiddlePassStreams, spec, portCount, hz, hv]
    · intro k hk hj
      have h : k < 3 := by simpa [twiddlePassStreams, hv] using hk
      interval_cases k <;>
        simp [twiddlePassStreams, spec, portCount, hz, hv, simpleInput_eq_ofFn]
  · apply Array.ext
    · simp [twiddlePassStreams, spec, portCount, hz, hv]
    · intro k hk hj
      have h : k < 4 := by simpa [twiddlePassStreams, hv] using hk
      interval_cases k <;>
        simp [twiddlePassStreams, spec, portCount, hz, hv, simpleInput_eq_ofFn]

/-- Complete implementation/specification equality for every resolved branch,
every optional input history, every prefix length, and the actual runner. -/
theorem execute_eq_spec (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T : Nat) : execute p ins T = spec p ins T := by
  unfold execute
  rw [generate_eq_graph]
  cases hz : p.countIsZero
  · change (graph p).run ins T = _
    rw [show graph p = twiddlePassDrawing (validEnabled p) by simp [graph, hz],
      twiddlePassDrawing_run]
    exact drawing_streams_eq_spec p hz ins T
  · change (graph p).run ins T = _
    simp only [graph, hz, ↓reduceIte]
    rw [run_eq_schedule]
    simp [runCollect, spec, portCount, hz]

theorem generator_semantics (p : ResolvedParams) (fuel : Nat)
    (ins : Array (Array (Option TV))) (T : Nat) :
    Netlist.sem fuel (generate p) ins T = spec p ins T := by
  have h := execute_eq_spec p ins T
  simpa [execute, Netlist.sem] using h

theorem subSem_spec (p : ResolvedParams) :
    subSem (generate p) = .ok (fun ins T => spec p ins T) := by
  rw [generate_eq_graph]
  change Except.ok (fun ins T => (graph p).run ins T) = _
  congr 1
  funext ins T
  have h := execute_eq_spec p ins T
  simpa [execute, generate_eq_graph, Netlist.sem] using h

theorem output_shape (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T : Nat) :
    (execute p ins T).size = portCount p ∧
    ∀ k, ((execute p ins T)[k]?).map Array.size =
      if k < portCount p then some (T + 1) else none := by
  rw [execute_eq_spec]
  constructor
  · simp [spec]
  · intro k
    by_cases hk : k < portCount p <;> simp [spec, Array.getElem?_ofFn, hk]

/-- Total sample contract includes absent inputs, absent physical ports, and
times beyond the returned prefix. Every represented channel is instantaneous. -/
theorem execute_sample (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T k t : Nat) :
    sample (execute p ins T) k t =
      if k < portCount p ∧ t ≤ T then sample ins k t else none := by
  rw [execute_eq_spec]
  by_cases hk : k < portCount p <;> by_cases ht : t ≤ T <;>
    simp [sample, spec, Array.getElem?_ofFn, hk, show (t < T + 1) ↔ t ≤ T by omega, ht]

theorem zero_priority (async : String) (ins : Array (Array (Option TV))) (T : Nat) :
    generate ⟨true, async⟩ = .ok ⟨[], [], twName⟩ ∧
      execute ⟨true, async⟩ ins T = #[] := by
  rw [generate_eq_graph, execute_eq_spec]
  simp [graph, spec, portCount]

/-- The count is not a lane multiplier; all nonempty configurations have exactly
three or four public channels regardless of its magnitude or sign. -/
theorem nonzero_port_count (n : Int) (hn : n ≠ 0) (async : String) :
    portCount (ofInt n async) = if async = "on" then 4 else 3 := by
  simp [ofInt, hn, portCount, validEnabled]

/-- Every typed bit, word width, sign, binary point and Boolean marker is retained.
No well-formedness assumption is needed for identity; legal words are included. -/
theorem exact_typed_value (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T k t : Nat) (hk : k < portCount p) (ht : t ≤ T) (v : TV) :
    sample (execute p ins T) k t = some v ↔ sample ins k t = some v := by
  rw [execute_sample]
  simp [hk, ht]

theorem numerical_preservation (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T k t : Nat) (hk : k < portCount p) (ht : t ≤ T) :
    (sample (execute p ins T) k t).map TV.val = (sample ins k t).map TV.val ∧
    (sample (execute p ins T) k t).map TV.ty = (sample ins k t).map TV.ty ∧
    (sample (execute p ins T) k t).map TV.bits = (sample ins k t).map TV.bits := by
  rw [execute_sample]
  simp [hk, ht]

/-- Same-channel, same-tick noninterference. Every other input, including sync,
data-valid, earlier samples and future samples, can change arbitrarily. -/
theorem controls_do_not_gate (p : ResolvedParams)
    (ins ins' : Array (Array (Option TV))) (T k t : Nat)
    (h : sample ins k t = sample ins' k t) :
    sample (execute p ins T) k t = sample (execute p ins' T) k t := by
  simp only [execute_sample, h]

/-- Delivery requires only that the current physical input is present. There is
no fairness, previous-state, enable, reset, or output-side assumption. -/
theorem immediate_progress (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T k t : Nat) (hk : k < portCount p) (ht : t ≤ T) (v : TV)
    (present : sample ins k t = some v) :
    sample (execute p ins T) k t = some v :=
  (exact_typed_value p ins T k t hk ht v).2 present

/-- Arbitrarily long executions agree on every shared instant, including startup. -/
theorem prefix_consistency (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T U k t : Nat) (ht : t ≤ T) (hu : t ≤ U) :
    sample (execute p ins T) k t = sample (execute p ins U) k t := by
  simp [execute_sample, ht, hu]

/-- Finite inputs cut from an arbitrary unbounded optional-value history. -/
def historyInputs (p : ResolvedParams) (history : Nat → Nat → Option TV) (T : Nat) :
    Array (Array (Option TV)) :=
  Array.ofFn fun k : Fin (portCount p) =>
    Array.ofFn fun t : Fin (T + 1) => history k.val t.val

/-- The same contract holds at every instant of every unbounded legal history,
as witnessed by any finite prefix containing that instant. -/
theorem unbounded_history_contract (p : ResolvedParams) (history : Nat → Nat → Option TV)
    (T k t : Nat) (hk : k < portCount p) (ht : t ≤ T) :
    sample (execute p (historyInputs p history T) T) k t = history k t := by
  rw [execute_sample]
  simp [hk, ht, sample, historyInputs, Array.getElem?_ofFn, show t < T + 1 by omega]

/-- Output block names are read from the actual public interface. -/
def outputNode : Nat → Option TW
  | 0 => some .ao
  | 1 => some .bwo
  | 2 => some .syncOut
  | 3 => some .dvo
  | _ => none

/-- A provenance interpreter for direct wires. It inspects actual netlist
drivers and inport primitives; its events are (public input port, instant),
independently of payload equality. -/
def directOrigin (nl : Netlist TW) (k t : Nat) : Option (Nat × Nat) := do
  let out ← outputNode k
  let (src, sp) ← nl.driver out 1
  if sp = 1 then
    match nl.prim src with
    | some (.inport n) => some (n - 1, t)
    | _ => none
  else none

/-- The generated graph's provenance is the same public channel and clock tick.
This remains meaningful when distinct input events carry equal payloads. -/
theorem event_origin (p : ResolvedParams) (k t : Nat) :
    directOrigin (graph p) k t =
      if k < portCount p then some (k, t) else none := by
  cases hz : p.countIsZero <;> cases hv : validEnabled p <;>
    rcases k with _ | _ | _ | _ | k <;>
    simp [directOrigin, outputNode, graph, hz, hv, twiddlePassDrawing,
      Netlist.driver, Netlist.prim, portCount]

theorem event_origin_iff (p : ResolvedParams) (k t inputPort inputTime : Nat) :
    directOrigin (graph p) k t = some (inputPort, inputTime) ↔
      k < portCount p ∧ k = inputPort ∧ t = inputTime := by
  rw [event_origin]
  by_cases h : k < portCount p <;> simp [h]

/-- The provenance interpreter is sound for the actual optimized execution,
including absent samples and equal payloads at different source events. -/
theorem event_origin_sound (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T k t inputPort inputTime : Nat) (ht : t ≤ T)
    (h : directOrigin (graph p) k t = some (inputPort, inputTime)) :
    sample (execute p ins T) k t = sample ins inputPort inputTime := by
  rcases (event_origin_iff p k t inputPort inputTime).1 h with ⟨hk, rfl, rfl⟩
  simp [execute_sample, hk, ht]

/-- No two distinct output event identities can duplicate one source event. -/
theorem event_origin_unique (p : ResolvedParams) (k t k' t' inputPort inputTime : Nat)
    (h : directOrigin (graph p) k t = some (inputPort, inputTime))
    (h' : directOrigin (graph p) k' t' = some (inputPort, inputTime)) :
    k = k' ∧ t = t' := by
  rw [event_origin_iff] at h h'
  exact ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩

/-- Every legal input event has a unique immediate public output event. -/
theorem event_no_loss_or_reordering (p : ResolvedParams) (k t : Nat)
    (hk : k < portCount p) :
    ∃! e : Nat × Nat, directOrigin (graph p) e.1 e.2 = some (k, t) := by
  refine ⟨(k, t), ?_, ?_⟩
  · simp [event_origin, hk]
  · intro e he
    rcases (event_origin_iff p e.1 e.2 k t).1 he with ⟨_, h₁, h₂⟩
    exact Prod.ext h₁ h₂

/-- Delivery ties a present input event, actual graph provenance, and the actual
runner's output together. Event identity is the port/time pair, not its payload. -/
def Delivers (p : ResolvedParams) (ins : Array (Array (Option TV))) (T : Nat)
    (src dst : Nat × Nat) : Prop :=
  dst.2 ≤ T ∧ directOrigin (graph p) dst.1 dst.2 = some src ∧
    ∃ v, sample ins src.1 src.2 = some v ∧
      sample (execute p ins T) dst.1 dst.2 = some v

/-- Each present input event has exactly one delivered output event; no output
can borrow an equal payload from another channel or instant. -/
theorem delivered_event_contract (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T k t : Nat) (hk : k < portCount p) (ht : t ≤ T) (v : TV)
    (present : sample ins k t = some v) :
    ∃! dst : Nat × Nat, Delivers p ins T (k, t) dst := by
  refine ⟨(k, t), ?_, ?_⟩
  · exact ⟨ht, by simp [event_origin, hk],
      v, present, immediate_progress p ins T k t hk ht v present⟩
  · intro dst delivered
    rcases (event_origin_iff p dst.1 dst.2 k t).1 delivered.2.1 with ⟨_, hp, ht'⟩
    exact Prod.ext hp ht'

theorem delivered_event_order (p : ResolvedParams) (ins : Array (Array (Option TV)))
    (T : Nat) (src dst src' dst' : Nat × Nat)
    (h : Delivers p ins T src dst) (h' : Delivers p ins T src' dst')
    (ordered : src.2 < src'.2) : dst.2 < dst'.2 := by
  have htime := ((event_origin_iff p dst.1 dst.2 src.1 src.2).1 h.2.1).2.2
  have htime' := ((event_origin_iff p dst'.1 dst'.2 src'.1 src'.2).1 h'.2.1).2.2
  simpa [htime, htime'] using ordered

/-- A legal changing input with distinct channel/time words for any finite prefix. -/
def witnessValue (k t : Nat) : TV :=
  { ty := { w := 4 * (t + 1) + k }, bits := 4 * (t + 1) + k }

def witnessInputs (p : ResolvedParams) (T : Nat) : Array (Array (Option TV)) :=
  Array.ofFn fun k : Fin (portCount p) =>
    Array.ofFn fun t : Fin (T + 1) => some (witnessValue k.val t.val)

theorem witness_legal (k t : Nat) :
    (witnessValue k t).bits < 2 ^ (witnessValue k t).ty.w := by
  exact Nat.lt_two_pow_self

theorem witness_distinguishes_events (k t k' t' : Nat) (hk : k < 4) (hk' : k' < 4)
    (h : witnessValue k t = witnessValue k' t') : k = k' ∧ t = t' := by
  have hbits := congrArg TV.bits h
  simp [witnessValue] at hbits
  omega

/-- Useful operation exists for every productive configuration and every prefix.
All represented ports deliver well-formed, changing words at every instant. -/
theorem productive_witness (p : ResolvedParams) (hz : p.countIsZero = false) (T : Nat) :
    0 < portCount p ∧
    ∃ ins : Array (Array (Option TV)), ins.size = portCount p ∧
      ∀ k, k < portCount p → ∀ t, t ≤ T →
        ∃ v : TV, v.bits < 2 ^ v.ty.w ∧
          sample ins k t = some v ∧
          sample (execute p ins T) k t = some v ∧
          directOrigin (graph p) k t = some (k, t) := by
  constructor
  · cases hv : validEnabled p <;> simp [portCount, hz, hv]
  · refine ⟨witnessInputs p T, by simp [witnessInputs], ?_⟩
    intro k hk t ht
    have hsample : sample (witnessInputs p T) k t = some (witnessValue k t) := by
      simp [sample, witnessInputs, Array.getElem?_ofFn, hk, show t < T + 1 by omega]
    exact ⟨witnessValue k t, witness_legal k t, hsample,
      immediate_progress p (witnessInputs p T) T k t hk ht _ hsample,
      by simp [event_origin, hk]⟩

theorem positive_size_productive (n : Nat) (async : String) (T : Nat) :
    0 < portCount (ofInt (n + 1) async) ∧
    ∃ ins : Array (Array (Option TV)), ins.size = portCount (ofInt (n + 1) async) ∧
      ∀ k, k < portCount (ofInt (n + 1) async) → ∀ t, t ≤ T →
        ∃ v : TV, v.bits < 2 ^ v.ty.w ∧
          sample ins k t = some v ∧
          sample (execute (ofInt (n + 1) async) ins T) k t = some v ∧
          directOrigin (graph (ofInt (n + 1) async)) k t = some (k, t) := by
  exact productive_witness _ (by simp [ofInt]; omega) T

/-- Fixed-format legal Boolean sidebands. -/
def falseBit : TV := { ty := { w := 1, bool := true }, bits := 0 }

def trueBit : TV := { ty := { w := 1, bool := true }, bits := 1 }

def fixedDataType (extraWidth : Nat) (arith : Arith) (bp : Int) : Ty :=
  { w := extraWidth + 2, arith := arith, bp := bp }

/-- Both data channels keep one fixed type and alternate distinct nonzero words;
sync is true and data-valid is false on every instant. -/
def fixedWitnessInputs (extraWidth : Nat) (arith : Arith) (bp : Int) (T : Nat) :
    Array (Array (Option TV)) :=
  #[Array.ofFn (fun t : Fin (T + 1) =>
      some { ty := fixedDataType extraWidth arith bp, bits := 1 + t.val % 2 }),
    Array.ofFn (fun t : Fin (T + 1) =>
      some { ty := fixedDataType extraWidth arith bp, bits := 2 - t.val % 2 }),
    Array.replicate (T + 1) (some trueBit),
    Array.replicate (T + 1) (some falseBit)]

theorem fixed_witness_legal (extraWidth : Nat) (arith : Arith) (bp : Int) (t : Nat) :
    1 + t % 2 < 2 ^ (fixedDataType extraWidth arith bp).w ∧
    2 - t % 2 < 2 ^ (fixedDataType extraWidth arith bp).w ∧
    trueBit.bits < 2 ^ trueBit.ty.w ∧ falseBit.bits < 2 ^ falseBit.ty.w := by
  have hp : 0 < 2 ^ extraWidth := Nat.two_pow_pos extraWidth
  have hm : t % 2 < 2 := Nat.mod_lt t (by decide)
  simp only [fixedDataType, Nat.pow_add, trueBit, falseBit]
  norm_num
  omega

/-- A physically useful fixed-format witness for every width at least two,
either signedness, every binary point, and every finite execution prefix.
False data-valid does not suppress data or sync, even at startup. -/
theorem fixed_format_all_modes (p : ResolvedParams) (hz : p.countIsZero = false)
    (extraWidth : Nat) (arith : Arith) (bp : Int) (T t : Nat) (ht : t ≤ T) :
    let ins := fixedWitnessInputs extraWidth arith bp T
    let out := execute p ins T
    sample out 0 t = some { ty := fixedDataType extraWidth arith bp, bits := 1 + t % 2 } ∧
    sample out 1 t = some { ty := fixedDataType extraWidth arith bp, bits := 2 - t % 2 } ∧
    sample out 2 t = some trueBit ∧
    sample out 3 t = if validEnabled p then some falseBit else none := by
  dsimp only
  simp only [execute_sample]
  cases hv : validEnabled p <;>
    simp [portCount, hz, hv, sample, fixedWitnessInputs,
      Array.getElem?_ofFn, show t < T + 1 by omega, ht]

 /-- Async-on specialization of the fixed-format witness. -/
theorem fixed_format_productive (extraWidth : Nat) (arith : Arith) (bp : Int)
    (T t : Nat) (ht : t ≤ T) :
    let ins := fixedWitnessInputs extraWidth arith bp T
    let out := execute (ofInt 1 "on") ins T
    sample out 0 t = some { ty := fixedDataType extraWidth arith bp, bits := 1 + t % 2 } ∧
    sample out 1 t = some { ty := fixedDataType extraWidth arith bp, bits := 2 - t % 2 } ∧
    sample out 2 t = some trueBit ∧ sample out 3 t = some falseBit := by
  simpa [ofInt, validEnabled] using
    fixed_format_all_modes (ofInt 1 "on") (by decide) extraWidth arith bp T t ht

theorem false_valid_witness :
    let ins := fixedWitnessInputs 0 .signed (-1) 0
    sample (execute (ofInt 1 "on") ins 0) 0 0 =
      some { ty := fixedDataType 0 .signed (-1), bits := 1 } ∧
    sample (execute (ofInt 1 "on") ins 0) 1 0 =
      some { ty := fixedDataType 0 .signed (-1), bits := 2 } ∧
    sample (execute (ofInt 1 "on") ins 0) 2 0 = some trueBit ∧
    sample (execute (ofInt 1 "on") ins 0) 3 0 = some falseBit := by
  simpa using fixed_format_productive 0 .signed (-1) 0 0 (by omega)

theorem defaults_distinguish :
    portCount maskDefault = 0 ∧ portCount fallbackDefault = 3 ∧
    generate maskDefault = .ok ⟨[], [], twName⟩ ∧
    generate fallbackDefault = .ok (twiddlePassDrawing false) := by
  simp [maskDefault, fallbackDefault, ofInt, portCount, validEnabled,
    generate_eq_graph, graph]

theorem negative_and_fractional_counts :
    generate (ofInt (-1) "on") = .ok (twiddlePassDrawing true) ∧
    generate (ofRat (1 / 2) "off") = .ok (twiddlePassDrawing false) ∧
    portCount (ofInt 1 "ON") = 3 ∧ portCount (ofInt 0 "on") = 0 := by
  norm_num [generate_eq_graph, graph, ofInt, ofRat, portCount, validEnabled]

/-- Resolved initialization lifecycle decisions, in source order. The external
Boolean same-state and mask-type decisions are inputs, not a proved MATLAB hash
or editor implementation. A cache hit retains the prior graph, including one
outside this generated family, so no runtime claim is inferred for that branch. -/
def initializeBlock (sameState maskMatches : Bool) (p : ResolvedParams) (prior : Netlist TW) :
    Except String (Netlist TW) :=
  if sameState then .ok prior
  else if maskMatches then generate p else .error "casper:MaskTypeMismatch"

theorem initialization_contract (sameState maskMatches : Bool)
    (p : ResolvedParams) (prior : Netlist TW) :
    initializeBlock sameState maskMatches p prior =
      if sameState then .ok prior else
        if maskMatches then .ok (graph p) else .error "casper:MaskTypeMismatch" := by
  simp [initializeBlock, generate_eq_graph]

theorem cached_priority (maskMatches : Bool) (p : ResolvedParams) (prior : Netlist TW) :
    initializeBlock true maskMatches p prior = .ok prior := by simp [initializeBlock]

theorem mask_error_before_zero (async : String) (prior : Netlist TW) :
    initializeBlock false false ⟨true, async⟩ prior = .error "casper:MaskTypeMismatch" := by
  simp [initializeBlock]

theorem regeneration_contract (p : ResolvedParams) (prior : Netlist TW) (fuel T : Nat)
    (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (initializeBlock false true p prior) ins T = spec p ins T := by
  simpa [initializeBlock] using generator_semantics p fuel ins T

end Casper.Blocks.TwiddlePassThrough

namespace Casper.Blocks.TwiddlePassThrough
namespace Simulink
open Casper.Simulink

open Casper.HW

variable (p : ResolvedParams) (ty : Ty)

/-- A and B share an inherited word format. The optional fourth wire is enable/valid. -/
def inputs : Ports :=
  join (bus Bool ty) (bus (PLift (validEnabled p = true)) flagTy)

def outputs := inputs

def encode (x : Casper.Simulink.Stream (inputs p ty)) (t : Nat) : Bridge.Bank :=
  let base := #[Bridge.history (fun s => (x s).tv (.inl false)) t,
    Bridge.history (fun s => (x s).tv (.inl true)) t,
    Bridge.history (fun s => ⟨flagTy, (x s).sync.toNat⟩) t]
  if h : validEnabled p then base.push (Bridge.history (fun s => (x s).tv (.inr ⟨h⟩)) t)
  else base

def decode (t : Nat) (ys : Bridge.Bank) : PortFrame (outputs p ty) :=
  ⟨fun i => Bridge.unpack _ (Bridge.read ys (Sum.elim Bool.toNat (fun _ => 3) i) t),
    ((Bridge.read ys 2 t).map TV.bits).getD 0 != 0⟩

def block : SimulinkBlock (inputs p ty) (outputs p ty) :=
  ⟨fun x t => decode p ty t (execute p (encode p ty x t) t)⟩

theorem spec : Spec (block p ty) (fun x t =>
    decode p ty t (Casper.Blocks.TwiddlePassThrough.spec p (encode p ty x t) t)) := by
  intro x
  funext t
  exact congrArg (fun ys => decode p ty t ys)
    (regeneration_contract p (graph p) 0 t (encode p ty x t))

theorem sync (hn : p.countIsZero = false) :
    SyncContract (block p ty) 0 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  have readSync (k : Nat) (hk : k ≤ t) :
      sample (encode p ty x t) 2 k = some ⟨flagTy, (x k).sync.toNat⟩ := by
    unfold encode
    split <;> simp [sample, Bridge.history, show k < t + 1 by omega]
  change (((sample (execute p (encode p ty x t) t) 2 t).map TV.bits).getD 0 != 0) = _
  have hp : 2 < portCount p := by unfold portCount; rw [ite_eq_right (by simp [hn])]; split <;> decide
  rw [execute_sample, ite_eq_left ⟨hp, le_rfl⟩, readSync t le_rfl]
  simp [shift, pulses, Bool.toNat]
  cases (x t).sync <;> rfl

end Simulink
end Casper.Blocks.TwiddlePassThrough
