/- Public value, shape, history, event-identity, control and nonvacuity clauses. -/
import CasperLean.Blocks.TwiddleCoeffZeroComplete

namespace Casper.Blocks.TwiddleCoeffZero
open Casper.HW Casper.HW.Netlist

/-- All public slots, including absent samples, obey the independent equation. -/
theorem spec_sample (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T) :
    sample (spec L async ins T) k t = sampleSpec L ins k t := by
  cases async <;> simp only [portCount,Bool.false_eq_true,↓reduceIte] at hk
  · interval_cases k <;> simp [sample,spec,streamSpec,show t<T+1 by omega]
  · interval_cases k <;> simp [sample,spec,streamSpec,show t<T+1 by omega]

theorem run_sample (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T) :
    sample ((drawing L async).run ins T) k t = sampleSpec L ins k t := by
  rw [drawing_run_spec]
  exact spec_sample L async ins T k t hk ht

theorem run_size (L : Nat) (async : Bool) (ins : Streams) (T : Nat) :
    ((drawing L async).run ins T).size = portCount async := by
  rw [drawing_run_spec]
  cases async <;> simp [spec,portCount]

theorem run_stream_size (L : Nat) (async : Bool) (ins : Streams) (T k : Nat)
    (hk : k < portCount async) :
    (((drawing L async).run ins T)[k]?).map Array.size = some (T+1) := by
  rw [drawing_run_spec]
  cases async <;> simp only [portCount,Bool.false_eq_true,↓reduceIte] at hk
  · interval_cases k <;> simp [spec,streamSpec]
  · interval_cases k <;> simp [spec,streamSpec]

theorem run_missing_port (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat)
    (hk : portCount async ≤ k) : sample ((drawing L async).run ins T) k t = none := by
  have h : ((drawing L async).run ins T).size ≤ k := by rw [run_size]; exact hk
  simp [sample,Array.getElem?_eq_none h]

theorem run_after_horizon (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat)
    (ht : T < t) : sample ((drawing L async).run ins T) k t = none := by
  by_cases hk : k < portCount async
  · rw [drawing_run_spec]
    cases async <;> simp only [portCount,Bool.false_eq_true,↓reduceIte] at hk
    · interval_cases k <;> simp [sample,spec,streamSpec,show ¬t<T+1 by omega]
    · interval_cases k <;> simp [sample,spec,streamSpec,show ¬t<T+1 by omega]
  · exact run_missing_port L async ins T k t (by omega)

/-- A single theorem accounts for every public index, including beyond shape/horizon. -/
theorem run_all_slots (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat) :
    sample ((drawing L async).run ins T) k t =
      if k < portCount async ∧ t ≤ T then sampleSpec L ins k t else none := by
  by_cases hk : k < portCount async
  · by_cases ht : t ≤ T
    · simp [hk,ht,run_sample L async ins T k t hk ht]
    · simp [hk,ht,run_after_horizon L async ins T k t (by omega)]
  · simp [hk,run_missing_port L async ins T k t (by omega)]

theorem sampleSpec_zero (ins : Streams) (k t : Nat) : sampleSpec 0 ins k t = sample ins k t := by
  cases h : sample ins k t <;> simp [sampleSpec,h]

/-- Nonempty zero latency is legal and is an exact combinational pass-through. -/
theorem zero_latency (async : Bool) (ins : Streams) (T k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T) :
    sample ((drawing 0 async).run ins T) k t = sample ins k t := by
  rw [run_sample 0 async ins T k t hk ht,sampleSpec_zero]

theorem startup (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat) (now : TV)
    (hk : k < portCount async) (ht : t ≤ T) (hstart : t < L)
    (hnow : sample ins k t = some now) :
    sample ((drawing L async).run ins T) k t = some {now with bits := 0} := by
  rw [run_sample L async ins T k t hk ht]
  simp [sampleSpec,hnow,show ¬L≤t by omega]

/-- After fill, the complete source typed value is delivered; the current typed value
only witnesses presence, and may have any bits, type or validity marker. -/
theorem after_fill (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat) (now : TV)
    (hk : k < portCount async) (ht : t ≤ T) (hfill : L ≤ t)
    (hnow : sample ins k t = some now) :
    sample ((drawing L async).run ins T) k t = sample ins k (t-L) := by
  rw [run_sample L async ins T k t hk ht]
  simp [sampleSpec,hnow,hfill]

/-- Every decoder, including signed integer, packed-lane and complex decoders, sees
exactly the contributing source value. No word-width or numerical restriction is used. -/
theorem decoding_preserved {α : Type} (decode : TV → α) (L : Nat) (async : Bool)
    (ins : Streams) (T k t : Nat) (now : TV) (hk : k < portCount async)
    (ht : t ≤ T) (hfill : L ≤ t) (hnow : sample ins k t = some now) :
    (sample ((drawing L async).run ins T) k t).map decode =
      (sample ins k (t-L)).map decode := by
  rw [after_fill L async ins T k t now hk ht hfill hnow]

/-- Width, sign, binary point and Boolean metadata are all preserved after fill. -/
theorem metadata_preserved (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat) (now : TV)
    (hk : k < portCount async) (ht : t ≤ T) (hfill : L ≤ t)
    (hnow : sample ins k t = some now) :
    (sample ((drawing L async).run ins T) k t).map TV.ty =
      (sample ins k (t-L)).map TV.ty :=
  decoding_preserved TV.ty L async ins T k t now hk ht hfill hnow

/-- Exact represented fixed-point integer value, with zero arithmetic error. -/
theorem numerical_exact (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat) (now : TV)
    (hk : k < portCount async) (ht : t ≤ T) (hfill : L ≤ t)
    (hnow : sample ins k t = some now) :
    (sample ((drawing L async).run ins T) k t).map TV.val =
      (sample ins k (t-L)).map TV.val :=
  decoding_preserved TV.val L async ins T k t now hk ht hfill hnow

/-- The optional-value convention is explicit: current absence suppresses a delayed
value, even when an earlier source event exists. This is not a hardware stall. -/
theorem current_absence (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T) (hnow : sample ins k t = none) :
    sample ((drawing L async).run ins T) k t = none := by
  rw [run_sample L async ins T k t hk ht]
  simp [sampleSpec,hnow]

theorem source_absence (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T) (hfill : L ≤ t)
    (hpast : sample ins k (t-L) = none) :
    sample ((drawing L async).run ins T) k t = none := by
  rw [run_sample L async ins T k t hk ht]
  cases hnow : sample ins k t <;> simp [sampleSpec,hnow,hfill,hpast]

/-- Necessary and sufficient presence condition for every filled output slot. -/
theorem presence_iff (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T) (hfill : L ≤ t) :
    (sample ((drawing L async).run ins T) k t).isSome =
      ((sample ins k t).isSome && (sample ins k (t-L)).isSome) := by
  rw [run_sample L async ins T k t hk ht]
  cases hnow : sample ins k t <;> simp [sampleSpec,hnow,hfill]

/-- Port-locality is unconditional about every other port and control history.
Changing arbitrary sync/valid histories cannot stall, reset or alter either data path. -/
theorem port_independence (L : Nat) (async : Bool) (a b : Streams) (T k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T)
    (h : ∀ s ≤ T, sample a k s = sample b k s) :
    sample ((drawing L async).run a T) k t = sample ((drawing L async).run b T) k t := by
  rw [run_sample L async a T k t hk ht,run_sample L async b T k t hk ht]
  simp [sampleSpec,h t ht,h (t-L) (by omega)]

/-- Arbitrary finite prefixes agree on every earlier output slot, so the theorems
cover unbounded operation rather than a single chosen simulation length. -/
theorem prefix_consistency (L : Nat) (async : Bool) (ins : Streams) (T U k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T) (hTU : T ≤ U) :
    sample ((drawing L async).run ins T) k t = sample ((drawing L async).run ins U) k t := by
  rw [run_sample L async ins T k t hk ht,run_sample L async ins U k t hk (by omega)]

/-- Prefix extension may add input samples as well as extend the run horizon.
Only agreement of the selected source port through the earlier horizon is needed. -/
theorem prefix_extension (L : Nat) (async : Bool) (a b : Streams) (T U k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T) (hTU : T ≤ U)
    (h : ∀ s ≤ T, sample a k s = sample b k s) :
    sample ((drawing L async).run a T) k t = sample ((drawing L async).run b U) k t := by
  rw [port_independence L async a b T k t hk ht h]
  exact prefix_consistency L async b T U k t hk ht hTU

/-- Concrete register-history representation (newest cell first). Missing startup
history is `none`; output startup is separately the current type's zero. -/
def historyState (L : Nat) (ins : Streams) (k t : Nat) : Stream :=
  (List.range L).toArray.map fun j => if j < t then sample ins k (t-1-j) else none

theorem history_size (L : Nat) (ins : Streams) (k t : Nat) :
    (historyState L ins k t).size = L := by simp [historyState]

theorem history_initial (L : Nat) (ins : Streams) (k : Nat) :
    historyState L ins k 0 = Array.replicate L none := by
  apply Array.ext
  · simp [historyState]
  · intro j hj hj'
    simp [historyState]

/-- Exact per-clock state transition; there is no enable/reset branch. -/
theorem history_step (L : Nat) (ins : Streams) (k t j : Nat) (hj : j < L) :
    (historyState L ins k (t+1))[j]?.getD none =
      if j = 0 then sample ins k t else (historyState L ins k t)[j-1]?.getD none := by
  by_cases hz : j = 0
  · subst j; simp [historyState,hj]
  · have hprev : j-1 < L := by omega
    have hcmp : j ≤ t ↔ j-1 < t := by omega
    have hsub : t-j = t-1-(j-1) := by omega
    simp [historyState,hj,hprev,hz]
    simp only [hcmp,hsub]

/-- Every filled actual output observes the last history cell, with the current
presence gate stated openly. Zero latency is covered separately by zero_latency. -/
theorem state_observation (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat) (now : TV)
    (hL : 0 < L) (hk : k < portCount async) (ht : t ≤ T) (hfill : L ≤ t)
    (hnow : sample ins k t = some now) :
    sample ((drawing L async).run ins T) k t =
      (historyState L ins k t)[L-1]?.getD none := by
  rw [after_fill L async ins T k t now hk ht hfill hnow]
  have hidx : L-1 < L := by omega
  have hlt : L-1 < t := by omega
  have hsub : t-1-(L-1) = t-L := by omega
  simp [historyState,hidx,hlt,hsub]

/-- Every input clock event is delivered at its unique shifted clock on the same
physical port, assuming only the necessary input-side presence at delivery. -/
theorem delivery (L : Nat) (async : Bool) (ins : Streams) (T k s : Nat) (v now : TV)
    (hk : k < portCount async) (hT : s+L ≤ T)
    (hs : sample ins k s = some v) (hnow : sample ins k (s+L) = some now) :
    sample ((drawing L async).run ins T) k (s+L) = some v := by
  rw [after_fill L async ins T k (s+L) now hk hT (by omega) hnow]
  simpa using hs

/-- Source identity is arithmetic on clock indices, independent of payload equality. -/
theorem source_clock_unique (L t : Nat) (hfill : L ≤ t) :
    ∃! s : Nat, t = s+L := by
  refine ⟨t-L,by omega,?_⟩
  intro s hs
  omega

/-- Distinct source events cannot collide at an output clock; equal payloads do not
weaken this injectivity statement. -/
theorem delivery_injective (L s₁ s₂ : Nat) : s₁+L = s₂+L ↔ s₁ = s₂ := by omega

theorem delivery_order (L s₁ s₂ : Nat) : s₁+L < s₂+L ↔ s₁ < s₂ := by omega

/-- Every physical port uses precisely the same input clock offset, including sync
and dvalid. Alignment is quantified independently of the values on those ports. -/
theorem aligned_delivery (L : Nat) (async : Bool) (ins : Streams) (T s k₁ k₂ : Nat)
    (v₁ v₂ now₁ now₂ : TV) (hk₁ : k₁ < portCount async) (hk₂ : k₂ < portCount async)
    (hT : s+L ≤ T) (hs₁ : sample ins k₁ s = some v₁) (hs₂ : sample ins k₂ s = some v₂)
    (hn₁ : sample ins k₁ (s+L) = some now₁) (hn₂ : sample ins k₂ (s+L) = some now₂) :
    sample ((drawing L async).run ins T) k₁ (s+L) = some v₁ ∧
    sample ((drawing L async).run ins T) k₂ (s+L) = some v₂ :=
  ⟨delivery L async ins T k₁ s v₁ now₁ hk₁ hT hs₁ hn₁,
   delivery L async ins T k₂ s v₂ now₂ hk₂ hT hs₂ hn₂⟩

/-- Productive physical histories are explicit inputs, with no output-side assumption. -/
def physicalInputs (async : Bool) (T : Nat) (values : Nat → Nat → TV) : Streams :=
  (List.range (portCount async)).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => some (values k t)

theorem physicalInputs_sample (async : Bool) (T k t : Nat) (values : Nat → Nat → TV)
    (hk : k < portCount async) (ht : t ≤ T) :
    sample (physicalInputs async T values) k t = some (values k t) := by
  simp [sample,physicalInputs,hk,show t<T+1 by omega]

/-- Parameterized production/delivery for arbitrary legal value streams and horizons,
including L=0 and arbitrary valid-bit patterns. Every source slot is delivered. -/
theorem physical_progress (L : Nat) (async : Bool) (T k s : Nat) (values : Nat → Nat → TV)
    (hk : k < portCount async) (hT : s+L ≤ T) :
    sample ((drawing L async).run (physicalInputs async T values) T) k (s+L) =
      some (values k s) := by
  exact delivery L async (physicalInputs async T values) T k s (values k s)
    (values k (s+L)) hk hT (physicalInputs_sample async T k s values hk (by omega))
    (physicalInputs_sample async T k (s+L) values hk hT)

def one : TV := ⟨{w := 1},1⟩
def zero : TV := ⟨{w := 1},0⟩
def impulse (t : Nat) : TV := ⟨{w := 1},if t = 0 then 1 else 0⟩

/-- Every nonempty accepted signed configuration has a nonzero productive witness at
every source clock, including negative nInputs, arbitrary BRAM settings, and zero delay. -/
theorem productive_witness (p : Config) (hn : p.nInputs ≠ 0) (hl : 0 ≤ p.latency) (s : Nat) :
    ∃ ins outs : Streams, execute p ins (s+p.delay) = .ok outs ∧
      sample outs 0 (s+p.delay) = some one := by
  let ins := physicalInputs p.asyncOn (s+p.delay) (fun _ _ => one)
  refine ⟨ins,(drawing p.delay p.asyncOn).run ins (s+p.delay),?_,?_⟩
  · simp [execute,generated_nonempty p hn hl,Except.map]
  · exact physical_progress p.delay p.asyncOn (s+p.delay) 0 s (fun _ _ => one)
      (by cases p.asyncOn <;> simp [portCount]) (by omega)

/-- Low validity is a value, not absence. It does not prevent a nonzero data event
from being delivered after any latency, including zero. -/
theorem low_valid_does_not_stall (L : Nat) :
    let ins := physicalInputs true L (fun k _ => if k = 3 then zero else one)
    sample ((drawing L true).run ins L) 0 L = some one ∧
    sample ((drawing L true).run ins L) 3 L = some zero := by
  dsimp only
  constructor
  · simpa using physical_progress L true L 0 0 (fun k _ => if k = 3 then zero else one)
      (by decide) (by omega)
  · simpa using physical_progress L true L 3 0 (fun k _ => if k = 3 then zero else one)
      (by decide) (by omega)

/-- An input impulse distinguishes the specified latency from every unequal latency.
Both comparisons use present, well-formed one-bit values throughout. -/
theorem latency_distinguishing_witness (L M : Nat) (hne : L ≠ M) :
    let ins := physicalInputs false L (fun _ t => impulse t)
    sample ((drawing L false).run ins L) 0 L = some one ∧
    sample ((drawing M false).run ins L) 0 L = some zero := by
  dsimp only
  constructor
  · simpa [impulse,one] using physical_progress L false L 0 0 (fun _ t => impulse t)
      (by decide) (by omega)
  · rw [run_sample M false _ L 0 L (by decide) (by omega)]
    simp only [sampleSpec,physicalInputs_sample false L 0 L (fun _ t => impulse t)
      (by decide) (by omega)]
    by_cases h : M ≤ L
    · have hp : L-M ≤ L := by omega
      have hne' : L-M ≠ 0 := by omega
      rw [ite_eq_left h,physicalInputs_sample false L 0 (L-M) (fun _ t => impulse t)
        (by decide) hp]
      simp [impulse,hne',zero]
    · simp [h,impulse,zero]

/-- A concrete counterexample preserves the repository's optional-value obstruction:
past input is present but current absence suppresses its delayed result. -/
theorem missing_current_obstruction :
    sample ((drawing 1 false).run #[#[some one,none]] 1) 0 1 = none ∧
    sample (#[#[some one,none]] : Streams) 0 0 = some one := by
  rw [run_sample 1 false _ 1 0 1 (by decide) (by omega)]
  simp [sampleSpec,sample]

/-- A nonempty zero-latency signed source configuration is retained, rather than
clamped componentwise into the historical natural-number parameter model. -/
theorem signed_zero_latency :
    generate {nInputs := -1,addLatency := -1,multLatency := 0,convLatency := 0,
              bramLatency := -7,async := "on"} = .ok (drawing 0 true) := by
  simp [generation_partition,Config.latency,Config.delay,Config.asyncOn]

/-- Async comparison is case-sensitive and any other resolved string takes three ports. -/
theorem async_case_distinguishing :
    ({async := "ON"} : Config).asyncOn = false ∧
    ({async := "on"} : Config).asyncOn = true := by decide

/-- Every packed bit slice is unchanged; no decoding/packing operation is hidden
inside the coefficient-zero family. -/
theorem packed_lane_preserved (lo width L : Nat) (async : Bool) (ins : Streams)
    (T k t : Nat) (now : TV) (hk : k < portCount async) (ht : t ≤ T)
    (hfill : L ≤ t) (hnow : sample ins k t = some now) :
    (sample ((drawing L async).run ins T) k t).map (fun v => v.bits / 2^lo % 2^width) =
      (sample ins k (t-L)).map (fun v => v.bits / 2^lo % 2^width) :=
  decoding_preserved _ L async ins T k t now hk ht hfill hnow

def signedMarker : TV := ⟨{w := 4,arith := .signed,bp := 2},15⟩
def unsignedMarker : TV := ⟨{w := 8,arith := .unsigned,bp := 0},3⟩

/-- A changing-type history distinguishes the entire past signed value from current
metadata: 4-bit 1111 remains signed -1 with binary point 2, not unsigned 15. -/
theorem signed_metadata_witness :
    sample ((drawing 1 false).run #[#[some signedMarker,some unsignedMarker]] 1) 0 1 =
      some signedMarker ∧ signedMarker.val = -1 ∧ signedMarker.ty.bp = 2 ∧
      signedMarker.ty ≠ unsignedMarker.ty := by
  constructor
  · rw [run_sample 1 false _ 1 0 1 (by decide) (by omega)]
    simp [sampleSpec,sample]
  · decide

/-- Equal adjacent payloads still have distinct source clocks and distinct delivery
slots. Event identity is not reconstructed by comparing payload values. -/
theorem equal_payload_identity_witness (L : Nat) :
    let ins := physicalInputs false (L+1) (fun _ _ => one)
    sample ((drawing L false).run ins (L+1)) 0 L = some one ∧
    sample ((drawing L false).run ins (L+1)) 0 (L+1) = some one ∧
    L-L = 0 ∧ L+1-L = 1 ∧ L ≠ L+1 := by
  dsimp only
  constructor
  · simpa using physical_progress L false (L+1) 0 0 (fun _ _ => one) (by decide) (by omega)
  constructor
  · simpa [Nat.add_comm] using physical_progress L false (L+1) 0 1 (fun _ _ => one)
      (by decide) (by omega)
  omega

/-- Ghost identity of a contributing input event: physical port and source clock.
Startup zeros have no input-event identity. The identity depends on the graph's
clock offset and presence gates, never on equality of payloads. -/
def origin (L : Nat) (ins : Streams) (k t : Nat) : Option (Nat × Nat) :=
  if L ≤ t then
    match sample ins k t with
    | none => none
    | some _ => (sample ins k (t-L)).map fun _ => (k,t-L)
  else none

/-- The ghost event map is connected to the actual runner: after fill, the output
is exactly the value fetched from its recorded source event. -/
theorem run_origin (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T) (hfill : L ≤ t) :
    sample ((drawing L async).run ins T) k t =
      (origin L ins k t).bind (fun e => sample ins e.1 e.2) := by
  rw [run_sample L async ins T k t hk ht]
  cases hn : sample ins k t <;> cases hp : sample ins k (t-L) <;>
    simp [sampleSpec,origin,hfill,hn,hp]

/-- An executable shadow token identifies a physical port and source clock. Positive
bits reserve zero for startup; the width is large enough for every finite token. -/
def eventToken (e : Nat × Nat) : TV :=
  let n := Nat.pair e.1 e.2 + 1
  ⟨{w := n+1},n⟩

/-- Replace present samples by their event tokens, preserving array shape and every
optional presence gate. This is input to the same Netlist.run, not another interpreter. -/
def eventInputs (ins : Streams) : Streams :=
  ins.mapIdx fun k xs => xs.mapIdx fun t v => v.map fun _ => eventToken (k,t)

/-- Decode an actual shadow output. Startup zero has no source event. -/
def decodeEvent (v : TV) : Option (Nat × Nat) :=
  if v.bits = 0 then none else some (Nat.unpair (v.bits-1))

theorem decodeEvent_eventToken (e : Nat × Nat) :
    decodeEvent (eventToken e) = some e := by
  rcases e with ⟨k,t⟩
  simp [decodeEvent,eventToken]

theorem eventToken_injective : Function.Injective eventToken := by
  intro a b h
  have hd := congrArg decodeEvent h
  simpa only [decodeEvent_eventToken,Option.some.injEq] using hd

theorem eventToken_word_bound (e : Nat × Nat) :
    (eventToken e).bits < 2^(eventToken e).ty.w := by
  change Nat.pair e.1 e.2 + 1 < 2^(Nat.pair e.1 e.2 + 1 + 1)
  exact lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self

theorem eventInputs_sample (ins : Streams) (k t : Nat) :
    sample (eventInputs ins) k t = (sample ins k t).map (fun _ => eventToken (k,t)) := by
  cases hk : ins[k]? with
  | none => simp [sample,eventInputs,hk]
  | some xs =>
    cases ht : xs[t]? with
    | none => simp [sample,eventInputs,hk,ht]
    | some v => simp [sample,eventInputs,hk,ht]

/-- Recover the original history's origin from an actual run on injective tokens
with the same presence pattern. This includes startup and both absence cases without
a fill or service premise. The shadow observation is separate from ordinary hardware. -/
theorem run_event_origin (L : Nat) (async : Bool) (ins : Streams) (T k t : Nat)
    (hk : k < portCount async) (ht : t ≤ T) :
    (sample ((drawing L async).run (eventInputs ins) T) k t).bind decodeEvent =
      origin L ins k t := by
  rw [run_sample L async (eventInputs ins) T k t hk ht]
  by_cases hfill : L ≤ t
  · cases hn : sample ins k t <;> cases hp : sample ins k (t-L) <;>
      simp [sampleSpec,eventInputs_sample,origin,hfill,hn,hp,decodeEvent_eventToken]
  · cases hn : sample ins k t <;>
      simp [sampleSpec,eventInputs_sample,origin,hfill,hn,decodeEvent]

/-- An origin records the same physical port and exact clock offset, independently
of the source event's value, metadata, or equality to neighboring values. -/
theorem origin_identity (L : Nat) (ins : Streams) (k t j s : Nat)
    (h : origin L ins k t = some (j,s)) : j = k ∧ t = s+L := by
  by_cases hf : L ≤ t
  · cases hn : sample ins k t with
    | none => simp [origin,hf,hn] at h
    | some now =>
      cases hp : sample ins k (t-L) with
      | none => simp [origin,hf,hn,hp] at h
      | some past =>
        have he : (k,t-L) = (j,s) := by simpa [origin,hf,hn,hp] using h
        have hj := congrArg Prod.fst he
        have hs := congrArg Prod.snd he
        simp only at hj hs
        exact ⟨hj.symm,by omega⟩
  · simp [origin,hf] at h

/-- No source event can occur at two distinct output slots, even if other input
events have identical payloads. This property is of the run-connected origin map. -/
theorem origin_no_duplication (L : Nat) (ins : Streams) (k₁ t₁ k₂ t₂ j s : Nat)
    (h₁ : origin L ins k₁ t₁ = some (j,s))
    (h₂ : origin L ins k₂ t₂ = some (j,s)) : (k₁,t₁) = (k₂,t₂) := by
  obtain ⟨hp₁,ht₁⟩ := origin_identity L ins k₁ t₁ j s h₁
  obtain ⟨hp₂,ht₂⟩ := origin_identity L ins k₂ t₂ j s h₂
  exact Prod.ext (by omega) (by omega)

theorem origin_order (L : Nat) (ins : Streams) (k t₁ t₂ s₁ s₂ : Nat)
    (h₁ : origin L ins k t₁ = some (k,s₁))
    (h₂ : origin L ins k t₂ = some (k,s₂)) : t₁ < t₂ ↔ s₁ < s₂ := by
  have ht₁ := (origin_identity L ins k t₁ k s₁ h₁).2
  have ht₂ := (origin_identity L ins k t₂ k s₂ h₂).2
  omega

/-- No loss under the exact input-side service condition: both the value and the
input event's identity appear at the prescribed output clock and same port. -/
theorem event_delivery (L : Nat) (async : Bool) (ins : Streams) (T k s : Nat) (v now : TV)
    (hk : k < portCount async) (hT : s+L ≤ T)
    (hs : sample ins k s = some v) (hnow : sample ins k (s+L) = some now) :
    sample ((drawing L async).run ins T) k (s+L) = some v ∧
      origin L ins k (s+L) = some (k,s) := by
  constructor
  · exact delivery L async ins T k s v now hk hT hs hnow
  · simp [origin,hnow,hs]

/-- Same-valued adjacent events remain distinguished by the run-connected ghost
map. This witnesses identity beyond a value-only trace. -/
theorem equal_payload_distinct_events (L : Nat) :
    let ins := physicalInputs false (L+1) (fun _ _ => one)
    sample ((drawing L false).run ins (L+1)) 0 L = some one ∧
    sample ((drawing L false).run ins (L+1)) 0 (L+1) = some one ∧
    origin L ins 0 L = some (0,0) ∧ origin L ins 0 (L+1) = some (0,1) ∧
    (0,0) ≠ ((0,1) : Nat × Nat) := by
  dsimp only
  have hk : 0 < portCount false := by decide
  have h₀ := event_delivery L false (physicalInputs false (L+1) (fun _ _ => one))
    (L+1) 0 0 one one hk (by omega)
    (physicalInputs_sample false (L+1) 0 0 (fun _ _ => one) hk (by omega))
    (physicalInputs_sample false (L+1) 0 (0+L) (fun _ _ => one) hk (by omega))
  have h₁ := event_delivery L false (physicalInputs false (L+1) (fun _ _ => one))
    (L+1) 0 1 one one hk (by omega)
    (physicalInputs_sample false (L+1) 0 1 (fun _ _ => one) hk (by omega))
    (physicalInputs_sample false (L+1) 0 (1+L) (fun _ _ => one) hk (by omega))
  simpa [Nat.add_comm] using And.intro h₀.1
    (And.intro h₁.1 (And.intro h₀.2 (And.intro h₁.2 (by decide : (0,0) ≠ ((0,1) : Nat × Nat)))))

/-- Equal ordinary payloads have distinct origins recovered by two observations of
the actual token-input run. No identity field is asserted in the ordinary payload run. -/
theorem equal_payload_shadow_events (L : Nat) :
    let ins := physicalInputs false (L+1) (fun _ _ => one)
    sample ((drawing L false).run ins (L+1)) 0 L = some one ∧
    sample ((drawing L false).run ins (L+1)) 0 (L+1) = some one ∧
    (sample ((drawing L false).run (eventInputs ins) (L+1)) 0 L).bind decodeEvent =
      some (0,0) ∧
    (sample ((drawing L false).run (eventInputs ins) (L+1)) 0 (L+1)).bind decodeEvent =
      some (0,1) ∧
    (sample ((drawing L false).run (eventInputs ins) (L+1)) 0 L).bind decodeEvent ≠
      (sample ((drawing L false).run (eventInputs ins) (L+1)) 0 (L+1)).bind decodeEvent := by
  have h := equal_payload_distinct_events L
  dsimp only at h ⊢
  have h₀ := run_event_origin L false (physicalInputs false (L+1) (fun _ _ => one))
    (L+1) 0 L (by decide) (by omega)
  have h₁ := run_event_origin L false (physicalInputs false (L+1) (fun _ _ => one))
    (L+1) 0 (L+1) (by decide) (by omega)
  rw [h.2.2.1] at h₀
  rw [h.2.2.2.1] at h₁
  refine ⟨h.1,h.2.1,h₀,h₁,?_⟩
  rw [h₀,h₁]
  decide

theorem witness_word_bounds :
    one.bits < 2^one.ty.w ∧ zero.bits < 2^zero.ty.w ∧
    signedMarker.bits < 2^signedMarker.ty.w ∧ unsignedMarker.bits < 2^unsignedMarker.ty.w := by
  decide

end Casper.Blocks.TwiddleCoeffZero
