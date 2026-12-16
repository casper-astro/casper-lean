/- Compatibility with the repository's existing natural-parameter generator and actual runner.
No historical declaration is changed. Signed and zero-aggregate extensions are separate. -/
import CasperLean.Blocks.TwiddleCoeffZeroProperties
import CasperLean.Blocks.TwiddleCoeffZeroProofs

namespace Casper.Blocks.TwiddleCoeffZero
open Casper.HW Casper.HW.Netlist

/-- Exact embedding of the older natural-parameter model into the complete resolver. -/
def legacyConfig (p : TwiddleP) : Config where
  nInputs := p.nInputs
  addLatency := p.addLatency
  multLatency := p.multLatency
  bramLatency := p.bramLatency
  convLatency := p.convLatency
  async := if p.async then "on" else "off"

theorem legacy_latency (p : TwiddleP) : (legacyConfig p).latency = (p.latencyS : Int) := by
  simp [legacyConfig,Config.latency,TwiddleP.latencyS]

theorem legacy_delay (p : TwiddleP) : (legacyConfig p).delay = p.latencyS := by
  simp [Config.delay,legacy_latency]

theorem legacy_async (p : TwiddleP) : (legacyConfig p).asyncOn = p.async := by
  cases h : p.async <;> simp [legacyConfig,Config.asyncOn,h]

theorem legacy_legal (p : TwiddleP) : 0 ≤ (legacyConfig p).latency := by
  simp only [legacyConfig,Config.latency]
  omega

private theorem legacy_stream (p : TwiddleP) (ins : Streams) (T k : Nat) :
    twiddleCoeff0Stream p ins T k = streamSpec p.latencyS ins T k := by
  apply Array.ext
  · simp [twiddleCoeff0Stream,twiddleCoeff0Stage,runBlockStreams,streamSpec]
  · intro t ht ht'
    have h : t < T+1 := by simpa [streamSpec] using ht'
    have hp : t-p.latencyS < T+1 := by omega
    simp [twiddleCoeff0Stream,twiddleCoeff0Stage,runBlockStreams,twiddleSimpleInput,
      streamSpec,sampleSpec,sample,h,hp]
    cases (ins[k]?.bind (·[t]?)).getD none <;> rfl

private theorem legacy_streams (p : TwiddleP) (ins : Streams) (T : Nat) :
    twiddleCoeff0Streams p ins T = spec p.latencyS p.async ins T := by
  cases h : p.async <;> simp [twiddleCoeff0Streams,spec,h,legacy_stream]

/-- Both graph identifiers render the exact same source blocks, primitive parameters,
ports, and wires; differences of node type do not hide a structural alteration. -/
theorem legacy_graph (p : TwiddleP) :
    (twiddleCoeff0Drawing p).toJson = (drawing p.latencyS p.async).toJson := by
  cases h : p.async <;>
    simp [twiddleCoeff0Drawing,drawing,Netlist.toJson,twName,nodeName,h]

/-- Proven equality of the two actual public runners, not an asserted equivalence
between recursive eval and the optimized runner. -/
theorem legacy_drawing_runner (p : TwiddleP) (ins : Streams) (T : Nat) :
    (twiddleCoeff0Drawing p).run ins T = (drawing p.latencyS p.async).run ins T := by
  rw [twiddleCoeff0Drawing_run,drawing_run_spec]
  exact legacy_streams p ins T

/-- Complete independent contract for every old TwiddleP value and every optional
history, including the original empty branch. -/
theorem legacy_runner_contract (p : TwiddleP) (fuel T : Nat) (ins : Streams) :
    Netlist.sem fuel (twiddleCoeff0 p) ins T =
      if p.nInputs = 0 then #[] else spec p.latencyS p.async ins T := by
  by_cases hz : p.nInputs = 0
  · simp [hz,twiddleCoeff0_zero_sem p hz]
  · rw [twiddleCoeff0_sem p (by omega)]
    simp [hz,legacy_streams]

/-- The complete signed resolver conservatively extends the historical runner on
all its natural-valued configurations; other TwiddleP union fields remain irrelevant. -/
theorem legacy_execution (p : TwiddleP) (fuel T : Nat) (ins : Streams) :
    execute (legacyConfig p) ins T = .ok (Netlist.sem fuel (twiddleCoeff0 p) ins T) := by
  rw [complete_contract,legacy_runner_contract]
  have hlegal : ¬(legacyConfig p).latency < 0 := by have := legacy_legal p; omega
  simp only [contract, legacy_delay, legacy_async, hlegal, ↓reduceIte]
  by_cases hz : p.nInputs = 0 <;> simp [legacyConfig, hz]

/-- The existing butterfly sub-library dispatch is connected to the new independent
contract for every productive historical configuration. -/
theorem legacy_dispatch (p : TwiddleP) (hn : 0 < p.nInputs) :
    subSem (twiddle "twiddle_coeff_0" p) =
      .ok (fun ins T => spec p.latencyS p.async ins T) := by
  rw [twiddleCoeff0_subSem p hn]
  congr 1
  funext ins T
  exact legacy_streams p ins T

/-- Preserved historical raw-parser limitation: negative n_inputs is clamped to zero.
The new signed resolver retains its nonempty source branch instead. -/
theorem historical_negative_parser_boundary :
    (TwiddleP.ofParams "twiddle_coeff_0"
      (fun k => if k = "n_inputs" then some "-1" else none)).nInputs = 0 ∧
    generate {nInputs := -1} = .ok (drawing 6 false) := by
  constructor
  · simp only [TwiddleP.ofParams, ↓reduceIte, Option.bind_some, Int.toNat_eq_zero]
    simp only [String.toInt?, String.Slice.toInt?]
    split
    · rename_i rest _
      cases rest.toNat? with
      | none => simp
      | some n =>
        simp only [Option.map_some, Option.getD_some]
        cases n with
        | zero => simp [Int.negOfNat]
        | succ k => simp [Int.negOfNat]; omega
    · have hfalse : "-1".toSlice.isNat = false := by simp [String.Slice.isNat]
      simp [String.Slice.toNat?, hfalse]
  · simp [generation_partition,Config.latency,Config.delay,Config.asyncOn]

end Casper.Blocks.TwiddleCoeffZero
