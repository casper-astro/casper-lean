import CasperLean.Core.Ports
import CasperLean.Blocks.SharedBramSource
import CasperLean.Blocks.SharedBramTypes
import CasperLean.Blocks.SharedBramMemory

/-!
The public resolved model family. `blockRun` executes Outputs followed by
Update for each cycle, with every mask choice and the resolved bus retained. It is polymorphic in resolved memory
payloads, so its refinement does not assume a lossless Float64 conversion.
`wordRun` additionally represents the two exact lane permutations at the public
pins; it is a separate exact-word profile, not an assertion that MATLAB double
storage preserves every 64/128-bit word. No theorem asserts HDL equivalence.
-/
namespace Casper.SharedBram

universe u

def pipeline (c : Config) : Latency := effectiveLatency c.bus c.prim c.core

/-- Success of this adapter means a natural exponent was resolved, not that a
vendor has accepted every child block or a raw MATLAB expression. -/
structure ResolvedConfig where
  config : Config
  depthBits : Nat
  dimension : config.addrWidth = Int.ofNat depthBits

def ResolvedConfig.depth (c : ResolvedConfig) : Nat := 2 ^ c.depthBits

def resolveConfig (c : Config) : Option ResolvedConfig :=
  if h : 0 ≤ c.addrWidth then
    some ⟨c, c.addrWidth.toNat, by change c.addrWidth = (c.addrWidth.toNat : Int); omega⟩
  else none

theorem configuration_coverage (c : Config) :
    (c.width = .w8 ∨ c.width = .w16 ∨ c.width = .w32 ∨
      c.width = .w64 ∨ c.width = .w128) ∧
    (c.signed = false ∨ c.signed = true) ∧
    (c.optimization = .minimumArea ∨ c.optimization = .lowPower) ∧
    ((c.addrWidth < 0 ∧ resolveConfig c = none) ∨
      (0 ≤ c.addrWidth ∧ ∃ r, resolveConfig c = some r ∧ r.config = c)) ∧
    (c.bus = .standalone ∨ c.bus = .wishbone ∨ c.bus = .axi) ∧
    (callbackDelay c.bus c.prim c.core =
      if c.bus = .axi then 1 else requestedLatency c.prim c.core) := by
  refine ⟨width_partition c.width, ?_, ?_, ?_, ?_,
    callbackDelay_source_pipeline c.bus c.prim c.core⟩
  · cases c.signed <;> simp
  · cases c.optimization <;> simp
  · by_cases h : 0 ≤ c.addrWidth
    · refine Or.inr ⟨h, ⟨c, c.addrWidth.toNat, ?_⟩, ?_, rfl⟩
      · change c.addrWidth = (c.addrWidth.toNat : Int)
        omega
      · simp [resolveConfig, h]
    · exact Or.inl ⟨by omega, by simp [resolveConfig, h]⟩
  · cases c.bus <;> simp

theorem resolved_depth_positive (c : ResolvedConfig) : 0 < c.depth := by
  exact Nat.two_pow_pos c.depthBits

theorem zero_address_bits_has_one_cell :
    (ResolvedConfig.mk { addrWidth := 0 } 0 rfl).depth = 1 := rfl

theorem configuration_has_no_empty_success (c : ResolvedConfig) : c.depth ≠ 0 := by
  have := resolved_depth_positive c
  omega

theorem lag_matches_source (c : Config) : lag (pipeline c) = callbackDelay c.bus c.prim c.core := by
  rfl

def blockRun (c : ResolvedConfig) (zero : α) (initial : List α)
    (h : List (Request α c.depth)) : ScalarState α c.depth :=
  scalarRun zero c.config.bus (pipeline c.config) initial h

/-- Complete cycle contract for every resolved bus, dimension and mask mode.
    Every memory cell, occupied FIFO position and Outputs result is characterized
    by an independent last-write search and the bus-specific read prefix. -/
theorem complete_contract (c : ResolvedConfig) (zero : α) (initial : List α)
    (h : List (Request α c.depth)) :
    (blockRun c zero initial h).memory = (fun a => (cellSpec zero initial h a).value) ∧
    (blockRun c zero initial h).newest = sampleValue zero (readSpec zero initial c.config.bus h) ∧
    (blockRun c zero initial h).middle =
      sampleValue zero (if pipeline c.config = .three then
        readSpec zero initial c.config.bus (h.drop 1) else none) ∧
    (blockRun c zero initial h).oldest =
      sampleValue zero (match pipeline c.config with
       | .one => none
       | .two => readSpec zero initial c.config.bus (h.drop 1)
       | .three => readSpec zero initial c.config.bus (h.drop 2)) ∧
    (blockRun c zero initial h).output =
      publicOutputSpec zero initial c.config.bus (pipeline c.config) h :=
  scalar_complete_contract zero c.config.bus (pipeline c.config) initial h

theorem all_configurations_productive (c : ResolvedConfig) (zero value : α)
    (initial : List α) (t : Nat) :
    ∃ input : Nat → Request α c.depth,
      (blockRun c zero initial
        (history input (t + 1 + callbackDelay c.config.bus c.config.prim c.config.core + 1))).output =
          some value := by
  simpa only [blockRun, lag_matches_source] using
    productive_all_depths zero value c.depth (resolved_depth_positive c)
      c.config.bus (pipeline c.config) initial t

def zeroWord (w : Width) : Word w := fun _ => 0

def mungeRequest {w : Width} (q : Request (Word w) depth) : Request (Word w) depth :=
  ⟨q.address, reverseLanes q.data, q.write⟩

def wordRun (c : ResolvedConfig) (initial : List (Word c.config.width))
    (h : List (Request (Word c.config.width) c.depth)) :
    ScalarState (Word c.config.width) c.depth :=
  blockRun c (zeroWord c.config.width) initial (h.map mungeRequest)

def wordOutput {w : Width} (s : ScalarState (Word w) depth) : Option (Word w) :=
  s.output.map reverseLanes

def wordSpec (c : ResolvedConfig) (initial : List (Word c.config.width))
    (h : List (Request (Word c.config.width) c.depth)) : Option (Word c.config.width) :=
  (publicOutputSpec (zeroWord c.config.width) initial c.config.bus (pipeline c.config)
    (h.map mungeRequest)).map reverseLanes

theorem word_complete_contract (c : ResolvedConfig) (initial : List (Word c.config.width))
    (h : List (Request (Word c.config.width) c.depth)) :
    wordOutput (wordRun c initial h) = wordSpec c initial h := by
  exact congrArg (Option.map reverseLanes)
    (complete_contract c (zeroWord c.config.width) initial (h.map mungeRequest)).2.2.2.2

theorem history_map_munge {w : Width} (input : Nat → Request (Word w) depth) (t : Nat) :
    (history input t).map mungeRequest = history (fun k => mungeRequest (input k)) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history, ih]

/-- On write-first buses, arbitrary word payloads survive both permutations in the
resolved exact-word profile. The event is t even when payloads coincide. Wishbone
read-before-write behavior is covered by the independent read-history contract. -/
theorem word_write_delivery (c : ResolvedConfig) (initial : List (Word c.config.width))
    (input : Nat → Request (Word c.config.width) c.depth) (t : Nat)
    (hw : (input t).write = true) (writeFirst : c.config.bus ≠ .wishbone) :
    wordOutput (wordRun c initial
      (history input (t + callbackDelay c.config.bus c.config.prim c.config.core + 1))) =
        some (input t).data := by
  unfold wordOutput wordRun blockRun
  rw [history_map_munge, ← lag_matches_source c.config, scalar_event_delivery]
  simp [observedSample, readHistory, writeFirst, history, cellSpec_cons, mungeRequest, hw,
    reverseLanes_involutive]

theorem decoded_write_delivery (c : ResolvedConfig) (initial : List (Word c.config.width))
    (input : Nat → Request (Word c.config.width) c.depth) (t : Nat)
    (hw : (input t).write = true) (writeFirst : c.config.bus ≠ .wishbone) :
    (wordOutput (wordRun c initial
      (history input (t + callbackDelay c.config.bus c.config.prim c.config.core + 1)))).map
        (decodedValue c.config.signed c.config.binPoint) =
      some (decodedValue c.config.signed c.config.binPoint (input t).data) := by
  rw [word_write_delivery c initial input t hw writeFirst]
  rfl

/-- Initialization is internal/raw: the source deliberately does not apply the
input lane permutation to initial values. This lemma keeps that distinction. -/
theorem initial_values_not_input_munged (c : ResolvedConfig)
    (initial : List (Word c.config.width)) (a : Fin c.depth) :
    (wordRun c initial []).memory a = initial[a.val]?.getD (zeroWord c.config.width) := by
  rfl

theorem simulation_address_passthrough {w : Width} (q : Request (Word w) depth) :
    (mungeRequest q).address = q.address := rfl

/-- One optional register delays the output by a further full cycle. -/
theorem single_register_delay_fixed :
    let write : Request Nat 1 := ⟨⟨0, by decide⟩, 7, true⟩
    let read : Request Nat 1 := ⟨⟨0, by decide⟩, 0, false⟩
    (scalarRun 0 .standalone .one [] [read, write]).output = some 7 ∧
    (scalarRun 0 .standalone .two [] [read, write]).output = some 0 := by decide

/-- Payload-independent source behavior depends only on resolved bus and latency;
    format, optimization and scheduling bridges remain separately scoped. -/
theorem scalar_metadata_independent (c d : Config) (sameBus : c.bus = d.bus)
    (sameLatency : pipeline c = pipeline d) (zero : α) (initial : List α)
    (h : List (Request α depth)) :
    scalarRun zero c.bus (pipeline c) initial h =
      scalarRun zero d.bus (pipeline d) initial h := by
  rw [sameBus, sameLatency]

/-- Representation of the four public pins, including the absence of a reset,
read enable, validity or backpressure pin. Names agree with the exact SLX edges. -/
def publicInputs : List String := ["addr", "data_in", "we"]
def publicOutputs : List String := ["data_out"]

theorem public_interface : publicInputs.length = 3 ∧ publicOutputs = ["data_out"] ∧
    ¬ "reset" ∈ publicInputs ∧ ¬ "enable" ∈ publicInputs ∧ ¬ "valid" ∈ publicOutputs := by
  decide

end Casper.SharedBram

namespace Casper.SharedBram
namespace Simulink
open Casper.Simulink

def outputs (c : ResolvedConfig) : Ports :=
  bus (Fin c.config.width.laneCount) (packed c.config.width.laneBits)

def inputs (c : ResolvedConfig) : Ports :=
  join (single (unsignedTy c.depthBits)) (join (outputs c) (single flagTy))

def request (c : ResolvedConfig) (x : PortFrame (inputs c)) :
    Request (Word c.config.width) c.depth :=
  ⟨⟨(x.data (.inl ())).toNat, (x.data (.inl ())).isLt⟩,
    fun i => x.data (.inr (.inl i)), (x.data (.inr (.inr ()))).getLsbD 0⟩

/-- Tick t observes Outputs on the request at t, after t prior Updates. -/
def block (c : ResolvedConfig) (initial : List (Word c.config.width)) :
    SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t =>
    let zero := zeroWord c.config.width
    let s := memoryRun zero c.config.bus (pipeline c.config) initial
      ((history (request c ∘ x) (t + 1)).map mungeRequest)
    ⟨(wordOutput (eraseState zero s)).getD zero,
      (s.output.map fun sample => (x sample.event).sync).getD false⟩⟩

theorem spec (c : ResolvedConfig) (initial : List (Word c.config.width))
    (x : Stream (inputs c)) (t : Nat) :
    ((block c initial).run x t).data =
      (wordSpec c initial (history (request c ∘ x) (t + 1))).getD (zeroWord c.config.width) := by
  simp only [block, run_erasure]
  exact congrArg (fun v => v.getD (zeroWord c.config.width))
    (word_complete_contract c initial (history (request c ∘ x) (t + 1)))

theorem sync (c : ResolvedConfig) (initial : List (Word c.config.width)) :
    SyncContract (block c initial) (callbackDelay c.config.bus c.config.prim c.config.core) := by
  rw [← lag_matches_source c.config]
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  simp only [pulses, block, PortFrame.sync, outputs, bus, Bool.true_and, history_map_munge,
    all_output_events, shift]
  split
  · rw [ite_eq_right (by omega)]
    rfl
  · rw [ite_eq_left (by omega)]
    have h : t + 1 - lag (pipeline c.config) - 1 = t - lag (pipeline c.config) := by omega
    rw [h]
    rfl

end Simulink
end Casper.SharedBram
