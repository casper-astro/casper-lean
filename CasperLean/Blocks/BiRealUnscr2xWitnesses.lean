import CasperLean.Blocks.BiRealUnscr2xMaps
import CasperLean.Blocks.BiRealUnscr2xControl
import CasperLean.Blocks.ReorderFamilyCircuit
import CasperLean.Blocks.BiRealUnscr2xModel

/-!
Closed source-child witnesses. These compute the accepted memory interpreter,
including startup origins, CASPER-009 aligned small-FFT child delays, and
CASPER-048 saturated arithmetic at the positive endpoint.
They do not identify a Python trace or an ideal frame permutation with hardware.
-/
namespace Casper.BiRealUnscr2x.Witnesses

def childRaw (k : Nat) (odd : Bool) : ReorderFamily.RawConfig :=
  { map := if odd then oddMap k else evenMap k,
    mapLatency := if odd && k == 1 then 2 else 1,
    bramLatency := 2 }

def childConfig (k : Nat) (odd : Bool) : ReorderFamily.Resolved :=
  ReorderFamily.resolveEmission (ReorderFamily.makeRawPlan (childRaw k odd)
    (if odd then (if k = 0 then 1 else 2) else if k ≤ 1 then 1 else 2))

def sourceTrace (stall : Option Nat) (t : Nat) : ReorderFamily.Input :=
  { sync := t == 0, en := t != 0 && some t != stall,
    data := fun _ => ⟨t, 8, false, 0⟩ }

def initialMemory : Nat → ReorderFamily.LaneData :=
  fun _ _ => ⟨0, 8, false, 0⟩

def childOutput (k : Nat) (odd : Bool) (stall : Option Nat) (t : Nat) :
    ReorderFamily.Output :=
  ReorderFamily.circuitAt (childConfig k odd) (sourceTrace stall) initialMemory t

theorem fft_two_children_resolve :
    ReorderFamily.resolve (childRaw 1 false) = .ready (childConfig 1 false) ∧
    ReorderFamily.resolve (childRaw 1 true) = .ready (childConfig 1 true) := by decide

theorem fft_three_children_resolve :
    ReorderFamily.resolve (childRaw 2 false) = .ready (childConfig 2 false) ∧
    ReorderFamily.resolve (childRaw 2 true) = .ready (childConfig 2 true) := by decide

/-- Post-CASPER-009 witness: `odd_latency = 2` at `FFTSize = 2` aligns both
children to identical output delay 5 and simultaneous valid assertion at clock 6. -/
theorem fft_two_equal_child_delays :
    ReorderFamily.outputDelay (childConfig 1 false) = 5 ∧
    ReorderFamily.outputDelay (childConfig 1 true) = 5 ∧
    (childOutput 1 false none 5).valid = false ∧
    (childOutput 1 true none 5).valid = false ∧
    (childOutput 1 false none 6).valid = true ∧
    (childOutput 1 true none 6).valid = true := by decide

theorem fft_three_equal_child_delays :
    ReorderFamily.outputDelay (childConfig 2 false) = 4 ∧
    ReorderFamily.outputDelay (childConfig 2 true) = 4 := by decide

theorem valid_before_written_origin :
    (childOutput 2 false none 5).valid = true ∧
    (childOutput 2 false none 5).origin = none := by decide

/-- Post-CASPER-009 witness: both `FFTSize = 2` reorder children assert `syncOut`
at the exact same clock 7. -/
theorem fft_two_aligned_sync_clocks :
    (childOutput 1 false none 6).syncOut = false ∧
    (childOutput 1 true none 6).syncOut = false ∧
    (childOutput 1 false none 7).syncOut = true ∧
    (childOutput 1 true none 7).syncOut = true := by decide

theorem fft_two_source_origin_sequence :
    (childOutput 1 false none 8).origin = some 1 ∧
    (childOutput 1 false none 9).origin = some 2 ∧
    (childOutput 1 true none 8).origin = some 2 ∧
    (childOutput 1 true none 9).origin = some 1 ∧
    (childOutput 1 true none 10).origin = some 4 := by decide

/-- Post-CASPER-009 witness: an input stall at clock 4 drops `valid` on both
`FFTSize = 2` children at the same clock 9 and resumes both at clock 10. -/
theorem async_stall_aligned_valid_clocks :
    (childOutput 1 false (some 4) 8).valid = true ∧
    (childOutput 1 true (some 4) 8).valid = true ∧
    (childOutput 1 false (some 4) 9).valid = false ∧
    (childOutput 1 true (some 4) 9).valid = false ∧
    (childOutput 1 false (some 4) 10).valid = true ∧
    (childOutput 1 true (some 4) 10).valid = true := by decide

theorem async_stall_retains_distinct_origins :
    (childOutput 1 false (some 4) 10).origin = some 2 ∧
    (childOutput 1 true (some 4) 10).origin = some 1 ∧
    (childOutput 1 true (some 4) 11).origin = some 5 := by decide

def parameters (k : Nat) : Parameters :=
  { nInputs := 1, fftSize := (k + 1 : Nat), nBits := 4, binaryPoint := 3,
    async := "on", addLatency := 0, convLatency := 0, bramLatency := 2 }

def config (k : Nat) : Config :=
  makeConfig (parameters k) (childConfig k false) (childConfig k true)

def input (stall : Option Nat) (t : Nat) : Input :=
  { sync := t == 0, en := t != 0 && some t != stall,
    even := ⟨t, 8, false, 0⟩, odd := ⟨t, 8, false, 0⟩ }

def initial : Nat → ReorderFamily.Word := fun _ => ⟨0, 8, false, 0⟩

theorem parent_classes_resolve :
    resolve (parameters 1) = .circuit (config 1) ∧
    resolve (parameters 2) = .circuit (config 2) := by decide

theorem small_counter_uses_even_valid :
    count (config 1) (evenOutput (config 1) (input (some 4)) initial) 9 = 1 ∧
    count (config 1) (evenOutput (config 1) (input (some 4)) initial) 10 = 1 := by decide

theorem small_valid_is_wall_clock_pipeline :
    (run (config 1) (input (some 4)) initial initial 9).dvalid = some true ∧
    (run (config 1) (input (some 4)) initial initial 10).dvalid = some false ∧
    (run (config 1) (input (some 4)) initial initial 11).dvalid = some true := by decide

/-- Post-CASPER-009 witness: at `FFTSize = 2`, clock 10 now pairs even origin 2
with odd origin 2 (instead of the pre-fix 1-cycle-misaligned odd origin 1). -/
theorem fft_two_pairing_retains_source_identity :
    (run (config 1) (input none) initial initial 9).origins =
      some (some (false, 1), some (false, 1)) ∧
    (run (config 1) (input none) initial initial 10).origins =
      some (some (false, 2), some (true, 2)) := by decide

theorem stalled_pairing_retains_source_identity :
    (run (config 1) (input (some 4)) initial initial 11).origins =
      some (some (false, 2), some (true, 2)) := by decide

theorem equal_payloads_do_not_erase_stream_identity :
    (input none 2).even = (input none 2).odd ∧
    (run (config 2) (input none) initial initial 12).origins =
      some (some (false, 2), some (true, 2)) := by decide

/-- Structural wiring witness: `oddDelay` samples `odd.valid` (not `even.valid`),
demonstrated directly on distinct synthetic child valid streams. -/
theorem odd_register_uses_odd_valid_wire :
    let evenSynth : Nat → ReorderFamily.Output :=
      fun t => { syncOut := false, valid := t == 0, data := [⟨t, 8, false, 0⟩], origin := some t }
    let oddSynth : Nat → ReorderFamily.Output :=
      fun t => { syncOut := false, valid := t == 1, data := [⟨t, 8, false, 0⟩], origin := some t }
    ((oddDelay (config 1) oddSynth 2).bind (fun event => event.origin)) = some 1 ∧
    (enabledCell (counterEnable (config 1) evenSynth)
      (fun t => (oddSynth t).origin) 2) = some 0 := by
  decide

theorem stalled_sync_waits_for_valid_and_clock_edge :
    (evenOutput (config 2) (input (some 4)) initial 8).syncOut = true ∧
    (evenOutput (config 2) (input (some 4)) initial 8).valid = false ∧
    counterReset (config 2) (evenOutput (config 2) (input (some 4)) initial) 8 = false ∧
    counterReset (config 2) (evenOutput (config 2) (input (some 4)) initial) 9 = true ∧
    count (config 2) (evenOutput (config 2) (input (some 4)) initial) 9 = 3 ∧
    count (config 2) (evenOutput (config 2) (input (some 4)) initial) 10 = 0 ∧
    (run (config 2) (input (some 4)) initial initial 9).syncOut = some false ∧
    (run (config 2) (input (some 4)) initial initial 10).syncOut = some true := by decide

def endpointInput (t : Nat) : Input :=
  { sync := t == 0, en := t != 0,
    even := ⟨128, 8, false, 0⟩, odd := ⟨112, 8, false, 0⟩ }

def firstLaneValues (out : Blocks.HilbertFamily.Outputs Int (config 2).lanes) :
    Int × Int × Int × Int :=
  ((out.even ⟨0, by decide⟩).re, (out.even ⟨0, by decide⟩).im,
    (out.odd ⟨0, by decide⟩).re, (out.odd ⟨0, by decide⟩).im)

/-- Post-CASPER-048 witness: at the 4-bit full-scale positive half-difference
endpoint `(7 - (-8)) / 2 = 7.5 -> roundHalf = 8`, Hilbert now saturates to `+7`
(packed low nibble `7`) instead of wrapping to `-8` (packed `8`). -/
theorem signed_ties_even_saturate_endpoint :
    (run (config 2) endpointInput initial initial 11).data.map firstLaneValues =
      some (0, 0, 0, 7) ∧
    (run (config 2) endpointInput initial initial 11).pol13 = some ⟨0, 8, false, 0⟩ ∧
    (run (config 2) endpointInput initial initial 11).pol24 = some ⟨7, 8, false, 0⟩ := by
  decide

end Casper.BiRealUnscr2x.Witnesses
