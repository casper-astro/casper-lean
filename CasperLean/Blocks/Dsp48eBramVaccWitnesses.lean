import CasperLean.Blocks.Dsp48eBramVaccModel
import CasperLean.Blocks.Dsp48eBramVaccConfiguration

/-! Distinguishing executable witnesses for latency, order, startup, edge timing,
held-high control and modular feedback. These are kernel `decide` proofs about
the physical represented runner, not tests used as a substitute for the general
trace contract. No native-decide oracle or vendor execution is involved. -/

namespace Casper.Dsp48eBramVacc

set_option maxRecDepth 4096

def witnessConfig8 : Config :=
  ⟨6, 8, 0, .unsigned, by decide, by decide, by decide, by decide⟩

def witnessRamp (request : Nat → Bool) (t : Nat) : Input :=
  ⟨request t, Int.ofNat (t + 1)⟩

def witnessNoPulse : Nat → Input := witnessRamp (fun _ => false)

def witnessPulse6 : Nat → Input := witnessRamp (fun t => t == 6)

def witnessHeldHigh : Nat → Input := witnessRamp (fun _ => true)

def witnessConstant (value : Int) (_ : Nat) : Input := ⟨false, value⟩

def witnessWindow (c : Config) (xs : Nat → Input) (start count : Nat) :
    List (Bool × Nat) :=
  (List.range count).map fun i =>
    let s := run c xs (start + i)
    (outputValid c s, outputBits c s)

/-- The emitted startup words are present, zero and marked valid, despite the
absence of a request. An optional-token startup convention would differ. -/
theorem startup_valid_zero_witness :
    witnessWindow witnessConfig8 witnessNoPulse 0 6 =
      [(true, 0), (true, 0), (true, 0), (true, 0), (true, 0), (true, 0)] := by
  decide

/-- Six distinct payloads identify the source events; equality cannot hide a
shifted, repeated, dropped or reordered event in this distinguishing trace. -/
theorem latency_and_order_witness :
    outputBits witnessConfig8 (run witnessConfig8 witnessNoPulse 5) = 0 ∧
    witnessWindow witnessConfig8 witnessNoPulse 6 6 =
      [(false, 1), (false, 2), (false, 3), (false, 4), (false, 5), (false, 6)] := by
  decide

/-- Valid is an output sideband, not a clock enable: samples continue entering
and accumulating after the startup valid interval expires. -/
theorem invalid_sideband_does_not_stall_witness :
    outputValid witnessConfig8 (run witnessConfig8 witnessNoPulse 6) = false ∧
    outputValid witnessConfig8 (run witnessConfig8 witnessNoPulse 12) = false ∧
    outputBits witnessConfig8 (run witnessConfig8 witnessNoPulse 12) = 8 ∧
    outputBits witnessConfig8 (run witnessConfig8 witnessNoPulse 13) = 10 := by
  decide

/-- Preserve the source's one-clock control alignment. A pulse at cycle six
does not mark cycle six valid; the marked window is [2,3,4,5,6,8], not the naive
same-clock vector [1,2,3,4,5,6]. The final 8 includes events zero and six. -/
theorem pulse_alignment_counterexample :
    (witnessPulse6 6).newAcc = true ∧
    outputValid witnessConfig8 (run witnessConfig8 witnessPulse6 6) = false ∧
    witnessWindow witnessConfig8 witnessPulse6 7 6 =
      [(true, 2), (true, 3), (true, 4), (true, 5), (true, 6), (true, 8)] ∧
    outputValid witnessConfig8 (run witnessConfig8 witnessPulse6 13) = false := by
  decide

/-- The child example in Pulse_ext.rst uses four clocks, below the minimum
length of a complete DSP accumulator. Evaluate the same transition for ten highs. -/
def extenderCount (length : Nat) (req : Nat → Bool) : Nat → PulseState
  | 0 => pulseInitial
  | t + 1 => extenderStep length (extenderCount length req t) (req t)

theorem extender_rst_example :
    (List.range 10).map (fun t => (extenderCount 4 (fun _ => true) t).count != 4) =
      [true, true, true, true, true, false, false, false, false, false] := by decide

theorem extender_in_circuit (c : Config) (xs : Nat → Input) (t : Nat) :
    (run c xs t).pulse = extenderCount c.length (fun i => (xs i).newAcc) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, step, pulseStep, extenderCount, ih]

/-- The physical 32-bit memory keeps a carry above the public width; the public
slice wraps it, and the next DSP addition uses the sliced eight-bit feedback.
Keeping the wide carry as the feedback operand would give 765 instead of 509. -/
theorem wide_storage_narrow_feedback_witness :
    (run witnessConfig8 (witnessConstant 255) 9).ram.slots 0 = 510 ∧
    outputBits witnessConfig8 (run witnessConfig8 (witnessConstant 255) 6) = 255 ∧
    outputBits witnessConfig8 (run witnessConfig8 (witnessConstant 255) 12) = 254 ∧
    (run witnessConfig8 (witnessConstant 255) 14).p = 509 ∧
    outputBits witnessConfig8 (run witnessConfig8 (witnessConstant 255) 18) = 253 := by
  decide

/-- The minimum supported width also wraps, despite the fixed 32-bit RAM data
path. The third vector demonstrates that accumulation continues after wrap. -/
theorem one_bit_accumulation_wrap_witness :
    (run (oneBitBoundaryConfig .unsigned) (witnessConstant 1) 9).ram.slots 0 = 2 ∧
    outputBits (oneBitBoundaryConfig .unsigned)
      (run (oneBitBoundaryConfig .unsigned) (witnessConstant 1) 6) = 1 ∧
    outputBits (oneBitBoundaryConfig .unsigned)
      (run (oneBitBoundaryConfig .unsigned) (witnessConstant 1) 12) = 0 ∧
    outputBits (oneBitBoundaryConfig .unsigned)
      (run (oneBitBoundaryConfig .unsigned) (witnessConstant 1) 18) = 1 := by
  decide

/-- A legal input-side service schedule for every supported configuration: the
first event is nonzero, and a request one clock before the first feedback return
selects a useful valid output window. General productivity is proved from the
unbounded trace theorem, rather than by specializing these concrete examples. -/
def productiveImpulse (c : Config) (t : Nat) : Input :=
  ⟨t + 1 == c.length, if t = 0 then 1 else 0⟩

theorem productive_impulse_schedule (c : Config) :
    (productiveImpulse c 0).numerator = 1 ∧
    (productiveImpulse c 0).newAcc = false ∧
    (productiveImpulse c (c.length - 1)).newAcc = true ∧
    (productiveImpulse c c.length).newAcc = false := by
  have hL := c.length_ge
  simp [productiveImpulse]
  omega

end Casper.Dsp48eBramVacc
