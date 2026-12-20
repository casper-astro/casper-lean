import CasperLean.Blocks.MirrorSpectrumFullContract

/-! Distinguishing traces run the represented source-shaped circuit. Each trace
separates an observed source choice from a plausible incorrect latency, selector,
stall, reset or initialization model. They supplement the quantified contract;
none is used as a substitute for its arbitrary-history proof. -/
namespace CasperLean.MirrorSpectrumFull

def traceRaw : RawConfig :=
  { initializerDefaults with fftSize := 2, inputBitwidth := 4, binPtIn := 3 }

def logicTraceCircuit : Circuit :=
  ⟨1, 2, 4, ⟨1, 4, 3, .fixed, .saturate, 1, 8, 24⟩, 4, 0, 4, false⟩

def dspTraceCircuit : Circuit :=
  { logicTraceCircuit with
    child := { logicTraceCircuit.child with latency := 3 }
    directLatency := 6
    preLatency := 6 }

theorem logic_trace_resolves : resolve traceRaw = .ok (some logicTraceCircuit) := by decide

theorem dsp_trace_resolves :
    resolve { traceRaw with negateMode := "dsp48e" } = .ok (some dspTraceCircuit) := by decide

theorem logic_trace_valid : logicTraceCircuit.Valid := by decide

theorem dsp_trace_valid : dspTraceCircuit.Valid := by decide

def traceInputs : Inputs :=
  { sync := fun _ => false, en := fun _ => true,
    direct := fun t _ => 16 * (t + 1),
    reordered := fun t _ => 16 * (t + 1) + 2 }

/-- Logic direct values are five clocks old and DSP direct values are seven
clocks old. Equality at the half-spectrum threshold still takes the direct input.
The DSP observation and its total latency restate the baseline defect trace. -/
theorem direct_five_clock_trace :
    (run logicTraceCircuit (standardWidths logicTraceCircuit) traceInputs 5).data 0 =
      ⟨some ⟨0, 0, .direct⟩, .ok 0x10⟩ ∧
    (run logicTraceCircuit (standardWidths logicTraceCircuit) traceInputs 7).data 0 =
      ⟨some ⟨2, 0, .direct⟩, .ok 0x30⟩ ∧
    (run dspTraceCircuit (standardWidths dspTraceCircuit) traceInputs 7).data 0 =
      ⟨some ⟨0, 0, .direct⟩, .ok 0x10⟩ ∧
    dspTraceCircuit.totalLatency = 7 := by decide

/-- The independently supplied reordered path retains its own age. DSP mode
also updates the parent total latency; it no longer changes only the conjugator.
Both total-latency clauses restate the baseline defect-associated declaration. -/
theorem logic_and_dsp_reordered_age_trace :
    (run logicTraceCircuit (standardWidths logicTraceCircuit) traceInputs 8).data 0 =
      ⟨some ⟨6, 0, .reordered⟩, .ok 0x7e⟩ ∧
    (run dspTraceCircuit (standardWidths dspTraceCircuit) traceInputs 8).data 0 =
      ⟨some ⟨4, 0, .reordered⟩, .ok 0x5e⟩ ∧
    logicTraceCircuit.totalLatency = 5 ∧ dspTraceCircuit.totalLatency = 7 := by decide

/-- A mux intentionally discards the unselected direct event. No false claim of
preserving every supplied event on both independent input sides is made. -/
theorem direct_event_three_is_discarded :
    ((run logicTraceCircuit (standardWidths logicTraceCircuit) traceInputs 8).data 0).origin ≠
      some ⟨3, 0, .direct⟩ := by decide

def pulseInputs : Inputs :=
  { traceInputs with sync := fun t => decide (t = 0), en := fun t => decide (t = 0) }

/-- Both sidebands have total latency five, including the final one-clock layer. -/
theorem sync_valid_five_clock_trace :
    (run { logicTraceCircuit with async := true }
      (standardWidths logicTraceCircuit) pulseInputs 4).sync = false ∧
    (run { logicTraceCircuit with async := true }
      (standardWidths logicTraceCircuit) pulseInputs 4).valid = some false ∧
    (run { logicTraceCircuit with async := true }
      (standardWidths logicTraceCircuit) pulseInputs 5).sync = true ∧
    (run { logicTraceCircuit with async := true }
      (standardWidths logicTraceCircuit) pulseInputs 5).valid = some true ∧
    (run { logicTraceCircuit with async := true }
      (standardWidths logicTraceCircuit) pulseInputs 6).valid = some false := by decide

def stalledInputs : Inputs := { traceInputs with en := fun _ => false }

/-- Disabled operation holds the counter but cannot hold either data delay. -/
theorem disabled_data_still_advances :
    (run { logicTraceCircuit with async := true }
      (standardWidths logicTraceCircuit) stalledInputs 5).data 0 =
      ⟨some ⟨0, 0, .direct⟩, .ok 0x10⟩ ∧
    (run { logicTraceCircuit with async := true }
      (standardWidths logicTraceCircuit) stalledInputs 6).data 0 =
      ⟨some ⟨1, 0, .direct⟩, .ok 0x20⟩ ∧
    (run { logicTraceCircuit with async := true }
      (standardWidths logicTraceCircuit) stalledInputs 6).valid = some false := by decide

def resetWhileDisabledInputs : Inputs :=
  { traceInputs with sync := fun t => decide (t = 2), en := fun t => decide (t ≠ 2) }

def noResetDisabledInputs : Inputs :=
  { resetWhileDisabledInputs with sync := fun _ => false }

/-- Under the declared reset-dominant Counter primitive, reset during a disabled
clock changes a later selected event. Ignoring that reset would select reordered. -/
theorem reset_while_disabled_changes_selection :
    ((run { logicTraceCircuit with async := true } (standardWidths logicTraceCircuit)
      resetWhileDisabledInputs 9).data 0).origin = some ⟨4, 0, .direct⟩ ∧
    ((run { logicTraceCircuit with async := true } (standardWidths logicTraceCircuit)
      noResetDisabledInputs 9).data 0).origin = some ⟨7, 0, .reordered⟩ := by decide

theorem run_minimum_imaginary_saturate :
    (run logicTraceCircuit (standardWidths logicTraceCircuit)
      { traceInputs with reordered := fun _ _ => 0x18 } 4).data 0 =
      ⟨some ⟨2, 0, .reordered⟩, .ok 0x17⟩ := by decide

/-- Equal payloads retain different contributing input-event identities. -/
theorem equal_payload_distinct_event_trace :
    (run logicTraceCircuit (standardWidths logicTraceCircuit) productiveInputs 5).data 0 =
      ⟨some ⟨0, 0, .direct⟩, .ok 0⟩ ∧
    (run logicTraceCircuit (standardWidths logicTraceCircuit) productiveInputs 6).data 0 =
      ⟨some ⟨1, 0, .direct⟩, .ok 0⟩ := by decide

def floatTraceCircuit : Circuit :=
  ⟨1, 2, 32, ⟨1, 32, 0, .floating, .saturate, 1, 8, 24⟩, 4, 0, 4, false⟩

theorem floating_trace_resolves :
    resolve { traceRaw with floatingPoint := 1 } = .ok (some floatTraceCircuit) := by decide

/-- Registered startup is raw zero, whereas conjugating a present floating +0
produces negative zero. These two cases must not be collapsed. -/
theorem floating_startup_is_raw_zero :
    (run floatTraceCircuit (standardWidths floatTraceCircuit) productiveInputs 0).data 0 =
      ⟨none, .ok 0⟩ ∧
    conjExec 64 floatTraceCircuit 0 = .ok 2147483648 ∧
    (run floatTraceCircuit (standardWidths floatTraceCircuit) productiveInputs 4).data 0 =
      ⟨some ⟨2, 0, .reordered⟩, .ok 2147483648⟩ := by decide

/-- All histories at FFTSize=1 remain on the direct branch, since the source
uses a strict comparison to one and its one-bit counter cannot exceed one. -/
theorem one_bit_selection_always_direct (c : Circuit) (hF : c.fftBits = 1)
    (x : Inputs) (t : Nat) : selectionSpec c x t = false := by
  by_cases ht : c.selectLatency ≤ t
  · have h : ¬ 2 ^ (c.fftBits - 1) <
        counterSpec c.fftBits (inputControls c x) (t - c.selectLatency) := by
      rw [hF, ← counter_correct]
      exact one_bit_never_selects _ _
    simp [selectionSpec, ht, h]
  · simp [selectionSpec, ht]

/-- Parameterized useful operation for the one-bit boundary: every direct input
clock is delivered, even across arbitrary reset/enable histories. -/
theorem one_bit_all_direct_events_delivered (c : Circuit) (hc : c.Valid)
    (hF : c.fftBits = 1) (w : InputWidths) (x : Inputs) (k : Stream) (s : Nat) :
    (run c w x (s + c.totalLatency)).data k =
      ⟨some ⟨s, k, .direct⟩, .ok (cropMSB (w.direct k) c.totalWidth (x.direct s k))⟩ :=
  direct_delivery c hc w x k s (one_bit_selection_always_direct c hF x _)

end CasperLean.MirrorSpectrumFull

