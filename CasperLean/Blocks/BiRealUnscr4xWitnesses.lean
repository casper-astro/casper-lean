import CasperLean.Blocks.BiRealUnscr4xContract

/-! Source-boundary and productive configuration witnesses. These closed
decisions are checked by kernel reduction. -/
namespace Casper.BiRealUnscr4x

def isLive : Compilation → Bool
  | .live _ => true
  | _ => false

def configurationOf (r : RawConfig) (h : isLive (compile r) = true) : Config :=
  match hc : compile r with
  | .live c => c
  | .unchanged => False.elim (by simp [hc, isLive] at h)
  | .maskError => False.elim (by simp [hc, isLive] at h)
  | .empty => False.elim (by simp [hc, isLive] at h)
  | .outside b => False.elim (by simp [hc, isLive] at h)

theorem fixed_sync_live : isLive (compile numericFallback) = true := by decide
theorem fixed_async_live : isLive (compile { numericFallback with async := "on" }) = true := by decide
theorem single_sync_live :
    isLive (compile { numericFallback with floatingPoint := 1 }) = true := by decide
theorem single_async_live :
    isLive (compile { numericFallback with floatingPoint := 1, async := "on" }) = true := by decide
theorem custom_sync_live :
    isLive (compile { numericFallback with floatingPoint := 1, floatType := 2, expWidth := 5, fracWidth := 11 }) = true := by decide
theorem custom_async_live :
    isLive (compile { numericFallback with floatingPoint := 1, floatType := 2, expWidth := 5, fracWidth := 11, async := "on" }) = true := by decide
theorem custom_exponent_one_rejected :
    isLive (compile { numericFallback with floatingPoint := 1, floatType := 2, expWidth := 1, fracWidth := 2 }) = false := by decide
theorem custom_precision_one_rejected :
    isLive (compile { numericFallback with floatingPoint := 1, floatType := 2, expWidth := 2, fracWidth := 1 }) = false := by decide

theorem single_signed_dimensions_live :
    isLive (compile { numericFallback with floatingPoint := 1, expWidth := 40, fracWidth := -8 }) = true := by decide

theorem one_bit_fft_live :
    isLive (compile { numericFallback with fftSize := 1 }) = true := by decide
theorem two_bit_fft_live :
    isLive (compile { numericFallback with fftSize := 2 }) = true := by decide
theorem forced_bram_live :
    isLive (compile { numericFallback with bramDelays := "on" }) = true := by decide
theorem bram_map_live :
    isLive (compile { numericFallback with bramMap := "on" }) = true := by decide

def fixedConfig : Config := configurationOf numericFallback fixed_sync_live
def asyncConfig : Config := configurationOf { numericFallback with async := "on" } fixed_async_live

def constantInput (word : Nat) : Inputs :=
  ⟨fun t => t == 0, fun _ => true, fun _ => word, fun _ => word⟩

theorem async_config_flags :
    asyncConfig.mirror.async = true ∧ asynchronous asyncConfig.raw = true := by decide

theorem arbitrary_positive_clock_productive (word s : Nat) :
    (run asyncConfig (constantInput word) (s + validLatency asyncConfig)).valid = some true := by
  rw [valid_timing]
  simp [async_config_flags.1, Controls.tapSpec, inputEnable, async_config_flags.2, constantInput]


theorem empty_bad_parameters :
    compile { fftSize := 0, nInputs := -3, nBits := -5, bramLatency := -8 } = .empty := by
  apply empty_priority <;> decide

theorem negative_fft_named :
    compile { numericFallback with fftSize := -1 } = .outside .negativeFFT := by
  simp [compile, compileWithState, numericFallback]

theorem numeric_float_selector_normalized :
    syncPipelineLatency { numericFallback with floatingPoint := 2, async := "on" } = 4 ∧
    (hilbertRaw { numericFallback with floatingPoint := 2, async := "on" }).floatingPoint = 0 := by
  decide

theorem asynchronous_bram_one_live :
    isLive (compile { numericFallback with bramDelays := "on", bramLatency := 1, async := "on" }) =
      true := by decide

theorem rejected_short_bram :
    compile { numericFallback with fftSize := 2, bramDelays := "on" } =
      .outside .delayBramSourceError := by rfl

theorem long_delay_forwards_latency :
    usesBram { numericFallback with fftSize := 7, bramLatency := 9 } = true ∧
    delayBramLatency { numericFallback with fftSize := 7, bramLatency := 9 } = 9 := by decide

theorem automatic_bram_falls_back_to_srl :
    usesBram { numericFallback with fftSize := 7, bramLatency := 64 } = false ∧
    isLive (compile { numericFallback with fftSize := 7, bramLatency := 64 }) = true := by decide +kernel

def resolvedReorderLatency (r : RawConfig) (k : MapKind) : Option Nat :=
  match Casper.ReorderFamily.resolve (reorderRaw r k) with
  | .ready c => some (Casper.ReorderFamily.outputDelay c)
  | _ => none

theorem small_fft_latency_aligned :
    resolvedReorderLatency { numericFallback with fftSize := 2 } .even = some 5 ∧
    resolvedReorderLatency { numericFallback with fftSize := 2 } .odd = some 5 := by decide

theorem default_map_order :
    permutation numericFallback .even = [0, 2, 1, 3] ∧
    permutation numericFallback .odd = [3, 1, 2, 0] ∧
    permutation numericFallback .output = [3, 2, 1, 0] := by decide

end Casper.BiRealUnscr4x

