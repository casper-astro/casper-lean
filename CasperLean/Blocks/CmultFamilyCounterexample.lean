import CasperLean.Blocks.CmultFamilyBounds

/-!
Fixed-upstream stall recovery, no-loss delivery, and invalid-sum overflow
protection for `cmult` at `6989d899ee09873333fdad1b6c182869bcfa027f`.

At `a56efef5`, both embedded-pipeline and non-embedded `pipelined_enable`
constructions lost accepted events on a single idle clock (`CASPER-093`,
`CASPER-095`). At `6989d899e`:
- In `pipelined_valid` mode (`async = on`, `pipelined_enable = on`), the
  arithmetic banks run freely every clock while `valid_products`, `valid_sum`,
  and fixed `den` propagate `en_bool` by `total_latency`, so idle clocks never
  drop or duplicate any accepted event.
- In `pipelined_valid` fixed mode with `overflow = "Flag as error"`,
  `invalid_sum` + `valid_mux1`/`valid_mux2` substitute zero before conversion
  whenever the validity bit is false, preventing discarded sums from raising a
  conversion overflow error.
- In `common_ce` mode (`async = on`, `pipelined_enable = off`), positive-depth
  embedded product storage uses enabled `xbsIndex_r4/Delay` (`en = on`) wired
  to `en_bool/1`, so the entire arithmetic pipeline stalls together with no
  event loss or duplication.
-/

namespace Casper.CmultFamily

/-- `async` and `pipelined_enable` on, `in_latency = 0`, `mult_latency = 2`,
`add_latency = 1`, `conv_latency = 1`, `pipeline_latency = 0`, behavioral HDL
multipliers (no embedded pipeline). -/
def pipelinedNonembedded : Params :=
  { fallbackDefaults with
    async := true, pipelinedEnable := true, inLatency := 0,
    multLatency := 2, addLatency := 1, convLatency := 1,
    pipelineCmultEn := false, pipelineLatency := 0 }

/-- Enable stream `1, 0, 1, 1, 1, ...`: one idle clock at clock 1. -/
def oneCycleGap : Enable := fun t => decide (t ≠ 1)

theorem oneCycleGap_eventually_serves (t : Nat) (h : 2 ≤ t) :
    oneCycleGap t = true := by simp [oneCycleGap]; omega

/-- Fixed CASPER-093 witness: `stalledEmbedded` under `twoCycleStall` is
operational, has `dvalidClockDelay = dataClockDelay = 5`, delivers origin 0 at
clock 5 with `dvalid = true`, delivers idle clocks 2 and 3 at clocks 7 and 8
with `dvalid = false`, and delivers every accepted event without loss. -/
theorem stalledEmbedded_recovers_all_origins :
    adapt stalledEmbedded = .operational ∧
    stalledEmbedded.hasEmbeddedPipelines = true ∧
    stalledEmbedded.dvalidClockDelay = stalledEmbedded.dataClockDelay ∧
    stalledEmbedded.dataClockDelay = 5 ∧
    inputOrigin stalledEmbedded twoCycleStall 5 = some 0 ∧
    validSpec stalledEmbedded twoCycleStall 5 = some true ∧
    inputOrigin stalledEmbedded twoCycleStall 7 = some 2 ∧
    validSpec stalledEmbedded twoCycleStall 7 = some false ∧
    inputOrigin stalledEmbedded twoCycleStall 9 = some 4 ∧
    validSpec stalledEmbedded twoCycleStall 9 = some true := by decide

/-- Fixed CASPER-095 witness: `pipelinedNonembedded` under `oneCycleGap`
delivers origin 0 at clock 4 with `dvalid = true` and origin 1 at clock 5 with
`dvalid = false`, with no lost events. -/
theorem pipelinedNonembedded_recovers_zero :
    adapt pipelinedNonembedded = .operational ∧
    pipelinedNonembedded.hasEmbeddedPipelines = false ∧
    pipelinedNonembedded.dvalidClockDelay = pipelinedNonembedded.dataClockDelay ∧
    oneCycleGap 0 = true ∧ oneCycleGap 1 = false ∧
    (∀ t, 2 ≤ t → oneCycleGap t = true) ∧
    inputOrigin pipelinedNonembedded oneCycleGap 4 = some 0 ∧
    validSpec pipelinedNonembedded oneCycleGap 4 = some true ∧
    inputOrigin pipelinedNonembedded oneCycleGap 5 = some 1 ∧
    validSpec pipelinedNonembedded oneCycleGap 5 = some false :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    oneCycleGap_eventually_serves, by decide, by decide, by decide, by decide⟩

/-- Direct interpreter observation at clock 4 on `pipelinedNonembedded` under
`oneCycleGap`: event 0 is delivered with its exact payload and `dvalid = true`. -/
theorem pipelinedNonembedded_observation_at_four (input : Stream InputWords) :
    execute (generate pipelinedNonembedded) input oneCycleGap 4 =
      ⟨(input 0).map (fun w => ⟨0, arithmeticSpec pipelinedNonembedded w⟩), some true⟩ := by
  have hd : 0 + pipelinedNonembedded.dataClockDelay = 4 := by decide
  rw [← hd]
  exact admitted_delivery pipelinedNonembedded input oneCycleGap 0 rfl rfl (by decide)

/-- Universal no-stall-loss theorem for `pipelined_valid` mode (fixed and
floating, with or without embedded pipelines, any latencies and any enable
history): every accepted input clock `n` (`enable n = true`) is delivered at
`n + p.dataClockDelay` with `dvalid = true` and no duplication. -/
theorem pipelined_valid_no_stall_loss (p : Params) (input : Stream InputWords)
    (enable : Enable) (n : Nat)
    (ha : p.async = true) (hp : p.pipelinedEnable = true) (hen : enable n = true) :
    execute (generate p) input enable (n + p.dataClockDelay) =
      ⟨(input n).map (fun w => ⟨n, arithmeticSpec p w⟩), some true⟩ ∧
    (∀ t, inputOrigin p enable t = some n → t = n + p.dataClockDelay) := by
  refine ⟨admitted_delivery p input enable n ha hp hen, ?_⟩
  intro t ht
  rw [inputOrigin_free p enable t (by simp [Params.commonCE, hp])] at ht
  split at ht
  · have := Option.some.inj ht
    omega
  · cases ht

/-- In `pipelined_valid` fixed mode with `overflow = "Flag as error"`, a
discarded clock (`enable n = false`) substitutes zero before conversion, so
even overflowing input words produce `.ok 0` and `dvalid = false` rather than
an overflow error. -/
theorem pipelined_flag_error_discard_safe (p : Params) (input : Stream InputWords)
    (enable : Enable) (n : Nat) (words : InputWords)
    (hconfig : adapt p = .operational)
    (ha : p.async = true) (hp : p.pipelinedEnable = true)
    (hf : p.floatingPoint = false) (ho : p.overflow = .flagError)
    (hen : enable n = false) (hi : input n = some words) :
    execute (generate p) input enable (n + p.dataClockDelay) =
      ⟨some ⟨n, .ok 0⟩, some false⟩ := by
  have hd : discardSum p enable n = true := by
    simp [discardSum, ha, hp, hf, ho, hen]
  rw [pipelined_delivery p input enable n ha hp, hi, hd]
  simp [hen, operational_zero_result p hconfig]

/-- Concrete witness that `pipelined_valid` + `Flag as error` guards an
otherwise overflowing discarded input while still flagging an accepted one. -/
def flaggedPipelined : Params :=
  { fallbackDefaults with
    nBitsA := 4, binPtA := 0, nBitsB := 4, binPtB := 0,
    nBitsAb := 4, binPtAb := 0, overflow := .flagError,
    async := true, pipelinedEnable := true,
    inLatency := 0, multLatency := 1, addLatency := 1, convLatency := 1 }

theorem pipelined_flag_error_witness :
    adapt flaggedPipelined = .operational ∧
    arithmeticSpec flaggedPipelined (packComplex 4 7 0, packComplex 4 7 0) =
      .error (.overflow 49 4) ∧
    execute (generate flaggedPipelined)
      (fun _ => some (packComplex 4 7 0, packComplex 4 7 0)) oneCycleGap 4 =
      ⟨some ⟨1, .ok 0⟩, some false⟩ ∧
    execute (generate flaggedPipelined)
      (fun _ => some (packComplex 4 7 0, packComplex 4 7 0)) oneCycleGap 3 =
      ⟨some ⟨0, .error (.overflow 49 4)⟩, some true⟩ := by decide

/-- Common-CE embedded-pipeline witness: under `common_ce` with `extraDelay = 2`
(`pipeline_cmult_en = true`, `multiplier_implementation = "embedded multiplier core"`),
the interstage bank stalls with `en_bool/1` and `common_enable_progress` delivers
event 0 without loss under `twoCycleStall`. -/
def commonCeEmbedded : Params :=
  { stalledEmbedded with pipelinedEnable := false }

theorem commonCeEmbedded_recovers_zero :
    adapt commonCeEmbedded = .operational ∧
    commonCeEmbedded.commonCE = true ∧
    commonCeEmbedded.extraDelay = 2 ∧
    inputOrigin commonCeEmbedded twoCycleStall 7 = some 0 ∧
    validSpec commonCeEmbedded twoCycleStall 7 = none := by decide

end Casper.CmultFamily
