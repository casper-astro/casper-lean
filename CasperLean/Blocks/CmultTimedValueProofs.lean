/- Finite-prefix arithmetic of the actual pipelined synchronous cmult runner. -/
import CasperLean.Blocks.CmultTimedInputProofs
import CasperLean.Blocks.CmultTimedValueLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The actual two packed input prefixes and their signed component formats.
All bounds apply only through the horizon supplied to the runner. -/
structure CmultTimedInputPrefix (c : CmultSyncCfg) (ins : Array (Array (Option TV)))
    (T : ℕ) (ar ai br bi : ℕ → ℕ) : Prop where
  widthA : 0 < c.wa
  widthB : 0 < c.wb
  binPtA : c.bpa ≤ c.wa
  binPtB : c.bpb ≤ c.wb
  fitAR : ∀ s ≤ T, ar s < 2^c.wa
  fitAI : ∀ s ≤ T, ai s < 2^c.wa
  fitBR : ∀ s ≤ T, br s < 2^c.wb
  fitBI : ∀ s ≤ T, bi s < 2^c.wb
  inputA : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (cmPacked c.wa (ar s) (ai s))
  inputB : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some (cmPacked c.wb (br s) (bi s))

/-- Each actual multiplier emits its exact full-precision product after input and mult latency. -/
theorem cmultTimedProductStream_value (c : CmultSyncCfg) (I M : ℕ) (hI : I ≤ 1)
    (ins : Array (Array (Option TV))) (T : ℕ) (ar ai br bi : ℕ → ℕ)
    (hin : CmultTimedInputPrefix c ins T ar ai br bi) (q : ℕ) (_hq : q < 4) (t : ℕ) (ht : t ≤ T) :
    (cmultTimedProductStream c I M ins T q)[t]?.getD none =
      some (cmultProductValue c (delayed (I+M) 0 ar t) (delayed (I+M) 0 ai t)
        (delayed (I+M) 0 br t) (delayed (I+M) 0 bi t) q) := by
  let aq := if q = 0 then 0 else if q = 1 then 1 else if q = 2 then 3 else 2
  let bq := if q = 0 then 0 else if q = 1 then 1 else if q = 2 then 2 else 3
  have haq : aq < 4 := by dsimp [aq]; split_ifs <;> omega
  have hbq : bq < 4 := by dsimp [bq]; split_ifs <;> omega
  have ha (s : ℕ) (hs : s ≤ T) :
      (cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa I ins T 0) T aq)[s]?.getD none =
        some (cmLane c.wa c.bpa (cmultProductABits (delayed I 0 ar s) (delayed I 0 ai s) q)) := by
    have h := cmultTimedExpandedStream_value c.wa c.bpa hin.widthA hin.binPtA I hI ins T 0 ar ai
      hin.fitAR hin.fitAI hin.inputA aq haq s hs
    by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;> by_cases h2 : q = 2 <;>
      simpa [aq,cmultProductABits,h0,h1,h2] using h
  have hb (s : ℕ) (hs : s ≤ T) :
      (cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb I ins T 1) T bq)[s]?.getD none =
        some (cmLane c.wb c.bpb (cmultProductBBits (delayed I 0 br s) (delayed I 0 bi s) q)) := by
    have h := cmultTimedExpandedStream_value c.wb c.bpb hin.widthB hin.binPtB I hI ins T 1 br bi
      hin.fitBR hin.fitBI hin.inputB bq hbq s hs
    by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;> by_cases h2 : q = 2 <;>
      simpa [bq,cmultProductBBits,h0,h1,h2] using h
  rw [cmultTimedProductStream,cmultTimedStreamAt,run_sample_default]
  change ((runBlockStreams ins T (.mult M true false)
    [cmultTimedStreamAt (cmultTimedExpandedStreams c.wa c.bpa I ins T 0) T aq,
     cmultTimedStreamAt (cmultTimedExpandedStreams c.wb c.bpb I ins T 1) T bq])[0]?.bind (·[t]?)).getD none = _
  have hc (s : ℕ) (_hs : s ≤ T) := cmultProduct_eval c
    (delayed I 0 ar s) (delayed I 0 ai s) (delayed I 0 br s) (delayed I 0 bi s) q M
  have hr := run_binary_delayed ins T (.mult M true false) _ _ rfl rfl
    (by intro n h; cases h) _ _ (cmultProductTy c)
    (fun s => (cmultProductValue c (delayed I 0 ar s) (delayed I 0 ai s)
      (delayed I 0 br s) (delayed I 0 bi s) q).bits) ha hb hc t ht
  rw [hr]
  apply congrArg some
  exact cmult_delay_four (cmultProductTy c) (fun a b r i => cmultProductValue c a b r i q)
    (by intros; rfl) (cmultProduct_zero c q) I M ar ai br bi t

/-- The actual add/subtract stage preserves exact signed complex arithmetic and adds A cycles. -/
theorem cmultTimedAddStream_value (c : CmultSyncCfg) (I M A : ℕ) (hI : I ≤ 1)
    (ins : Array (Array (Option TV))) (T : ℕ) (ar ai br bi : ℕ → ℕ)
    (hin : CmultTimedInputPrefix c ins T ar ai br bi) (imag : Bool) (t : ℕ) (ht : t ≤ T) :
    (cmultTimedAddStream c I M A ins T imag)[t]?.getD none =
      some (cmultSumValue c (delayed (I+M+A) 0 ar t) (delayed (I+M+A) 0 ai t)
        (delayed (I+M+A) 0 br t) (delayed (I+M+A) 0 bi t) imag) := by
  have hx (s : ℕ) (hs : s ≤ T) := cmultTimedProductStream_value c I M hI ins T ar ai br bi hin
    (if imag then 2 else 0) (by cases imag <;> decide) s hs
  have hy (s : ℕ) (hs : s ≤ T) := cmultTimedProductStream_value c I M hI ins T ar ai br bi hin
    (if imag then 3 else 1) (by cases imag <;> decide) s hs
  have hc (s : ℕ) (hs : s ≤ T) := cmultSum_eval c
    (delayed (I+M) 0 ar s) (delayed (I+M) 0 ai s)
    (delayed (I+M) 0 br s) (delayed (I+M) 0 bi s) imag A hin.widthA hin.widthB
    (cmult_delayed_fit c.wa (I+M) T ar hin.fitAR s hs)
    (cmult_delayed_fit c.wa (I+M) T ai hin.fitAI s hs)
    (cmult_delayed_fit c.wb (I+M) T br hin.fitBR s hs)
    (cmult_delayed_fit c.wb (I+M) T bi hin.fitBI s hs)
  rw [cmultTimedAddStream,cmultTimedStreamAt,run_sample_default]
  change ((runBlockStreams ins T (.addFull (if imag then c.conj else !c.conj) A)
    [cmultTimedProductStream c I M ins T (if imag then 2 else 0),
     cmultTimedProductStream c I M ins T (if imag then 3 else 1)])[0]?.bind (·[t]?)).getD none = _
  have hr := run_binary_delayed ins T (.addFull (if imag then c.conj else !c.conj) A) _ _ rfl rfl
    (by intro n h; cases h) _ _ (cmultSumTy c)
    (fun s => (cmultSumValue c (delayed (I+M) 0 ar s) (delayed (I+M) 0 ai s)
      (delayed (I+M) 0 br s) (delayed (I+M) 0 bi s) imag).bits) hx hy hc t ht
  rw [hr]
  apply congrArg some
  exact cmult_delay_four (cmultSumTy c) (fun a b r i => cmultSumValue c a b r i imag)
    (by intros; rfl) (cmultSum_zero c imag) (I+M) A ar ai br bi t

/-- The actual conversion applies the configured rounding/overflow policy after C more cycles. -/
theorem cmultTimedConvertStream_value (c : CmultSyncCfg) (I M A C : ℕ) (hI : I ≤ 1)
    (ins : Array (Array (Option TV))) (T : ℕ) (ar ai br bi : ℕ → ℕ)
    (hin : CmultTimedInputPrefix c ins T ar ai br bi) (imag : Bool) (t : ℕ) (ht : t ≤ T) :
    (cmultTimedConvertStream c I M A C ins T imag)[t]?.getD none =
      some (cmultConvertValue c (delayed (I+M+A+C) 0 ar t) (delayed (I+M+A+C) 0 ai t)
        (delayed (I+M+A+C) 0 br t) (delayed (I+M+A+C) 0 bi t) imag) := by
  have hx (s : ℕ) (hs : s ≤ T) := cmultTimedAddStream_value c I M A hI ins T ar ai br bi hin imag s hs
  have hc (s : ℕ) (hs : s ≤ T) := cmultConvert_eval c
    (delayed (I+M+A) 0 ar s) (delayed (I+M+A) 0 ai s)
    (delayed (I+M+A) 0 br s) (delayed (I+M+A) 0 bi s) imag C hin.widthA hin.widthB
    (cmult_delayed_fit c.wa (I+M+A) T ar hin.fitAR s hs)
    (cmult_delayed_fit c.wa (I+M+A) T ai hin.fitAI s hs)
    (cmult_delayed_fit c.wb (I+M+A) T br hin.fitBR s hs)
    (cmult_delayed_fit c.wb (I+M+A) T bi hin.fitBI s hs)
  rw [cmultTimedConvertStream,cmultTimedStreamAt,run_sample_default]
  change ((runBlockStreams ins T (.xconvert .signed c.wo c.bpo c.q c.o C)
    [cmultTimedAddStream c I M A ins T imag])[0]?.bind (·[t]?)).getD none = _
  have hr := run_unary_delayed ins T (.xconvert .signed c.wo c.bpo c.q c.o C) _ rfl rfl
    (by intro n h; cases h) _ {w:=c.wo,arith:=.signed,bp:=c.bpo}
    (fun s => (cmultConvertValue c (delayed (I+M+A) 0 ar s) (delayed (I+M+A) 0 ai s)
      (delayed (I+M+A) 0 br s) (delayed (I+M+A) 0 bi s) imag).bits) hx hc t ht
  rw [hr]
  apply congrArg some
  exact cmult_delay_four {w:=c.wo,arith:=.signed,bp:=c.bpo}
    (fun a b r i => cmultConvertValue c a b r i imag)
    (by intros; rfl) (cmultConvert_zero c imag) (I+M+A) C ar ai br bi t

/-- The actual packing child restores the exact delayed complex result. -/
theorem cmultTimedRunStream_value (c : CmultSyncCfg) (I M A C : ℕ) (hI : I ≤ 1)
    (ins : Array (Array (Option TV))) (T : ℕ) (ar ai br bi : ℕ → ℕ)
    (hin : CmultTimedInputPrefix c ins T ar ai br bi) (t : ℕ) (ht : t ≤ T) :
    (cmultTimedRunStream c I M A C ins T)[t]?.getD none =
      some (cmOutput c (delayed (I+M+A+C) 0 ar t) (delayed (I+M+A+C) 0 ai t)
        (delayed (I+M+A+C) 0 br t) (delayed (I+M+A+C) 0 bi t)) := by
  have hre := cmultTimedConvertStream_value c I M A C hI ins T ar ai br bi hin false t ht
  have him := cmultTimedConvertStream_value c I M A C hI ins T ar ai br bi hin true t ht
  rw [cmultTimedRunStream,cmultTimedStreamAt,run_sample_default]
  unfold cmultTimedPackedOutputs cmultTimedPack
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide : 0 < 1)]
  change ((riToC.run
    #[cmultTimedConvertStream c I M A C ins T false,cmultTimedConvertStream c I M A C ins T true] T)[0]?.bind
      (·[t]?)).getD none = _
  have h := riToC_run_value T t
    #[cmultTimedConvertStream c I M A C ins T false,cmultTimedConvertStream c I M A C ins T true]
    _ _ ht (by simpa using hre) (by simpa using him)
  simpa [cmultConvertValue,cmOutput] using h

/-- Exact arithmetic and total latency of the original generated nested semantics. -/
theorem cmultTimed_sem_value (c : CmultSyncCfg) (I M A C : ℕ) (hI : I ≤ 1)
    (hbo : c.bpo ≤ c.wo) (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (ar ai br bi : ℕ → ℕ) (hin : CmultTimedInputPrefix c ins T ar ai br bi) (ht : t ≤ T) :
    ((Netlist.sem fuel (cmult (cmultTimedP c I M A C)) ins T)[0]?.bind (·[t]?)).getD none =
      some (cmOutput c (delayed (I+M+A+C) 0 ar t) (delayed (I+M+A+C) 0 ai t)
        (delayed (I+M+A+C) 0 br t) (delayed (I+M+A+C) 0 bi t)) := by
  rw [cmultTimed_sem c I M A C hin.widthA hin.widthB hin.binPtA hin.binPtB hbo]
  exact cmultTimedRunStream_value c I M A C hI ins T ar ai br bi hin t ht

/-- The original optimized top-level runner has the same bit-accurate timed result. -/
theorem cmultTimed_run_value (c : CmultSyncCfg) (I M A C : ℕ) (hI : I ≤ 1)
    (T t : ℕ) (ins : Array (Array (Option TV))) (ar ai br bi : ℕ → ℕ)
    (hin : CmultTimedInputPrefix c ins T ar ai br bi) (ht : t ≤ T) :
    (((cmultTimedRaw c I M A C).run ins T)[0]?.bind (·[t]?)).getD none =
      some (cmOutput c (delayed (I+M+A+C) 0 ar t) (delayed (I+M+A+C) 0 ai t)
        (delayed (I+M+A+C) 0 br t) (delayed (I+M+A+C) 0 bi t)) := by
  rw [cmultTimedRaw_run]
  exact cmultTimedRunStream_value c I M A C hI ins T ar ai br bi hin t ht

/-- Before the sum of the four pipeline latencies, the generated output is zero. -/
theorem cmultTimed_sem_startup (c : CmultSyncCfg) (I M A C : ℕ) (hI : I ≤ 1)
    (hbo : c.bpo ≤ c.wo) (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (ar ai br bi : ℕ → ℕ) (hin : CmultTimedInputPrefix c ins T ar ai br bi)
    (ht : t ≤ T) (hstart : t < I+M+A+C) :
    ((Netlist.sem fuel (cmult (cmultTimedP c I M A C)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := c.wo+c.wo},0⟩ := by
  rw [cmultTimed_sem_value c I M A C hI hbo fuel T t ins ar ai br bi hin ht]
  simp [delayed_of_lt 0 _ hstart, cmOutput_zero]

/-- After startup, all four components come from exactly the same delayed input cycle. -/
theorem cmultTimed_sem_after (c : CmultSyncCfg) (I M A C : ℕ) (hI : I ≤ 1)
    (hbo : c.bpo ≤ c.wo) (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (ar ai br bi : ℕ → ℕ) (hin : CmultTimedInputPrefix c ins T ar ai br bi)
    (ht : t ≤ T) (hfill : I+M+A+C ≤ t) :
    ((Netlist.sem fuel (cmult (cmultTimedP c I M A C)) ins T)[0]?.bind (·[t]?)).getD none =
      some (cmOutput c (ar (t-(I+M+A+C))) (ai (t-(I+M+A+C)))
        (br (t-(I+M+A+C))) (bi (t-(I+M+A+C)))) := by
  rw [cmultTimed_sem_value c I M A C hI hbo fuel T t ins ar ai br bi hin ht]
  simp [delayed,hfill]

/-- The physical output-port interface uses the same finite-prefix timed arithmetic. -/
theorem cmultTimed_out_value (c : CmultSyncCfg) (I M A C : ℕ) (hI : I ≤ 1)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ar ai br bi : ℕ → ℕ)
    (hin : CmultTimedInputPrefix c (cmultTimedOutInputs inp t) t ar ai br bi) :
    (cmultTimedRaw c I M A C).out inp fuel 1 t =
      some (cmOutput c (delayed (I+M+A+C) 0 ar t) (delayed (I+M+A+C) 0 ai t)
        (delayed (I+M+A+C) 0 br t) (delayed (I+M+A+C) 0 bi t)) := by
  rw [cmultTimed_out]
  exact cmultTimedRunStream_value c I M A C hI _ t ar ai br bi hin t (Nat.le_refl t)

/-- Positive output widths decode to the exact configured rounding and overflow result. -/
theorem cmultTimed_sem_decoded_after (c : CmultSyncCfg) (I M A C : ℕ) (hI : I ≤ 1)
    (hwo : 0 < c.wo) (hbo : c.bpo ≤ c.wo) (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (ar ai br bi : ℕ → ℕ) (hin : CmultTimedInputPrefix c ins T ar ai br bi)
    (ht : t ≤ T) (hfill : I+M+A+C ≤ t) :
    (((Netlist.sem fuel (cmult (cmultTimedP c I M A C)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => (Casper.Fixed.ofBits true c.wo (v.bits / 2^c.wo % 2^c.wo),
        Casper.Fixed.ofBits true c.wo (v.bits % 2^c.wo))) =
    some (Casper.Fixed.fit c.o true c.wo (Casper.Fixed.requant c.q
      (cmReal c (ar (t-(I+M+A+C))) (ai (t-(I+M+A+C))) (br (t-(I+M+A+C))) (bi (t-(I+M+A+C))))
      (c.bpa+c.bpb) c.bpo),
      Casper.Fixed.fit c.o true c.wo (Casper.Fixed.requant c.q
      (cmImag c (ar (t-(I+M+A+C))) (ai (t-(I+M+A+C))) (br (t-(I+M+A+C))) (bi (t-(I+M+A+C))))
      (c.bpa+c.bpb) c.bpo)) := by
  rw [cmultTimed_sem_after c I M A C hI hbo fuel T t ins ar ai br bi hin ht hfill]
  simp only [Option.map_some]
  obtain ⟨hr, hi⟩ := cmOutput_decoded c hwo (ar (t-(I+M+A+C))) (ai (t-(I+M+A+C)))
    (br (t-(I+M+A+C))) (bi (t-(I+M+A+C)))
  rw [hr,hi]

end Casper.Blocks
