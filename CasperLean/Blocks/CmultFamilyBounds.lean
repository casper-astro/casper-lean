import CasperLean.Blocks.CmultFamilyContinuous

/-!
Public word bounds, useful zero-input operation, and enabled-event ordering.
The hypotheses select operational configurations or input-side service counts;
none assumes a desired numerical result or implementation refinement.
-/

namespace Casper.CmultFamily

theorem operational_custom_format (p : Params) (hconfig : adapt p = .operational)
    (hf : p.floatingPoint = true) (ht : p.floatType = 2) :
    2 ≤ p.expWidth ∧ 2 ≤ p.fracWidth := by
  have issues := ((adapt_operational_iff p).1 hconfig).2
  have good : ¬(p.expWidth < 2 ∨ p.fracWidth < 2) := by
    intro bad
    have missing : AdapterIssue.customFloatModelFormat ∈ adapterIssues p := by
      simp [adapterIssues, hf, ht, bad]
    rw [issues] at missing
    simp at missing
  omega

theorem operational_float_model_valid (p : Params) (hconfig : adapt p = .operational)
    (hf : p.floatingPoint = true) : p.floatFormat.ModelValid := by
  by_cases h1 : p.floatType ≠ 2
  · simp [Params.floatFormat, h1, FloatFormat.ModelValid]
  · have h2 := Classical.byContradiction h1
    have bounds := operational_custom_format p hconfig hf h2
    simp only [Params.floatFormat, h2, ite_true,
      FloatFormat.ModelValid]
    omega

/-- The metadata inventory and floating interpreter agree on all three component
widths for every operational single/custom configuration, not just witnesses. -/
theorem operational_floating_widths (p : Params) (hconfig : adapt p = .operational)
    (hf : p.floatingPoint = true) :
    p.widthA = p.floatFormat.width ∧ p.widthB = p.floatFormat.width ∧
      p.outWidth = p.floatFormat.width := by
  by_cases h1 : p.floatType ≠ 2
  · simp [Params.widthA, Params.widthB, Params.outWidth, Params.effectiveWidthA,
      Params.effectiveWidthB, Params.effectiveWidthAb, Params.floatFormat,
      Params.floatingWidth, FloatFormat.width, hf, h1]
  · have h2 := Classical.byContradiction h1
    have bounds := operational_custom_format p hconfig hf h2
    have add : (p.expWidth + p.fracWidth).toNat = p.expWidth.toNat + p.fracWidth.toNat := by
      omega
    simp [Params.widthA, Params.widthB, Params.outWidth, Params.effectiveWidthA,
      Params.effectiveWidthB, Params.effectiveWidthAb, Params.floatFormat,
      Params.floatingWidth, FloatFormat.width, hf, h2, add]

theorem operational_fixed_output_positive (p : Params) (hconfig : adapt p = .operational)
    (hf : p.floatingPoint = false) : 0 < p.outWidth := by
  have issues := ((adapt_operational_iff p).1 hconfig).2
  have nonpositive : ¬p.nBitsAb ≤ 0 := by
    intro hbad
    have missing : AdapterIssue.convertOutputWidth ∈ adapterIssues p := by
      simp [adapterIssues, hf, hbad]
    rw [issues] at missing
    simp at missing
  simp only [Params.outWidth, Params.effectiveWidthAb, hf,
    Bool.false_eq_true, ite_false]
  omega

/-- Every successful public numerical result is within the declared packed
output width, for both fixed and floating modes. -/
theorem arithmeticSpec_output_bounded (p : Params) (words : InputWords) (bits : Nat)
    (hconfig : adapt p = .operational) (result : arithmeticSpec p words = .ok bits) :
    bits < 2 ^ (2 * p.outWidth) := by
  cases hf : p.floatingPoint with
  | true =>
      have width := (operational_floating_widths p hconfig hf).2.2
      simp only [arithmeticSpec, hf, ite_true] at result
      have eq := Except.ok.inj result
      have bound := packComplex_bounded p.floatFormat.width
        (floatingComplex p.floatFormat p.conjugated words.1 words.2).1
        (floatingComplex p.floatFormat p.conjugated words.1 words.2).2
      rw [eq] at bound
      simpa only [Nat.two_mul, width] using bound
  | false =>
      let a := unpackComplex p.widthA words.1
      let b := unpackComplex p.widthB words.2
      let sums := complexIntSpec p.conjugated
        (signedDecode p.widthA a.1) (signedDecode p.widthA a.2)
        (signedDecode p.widthB b.1) (signedDecode p.widthB b.2)
      simp only [arithmeticSpec, hf] at result
      change (do
        let re ← convertFixedSpec p.quantization p.overflow p.outWidth
          (p.pointA + p.pointB) p.outPoint sums.1
        let im ← convertFixedSpec p.quantization p.overflow p.outWidth
          (p.pointA + p.pointB) p.outPoint sums.2
        pure (packComplex p.outWidth re im)) = (.ok bits : ResultWord) at result
      cases hre : convertFixedSpec p.quantization p.overflow p.outWidth
          (p.pointA + p.pointB) p.outPoint sums.1 with
      | error error =>
          rw [hre] at result
          change (Except.error error : ResultWord) = .ok bits at result
          cases result
      | ok re =>
          cases him : convertFixedSpec p.quantization p.overflow p.outWidth
              (p.pointA + p.pointB) p.outPoint sums.2 with
          | error error =>
              rw [hre, him] at result
              change (Except.error error : ResultWord) = .ok bits at result
              cases result
          | ok im =>
              rw [hre, him] at result
              change (Except.ok (packComplex p.outWidth re im) : ResultWord) =
                .ok bits at result
              have eq := Except.ok.inj result
              rw [← eq]
              simpa only [Nat.two_mul] using packComplex_bounded p.outWidth re im

theorem executeData_output_bounded (p : Params) (input : Stream InputWords)
    (enable : Enable) (t origin bits : Nat) (hconfig : adapt p = .operational)
    (result : executeData (generate p) input enable t = some ⟨origin, .ok bits⟩) :
    bits < 2 ^ (2 * p.outWidth) := by
  rw [executeData_contract] at result
  unfold dataSpec at result
  cases horigin : inputOrigin p enable t with
  | none => simp [horigin] at result
  | some n =>
      cases hinput : input n with
      | none => simp [horigin, hinput] at result
      | some words =>
          have heq : (⟨n, arithmeticSpec p (if discardSum p enable n then (0,0) else words)⟩ : Packet ResultWord) =
              ⟨origin, .ok bits⟩ := by simpa [horigin, hinput] using result
          exact arithmeticSpec_output_bounded p _ bits hconfig
            (congrArg Packet.value heq)

theorem signedDecode_zero (width : Nat) : signedDecode width 0 = 0 := by
  have hp := Nat.two_pow_pos (width - 1)
  have hn : ¬2 ^ (width - 1) ≤ 0 := by omega
  simp [signedDecode, hn]

theorem quantize_zero (q : Quant) (drop : Nat) : quantize q 0 drop = 0 := by
  have hp : (0 : Int) < 2 ^ drop := Int.pow_pos (by decide)
  have hn : ¬(2 : Int) ^ drop < 0 := by omega
  have hz : (2 : Int) ^ drop ≠ 0 := by omega
  cases q <;> simp [quantize, hn, hz]

theorem requantize_zero (q : Quant) (a b : Int) : requantize q 0 a b = 0 := by
  simp [requantize, quantize_zero]

theorem convertFixed_zero (q : Quant) (o : Overflow) (width : Nat) (hw : 0 < width)
    (a b : Int) : convertFixed q o width a b 0 = .ok 0 := by
  have hp : (0 : Int) < 2 ^ (width - 1) := Int.pow_pos (by decide)
  have hlo : ¬0 < signedLower width := by unfold signedLower; omega
  have hhi : ¬signedUpper width < 0 := by unfold signedUpper; omega
  have hw0 : width ≠ 0 := by omega
  cases o <;> simp [convertFixed, hw0, requantize_zero, hlo, hhi, wordBits]

theorem convertFixedSpec_zero (q : Quant) (o : Overflow) (width : Nat)
    (hw : 0 < width) (a b : Int) : convertFixedSpec q o width a b 0 = .ok 0 := by
  rw [← convertFixed_eq_spec]
  exact convertFixed_zero q o width hw a b

theorem decodeFloat_zero (f : FloatFormat) (he : 0 < f.expWidth) :
    decodeFloat f 0 = .finite false 0 (1 - (f.bias : Int) - (f.fractionBits : Int)) := by
  have hp := Nat.pow_le_pow_right (n := 2) (i := 1) (j := f.expWidth)
    (by decide) (show 1 ≤ f.expWidth by omega)
  have hn : 2 ^ f.expWidth - 1 ≠ 0 := by simp only [Nat.pow_one] at hp; omega
  simp [decodeFloat, Ne.symm hn]

theorem decodePrimitiveFloat_zero (f : FloatFormat) (he : 0 < f.expWidth) :
    decodePrimitiveFloat f 0 =
      .finite false 0 (1 - (f.bias : Int) - (f.fractionBits : Int)) := by
  rw [decodePrimitiveFloat, flushSubnormal_zero, decodeFloat_zero f he]

theorem mulFloat_zero (f : FloatFormat) (he : 0 < f.expWidth) : mulFloat f 0 0 = 0 := by
  simp [mulFloat, decodePrimitiveFloat_zero f he, mulFP, encodePrimitiveFloat, floatFields]

theorem addFloat_zero (f : FloatFormat) (he : 0 < f.expWidth) : addFloat f 0 0 = 0 := by
  simp [addFloat, decodePrimitiveFloat_zero f he, addFP, encodePrimitiveFloat, floatFields]

theorem subFloat_zero (f : FloatFormat) (he : 0 < f.expWidth) : subFloat f 0 0 = 0 := by
  simp [subFloat, decodePrimitiveFloat_zero f he, negateFP, addFP, encodePrimitiveFloat,
    floatFields]

theorem floatingComplex_zero (f : FloatFormat) (he : 0 < f.expWidth) (conj : Bool) :
    floatingComplex f conj 0 0 = (0, 0) := by
  simp [floatingComplex, unpackComplex, mulFloat_zero f he,
    addFloat_zero f he, subFloat_zero f he]

/-- Zero is a successful numerical witness for every operational parameter
tuple, including Flag as error, every binary point, and single/custom floats. -/
theorem operational_zero_result (p : Params) (hconfig : adapt p = .operational) :
    arithmeticSpec p (0, 0) = .ok 0 := by
  cases hf : p.floatingPoint with
  | false =>
      have hw := operational_fixed_output_positive p hconfig hf
      simp [arithmeticSpec, hf, unpackComplex, signedDecode_zero, complexIntSpec,
        convertFixedSpec_zero _ _ _ hw, packComplex]
      change (Except.ok (packComplex p.outWidth 0 0) : ResultWord) = .ok 0
      simp [packComplex]
  | true =>
      have valid := operational_float_model_valid p hconfig hf
      have he : 0 < p.floatFormat.expWidth := by
        unfold FloatFormat.ModelValid at valid
        omega
      simp [arithmeticSpec, hf, floatingComplex_zero _ he, packComplex]

/-- A single present zero input under continuous service produces a successful
zero output with its original clock tag for every operational family member. -/
theorem operational_zero_delivery (p : Params) (n : Nat)
    (hconfig : adapt p = .operational) :
    evaluateFamily p (fun _ => some (0, 0)) always (n + p.dataClockDelay) =
      .running ⟨some ⟨n, .ok 0⟩, validSpec p always (n + p.dataClockDelay)⟩ := by
  simpa only [operational_zero_result p hconfig] using
    operational_continuous_delivery p (fun _ => some (0, 0)) n (0, 0) hconfig rfl

/-- The same origin may be held across clocks, but cannot appear at two
different enabled-service counts in a positive-depth bank. -/
theorem serviceIndex_no_duplicate_service (enable : Enable) (depth t u n : Nat)
    (ht : serviceIndex (depth + 1) enable t = some n)
    (hu : serviceIndex (depth + 1) enable u = some n) :
    serviceCount enable t = serviceCount enable u := by
  have a := (serviceIndex_iff enable depth t n).1 ht
  have b := (serviceIndex_iff enable depth u n).1 hu
  omega

theorem serviceIndex_order (enable : Enable) (depth t u n m : Nat) (htu : t ≤ u)
    (ht : serviceIndex (depth + 1) enable t = some n)
    (hu : serviceIndex (depth + 1) enable u = some m) : n ≤ m := by
  have a := (serviceIndex_iff enable depth t n).1 ht
  have b := (serviceIndex_iff enable depth u m).1 hu
  have time := serviceCount_mono enable t u htu
  by_cases order : n ≤ m
  · exact order
  · have origin := serviceCount_mono enable (m + 1) n (by omega)
    have step := serviceCount_step enable n
    simp only [a.2.1, ite_true] at step
    omega

theorem serviceIndex_strict_order (enable : Enable) (depth t u n m : Nat) (htu : t ≤ u)
    (ht : serviceIndex (depth + 1) enable t = some n)
    (hu : serviceIndex (depth + 1) enable u = some m)
    (hservice : serviceCount enable t < serviceCount enable u) : n < m := by
  have order := serviceIndex_order enable depth t u n m htu ht hu
  have different : n ≠ m := by
    intro equal
    subst m
    have same := serviceIndex_no_duplicate_service enable depth t u n ht hu
    omega
  omega

theorem common_enable_identity_no_duplicate_service (p : Params) (enable : Enable)
    (depth t u n : Nat) (ha : p.async = true) (hp : p.pipelinedEnable = false)
    (hd : p.mulDelay + p.extraDelay + p.addDelay + p.convertDelay = depth + 1)
    (ht : inputOrigin p enable t = some n) (hu : inputOrigin p enable u = some n) :
    serviceCount enable t = serviceCount enable u := by
  apply serviceIndex_no_duplicate_service enable depth t u n
  · simpa only [inputOrigin_common_enable p enable t ha hp, hd] using ht
  · simpa only [inputOrigin_common_enable p enable u ha hp, hd] using hu

theorem common_enable_identity_order (p : Params) (enable : Enable)
    (depth t u n m : Nat) (ha : p.async = true) (hp : p.pipelinedEnable = false)
    (hd : p.mulDelay + p.extraDelay + p.addDelay + p.convertDelay = depth + 1)
    (htu : t ≤ u) (ht : inputOrigin p enable t = some n)
    (hu : inputOrigin p enable u = some m) : n ≤ m := by
  apply serviceIndex_order enable depth t u n m htu
  · simpa only [inputOrigin_common_enable p enable t ha hp, hd] using ht
  · simpa only [inputOrigin_common_enable p enable u ha hp, hd] using hu

theorem common_enable_identity_strict_order (p : Params) (enable : Enable)
    (depth t u n m : Nat) (ha : p.async = true) (hp : p.pipelinedEnable = false)
    (hd : p.mulDelay + p.extraDelay + p.addDelay + p.convertDelay = depth + 1)
    (htu : t ≤ u) (ht : inputOrigin p enable t = some n)
    (hu : inputOrigin p enable u = some m)
    (hservice : serviceCount enable t < serviceCount enable u) : n < m := by
  apply serviceIndex_strict_order enable depth t u n m htu
  · simpa only [inputOrigin_common_enable p enable t ha hp, hd] using ht
  · simpa only [inputOrigin_common_enable p enable u ha hp, hd] using hu
  · exact hservice

end Casper.CmultFamily
