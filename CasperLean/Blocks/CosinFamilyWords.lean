import CasperLean.Blocks.CosinFamilyCoefficients
import CasperLean.Blocks.CosinFamilyHistory

/-! Word range, exact public metadata, and source-event annotations for every
present sample, including both startup phases. The only numerical-domain premise
is positivity of the custom floating fields; memory bounds come from `Images`.
No child-correctness or desired-output proposition is assumed. -/
namespace Casper.Blocks.CosinFamily

theorem memoryWordWidth_fixed (c : Config) (hf : c.format = .fixed) :
    memoryWordWidth c = c.width := by simp [memoryWordWidth, hf]

theorem convertValue_bound (c : Config) (bits : Nat) (hc : referenceNumericDomain c)
    (hb : bits < 2 ^ memoryWordWidth c) :
    convertValue c bits < 2 ^ outputWordWidth c := by
  by_cases hf : c.format = .fixed
  · rw [memoryWordWidth_fixed c hf] at hb
    simpa [convertValue, outputWordWidth, hf] using hb
  · have hp : 0 < resolvedFracWidth c := (hc.resolve_left hf).2
    have hw := floatWordWidth_eq (resolvedExpWidth c) (resolvedFracWidth c) hp
    simpa [convertValue, outputWordWidth, hf, hw, wordModulus] using
      convertFloat_bound (resolvedExpWidth c) (resolvedFracWidth c)
        (resolvedExpWidth c) (resolvedFracWidth c) bits

theorem invertValue_bound (c : Config) (negative : Bool) (bits : Nat)
    (hc : referenceNumericDomain c) (hb : bits < 2 ^ outputWordWidth c) :
    invertValue c negative bits < 2 ^ outputWordWidth c := by
  cases negative with
  | false => simpa [invertValue] using hb
  | true =>
    by_cases hf : c.format = .fixed
    · simpa [invertValue, outputWordWidth, hf, wordModulus] using
        saturatingNegate_bound c.width bits
    · have hp : 0 < resolvedFracWidth c := (hc.resolve_left hf).2
      have hw := floatWordWidth_eq (resolvedExpWidth c) (resolvedFracWidth c) hp
      simpa [invertValue, outputWordWidth, hf, hw, wordModulus] using
        floatNegate_bound (resolvedExpWidth c) (resolvedFracWidth c) bits

theorem tableZero_bound (c : Config) (images : Images c) (lane : Bool) :
    tableZero c images lane < 2 ^ memoryWordWidth c :=
  (images (imageLane c lane) ⟨0, lookupDepth_pos c⟩).isLt

theorem tableValueAt_bound (c : Config) (images : Images c) (lane : Bool) (address : Nat) :
    tableValueAt c images lane address < 2 ^ memoryWordWidth c :=
  by
    unfold tableValueAt
    split
    · unfold endpointWord memoryWordWidth
      split
      · exact quantizeFixed_bound _ _ _
      · exact encodeDyadic_bound _ _ _ _ _
    · exact (images (imageLane c lane)
      ⟨addressFormula c (dataLane c lane) address,
      addressFormula_lt_lookupDepth c (dataLane c lane) address⟩).isLt

theorem eventResult_bits_bound (c : Config) (images : Images c) (lane : Bool)
    (dataAddress signAddress time : Nat) (hc : referenceNumericDomain c) :
    (eventResult c images lane dataAddress signAddress time).bits < 2 ^ outputWordWidth c := by
  apply invertValue_bound c _ _ hc
  exact convertValue_bound c _ hc (tableValueAt_bound c images lane dataAddress)

/-- Fixed binary points are retained exactly; floating outputs use the reference
format tag and its exponent-plus-precision word size. Port fields identify
the selected data and sign addresses. -/
def WordTyped (c : Config) (lane : Bool) (word : DataOutput) : Prop :=
  word.bits < 2 ^ outputWordWidth c ∧
  word.width = outputWordWidth c ∧
  word.binaryPoint = (if c.format = .fixed then c.binaryPoint else 0) ∧
  word.format = c.format ∧
  word.dataPort = thetaPort c (dataLane c lane) ∧
  word.signPort = (if difference c = 0 then none else some (thetaPort c lane))

theorem makeOutput_typed (c : Config) (lane : Bool) (bits : Nat)
    (dataOrigin signOrigin : Option Nat) (hb : bits < 2 ^ outputWordWidth c) :
    WordTyped c lane (makeOutput c lane bits dataOrigin signOrigin) :=
  ⟨hb, rfl, rfl, rfl, rfl, rfl⟩

theorem eventResult_typed (c : Config) (images : Images c) (lane : Bool)
    (dataAddress signAddress time : Nat) (hc : referenceNumericDomain c) :
    WordTyped c lane (eventResult c images lane dataAddress signAddress time) :=
  makeOutput_typed c lane _ _ _ (eventResult_bits_bound c images lane
    dataAddress signAddress time hc)

theorem eventResult_metadata (c : Config) (images : Images c) (lane : Bool)
    (dataAddress signAddress time : Nat) :
    (eventResult c images lane dataAddress signAddress time).width = outputWordWidth c ∧
    (eventResult c images lane dataAddress signAddress time).binaryPoint =
      (if c.format = .fixed then c.binaryPoint else 0) ∧
    (eventResult c images lane dataAddress signAddress time).format = c.format ∧
    (eventResult c images lane dataAddress signAddress time).dataPort =
      thetaPort c (dataLane c lane) ∧
    (eventResult c images lane dataAddress signAddress time).signPort =
      (if difference c = 0 then none else some (thetaPort c lane)) ∧
    (eventResult c images lane dataAddress signAddress time).dataOrigin = some time ∧
    (eventResult c images lane dataAddress signAddress time).signOrigin =
      (if difference c = 0 then none else some time) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A present post-fill sample necessarily comes from actual supplied addresses.
This is a converse to delivery, derived from the interpreter's optional inputs. -/
theorem eventSpec_present_eventResult (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (time : Nat) (word : DataOutput)
    (h : eventSpec c images ins lane time = some word) :
    ∃ dataAddress signAddress,
      addressAt c ins (dataLane c lane) time = some dataAddress ∧
      (difference c ≠ 0 → addressAt c ins lane time = some signAddress) ∧
      word = eventResult c images lane dataAddress signAddress time := by
  cases hd : addressAt c ins (dataLane c lane) time with
  | none => simp [eventSpec, addressReference, hd, combine] at h
  | some dataAddress =>
    by_cases hz : difference c = 0
    · have hs : difference c ≠ 0 → addressAt c ins lane time = some 0 := by
        intro hn
        exact False.elim (hn hz)
      have he := eventSpec_eq_eventResult c images ins lane time dataAddress 0 hd hs
      exact ⟨dataAddress, 0, rfl, hs, (Option.some.inj (he.symm.trans h)).symm⟩
    · cases hs : addressAt c ins lane time with
      | none => simp [eventSpec, signReference, hz, hs, combine] at h
      | some signAddress =>
        have he := eventSpec_eq_eventResult c images ins lane time dataAddress signAddress hd
          (fun _ => hs)
        exact ⟨dataAddress, signAddress, rfl, (fun _ => rfl),
          (Option.some.inj (he.symm.trans h)).symm⟩

/-- Every present sample at every clock has bounded bits and exact metadata.
Before full latency, samples are initialized words or the initial-address table
read and carry no source event. Afterwards both event tags are exact, including
the absence of an active sign-source event when no inversion table is used. -/
theorem dataSpec_word_contract (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (time : Nat) (word : DataOutput) (hc : referenceNumericDomain c)
    (h : dataSpec c images ins lane time = some word) :
    WordTyped c lane word ∧
    word.dataOrigin = (if time < totalLatency c then none else some (time - totalLatency c)) ∧
    word.signOrigin = (if time < totalLatency c ∨ difference c = 0 then none
      else some (time - totalLatency c)) := by
  by_cases ht : time < tailLatency c
  · have he := dataSpec_startup_zero c images ins lane time ht
    rw [he] at h
    have hw : makeOutput c lane 0 none none = word := Option.some.inj h
    rw [← hw]
    have htotal : time < totalLatency c := by
      rw [totalLatency_address_tail]
      omega
    refine ⟨makeOutput_typed c lane 0 none none (wordModulus_pos _), ?_, ?_⟩ <;>
      simp [makeOutput, htotal]
  · by_cases htotal : time < totalLatency c
    · have he := dataSpec_startup_tableZero c images ins lane time (by omega) htotal
      rw [he] at h
      have hw : makeOutput c lane (convertValue c (tableZero c images lane)) none none = word :=
        Option.some.inj h
      rw [← hw]
      refine ⟨makeOutput_typed c lane _ none none
        (convertValue_bound c _ hc (tableZero_bound c images lane)), ?_, ?_⟩ <;>
        simp [makeOutput, htotal]
    · have he := dataSpec_at_delivery c images ins lane (time - totalLatency c)
      have htime : time - totalLatency c + totalLatency c = time := by omega
      rw [htime] at he
      rw [he] at h
      obtain ⟨da, sa, _, _, hw⟩ := eventSpec_present_eventResult c images ins lane
        (time - totalLatency c) word h
      rw [hw]
      refine ⟨eventResult_typed c images lane da sa _ hc, ?_, ?_⟩ <;> simp [htotal]

theorem dataOutput_word_contract (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (time : Nat) (word : DataOutput) (ht : c.tableBits ≠ 0)
    (hc : referenceNumericDomain c)
    (h : dataOutput (generate c images) ins lane time = some word) :
    WordTyped c lane word ∧
    word.dataOrigin = (if time < totalLatency c then none else some (time - totalLatency c)) ∧
    word.signOrigin = (if time < totalLatency c ∨ difference c = 0 then none
      else some (time - totalLatency c)) := by
  rw [dataOutput_eq_dataSpec _ _ _ _ _ ht] at h
  exact dataSpec_word_contract c images ins lane time word hc h

theorem dataOutput_bits_bound (c : Config) (images : Images c) (ins : Inputs α)
    (lane : Bool) (time : Nat) (word : DataOutput) (ht : c.tableBits ≠ 0)
    (hc : referenceNumericDomain c)
    (h : dataOutput (generate c images) ins lane time = some word) :
    word.bits < 2 ^ word.width := by
  have hword := (dataOutput_word_contract c images ins lane time word ht hc h).1
  rw [hword.2.1]
  exact hword.1

theorem constructed_dataOutput_word_contract (c : Config) (coefficients : Coefficients)
    (ins : Inputs α) (lane : Bool) (time : Nat) (word : DataOutput) (ht : c.tableBits ≠ 0)
    (hc : referenceNumericDomain c)
    (h : dataOutput (generate c (constructedImages c coefficients)) ins lane time = some word) :
    WordTyped c lane word ∧
    word.dataOrigin = (if time < totalLatency c then none else some (time - totalLatency c)) ∧
    word.signOrigin = (if time < totalLatency c ∨ difference c = 0 then none
      else some (time - totalLatency c)) :=
  dataOutput_word_contract c _ ins lane time word ht hc h

end Casper.Blocks.CosinFamily
