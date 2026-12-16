import CasperLean.Blocks.BusMultFamilySemantics

/-!
Shape, complete packing/decoding, state, and useful-operation properties of the
generated bus multiplier interpreter. These results impose no desired-output
or child-correctness premise. Numerical productivity assumptions concern only
input bus capacity and the declared positive-width scalar configuration.
-/

namespace Casper.BusMultFamily

theorem result_pure {α ε : Type} (a : α) : (pure a : Except ε α) = Except.ok a := rfl
theorem result_ok_bind {α β ε : Type} (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a := rfl
theorem result_error_bind {α β ε : Type} (e : ε) (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = Except.error e := rfl
theorem result_ok_map {α β ε : Type} (a : α) (f : α → β) :
    f <$> (Except.ok a : Except ε α) = Except.ok (f a) := rfl
theorem result_error_map {α β ε : Type} (e : ε) (f : α → β) :
    f <$> (Except.error e : Except ε α) = Except.error e := rfl
theorem option_some_bind {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl
theorem option_pure {α : Type} (a : α) : (pure a : Option α) = some a := rfl

/-- Successful collection preserves every lane's width and corresponding
arithmetic result, in list order; it cannot silently truncate or drop a lane. -/
theorem collectWords_components (xs : List (Lane × Except EvalError Nat))
    (words : List Word) (h : collectWords xs = .ok words) :
    words.map Word.width = xs.map (fun x => x.1.format.outputWidth) ∧
    xs.map Prod.snd = words.map (fun w => (Except.ok w.bits : Except EvalError Nat)) := by
  induction xs generalizing words with
  | nil =>
      change Except.ok [] = Except.ok words at h
      have hw := Except.ok.inj h
      cases hw
      exact ⟨rfl, rfl⟩
  | cons x xs ih =>
      rcases x with ⟨lane, result⟩
      cases result with
      | error error =>
          change Except.error error = Except.ok words at h
          cases h
      | ok bits =>
          cases hc : collectWords xs with
          | error error =>
              simp only [collectWords, hc, result_pure, result_ok_bind, result_error_bind] at h
              cases h
          | ok rest =>
              have hw : (⟨lane.format.outputWidth, bits⟩ :: rest) = words := by
                exact Except.ok.inj (by simpa only [collectWords, hc,
                  result_pure, result_ok_bind, result_error_bind, result_ok_map, result_error_map] using h)
              cases hw
              have tail := ih rest hc
              exact ⟨by simp only [List.map_cons, tail.1],
                by simp only [List.map_cons, tail.2]⟩

theorem collectWords_widths (xs : List (Lane × Except EvalError Nat))
    (words : List Word) (h : collectWords xs = .ok words) :
    words.map Word.width = xs.map (fun x => x.1.format.outputWidth) :=
  (collectWords_components xs words h).1

theorem collectWords_length (xs : List (Lane × Except EvalError Nat))
    (words : List Word) (h : collectWords xs = .ok words) :
    words.length = xs.length := by
  have hn := congrArg List.length (collectWords_widths xs words h)
  simpa only [List.length_map] using hn

theorem collectWords_map_ok (lanes : List Lane) (value : Lane → Nat) :
    collectWords (lanes.map fun lane => (lane, Except.ok (value lane))) =
      .ok (lanes.map fun lane => Word.mk lane.format.outputWidth (value lane)) := by
  induction lanes with
  | nil => rfl
  | cons lane lanes ih =>
      simp only [List.map_cons, collectWords, ih, result_pure, result_ok_bind]

/-- The leftmost represented error is observable; later lanes cannot hide it.
The before is explicitly made of successful arithmetic words. -/
theorem collectWords_first_error (before : List (Lane × Nat)) (lane : Lane)
    (error : EvalError) (suffix : List (Lane × Except EvalError Nat)) :
    collectWords ((before.map fun p => (p.1, Except.ok p.2)) ++
      (lane, Except.error error) :: suffix) = .error error := by
  induction before with
  | nil => rfl
  | cons p before ih =>
      simp only [List.map_cons, List.cons_append, collectWords, ih,
        result_pure, result_ok_bind, result_error_bind]

theorem packWordsSpec_bounded (words : List Word) :
    (packWordsSpec words).bits < 2 ^ (packWordsSpec words).width := by
  rw [← packWords_contract]
  exact packWords_bounded words

/-- Concatenation gives a genuine most-significant-before identity. -/
theorem packWords_append (before suffix : List Word) :
    packWords (before ++ suffix) =
      ⟨(packWords before).width + (packWords suffix).width,
        (packWords before).bits * 2 ^ (packWords suffix).width + (packWords suffix).bits⟩ := by
  induction before with
  | nil => simp [packWords]
  | cons word before ih =>
      simp [packWords, ih, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- Every position decodes correctly, including repeated equal payloads,
arbitrary before/suffix widths, and zero-width fields. -/
theorem packing_roundtrip_at (before suffix : List Word) (word : Word)
    (point arithmetic : Int) :
    slice ⟨(packWords before).width, word.width, point, arithmetic⟩
      (packWords (before ++ word :: suffix)) = some (word.bits % 2 ^ word.width) := by
  have hp := Nat.two_pow_pos (packWords suffix).width
  have hb := packWords_bounded suffix
  have hd :
      ((packWords before).bits * 2 ^ (word.width + (packWords suffix).width) +
        ((word.bits % 2 ^ word.width) * 2 ^ (packWords suffix).width +
          (packWords suffix).bits)) / 2 ^ (packWords suffix).width =
        (packWords before).bits * 2 ^ word.width + word.bits % 2 ^ word.width := by
    have hr :
        (packWords before).bits * 2 ^ (word.width + (packWords suffix).width) +
          ((word.bits % 2 ^ word.width) * 2 ^ (packWords suffix).width +
            (packWords suffix).bits) =
        ((packWords before).bits * 2 ^ word.width + word.bits % 2 ^ word.width) *
          2 ^ (packWords suffix).width + (packWords suffix).bits := by
      simp [Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [hr, Nat.mul_comm _ (2 ^ (packWords suffix).width), Nat.mul_add_div hp,
      Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [packWords_append]
  simp only [packWords, slice]
  have hfit : (packWords before).width + word.width ≤
      (packWords before).width + (word.width + (packWords suffix).width) := by omega
  have hshift : (packWords before).width + (word.width + (packWords suffix).width) -
      (packWords before).width - word.width = (packWords suffix).width := by omega
  simp only [hfit, ite_true, hshift, hd, Nat.mul_add_mod', Nat.mod_mod]

/-- All data stages preserve the lane vector length before final bus packing. -/
theorem frame_stage_lengths (r : Resolved) (input : Word × Word) :
    (extractFrame r input).length = r.lanes.length ∧
    (multiplyFrame r (extractFrame r input)).length = r.lanes.length ∧
    (addFrame r (multiplyFrame r (extractFrame r input))).length = r.lanes.length ∧
    (convertFrame r (addFrame r (multiplyFrame r (extractFrame r input)))).length =
      r.lanes.length := by
  simp only [extractFrame, multiplyFrame, addFrame, convertFrame,
    mapLanes_map, List.length_map, and_self]

/-- Output width is exactly the sum of the generated lane widths. The word
is canonical even if a primitive input payload was noncanonical. -/
theorem busSpec_shape (r : Resolved) (input : Word × Word) (output : Word)
    (h : busSpec r input = .ok output) :
    output.width = (r.lanes.map fun lane => lane.format.outputWidth).sum ∧
    output.bits < 2 ^ output.width := by
  cases hc : collectWords (r.lanes.map fun lane => (lane, laneSpec r lane input)) with
  | error error =>
      simp only [busSpec, hc, mapResult] at h
      cases h
  | ok words =>
      have hw : packWordsSpec words = output := by
        exact Except.ok.inj (by simpa only [busSpec, hc, mapResult] using h)
      cases hw
      constructor
      · change (words.map Word.width).sum = _
        have hs := congrArg List.sum (collectWords_widths _ words hc)
        simpa only [List.map_map, Function.comp_def] using hs
      · exact packWordsSpec_bounded words

theorem executeData_success_shape (r : Resolved) (input : Inputs) (t : Nat)
    (packet : Packet (Except EvalError Word)) (output : Word)
    (h : executeData r input t = some packet) (hv : packet.value = .ok output) :
    output.width = (r.lanes.map fun lane => lane.format.outputWidth).sum ∧
    output.bits < 2 ^ output.width := by
  rw [executeData_contract] at h
  unfold dataSpec origin at h
  split at h
  · cases ha : input.a (t - r.dataDelay) with
    | none => simp [ha] at h
    | some a =>
        cases hb : input.b (t - r.dataDelay) with
        | none => simp [ha, hb] at h
        | some b =>
            have hp : Packet.mk (t - r.dataDelay) (busSpec r (a, b)) = packet := by
              exact Option.some.inj (by simpa only [ha, hb, option_pure, option_some_bind] using h)
            have hs : busSpec r (a, b) = .ok output :=
              (congrArg Packet.value hp).trans hv
            exact busSpec_shape r (a, b) output hs
  · simp at h

/-- All individual register cells are unobserved initially. -/
theorem bankState_initial (input : Stream α) (depth : Nat) :
    bankState input depth 0 = List.replicate depth none := by
  have constant : ∀ xs : List Nat,
      xs.map (fun _ => (none : Option α)) = List.replicate xs.length none := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]
  simpa [bankState, registers] using constant (List.range depth)

theorem bankState_cell (input : Stream α) (depth t index : Nat) (h : index < depth) :
    (bankState input depth t)[index]? = some (registers input (index + 1) t) := by
  simp [bankState, h]

theorem bankState_cell_step (input : Stream α) (depth t index : Nat) (h : index < depth) :
    (bankState input depth (t + 1))[index]? = some (registers input index t) := by
  rw [bankState_cell input depth (t + 1) index h]
  rfl

theorem replicaBitsSpec_zero (width copies : Nat) : replicaBitsSpec width 0 copies = 0 := by
  induction copies with
  | zero => rfl
  | succ copies ih => simp [replicaBitsSpec, ih]

theorem fieldSpec_zero (copies : Nat) (field : Field) (width : Nat)
    (h : field.offset + field.width ≤ copies * width) :
    fieldSpec copies field ⟨width, 0⟩ = some 0 := by
  simp [fieldSpec, h, replicaBitsSpec_zero]

theorem packedBitsSpec_zero (xs : List α) (width : α → Nat) :
    packedBitsSpec (xs.map fun x => Word.mk (width x) 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [packedBitsSpec, ih]

theorem fixed_complex_zero_productive (f : LaneFormat)
    (mode : f.mode = .fixedComplex) (hw : 0 < f.widthOut) :
    arithmeticImpl f 0 0 = .ok 0 := by
  have decode_zero (s : Bool) (width : Nat) : decodeFixed s width 0 = 0 := by
    have hp := Nat.two_pow_pos (width - 1)
    cases s <;> simp [decodeFixed, Casper.CmultFamily.signedDecode,
      show ¬ 2 ^ (width - 1) ≤ 0 by omega]
  have convert_zero : convertScalar f.signedOut f.quantization f.overflow
      f.widthOut (f.pointA + f.pointB) f.pointOut 0 = .ok 0 :=
    convertScalar_zero f.signedOut f.quantization f.overflow f.widthOut hw
      (f.pointA + f.pointB) f.pointOut
  simp [arithmeticImpl, productStage, sumStage, convertStage, mode,
    Casper.CmultFamily.unpackComplex, Casper.CmultFamily.fourProducts,
    decode_zero, convert_zero, packResults, result_pure, result_ok_bind,
    Casper.CmultFamily.packComplex]

theorem decodePrimitiveFloat_zero (f : Casper.CmultFamily.FloatFormat)
    (he : 0 < f.expWidth) :
    Casper.CmultFamily.decodePrimitiveFloat f 0 =
      .finite false 0 (1 - (f.bias : Int) - (f.fractionBits : Int)) := by
  have hn : 2 ^ f.expWidth - 1 ≠ 0 := by
    cases hx : f.expWidth with
    | zero => simp [hx] at he
    | succ n =>
        have hp := Nat.two_pow_pos n
        rw [Nat.pow_succ]
        omega
  simp [Casper.CmultFamily.decodePrimitiveFloat, Casper.CmultFamily.flushSubnormal_zero,
    Casper.CmultFamily.decodeFloat, Ne.symm hn]

theorem floating_primitives_zero (f : Casper.CmultFamily.FloatFormat)
    (he : 0 < f.expWidth) :
    Casper.CmultFamily.mulFloat f 0 0 = 0 ∧
    Casper.CmultFamily.addFloat f 0 0 = 0 ∧
    Casper.CmultFamily.subFloat f 0 0 = 0 := by
  simp [Casper.CmultFamily.mulFloat, Casper.CmultFamily.addFloat,
    Casper.CmultFamily.subFloat, decodePrimitiveFloat_zero f he,
    Casper.CmultFamily.mulFP, Casper.CmultFamily.addFP, Casper.CmultFamily.negateFP,
    Casper.CmultFamily.encodePrimitiveFloat, Casper.CmultFamily.floatFields]

theorem floating_zero_productive (f : LaneFormat)
    (mode : f.mode = .floatingScalar ∨ f.mode = .floatingComplex)
    (he : 0 < f.floatFormat.expWidth) : arithmeticImpl f 0 0 = .ok 0 := by
  have zeros := floating_primitives_zero f.floatFormat he
  rcases mode with mode | mode <;>
    simp [arithmeticImpl, productStage, sumStage, convertStage, mode,
      Casper.CmultFamily.unpackComplex, zeros.1, zeros.2.1, zeros.2.2,
      Casper.CmultFamily.packComplex]

/-- Every numerical mode has useful zero operation for arbitrary positive
fixed output widths or positive floating exponent widths. -/
theorem arithmetic_zero_productive (f : LaneFormat)
    (fixed : f.mode = .fixedScalar ∨ f.mode = .fixedComplex → 0 < f.widthOut)
    (floating : f.mode = .floatingScalar ∨ f.mode = .floatingComplex →
      0 < f.floatFormat.expWidth) : arithmeticImpl f 0 0 = .ok 0 := by
  cases hm : f.mode with
  | fixedScalar => exact fixed_scalar_zero_productive f hm (fixed (Or.inl hm))
  | fixedComplex => exact fixed_complex_zero_productive f hm (fixed (Or.inr hm))
  | floatingScalar => exact floating_zero_productive f (Or.inl hm) (floating (Or.inl hm))
  | floatingComplex => exact floating_zero_productive f (Or.inr hm) (floating (Or.inr hm))

theorem laneSpec_zero_productive (r : Resolved) (lane : Lane) (wa wb : Nat)
    (ha : lane.fieldA.offset + lane.fieldA.width ≤ r.replicationA * wa)
    (hb : lane.fieldB.offset + lane.fieldB.width ≤ r.replicationB * wb)
    (hm : lane.format.mode = .fixedScalar) (hw : 0 < lane.format.widthOut) :
    laneSpec r lane (⟨wa, 0⟩, ⟨wb, 0⟩) = .ok 0 := by
  have hnum : arithmeticSpec lane.format 0 0 = .ok 0 := by
    rw [← arithmeticImpl_contract]
    exact fixed_scalar_zero_productive lane.format hm hw
  simp only [laneSpec, laneWordsSpec, fieldSpec_zero _ _ _ ha,
    fieldSpec_zero _ _ _ hb, optionResult, result_pure, result_ok_bind,
    hnum, liftArithmetic]

/-- Parameterized successful zero operation for any number of scalar lanes,
including the empty list. Assumptions describe input capacity and formats,
not arithmetic outputs or a desired execution relation. -/
theorem busSpec_zero_productive (r : Resolved) (wa wb : Nat)
    (legal : ∀ lane ∈ r.lanes,
      lane.fieldA.offset + lane.fieldA.width ≤ r.replicationA * wa ∧
      lane.fieldB.offset + lane.fieldB.width ≤ r.replicationB * wb ∧
      lane.format.mode = .fixedScalar ∧ 0 < lane.format.widthOut) :
    busSpec r (⟨wa, 0⟩, ⟨wb, 0⟩) =
      .ok ⟨(r.lanes.map fun lane => lane.format.outputWidth).sum, 0⟩ := by
  have hlanes :
      (r.lanes.map fun lane => (lane, laneSpec r lane (⟨wa, 0⟩, ⟨wb, 0⟩))) =
        r.lanes.map (fun lane => (lane, (Except.ok 0 : Except EvalError Nat))) := by
    apply List.map_congr_left
    intro lane hl
    have h := legal lane hl
    rw [laneSpec_zero_productive r lane wa wb h.1 h.2.1 h.2.2.1 h.2.2.2]
  simp only [busSpec, hlanes, collectWords_map_ok, mapResult, packWordsSpec,
    packedBitsSpec_zero, List.map_map, Function.comp_def]

theorem execute_zero_productive (r : Resolved) (wa wb event : Nat)
    (legal : ∀ lane ∈ r.lanes,
      lane.fieldA.offset + lane.fieldA.width ≤ r.replicationA * wa ∧
      lane.fieldB.offset + lane.fieldB.width ≤ r.replicationB * wb ∧
      lane.format.mode = .fixedScalar ∧ 0 < lane.format.widthOut) :
    executeData r ⟨fun _ => some ⟨wa, 0⟩, fun _ => some ⟨wb, 0⟩, fun _ => some 0⟩
      (event + r.dataDelay) =
      some ⟨event, .ok ⟨(r.lanes.map fun lane => lane.format.outputWidth).sum, 0⟩⟩ := by
  rw [productive_stream, busSpec_zero_productive r wa wb legal]

/-- Input-side and format-side conditions for a useful zero frame. No
output, implementation equality, or child-correctness property is assumed. -/
def ZeroFrameLegal (r : Resolved) (wa wb : Nat) : Prop :=
  ∀ lane ∈ r.lanes,
    lane.fieldA.offset + lane.fieldA.width ≤ r.replicationA * wa ∧
    lane.fieldB.offset + lane.fieldB.width ≤ r.replicationB * wb ∧
    ((lane.format.mode = .fixedScalar ∨ lane.format.mode = .fixedComplex) →
      0 < lane.format.widthOut) ∧
    ((lane.format.mode = .floatingScalar ∨ lane.format.mode = .floatingComplex) →
      0 < lane.format.floatFormat.expWidth)

theorem busSpec_zero_productive_all_modes (r : Resolved) (wa wb : Nat)
    (legal : ZeroFrameLegal r wa wb) :
    busSpec r (⟨wa, 0⟩, ⟨wb, 0⟩) =
      .ok ⟨(r.lanes.map fun lane => lane.format.outputWidth).sum, 0⟩ := by
  have hlanes :
      (r.lanes.map fun lane => (lane, laneSpec r lane (⟨wa, 0⟩, ⟨wb, 0⟩))) =
        r.lanes.map (fun lane => (lane, (Except.ok 0 : Except EvalError Nat))) := by
    apply List.map_congr_left
    intro lane hl
    have h := legal lane hl
    have hnum : arithmeticSpec lane.format 0 0 = .ok 0 := by
      rw [← arithmeticImpl_contract]
      exact arithmetic_zero_productive lane.format h.2.2.1 h.2.2.2
    simp only [laneSpec, laneWordsSpec, fieldSpec_zero _ _ _ h.1,
      fieldSpec_zero _ _ _ h.2.1, optionResult, result_pure, result_ok_bind,
      hnum, liftArithmetic]
  simp only [busSpec, hlanes, collectWords_map_ok, mapResult, packWordsSpec,
    packedBitsSpec_zero, List.map_map, Function.comp_def]

theorem execute_zero_productive_all_modes (r : Resolved) (wa wb event : Nat)
    (legal : ZeroFrameLegal r wa wb) :
    executeData r ⟨fun _ => some ⟨wa, 0⟩, fun _ => some ⟨wb, 0⟩, fun _ => some 0⟩
      (event + r.dataDelay) =
      some ⟨event, .ok ⟨(r.lanes.map fun lane => lane.format.outputWidth).sum, 0⟩⟩ := by
  rw [productive_stream, busSpec_zero_productive_all_modes r wa wb legal]

end Casper.BusMultFamily
