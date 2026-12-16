import CasperLean.Blocks.FftFamilyModel

/-!
Independent finite-bit contract for the source Logical OR. The accepted typed
primitive requires equal widths. Grouping the core flags gives a common
stream width on both inputs of the one-clock register.
-/
namespace Casper.FftFamily

def overflowBits (width left right : Nat) : Nat :=
  (List.range width).foldl (fun accumulated bit => accumulated +
    if left / 2 ^ bit % 2 = 1 ∨ right / 2 ^ bit % 2 = 1 then 2 ^ bit else 0) 0

def specifiedOverflowJoin (left right : Option PackedWord) : Option PackedWord :=
  match left, right with
  | some l, some r => if l.width = r.width then
      some ⟨l.width, overflowBits l.width l.bits r.bits⟩ else none
  | _, _ => none

theorem joined_overflow_equal_width (width left right : Nat) :
    joinedOverflow (some ⟨width, left⟩) (some ⟨width, right⟩) =
      some ⟨width, overflowBits width left right⟩ := by
  simp only [joinedOverflow, Option.bind_some, HW.Prim.evalComb]
  simp [HW.TV.ty, HW.TV.bits, overflowBits, Bool.or_eq_true, decide_eq_true_eq]

theorem joined_overflow_contract (left right : Option PackedWord) :
    joinedOverflow left right = specifiedOverflowJoin left right := by
  cases left with
  | none => rfl
  | some l =>
      cases right with
      | none => rfl
      | some r =>
          by_cases same : l.width = r.width
          · cases l with
            | mk lw lb =>
                cases r with
                | mk rw rb =>
                    simp only at same
                    subst rw
                    simpa only [specifiedOverflowJoin, ↓reduceIte] using
                      joined_overflow_equal_width lw lb rb
          · simp only [specifiedOverflowJoin, same, ↓reduceIte]
            simp [joinedOverflow, HW.Prim.evalComb, HW.TV.ty, HW.TV.bits, same, Ne.symm same]

theorem overflow_missing_input (left right : Option PackedWord) :
    joinedOverflow none right = none ∧ joinedOverflow left none = none := by
  cases left <;> cases right <;> exact ⟨rfl, rfl⟩

theorem overflow_initial_typed (network : Network) (env : Environment network)
    (same : OverflowTypesAgree network) :
    overflowInitial network env =
      some ⟨overflowWidth network, env.overflowInitialBits % 2 ^ overflowWidth network⟩ := by
  simp [overflowInitial, same]

theorem pack_flags_bit (flag : Nat → Bool) (n i : Nat) (hi : i < n) :
    packFlags flag n / 2 ^ i % 2 = 1 ↔ flag i = true := by
  induction n generalizing i flag with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [packFlags, pow_zero, Nat.div_one]
      cases flag 0 <;> simp
    | succ i =>
      simp only [packFlags, pow_succ', ← Nat.div_div_eq_div_mul]
      have half : ((if flag 0 then 1 else 0) + 2 * packFlags (fun k => flag (k+1)) n) / 2 =
          packFlags (fun k => flag (k+1)) n := by split <;> omega
      rw [half]
      exact ih (fun k => flag (k+1)) i (by omega)

theorem stream_flag_membership (p : Parameters) (raw : PackedWord)
    (index : Nat) (bound : index < streams p) :
    ∃ result, streamOverflow p (some raw) = some result ∧
      (result.bits / 2 ^ index % 2 = 1 ↔
        ∃ k < halfLanes p, raw.bits / 2 ^ (index * halfLanes p + k) % 2 = 1) := by
  unfold streamOverflow
  split
  · rename_i single
    refine ⟨raw, rfl, ?_⟩
    simp [single, Nat.lt_one_iff]
  · refine ⟨_, rfl, ?_⟩
    simp [pack_flags_bit _ _ _ bound, groupSet]

theorem overflow_width_compatible (network : Network) : OverflowTypesAgree network := by
  unfold OverflowTypesAgree overflowWidth
  rw [network.directSource]
  rfl

theorem stream_overflow_width (network : Network) (env : Environment network)
    (input : Nat → Input) (time : Nat) (raw : PackedWord)
    (present : ((coreTrace network env input).values time).overflow = some raw) :
    raw.width = streams network.source * halfLanes network.source ∧
    ∃ reduced, streamOverflow network.source (some raw) = some reduced ∧
      reduced.width = FftDirectFamily.streamCount network.direct.source := by
  have width := Blocks.BiplexCoreFamily.public_overflow_lane_count network.core env.core
    (coreInput network.source input) time raw present
  rw [core_bus_lanes] at width
  refine ⟨width, ?_⟩
  rw [network.directSource]
  unfold streamOverflow
  split
  · refine ⟨raw, rfl, ?_⟩
    rename_i one
    change raw.width = streams network.source
    simpa only [busLanes, one, Nat.mul_one] using width
  · exact ⟨_, rfl, rfl⟩

theorem grouped_overflow_example :
    let p := { initializerDefaults with nStreams := 2, nInputs := 2 }
    streamOverflow p (some ⟨4, 8⟩) = some ⟨2, 2⟩ ∧
    streamOverflow p (some ⟨4, 3⟩) = some ⟨2, 1⟩ ∧
    streamOverflow p (some ⟨4, 5⟩) = some ⟨2, 3⟩ ∧
    streamOverflow p none = none := by decide

theorem overflow_bits_distinguish_or :
    joinedOverflow (some ⟨3, 1⟩) (some ⟨3, 2⟩) = some ⟨3, 3⟩ := by
  rw [joined_overflow_equal_width]
  decide

end Casper.FftFamily
