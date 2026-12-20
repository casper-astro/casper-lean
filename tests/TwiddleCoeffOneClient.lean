import CasperLean.Candidates

namespace Casper.Blocks.TwiddleCoeffOne.Client

open Source

example (x : Caller) (h : x.floating = false) :
    ((dispatch x).2.bind parse).map latency = some (generalSingleton x) :=
  (fixed_singleton_alignment x h).1

example (x : Caller) (h : x.floating = true) :
    dispatch x = ("twiddle_general", none) :=
  (floating_singleton_path x h false 0 (true, 9)).1

example : resolvedChildValue "floating_point" = some "off" ∧
    resolvedChildValue "csp_latency" = some "latency_s" :=
  ⟨fixed_negation_overrides.2.1, declared_child_bindings.2.2.2⟩

example (p : Config) (h : Drawable p) :
    generate p = .ok ⟨generatedNodes p, intendedWires p⟩ :=
  redraw_success p h

example (p : Config) (h : Drawable p) (hd : 0 ≤ latency p)
    (x : Nat → Sample) (t i : Nat) (hi : i < p.nInputs.toNat) :
    executeFixed p x (t + (latency p).toNat) i =
      .ok (some ⟨(x t).a, (x t).b (2*i+1),
        min (-((x t).b (2*i))) (2 ^ (p.inputBitWidth.toNat-1) - 1),
        (x t).sync, if p.async = "on" then some (x t).en else none⟩) :=
  productive_lane p h hd x t i hi

example : executeFixed { nInputs := 1, inputBitWidth := 8, binPtIn := 7, async := "on" }
    (fun _ => ⟨9, fun j => if j = 0 then -128 else 42, true, false⟩) 6 0 =
    .ok (some ⟨9, 42, 127, true, some false⟩) := by rfl

example (hash : Key → Nat) :
    matchState hash (parentKey [("n_inputs", .num 1 "double")])
      (save hash false (parentKey [("n_inputs", .num 1 "uint8")])) = false :=
  stale_collision_misses hash _ _ (by decide)

/-- A snapshot from the generated callback for one 18-bit input. -/
example (hash : Key → Nat) :
    let p : Config := { nInputs := 1 }
    let xs : Args :=
      [("n_bits_in", .vector "double" (1,1) [18]), ("bin_pt_in", .num 17 "double"),
       ("floating_point", .num 0 "logical"), ("float_type", .num 1 "double"),
       ("exp_width", .num 8 "double"), ("frac_width", .num 24 "double"),
       ("n_vectors", .num 1 "double"), ("cmplx", .str "off"), ("overflow", .num 1 "double"),
       ("csp_latency", .num 6 "double"), ("misc", .str "off")]
    childHit hash p .reuse (save hash false { childKey p with rest := xs }) = true := by
  intro p xs
  exact (callback_snapshot_reuse hash p xs).2 rfl

/-- The same values saved in mask declaration order miss even at equal hashes. -/
example :
    let p : Config := { nInputs := 1 }
    let xs : Args :=
      [("n_bits_in", .vector "double" (1,1) [18]), ("bin_pt_in", .num 17 "double"),
       ("cmplx", .str "off"), ("misc", .str "off"), ("floating_point", .num 0 "logical"),
       ("float_type", .num 1 "double"), ("exp_width", .num 8 "double"),
       ("frac_width", .num 24 "double"), ("n_vectors", .num 1 "double"),
       ("overflow", .num 1 "double"), ("csp_latency", .num 6 "double")]
    childHit (fun _ => 0) p .reuse
      (save (fun _ => 0) false { childKey p with rest := xs }) = false := by decide

example (p : Config) (h : p.nInputs < 0) : generate p = .error "negative count" :=
  negative_count_is_not_clipped p h

/-- Certified behavioral contract for the working `twiddle_coeff_1` circuit. -/
example (p : TwiddleP) (ins : Streams) (T : Nat) :
    execute p ins T = contract p ins T := complete_contract p ins T

example (p : TwiddleP) (ins : Streams) (T : Nat) :
    OutcomeContract p ins T (execute p ins T) := relational_complete_contract p ins T

example (p : TwiddleP) (hw : 0 < p.inputBitWidth)
    (b : Nat → Nat) (t q : Nat) (hq : q < p.nInputs) (ht : p.latencyS ≤ t) :
    let w := p.inputBitWidth
    let ws := List.replicate (2 * p.nInputs) w
    Casper.Fixed.ofBits true w (Casper.field ws (bwoData p b t).bits (2 * q)) =
      Casper.Fixed.ofBits true w (Casper.field ws (b (t - p.latencyS)) (2 * q + 1)) ∧
    Casper.Fixed.ofBits true w (Casper.field ws (bwoData p b t).bits (2 * q + 1)) =
      Casper.Fixed.fit .saturate true w
        (-Casper.Fixed.ofBits true w (Casper.field ws (b (t - p.latencyS)) (2 * q))) :=
  quarter_turn_lane_decoded p hw b t q hq ht

#print axioms Casper.Blocks.TwiddleCoeffOne.quarter_turn_butterfly_contract

end Casper.Blocks.TwiddleCoeffOne.Client
