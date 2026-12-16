/- Public client: all theorem applications use the combined submitted-family API. -/
import CasperLean.Candidates

open Casper.HW
open Casper.Blocks.TwiddleCoeffZero

-- Fractional scalar inputs and cancelling component latencies are represented too.
example (p : NumericConfig) (ins : Streams) (T : Nat) :
    executeNumeric p ins T = numericContract p ins T :=
  numeric_complete_contract p ins T

example (p : Config) (ins : Streams) (T : Nat) :
    executeNumeric (NumericConfig.ofConfig p) ins T = execute p ins T :=
  numeric_integer_execution p ins T

example (s : Nat) :
    ∃ ins outs : Streams, executeNumeric fractionalConfig ins (s + 2) = .ok outs ∧
      sample outs 0 (s + 2) = some one := fractional_productive_witness s

-- Every signed configuration and arbitrary optional history has an exact result.
example (p : Config) (ins : Streams) (T : Nat) :
    execute p ins T = contract p ins T :=
  complete_contract p ins T

-- The stored library mask is successfully empty, even before inspecting latency.
example (ins : Streams) (T : Nat) : execute maskDefaults ins T = .ok #[] :=
  mask_default_empty ins T

-- A negative n_inputs is nonempty; signed components may produce zero delay.
example :
    generate { nInputs := -1, addLatency := -1, multLatency := 0,
               convLatency := 0, bramLatency := -7, async := "on" } =
      .ok (drawing 0 true) := signed_zero_latency

-- Delivery assumes input presence at source and delivery clocks, never an output.
example (L T k s : Nat) (async : Bool) (ins : Streams) (v now : TV)
    (hk : k < portCount async) (hT : s + L ≤ T)
    (hs : sample ins k s = some v) (hn : sample ins k (s + L) = some now) :
    sample ((drawing L async).run ins T) k (s + L) = some v :=
  delivery L async ins T k s v now hk hT hs hn

-- Source identity is recovered by the actual runner on a same-presence token history.
-- Startup and absent samples require no extra fill or service assumptions.
example (L T k t : Nat) (async : Bool) (ins : Streams)
    (hk : k < portCount async) (ht : t ≤ T) :
    (sample ((drawing L async).run (eventInputs ins) T) k t).bind decodeEvent =
      origin L ins k t :=
  run_event_origin L async ins T k t hk ht

-- Equal ordinary payloads remain distinguishable through executable shadow outputs.
example (L : Nat) :
    let ins := physicalInputs false (L+1) (fun _ _ => one)
    sample ((drawing L false).run ins (L+1)) 0 L = some one ∧
    sample ((drawing L false).run ins (L+1)) 0 (L+1) = some one ∧
    (sample ((drawing L false).run (eventInputs ins) (L+1)) 0 L).bind decodeEvent ≠
      (sample ((drawing L false).run (eventInputs ins) (L+1)) 0 (L+1)).bind decodeEvent := by
  have h := equal_payload_shadow_events L
  exact ⟨h.1,h.2.1,h.2.2.2.2⟩

-- Low validity never stalls either data path, for every latency including zero.
example (L : Nat) :
    let ins := physicalInputs true L (fun k _ => if k = 3 then zero else one)
    sample ((drawing L true).run ins L) 0 L = some one ∧
    sample ((drawing L true).run ins L) 3 L = some zero :=
  low_valid_does_not_stall L

-- Exercise the bridge to the historical generator's actual public runner.
example (p : Casper.Blocks.TwiddleP) (fuel T : Nat) (ins : Streams) :
    execute (legacyConfig p) ins T =
      .ok (Casper.HW.Netlist.sem fuel (Casper.Blocks.twiddleCoeff0 p) ins T) :=
  legacy_execution p fuel T ins

#check complete_contract
#check numeric_generation_partition
#check numeric_admissible_iff
#check scheduler_state
#check run_all_slots
#check decoding_preserved
#check prefix_consistency
#check run_origin
#check run_event_origin
#check eventToken_injective
#check eventToken_word_bound
#check equal_payload_shadow_events
#check event_delivery
#check productive_witness
#check latency_distinguishing_witness
#check historical_negative_parser_boundary

-- The resolved singleton register and both optional pipelines reach every port.
example (p : Singleton) (h : p.route = .coeffZero) :
    generateNumeric p.child =
      if p.generalCycles < 0 then .error negativeLatencyError
      else if p.generalCycles.den ≠ 1 then .error nonintegerLatencyError
      else .ok (drawing p.generalCycles.num.toNat (p.async.matches "on")) :=
  singleton_partition p h

example (p : Singleton) (h : p.route = .coeffZero) (L : Nat)
    (hl : p.generalCycles = L) (ins : Streams) (T : Nat) :
    executeNumeric p.child ins T = .ok (spec L (p.async.matches "on") ins T) :=
  (singleton_contract p h L hl ins T).2.2

example (m : Mask) (ins : Streams) (T : Nat) :
    executeTyped m ins T = typedContract m ins T :=
  typed_complete_contract m ins T

example (hash : HashKey) (a b : Mask) :
    (publish false hash a.key).hit hash b.key = true ↔ a = b := by
  simp [cache_roundtrip]

example (p : NumericConfig) (h : p.admissible) : (p.delay : ℚ) = p.latency :=
  (numeric_delay_exact p h).1

-- Losing the low bit before cancellation would generate a zero-cycle path.
example : generateTyped
    { nInputs := ⟨.double,1⟩, mult := ⟨.double,2^52⟩,
      add := ⟨.double,-(2^52)⟩, conv := ⟨.double,0⟩ } = .ok (drawing 1 false) :=
  binary64_precision.2.1

example : generateTyped
    { nInputs := ⟨.double,1⟩, mult := ⟨.single,2^23⟩,
      add := ⟨.single,-(2^23)⟩, conv := ⟨.single,0⟩ } = .ok (drawing 1 false) :=
  binary32_precision.2.1

example (x y : ℚ) : scalarPlus ⟨.double,x⟩ ⟨.single,y⟩ =
    ((binaryRound 52 1023 (x+y)).bind (binaryRound 23 127)).map (Scalar.mk .single) :=
  (floating_plus x y).2.2.1

example : round64 (1 / 2^1074) = some (1 / 2^1074) ∧ round64 (2^1024) = none :=
  ⟨binary64_range.2.1, binary64_range.2.2.2.2⟩

example : round32 (1 / 2^149) = some (1 / 2^149) ∧ round32 (2^128) = none :=
  ⟨binary32_range.2.1, binary32_range.2.2.2.2⟩

example (s : Bool) (x y : ℚ) : scalarPlus ⟨.integer s .b64,x⟩ ⟨.double,y⟩ =
    (binaryRound 63 16383 (x+y)).map (fun q => ⟨.integer s .b64, saturate s .b64 q⟩) :=
  (mixed_integer_plus s .b64 x y).1

example (x y : ℚ) : scalarPlus ⟨.double,y⟩ ⟨.integer true .b32,x⟩ =
    (binaryRound 52 1023 (x+y)).map (fun q => ⟨.integer true .b32, saturate true .b32 q⟩) :=
  (mixed_integer_plus true .b32 x y).2.1

example : scalarPlus ⟨.integer false .b64,2^63⟩ ⟨.double,1⟩ =
    some ⟨.integer false .b64,2^63 + 1⟩ :=
  mixed_integer_boundaries.1

-- Reading an absent n_inputs uses the initializer's one, even for a key
-- holding the stored library mask with its explicit zero.
example (m : Mask) (args : Args) (h : args.lookup "n_inputs" = none) :
    (match m.key.lookup "defaults" with
     | some (.defaults values _) =>
         getVar "n_inputs" args (values.map fun p => (p.1, .scalar p.2))
     | _ => none) = some (.scalar ⟨.double,1⟩) :=
  (initializer_fallback m args h).2.1
