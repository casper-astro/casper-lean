import CasperLean.Candidates

namespace Casper.CoeffGenFamily.Client

example (c : Config) (data : ResolvedData) (miscWidth : Nat) (input : Nat → Input) :
    FamilyContract c data miscWidth input (execute c data miscWidth input) :=
  family_contract c data miscWidth input

example (bits : Nat) (async : Bool) (input : Nat → Input) (time : Nat) :
    counter bits async input time = (events async input time).length % modulus bits :=
  counter_event_identity bits async input time

example (c : LookupConfig) (data : ResolvedData) (miscWidth : Nat)
    (input : Nat → Input) (time : Nat) :
    ∃ word, (lookupOutput c data miscWidth input
      (time + lookupLatency c)).coefficient = some word ∧
      word.realOrigin = some time ∧ word.imaginaryOrigin = some time :=
  lookup_productive c data miscWidth input time

example : sourceInOrder [0, 1, 2, 7] = false ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [0, 1, 2, 7] }) =
      some .unsupportedCoefficientOrder :=
  full_difference_check_rejects_final_mismatch

example : periodCounterImplementationProperty = "implementation" :=
  period_counter_implementation_spelling

example (c : StaticConfig) (sample : Rat) (hf : c.format = .fixed) :
    staticScaled c sample = sample * powTwo ((c.width : Int) - 1) ∧
    staticPositiveRail c.width = 1 - 1 / ((2 ^ (c.width - 1) : Nat) : Rat) ∧
    |staticRequestedValue c sample - sample| ≤ powTwo (-(c.width : Int)) :=
  let h := static_rounding_contract c sample hf
  ⟨h.2.2.1, h.2.2.2.2.1, (static_half_lsb_accuracy c sample hf).1⟩

example : staticNumericProbe 4 (9 / 64) = some ([7 / 8, 9 / 8, 1 / 8, 7 / 8, 1 / 8], 1) ∧
    staticNumericProbe 18 (5 / 1048576) =
      some ([131071 / 131072, 5 / 8, 1 / 131072, 131071 / 131072, 1 / 131072], 1) :=
  let h := static_rail_and_grid_numeric_witnesses
  ⟨h.2.2.1, h.2.2.2.2.2.2.1⟩

example : staticNumericProbe 4 (3 / 8) = some ([7 / 8, 3, 3 / 8, 7 / 8, 3 / 8], 3) := by
  decide +kernel

example (c : Config) :
    (∀ w ∈ generatedWires c,
      wireBlock w.1 ∈ generatedNodeNames c ∧ wireBlock w.2 ∈ generatedNodeNames c) ∧
    ("w", "built-in/outport") ∈ generatedNodes c :=
  let h := generated_graph_complete c
  ⟨h.1, h.2.1⟩

example (sc : StaticConfig) :
    ("rst/1", "Terminator/1") ∈ generatedWires (.constant sc) ∧
    ("ri_to_c/1", "w/1") ∈ generatedWires (.constant sc) :=
  let h := generatedGraph_constant_complete sc
  ⟨h.2.1, h.2.2.1⟩

example (oc : OscConfig) :
    ("rst/1", "feedback_osc/1") ∈ generatedWires (.oscillator oc) ∧
    ("ri_to_c/1", "w/1") ∈ generatedWires (.oscillator oc) :=
  let h := generatedGraph_oscillator_complete oc
  ⟨h.2.2.2.1, h.2.2.2.2.2.2.1⟩

end Casper.CoeffGenFamily.Client
