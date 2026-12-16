/- Executed boundary examples of the original fixed `convert` drawing. -/
import CasperLean.Blocks.ConvertRunProofs
import CasperLean.Blocks.ConvertRunValues

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The existing generated-model witness as a one-cycle physical runner input. -/
def cvInvalidSliceStreams : Array (Array (Option TV)) :=
  #[#[cvInvalidSliceInput 1 0]]

/-- The existing generated-model witness as a one-cycle physical runner input. -/
def cvConstantClippingStreams : Array (Array (Option TV)) :=
  #[#[cvConstantClippingInput 1 0]]

/-- The generated circuit succeeds, but its invalid source slice rejects this
present input at cycle zero in the actual compiled runner. -/
theorem convert_invalid_slice_sem (fuel : ℕ) :
    convertNl cvInvalidSliceWitness = .ok (convertDrawing cvInvalidSliceWitness) ∧
    ((Netlist.sem fuel (convertNl cvInvalidSliceWitness) cvInvalidSliceStreams 0)[0]?.bind
      (·[0]?)).getD none = none := by
  constructor
  · exact convert_eq cvInvalidSliceWitness (by decide)
  · rw [convert_sem_sample cvInvalidSliceWitness (by decide)]
    decide +kernel

/-- The actual generated netlist's physical output rejects the same present
one-cycle input. This is the invalid-slice model example. -/
theorem convert_invalid_slice_out (fuel : ℕ) :
    ∃ nl, convertNl cvInvalidSliceWitness = .ok nl ∧
      nl.out cvInvalidSliceInput fuel 1 0 = none := by
  refine ⟨convertDrawing cvInvalidSliceWitness,
    convert_eq cvInvalidSliceWitness (by decide), ?_⟩
  simp only [Netlist.out]
  rw [convertDrawing_run]
  decide +kernel

private theorem cvRunInput_missing (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) (hx : (ins[0]?.bind (·[t]?)).getD none = none) :
    (cvRunInput ins T)[t]?.getD none = none := by
  simpa [cvRunInput,cvRunPort,runBlockStreams,show t < T+1 by omega] using hx

private theorem cvRunReint_missing (p : ConvertP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T)
    (hx : (cvRunInput ins T)[t]?.getD none = none) :
    (cvRunReint p ins T)[t]?.getD none = none := by
  simp [cvRunReint,cvRunPort_sample,runBlockStreams,Prim.stateful,Prim.latency,
    show t < T+1 by omega,hx]

private theorem cvRunConcat_missing (p : ConvertP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T)
    (hx : (cvRunReint p ins T)[t]?.getD none = none) :
    (cvRunConcat p ins T)[t]?.getD none = none := by
  simp [cvRunConcat,cvRunPort_sample,runBlockStreams,Prim.stateful,Prim.latency,
    show t < T+1 by omega,hx]

private theorem cvRunForce1_missing (p : ConvertP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T)
    (hx : (cvRunConcat p ins T)[t]?.getD none = none) :
    (cvRunForce1 p ins T)[t]?.getD none = none := by
  simp [cvRunForce1,cvRunPort_sample,runBlockStreams,Prim.stateful,Prim.latency,
    show t < T+1 by omega,hx]

private theorem cvRunAdder_missing (p : ConvertP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T)
    (hx : (cvRunForce1 p ins T)[t]?.getD none = none) :
    (cvRunAdder p ins T)[t]?.getD none = none := by
  simp [cvRunAdder,cvRunPort_sample,runBlockStreams,Prim.stateful,Prim.latency,
    show t < T+1 by omega,hx]

/-- The actual registered adder still requires its current input to be
present. Earlier cycles may contain arbitrary values and changing types. -/
theorem convert_sem_missing_current (p : ConvertP) (h : p.binPtOut ≤ p.binPtIn)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T)
    (hx : (ins[0]?.bind (·[t]?)).getD none = none) :
    ((Netlist.sem fuel (convertNl p) ins T)[0]?.bind (·[t]?)).getD none = none := by
  rw [convert_sem_sample p h]
  exact cvRunAdder_missing p ins T t ht
    (cvRunForce1_missing p ins T t ht
      (cvRunConcat_missing p ins T t ht
        (cvRunReint_missing p ins T t ht (cvRunInput_missing ins T t ht hx))))

/-- The generated model's physical outport has the same current-input gate,
for any preceding optional stream and any registered adder latency. -/
theorem convert_out_missing_current (p : ConvertP) (h : p.binPtOut ≤ p.binPtIn)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (hx : inp 1 t = none) :
    ∃ nl, convertNl p = .ok nl ∧ nl.out inp fuel 1 t = none := by
  refine ⟨convertDrawing p, convert_eq p h, ?_⟩
  simp only [Netlist.out]
  rw [convertDrawing_run]
  apply cvRunAdder_missing p _ t t (by omega)
  apply cvRunForce1_missing p _ t t (by omega)
  apply cvRunConcat_missing p _ t t (by omega)
  apply cvRunReint_missing p _ t t (by omega)
  apply cvRunInput_missing _ t t (by omega)
  simp [convertDrawing, hx]

/-- The clipped `almost_half` source constant yields zero in the actual
runner, while the mathematical Round Down result for this same input is one. -/
theorem convert_constant_clipping_sem (fuel : ℕ) :
    convertNl cvConstantClippingWitness = .ok (convertDrawing cvConstantClippingWitness) ∧
    ((Netlist.sem fuel (convertNl cvConstantClippingWitness)
      cvConstantClippingStreams 0)[0]?.bind (·[0]?)).getD none =
      some ⟨{w:=4,arith:=.signed,bp:= -2},0⟩ ∧
    Fixed.round .roundDown (ofBits true 4 3) 2 = 1 := by
  refine ⟨convert_eq cvConstantClippingWitness (by decide), ?_, by decide⟩
  rw [convert_sem_sample cvConstantClippingWitness (by decide)]
  decide +kernel

/-- The physical outport of the generated circuit exhibits the same clipped
constant discrepancy at cycle zero. -/
theorem convert_constant_clipping_out (fuel : ℕ) :
    ∃ nl, convertNl cvConstantClippingWitness = .ok nl ∧
      nl.out cvConstantClippingInput fuel 1 0 =
        some ⟨{w:=4,arith:=.signed,bp:= -2},0⟩ ∧
      Fixed.round .roundDown (ofBits true 4 3) 2 = 1 := by
  refine ⟨convertDrawing cvConstantClippingWitness,
    convert_eq cvConstantClippingWitness (by decide), ?_, by decide⟩
  simp only [Netlist.out]
  rw [convertDrawing_run]
  decide +kernel

end Casper.Convert
