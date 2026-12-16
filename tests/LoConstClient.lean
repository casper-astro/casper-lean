import CasperLean.Candidates

/- Public client of the pending lo_const API.
   This package was compiled and sealed by the author; independent verification
   is pending. These applications use only the combined public API. -/
namespace Casper.LoConst.Client
open Casper.HW Casper.LoConst

#check Request
#check ConstantData
#check Resolved
#check AsRequested

section Parametric
variable (p : Request) (r : Resolved) (c : ConstantData)
variable (ins other : Array (Array (Option TV)))
variable (T U port t n i : Nat) (b : Prim)

-- Total coverage and actual optimized interpreter, with all data unconstrained.
#check configuration_coverage p r
#check full_contract p r ins T
#check circuit_run r ins T
#check source_structure r
#check circuit_topological r
#check primitive_parameters true c
#check constant_run false c ins T
#check fun (h : (i, b) ∈ (full p r).blocks) => full_interface p r i b h

-- Shape, exact port/time observations and arbitrary external histories.
#check output_shape p r ins T
#check output_presence p r ins T port t
#check input_independence p r ins other T
#check fun (ht : t ≤ T) (hu : t ≤ U) =>
  prefix_consistency p r ins other T U port t ht hu

-- Each numerical premise is supplied explicitly rather than hidden in a record.
#check constant_bits_lt c
#check fun (hw : 0 < c.ty.w) => constant_decoded c hw
#check fun (hw : c.ty.w = 0) => constant_zero_width c hw
#check fun (hl : lower c ≤ c.raw) (hu : c.raw ≤ upper c) => in_range_exact c hl hu
#check fun (h : AsRequested p r) => requested_format p r h
#check fun (hn : p.nBits < 0) => negative_width_forwarded p r hn

-- Arbitrary positive widths, horizons and observation clocks.
#check useful_codes n
#check fun (ht : t ≤ T) => productive_witness n T t ht ins
#check positive_endpoint_saturates n
#check phase_resolution_boundary p.nBits p.phase "another raw expression" r ins T
end Parametric

-- Source-default clearing is distinct from useful production and negative width.
#check mask_and_initializer_defaults
#check zero_priority "pi/2" (useful 7) #[] 0
#check negative_width_forwarded (⟨-3, "pi/2"⟩ : Request) (useful 7) (by decide)

-- One-bit and longer-running Q1.7 witnesses, with real hypothesis arguments.
#check productive_witness 0 0 0 (by decide) #[]
#check productive_witness 7 1000000 999999 (by decide) #[]
#check requested_format (⟨8, "pi/2"⟩ : Request) (useful 7) (by unfold AsRequested; decide)
#check constant_decoded (useful 7).sin (by decide)
#check in_range_exact (useful 7).sin (by decide) (by decide)
#check positive_endpoint_saturates 7

-- Finite observation boundaries are specified, not assumed away.
#check output_presence (⟨8, "pi/2"⟩ : Request) (useful 7) #[] 0 2 0
#check output_presence (⟨8, "pi/2"⟩ : Request) (useful 7) #[] 0 0 1
#check constant_zero_width
  (⟨{w := 0, arith := .signed}, -1⟩ : ConstantData) (by decide)
#check zero_width_decode_obstruction
#check boolean_resolution_witness
#check port_order_witness #[]

section IdealPhase
variable (a b : Real) (phase : Complex)
#check idealPhase_cartesian a b
#check idealSin_complex phase
#check idealCos_complex phase
#check idealPhase_energy phase
#check idealPhase_real_energy a
#check idealPhase_real_bounds a
#check idealPhase_periodic phase
end IdealPhase

section Reference
variable (n T t : Nat) (θ x : Real) (phase : String) (ins : Array (Array (Option TV)))
-- Clean reference resolution: Outport 1 (sin) / Outport 2 (cos) decode to the
-- rounded, clamped Q1.n codes of -sin θ·2^n and cos θ·2^n.
#check fun (ht : t ≤ T) => reference_contract n θ phase ins T t ht
#check fun (hl : -(2 : Int) ^ n ≤ referenceRaw n x)
    (hu : referenceRaw n x ≤ (2 : Int) ^ n - 1) => reference_error n x hl hu
#check reference_contract 12 ((8 * Real.pi + 1) / 16) "(8*pi+1)/16" #[] 0 0 (le_refl 0)
end Reference

-- Ideal phase results never assert the vendor conversion of the raw text.
#check idealPhase_zero
#check documented_outputs Real.pi distinguishing
#check documented_quarter_codes 0 0 #[]
#check documented_quarter_codes 12 100 #[]
#check idealPhase_negative_quarter_turn

section EditorContracts
variable (e : Editor) (w p : EditField) (r : Resolved) (h : Nat)
#check exact_graph maskDefault r
#check exact_children r
#check construction_order e r []
#check reuse_contract e.force
#check callback_order e w p h r
#check redraw_full e maskDefault .int16 p.value h r
#check callback_lookup w.value p.value
#check recursive_defaults (callbackArgs w.value p.value)
#check saved_hit w.value p.value h
#check save_contract h w.value p.value
#check old_cache_miss e.data h (callbackArgs w.value p.value)
#check utf16_comparison
#check utf16_low_surrogates
#check imaginary_change_miss h
#check nonempty_evaluated_edit (scalar .double 8) "width" (scalar .double 8) rfl
#check array_comparison
#check empty_shapes
#check numeric_singletons .logical
#check nested_class_change

example : sameState (saveState false 33 (scalar .single 8) missing) 33
    (callbackArgs (scalar .uint8 8) missing) = false := by decide

example : getVar "x" (cellRow [charRow "defaults", cellRow [charRow "defaults",
    cellRow [charRow "x", scalar .uint64 7]]]) = some (scalar .uint64 7) := rfl
end EditorContracts

end Casper.LoConst.Client
