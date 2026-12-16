import CasperLean.Candidates

/- Public client for the submitted power_dsp48e API. Explicit expected types
exercise the integer adapter, registered runner, event identity, progress and
exact numerical boundary through the combined public import. This file
introduces no theorem declarations; its execution status is recorded separately. -/

namespace Casper.PowerDsp48eClient

open Casper.PowerDsp48e

section Configuration
variable (w n : Int) (c : Config)

#check (configuration_coverage w n :
  (w ≤ 0 ∧ checked w n = .error .nonPositiveWidth) ∨
  (0 < w ∧ 18 < w ∧ checked w n = .error .exceedsDspWidth) ∨
  (0 < w ∧ w ≤ 18 ∧ n < w ∧ checked w n = .error .inputSliceTooNarrow) ∨
  (0 < w ∧ w ≤ 18 ∧ w ≤ n ∧ checked w n = .ok ⟨w.toNat, n.toNat⟩))

#check (checked_valid w n c :
  checked w n = .ok c ↔
    0 < w ∧ w ≤ 18 ∧ w ≤ n ∧ c = ⟨w.toNat, n.toNat⟩)

#check (integer_construction w :
  generate (.numeric w) =
    if w ≤ 0 then .error .nonPositiveWidth
    else if 18 < w then .error .exceedsDspWidth
    else .ok (requiredDrawing w.toNat))

variable (hw : 18 < w)
#check (too_wide_rejected w n hw :
  validateEdit (.numeric w) = .error .exceedsDspWidth ∧
  checked w n = .error .exceedsDspWidth)
end Configuration

section RegisteredCircuit
variable (c : Config) (hc : Supported c) (input : Nat → Option Input)
  (t horizon : Nat) (x : Input) (hx : input t = some x)

#check (state_initial c input : state c input 0 = initial)

#check (state_step c input t :
  state c input (t+1) = step c t (input t) (state c input t))

#check (state_pipeline c input t :
  state c input t = pipelineState c input t)

#check (sample_correct c hc input t :
  sample c input t = specification c input t)

#check (run_correct c hc input horizon :
  run c input horizon = (List.range horizon).map (specification c input))

#check (run_shape c input horizon :
  (run c input horizon).length = horizon)

#check (delivery c hc input t :
  sample c input (t+4) = (input t).map (specifiedOutput c t))

#check (presence_iff c hc input t :
  (∃ y, sample c input t = some y) ↔
    4 ≤ t ∧ ∃ z, input (t-4) = some z)

#check (no_loss_duplication c hc input t x hx :
  sample c input (t+4) = some (specifiedOutput c t x) ∧
    ∀ u y, sample c input u = some y → y.realOrigin = t → u = t+4)

#check (progress c hc input t x hx :
  ∃ y, sample c input (t+4) = some y ∧ y.realOrigin = t ∧ y.imagOrigin = t)

#check (supported_numeric c hc input t x hx :
  (sample c input (t+4)).map Output.bits =
    some (specificationValue c.width (realLane c.inputWidth c.width x.raw)
      (imagLane c.width x.raw)))

#check (productive_witness c hc :
  ∀ u, (sample c (fun _ => some (allOnesInput c)) (u+4)).map Output.bits = some 2)

#check (exact_squares c hc input t x hx :
  (sample c input (t+4)).map Output.bits =
    some ((realLane c.inputWidth c.width x.raw)^2 + (imagLane c.width x.raw)^2))

#check (decoded_delivery c hc input t x hx :
  (sample c input (t+4)).map (fun y => decodedValue c.width y.bits) =
    some (((realLane c.inputWidth c.width x.raw : Rat) /
      (modulus (c.width-1) : Rat))^2 +
      ((imagLane c.width x.raw : Rat) / (modulus (c.width-1) : Rat))^2))

variable (y : Output) (hy : sample c input t = some y)

#check (origin_exact c hc input t y hy :
  4 ≤ t ∧ y.realOrigin = t-4 ∧ y.imagOrigin = t-4 ∧
    ∃ z, input (t-4) = some z ∧ y = specifiedOutput c (t-4) z)

#check (output_metadata c hc input t y hy :
  y.width = 2*c.width ∧ y.binaryPoint = 2*(c.width-1) ∧
    y.signedMetadata = false ∧ 0 ≤ y.bits ∧ y.bits < modulus (2*c.width))
end RegisteredCircuit

section Arithmetic
variable (w n raw : Nat) (hw : 0 < w) (hw24 : w ≤ 24)

#check (lanes_composed_value hw hw24 n raw :
  implementationValue w (realLane n w raw) (imagLane w raw) =
    specificationValue w (realLane n w raw) (imagLane w raw))

variable (r i : Int) (hr : LaneRange w r) (hi : LaneRange w i)

#check (composed_value hw hw24 r i hr hi :
  implementationValue w r i = specificationValue w r i)

#check (square_headroom hw r i hr hi :
  0 ≤ r*r+i*i ∧ r*r+i*i ≤ 2*modulus (w-1)*modulus (w-1) ∧
    r*r+i*i < modulus (2*w))

variable (hw18 : w ≤ 18)

#check (implementation_square hw hw18 r i hr hi :
  implementationValue w r i = r*r+i*i)

#check (decoded_square_headroom hw hw18 r i hr hi :
  0 ≤ decodedValue w (specificationValue w r i) ∧
    decodedValue w (specificationValue w r i) ≤ 2)
end Arithmetic

section GeneratedCircuit
variable (e : WidthEdit) (d : Drawing) (w n : Nat)

#check (edit_valid e w :
  validateEdit e = .ok w ↔ 0 < w ∧ w ≤ 18 ∧
    (e = .numeric w ∨ (e = .logical true ∧ w = 1)))

#check (generate_valid e d :
  generate e = .ok d ↔ 0 < d.width ∧ d.width ≤ 18 ∧
    (e = .numeric d.width ∨ (e = .logical true ∧ d.width = 1)) ∧
    d = requiredDrawing d.width)

#check (saved_graph_exact w :
  (settings w).length = 23 ∧ savedNodes w = requiredNodes w ∧ sourceWires = requiredWires)

#check (generated_graph_exact w :
  (generatedNodes w).length = 22 ∧ generatedWires.length = 24 ∧
  (⟨w, generatedNodes w, generatedWires⟩ : Drawing) = requiredDrawing w)

variable (hg : generate e = .ok d) (hn : d.width ≤ n) (input : Nat → Option Input) (t : Nat)

#check (generated_power e d hg n hn input t :
  let k := d.width
  d = requiredDrawing k ∧
  sample ⟨k,n⟩ input (t+4) = (input t).map (fun x =>
    ⟨(signed k (x.raw / 2^(n-k) : Nat))^2 + (signed k x.raw)^2, 2*k, 2*(k-1), false, t, t⟩))

#check @guard_valid
#check @integer_edit
#check @invalid_edits
#check @generate_rejects
#check @legal_construction
#check @primitive_layout
#check @saved_drawing_discrepancy
end GeneratedCircuit

-- Resolve all remaining principal entry points without creating new proofs.
#check @checked_supported
#check @supported_checked
#check @default_supported
#check @source_structure
#check @signed_range
#check @realLane_range
#check @imagLane_range
#check @conventional_packing
#check @allOnes_lanes
#check @convertA_of_range
#check @convertB_of_range
#check @output_bounds
#check @specification_bounds
#check @specification_square
#check @decoded_square
#check @allOnes_productive
#check @maximum_power_attained
#check @format_composed
#check @startup
#check @order_preserved
#check @input_metadata_irrelevant
#check @history_prefix
#check @prefix_consistent
#check @drain_witness
#check @equal_payload_origins
#check @input_width_witnesses

end Casper.PowerDsp48eClient
