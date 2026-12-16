/- Source-order validation errors for single arbitrary-size divisions. -/
import CasperLean.Blocks.BusExpandMixedProofs

namespace Casper.Blocks

/-- Width validation comes first, even for discarded divisions. -/
theorem busExpandMixed_zero_width_error (bp : ℤ) (k : BusExpandMixedKind) :
    busExpand (busExpandMixedParams [⟨0,bp,k⟩]) = .error "Need non-zero output width!" := by
  cases k <;> simp [busExpand,busExpandMixedParams,BusExpandMixedKind.code,List.forIn_cons] <;> rfl

/-- A binary point larger than a positive width is rejected for every type. -/
theorem busExpandMixed_binary_point_error (w : ℕ) (hw : 0 < w) (bp : ℤ)
    (hbp : (w : ℤ) < bp) (k : BusExpandMixedKind) :
    busExpand (busExpandMixedParams [⟨w,bp,k⟩]) =
      .error "Binary point > output width makes no sense!" := by
  cases k <;> simp [busExpand,busExpandMixedParams,BusExpandMixedKind.code,
    List.forIn_cons,hw.ne',hbp] <;> rfl

/-- Boolean divisions must have exactly one bit and binary point zero. -/
theorem busExpandMixed_boolean_format_error (w : ℕ) (hw : 0 < w) (bp : ℤ)
    (hbp : bp ≤ w) (hbad : w ≠ 1 ∨ bp ≠ 0) :
    busExpand (busExpandMixedParams [⟨w,bp,.boolean⟩]) =
      .error "Division width must be 1 and binary point 0 for Boolean" := by
  have hb : ¬ bp > (w : ℤ) := by omega
  simp [busExpand,busExpandMixedParams,BusExpandMixedKind.code,List.forIn_cons,hw.ne',hb,hbad]
  rfl

end Casper.Blocks
