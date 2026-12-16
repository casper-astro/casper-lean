/- Full checked semantics, unbounded-prefix consistency, and distinguishing cases. -/
import CasperLean.Blocks.DelayBramEnPlusCompleteValues

namespace Casper.Blocks.DelayBramEnPlusComplete
open Casper.HW Casper.HW.Netlist

/-- Every successful checked configuration invokes precisely the proved original
runner. Error branches are disjoint and have no successful circuit semantics. -/
theorem checked_contract (p : Config) (hD : 0 < p.delayLen) (hL : 0 ≤ p.bramLatency)
    (fuel : ℕ) (ins : Inputs) (T : ℕ) :
    Netlist.sem fuel (checked p) ins T = outputSpec p.delayLen.toNat p.bramLatency.toNat ins T := by
  simp only [checked,show ¬ p.delayLen ≤ 0 by omega,show ¬ p.bramLatency < 0 by omega,
    ↓reduceIte,Netlist.sem]
  exact run_contract _ _ (by omega) ins T

/-- Arbitrary optional input histories have consistent overlapping observations
at all finite horizons; the specification has no evaluation-horizon parameter. -/
theorem horizon_consistency (D L : ℕ) (hD : 0 < D) (ins : Inputs)
    (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    (sample ((delayBramEnPlusDrawing D L).run ins T) 0 t,
     sample ((delayBramEnPlusDrawing D L).run ins T) 1 t) =
    (sample ((delayBramEnPlusDrawing D L).run ins U) 0 t,
     sample ((delayBramEnPlusDrawing D L).run ins U) 1 t) := by
  rw [data_sample D L hD ins T t ht,data_sample D L hD ins U t hu,
    valid_sample D L ins T t ht,valid_sample D L ins U t hu]

/-- No reset/resync/backpressure ports or arithmetic modes are hidden in the graph. -/
theorem public_ports (D L : ℕ) :
    (delayBramEnPlusDrawing D L).prim .din = some (.inport 1) ∧
    (delayBramEnPlusDrawing D L).prim .en = some (.inport 2) ∧
    (delayBramEnPlusDrawing D L).prim .dout = some (.outport 1) ∧
    (delayBramEnPlusDrawing D L).prim .valid = some (.outport 2) ∧
    (delayBramEnPlusDrawing D L).clean = delayBramEnPlusDrawing D L := by
  refine ⟨?_,?_,?_,?_,delayBramEnPlusDrawing_clean D L⟩ <;>
    simp [Netlist.prim,delayBramEnPlusDrawing]

/-- Canonical input fit is inherited by the delivered bits without truncation,
rounding, saturation or overflow. Arbitrary signedness and binary point survive. -/
theorem delivered_width (D L : ℕ) (hD : 0 < D) (ins : Inputs) (T t n : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool) (h : TotalInputs ins T ty x en)
    (ht : t ≤ T) (ho : deliveryOrigin D L en t = some n) (hfit : x n < 2^ty.w) :
    (sample ((delayBramEnPlusDrawing D L).run ins T) 0 t).map
      (fun v => v.bits < 2^v.ty.w) = some True := by
  rw [(decoded_delivery D L hD ins T t n ty x en h ht ho).1]
  simp [hfit]

/-- The smallest positive memory length is productive even with zero output
pipeline latency. In particular, this graph does not bypass its RAM at D=1. -/
theorem one_word_zero_latency :
    sample ((delayBramEnPlusDrawing 1 0).run
      (totalStream {w:=8} (fun t => t+10) (fun _ => true) 1) 1) 0 0 =
      some ⟨{w:=8},0⟩ ∧
    sample ((delayBramEnPlusDrawing 1 0).run
      (totalStream {w:=8} (fun t => t+10) (fun _ => true) 1) 1) 0 1 =
      some ⟨{w:=8},10⟩ := by
  rw [data_total 1 0 (by omega) _ 1 0 {w:=8} (fun t => t+10) (fun _ => true)
    (totalStream_legal _ _ _ _) (by omega)]
  constructor
  · rfl
  · exact (productive 1 0 (by omega) {w:=8} (fun t => t+10) 0).1

/-- Nonpower-of-two depth and latency larger than the storage are supported. -/
theorem nonpower_large_latency :
    sample ((delayBramEnPlusDrawing 3 5).run
      (totalStream {w:=8} (fun t => t+10) (fun _ => true) 8) 8) 0 8 =
      some ⟨{w:=8},10⟩ := (productive 3 5 (by omega) {w:=8} (fun t => t+10) 0).1

/-- Initial metadata is retained even when later samples carry another type.
This counterexample forbids claiming arbitrary per-sample metadata preservation. -/
theorem metadata_change_witness :
    let ins : Inputs := #[#[some ⟨{w:=4,arith:=.signed,bp:=2},13⟩,
                            some ⟨{w:=8},27⟩,some ⟨{w:=8},31⟩],
                          #[some ⟨{w:=1,bool:=true},1⟩,
                            some ⟨{w:=1,bool:=true},1⟩,some ⟨{w:=1,bool:=true},1⟩]]
    optionalDataSpec 1 0 ins 2 = some ⟨{w:=4,arith:=.signed,bp:=2},27⟩ := by decide

/-- Missing current control suppresses valid despite a present delayed enable. -/
theorem missing_valid_witness :
    let ins : Inputs := #[#[some ⟨{w:=8},7⟩,some ⟨{w:=8},8⟩],
                          #[some ⟨{w:=1,bool:=true},1⟩,none]]
    optionalValidSpec 1 ins 1 = none := by decide

/-- Missing data still permits the independently enabled counter to advance;
its hole is not silently reinterpreted as a stalled input event. -/
theorem missing_data_witness :
    let ins : Inputs := #[#[some ⟨{w:=8},7⟩,none,some ⟨{w:=8},9⟩],
                          #[some ⟨{w:=1,bool:=true},1⟩,
                            some ⟨{w:=1,bool:=true},1⟩,some ⟨{w:=1,bool:=true},1⟩]]
    address 2 ins 2 = 0 ∧ optionalDataSpec 2 0 ins 1 = none ∧
      optionalDataSpec 2 0 ins 2 = some ⟨{w:=8},7⟩ := by decide

/-- Signed negative fixed-point decoding and all metadata are preserved. -/
theorem signed_witness :
    decode (⟨{w:=4,arith:=.signed,bp:=2},13⟩ : TV) = (-3 : ℚ)/4 := by
  norm_num [decode,TV.val,Casper.Fixed.ofBits]

/-- Negative binary points are legal represented metadata; no rescaling occurs. -/
theorem unsigned_witness :
    decode (⟨{w:=4,arith:=.unsigned,bp:= -2},13⟩ : TV) = 52 := by
  norm_num [decode,TV.val,Casper.Fixed.ofBits]

end Casper.Blocks.DelayBramEnPlusComplete
