/- Actual munge and split inputs of the stage-two rotation datapath. -/
import CasperLean.Blocks.TwiddleStageTwoTiming
import CasperLean.Blocks.ComplexConjValues
import CasperLean.Blocks.MungeRunProofs
import CasperLean.Blocks.BusExpandEqualRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem ts2_widths_pos (n w : ℕ) (hw : 0<w) :
    ∀ v ∈ List.replicate (2*n) w, 0<v := by
  intro v hv
  simpa [(List.mem_replicate.mp hv).2] using hw

variable (p : TwiddleP) (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
  (ins : Array (Array (Option TV))) (T : ℕ)
include hn hw

/-- Group the actual interleaved input with its actual `munge` runner. Raw bits are unrestricted. -/
theorem twiddleStageTwoRunMungeIn_value (t : ℕ) (ht : t≤T) (v : TV)
    (hwidth : v.ty.w=2*p.nInputs*p.inputBitWidth)
    (hx : (ins[1]?.bind (·[t]?)).getD none = some v) :
    ((twiddleStageTwoRunMungeIn p ins T)[0]?.bind (·[t]?)).getD none =
      some (complexConjGrouped p.nInputs p.inputBitWidth v.bits) := by
  unfold twiddleStageTwoRunMungeIn
  change ((runBlockStreams ins T (twMungeIn p) [twiddleStageTwoRunInput ins T 1])[0]?.bind (·[t]?)).getD none = _
  unfold twMungeIn
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  change ((Netlist.sem 64 (munge ⟨2*p.nInputs,List.replicate (2*p.nInputs) (p.inputBitWidth:ℤ),
    complexConjOrderIn p.nInputs,.unsigned,0⟩) #[twiddleStageTwoRunInput ins T 1] T)[0]?.bind (·[t]?)).getD none = _
  rw [← complexConjInputOrder_cast]
  have h := munge_positive_sem_value (List.replicate (2*p.nInputs) p.inputBitWidth)
    (complexConjInputOrder p.nInputs) .unsigned 0 (by simp; omega) (ts2_widths_pos _ _ hw)
    (by simpa using complexConjInputOrder_valid p.nInputs)
    (by simp only [complexConjInput_selected_width]; positivity) (by simp; omega)
    64 T t #[twiddleStageTwoRunInput ins T 1] v (by simpa using hwidth)
    (by simpa [twiddleStageTwoRunInput,show t<T+1 by omega] using hx) ht
  simpa [mungeParams,List.map_replicate,complexConjGrouped,← List.map_eq_flatMap,Function.comp_def] using h

/-- The actual two-output splitter returns real and imaginary packed halves in source order. -/
theorem twiddleStageTwoRunHalves_value (t q : ℕ) (ht : t≤T) (hq : q<2) (v : TV)
    (hwidth : v.ty.w=2*p.nInputs*p.inputBitWidth)
    (hx : (ins[1]?.bind (·[t]?)).getD none = some v) :
    ((twiddleStageTwoRunHalves p ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs*p.inputBitWidth},complexConjHalf p.nInputs p.inputBitWidth v.bits q⟩ := by
  have hi : (twiddleStageTwoRunAt (twiddleStageTwoRunMungeIn p ins T) T 0)[t]?.getD none =
      some (complexConjGrouped p.nInputs p.inputBitWidth v.bits) := by
    simpa [twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunMungeIn_value p hn hw ins T t ht v hwidth hx
  unfold twiddleStageTwoRunHalves
  change ((runBlockStreams ins T (twHalves p)
    [twiddleStageTwoRunAt (twiddleStageTwoRunMungeIn p ins T) T 0])[q]?.bind (·[t]?)).getD none = _
  unfold twHalves
  rw [run_lib_sample ins T _ _ 1 2 _ _ q t hq]
  have h := busExpandEqual_sem_value 2 (p.nInputs*p.inputBitWidth) 0 false (by omega)
    (by positivity) (by positivity) q 64 T t hq ht
    #[twiddleStageTwoRunAt (twiddleStageTwoRunMungeIn p ins T) T 0]
    (complexConjGrouped p.nInputs p.inputBitWidth v.bits) (by simp [Nat.mul_assoc])
    (by simpa using hi)
  simpa [Nat.mul_comm,Int.mul_comm,complexConjHalf] using h

/-- Both real/imaginary half delays retain a fixed unsigned packed type. -/
theorem twiddleStageTwoRunHalfDelay_value (q : ℕ) (hq : q<2) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w=2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((twiddleStageTwoRunPreDelay p ins T (if q=0 then 5 else 6))[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nInputs*p.inputBitWidth},
        delayed p.bramLatency 0 (fun s => complexConjHalf p.nInputs p.inputBitWidth (x s) q) t⟩ := by
  have hi (s : ℕ) (hs : s≤T) :
      (twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins T) T q)[s]?.getD none =
        some ⟨{w:=p.nInputs*p.inputBitWidth},complexConjHalf p.nInputs p.inputBitWidth (x s) q⟩ := by
    simpa [twiddleStageTwoRunAt,run_sample_default] using
      twiddleStageTwoRunHalves_value p hn hw ins T s q hs hq ⟨ty,x s⟩ hwidth (hx s hs)
  have h := twiddleStageTwoRunDelay_value ins T p.bramLatency
    (twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins T) T q) {w:=p.nInputs*p.inputBitWidth}
    (fun s => complexConjHalf p.nInputs p.inputBitWidth (x s) q) hi t ht
  interval_cases q <;> exact h

end Casper.Blocks
