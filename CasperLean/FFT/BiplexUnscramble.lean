/- Pure index algebra of the two barrels and the two source reorder maps.
This does not assert that the physical reorder children have these outputs. -/
import CasperLean.FFT.BiplexFrameErrorBudget
import CasperLean.FFT.BiplexReorder

namespace Casper.FFT
open Casper.Blocks

/-- The first barrel swaps source ports in the upper half of each frame. -/
def biplexUnscrambleFirst {α : Type*} (s : ℕ) (source : ℕ → ℕ → α)
    (index : ℕ) (q : Bool) : α :=
  if (index/2^s)%2=0 then source index (if q then 1 else 0)
  else source index (if q then 0 else 1)

/-- Source map A is the ordinary half-wise reversal and map B reverses while
exchanging halves. The final barrel swaps those map outputs in the upper half.
This is a same-latency algebraic composition, not an execution theorem. -/
def biplexUnscramblePure {α : Type*} (s : ℕ) (source : ℕ → ℕ → α)
    (bin : ℕ) (q : Bool) : α :=
  let a := biplexUnscrambleFirst s source (biplexReorderIndex s false bin) false
  let b := biplexUnscrambleFirst s source (biplexReorderIndex s true bin) true
  if (bin/2^s)%2=0 then (if q then b else a) else (if q then a else b)

/-- Each map retains exactly the bit-reversed time coordinate. -/
theorem biplexReorderIndex_remainder (s : ℕ) (swap : Bool) (index : ℕ) :
    biplexReorderIndex s swap index % 2^s = reverseBits s (index%2^s) := by
  have hr := reverseBits_lt s (index%2^s)
  simp [biplexReorderIndex,biplexOutputBin,Nat.mod_eq_of_lt hr]

/-- Each map emits the source half bit, optionally toggled. -/
theorem biplexReorderIndex_half (s : ℕ) (swap : Bool) (index : ℕ) :
    biplexReorderIndex s swap index / 2^s =
      (index/2^s+(if swap then 1 else 0))%2 := by
  exact biplexOutputBin_port s _ _

/-- The two source barrel swaps and source maps recover the natural frequency
bin, with output port `q` selecting the original input polarization. -/
theorem biplexUnscramblePure_index {α : Type*} (s : ℕ) (source : ℕ → ℕ → α)
    (bin : ℕ) (hb : bin<2^(s+1)) (q : Bool) :
    biplexUnscramblePure s source bin q =
      source (2^s*(if q then 1 else 0)+reverseBits s (bin%2^s)) (bin/2^s) := by
  have hp : bin/2^s<2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hb)
  have hmap0 : biplexReorderIndex s false bin =
      reverseBits s (bin%2^s)+(bin/2^s)*2^s := by
    simp [biplexReorderIndex,biplexOutputBin,Nat.mod_eq_of_lt hp]
  have hmap1 : biplexReorderIndex s true bin =
      reverseBits s (bin%2^s)+((bin/2^s+1)%2)*2^s := by
    simp [biplexReorderIndex,biplexOutputBin]
  have hr : reverseBits s (bin%2^s)/2^s=0 := Nat.div_eq_of_lt (reverseBits_lt s _)
  by_cases h : bin/2^s=0
  · cases q <;> simp [biplexUnscramblePure,biplexUnscrambleFirst,h,hmap0,hmap1,hr,Nat.add_comm]
  · have h1 : bin/2^s=1 :=
      Nat.le_antisymm (Nat.le_of_lt_succ hp) (Nat.one_le_iff_ne_zero.mpr h)
    cases q <;> simp [biplexUnscramblePure,biplexUnscrambleFirst,h1,hmap0,hmap1,hr,Nat.add_comm]

/-- Apply the pure source permutation to the final stage of one indexed frame. -/
def biplexUnscrambleFrame {α : Type*} (s : ℕ) (observed : ℕ → ℕ → ℕ → α)
    (frame bin : ℕ) (q : Bool) : α :=
  biplexUnscramblePure s (fun index port => observed (s+1) (2^(s+1)*frame+index) port) bin q

/-- The same-latency permutation algebra converts the observed source-order
stage into natural bin order, for an arbitrary decoded trace. -/
theorem biplexUnscrambleFrame_index {α : Type*} (s : ℕ) (observed : ℕ → ℕ → ℕ → α)
    (frame bin : ℕ) (hb : bin<2^(s+1)) (q : Bool) :
    biplexUnscrambleFrame s observed frame bin q =
      observed (s+1) (2^(s+1)*frame+2^s*(if q then 1 else 0)+
        reverseBits s (bin%2^s)) (bin/2^s) := by
  rw [biplexUnscrambleFrame,biplexUnscramblePure_index s _ bin hb q]
  simp [Nat.add_assoc]

/-- For any observed trace and stage gains, the pure source permutation
turns the exact source-order identity into a natural-bin DFT plus its exact
propagated residual. This does not assert anything about a physical runner. -/
theorem biplexUnscrambleFrame_scaled_dft_error {R : Type*} [CommRing R]
    (s : ℕ) (ω : R) (gain : ℕ → R) (observed : ℕ → ℕ → ℕ → R)
    (frame bin : ℕ) (q : Bool) (hω : HalfNeg (s+1) ω) (hb : bin<2^(s+1)) :
    biplexUnscrambleFrame s observed frame bin q =
      biplexGainProduct gain (s+1)*
        dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) (if q then 1 else 0)) bin+
      biplexScaledResidualTrace (s+1) 1 ω gain (biplexScaledObservedResidual (s+1) ω gain observed)
        (2^(s+1)*frame+2^s*(if q then 1 else 0)+reverseBits s (bin%2^s)) (bin/2^s) := by
  rw [biplexUnscrambleFrame_index s observed frame bin hb q]
  have hp : bin/2^s<2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hb)
  have hl : (if q then 1 else 0)<2 := by cases q <;> decide
  have htime := reverseBits_lt s (bin%2^s)
  simpa only [biplexOutputBin_inverse] using
    biplexScaledObserved_dft_error s ω gain observed frame (if q then 1 else 0)
      (reverseBits s (bin%2^s)) (bin/2^s) hω hl htime hp

open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- For the real local source arithmetic, the same-latency index composition
has a natural-bin forward-DFT bound formed from actual finite-frame gain,
twiddle and converter terms. Physical reorder execution remains separate. -/
theorem biplexUnscrambleFrame_forward_source_budget (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ) (t0 lane s frame bin : ℕ)
    (out : Bool) (hsize : p.FFTSize=s+1) (hlane : lane<p.nInputs)
    (dynamic : ℕ → Bool) (hb : bin<2^(s+1)) :
    let M := biplexLocalObservedComplex p q o x y shift t0 lane
    let ω := biplexForwardRoot (s+1)
    let gain := biplexSourceGain p dynamic
    let ε := fun k => biplexFrameSourceBudget p q o x y shift t0 lane frame k ω gain
    ‖biplexUnscrambleFrame s M frame bin out -
      (1/2 : ℂ)^(biplexSourceShiftCount p dynamic (s+1))*
        dft (2^(s+1)) ω (fun n => M 0 (2^(s+1)*frame+n) (if out then 1 else 0)) bin‖ ≤
          biplexScaledBudget (biplexSourceGainBound p dynamic) ε (s+1) := by
  let M := biplexLocalObservedComplex p q o x y shift t0 lane
  let ω := biplexForwardRoot (s+1)
  let gain := biplexSourceGain p dynamic
  let ε := fun k => biplexFrameSourceBudget p q o x y shift t0 lane frame k ω gain
  have hp : bin/2^s<2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hb)
  have hl : (if out then 1 else 0)<2 := by cases out <;> decide
  have ht := reverseBits_lt s (bin%2^s)
  have hg : ∀ k, 1 ≤ k → k ≤ s+1 → ‖gain k‖≤biplexSourceGainBound p dynamic k := by
    intro k _ _
    rw [show gain=biplexSourceGain p dynamic from rfl,biplexSourceGain_norm]
  have hr : ∀ k t r, 1 ≤ k → k ≤ s+1 → 2^(s+1)*frame ≤ t →
      t < 2^(s+1)*(frame+1) → r<2 →
      ‖biplexScaledObservedResidual (s+1) ω gain M k t r‖≤ε k := by
    intro k t r hk _ h0 h1 hport
    have h0' : 2^p.FFTSize*frame ≤ t := by simpa [hsize] using h0
    have h1' : t < 2^p.FFTSize*(frame+1) := by simpa [hsize] using h1
    have h := biplexFrameSourceBudget_residual p d q o x y shift t0 lane frame k t r ω gain
      hlane hk h0' h1' hport
    simpa only [hsize] using h
  have h := biplexScaledObserved_dft_error_frame_norm s ω gain M frame (if out then 1 else 0)
    (reverseBits s (bin%2^s)) (bin/2^s) (biplexForwardRoot_halfNeg (s+1))
    (le_of_eq (biplexForwardRoot_norm (s+1))) hl ht hp (biplexSourceGainBound p dynamic) ε hg hr
  dsimp only
  rw [biplexUnscrambleFrame_index s M frame bin hb out]
  simpa only [biplexOutputBin_inverse,show gain=biplexSourceGain p dynamic from rfl,
    biplexSourceGain_product] using h

end Casper.FFT
