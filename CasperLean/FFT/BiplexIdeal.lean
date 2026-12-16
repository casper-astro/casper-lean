/- Ideal ring interpretation of the source's reindexed stage recurrence.
This is explicitly a mathematical model: actual coefficient RAM contents,
fixed-point conversion, and startup remain in their separate circuit theorems. -/
import CasperLean.FFT.BiplexButterfly
import CasperLean.FFT.BiplexOrder

namespace Casper.FFT
open Casper.Blocks
variable {R : Type*} [CommRing R]

/-- One original stream's stage recurrence in commutator coordinates.
At the next stage, adjacent time windows select the previous port group%2;
the remaining window index is group/2. The samples are separated by D and
previous partial transforms have stride 2D, as in the actual pairing lemmas. -/
def biplexIdealStage : ℕ → ℕ → R → (ℕ → R) → ℕ → ℕ → ℕ → R
  | 0, _, _, x, offset, _, _ => x offset
  | s+1, D, ω, x, offset, group, port =>
    let A := biplexIdealStage s (2*D) ω x offset (group/2) (group%2)
    let B := biplexIdealStage s (2*D) ω x (offset+D) (group/2) (group%2)
    let W := ω^(D*reverseBits s group)
    if port=0 then A+W*B else A-W*B

/-- The complete ideal recurrence computes strided partial DFTs. The explicit
root law is needed for subtraction to represent the upper frequency half. -/
theorem biplexIdealStage_partial (s D : ℕ) (ω : R) (x : ℕ → R) (offset group port : ℕ)
    (hω : ω^(D*2^s) = -1) (hg : group<2^s) (hp : port<2) :
    biplexIdealStage (s+1) D ω x offset group port=
      biplexPartial (s+1) D ω x offset (biplexOutputBin s group port) := by
  induction s generalizing D offset group port with
  | zero =>
    have hg0 : group=0 := by simpa using hg
    subst group
    interval_cases port
    · simpa [biplexIdealStage,biplexOutputBin,reverseBits,biplexPartial_zero] using
        (biplexPartial_lower 0 D ω x offset 0).symm
    · simpa [biplexIdealStage,biplexOutputBin,reverseBits,biplexPartial_zero] using
        (biplexPartial_upper 0 D ω x offset 0 hω).symm
  | succ s ih =>
    have hg' : group/2<2^s := Nat.div_lt_of_lt_mul (by simpa [pow_succ,Nat.mul_comm] using hg)
    have hl : group%2<2 := Nat.mod_lt _ (by omega)
    have hω' : ω^((2*D)*2^s) = -1 := by
      simpa only [pow_succ,show D*(2^s*2)=(2*D)*2^s by ring] using hω
    have ha := ih (2*D) offset (group/2) (group%2) hω' hg' hl
    have hb := ih (2*D) (offset+D) (group/2) (group%2) hω' hg' hl
    have hr : biplexOutputBin s (group/2) (group%2)=reverseBits (s+1) group := by
      unfold biplexOutputBin
      rw [←biplex_reverse_append s (group/2) (group%2) hl,Nat.div_add_mod]
    rw [biplexIdealStage,ha,hb,hr]
    interval_cases port
    · simpa [biplexOutputBin] using
        (biplexPartial_lower (s+1) D ω x offset (reverseBits (s+1) group)).symm
    · simpa [biplexOutputBin] using
        (biplexPartial_upper (s+1) D ω x offset (reverseBits (s+1) group) hω).symm

/-- At the final stage, the core's two ports carry the low/high frequency
halves, each in bit-reversed temporal order, for one independent input frame. -/
theorem biplexIdealStage_dft (s : ℕ) (ω : R) (x : ℕ → R) (frame time port : ℕ)
    (hω : HalfNeg (s+1) ω) (ht : time<2^s) (hp : port<2) :
    biplexIdealStage (s+1) 1 ω x frame time port=
      dft (2^(s+1)) ω (fun n => x (frame+n)) (biplexOutputBin s time port) := by
  have hh : ω^(1*2^s) = -1 := by
    rcases hω with h|h
    · omega
    · simpa using h
  rw [biplexIdealStage_partial s 1 ω x frame time port hh ht hp,biplexPartial_final]

/-- Applying the inverse half-wise source index map yields natural DFT order.
No execution of the real unscrambler or equality of rounded coefficients is asserted. -/
theorem biplexIdealStage_dft_unscrambled (s : ℕ) (ω : R) (x : ℕ → R) (frame bin : ℕ)
    (hω : HalfNeg (s+1) ω) (hb : bin<2^(s+1)) :
    biplexIdealStage (s+1) 1 ω x frame (reverseBits s (bin%2^s)) (bin/2^s)=
      dft (2^(s+1)) ω (fun n => x (frame+n)) bin := by
  rw [biplexIdealStage_dft s ω x frame _ _ hω (reverseBits_lt _ _)
    (Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hb)),biplexOutputBin_inverse s bin]

end Casper.FFT
