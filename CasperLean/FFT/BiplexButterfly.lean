/- Ring-valued radix-two algebra for the sample pairs emitted by the biplex
commutator. Machine ROM words, saturation and rounding are not identified with
these explicit ideal coefficients. -/
import CasperLean.FFT.DFT

namespace Casper.FFT
variable {R : Type*} [CommRing R]

/-- A partial transform of one original input stream, on samples spaced D apart. -/
def biplexPartial (s D : ℕ) (ω : R) (x : ℕ → R) (offset bin : ℕ) : R :=
  dft (2^s) (ω^D) (fun n => x (offset+D*n)) bin

/-- The first stage's partial transforms begin with the original data. -/
theorem biplexPartial_zero (D : ℕ) (ω : R) (x : ℕ → R) (offset bin : ℕ) :
    biplexPartial 0 D ω x offset bin=x offset := by simp [biplexPartial,dft]

/-- The lower output combines two stride-2D transforms separated by D, using
exactly the coefficient whose global exponent is D*bin. No root assumption
is needed for this identity. -/
theorem biplexPartial_lower (s D : ℕ) (ω : R) (x : ℕ → R) (offset bin : ℕ) :
    biplexPartial (s+1) D ω x offset bin=
      biplexPartial s (2*D) ω x offset bin+
        ω^(D*bin)*biplexPartial s (2*D) ω x (offset+D) bin := by
  have he : ev (fun n => x (offset+D*n))=(fun n => x (offset+2*D*n)) := by
    funext n
    simp only [ev]
    congr 1
    ring
  have ho : od (fun n => x (offset+D*n))=(fun n => x ((offset+D)+2*D*n)) := by
    funext n
    simp only [od]
    congr 1
    ring
  have hp : (ω^D)^2=ω^(2*D) := by rw [←pow_mul,Nat.mul_comm]
  simp only [biplexPartial]
  rw [show 2^(s+1)=2*2^s by ring,dft_split,he,ho,hp,←pow_mul]

/-- The upper output is subtraction under the explicit half-turn root law. -/
theorem biplexPartial_upper (s D : ℕ) (ω : R) (x : ℕ → R) (offset bin : ℕ)
    (hω : ω^(D*2^s) = -1) :
    biplexPartial (s+1) D ω x offset (bin+2^s)=
      biplexPartial s (2*D) ω x offset bin-
        ω^(D*bin)*biplexPartial s (2*D) ω x (offset+D) bin := by
  have he : ev (fun n => x (offset+D*n))=(fun n => x (offset+2*D*n)) := by
    funext n; simp only [ev]; congr 1; ring
  have ho : od (fun n => x (offset+D*n))=(fun n => x ((offset+D)+2*D*n)) := by
    funext n; simp only [od]; congr 1; ring
  have hp : (ω^D)^2=ω^(2*D) := by rw [←pow_mul,Nat.mul_comm]
  simp only [biplexPartial]
  rw [show 2^(s+1)=2*2^s by ring,dft_butterfly _ _ _ _ (by simpa [←pow_mul] using hω),
    he,ho,hp,←pow_mul]

/-- At the final stride one, the partial transform is the DFT of the original
stream's selected frame, with no mixing of the two physical input streams. -/
theorem biplexPartial_final (m : ℕ) (ω : R) (x : ℕ → R) (frame bin : ℕ) :
    biplexPartial m 1 ω x frame bin=dft (2^m) ω (fun n => x (frame+n)) bin := by
  simp [biplexPartial]

end Casper.FFT
