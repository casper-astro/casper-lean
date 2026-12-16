/- The temporal layout carried between successive biplex stages.
Each original physical input contributes an independent transform frame. -/
import CasperLean.FFT.BiplexIdeal

namespace Casper.FFT
open Casper.Blocks

/-- The source coordinate swap selects the previous group and physical port.
`base` counts complete commutator periods preceding this local group. -/
theorem biplexSwap_group (D base group j port : ℕ) (hD : 0<D) (hj : j<D) :
    biplexSwap D (2*D*base+D*group+j) port=
      (2*D*base+2*D*(group/2)+(D*port+j),group%2) := by
  have hg := Nat.div_add_mod group 2
  have ht : 2*D*base+D*group+j=2*D*(base+group/2)+D*(group%2)+j := by
    calc
      _=2*D*base+D*(2*(group/2)+group%2)+j := by rw [hg]
      _=_ := by ring
  rw [ht,biplexSwap_block D (base+group/2) (group%2) j port hD (Nat.mod_lt _ (by omega)) hj]
  congr 1
  ring

/-- Within a fixed original stream's frame, the next commutator keeps that
frame and stream, divides the group index by two, and moves its low bit into
the previous physical-output port. Only the sample offset changes. -/
theorem biplexSwap_stage (s D frame pol group j port : ℕ) (hD : 0<D) (hj : j<D) :
    biplexSwap D (2^(s+2)*D*frame+2^(s+1)*D*pol+D*group+j) port=
      (2^(s+2)*D*frame+2^(s+1)*D*pol+(2*D)*(group/2)+(D*port+j),group%2) := by
  have he : 2^(s+2)*D*frame+2^(s+1)*D*pol=2*D*(2^s*(2*frame+pol)) := by
    ring
  rw [show 2^(s+2)*D*frame+2^(s+1)*D*pol+D*group+j=
    2*D*(2^s*(2*frame+pol))+D*group+j by rw [he],biplexSwap_group D _ group j port hD hj]
  rw [he]

/-- The previous-stage sample offset remains in its stride-2D window. -/
theorem biplex_stage_offset_lt (D port j : ℕ) (hj : j<D) (hp : port<2) :
    D*port+j<2*D := by nlinarith

/-- The previous-stage group is within its exact half-sized group range. -/
theorem biplex_stage_group_lt (s group : ℕ) (hg : group<2^(s+1)) :
    group/2<2^s := Nat.div_lt_of_lt_mul (by simpa [pow_succ,Nat.mul_comm] using hg)

section Ideal
variable {R : Type*} [CommRing R]

/-- Final temporal layout of the ideal recurrence: alternating half-frame
windows belong to the two independent original input streams. This definition
uses the just-proved source coordinate layout, not an actual machine ROM oracle. -/
def biplexIdealOutput (s : ℕ) (ω : R) (input : ℕ → ℕ → R) (time port : ℕ) : R :=
  biplexIdealStage (s+1) 1 ω (input (time/2^s%2))
    (2^(s+1)*(time/2^(s+1))) (time%2^s) port

/-- The two streams remain independent: each N-cycle paired frame emits the
first stream for N/2 cycles, then the second. Both ports are half-wise bit-reversed
frequency bins of the selected stream's DFT. This is an ideal-ring theorem only. -/
theorem biplexIdealOutput_frame (s : ℕ) (ω : R) (input : ℕ → ℕ → R)
    (frame pol time port : ℕ) (hω : HalfNeg (s+1) ω)
    (hl : pol<2) (ht : time<2^s) (hp : port<2) :
    biplexIdealOutput s ω input (2^(s+1)*frame+2^s*pol+time) port=
      dft (2^(s+1)) ω (fun n => input pol (2^(s+1)*frame+n))
        (biplexOutputBin s time port) := by
  have hD : 0<(2:ℕ)^s := pow_pos (by omega) _
  have hn : 2^s*pol+time<2^(s+1) := by rw [pow_succ]; nlinarith
  have hq : (2^(s+1)*frame+2^s*pol+time)/2^(s+1)=frame := by
    rw [show 2^(s+1)*frame+2^s*pol+time=2^(s+1)*frame+(2^s*pol+time) by omega,
      Nat.mul_add_div (pow_pos (by omega) _),Nat.div_eq_of_lt hn,Nat.add_zero]
  have hd : (2^(s+1)*frame+2^s*pol+time)/2^s=2*frame+pol := by
    rw [show 2^(s+1)*frame+2^s*pol+time=2^s*(2*frame+pol)+time by ring,
      Nat.mul_add_div hD,Nat.div_eq_of_lt ht,Nat.add_zero]
  have hm : (2^(s+1)*frame+2^s*pol+time)%2^s=time := by
    rw [show 2^(s+1)*frame+2^s*pol+time=2^s*(2*frame+pol)+time by ring]
    simp [Nat.mod_eq_of_lt ht]
  simp only [biplexIdealOutput,hq,hd,hm,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hl]
  exact biplexIdealStage_dft s ω (input pol) (2^(s+1)*frame) time port hω ht hp

end Ideal
end Casper.FFT
