/- Temporal radix-two commutation, independently of numeric arithmetic.
At depth D, the source swaps the bit selecting a D-sample time window with
the physical input/output lane bit. Both lanes continue to carry distinct data. -/
import CasperLean.FFT.DFT

namespace Casper.FFT

/-- Time/lane coordinate map for the source's two commutator windows.
The first component is the source time, the second the source lane. -/
def biplexSwap (D t port : ℕ) : ℕ × ℕ :=
  (2*D*(t/(2*D))+D*port+t%D,t/D%2)

/-- Exact radix decomposition of a sample time into period, window and offset. -/
theorem biplex_time_decompose (D t : ℕ) :
    t=2*D*(t/(2*D))+D*(t/D%2)+t%D := by
  calc
    t=D*(t/D)+t%D := (Nat.div_add_mod t D).symm
    _=D*(2*((t/D)/2)+(t/D)%2)+t%D := by rw [Nat.div_add_mod (t/D) 2]
    _=2*D*(t/(2*D))+D*(t/D%2)+t%D := by
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm D 2]
      ring

/-- A concrete period/window/offset is mapped by exchanging the two lane bits. -/
theorem biplexSwap_block (D b lane j port : ℕ) (hD : 0<D) (hl : lane<2) (hj : j<D) :
    biplexSwap D (2*D*b+D*lane+j) port=(2*D*b+D*port+j,lane) := by
  have ht : D*lane+j<2*D := by nlinarith
  have hq : (2*D*b+D*lane+j)/(2*D)=b := by
    rw [show 2*D*b+D*lane+j=2*D*b+(D*lane+j) by omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt ht,Nat.add_zero]
  have hm : (2*D*b+D*lane+j)%D=j := by
    rw [show 2*D*b+D*lane+j=D*(2*b+lane)+j by ring]
    simp [Nat.mod_eq_of_lt hj]
  have hd : (2*D*b+D*lane+j)/D=2*b+lane := by
    rw [show 2*D*b+D*lane+j=D*(2*b+lane)+j by ring,
      Nat.mul_add_div hD,Nat.div_eq_of_lt hj,Nat.add_zero]
  simp [biplexSwap,hq,hm,hd,Nat.mod_eq_of_lt hl]

/-- Every fitted lane is recovered by applying the commutator coordinate map twice.
This is a permutation theorem; it makes no assertion about values or rounding. -/
theorem biplexSwap_involutive (D t port : ℕ) (hD : 0<D) (hp : port<2) :
    biplexSwap D (biplexSwap D t port).1 (biplexSwap D t port).2=(t,port) := by
  obtain ⟨b,lane,j,hl,hj,ht⟩ : ∃ b lane j, lane<2 ∧ j<D ∧ t=2*D*b+D*lane+j :=
    ⟨t/(2*D),t/D%2,t%D,Nat.mod_lt _ (by omega),Nat.mod_lt _ hD,biplex_time_decompose D t⟩
  subst t
  rw [biplexSwap_block D b lane j port hD hl hj]
  exact biplexSwap_block D b port j lane hD hp hj

/-- Coordinates from the two physical lanes cannot collide under commutation. -/
theorem biplexSwap_injective (D t u port other : ℕ) (hD : 0<D) (hp : port<2) (ho : other<2)
    (h : biplexSwap D t port=biplexSwap D u other) : (t,port)=(u,other) := by
  have he := congrArg (fun v : ℕ × ℕ => biplexSwap D v.1 v.2) h
  simpa only [biplexSwap_involutive D t port hD hp,biplexSwap_involutive D u other hD ho] using he

end Casper.FFT
