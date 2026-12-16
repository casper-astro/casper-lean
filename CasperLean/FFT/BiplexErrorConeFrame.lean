/- Residual sites of an output stay inside its source FFT frame. -/
import CasperLean.FFT.BiplexScaledCore

namespace Casper.FFT

/-- A source commutator only exchanges a lane bit with the current
`D`-sample time-window bit; it preserves the enclosing `2*D` block. -/
theorem biplexSwap_same_block (D time port : ℕ) (hD : 0<D) (hp : port<2) :
    (biplexSwap D time port).1/(2*D)=time/(2*D) := by
  have hrem : D*port+time%D<2*D := by
    have hm := Nat.mod_lt time hD
    nlinarith
  simp only [biplexSwap]
  rw [show 2*D*(time/(2*D))+D*port+time%D =
    (2*D)*(time/(2*D))+(D*port+time%D) by ring]
  rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt hrem,Nat.add_zero]

/-- Every source commutator predecessor stays within a larger block whose
length is any positive multiple of the commutator's full `2*D` period. -/
theorem biplexSwap_same_multiple (D time port m : ℕ) (hD : 0<D) (hp : port<2) :
    (biplexSwap D time port).1/((2*D)*m)=time/((2*D)*m) := by
  calc
    _ = ((biplexSwap D time port).1/(2*D))/m :=
      (Nat.div_div_eq_div_mul _ _ _).symm
    _ = (time/(2*D))/m := by rw [biplexSwap_same_block D time port hD hp]
    _ = _ := Nat.div_div_eq_div_mul _ _ _

/-- Every residual site influencing one output stays in the output's source
frame. The frame size is `2^s*D` at a cone rooted at stage `s` and depth `D`. -/
theorem biplexResidualCone_same_frame (s D time port k t r : ℕ) (hD : 0<D)
    (hm : (k,t,r)∈biplexResidualCone s D time port) :
    t/(2^s*D)=time/(2^s*D) := by
  induction s generalizing D time port with
  | zero => simp [biplexResidualCone] at hm
  | succ s ih =>
    simp only [biplexResidualCone,Finset.mem_union,Finset.mem_singleton,Prod.mk.injEq] at hm
    have hp : 2^(s+1)*D=(2*D)*2^s := by rw [pow_succ]; ring
    rcases hm with (⟨rfl,rfl,rfl⟩ | ha) | hb
    · rfl
    · have hh := ih (2*D) _ _ (by omega) ha
      rw [show 2^s*(2*D)=2^(s+1)*D by rw [pow_succ]; ring] at hh
      rw [hh,hp]
      exact biplexSwap_same_multiple D time 0 (2^s) hD (by omega)
    · have hh := ih (2*D) _ _ (by omega) hb
      rw [show 2^s*(2*D)=2^(s+1)*D by rw [pow_succ]; ring] at hh
      rw [hh,hp]
      exact biplexSwap_same_multiple D time 1 (2^s) hD (by omega)

/-- For a valid output bin, all contributing local residuals have a valid
stage and lane and lie within the same finite input-frame index interval. -/
theorem biplexResidualCone_frame_bounds (s frame pol time port k t r : ℕ)
    (hl : pol<2) (ht : time<2^s) (hp : port<2)
    (hm : (k,t,r)∈biplexResidualCone (s+1) 1
      (2^(s+1)*frame+2^s*pol+time) port) :
    1 ≤ k ∧ k ≤ (s+1) ∧ 2^(s+1)*frame ≤ t ∧
      t < 2^(s+1)*(frame+1) ∧ r < 2 := by
  have hvalid := biplexResidualCone_bounds (s+1) 1 _ port k t r hp hm
  have hwithin : 2^s*pol+time<2^(s+1) := by
    have hpos : 0<2^s := by positivity
    rw [pow_succ]
    nlinarith
  have hq : (2^(s+1)*frame+2^s*pol+time)/(2^(s+1))=frame := by
    rw [show 2^(s+1)*frame+2^s*pol+time =
      2^(s+1)*frame+(2^s*pol+time) by ring]
    rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hwithin,Nat.add_zero]
  have hframe := biplexResidualCone_same_frame (s+1) 1 _ port k t r (by omega) hm
  simp only [Nat.mul_one] at hframe
  rw [hq] at hframe
  have hrem := Nat.mod_lt t (show 0<2^(s+1) by positivity)
  have he := Nat.div_add_mod t (2^(s+1))
  rw [hframe] at he
  constructor
  · exact hvalid.1
  constructor
  · exact hvalid.2.1
  constructor
  · omega
  constructor
  · nlinarith
  · exact hvalid.2.2

/-- The gain-weighted DFT error bound follows from local residual estimates
over one finite source frame, with no assumptions about other frames. -/
theorem biplexScaledObserved_dft_error_frame_norm {R : Type*} [NormedCommRing R] [NormOneClass R]
    (s : ℕ) (ω : R) (gain : ℕ → R) (observed : ℕ → ℕ → ℕ → R)
    (frame pol time port : ℕ) (hω : HalfNeg (s+1) ω) (hωnorm : ‖ω‖≤1)
    (hl : pol<2) (ht : time<2^s) (hp : port<2) (γ ε : ℕ → ℝ)
    (hgain : ∀ k, 1 ≤ k → k ≤ s+1 → ‖gain k‖≤γ k)
    (hres : ∀ k t r, 1 ≤ k → k ≤ s+1 → 2^(s+1)*frame ≤ t →
      t < 2^(s+1)*(frame+1) → r<2 →
      ‖biplexScaledObservedResidual (s+1) ω gain observed k t r‖≤ε k) :
    ‖observed (s+1) (2^(s+1)*frame+2^s*pol+time) port -
      biplexGainProduct gain (s+1)*
        dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) pol)
          (biplexOutputBin s time port)‖≤biplexScaledBudget γ ε (s+1) := by
  apply biplexScaledObserved_dft_error_cone_norm s ω gain observed frame pol time port
    hω hωnorm hl ht hp γ ε hgain
  intro k t r hm
  obtain ⟨hk,hk',ht',ht'',hr⟩ :=
    biplexResidualCone_frame_bounds s frame pol time port k t r hl ht hp hm
  exact hres k t r hk hk' ht' ht'' hr

open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- At the actual core-to-unscrambler connection, the source-scaled DFT
bound can be checked using local residual estimates on the one finite frame.
Dynamic shift differences and actual ROM and conversion effects remain in
those explicitly bounded local residuals. -/
theorem fbrUnscrInputs_source_dft_frame_norm (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hd : ∀ j<(fftBiplexCoreParams p).FFTSize,
      fftStageNUsesBram (biplexCoreStageParams (fftBiplexCoreParams p) (j+1))=false)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 lane s frame pol time port : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (hsize : p.FFTSize=s+1) (ω : ℂ) (hω : HalfNeg (s+1) ω) (dynamic : ℕ → Bool)
    (hl : pol<2) (htime : time<2^s) (hp : port<2)
    (hT : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+
      (2^(s+1)*frame+2^s*pol+time)≤T) (ε : ℕ → ℝ)
    (hres : let c := fftBiplexCoreParams p
      let M := biplexLocalObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
      ∀ k t r, 1 ≤ k → k ≤ s+1 → 2^(s+1)*frame ≤ t →
        t < 2^(s+1)*(frame+1) → r<2 →
        ‖biplexScaledObservedResidual (s+1) ω (biplexSourceGain c dynamic) M k t r‖≤ε k) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      ‖biplexDecodeComplex c lane (s+1) word.bits -
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic (s+1))*
          dft (2^(s+1)) ω (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
            (biplexOutputBin s time port)‖≤
              biplexScaledBudget (biplexSourceGainBound c dynamic) ε (s+1) := by
  apply fbrUnscrInputs_source_dft_cone_norm p d hd hc q o hq ho ins T tyShift v shift t0 lane
    s frame pol time port H G hsize ω hω dynamic hl htime hp hT ε
  dsimp only at hres ⊢
  intro k t r hm
  obtain ⟨hk,hk',ht',ht'',hr⟩ :=
    biplexResidualCone_frame_bounds s frame pol time port k t r hl htime hp hm
  exact hres k t r hk hk' ht' ht'' hr

end Casper.FFT
