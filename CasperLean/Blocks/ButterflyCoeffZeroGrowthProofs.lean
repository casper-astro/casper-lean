/- The coefficient-zero butterfly's actual delayed twiddle feeds the shared
bitgrowth arithmetic and physical output pipeline. -/
import CasperLean.Blocks.ButterflyGrowthValues
import CasperLean.Blocks.ButterflyTwiddleInputs
import CasperLean.Blocks.TwiddleCoeffZeroProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

abbrev butterflyCoeffZeroTwSem (p : ButterflyP) :
    Array (Array (Option TV)) → ℕ → Array (Array (Option TV)) :=
  fun ins T => twiddleCoeff0Streams (butterflyTwiddleParams p) ins T

def butterflyCoeffZeroDelay (p : ButterflyP) : ℕ :=
  (butterflyTwiddleParams p).latencyS

def butterflyCoeffZeroDelayed (p : ButterflyP) (x : ℕ → ℕ) : ℕ → ℕ :=
  delayed (butterflyCoeffZeroDelay p) 0 x

def butterflyCoeffZeroGrowthLatency (p : ButterflyP) : ℕ :=
  butterflyCoeffZeroDelay p + butterflyPassAddL p + p.convLatency

theorem butterflyCoeffZeroDelay_eq (p : ButterflyP) :
    butterflyCoeffZeroDelay p =
      1+p.multLatency+butterflyPassAddL p+p.convLatency := by
  simp [butterflyCoeffZeroDelay,butterflyTwiddleParams,TwiddleP.latencyS,
    butterflyPassAddL]

theorem butterflyCoeffZeroGrowthLatency_eq (p : ButterflyP) :
    butterflyCoeffZeroGrowthLatency p =
      1+p.multLatency+2*butterflyPassAddL p+2*p.convLatency := by
  rw [butterflyCoeffZeroGrowthLatency,butterflyCoeffZeroDelay_eq]
  omega

theorem butterflyCoeffZeroGrowthLatency_sync (p : ButterflyP)
    (hg : p.bitgrowth=true) :
    butterflyCoeffZeroGrowthLatency p =
      butterflyCoeffZeroDelay p+butterflySyncLatency p := by
  simp [butterflyCoeffZeroGrowthLatency,butterflySyncLatency,
    butterflyPassAddL,hg,Nat.add_assoc]

theorem butterflyCoeffZero_subSem (p : ButterflyP) (hc : p.coeffs=[0])
    (hb : p.biplex=false) (hn : 0<p.nInputs) :
    subSem (twiddle p.twiddleType (butterflyTwiddleParams p)) =
      .ok (butterflyCoeffZeroTwSem p) := by
  have htype : p.twiddleType="twiddle_coeff_0" := by
    simp [ButterflyP.twiddleType,hc,hb]
  rw [htype]
  exact twiddleCoeff0_subSem (butterflyTwiddleParams p)
    (by simpa [butterflyTwiddleParams] using hn)

/-- The actual coefficient-zero child keeps type, gates on current presence,
and delays each of its three physical inputs by its source latency. -/
theorem butterflyCoeffZeroTwiddle_sample (p : ButterflyP) (ha : p.async=false)
    (q o : ℤ) (ins : Array (Array (Option TV))) (T t k : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (hk : k<3) (ht : t≤T)
    (hx : ∀ s≤T, (ins[k]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((butterflyRunTwiddle p q o (butterflyCoeffZeroTwSem p) ins T)[k]?.bind
      (·[t]?)).getD none = some ⟨ty,butterflyCoeffZeroDelayed p x t⟩ := by
  rw [butterflyRunTwiddle_sample p q o (butterflyCoeffZeroTwSem p) ins T k t hk]
  have hnorm : ∀ s≤T,
      ((butterflyTwiddleInputs ins T)[k]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩ := by
    intro s hs
    rw [butterflyTwiddleInputs_sample ins T k s hk hs]
    exact hx s hs
  have h := twiddleCoeff0Stream_value (butterflyTwiddleParams p)
    (butterflyTwiddleInputs ins T) T k t ty x ht hnorm
  have hasync : (butterflyTwiddleParams p).async = false := by
    simpa [butterflyTwiddleParams] using ha
  interval_cases k <;>
    simpa [butterflyCoeffZeroTwSem,twiddleCoeff0Streams,hasync,
      butterflyCoeffZeroDelayed,butterflyCoeffZeroDelay] using h

/-- Concrete finite-prefix certificate for the actual delayed child. -/
theorem butterflyCoeffZeroPrefix (p : ButterflyP) (ha : p.async=false)
    (hc : p.coeffs=[0]) (hb : p.biplex=false) (q o : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w=2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w=2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ButterflyTwiddlePrefix p q o (butterflyCoeffZeroTwSem p) ins T tyA tyB
      (butterflyCoeffZeroDelayed p x) (butterflyCoeffZeroDelayed p y) := by
  have hbw : butterflyArithmeticBWidth p = p.inputBitWidth := by
    simp [butterflyArithmeticBWidth,ButterflyP.twiddleType,hc,hb]
  refine ⟨hwA, ?_, ?_, ?_⟩
  · simpa [hbw] using hwB
  · intro s hs
    exact butterflyCoeffZeroTwiddle_sample p ha q o ins T s 0 tyA x (by omega) hs hx
  · intro s hs
    exact butterflyCoeffZeroTwiddle_sample p ha q o ins T s 1 tyB y (by omega) hs hy

/-- Exact generated parent data in each physical half. The numeric source
signals first pass through the real coefficient-zero delay. -/
theorem butterflyCoeffZeroGrowth_sem_data (p : ButterflyP) (ha : p.async=false)
    (hc : p.coeffs=[0]) (hb : p.biplex=false) (hg : p.bitgrowth=true)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (hf : 0<p.FFTSize)
    (q : BusConvertQuant) (o : Ovf)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyGrowthLane p q o).overflowCode)
    (fuel T t k : ℕ) (ins : Array (Array (Option TV)))
    (tyA tyB : Ty) (x y : ℕ → ℕ) (ht : t≤T) (hk : k<2)
    (hwA : tyA.w=2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w=2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨tyA,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
          (butterflyGrowthData p q o (butterflyCoeffZeroDelayed p x)
            (butterflyCoeffZeroDelayed p y) t).bits k⟩ := by
  have htt : p.twiddleType ≠ "twiddle_coeff_1" := by
    simp [ButterflyP.twiddleType,hc,hb]
  have htw := butterflyCoeffZero_subSem p hc hb hn
  exact butterflyGrowth_sem_data_value p ha hg hn hw hbp (by omega) htt q o
    (butterflyCoeffZeroTwSem p) htw hq ho fuel T t ins tyA tyB
    (butterflyCoeffZeroDelayed p x) (butterflyCoeffZeroDelayed p y)
    (butterflyCoeffZeroPrefix p ha hc hb q.code _ ins T tyA tyB x y
      hwA hwB hx hy) ht k hk

theorem butterflyCoeffZeroGrowthFlags_zero (p : ButterflyP)
    (hc : p.coeffs=[0]) (hb : p.biplex=false)
    (q : BusConvertQuant) (o : Ovf) (x y : ℕ → ℕ) (t : ℕ) :
    butterflyGrowthFlags p q o x y t = ⟨{w:=4*p.nInputs},0⟩ := by
  have hbw : butterflyArithmeticBWidth p=p.inputBitWidth := by
    simp [butterflyArithmeticBWidth,ButterflyP.twiddleType,hc,hb]
  simpa [butterflyGrowthFlags,butterflyGrowthLanes,hbw] using
    butterflyPassConvertFlags_zero p q o (butterflyArithmeticConcat p x y) t

/-- The generated stock flag port is zero: the zero-coefficient branch keeps
the arithmetic width and binary point through the growth converter. -/
theorem butterflyCoeffZeroGrowth_sem_flags_zero (p : ButterflyP) (ha : p.async=false)
    (hc : p.coeffs=[0]) (hb : p.biplex=false) (hg : p.bitgrowth=true)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : p.binPtIn≤p.inputBitWidth) (hf : 0<p.FFTSize)
    (q : BusConvertQuant) (o : Ovf)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyGrowthLane p q o).overflowCode)
    (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (tyA tyB : Ty) (x y : ℕ → ℕ) (ht : t≤T)
    (hwA : tyA.w=2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w=2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨tyA,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[2]?.bind (·[t]?)).getD none =
      some (⟨{w:=p.nInputs},0⟩ : TV) := by
  have htt : p.twiddleType ≠ "twiddle_coeff_1" := by
    simp [ButterflyP.twiddleType,hc,hb]
  have htw := butterflyCoeffZero_subSem p hc hb hn
  apply butterfly_sem_flags_zero p ha hn (by omega) htt
    (butterflyCoeffZeroTwSem p) htw q.code
    (butterflyGrowthLane p q o).overflowCode hq ho fuel T t ins ht
  intro s hs
  have H := butterflyCoeffZeroPrefix p ha hc hb q.code
    (butterflyGrowthLane p q o).overflowCode ins T tyA tyB x y hwA hwB hx hy
  have h := (butterflyGrowthConvert_values p hg hn hw hbp q o
    (butterflyCoeffZeroTwSem p) ins T s tyA tyB
    (butterflyCoeffZeroDelayed p x) (butterflyCoeffZeroDelayed p y) H hs).2
  rw [h,butterflyCoeffZeroGrowthFlags_zero p hc hb]

/-- Actual child sync delay followed by the parent source sync register. -/
theorem butterflyCoeffZeroGrowth_sem_sync (p : ButterflyP) (ha : p.async=false)
    (hc : p.coeffs=[0]) (hb : p.biplex=false)
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize)
    (q : BusConvertQuant) (o : Ovf)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyGrowthLane p q o).overflowCode)
    (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (tySync : Ty) (sync : ℕ → ℕ) (ht : t≤T)
    (hsync : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨tySync,sync s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨tySync,delayed (butterflyCoeffZeroDelay p+butterflySyncLatency p)
        0 sync t⟩ := by
  have htt : p.twiddleType ≠ "twiddle_coeff_1" := by
    simp [ButterflyP.twiddleType,hc,hb]
  have htw := butterflyCoeffZero_subSem p hc hb hn
  have hs : ∀ s≤T,
      ((butterflyRunTwiddle p q.code (butterflyGrowthLane p q o).overflowCode
        (butterflyCoeffZeroTwSem p) ins T)[2]?.bind (·[s]?)).getD none =
      some ⟨tySync,butterflyCoeffZeroDelayed p sync s⟩ := by
    intro s hst
    exact butterflyCoeffZeroTwiddle_sample p ha q.code
      (butterflyGrowthLane p q o).overflowCode ins T s 2 tySync sync
      (by omega) hst hsync
  have h := butterfly_sem_sync_value p ha hn (by omega) htt
    (butterflyCoeffZeroTwSem p) htw q.code
    (butterflyGrowthLane p q o).overflowCode hq ho fuel T t ins ht
    tySync (butterflyCoeffZeroDelayed p sync) hs
  rw [h]
  simp only [butterflyCoeffZeroDelayed,delayed_delayed]
  congr 1
  simp [Nat.add_comm]

theorem butterflyCoeffZeroGrowth_sem_sync_startup (p : ButterflyP)
    (ha : p.async=false) (hc : p.coeffs=[0]) (hb : p.biplex=false)
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize)
    (q : BusConvertQuant) (o : Ovf)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyGrowthLane p q o).overflowCode)
    (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (tySync : Ty) (sync : ℕ → ℕ) (ht : t≤T)
    (hstart : t < butterflyCoeffZeroDelay p+butterflySyncLatency p)
    (hsync : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨tySync,sync s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨tySync,0⟩ := by
  rw [butterflyCoeffZeroGrowth_sem_sync p ha hc hb hn hf q o hq ho
    fuel T t ins tySync sync ht hsync]
  simp [delayed,show ¬ butterflyCoeffZeroDelay p+butterflySyncLatency p≤t by omega]

theorem butterflyCoeffZeroGrowth_sem_sync_after (p : ButterflyP)
    (ha : p.async=false) (hc : p.coeffs=[0]) (hb : p.biplex=false)
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize)
    (q : BusConvertQuant) (o : Ovf)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyGrowthLane p q o).overflowCode)
    (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (tySync : Ty) (sync : ℕ → ℕ) (ht : t≤T)
    (hafter : butterflyCoeffZeroDelay p+butterflySyncLatency p≤t)
    (hsync : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨tySync,sync s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨tySync,sync (t-(butterflyCoeffZeroDelay p+butterflySyncLatency p))⟩ := by
  rw [butterflyCoeffZeroGrowth_sem_sync p ha hc hb hn hf q o hq ho
    fuel T t ins tySync sync ht hsync]
  simp [delayed,hafter]

/-- The optimized `out` interface uses the same four physical ports as the
actual generated coefficient-zero graph. -/
theorem butterflyCoeffZero_out (p : ButterflyP) (ha : p.async=false)
    (hc : p.coeffs=[0]) (hb : p.biplex=false)
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize)
    (q : BusConvertQuant) (o : Ovf)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyGrowthLane p q o).overflowCode)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    nl.out inp fuel port t =
      ((Netlist.sem fuel (butterfly p) (butterflyRunOutInputs inp t) t)[port-1]?.bind
        (·[t]?)).getD none := by
  have hg := butterfly_coeff0_generate p ha hn hf hc hb q.code
    (butterflyGrowthLane p q o).overflowCode hq ho
  rw [butterflyRaw_clean] at hg
  rw [hg] at hgen
  cases Except.ok.inj hgen
  rw [butterflyRaw_out p q.code (butterflyGrowthLane p q o).overflowCode
    (butterflyCoeffZeroTwSem p) inp fuel port t]
  have htt : p.twiddleType ≠ "twiddle_coeff_1" := by
    simp [ButterflyP.twiddleType,hc,hb]
  rw [butterfly_sem_resolved p ha (by omega) (by omega) htt
    (butterflyCoeffZeroTwSem p) (butterflyCoeffZero_subSem p hc hb hn)
    q.code (butterflyGrowthLane p q o).overflowCode hq ho]

private theorem bcz_out_input (inp : ℕ → ℕ → Option TV) (T s k : ℕ)
    (hk : k<4) (hs : s≤T) :
    ((butterflyRunOutInputs inp T)[k]?.bind (·[s]?)).getD none = inp (k+1) s := by
  simp [butterflyRunOutInputs,hk,show s<T+1 by omega]

/-- Direct generated `out` value for either bitgrowth data port. -/
theorem butterflyCoeffZeroGrowth_out_data (p : ButterflyP) (ha : p.async=false)
    (hc : p.coeffs=[0]) (hb : p.biplex=false) (hg : p.bitgrowth=true)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : 0≤p.binPtIn ∧ p.binPtIn≤p.inputBitWidth) (hf : 0<p.FFTSize)
    (q : BusConvertQuant) (o : Ovf)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyGrowthLane p q o).overflowCode)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t k : ℕ) (hk : k<2)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w=2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w=2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s≤t, inp 1 s=some ⟨tyA,x s⟩)
    (hy : ∀ s≤t, inp 2 s=some ⟨tyB,y s⟩) :
    nl.out inp fuel (k+1) t =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},
        field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
          (butterflyGrowthData p q o (butterflyCoeffZeroDelayed p x)
            (butterflyCoeffZeroDelayed p y) t).bits k⟩ := by
  rw [butterflyCoeffZero_out p ha hc hb hn hf q o hq ho nl hgen inp fuel (k+1) t]
  simp only [Nat.add_sub_cancel_right]
  apply butterflyCoeffZeroGrowth_sem_data p ha hc hb hg hn hw hbp.2 hf q o hq ho
    fuel t t k (butterflyRunOutInputs inp t) tyA tyB x y (by omega) hk hwA hwB
  · intro s hs
    rw [bcz_out_input inp t s 0 (by omega) hs]
    exact hx s hs
  · intro s hs
    rw [bcz_out_input inp t s 1 (by omega) hs]
    exact hy s hs

theorem butterflyCoeffZeroGrowth_out_flags_zero (p : ButterflyP) (ha : p.async=false)
    (hc : p.coeffs=[0]) (hb : p.biplex=false) (hg : p.bitgrowth=true)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
    (hbp : 0≤p.binPtIn ∧ p.binPtIn≤p.inputBitWidth) (hf : 0<p.FFTSize)
    (q : BusConvertQuant) (o : Ovf)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyGrowthLane p q o).overflowCode)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w=2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w=2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s≤t, inp 1 s=some ⟨tyA,x s⟩)
    (hy : ∀ s≤t, inp 2 s=some ⟨tyB,y s⟩) :
    nl.out inp fuel 3 t = some (⟨{w:=p.nInputs},0⟩ : TV) := by
  rw [butterflyCoeffZero_out p ha hc hb hn hf q o hq ho nl hgen inp fuel 3 t]
  change ((Netlist.sem fuel (butterfly p) (butterflyRunOutInputs inp t) t)[2]?.bind
    (·[t]?)).getD none = _
  apply butterflyCoeffZeroGrowth_sem_flags_zero p ha hc hb hg hn hw hbp.2 hf q o hq ho
    fuel t t (butterflyRunOutInputs inp t) tyA tyB x y (by omega) hwA hwB
  · intro s hs
    rw [bcz_out_input inp t s 0 (by omega) hs]
    exact hx s hs
  · intro s hs
    rw [bcz_out_input inp t s 1 (by omega) hs]
    exact hy s hs

theorem butterflyCoeffZeroGrowth_out_sync (p : ButterflyP) (ha : p.async=false)
    (hc : p.coeffs=[0]) (hb : p.biplex=false)
    (hn : 0<p.nInputs) (hf : 0<p.FFTSize)
    (q : BusConvertQuant) (o : Ovf)
    (hq : butterflyQuantCode p.quantization=.ok q.code)
    (ho : butterflyOverflowCode p.overflow=.ok (butterflyGrowthLane p q o).overflowCode)
    (nl : Netlist BF) (hgen : butterfly p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (tySync : Ty) (sync : ℕ → ℕ)
    (hsync : ∀ s≤t, inp 3 s=some ⟨tySync,sync s⟩) :
    nl.out inp fuel 4 t =
      some ⟨tySync,delayed (butterflyCoeffZeroDelay p+butterflySyncLatency p)
        0 sync t⟩ := by
  rw [butterflyCoeffZero_out p ha hc hb hn hf q o hq ho nl hgen inp fuel 4 t]
  change ((Netlist.sem fuel (butterfly p) (butterflyRunOutInputs inp t) t)[3]?.bind
    (·[t]?)).getD none = _
  apply butterflyCoeffZeroGrowth_sem_sync p ha hc hb hn hf q o hq ho
    fuel t t (butterflyRunOutInputs inp t) tySync sync (by omega)
  intro s hs
  rw [bcz_out_input inp t s 2 (by omega) hs]
  exact hsync s hs

end Casper.Blocks
