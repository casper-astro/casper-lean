/- Actual table multiplier and converter driven by the source's raw packed
fields, including unrestricted initialized startup. -/
import CasperLean.Blocks.FftStageNSyncBramInitTableExpand

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsbTableRawBTV (p : TwiddleP) (a b : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → TV :=
  fun s => ⟨{w:=tgDataWidth p},fsbTableRawB p a b rst s⟩

def fsbTableRawProduct (p : TwiddleP) (stage : ℕ) (a b : ℕ → ℕ)
    (rst : ℕ → Bool) (t : ℕ) : TV :=
  tgTableProduct p stage (fsbTableRawBTV p a b rst) rst (fun _ => false) t

def fsbTableRawOutput (p : TwiddleP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  tgTableOutput p stage q o (fsbTableRawBTV p a b rst) rst (fun _ => false) t

/-- The actual scalar complex multiplier consumes the sliced raw frame, with
the genuine ROM coefficient and no startup-data fit premise. -/
theorem fsbTableRaw_mult_value (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawPrefix p ins T a b rst) (ht : t≤T) :
    (tgAt (tgMult (tgTableStageContext p stage plan q o) ins T) T 0)[t]?.getD none=
      some (fsbTableRawProduct p stage a b rst t) := by
  let c := tgTableStageContext p stage plan q o
  let src := #[tgAt (tgCoeff c ins T) T 0,tgAt (tgExpand c ins T) T 0,tgAt (tgExpand c ins T) T 1]
  have hc : 0<p.coeffBitWidth := by rw [d.coeff_width]; omega
  have hv : (twiddleGeneralMultCfg p).Valid := ⟨d.inputs_pos,d.input_width_pos,hc,d.input_bp,d.fanout_pos⟩
  have hA : ∀ s≤T, (src[0]?.bind (·[s]?)).getD none=
      some ⟨{w:=2*p.coeffBitWidth},(tgTableCoefficient p stage rst (fun _ => false) s).bits⟩ := by
    intro s hs
    have h := fsbTableRaw_coeff_value p ha stage d plan hp q o ins T s a b rst H hs
    rw [tgTableCoefficient_eq] at h
    exact h
  have hB : ∀ s≤T, (src[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=tgDataWidth p},delayed (tgTableCoeffLatency p) 0 (fsbTableRawB p a b rst) s⟩ := by
    intro s hs
    exact (fsbTableRaw_expand p ha stage d plan hp storage q o ins T s a b rst H hs).1
  have hfit : ∀ s≤T, (tgTableCoefficient p stage rst (fun _ => false) s).bits<
      2^(2*(twiddleGeneralMultCfg p).cw) := by
    intro s _
    exact coeffGenStageDefaultValue_bits_lt (twiddleGeneralCoeffParams p) stage rst (fun _ => false) s
  have h := busMultTwiddle_sem_value (twiddleGeneralMultCfg p) (twiddleGeneralMultLatency p)
    true (twiddleGeneralMultImpl p) hv 64 T t src {w:=2*p.coeffBitWidth} {w:=tgDataWidth p}
    (fun s => (tgTableCoefficient p stage rst (fun _ => false) s).bits)
    (delayed (tgTableCoeffLatency p) 0 (fsbTableRawB p a b rst)) ht rfl
    (by simp [tgDataWidth,twiddleGeneralMultCfg]) hfit hA hB
  rw [busMultTwiddle_sem _ _ true _ hv] at h
  rw [tgMult_sample c ins T 0 t (by omega)]
  exact h

/-- Actual multiplier sideband for the same unrestricted packed input. -/
theorem fsbTableRaw_mult_misc (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawPrefix p ins T a b rst) (ht : t≤T) :
    (tgAt (tgMult (tgTableStageContext p stage plan q o) ins T) T 1)[t]?.getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed
        (tgTableCoeffLatency p+p.multLatency+p.addLatency) 0 (fsbTableRawSide p a b rst) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  let src := #[tgAt (tgCoeff c ins T) T 0,tgAt (tgExpand c ins T) T 0,tgAt (tgExpand c ins T) T 1]
  have hc : 0<p.coeffBitWidth := by rw [d.coeff_width]; omega
  have hv : (twiddleGeneralMultCfg p).Valid := ⟨d.inputs_pos,d.input_width_pos,hc,d.input_bp,d.fanout_pos⟩
  have hs : ∀ s≤T, (src[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed (tgTableCoeffLatency p) 0 (fsbTableRawSide p a b rst) s⟩ := by
    intro s hst
    exact (fsbTableRaw_expand p ha stage d plan hp storage q o ins T s a b rst H hst).2
  have h := busMultTwiddle_sem_misc_value (twiddleGeneralMultCfg p) (twiddleGeneralMultLatency p)
    (twiddleGeneralMultImpl p) hv 64 T t src {w:=(tgSideWidths p).sum}
    (delayed (tgTableCoeffLatency p) 0 (fsbTableRawSide p a b rst)) ht hs
  rw [busMultTwiddle_sem _ _ true _ hv] at h
  rw [tgMult_sample c ins T 1 t (by omega)]
  change ((c.mult src T)[1]?.bind (·[t]?)).getD none=
    some ⟨{w:=(tgSideWidths p).sum},delayed (p.multLatency+p.addLatency) 0
      (delayed (tgTableCoeffLatency p) 0 (fsbTableRawSide p a b rst)) t⟩ at h
  simpa only [delayed_delayed,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

/-- The actual converter consumes the raw-frame product at its original width. -/
theorem fsbTableRaw_convert_value (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawPrefix p ins T a b rst) (ht : t≤T) :
    (tgAt (tgConvert (tgTableStageContext p stage plan q o) ins T) T 0)[t]?.getD none=
      some (fsbTableRawOutput p stage q o a b rst t) := by
  let c := tgTableStageContext p stage plan q o
  let src := #[tgAt (tgMult c ins T) T 0,tgAt (tgMult c ins T) T 1]
  have hx : ∀ s≤T, (src[0]?.bind (·[s]?)).getD none=
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)},(fsbTableRawProduct p stage a b rst s).bits⟩ := by
    intro s hs
    have h := fsbTableRaw_mult_value p ha stage d plan hp storage q o ins T s a b rst H hs
    have hty : (fsbTableRawProduct p stage a b rst s).ty={w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)} :=
      tgTableProduct_ty p stage _ rst (fun _ => false) s
    have he : fsbTableRawProduct p stage a b rst s=
        ⟨{w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)},(fsbTableRawProduct p stage a b rst s).bits⟩ := by
      cases hval : fsbTableRawProduct p stage a b rst s with
      | mk ty bits => simp only [hval] at hty; cases hty; rfl
    rw [he] at h
    exact h
  have hbi : p.binPtIn+p.coeffBitWidth-1 ≤ ((p.inputBitWidth+p.coeffBitWidth+1 : ℕ) : ℤ) := by have hh:=d.input_bp; omega
  have hbo : p.binPtIn ≤ ((p.inputBitWidth+1 : ℕ) : ℤ) := by have hh:=d.input_bp; omega
  have h := busConvertTwiddle_sem_value p.nInputs p.inputBitWidth p.coeffBitWidth d.inputs_pos p.binPtIn hbi hbo
    q o p.convLatency 64 T t src {w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)}
    (fun s => (fsbTableRawProduct p stage a b rst s).bits) ht rfl hx
  rw [busConvertTwiddle_sem p.nInputs p.inputBitWidth p.coeffBitWidth d.inputs_pos] at h
  rw [tgConvert_sample c ins T 0 t (by omega)]
  exact h

/-- The original converter's misc output preserves the actual sliced sideband. -/
theorem fsbTableRaw_convert_misc (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawPrefix p ins T a b rst) (ht : t≤T) :
    (tgAt (tgConvert (tgTableStageContext p stage plan q o) ins T) T 1)[t]?.getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed (tgTableLatency p) 0 (fsbTableRawSide p a b rst) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  let src := #[tgAt (tgMult c ins T) T 0,tgAt (tgMult c ins T) T 1]
  have hx : ∀ s≤T, (src[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed
        (tgTableCoeffLatency p+p.multLatency+p.addLatency) 0 (fsbTableRawSide p a b rst) s⟩ := by
    intro s hs
    exact fsbTableRaw_mult_misc p ha stage d plan hp storage q o ins T s a b rst H hs
  have h := busConvertTwiddle_sem_misc_value p.nInputs p.inputBitWidth p.coeffBitWidth d.inputs_pos p.binPtIn
    q o p.convLatency 64 T t src {w:=(tgSideWidths p).sum}
    (delayed (tgTableCoeffLatency p+p.multLatency+p.addLatency) 0 (fsbTableRawSide p a b rst)) ht hx
  rw [busConvertTwiddle_sem p.nInputs p.inputBitWidth p.coeffBitWidth d.inputs_pos] at h
  rw [tgConvert_sample c ins T 1 t (by omega)]
  simpa [c,src,tgTableStageContext,twiddleGeneralTableContext,twiddleGeneralTableStageP,
    tgTableLatency,delayed_delayed,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

end Casper.Blocks
