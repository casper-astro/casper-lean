/- Actual timed multiplication and conversion with source-selected stage ROM coefficients. -/
import CasperLean.Blocks.TwiddleGeneralTableExpand

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Current source-reachable stock table domain. Latencies, input formats,
implementation and async mode remain arbitrary within the original generator's legality. -/
structure TwiddleGeneralTableDomain (p : TwiddleP) (stage : ℕ) : Prop where
  stage_lower : 3 ≤ stage
  stage_upper : stage ≤ p.FFTSize
  inputs_pos : 0<p.nInputs
  input_width_pos : 0<p.inputBitWidth
  input_bp : p.binPtIn ≤ p.inputBitWidth
  fanout_pos : 0<p.maxFanout
  coeff_width : p.coeffBitWidth=18
  coeff_limit : p.coeffsBitLimit=8
  sharing : p.coeffSharing=true
  decimation : p.coeffDecimation=true
  fixed_point : p.floatingPoint=false

def tgTableCoefficient (p : TwiddleP) (stage : ℕ) (rst en : ℕ → Bool) (t : ℕ) : TV :=
  coeffGenStageDefaultValue (twiddleGeneralCoeffParams p) stage rst en t

def tgTableProduct (p : TwiddleP) (stage : ℕ) (b : ℕ → TV) (rst en : ℕ → Bool) (t : ℕ) : TV :=
  busMultTwiddleOutput (twiddleGeneralMultCfg p) (twiddleGeneralMultLatency p)
    (fun s => (tgTableCoefficient p stage rst en s).bits)
    (delayed (tgTableCoeffLatency p) 0 (fun s => (b s).bits)) t

def tgTableOutput (p : TwiddleP) (stage : ℕ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (rst en : ℕ → Bool) (t : ℕ) : TV :=
  busConvertOutput (busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
    (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o)
    p.convLatency (fun s => (tgTableProduct p stage b rst en s).bits) t

 theorem tgTableCoefficient_eq (p : TwiddleP) (stage : ℕ) (rst en : ℕ → Bool) (t : ℕ) :
    tgTableCoefficient p stage rst en t=
      ⟨{w:=2*p.coeffBitWidth},(tgTableCoefficient p stage rst en t).bits⟩ := by
  have ht := coeffGenStageDefaultValue_ty (twiddleGeneralCoeffParams p) stage rst en t
  cases h : tgTableCoefficient p stage rst en t with
  | mk ty bits =>
    change (tgTableCoefficient p stage rst en t).ty=_ at ht
    simp only [h] at ht
    cases ht
    rfl

/-- The real scalar-fanout multiplier consumes the current actual coefficient
and the independently ROM-delayed B data. -/
theorem tgMultTable_value (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    (tgAt (tgMult (tgTableStageContext p stage plan q o) ins T) T 0)[t]?.getD none=
      some (tgTableProduct p stage b rst en t) := by
  let c := tgTableStageContext p stage plan q o
  let src := #[tgAt (tgCoeff c ins T) T 0,tgAt (tgExpand c ins T) T 0,tgAt (tgExpand c ins T) T 1]
  have hc : 0<p.coeffBitWidth := by rw [d.coeff_width]; omega
  have hv : (twiddleGeneralMultCfg p).Valid := ⟨d.inputs_pos,d.input_width_pos,hc,d.input_bp,d.fanout_pos⟩
  have hA : ∀ s ≤ T, (src[0]?.bind (·[s]?)).getD none=
      some ⟨{w:=2*p.coeffBitWidth},(tgTableCoefficient p stage rst en s).bits⟩ := by
    intro s hs
    have h := tgCoeffTable_value p stage d.stage_lower d.stage_upper d.coeff_width d.coeff_limit
      d.sharing d.decimation plan hp q o ins T s a b rst en hs H
    change (tgAt (tgCoeff c ins T) T 0)[s]?.getD none=some (tgTableCoefficient p stage rst en s) at h
    rw [tgTableCoefficient_eq] at h
    exact h
  have hB : ∀ s ≤ T, (src[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=tgDataWidth p},delayed (tgTableCoeffLatency p) 0 (fun u => (b u).bits) s⟩ := by
    intro s hs
    exact (tgExpandTable_value p stage d.stage_lower d.stage_upper plan hp storage q o
      d.inputs_pos d.input_width_pos ins T s a b rst en hs H).1
  have hfit : ∀ s ≤ T, (tgTableCoefficient p stage rst en s).bits<2^(2*(twiddleGeneralMultCfg p).cw) := by
    intro s _
    exact coeffGenStageDefaultValue_bits_lt (twiddleGeneralCoeffParams p) stage rst en s
  have h := busMultTwiddle_sem_value (twiddleGeneralMultCfg p) (twiddleGeneralMultLatency p)
    true (twiddleGeneralMultImpl p) hv 64 T t src {w:=2*p.coeffBitWidth} {w:=tgDataWidth p}
    (fun s => (tgTableCoefficient p stage rst en s).bits)
    (delayed (tgTableCoeffLatency p) 0 (fun s => (b s).bits)) ht rfl
    (by simp [tgDataWidth,twiddleGeneralMultCfg]) hfit hA hB
  rw [busMultTwiddle_sem _ _ true _ hv] at h
  rw [tgMult_sample c ins T 0 t (by omega)]
  exact h

/-- Independent sideband follows the source multiplier's ordinary delay. -/
theorem tgMultTable_misc (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    (tgAt (tgMult (tgTableStageContext p stage plan q o) ins T) T 1)[t]?.getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed (tgTableCoeffLatency p+p.multLatency+p.addLatency) 0
        (tgTableSide p a rst en) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  let src := #[tgAt (tgCoeff c ins T) T 0,tgAt (tgExpand c ins T) T 0,tgAt (tgExpand c ins T) T 1]
  have hc : 0<p.coeffBitWidth := by rw [d.coeff_width]; omega
  have hv : (twiddleGeneralMultCfg p).Valid := ⟨d.inputs_pos,d.input_width_pos,hc,d.input_bp,d.fanout_pos⟩
  have hsrc : ∀ s ≤ T, (src[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed (tgTableCoeffLatency p) 0 (tgTableSide p a rst en) s⟩ := by
    intro s hs
    exact (tgExpandTable_value p stage d.stage_lower d.stage_upper plan hp storage q o
      d.inputs_pos d.input_width_pos ins T s a b rst en hs H).2
  have h := busMultTwiddle_sem_misc_value (twiddleGeneralMultCfg p) (twiddleGeneralMultLatency p)
    (twiddleGeneralMultImpl p) hv 64 T t src {w:=(tgSideWidths p).sum}
    (delayed (tgTableCoeffLatency p) 0 (tgTableSide p a rst en)) ht hsrc
  rw [busMultTwiddle_sem _ _ true _ hv] at h
  rw [tgMult_sample c ins T 1 t (by omega)]
  change ((c.mult src T)[1]?.bind (·[t]?)).getD none=
    some ⟨{w:=(tgSideWidths p).sum},delayed (p.multLatency+p.addLatency) 0
      (delayed (tgTableCoeffLatency p) 0 (tgTableSide p a rst en)) t⟩ at h
  simpa only [delayed_delayed,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem tgTableProduct_ty (p : TwiddleP) (stage : ℕ) (b : ℕ → TV) (rst en : ℕ → Bool) (t : ℕ) :
    (tgTableProduct p stage b rst en t).ty={w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)} := by
  have hw := busMultComplexOutput_width (twiddleGeneralMultCfg p).lanes (twiddleGeneralMultLatency p)
    (fun s => replicatedBits (twiddleGeneralMultCfg p).n (2*(twiddleGeneralMultCfg p).cw)
      ((tgTableCoefficient p stage rst en s).bits))
    (delayed (tgTableCoeffLatency p) 0 (fun s => (b s).bits)) t
  have hw' : (tgTableProduct p stage b rst en t).ty.w=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1) := by
    simpa [tgTableProduct,busMultTwiddleOutput,busMultTwiddleOutput_widths,
      BusMultTwiddleCfg.outputWidths,twiddleGeneralMultCfg,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hw
  have hty : (tgTableProduct p stage b rst en t).ty={w:=(tgTableProduct p stage b rst en t).ty.w} := by rfl
  rw [hty,hw']

/-- Actual configured requantization of the timed product, including startup. -/
theorem tgConvertTable_value (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    (tgAt (tgConvert (tgTableStageContext p stage plan q o) ins T) T 0)[t]?.getD none=
      some (tgTableOutput p stage q o b rst en t) := by
  let c := tgTableStageContext p stage plan q o
  let src := #[tgAt (tgMult c ins T) T 0,tgAt (tgMult c ins T) T 1]
  have hx : ∀ s ≤ T, (src[0]?.bind (·[s]?)).getD none=
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)},(tgTableProduct p stage b rst en s).bits⟩ := by
    intro s hs
    have h := tgMultTable_value p stage d plan hp storage q o ins T s a b rst en hs H
    have he : tgTableProduct p stage b rst en s=
        ⟨{w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)},(tgTableProduct p stage b rst en s).bits⟩ := by
      cases hval : tgTableProduct p stage b rst en s with
      | mk ty bits =>
        have hty := tgTableProduct_ty p stage b rst en s
        simp only [hval] at hty
        cases hty
        rfl
    rw [he] at h
    exact h
  have hbi : p.binPtIn+p.coeffBitWidth-1 ≤ ((p.inputBitWidth+p.coeffBitWidth+1 : ℕ) : ℤ) := by have hh:=d.input_bp; omega
  have hbo : p.binPtIn ≤ ((p.inputBitWidth+1 : ℕ) : ℤ) := by have hh:=d.input_bp; omega
  have h := busConvertTwiddle_sem_value p.nInputs p.inputBitWidth p.coeffBitWidth d.inputs_pos p.binPtIn hbi hbo
    q o p.convLatency 64 T t src {w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)}
    (fun s => (tgTableProduct p stage b rst en s).bits) ht rfl hx
  rw [busConvertTwiddle_sem p.nInputs p.inputBitWidth p.coeffBitWidth d.inputs_pos] at h
  rw [tgConvert_sample c ins T 0 t (by omega)]
  exact h

/-- Full ordinary sideband latency through coefficient, multiplier, and converter. -/
theorem tgConvertTable_misc (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    (tgAt (tgConvert (tgTableStageContext p stage plan q o) ins T) T 1)[t]?.getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed
        (tgTableCoeffLatency p+p.multLatency+p.addLatency+p.convLatency) 0 (tgTableSide p a rst en) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  let src := #[tgAt (tgMult c ins T) T 0,tgAt (tgMult c ins T) T 1]
  have hx : ∀ s ≤ T, (src[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed (tgTableCoeffLatency p+p.multLatency+p.addLatency) 0 (tgTableSide p a rst en) s⟩ := by
    intro s hs
    exact tgMultTable_misc p stage d plan hp storage q o ins T s a b rst en hs H
  have h := busConvertTwiddle_sem_misc_value p.nInputs p.inputBitWidth p.coeffBitWidth d.inputs_pos p.binPtIn
    q o p.convLatency 64 T t src {w:=(tgSideWidths p).sum}
    (delayed (tgTableCoeffLatency p+p.multLatency+p.addLatency) 0 (tgTableSide p a rst en)) ht hx
  rw [busConvertTwiddle_sem p.nInputs p.inputBitWidth p.coeffBitWidth d.inputs_pos] at h
  rw [tgConvert_sample c ins T 1 t (by omega)]
  simpa [c,src,tgTableStageContext,twiddleGeneralTableContext,twiddleGeneralTableStageP,
    delayed_delayed,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

end Casper.Blocks
