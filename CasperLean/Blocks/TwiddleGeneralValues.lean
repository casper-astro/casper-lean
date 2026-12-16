/- Finite-prefix execution through the actual general-twiddle multiplier and converter. -/
import CasperLean.Blocks.TwiddleGeneralInputs
import CasperLean.Blocks.BusExpandMixedRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def tgMultMask (p : TwiddleP) : List (String × String) :=
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let cbw : ℤ := p.coeffBitWidth
  let bp := p.binPtIn
  let multImpl := if ¬ p.useHdl ∧ p.useEmbedded then "embedded multiplier core"
    else if ¬ p.useHdl ∧ ¬ p.useEmbedded then "standard core" else "behavioral HDL"
  [("n_bits_a", toString cbw), ("bin_pt_a", toString (cbw - 1)), ("type_a", "1"),
     ("cmplx_a", "on"), ("n_bits_b", mat2str (List.replicate n iw)), ("bin_pt_b", toString bp),
     ("type_b", "1"), ("cmplx_b", "on"), ("n_bits_out", toString (iw + cbw + 1)),
     ("bin_pt_out", "(bin_pt_in+coeff_bit_width-1)"), ("type_out", "1"), ("quantization", "0"),
     ("overflow", "0"), ("floating_point", "off"), ("float_type", "single"), ("exp_width", "8"),
     ("frac_width", "24"), ("multiplier_implementation", multImpl),
     ("mult_latency", toString p.multLatency), ("add_latency", toString p.addLatency),
     ("conv_latency", "0"), ("max_fanout", toString p.maxFanout), ("fan_latency", "0"),
     ("misc", "on")]

def tgConvertMask (p : TwiddleP) (quant ofl : ℤ) : List (String × String) :=
  let iw : ℤ := p.inputBitWidth
  let bp := p.binPtIn
  [("n_bits_in", "repmat(input_bit_width+coeff_bit_width+1, 1, n_inputs)"),
     ("bin_pt_in", "(bin_pt_in+coeff_bit_width-1)"), ("cmplx", "on"),
     ("n_bits_out", toString (iw + 1)), ("bin_pt_out", toString bp),
     ("quantization", toString quant), ("overflow", toString ofl),
     ("csp_latency", toString p.convLatency), ("of", "off"), ("misc", "on")]

 theorem tgMultPrim_eq (c : TwiddleGeneralRunContext) :
    tgMultPrim c = .lib "casper_library_bus/bus_mult" (tgMultMask c.p) 3 2 c.mult := by
  cases ha : c.p.async <;>
    simp [tgMultPrim,tgMultMask,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha]

 theorem tgConvertPrim_eq (c : TwiddleGeneralRunContext) :
    tgConvertPrim c = .lib "casper_library_bus/bus_convert" (tgConvertMask c.p c.quant c.overflow) 2 2 c.convert := by
  cases ha : c.p.async <;>
    simp [tgConvertPrim,tgConvertMask,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha]

theorem tgMult_sample (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T q t : ℕ) (hq : q<2) :
    (tgAt (tgMult c ins T) T q)[t]?.getD none =
      ((c.mult #[tgAt (tgCoeff c ins T) T 0,tgAt (tgExpand c ins T) T 0,
        tgAt (tgExpand c ins T) T 1] T)[q]?.bind (·[t]?)).getD none := by
  rw [tgAt,tgNone,run_sample_default]
  unfold tgMult
  rw [tgMultPrim_eq,run_lib_sample _ _ _ _ _ _ _ _ q t hq]

theorem tgConvert_sample (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T q t : ℕ) (hq : q<2) :
    (tgAt (tgConvert c ins T) T q)[t]?.getD none =
      ((c.convert #[tgAt (tgMult c ins T) T 0,tgAt (tgMult c ins T) T 1] T)[q]?.bind (·[t]?)).getD none := by
  rw [tgAt,tgNone,run_sample_default]
  unfold tgConvert
  rw [tgConvertPrim_eq,run_lib_sample _ _ _ _ _ _ _ _ q t hq]


/-- Present finite input prefix, with the widths and fits required by the source
packer. Original data and control tags may vary from cycle to cycle. -/
structure TwiddleGeneralInputPrefix (p : TwiddleP) (ins : Array TGStream) (T : ℕ)
    (a b s en : ℕ → TV) : Prop where
  aWidth : ∀ u ≤ T, (a u).ty.w = tgDataWidth p
  bWidth : ∀ u ≤ T, (b u).ty.w = tgDataWidth p
  sWidth : ∀ u ≤ T, (s u).ty.w = 1
  eWidth : ∀ u ≤ T, p.async=true → (en u).ty.w = 1
  aFit : ∀ u ≤ T, (a u).bits < 2^(tgDataWidth p)
  bFit : ∀ u ≤ T, (b u).bits < 2^(tgDataWidth p)
  sFit : ∀ u ≤ T, (s u).bits < 2
  eFit : ∀ u ≤ T, p.async=true → (en u).bits < 2
  aPresent : ∀ u ≤ T, (ins[0]?.bind (·[u]?)).getD none = some (a u)
  bPresent : ∀ u ≤ T, (ins[1]?.bind (·[u]?)).getD none = some (b u)
  sPresent : ∀ u ≤ T, (ins[2]?.bind (·[u]?)).getD none = some (s u)
  ePresent : ∀ u ≤ T, p.async=true → (ins[3]?.bind (·[u]?)).getD none = some (en u)

def tgStaticCoefficient (p : TwiddleP) (k : ℤ) : TV :=
  coeffGenStaticValue (twiddleGeneralCoeffParams p) k

def tgStaticSide (p : TwiddleP) (a s en : ℕ → TV) (t : ℕ) : ℕ :=
  tgSideBits p (s t).bits (a t).bits (en t).bits

def tgStaticProduct (p : TwiddleP) (k : ℤ) (b : ℕ → TV) (t : ℕ) : TV :=
  busMultTwiddleOutput (twiddleGeneralMultCfg p) (twiddleGeneralMultLatency p)
    (fun _ => (tgStaticCoefficient p k).bits) (fun u => (b u).bits) t

/-- The actual scalar-fanout multiplier emits its proved timed complex product. -/
theorem tgMultStatic_value (p : TwiddleP) (k : ℤ) (quant : BusConvertQuant) (o : Ovf)
    (hn : 0 < p.nInputs) (hi : 0 < p.inputBitWidth) (hc : 0 < p.coeffBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (hfan : 0 < p.maxFanout)
    (ins : Array TGStream) (T t : ℕ) (a b s en : ℕ → TV) (ht : t≤T)
    (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    (tgAt (tgMult (twiddleGeneralStaticContext p k quant o) ins T) T 0)[t]?.getD none =
      some (tgStaticProduct p k b t) := by
  let c := twiddleGeneralStaticContext p k quant o
  let srcs := #[tgAt (tgCoeff c ins T) T 0,tgAt (tgExpand c ins T) T 0,tgAt (tgExpand c ins T) T 1]
  have hv : (twiddleGeneralMultCfg p).Valid := ⟨hn,hi,hc,hbp,hfan⟩
  have hsrcA : ∀ u≤T, (srcs[0]?.bind (·[u]?)).getD none = some (tgStaticCoefficient p k) := by
    intro u hu
    simpa [srcs,c,tgStaticCoefficient] using tgCoeffStatic_value p k quant o ins T u hu
  have hsrcB : ∀ u≤T, (srcs[1]?.bind (·[u]?)).getD none = some ⟨{w:=tgDataWidth p},(b u).bits⟩ := by
    intro u hu
    have he := tgExpandStatic_value p k quant o hn hi ins T u (a u) (b u) (s u) (en u) hu
      (H.aWidth u hu) (H.bWidth u hu) (H.sWidth u hu) (H.eWidth u hu)
      (H.aPresent u hu) (H.bPresent u hu) (H.sPresent u hu) (H.ePresent u hu)
      (H.aFit u hu) (H.bFit u hu) (H.sFit u hu) (H.eFit u hu)
    simpa [srcs,c] using he.1
  have hfit : ∀ u≤T, (tgStaticCoefficient p k).bits < 2^(2*(twiddleGeneralMultCfg p).cw) := by
    intro u hu
    simpa [tgStaticCoefficient,twiddleGeneralMultCfg,twiddleGeneralCoeffParams] using
      coeffGenStaticValue_fits (twiddleGeneralCoeffParams p) k
  have h := busMultTwiddle_sem_value (twiddleGeneralMultCfg p) (twiddleGeneralMultLatency p)
    true (twiddleGeneralMultImpl p) hv 64 T t srcs (tgStaticCoefficient p k).ty {w:=tgDataWidth p}
    (fun _ => (tgStaticCoefficient p k).bits) (fun u => (b u).bits) ht
    (by simp [tgStaticCoefficient,coeffGenStaticValue,twiddleGeneralMultCfg,twiddleGeneralCoeffParams])
    (by simp [tgDataWidth,twiddleGeneralMultCfg]) hfit hsrcA hsrcB
  rw [busMultTwiddle_sem _ _ true _ hv] at h
  rw [tgMult_sample c ins T 0 t (by omega)]
  simpa [c,srcs,twiddleGeneralStaticContext,tgStaticProduct] using h

/-- The independent packed control/sideband follows the actual multiplier delay. -/
theorem tgMultStatic_misc (p : TwiddleP) (k : ℤ) (quant : BusConvertQuant) (o : Ovf)
    (hn : 0 < p.nInputs) (hi : 0 < p.inputBitWidth) (hc : 0 < p.coeffBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (hfan : 0 < p.maxFanout)
    (ins : Array TGStream) (T t : ℕ) (a b s en : ℕ → TV) (ht : t≤T)
    (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    (tgAt (tgMult (twiddleGeneralStaticContext p k quant o) ins T) T 1)[t]?.getD none =
      some ⟨{w:=(tgSideWidths p).sum},
        delayed (p.multLatency+p.addLatency) 0 (tgStaticSide p a s en) t⟩ := by
  let c := twiddleGeneralStaticContext p k quant o
  let srcs := #[tgAt (tgCoeff c ins T) T 0,tgAt (tgExpand c ins T) T 0,tgAt (tgExpand c ins T) T 1]
  have hv : (twiddleGeneralMultCfg p).Valid := ⟨hn,hi,hc,hbp,hfan⟩
  have hsrc : ∀ u≤T, (srcs[2]?.bind (·[u]?)).getD none =
      some ⟨{w:=(tgSideWidths p).sum},tgStaticSide p a s en u⟩ := by
    intro u hu
    have he := tgExpandStatic_value p k quant o hn hi ins T u (a u) (b u) (s u) (en u) hu
      (H.aWidth u hu) (H.bWidth u hu) (H.sWidth u hu) (H.eWidth u hu)
      (H.aPresent u hu) (H.bPresent u hu) (H.sPresent u hu) (H.ePresent u hu)
      (H.aFit u hu) (H.bFit u hu) (H.sFit u hu) (H.eFit u hu)
    simpa [srcs,c,tgStaticSide] using he.2
  have h := busMultTwiddle_sem_misc_value (twiddleGeneralMultCfg p) (twiddleGeneralMultLatency p)
    (twiddleGeneralMultImpl p) hv 64 T t srcs {w:=(tgSideWidths p).sum} (tgStaticSide p a s en) ht hsrc
  rw [busMultTwiddle_sem _ _ true _ hv] at h
  rw [tgMult_sample c ins T 1 t (by omega)]
  simpa [c,srcs,twiddleGeneralStaticContext,twiddleGeneralMultLatency,BusMultComplexLatency.total] using h


theorem tgStaticProduct_ty (p : TwiddleP) (k : ℤ) (b : ℕ → TV) (t : ℕ) :
    (tgStaticProduct p k b t).ty = {w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)} := by
  have hw := busMultComplexOutput_width (twiddleGeneralMultCfg p).lanes
    (twiddleGeneralMultLatency p)
    (fun u => replicatedBits (twiddleGeneralMultCfg p).n (2*(twiddleGeneralMultCfg p).cw)
      ((tgStaticCoefficient p k).bits)) (fun u => (b u).bits) t
  have hw' : (tgStaticProduct p k b t).ty.w = 2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1) := by
    simpa [tgStaticProduct,busMultTwiddleOutput,busMultTwiddleOutput_widths,
      BusMultTwiddleCfg.outputWidths,twiddleGeneralMultCfg,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hw
  have hty : (tgStaticProduct p k b t).ty = {w:=(tgStaticProduct p k b t).ty.w} := by rfl
  rw [hty,hw']

def tgStaticOutput (p : TwiddleP) (k : ℤ) (quant : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (t : ℕ) : TV :=
  busConvertOutput (busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
    (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true quant o)
    p.convLatency (fun u => (tgStaticProduct p k b u).bits) t

/-- The actual source converter requantizes the actual timed multiplier output. -/
theorem tgConvertStatic_value (p : TwiddleP) (k : ℤ) (quant : BusConvertQuant) (o : Ovf)
    (hn : 0 < p.nInputs) (hi : 0 < p.inputBitWidth) (hc : 0 < p.coeffBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (hfan : 0 < p.maxFanout)
    (ins : Array TGStream) (T t : ℕ) (a b s en : ℕ → TV) (ht : t≤T)
    (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    (tgAt (tgConvert (twiddleGeneralStaticContext p k quant o) ins T) T 0)[t]?.getD none =
      some (tgStaticOutput p k quant o b t) := by
  let c := twiddleGeneralStaticContext p k quant o
  let srcs := #[tgAt (tgMult c ins T) T 0,tgAt (tgMult c ins T) T 1]
  have hx : ∀ u≤T, (srcs[0]?.bind (·[u]?)).getD none =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)},(tgStaticProduct p k b u).bits⟩ := by
    intro u hu
    have h := tgMultStatic_value p k quant o hn hi hc hbp hfan ins T u a b s en hu H
    have hp : tgStaticProduct p k b u =
        ⟨{w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)},(tgStaticProduct p k b u).bits⟩ := by
      cases he : tgStaticProduct p k b u with
      | mk ty bits =>
        have ht := tgStaticProduct_ty p k b u
        simp only [he] at ht
        cases ht
        rfl
    rw [hp] at h
    simpa [srcs,c] using h
  have hbi : p.binPtIn+p.coeffBitWidth-1 ≤ ((p.inputBitWidth+p.coeffBitWidth+1 : ℕ) : ℤ) := by omega
  have hbo : p.binPtIn ≤ ((p.inputBitWidth+1 : ℕ) : ℤ) := by omega
  have h := busConvertTwiddle_sem_value p.nInputs p.inputBitWidth p.coeffBitWidth hn p.binPtIn hbi hbo
    quant o p.convLatency 64 T t srcs {w:=2*p.nInputs*(p.inputBitWidth+p.coeffBitWidth+1)}
    (fun u => (tgStaticProduct p k b u).bits) ht rfl hx
  rw [busConvertTwiddle_sem p.nInputs p.inputBitWidth p.coeffBitWidth hn] at h
  rw [tgConvert_sample c ins T 0 t (by omega)]
  simpa [c,srcs,twiddleGeneralStaticContext,tgStaticOutput] using h

/-- Packed sync/A/enable passes through the actual multiplier and converter delays. -/
theorem tgConvertStatic_misc (p : TwiddleP) (k : ℤ) (quant : BusConvertQuant) (o : Ovf)
    (hn : 0 < p.nInputs) (hi : 0 < p.inputBitWidth) (hc : 0 < p.coeffBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (hfan : 0 < p.maxFanout)
    (ins : Array TGStream) (T t : ℕ) (a b s en : ℕ → TV) (ht : t≤T)
    (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    (tgAt (tgConvert (twiddleGeneralStaticContext p k quant o) ins T) T 1)[t]?.getD none =
      some ⟨{w:=(tgSideWidths p).sum},
        delayed (p.multLatency+p.addLatency+p.convLatency) 0 (tgStaticSide p a s en) t⟩ := by
  let c := twiddleGeneralStaticContext p k quant o
  let srcs := #[tgAt (tgMult c ins T) T 0,tgAt (tgMult c ins T) T 1]
  have hx : ∀ u≤T, (srcs[1]?.bind (·[u]?)).getD none =
      some ⟨{w:=(tgSideWidths p).sum},delayed (p.multLatency+p.addLatency) 0 (tgStaticSide p a s en) u⟩ := by
    intro u hu
    simpa [srcs,c] using tgMultStatic_misc p k quant o hn hi hc hbp hfan ins T u a b s en hu H
  have h := busConvertTwiddle_sem_misc_value p.nInputs p.inputBitWidth p.coeffBitWidth hn p.binPtIn
    quant o p.convLatency 64 T t srcs {w:=(tgSideWidths p).sum}
    (delayed (p.multLatency+p.addLatency) 0 (tgStaticSide p a s en)) ht hx
  rw [busConvertTwiddle_sem p.nInputs p.inputBitWidth p.coeffBitWidth hn] at h
  rw [tgConvert_sample c ins T 1 t (by omega)]
  simpa [c,srcs,twiddleGeneralStaticContext,delayed_delayed,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h


/-- Bit-exact B output of the actual generated hierarchy. It consists of the
source multiplier's timed complex product followed by its configured converter. -/
theorem twiddleGeneralStatic_sem_value (p : TwiddleP) (k : ℤ)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize) (hi : 0 < p.inputBitWidth)
    (hc : 0 < p.coeffBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfan : 0 < p.maxFanout) (hfloat : p.floatingPoint = false) (hk : p.coeffs = [k])
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (override : Option (Array TGStream → ℕ → Array TGStream))
    (fuel T t : ℕ) (ins : Array TGStream) (a b s en : ℕ → TV) (ht : t≤T)
    (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    ((Netlist.sem fuel (twiddleGeneral p override) ins T)[1]?.bind (·[t]?)).getD none =
      some (tgStaticOutput p k q o b t) := by
  rw [twiddleGeneralStatic_sem p k hn hf hi hc hbp hfan hfloat hk q o hq ho override fuel T ins]
  have h := tgConvertStatic_value p k q o hn hi hc hbp hfan ins T t a b s en ht H
  cases ha : p.async <;> simpa [twiddleGeneralRunStreams,twiddleGeneralStaticContext,ha] using h


theorem tgSideBits_fields (p : TwiddleP) (s a en : ℕ) (hs : s<2)
    (ha : a<2^(tgDataWidth p)) (he : p.async=true → en<2) :
    Casper.field (tgSideWidths p) (tgSideBits p s a en) 0 = s ∧
    Casper.field (tgSideWidths p) (tgSideBits p s a en) 1 = a ∧
    (p.async=true → Casper.field (tgSideWidths p) (tgSideBits p s a en) 2 = en) := by
  cases hb : p.async
  · have hf : Casper.Fits [(s,1),(a,tgDataWidth p)] := by simp [Casper.Fits,hs,ha]
    have h0 := Casper.field_concat _ hf 0 (by simp)
    have h1 := Casper.field_concat _ hf 1 (by simp)
    simpa [tgSideWidths,tgSideBits,hb] using And.intro h0 h1
  · have hf : Casper.Fits [(s,1),(a,tgDataWidth p),(en,1)] := by
      simp [Casper.Fits,hs,ha,he hb]
    have h0 := Casper.field_concat _ hf 0 (by simp)
    have h1 := Casper.field_concat _ hf 1 (by simp)
    have h2 := Casper.field_concat _ hf 2 (by simp)
    simpa [tgSideWidths,tgSideBits,hb] using And.intro h0 (And.intro h1 h2)


def tgExpand1Params (p : TwiddleP) : BusExpandP :=
  let dw : ℤ := p.nInputs * (p.inputBitWidth : ℤ) * 2
  let ws : List ℤ := [1,dw] ++ if p.async then [1] else []
  let bps : List ℤ := List.replicate ws.length 0
  let ats : List ℤ := [2,0] ++ if p.async then [2] else []
  ⟨false,0,ws,bps,ats⟩

def tgExpand1Mask (p : TwiddleP) : List (String × String) :=
  let dw : ℤ := p.nInputs * (p.inputBitWidth : ℤ) * 2
  let ws : List ℤ := [1,dw] ++ if p.async then [1] else []
  let bps : List ℤ := List.replicate ws.length 0
  let ats : List ℤ := [2,0] ++ if p.async then [2] else []
  [("mode","divisions of arbitrary size"),
    ("outputNum",toString ((if p.async then 4 else 3 : ℕ)-1)),
    ("outputWidth",mat2str ws),("outputBinaryPt",mat2str bps),("outputArithmeticType",mat2str ats)]

theorem tgExpand1Prim_eq (c : TwiddleGeneralRunContext) :
    tgExpand1Prim c = .lib "casper_library_flow_control/bus_expand" (tgExpand1Mask c.p) 1
      (if c.p.async then 3 else 2) (Netlist.sem 64 (busExpand (tgExpand1Params c.p))) := by
  cases ha : c.p.async <;>
    simp [tgExpand1Prim,tgExpand1Mask,tgExpand1Params,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha]

theorem tgExpand1_sample (c : TwiddleGeneralRunContext) (ins : Array TGStream)
    (T q t : ℕ) (hq : q < if c.p.async then 3 else 2) :
    (tgAt (tgExpand1 c ins T) T q)[t]?.getD none =
      ((Netlist.sem 64 (busExpand (tgExpand1Params c.p))
        #[tgAt (tgConvert c ins T) T 1] T)[q]?.bind (·[t]?)).getD none := by
  rw [tgAt,tgNone,run_sample_default]
  unfold tgExpand1
  rw [tgExpand1Prim_eq,run_lib_sample _ _ _ _ _ _ _ _ q t hq]

def tgExpand1Lanes (p : TwiddleP) : List BusExpandMixedLane :=
  [⟨1,0,.boolean⟩,⟨tgDataWidth p,0,.unsigned⟩] ++ if p.async then [⟨1,0,.boolean⟩] else []

theorem tgExpand1Params_eq (p : TwiddleP) :
    tgExpand1Params p = busExpandMixedParams (tgExpand1Lanes p) := by
  cases ha : p.async <;>
    simp [tgExpand1Params,tgExpand1Lanes,busExpandMixedParams,BusExpandMixedKind.code,
      tgDataWidth,ha,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc]

theorem tgExpand1Lanes_valid (p : TwiddleP) (hn : 0 < p.nInputs) (hi : 0 < p.inputBitWidth) :
    ∀ l ∈ tgExpand1Lanes p, l.Valid := by
  have hd : 0 < tgDataWidth p := by simp only [tgDataWidth]; positivity
  intro l hl
  cases ha : p.async <;> simp [tgExpand1Lanes,ha] at hl
  all_goals rcases hl with rfl | rfl | rfl
  all_goals simp [BusExpandMixedLane.Valid,hd]

/-- The final actual mixed Boolean/arithmetic splitter, before field decoding. -/
theorem tgExpand1Static_value (p : TwiddleP) (k : ℤ) (quant : BusConvertQuant) (o : Ovf)
    (hn : 0 < p.nInputs) (hi : 0 < p.inputBitWidth) (hc : 0 < p.coeffBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (hfan : 0 < p.maxFanout)
    (ins : Array TGStream) (T t r : ℕ) (a b s en : ℕ → TV) (ht : t≤T)
    (hr : r < if p.async then 3 else 2) (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    (tgAt (tgExpand1 (twiddleGeneralStaticContext p k quant o) ins T) T r)[t]?.getD none =
      some ⟨(busExpandMixedLane (tgExpand1Lanes p) r).ty,
        Casper.field (tgSideWidths p)
          (delayed (p.multLatency+p.addLatency+p.convLatency) 0 (tgStaticSide p a s en) t) r⟩ := by
  let c := twiddleGeneralStaticContext p k quant o
  have hq : r < if c.p.async then 3 else 2 := by simpa [c,twiddleGeneralStaticContext] using hr
  rw [tgExpand1_sample c ins T r t hq]
  change ((Netlist.sem 64 (busExpand (tgExpand1Params p)) #[tgAt (tgConvert c ins T) T 1] T)[r]?.bind (·[t]?)).getD none = _
  rw [tgExpand1Params_eq]
  have hr' : r < (tgExpand1Lanes p).length := by cases ha : p.async <;> simp [tgExpand1Lanes,ha] at * <;> omega
  have hk : (busExpandMixedLane (tgExpand1Lanes p) r).kind.kept = true := by
    cases ha : p.async <;> simp [ha] at hr <;> interval_cases r <;>
      simp [tgExpand1Lanes,busExpandMixedLane,BusExpandMixedKind.kept,ha]
  have hport : busExpandMixedPort (tgExpand1Lanes p) r-1 = r := by
    cases ha : p.async <;> simp [ha] at hr <;> interval_cases r <;>
      simp [tgExpand1Lanes,busExpandMixedPort,BusExpandMixedKind.kept,ha]
  have hws : busExpandMixedWidths (tgExpand1Lanes p) = tgSideWidths p := by
    cases ha : p.async <;> simp [busExpandMixedWidths,tgExpand1Lanes,tgSideWidths,ha]
  have hx : (#[tgAt (tgConvert c ins T) T 1][0]?.bind (·[t]?)).getD none =
      some ⟨{w:=(tgSideWidths p).sum},
        delayed (p.multLatency+p.addLatency+p.convLatency) 0 (tgStaticSide p a s en) t⟩ := by
    simpa [c] using tgConvertStatic_misc p k quant o hn hi hc hbp hfan ins T t a b s en ht H
  have h := busExpandMixed_sem_value (tgExpand1Lanes p) (tgExpand1Lanes_valid p hn hi) r hr' hk
    64 T t ht _ ⟨{w:=(tgSideWidths p).sum},
      delayed (p.multLatency+p.addLatency+p.convLatency) 0 (tgStaticSide p a s en) t⟩
    (by simp [hws]) hx
  simpa [hport,hws] using h


theorem tgSideDelayed_fields (p : TwiddleP) (ins : Array TGStream) (T t : ℕ)
    (a b s en : ℕ → TV) (ht : t≤T) (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    let L := p.multLatency+p.addLatency+p.convLatency
    Casper.field (tgSideWidths p) (delayed L 0 (tgStaticSide p a s en) t) 0 =
      delayed L 0 (fun u => (s u).bits) t ∧
    Casper.field (tgSideWidths p) (delayed L 0 (tgStaticSide p a s en) t) 1 =
      delayed L 0 (fun u => (a u).bits) t ∧
    (p.async=true → Casper.field (tgSideWidths p) (delayed L 0 (tgStaticSide p a s en) t) 2 =
      delayed L 0 (fun u => (en u).bits) t) := by
  dsimp only
  by_cases hle : p.multLatency+p.addLatency+p.convLatency ≤ t
  · have hu : t-(p.multLatency+p.addLatency+p.convLatency) ≤ T := by omega
    have hf := tgSideBits_fields p (s _).bits (a _).bits (en _).bits
      (H.sFit _ hu) (H.aFit _ hu) (H.eFit _ hu)
    simpa [delayed,hle,tgStaticSide] using hf
  · simp [delayed,hle,Casper.field]

/-- Actual final mixed splitter restores the delayed A bus and Boolean control. -/
theorem tgExpand1Static_controls (p : TwiddleP) (k : ℤ) (quant : BusConvertQuant) (o : Ovf)
    (hn : 0 < p.nInputs) (hi : 0 < p.inputBitWidth) (hc : 0 < p.coeffBitWidth)
    (hbp : p.binPtIn ≤ p.inputBitWidth) (hfan : 0 < p.maxFanout)
    (ins : Array TGStream) (T t : ℕ) (a b s en : ℕ → TV) (ht : t≤T)
    (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    let c := twiddleGeneralStaticContext p k quant o
    let L := p.multLatency+p.addLatency+p.convLatency
    (tgAt (tgExpand1 c ins T) T 1)[t]?.getD none =
      some ⟨{w:=tgDataWidth p},delayed L 0 (fun u => (a u).bits) t⟩ ∧
    (tgAt (tgExpand1 c ins T) T 0)[t]?.getD none =
      some ⟨{w:=1,bool:=true},delayed L 0 (fun u => (s u).bits) t⟩ ∧
    (p.async=true → (tgAt (tgExpand1 c ins T) T 2)[t]?.getD none =
      some ⟨{w:=1,bool:=true},delayed L 0 (fun u => (en u).bits) t⟩) := by
  dsimp only
  have hf := tgSideDelayed_fields p ins T t a b s en ht H
  have h0 := tgExpand1Static_value p k quant o hn hi hc hbp hfan ins T t 0 a b s en ht
    (by by_cases ha : p.async=true <;> simp [ha]) H
  have h1 := tgExpand1Static_value p k quant o hn hi hc hbp hfan ins T t 1 a b s en ht
    (by by_cases ha : p.async=true <;> simp [ha]) H
  constructor
  · cases ha : p.async <;> simpa [tgExpand1Lanes,busExpandMixedLane,
      BusExpandMixedLane.ty,ha,hf.2.1] using h1
  constructor
  · cases ha : p.async <;> simpa [tgExpand1Lanes,busExpandMixedLane,
      BusExpandMixedLane.ty,ha,hf.1] using h0
  · intro ha
    have h2 := tgExpand1Static_value p k quant o hn hi hc hbp hfan ins T t 2 a b s en ht
      (by simp [ha]) H
    simpa [tgExpand1Lanes,busExpandMixedLane,BusExpandMixedLane.ty,ha,hf.2.2 ha] using h2

/-- Actual A, sync and optional dvalid outputs, with the source's total active
multiplier, adder and converter latency. -/
theorem twiddleGeneralStatic_sem_controls (p : TwiddleP) (k : ℤ)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize) (hi : 0 < p.inputBitWidth)
    (hc : 0 < p.coeffBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfan : 0 < p.maxFanout) (hfloat : p.floatingPoint = false) (hk : p.coeffs = [k])
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (override : Option (Array TGStream → ℕ → Array TGStream))
    (fuel T t : ℕ) (ins : Array TGStream) (a b s en : ℕ → TV) (ht : t≤T)
    (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    let L := p.multLatency+p.addLatency+p.convLatency
    ((Netlist.sem fuel (twiddleGeneral p override) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=tgDataWidth p},delayed L 0 (fun u => (a u).bits) t⟩ ∧
    ((Netlist.sem fuel (twiddleGeneral p override) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},delayed L 0 (fun u => (s u).bits) t⟩ ∧
    (p.async=true → ((Netlist.sem fuel (twiddleGeneral p override) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},delayed L 0 (fun u => (en u).bits) t⟩) := by
  dsimp only
  rw [twiddleGeneralStatic_sem p k hn hf hi hc hbp hfan hfloat hk q o hq ho override fuel T ins]
  have h := tgExpand1Static_controls p k q o hn hi hc hbp hfan ins T t a b s en ht H
  cases ha : p.async <;> simpa [twiddleGeneralRunStreams,twiddleGeneralStaticContext,ha] using h


private theorem tgv_requant_zero (q : Quant) (bi bo : ℤ) : requant q 0 bi bo = 0 := by
  unfold requant
  split_ifs
  · simp
  · simp [Casper.Fixed.round,show (0 : ℤ) < 2^((bi-bo).toNat) by positivity]

private theorem tgv_fit_zero (o : Ovf) (w : ℕ) : fit o true w 0 = 0 := by
  have hp : (0 : ℤ) < 2^(w-1) := by positivity
  cases o with
  | wrap => simp [fit,show ¬(2 : ℤ)^(w-1) ≤ 0 by omega]
  | saturate => simp [fit,lo,hi,min_eq_right (show (0 : ℤ) ≤ 2^(w-1)-1 by omega)]

private theorem tgv_convert_zero (ls : List BusConvertLane) (i : ℕ) :
    busConvertLaneWord ls i 0 = 0 := by
  have hp (w : ℕ) : ¬(2 : ℕ)^(w-1) ≤ 0 := by
    have hz : (0 : ℕ) < 2^(w-1) := by positivity
    exact Nat.not_le_of_gt hz
  simp [busConvertLaneWord,Casper.field,ofBits,hp,tgv_requant_zero,tgv_fit_zero,toBits]

private theorem tgv_concat_zeros (vs : List TV) (hz : ∀ v ∈ vs, v.bits=0) :
    Casper.concat (vs.map fun v => (v.bits,v.ty.w)) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [Casper.concat,hz v (by simp),ih (by intro x hx; exact hz x (by simp [hx]))]

/-- Zero input during multiplier startup remains zero through every converter mode. -/
theorem tgStaticOutput_startup (p : TwiddleP) (k : ℤ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (t : ℕ) (ht : t < p.multLatency+p.addLatency+p.convLatency) :
    tgStaticOutput p k q o b t = ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},0⟩ := by
  let ls := busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
    (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o
  let x := fun u => (tgStaticProduct p k b u).bits
  have hw : (busConvertOutput ls p.convLatency x t).ty.w = 2*p.nInputs*(p.inputBitWidth+1) := by
    have h := busConvertOutput_width ls p.convLatency x t
    simpa [ls,busConvertUniform_output_widths,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have hz : (busConvertOutput ls p.convLatency x t).bits = 0 := by
    by_cases hC : p.convLatency ≤ t
    · have hp : x (t-p.convLatency) = 0 := by
        have hstart : t-p.convLatency < (twiddleGeneralMultLatency p).total := by
          simp [twiddleGeneralMultLatency,BusMultComplexLatency.total]
          omega
        have h := busMultTwiddleOutput_startup (twiddleGeneralMultCfg p) (twiddleGeneralMultLatency p)
          (fun _ => (tgStaticCoefficient p k).bits) (fun u => (b u).bits) (t-p.convLatency) hstart
        simpa [x,tgStaticProduct] using congrArg TV.bits h
      change Casper.concat (((List.range ls.length).map (fun i => busConvertLaneValue ls p.convLatency x t i)).map
        fun v => (v.bits,v.ty.w)) = 0
      apply tgv_concat_zeros
      intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      simp [busConvertLaneValue,delayed,hC,hp,tgv_convert_zero]
    · have hs := busConvertOutput_startup ls p.convLatency x t (by omega)
      simpa using congrArg TV.bits hs
  have hty : (busConvertOutput ls p.convLatency x t).ty =
      {w:=(busConvertOutput ls p.convLatency x t).ty.w} := by rfl
  change busConvertOutput ls p.convLatency x t = _
  cases he : busConvertOutput ls p.convLatency x t with
  | mk ty bits =>
    simp only [he] at hw hz hty
    rw [hw] at hty
    cases hty
    cases hz
    rfl

/-- Both actual data outputs and every control bit start at zero until M+A+C. -/
theorem twiddleGeneralStatic_sem_startup (p : TwiddleP) (k : ℤ)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize) (hi : 0 < p.inputBitWidth)
    (hc : 0 < p.coeffBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfan : 0 < p.maxFanout) (hfloat : p.floatingPoint = false) (hk : p.coeffs = [k])
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q) (ho : p.overflow = twiddleGeneralOverflowString o)
    (override : Option (Array TGStream → ℕ → Array TGStream))
    (fuel T t : ℕ) (ins : Array TGStream) (a b s en : ℕ → TV) (ht : t≤T)
    (hstart : t < p.multLatency+p.addLatency+p.convLatency)
    (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    ((Netlist.sem fuel (twiddleGeneral p override) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=tgDataWidth p},0⟩ ∧
    ((Netlist.sem fuel (twiddleGeneral p override) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},0⟩ ∧
    ((Netlist.sem fuel (twiddleGeneral p override) ins T)[2]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},0⟩ ∧
    (p.async=true → ((Netlist.sem fuel (twiddleGeneral p override) ins T)[3]?.bind (·[t]?)).getD none =
      some ⟨{w:=1,bool:=true},0⟩) := by
  have hb := twiddleGeneralStatic_sem_value p k hn hf hi hc hbp hfan hfloat hk q o hq ho override fuel T t ins a b s en ht H
  have hh := twiddleGeneralStatic_sem_controls p k hn hf hi hc hbp hfan hfloat hk q o hq ho override fuel T t ins a b s en ht H
  rw [tgStaticOutput_startup p k q o b t hstart] at hb
  simp only [delayed_of_lt 0 _ hstart] at hh
  exact ⟨hh.1,hb,hh.2.1,hh.2.2⟩


/-- Each physical B component is the encoded configured requantization of the
corresponding timed product component. -/
theorem tgStaticOutput_field (p : TwiddleP) (k : ℤ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (t i : ℕ) (hi : i < 2*p.nInputs) :
    Casper.field (List.replicate (2*p.nInputs) (p.inputBitWidth+1))
      (tgStaticOutput p k q o b t).bits i =
      delayed p.convLatency 0 (fun u => toBits (p.inputBitWidth+1) (fit o true (p.inputBitWidth+1)
        (requant q.mode (ofBits true (p.inputBitWidth+p.coeffBitWidth+1)
          (Casper.field (List.replicate (2*p.nInputs) (p.inputBitWidth+p.coeffBitWidth+1))
            (tgStaticProduct p k b u).bits i))
          (p.binPtIn+p.coeffBitWidth-1) p.binPtIn))) t := by
  let wi := p.inputBitWidth+p.coeffBitWidth+1
  let wo := p.inputBitWidth+1
  let bi : ℤ := p.binPtIn+p.coeffBitWidth-1
  let ls := busConvertUniformRealLanes p.nInputs wi wo bi p.binPtIn true true q o
  let x := fun u => (tgStaticProduct p k b u).bits
  have hil : i < ls.length := by simpa [ls,busConvertUniformRealLanes] using hi
  have h := busConvertOutput_field ls p.convLatency x t i hil
  have hat (d : BusConvertLane) : (ls[i]?).getD d = busConvertUniformLane wi wo bi p.binPtIn true true q o := by
    change ls.getD i d = _
    rw [List.getD_eq_getElem _ _ hil]
    simp [ls,busConvertUniformRealLanes]
  rw [← busConvertUniform_output_widths p.nInputs wi wo bi p.binPtIn true true q o]
  change Casper.field (busConvertOutputWidths ls) (busConvertOutput ls p.convLatency x t).bits i = _
  rw [h]
  simp [busConvertLaneWord,hat,busConvertUniform_input_widths,busConvertUniformLane,ls,wi,wo,bi,x]

/-- Public generated output, field by field. -/
theorem twiddleGeneralStatic_sem_field (p : TwiddleP) (k : ℤ)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize) (hi : 0 < p.inputBitWidth)
    (hc : 0 < p.coeffBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfan : 0 < p.maxFanout) (hfloat : p.floatingPoint = false) (hk : p.coeffs = [k])
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q) (ho : p.overflow = twiddleGeneralOverflowString o)
    (override : Option (Array TGStream → ℕ → Array TGStream))
    (fuel T t i : ℕ) (ins : Array TGStream) (a b s en : ℕ → TV) (ht : t≤T) (hindex : i<2*p.nInputs)
    (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    (((Netlist.sem fuel (twiddleGeneral p override) ins T)[1]?.bind (·[t]?)).getD none).map
      (fun v => Casper.field (List.replicate (2*p.nInputs) (p.inputBitWidth+1)) v.bits i) =
      some (delayed p.convLatency 0 (fun u => toBits (p.inputBitWidth+1) (fit o true (p.inputBitWidth+1)
        (requant q.mode (ofBits true (p.inputBitWidth+p.coeffBitWidth+1)
          (Casper.field (List.replicate (2*p.nInputs) (p.inputBitWidth+p.coeffBitWidth+1))
            (tgStaticProduct p k b u).bits i))
          (p.binPtIn+p.coeffBitWidth-1) p.binPtIn))) t) := by
  rw [twiddleGeneralStatic_sem_value p k hn hf hi hc hbp hfan hfloat hk q o hq ho override fuel T t ins a b s en ht H]
  simp only [Option.map_some,tgStaticOutput_field p k q o b t i hindex]

end Casper.Blocks
