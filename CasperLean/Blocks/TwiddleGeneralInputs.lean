/- The actual general-twiddle input packing and static coefficient stages. -/
import CasperLean.Blocks.TwiddleGeneralRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

@[simp] theorem tgInput_sample (ins : Array TGStream) (T k t : ℕ) (ht : t ≤ T) :
    (tgInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [tgInput,show t<T+1 by omega]

/-- The exact bus_create output at one cycle; no width-fit or tag restrictions. -/
theorem tgCreate_value (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T t : ℕ)
    (a b s en : TV) (ht : t ≤ T)
    (ha : (ins[0]?.bind (·[t]?)).getD none = some a)
    (hb : (ins[1]?.bind (·[t]?)).getD none = some b)
    (hs : (ins[2]?.bind (·[t]?)).getD none = some s)
    (he : c.p.async = true → (ins[3]?.bind (·[t]?)).getD none = some en) :
    (tgAt (tgCreate c ins T) T 0)[t]?.getD none =
      some ⟨{w := b.ty.w+s.ty.w+a.ty.w+(if c.p.async then en.ty.w else 0)},
        Casper.concat ([(b.bits,b.ty.w),(s.bits,s.ty.w),(a.bits,a.ty.w)] ++
          if c.p.async then [(en.bits,en.ty.w)] else [])⟩ := by
  rw [tgAt,tgNone,run_sample_default]
  unfold tgCreate
  cases hasync : c.p.async
  · simp only [Bool.false_eq_true,↓reduceIte,List.append_nil]
    have hsrc : ∀ j<3, ((#[tgInput ins T 1,tgInput ins T 2,tgInput ins T 0][j]?.bind (·[t]?)).getD none) =
        some (if j=0 then b else if j=1 then s else a) := by
      intro j hj
      interval_cases j <;> simp [tgInput_sample _ _ _ _ ht,ha,hb,hs]
    have h := busCreate_sem_value 3 (by omega) 64 T t _ (fun j => if j=0 then b else if j=1 then s else a) ht hsrc
    have hp : tgCreatePrim c = .lib "casper_library_flow_control/bus_create"
        [("inputNum",toString (3:ℕ))] 3 1 (Netlist.sem 64 (busCreate 3)) := by
      simp [tgCreatePrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,hasync]
    rw [hp,run_lib_sample _ _ _ _ _ _ _ _ _ _ (by omega : 0<1)]
    simpa [List.range_succ,Netlist.sem,pure,Except.pure,Nat.add_assoc] using h
  · simp only [↓reduceIte]
    have hsrc : ∀ j<4, ((#[tgInput ins T 1,tgInput ins T 2,tgInput ins T 0,tgInput ins T 3][j]?.bind (·[t]?)).getD none) =
        some (if j=0 then b else if j=1 then s else if j=2 then a else en) := by
      intro j hj
      interval_cases j <;> simp [tgInput_sample _ _ _ _ ht,ha,hb,hs,he hasync]
    have h := busCreate_sem_value 4 (by omega) 64 T t _
      (fun j => if j=0 then b else if j=1 then s else if j=2 then a else en) ht hsrc
    have hp : tgCreatePrim c = .lib "casper_library_flow_control/bus_create"
        [("inputNum",toString (4:ℕ))] 4 1 (Netlist.sem 64 (busCreate 4)) := by
      simp [tgCreatePrim,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,hasync]
    rw [hp,run_lib_sample _ _ _ _ _ _ _ _ _ _ (by omega : 0<1)]
    simpa [List.range_succ,Netlist.sem,pure,Except.pure,Nat.add_assoc] using h


def tgCoeffMask (c : TwiddleGeneralRunContext) : List (String × String) :=
    [("FFTSize", toString c.p.FFTSize), ("Coeffs", mat2str c.p.coeffs),
     ("coeff_bit_width", toString (c.p.coeffBitWidth : ℤ)), ("StepPeriod", toString c.p.stepPeriod),
     ("async", Prim.onOff c.p.async), ("misc", "on"), ("floating_point", "off"), ("float_type", "single"),
     ("exp_width", "8"), ("frac_width", "24"), ("bram_latency", toString c.p.bramLatency),
     ("mult_latency", toString c.p.multLatency), ("add_latency", toString c.p.addLatency),
     ("conv_latency", toString c.p.convLatency), ("coeffs_bit_limit", toString c.p.coeffsBitLimit),
     ("coeff_sharing", Prim.onOff c.p.coeffSharing), ("coeff_decimation", Prim.onOff c.p.coeffDecimation),
     ("coeff_generation", Prim.onOff c.p.coeffGeneration), ("cal_bits", toString c.p.calBits),
     ("n_bits_rotation", toString c.p.nBitsRotation), ("quantization", c.p.quantization)]

/-- Exact coefficient child sample at each physical output port. -/
theorem tgCoeff_sample (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T q t : ℕ)
    (hq : q < if c.p.async then 3 else 2) :
    (tgAt (tgCoeff c ins T) T q)[t]?.getD none =
      ((c.coeff (if c.p.async then #[tgInput ins T 2,tgInput ins T 3,tgAt (tgCreate c ins T) T 0]
        else #[tgInput ins T 2,tgAt (tgCreate c ins T) T 0]) T)[q]?.bind (·[t]?)).getD none := by
  rw [tgAt,tgNone,run_sample_default]
  unfold tgCoeff
  cases ha : c.p.async
  · have hp : tgCoeffPrim c = .lib "casper_library_ffts_twiddle_coeff_gen/coeff_gen"
        (tgCoeffMask c) 2 2 c.coeff := by
      simp [tgCoeffPrim,tgCoeffMask,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha]
    rw [hp]
    simp only [ha,Bool.false_eq_true,↓reduceIte] at hq ⊢
    exact run_lib_sample ins T _ _ 2 2 c.coeff _ q t hq
  · have hp : tgCoeffPrim c = .lib "casper_library_ffts_twiddle_coeff_gen/coeff_gen"
        (tgCoeffMask c) 3 3 c.coeff := by
      simp [tgCoeffPrim,tgCoeffMask,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha]
    rw [hp]
    simp only [ha,↓reduceIte] at hq ⊢
    exact run_lib_sample ins T _ _ 3 3 c.coeff _ q t hq


/-- The static child emits its exact encoded coefficient on every cycle. -/
theorem tgCoeffStatic_value (p : TwiddleP) (k : ℤ) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (ht : t ≤ T) :
    (tgAt (tgCoeff (twiddleGeneralStaticContext p k q o) ins T) T 0)[t]?.getD none =
      some (coeffGenStaticValue (twiddleGeneralCoeffParams p) k) := by
  let c := twiddleGeneralStaticContext p k q o
  rw [tgCoeff_sample c ins T 0 t (by dsimp [c,twiddleGeneralStaticContext]; by_cases ha : p.async = true <;> simp [ha])]
  have h := coeffGenStaticDrawing_run_value (twiddleGeneralCoeffParams p) k
    (if p.async then #[tgInput ins T 2,tgInput ins T 3,tgAt (tgCreate c ins T) T 0]
     else #[tgInput ins T 2,tgAt (tgCreate c ins T) T 0]) T t ht
  rw [coeffGenStaticDrawing_run] at h
  simpa [c,twiddleGeneralStaticContext] using h

/-- Static coeff_gen relays the packed bus without delaying or gating it. -/
theorem tgCoeffStatic_misc (p : TwiddleP) (k : ℤ) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (ht : t ≤ T) :
    (tgAt (tgCoeff (twiddleGeneralStaticContext p k q o) ins T) T (if p.async then 2 else 1))[t]?.getD none =
      (tgAt (tgCreate (twiddleGeneralStaticContext p k q o) ins T) T 0)[t]?.getD none := by
  let c := twiddleGeneralStaticContext p k q o
  have hp : (if p.async then 2 else 1) < if c.p.async then 3 else 2 := by
    dsimp [c,twiddleGeneralStaticContext]
    by_cases ha : p.async = true <;> simp [ha]
  rw [tgCoeff_sample c ins T _ t hp]
  cases ha : p.async <;>
    simp [c,twiddleGeneralStaticContext,twiddleGeneralCoeffParams,coeffGenStaticRunStreams,
      coeffGenStaticInput,ha,show t<T+1 by omega]


def tgDataWidth (p : TwiddleP) : ℕ := 2*p.nInputs*p.inputBitWidth

def tgSideWidths (p : TwiddleP) : List ℕ :=
  [1,tgDataWidth p] ++ if p.async then [1] else []

def tgSideBits (p : TwiddleP) (s a en : ℕ) : ℕ :=
  Casper.concat ([(s,1),(a,tgDataWidth p)] ++ if p.async then [(en,1)] else [])

def tgFrameBits (p : TwiddleP) (b s a en : ℕ) : ℕ :=
  Casper.concat ([(b,tgDataWidth p),(s,1),(a,tgDataWidth p)] ++ if p.async then [(en,1)] else [])

theorem tgSideWidths_sum (p : TwiddleP) :
    (tgSideWidths p).sum = 1+tgDataWidth p+(if p.async then 1 else 0) := by
  cases ha : p.async <;> simp [tgSideWidths,ha,Nat.add_assoc]

theorem tgSideBits_fit (p : TwiddleP) (s a en : ℕ) (hs : s<2)
    (ha : a<2^(tgDataWidth p)) (he : p.async=true → en<2) :
    tgSideBits p s a en < 2^((tgSideWidths p).sum) := by
  cases hb : p.async
  · have hf : Casper.Fits [(s,1),(a,tgDataWidth p)] := by simp [Casper.Fits,hs,ha]
    have h := Casper.concat_lt _ hf
    simpa [tgSideBits,tgSideWidths,hb] using h
  · have hf : Casper.Fits [(s,1),(a,tgDataWidth p),(en,1)] := by
      simp [Casper.Fits,hs,ha,he hb]
    have h := Casper.concat_lt _ hf
    simpa [tgSideBits,tgSideWidths,hb] using h

theorem tgFrameBits_group (p : TwiddleP) (b s a en : ℕ) :
    tgFrameBits p b s a en =
      Casper.concat [(b,tgDataWidth p),(tgSideBits p s a en,(tgSideWidths p).sum)] := by
  cases hb : p.async <;>
    simp [tgFrameBits,tgSideBits,tgSideWidths,Casper.concat,hb]

theorem tgFrameBits_field (p : TwiddleP) (b s a en : ℕ)
    (hb : b<2^(tgDataWidth p)) (hs : s<2) (ha : a<2^(tgDataWidth p))
    (he : p.async=true → en<2) :
    Casper.field [tgDataWidth p,(tgSideWidths p).sum] (tgFrameBits p b s a en) 0 = b ∧
    Casper.field [tgDataWidth p,(tgSideWidths p).sum] (tgFrameBits p b s a en) 1 = tgSideBits p s a en := by
  rw [tgFrameBits_group]
  have hf : Casper.Fits [(b,tgDataWidth p),(tgSideBits p s a en,(tgSideWidths p).sum)] := by
    simp [Casper.Fits,hb,tgSideBits_fit p s a en hs ha he]
  constructor
  · simpa using Casper.field_concat _ hf 0 (by simp)
  · simpa using Casper.field_concat _ hf 1 (by simp)

/-- Initial packer value at declared widths, before any narrowing. -/
theorem tgCreate_frame (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T t : ℕ)
    (a b s en : TV) (ht : t ≤ T)
    (hA : a.ty.w=tgDataWidth c.p) (hB : b.ty.w=tgDataWidth c.p)
    (hS : s.ty.w=1) (hE : c.p.async=true → en.ty.w=1)
    (ha : (ins[0]?.bind (·[t]?)).getD none = some a)
    (hb : (ins[1]?.bind (·[t]?)).getD none = some b)
    (hs : (ins[2]?.bind (·[t]?)).getD none = some s)
    (he : c.p.async=true → (ins[3]?.bind (·[t]?)).getD none = some en) :
    (tgAt (tgCreate c ins T) T 0)[t]?.getD none =
      some ⟨{w := tgDataWidth c.p+(tgSideWidths c.p).sum},
        tgFrameBits c.p b.bits s.bits a.bits en.bits⟩ := by
  have h := tgCreate_value c ins T t a b s en ht ha hb hs he
  cases hflag : c.p.async <;> simp [hflag,hA,hB,hS,hE,tgSideWidths,tgFrameBits,
    Nat.add_comm,Nat.add_left_comm] at h ⊢
  all_goals exact h


def tgExpandParams (p : TwiddleP) : BusExpandP :=
  let dw : ℤ := p.nInputs * (p.inputBitWidth : ℤ) * 2
  let ew : ℤ := (if p.async then 2 else 1) + dw
  ⟨false,0,[dw,ew],[0,0],[0,0]⟩

def tgExpandMask (p : TwiddleP) : List (String × String) :=
  [("mode","divisions of arbitrary size"),("outputNum","2"),
    ("outputWidth",if p.async then "[n_inputs*input_bit_width*2, 2+(n_inputs*input_bit_width*2)]"
      else "[n_inputs*input_bit_width*2, 1+(n_inputs*input_bit_width*2)]"),
    ("outputBinaryPt","[0 0]"),("outputArithmeticType","[0 0]")]

theorem tgExpandPrim_eq (c : TwiddleGeneralRunContext) :
    tgExpandPrim c = .lib "casper_library_flow_control/bus_expand" (tgExpandMask c.p) 1 2
      (Netlist.sem 64 (busExpand (tgExpandParams c.p))) := by
  cases ha : c.p.async <;>
    simp [tgExpandPrim,tgExpandMask,tgExpandParams,runPrim,TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha]

theorem tgExpand_sample (c : TwiddleGeneralRunContext) (ins : Array TGStream)
    (T q t : ℕ) (hq : q<2) :
    (tgAt (tgExpand c ins T) T q)[t]?.getD none =
      ((Netlist.sem 64 (busExpand (tgExpandParams c.p))
        #[tgAt (tgCoeff c ins T) T (if c.p.async then 2 else 1)] T)[q]?.bind (·[t]?)).getD none := by
  rw [tgAt,tgNone,run_sample_default]
  unfold tgExpand
  rw [tgExpandPrim_eq,run_lib_sample _ _ _ _ _ _ _ _ q t hq]

def tgExpandLanes (p : TwiddleP) : List BusExpandLane :=
  [⟨tgDataWidth p,0,false⟩,⟨(tgSideWidths p).sum,0,false⟩]

theorem tgExpandParams_eq (p : TwiddleP) :
    tgExpandParams p = busExpandParams (tgExpandLanes p) := by
  cases ha : p.async <;>
    simp [tgExpandParams,busExpandParams,tgExpandLanes,tgDataWidth,tgSideWidths,ha,
      Nat.cast_add,Nat.cast_mul,mul_comm,mul_left_comm,mul_assoc]
  all_goals ring

theorem tgExpandLanes_valid (p : TwiddleP) (hn : 0 < p.nInputs) (hi : 0 < p.inputBitWidth) :
    ∀ l ∈ tgExpandLanes p, l.Valid := by
  intro l hl
  simp [tgExpandLanes] at hl
  rcases hl with rfl | rfl
  · have hd : 0 < tgDataWidth p := by simp only [tgDataWidth]; positivity
    exact ⟨hd,Int.natCast_nonneg _⟩
  · have hd : 0 < (tgSideWidths p).sum := by rw [tgSideWidths_sum]; omega
    exact ⟨hd,Int.natCast_nonneg _⟩

/-- Actual first splitter outputs the fitted B field and packed sideband. -/
theorem tgExpandStatic_value (p : TwiddleP) (k : ℤ) (quant : BusConvertQuant) (o : Ovf)
    (hn : 0 < p.nInputs) (hi : 0 < p.inputBitWidth)
    (ins : Array TGStream) (T t : ℕ) (a b s en : TV) (ht : t ≤ T)
    (hA : a.ty.w=tgDataWidth p) (hB : b.ty.w=tgDataWidth p) (hS : s.ty.w=1)
    (hE : p.async=true → en.ty.w=1)
    (ha : (ins[0]?.bind (·[t]?)).getD none = some a)
    (hb : (ins[1]?.bind (·[t]?)).getD none = some b)
    (hs : (ins[2]?.bind (·[t]?)).getD none = some s)
    (he : p.async=true → (ins[3]?.bind (·[t]?)).getD none = some en)
    (fa : a.bits<2^(tgDataWidth p)) (fb : b.bits<2^(tgDataWidth p)) (fs : s.bits<2)
    (fe : p.async=true → en.bits<2) :
    (tgAt (tgExpand (twiddleGeneralStaticContext p k quant o) ins T) T 0)[t]?.getD none =
      some ⟨{w:=tgDataWidth p},b.bits⟩ ∧
    (tgAt (tgExpand (twiddleGeneralStaticContext p k quant o) ins T) T 1)[t]?.getD none =
      some ⟨{w:=(tgSideWidths p).sum},tgSideBits p s.bits a.bits en.bits⟩ := by
  let c := twiddleGeneralStaticContext p k quant o
  have hf := tgCreate_frame c ins T t a b s en ht hA hB hS hE ha hb hs he
  have hm := tgCoeffStatic_misc p k quant o ins T t ht
  have hx : (#[tgAt (tgCoeff c ins T) T (if p.async then 2 else 1)][0]?.bind (·[t]?)).getD none =
      some ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},tgFrameBits p b.bits s.bits a.bits en.bits⟩ := by
    change (tgAt (tgCoeff (twiddleGeneralStaticContext p k quant o) ins T) T
      (if p.async then 2 else 1))[t]?.getD none = _
    rw [hm]
    simpa [c,twiddleGeneralStaticContext] using hf
  have hfields := tgFrameBits_field p b.bits s.bits a.bits en.bits fb fs fa fe
  constructor
  · rw [tgExpand_sample c ins T 0 t (by omega)]
    change ((Netlist.sem 64 (busExpand (tgExpandParams p)) _ T)[0]?.bind (·[t]?)).getD none = _
    rw [tgExpandParams_eq]
    have h := busExpand_sem_value (tgExpandLanes p) (by simp [tgExpandLanes])
      (tgExpandLanes_valid p hn hi) 0 64 T t (by simp [tgExpandLanes]) ht _
      ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},tgFrameBits p b.bits s.bits a.bits en.bits⟩
      (by simp [tgExpandLanes,busExpandWidths]) hx
    simpa [c,twiddleGeneralStaticContext,tgExpandLanes,busExpandWidths,BusExpandLane.ty,hfields.1] using h
  · rw [tgExpand_sample c ins T 1 t (by omega)]
    change ((Netlist.sem 64 (busExpand (tgExpandParams p)) _ T)[1]?.bind (·[t]?)).getD none = _
    rw [tgExpandParams_eq]
    have h := busExpand_sem_value (tgExpandLanes p) (by simp [tgExpandLanes])
      (tgExpandLanes_valid p hn hi) 1 64 T t (by simp [tgExpandLanes]) ht _
      ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},tgFrameBits p b.bits s.bits a.bits en.bits⟩
      (by simp [tgExpandLanes,busExpandWidths]) hx
    simpa [c,twiddleGeneralStaticContext,tgExpandLanes,busExpandWidths,BusExpandLane.ty,hfields.2] using h

end Casper.Blocks
