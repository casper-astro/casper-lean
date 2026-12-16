/- The source initializer resolves its three actual nested child semantics. -/
import CasperLean.Blocks.TwiddleGeneralStructure
import CasperLean.Blocks.CoeffGenStaticValue
import CasperLean.Blocks.BusMultTwiddleCorrectness
import CasperLean.Blocks.BusConvertRunFFT

namespace Casper.Blocks
open Casper.HW Casper.Fixed

def twiddleGeneralQuantCode (s : String) : Except String ℤ :=
  match s with
  | "Truncate" => pure 0 | "Round  (unbiased: +/- Inf)" => pure 1
  | "Round  (unbiased: Even Values)" => pure 2
  | _ => throw "Unrecognized function or variable 'quant'"

def twiddleGeneralOverflowCode (s : String) : Except String ℤ :=
  match s with
  | "Wrap" => pure 0 | "Saturate" => pure 1 | "Flag as error" => pure 2
  | _ => throw "Unrecognized function or variable 'of'"

private theorem twg_quant_cases (s : String) (q : ℤ) (h : twiddleGeneralQuantCode s = .ok q) :
    (s = "Truncate" ∧ q=0) ∨ (s = "Round  (unbiased: +/- Inf)" ∧ q=1) ∨
    (s = "Round  (unbiased: Even Values)" ∧ q=2) := by
  dsimp only [twiddleGeneralQuantCode] at h
  split at h <;> simp_all [pure,Except.pure]

private theorem twg_overflow_cases (s : String) (o : ℤ) (h : twiddleGeneralOverflowCode s = .ok o) :
    (s = "Wrap" ∧ o=0) ∨ (s = "Saturate" ∧ o=1) ∨ (s = "Flag as error" ∧ o=2) := by
  dsimp only [twiddleGeneralOverflowCode] at h
  split at h <;> simp_all [pure,Except.pure]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- Actual initializer equality after successful resolution of its child blocks
and popup codes; no graph behavior is assumed here. -/
theorem twiddleGeneral_generate_resolved (p : TwiddleP)
    (hn : p.nInputs ≠ 0) (hf : p.FFTSize ≠ 0) (hfloat : p.floatingPoint = false)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV))))
    (cg bm bc : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (hcg : subSem (coeffGen (twiddleGeneralCoeffParams p) override) = .ok cg)
    (hbm : subSem (busMult (twiddleGeneralMultParams p)) = .ok bm)
    (q o : ℤ) (hq : twiddleGeneralQuantCode p.quantization = .ok q)
    (ho : twiddleGeneralOverflowCode p.overflow = .ok o)
    (hbc : subSem (busConvert (twiddleGeneralConvertParams p q o)) = .ok bc) :
    twiddleGeneral p override = .ok (twiddleGeneralRaw p q o cg bm bc).clean := by
  rcases twg_quant_cases p.quantization q hq with hq0 | hq0 | hq0
  all_goals rcases twg_overflow_cases p.overflow o ho with ho0 | ho0 | ho0
  all_goals
    obtain ⟨hqstr,rfl⟩ := hq0
    obtain ⟨hostr,rfl⟩ := ho0
    dsimp only [twiddleGeneralCoeffParams] at hcg
    dsimp only [twiddleGeneralMultParams] at hbm
    dsimp only [twiddleGeneralConvertParams] at hbc
    simp only [twiddleGeneral,hn,hf,hfloat,Bool.false_eq_true,or_self,↓reduceIte,
      hcg,hbm,hqstr,hostr,hbc,Except.bind,bind,pure,Except.pure]
    unfold twiddleGeneralRaw
    simp only [hqstr,Id.run]
    congr 4


def twiddleGeneralMultCfg (p : TwiddleP) : BusMultTwiddleCfg :=
  ⟨p.nInputs,p.inputBitWidth,p.coeffBitWidth,p.binPtIn,p.maxFanout⟩

def twiddleGeneralMultLatency (p : TwiddleP) : BusMultComplexLatency :=
  ⟨p.multLatency,p.addLatency,0⟩

def twiddleGeneralMultImpl (p : TwiddleP) : BusMultImpl :=
  if p.useHdl then .behavioral else if p.useEmbedded then .embedded else .standard

/-- The precise source scalar-coefficient multiplier mask. -/
theorem twiddleGeneralMultParams_eq (p : TwiddleP) :
    twiddleGeneralMultParams p =
      (twiddleGeneralMultCfg p).params (twiddleGeneralMultLatency p) true (twiddleGeneralMultImpl p) := by
  cases hh : p.useHdl <;> cases he : p.useEmbedded <;>
    simp [twiddleGeneralMultParams,twiddleGeneralMultCfg,twiddleGeneralMultLatency,
      twiddleGeneralMultImpl,BusMultTwiddleCfg.params,BusMultImpl.code,hh,he]

def twiddleGeneralQuantString : BusConvertQuant → String
  | .truncate => "Truncate" | .roundInf => "Round  (unbiased: +/- Inf)"
  | .roundEven => "Round  (unbiased: Even Values)"

def twiddleGeneralOverflowString : Ovf → String
  | .wrap => "Wrap" | .saturate => "Saturate"

def twiddleGeneralOverflowValue : Ovf → ℤ
  | .wrap => 0 | .saturate => 1

@[simp] theorem twiddleGeneralQuantCode_string (q : BusConvertQuant) :
    twiddleGeneralQuantCode (twiddleGeneralQuantString q) = .ok q.code := by
  cases q <;> rfl
@[simp] theorem twiddleGeneralOverflowCode_string (o : Ovf) :
    twiddleGeneralOverflowCode (twiddleGeneralOverflowString o) = .ok (twiddleGeneralOverflowValue o) := by
  cases o <;> rfl

/-- The precise source singleton-format converter mask. -/
theorem twiddleGeneralConvertParams_eq (p : TwiddleP) (q : BusConvertQuant) (o : Ovf) :
    twiddleGeneralConvertParams p q.code (twiddleGeneralOverflowValue o) =
      busConvertTwiddleParams p.nInputs p.inputBitWidth p.coeffBitWidth p.binPtIn q o p.convLatency := by
  cases o <;> simp [twiddleGeneralConvertParams,busConvertTwiddleParams,
    twiddleGeneralOverflowValue,busConvertUniformLane,BusConvertLane.overflowCode]

/-- The source converter child resolves to its proven original runner. -/
theorem twiddleGeneralConvert_subSem (p : TwiddleP) (hn : 0 < p.nInputs)
    (q : BusConvertQuant) (o : Ovf) :
    subSem (busConvert (twiddleGeneralConvertParams p q.code (twiddleGeneralOverflowValue o))) =
      .ok (fun ins T => busConvertRunStreams
        (busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
          (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o)
        p.convLatency true ins T) := by
  rw [twiddleGeneralConvertParams_eq,busConvertTwiddleParams_eq,
    busConvertUniformComplex_eq_explicit p.nInputs _ _ hn _ _ true true q o p.convLatency true false]
  rw [busConvert_generate _ _ _ (by simp [busConvertUniformRealLanes]; omega)]
  simp [subSem,busConvertDrawing_run,pure,Except.pure]


/-- The actual source graph with all three child runners resolved from their
proved generator and scheduler semantics. -/
def twiddleGeneralStaticDrawing (p : TwiddleP) (k : ℤ)
    (q : BusConvertQuant) (o : Ovf) : Netlist TW :=
  twiddleGeneralRaw p q.code (twiddleGeneralOverflowValue o)
    (fun ins T => coeffGenStaticRunStreams (twiddleGeneralCoeffParams p) k ins T)
    (fun ins T => busMultTwiddleRunStreams (twiddleGeneralMultCfg p)
      (twiddleGeneralMultLatency p) true (twiddleGeneralMultImpl p) ins T)
    (fun ins T => busConvertRunStreams
      (busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
        (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o)
      p.convLatency true ins T)

/-- Actual static-coefficient initializer, with every child bind discharged. -/
theorem twiddleGeneralStatic_generate (p : TwiddleP) (k : ℤ)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize) (hi : 0 < p.inputBitWidth)
    (hc : 0 < p.coeffBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfan : 0 < p.maxFanout) (hfloat : p.floatingPoint = false) (hk : p.coeffs = [k])
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (override : Option (Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))) :
    twiddleGeneral p override = .ok (twiddleGeneralStaticDrawing p k q o) := by
  have hv : (twiddleGeneralMultCfg p).Valid := ⟨hn,hi,hc,hbp,hfan⟩
  have hcg : subSem (coeffGen (twiddleGeneralCoeffParams p) override) =
      .ok (fun ins T => coeffGenStaticRunStreams (twiddleGeneralCoeffParams p) k ins T) := by
    apply coeffGenStatic_subSem (twiddleGeneralCoeffParams p) k
    · simpa [twiddleGeneralCoeffParams] using hf
    · simpa [twiddleGeneralCoeffParams] using hk
  have hbm : subSem (busMult (twiddleGeneralMultParams p)) =
      .ok (fun ins T => busMultTwiddleRunStreams (twiddleGeneralMultCfg p)
        (twiddleGeneralMultLatency p) true (twiddleGeneralMultImpl p) ins T) := by
    rw [twiddleGeneralMultParams_eq]
    exact busMultTwiddle_subSem _ _ true _ hv
  have hq' : twiddleGeneralQuantCode p.quantization = .ok q.code := by simp [hq]
  have ho' : twiddleGeneralOverflowCode p.overflow = .ok (twiddleGeneralOverflowValue o) := by simp [ho]
  have h := twiddleGeneral_generate_resolved p (by omega) (by omega) hfloat override
    _ _ _ hcg hbm q.code (twiddleGeneralOverflowValue o) hq' ho'
    (twiddleGeneralConvert_subSem p hn q o)
  simpa [twiddleGeneralStaticDrawing,twiddleGeneralRaw_clean] using h

end Casper.Blocks
