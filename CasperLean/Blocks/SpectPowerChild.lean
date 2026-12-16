import CasperLean.Blocks.SpectPowerArithmetic
import CasperLean.Blocks.SpectPowerPipeline

/-!
Register-by-register child circuits for the spect_power source profile.

The behavioral path applies the two Mult pipelines after independently
unpacking and squaring each component. The DSP path explicitly registers A and
B before multiplication, then M, then P/PCOUT. DSP0 uses one A/B stage and DSP1
uses two; the first PCOUT is the second DSP's PCIN. No input/output child contract
is assumed. The equalities below discharge the bridge to the grouped pipelines.
Identifying this resolved profile with installed vendor defaults remains outside
the Lean model, as documented in spect_power_contract.md.
-/
namespace Casper.SpectPower

theorem source_pipeline_mul (left right : Nat → Int) (d t : Nat) :
    pipeline 0 (fun s => left s * right s) d t =
      pipeline 0 left d t * pipeline 0 right d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    cases t with
    | zero => simp [pipeline]
    | succ t => exact ih t

theorem source_pipeline_map_zero (f : Int → Int) (hzero : f 0 = 0)
    (input : Nat → Int) (d t : Nat) :
    pipeline 0 (fun s => f (input s)) d t = f (pipeline 0 input d t) := by
  simpa only [hzero] using pipeline_map (0 : Int) f input d t

theorem source_pipeline_wrap (w : Nat) (input : Nat → Int) (d t : Nat) :
    pipeline 0 (fun s => wrap w (input s)) d t = wrap w (pipeline 0 input d t) :=
  source_pipeline_map_zero (wrap w) (wrap_zero w) input d t

theorem source_makeWord_zero (w : Nat) (bp : Int) (s : Bool) :
    makeWord w bp s 0 = zeroWord w bp s := by
  simp [makeWord, zeroWord]

/-- Full-precision Mult with separate A/B input registers followed by its M
register. The arithmetic result is not inserted before the input registers. -/
def sourceRegisteredMult (left right : Nat → Int) (inputDelay : Nat) (t : Nat) : Int :=
  pipeline 0
    (fun s => pipeline 0 left inputDelay s * pipeline 0 right inputDelay s) 1 t

theorem sourceRegisteredMult_eq (left right : Nat → Int) (inputDelay t : Nat) :
    sourceRegisteredMult left right inputDelay t =
      pipeline 0 (fun s => left s * right s) (1 + inputDelay) t := by
  unfold sourceRegisteredMult
  simp only [← source_pipeline_mul]
  exact pipeline_composition (0 : Int) (fun s => left s * right s) 1 inputDelay t

def sourceBehavioralRealMult (w m : Nat) (input : Nat → Int) (t : Nat) : Int :=
  pipeline 0 (fun s => (unpack w (input s)).real * (unpack w (input s)).real) m t

def sourceBehavioralImagMult (w m : Nat) (input : Nat → Int) (t : Nat) : Int :=
  pipeline 0 (fun s => (unpack w (input s)).imag * (unpack w (input s)).imag) m t

/-- The actual two Mult paths followed by the user-precision AddSub path. -/
def sourceBehavioralChild (w m a : Nat)
    (input : Nat → Int) (t : Nat) : OutputWord :=
  pipeline (zeroWord (2 * w) (2 * ((w : Int) - 1)) false)
    (fun u => behavioralAdder w
      (sourceBehavioralRealMult w m input u) (sourceBehavioralImagMult w m input u)) a t

theorem sourceBehavioralChild_eq_grouped (w m a : Nat)
    (input : Nat → Int) (t : Nat) :
    sourceBehavioralChild w m a input t =
      binaryPipeline (behavioralAdder w)
        (fun u => (behavioralProducts w (input u)).1)
        (fun u => (behavioralProducts w (input u)).2) m a t := by
  simp only [sourceBehavioralChild, binaryPipeline, behavioralAdder_zero,
    sourceBehavioralRealMult, sourceBehavioralImagMult, behavioralProducts]

def sourceDspRealA (w : Nat) (input : Nat → Int) (t : Nat) : Int :=
  signed 25 (signed 30 (unpack w (input t)).real)

def sourceDspRealB (w : Nat) (input : Nat → Int) (t : Nat) : Int :=
  signed 18 (unpack w (input t)).real

def sourceDspImagA (w : Nat) (input : Nat → Int) (t : Nat) : Int :=
  signed 25 (signed 30 (unpack w (input t)).imag)

def sourceDspImagB (w : Nat) (input : Nat → Int) (t : Nat) : Int :=
  signed 18 (unpack w (input t)).imag

/-- DSP0: imaginary A/B registers (one each), multiplication, then M. -/
def sourceDspImagM (w : Nat) (input : Nat → Int) (t : Nat) : Int :=
  sourceRegisteredMult (sourceDspImagA w input) (sourceDspImagB w input) 1 t

/-- DSP1: real A/B registers (two each), multiplication, then M. -/
def sourceDspRealM (w : Nat) (input : Nat → Int) (t : Nat) : Int :=
  sourceRegisteredMult (sourceDspRealA w input) (sourceDspRealB w input) 2 t

/-- DSP0 opcode5: its 48-bit P register drives PCOUT. -/
def sourceDsp0P (w : Nat) (input : Nat → Int) (t : Nat) : Int :=
  pipeline 0 (fun u => wrap 48 (sourceDspImagM w input u)) 1 t

/-- DSP1 opcode21: add its M value and the first PCOUT, then register P. -/
def sourceDsp1P (w : Nat) (input : Nat → Int) (t : Nat) : Int :=
  pipeline 0 (fun u => wrap 48
    (sourceDspRealM w input u + sourceDsp0P w input u)) 1 t

/-- Low-bit slice and output reinterpretation after the second DSP P register. -/
def sourceDspChild (w : Nat) (s : Bool) (input : Nat → Int) (t : Nat) : OutputWord :=
  makeWord (2 * w) (2 * ((w : Int) - 1)) s (sourceDsp1P w input t)

theorem sourceDspImagM_eq (w : Nat) (input : Nat → Int) (t : Nat) :
    sourceDspImagM w input t =
      pipeline 0 (fun u => (dspProducts w (input u)).2) 2 t := by
  exact sourceRegisteredMult_eq (sourceDspImagA w input) (sourceDspImagB w input) 1 t

theorem sourceDspRealM_eq (w : Nat) (input : Nat → Int) (t : Nat) :
    sourceDspRealM w input t =
      pipeline 0 (fun u => (dspProducts w (input u)).1) 3 t := by
  exact sourceRegisteredMult_eq (sourceDspRealA w input) (sourceDspRealB w input) 2 t

theorem sourceDsp0P_eq (w : Nat) (input : Nat → Int) (t : Nat) :
    sourceDsp0P w input t =
      wrap 48 (pipeline 0 (fun u => (dspProducts w (input u)).2) 3 t) := by
  unfold sourceDsp0P
  simp only [sourceDspImagM_eq]
  rw [source_pipeline_wrap, pipeline_composition]

theorem sourceDspChild_eq_grouped (w : Nat) (s : Bool)
    (input : Nat → Int) (t : Nat) :
    sourceDspChild w s input t =
      binaryPipeline (dspAdder w s)
        (fun u => (dspProducts w (input u)).1)
        (fun u => (dspProducts w (input u)).2) 3 1 t := by
  unfold sourceDspChild sourceDsp1P
  calc
    makeWord (2 * w) (2 * ((w : Int) - 1)) s
        (pipeline 0 (fun u => wrap 48
          (sourceDspRealM w input u + sourceDsp0P w input u)) 1 t) =
      pipeline (zeroWord (2 * w) (2 * ((w : Int) - 1)) s)
        (fun u => makeWord (2 * w) (2 * ((w : Int) - 1)) s
          (wrap 48 (sourceDspRealM w input u + sourceDsp0P w input u))) 1 t := by
      symm
      simpa only [source_makeWord_zero] using
        pipeline_map (0 : Int) (makeWord (2 * w) (2 * ((w : Int) - 1)) s)
          (fun u => wrap 48 (sourceDspRealM w input u + sourceDsp0P w input u)) 1 t
    _ = binaryPipeline (dspAdder w s)
        (fun u => (dspProducts w (input u)).1)
        (fun u => (dspProducts w (input u)).2) 3 1 t := by
      simp only [binaryPipeline, dspAdder, sourceDspRealM_eq, sourceDsp0P_eq,
        wrap_zero, Int.zero_add, source_makeWord_zero]

/-- Concrete node-level startup: neither DSP M nor P contains a payload at t=0. -/
theorem sourceDsp_initial (w : Nat) (input : Nat → Int) :
    sourceDspImagM w input 0 = 0 ∧ sourceDspRealM w input 0 = 0 ∧
    sourceDsp0P w input 0 = 0 ∧ sourceDsp1P w input 0 = 0 := by
  simp [sourceDspImagM, sourceDspRealM, sourceRegisteredMult, sourceDsp0P,
    sourceDsp1P, pipeline]

/-- The two P-register updates expose their actual simultaneous old-state inputs. -/
theorem sourceDsp_P_step (w : Nat) (input : Nat → Int) (t : Nat) :
    sourceDsp0P w input (t + 1) = wrap 48 (sourceDspImagM w input t) ∧
    sourceDsp1P w input (t + 1) = wrap 48
      (sourceDspRealM w input t + sourceDsp0P w input t) := by
  simp [sourceDsp0P, sourceDsp1P, pipeline]

end Casper.SpectPower
