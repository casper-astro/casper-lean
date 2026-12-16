/- Exact transition values on the actual edge-detection primitive streams. -/
import CasperLean.Blocks.EdgeDetectRunStreams
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The source inverter on a fitted one-bit Boolean sample. -/
theorem edgeRun_inverter_comb (b : Bool) :
    (Prim.inverter 0).evalComb [edgeBit b] = some (edgeBit (!b)) := by
  cases b <;> rfl

/-- The source's six edge/polarity branches implement the transition table. -/
theorem edgeRun_logic_comb (kind : EdgeKind) (activeHigh now previous : Bool) :
    (Prim.logical (edgeDetectLogic kind activeHigh) 2 0).evalComb
      [edgeBit (!now),edgeBit previous] = some (edgeBit (edgeSpec kind activeHigh now previous)) := by
  cases kind <;> cases activeHigh <;> cases now <;> cases previous <;> decide

/-- A current sample alone determines the actual combinational inverter. -/
theorem edgeRun_inverter_sample (ins : Array (Array (Option TV))) (T : ℕ)
    (src : Array (Option TV)) (x : ℕ → Bool) (t : ℕ) (ht : t ≤ T)
    (hx : src[t]?.getD none = some (edgeBit (x t))) :
    ((runBlockStreams ins T (.inverter 0) [src])[0]?.bind (·[t]?)).getD none =
      some (edgeBit (!(x t))) := by
  simp [runBlockStreams,show t<T+1 by omega,hx,edgeRun_inverter_comb,Prim.latency,Prim.stateful]

/-- The real one-cycle delay requires the current input, and after cycle zero
also requires the previous input. The startup value is the current type's zero. -/
theorem edgeRun_delay_sample (ins : Array (Array (Option TV))) (T : ℕ)
    (src : Array (Option TV)) (x : ℕ → Bool) (t : ℕ) (ht : t ≤ T)
    (hx : src[t]?.getD none = some (edgeBit (x t)))
    (hp : 1 ≤ t → src[t-1]?.getD none = some (edgeBit (x (t-1)))) :
    ((runBlockStreams ins T (.delay 1 false) [src])[0]?.bind (·[t]?)).getD none =
      some (edgeBit (edgePrevious x t)) := by
  by_cases hl : 1 ≤ t
  · simp [runBlockStreams,show t<T+1 by omega,hx,hp hl,edgePrevious,hl]
  · cases hxt : x t <;>
      simp [runBlockStreams,show t<T+1 by omega,hx,edgePrevious,hl,edgeBit,hxt]

/-- The real logical gate takes the inverter first and delayed input second. -/
theorem edgeRun_logic_sample (ins : Array (Array (Option TV))) (T : ℕ)
    (kind : EdgeKind) (activeHigh : Bool) (a b : Array (Option TV)) (x : ℕ → Bool)
    (t : ℕ) (ht : t ≤ T)
    (ha : a[t]?.getD none = some (edgeBit (!(x t))))
    (hb : b[t]?.getD none = some (edgeBit (edgePrevious x t))) :
    ((runBlockStreams ins T (.logical (edgeDetectLogic kind activeHigh) 2 0) [a,b])[0]?.bind
      (·[t]?)).getD none = some (edgeBit (edgeSpec kind activeHigh (x t) (edgePrevious x t))) := by
  simp [runBlockStreams,show t<T+1 by omega,ha,hb,edgeRun_logic_comb,Prim.latency,Prim.stateful]

theorem edgeDetectRunInput_sample (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (edgeDetectRunInput ins T)[t]?.getD none = (ins[0]?.bind (·[t]?)).getD none := by
  simp [edgeDetectRunInput,runBlockStreams,show t<T+1 by omega]

/-- Exact transition at one cycle. Only its current input and, after cycle
zero, its previous input must be present and Boolean. -/
theorem edgeDetectRunStream_sample (kind : EdgeKind) (activeHigh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → Bool) (t : ℕ) (ht : t ≤ T)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some (edgeBit (x t)))
    (hp : 1 ≤ t → (ins[0]?.bind (·[t-1]?)).getD none = some (edgeBit (x (t-1)))) :
    (edgeDetectRunStream kind activeHigh ins T)[t]?.getD none =
      some (edgeBit (edgeSpec kind activeHigh (x t) (edgePrevious x t))) := by
  have hi : (edgeDetectRunInput ins T)[t]?.getD none = some (edgeBit (x t)) := by
    rw [edgeDetectRunInput_sample ins T t ht,hx]
  have hip : 1 ≤ t → (edgeDetectRunInput ins T)[t-1]?.getD none = some (edgeBit (x (t-1))) := by
    intro ht1
    rw [edgeDetectRunInput_sample ins T (t-1) (by omega),hp ht1]
  have hinv : (edgeDetectRunInvert ins T)[t]?.getD none = some (edgeBit (!(x t))) := by
    unfold edgeDetectRunInvert
    rw [run_sample_default]
    exact edgeRun_inverter_sample ins T _ x t ht hi
  have hdelay : (edgeDetectRunDelay ins T)[t]?.getD none = some (edgeBit (edgePrevious x t)) := by
    unfold edgeDetectRunDelay
    rw [run_sample_default]
    exact edgeRun_delay_sample ins T _ x t ht hi hip
  unfold edgeDetectRunStream
  rw [run_sample_default]
  exact edgeRun_logic_sample ins T kind activeHigh _ _ x t ht hinv hdelay

/-- The same transition contract from a conventional finite present prefix. -/
theorem edgeDetectRunStream_value (kind : EdgeKind) (activeHigh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (edgeBit (x s)))
    (t : ℕ) (ht : t ≤ T) :
    (edgeDetectRunStream kind activeHigh ins T)[t]?.getD none =
      some (edgeBit (edgeSpec kind activeHigh (x t) (edgePrevious x t))) :=
  edgeDetectRunStream_sample kind activeHigh ins T x t ht (hx t ht) (by intro _; exact hx (t-1) (by omega))

/-- At cycle zero the source delay's previous sample is low; the resulting
edge may itself be high, depending on the input and polarity. -/
theorem edgeDetectRunStream_startup (kind : EdgeKind) (activeHigh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (x : ℕ → Bool)
    (hx : (ins[0]?.bind (·[0]?)).getD none = some (edgeBit (x 0))) :
    (edgeDetectRunStream kind activeHigh ins T)[0]?.getD none =
      some (edgeBit (edgeSpec kind activeHigh (x 0) false)) := by
  simpa [edgePrevious] using
    edgeDetectRunStream_sample kind activeHigh ins T x 0 (by omega) hx (by omega)

/-- The actual current-input gate makes the physical result absent when the
current input sample is absent, independently of prior samples and types. -/
theorem edgeDetectRunStream_missing_current (kind : EdgeKind) (activeHigh : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T)
    (hx : (ins[0]?.bind (·[t]?)).getD none = none) :
    (edgeDetectRunStream kind activeHigh ins T)[t]?.getD none = none := by
  have hi : (edgeDetectRunInput ins T)[t]?.getD none = none := by
    rw [edgeDetectRunInput_sample ins T t ht,hx]
  have hinv : (edgeDetectRunInvert ins T)[t]?.getD none = none := by
    unfold edgeDetectRunInvert
    rw [run_sample_default]
    simp [runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,hi]
  unfold edgeDetectRunStream
  rw [run_sample_default]
  simp [runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,hinv]

end Casper.Blocks
