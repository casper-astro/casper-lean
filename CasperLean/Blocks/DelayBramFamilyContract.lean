import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.DelayBramFamilyStructure
import CasperLean.Blocks.DelayBramFamilyHistory
import CasperLean.Blocks.DelayBramFamilyOptionalRun

namespace Casper.DelayBram

open Casper.Blocks Casper.HW

abbrev Inputs := Array (Array (Option TV))

def sample (ins : Inputs) (port t : ℕ) : Option TV :=
  (ins[port]?.bind (·[t]?)).getD none

/-- Public contract for every signed configuration and arbitrary optional
inputs. The active branch uses the independently represented last-write memory
and event-selected registers. Errors and drawings without dout have no outputs. -/
def specification (p : Config) (ins : Inputs) (T : ℕ) : Inputs :=
  if HasOutput p then
    optionalOutputs p.delayLen.toNat p.bramLatency.toNat p.async ins T
  else #[]

/-- Executable family entry point; `Netlist.sem` delegates successful drawings
to the repository's actual optimized `Netlist.run`. It is not recursive eval. -/
def execute (p : Config) (ins : Inputs) (T : ℕ) : Inputs :=
  Netlist.sem 0 (checked p) ins T

theorem active_sem (p : Config) (hp : HasOutput p)
    (fuel T : ℕ) (ins : Inputs) :
    Netlist.sem fuel (checked p) ins T =
      optionalOutputs p.delayLen.toNat p.bramLatency.toNat p.async ins T := by
  have hb : p.bramLatency.toNat+1 < p.delayLen.toNat := by unfold HasOutput at hp; omega
  rw [checked_active p hp]
  cases ha : p.async with
  | false => exact optional_sync_run _ _ p.useDsp48 hb ins T
  | true =>
    by_cases hl : p.bramLatency.toNat = 1
    · rw [hl] at hb ⊢
      change (directDrawing _ _).run ins T = #[optionalRamArray _ 1 true ins T]
      rw [direct_run,optional_enabled_ram _ 1 T hb ins]
    · have h : 2 ≤ p.bramLatency.toNat := by unfold HasOutput at hp; omega
      simp only [drawing,ite_true,hl,ite_false]
      exact optional_enabled_run _ _ p.useDsp48 hb h ins T

theorem inactive_sem (p : Config) (hp : ¬HasOutput p)
    (fuel T : ℕ) (ins : Inputs) :
    Netlist.sem fuel (checked p) ins T = #[] := by
  rcases configuration_coverage p with ⟨_,_,e⟩ | ⟨h,_⟩ | ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩ | ⟨h,_⟩
  · rw [e]; rfl
  · exact checked_zero_run _ h _ _ _
  · rw [e]; rfl
  · rw [e]; rfl
  · exact (hp h).elim

/-- Principal complete-family theorem: no data-presence, type, control,
fairness or desired-output assumption. Every resolved signed configuration and
every finite optional history is covered. All child obligations are discharged. -/
theorem complete_contract (p : Config) (fuel T : ℕ) (ins : Inputs) :
    Netlist.sem fuel (checked p) ins T = specification p ins T := by
  by_cases hp : HasOutput p
  · simpa [specification,hp] using active_sem p hp fuel T ins
  · simpa [specification,hp] using inactive_sem p hp fuel T ins

theorem execute_contract (p : Config) (ins : Inputs) (T : ℕ) :
    execute p ins T = specification p ins T := complete_contract p 0 T ins

/-- The bridge ends at Netlist.run for the exact generated successful drawing.
No unconditional equivalence with the separate recursive evaluator is asserted. -/
theorem checked_run_contract (p : Config) (nl : Netlist DelayBramV)
    (hnl : checked p = .ok nl) (ins : Inputs) (T : ℕ) :
    nl.run ins T = specification p ins T := by
  have h := complete_contract p 0 T ins
  rw [hnl] at h
  exact h

theorem output_shape (p : Config) (ins : Inputs) (T : ℕ) :
    (execute p ins T).size = (if HasOutput p then 1 else 0) ∧
      (HasOutput p → ((execute p ins T)[0]!).size = T+1) ∧
      (p.bramLatency = 1 → 3 ≤ p.delayLen → p.delayLen ≤ 2^53 →
        (execute p ins T).size = 1) := by
  rw [execute_contract]
  by_cases hp : HasOutput p
  · have h := optional_output_shape p.delayLen.toNat p.bramLatency.toNat T p.async ins
    rw [specification,ite_eq_left hp,ite_eq_left hp]
    exact ⟨h.1,fun _ => h.2,fun _ _ _ => h.1⟩
  · have h : p.bramLatency = 1 → 3 ≤ p.delayLen → ¬p.delayLen ≤ 2^53 := by
      unfold HasOutput at hp; omega
    simp [specification,hp]
    simpa using h

/-- Causality and consistency of arbitrary finite prefixes of unbounded
optional histories. This includes empty and rejected
configurations, without any data-presence or canonical-type assumption. -/
theorem complete_prefix (p : Config) (horizon T U t : ℕ) (ins ins' : Inputs)
    (h : optionalInputsAgree 2 horizon ins ins') (hT : horizon ≤ T)
    (hU : horizon ≤ U) (ht : t ≤ horizon) :
    sample (execute p ins T) 0 t = sample (execute p ins' U) 0 t := by
  by_cases hp : HasOutput p
  · rw [execute,execute,active_sem p hp 0 T ins,active_sem p hp 0 U ins']
    simpa only [spramInput_eq_sample,sample] using
      optional_outputs_prefix p.delayLen.toNat p.bramLatency.toNat horizon T U t
        p.async ins ins' h hT hU ht
  · rw [execute,execute,inactive_sem p hp 0 T ins,inactive_sem p hp 0 U ins']

/-- Only the async branch has an input enable. The synchronous branch admits
every clock, regardless of any extra input array supplied by a caller. -/
def service (p : Config) (en : ℕ → Bool) : ℕ → Bool :=
  if p.async then en else fun _ => true

/-- Fixed-format physical-input domain. It constrains only public inputs,
never a child output, memory invariant, or desired correctness conclusion. -/
structure InputPrefix (p : Config) (ins : Inputs) (T : ℕ)
    (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool) : Prop where
  data_present : ∀ s ≤ T, sample ins 0 s = some ⟨ty,data s⟩
  enable_present : p.async = true → ∀ s ≤ T,
    sample ins 1 s = some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩

def wordSpec (p : Config) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (t : ℕ) : Option TV :=
  some ⟨ty,historySpec p.delayLen.toNat 0 data (service p en) t⟩

/-- The full useful-operation contract: exact D-clock or D-service-event delay
for every word width, signedness, binary point, DSP selection and legal latency.
Raw natural bits are transported without masking in this model. -/
theorem typed_contract (p : Config) (hp : HasOutput p) (fuel T : ℕ)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hin : InputPrefix p ins T ty data en) :
    Netlist.sem fuel (checked p) ins T =
      #[(Array.range (T+1)).map (wordSpec p ty data en)] := by
  have hd : (p.delayLen.toNat : ℤ) = p.delayLen := Int.toNat_of_nonneg (by have := hp.1; omega)
  have hL : (p.bramLatency.toNat : ℤ) = p.bramLatency := Int.toNat_of_nonneg (by unfold HasOutput at hp; omega)
  have hbound : p.bramLatency.toNat+1 < p.delayLen.toNat := by have := hp.2.1; omega
  cases ha : p.async with
  | false =>
    rw [checked_legacy p hp (by simp [ha])]
    have hw : wordSpec p ty data en =
        fun t => some ⟨ty, delayed p.delayLen.toNat 0 data t⟩ := by
      funext t
      simp [wordSpec, service, ha, historySpec_sync]
    rw [hw]
    simpa [legacy,delayBramSyncParams,hd,ha,wordSpec,service,historySpec_sync] using
      delayBramSync_sem_fixed p.delayLen.toNat p.bramLatency.toNat p.useDsp48 hbound
        fuel T ins ty data hin.data_present
  | true =>
    rw [active_sem p hp fuel T ins,ha]
    apply Array.singleton_inj.mpr
    apply Array.ext_getElem?
    intro t
    by_cases ht : t ≤ T
    · have h := delayBramEnabledStageStream_value _ _ (p.bramLatency.toNat-1) T t
        hbound ins ty data en hin.data_present (hin.enable_present ha) ht
      have he : p.bramLatency.toNat-1+(p.delayLen.toNat-p.bramLatency.toNat+1) =
          p.delayLen.toNat := by unfold HasOutput at hp; omega
      rw [optional_enabled_stage _ _ _ _ hbound ins, enabledPipeline_append,he] at h
      have hs := optional_stage_size p.delayLen.toNat p.bramLatency.toNat T
        (p.bramLatency.toNat-1) ins
      rw [Array.getElem?_eq_getElem (by omega : t < (optionalStageSpec _ _ ins T _).size)] at h ⊢
      simpa [wordSpec,service,ha,historySpec_pipeline,show t < T+1 by omega] using congrArg some h
    · simp [Array.getElem?_eq_none (by rw [optional_stage_size]; omega :
        (optionalStageSpec p.delayLen.toNat p.bramLatency.toNat ins T (p.bramLatency.toNat-1)).size ≤ t),
        show ¬t < T+1 by omega]

theorem typed_sample (p : Config) (hp : HasOutput p) (T t : ℕ) (ht : t ≤ T)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hin : InputPrefix p ins T ty data en) :
    sample (execute p ins T) 0 t = wordSpec p ty data en t := by
  rw [execute,typed_contract p hp 0 T ins ty data en hin]
  simp [sample,show t<T+1 by omega]

theorem startup (p : Config) (hp : HasOutput p) (T t : ℕ) (ht : t ≤ T)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hin : InputPrefix p ins T ty data en)
    (hfill : enabledCount (service p en) t < p.delayLen.toNat) :
    sample (execute p ins T) 0 t = some ⟨ty,0⟩ := by
  rw [typed_sample p hp T t ht ins ty data en hin]
  unfold wordSpec
  rw [historySpec_startup _ (by have := hp.1; omega) _ _ _ _ hfill]

/-- Payload-independent event origin is connected to the actual circuit output.
The input-side rank condition remains meaningful even for equal payloads. -/
theorem delivered_event (p : Config) (hp : HasOutput p) (T t n : ℕ) (ht : t ≤ T)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hin : InputPrefix p ins T ty data en)
    (ho : origin p.delayLen.toNat (service p en) t = some n) :
    sample (execute p ins T) 0 t = some ⟨ty,data n⟩ := by
  rw [typed_sample p hp T t ht ins ty data en hin]
  unfold wordSpec
  rw [historySpec_delivery _ _ _ _ _ _ ho]

theorem enabled_hold (p : Config) (hp : HasOutput p) (ha : p.async = true)
    (T t : ℕ) (ht : t+1 ≤ T) (ins : Inputs) (ty : Ty)
    (data : ℕ → ℕ) (en : ℕ → Bool) (hin : InputPrefix p ins T ty data en)
    (he : en t = false) :
    sample (execute p ins T) 0 (t+1) = sample (execute p ins T) 0 t := by
  rw [typed_sample p hp T (t+1) ht ins ty data en hin,
    typed_sample p hp T t (by omega) ins ty data en hin]
  simp only [wordSpec,service,ha,↓reduceIte]
  rw [historySpec_hold _ (by have := hp.1; omega) _ _ _ _ he]

/-- Every admitted word is eventually delivered when the input side supplies
the required number of enabled edges. No output-side fairness is assumed. -/
theorem delivery_progress (p : Config) (hp : HasOutput p) (T n : ℕ)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hin : InputPrefix p ins T ty data en) (hnT : n+1 ≤ T)
    (hen : service p en n = true)
    (hcount : enabledCount (service p en) (n+1)+(p.delayLen.toNat-1) ≤
      enabledCount (service p en) T) :
    ∃ t, n < t ∧ t ≤ T ∧ origin p.delayLen.toNat (service p en) t = some n ∧
      sample (execute p ins T) 0 t = some ⟨ty,data n⟩ := by
  obtain ⟨t,hnt,ht,ho,_⟩ := event_progress p.delayLen.toNat (by have := hp.1; omega)
    0 data (service p en) n T hnT hen hcount
  exact ⟨t,hnt,ht,ho,delivered_event p hp T t n ht ins ty data en hin ho⟩

def decode (v : TV) : ℚ := (v.val : ℚ) / (2 : ℚ)^v.ty.bp

/-- Zero numerical error at the identified event: exact raw bits, complete
metadata, signed integer decoding and rational binary-point decoding. There is
no arithmetic, rounding, wrap, saturation, or loss of headroom in this path. -/
theorem numerical_delivery (p : Config) (hp : HasOutput p) (T t n : ℕ) (ht : t ≤ T)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hin : InputPrefix p ins T ty data en)
    (ho : origin p.delayLen.toNat (service p en) t = some n) :
    sample (execute p ins T) 0 t = some ⟨ty,data n⟩ ∧
    (sample (execute p ins T) 0 t).map TV.ty = some ty ∧
    (sample (execute p ins T) 0 t).map TV.bits = some (data n) ∧
    (sample (execute p ins T) 0 t).map TV.val = some ((⟨ty,data n⟩ : TV).val) ∧
    (sample (execute p ins T) 0 t).map decode = some (decode ⟨ty,data n⟩) := by
  rw [delivered_event p hp T t n ht ins ty data en hin ho]
  simp

/-- Canonical data remains within its declared word width, including startup. -/
theorem canonical_bound (p : Config) (hp : HasOutput p) (T t : ℕ) (ht : t ≤ T)
    (ins : Inputs) (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool)
    (hin : InputPrefix p ins T ty data en)
    (hfit : ∀ s ≤ T, data s < 2^ty.w) :
    ∃ bits, sample (execute p ins T) 0 t = some ⟨ty,bits⟩ ∧ bits < 2^ty.w := by
  refine ⟨historySpec p.delayLen.toNat 0 data (service p en) t,
    typed_sample p hp T t ht ins ty data en hin,?_⟩
  apply historySpec_preserves (fun v => v < 2^ty.w)
  · positivity
  · intro s hs
    exact hfit s (by omega)

/-- Finite observations of arbitrary unbounded typed histories. -/
def streamInputs (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool) (T : ℕ) : Inputs :=
  #[(Array.range (T+1)).map fun t => some ⟨ty,data t⟩,
    (Array.range (T+1)).map fun t => some ⟨{w:=1,bool:=true},if en t then 1 else 0⟩]

theorem stream_inputs_legal (p : Config) (ty : Ty) (data : ℕ → ℕ)
    (en : ℕ → Bool) (T : ℕ) :
    InputPrefix p (streamInputs ty data en T) T ty data en := by
  constructor
  · intro s hs
    simp [sample,streamInputs,show s<T+1 by omega]
  · intro _ s hs
    simp [sample,streamInputs,show s<T+1 by omega]

theorem stream_contract (p : Config) (hp : HasOutput p) (ty : Ty)
    (data : ℕ → ℕ) (en : ℕ → Bool) (T t : ℕ) (ht : t ≤ T) :
    sample (execute p (streamInputs ty data en T) T) 0 t = wordSpec p ty data en t :=
  typed_sample p hp T t ht _ ty data en (stream_inputs_legal p ty data en T)

/-- No maximum time bound or finite-trace assumption: every pair of finite
observations agrees where they overlap, for arbitrary infinite input histories. -/
theorem prefix_consistency (p : Config) (hp : HasOutput p) (ty : Ty)
    (data : ℕ → ℕ) (en : ℕ → Bool) (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    sample (execute p (streamInputs ty data en T) T) 0 t =
      sample (execute p (streamInputs ty data en U) U) 0 t := by
  rw [stream_contract p hp ty data en T t ht,stream_contract p hp ty data en U t hu]

/-- The legal domain is useful for every active configuration and every
positive width, including both implementation selections and both modes. -/
theorem productive_witness (p : Config) (hp : HasOutput p) (w : ℕ) (hw : 0 < w) :
    let ty : Ty := {w := w}
    let ins := streamInputs ty (fun _ => 1) (fun _ => true) p.delayLen.toNat
    InputPrefix p ins p.delayLen.toNat ty (fun _ => 1) (fun _ => true) ∧
      1 < 2^w ∧ sample (execute p ins p.delayLen.toNat) 0 p.delayLen.toNat = some ⟨ty,1⟩ := by
  dsimp only
  refine ⟨stream_inputs_legal p _ _ _ _,?_,?_⟩
  · exact one_lt_pow₀ (by omega) (by omega)
  · rw [stream_contract p hp _ _ _ _ _ (Nat.le_refl _)]
    have hs : service p (fun _ => true) = (fun _ => true) := by
      unfold service
      cases p.async <;> rfl
    simp only [wordSpec,hs]
    have h := historySpec_sync_delivery p.delayLen.toNat (by have := hp.1; omega)
      0 (fun _ => 1) 0
    simpa using congrArg (fun n => some (⟨{w:=w},n⟩ : TV)) h

/-- The repaired enabled one-cycle branch for every admissible depth. -/
theorem latency_one_output (D : ℕ) (hd : 3 ≤ D) (hu : D ≤ 2^53)
    (dsp : Bool) (ins : Inputs) (T : ℕ) :
    checked ⟨D,1,dsp,true⟩ = .ok (directDrawing D dsp) ∧
    execute ⟨D,1,dsp,true⟩ ins T = #[optionalRamArray D 1 true ins T] ∧
    ((execute ⟨D,1,dsp,true⟩ ins T)[0]!).size = T+1 := by
  have hp : HasOutput ⟨D,1,dsp,true⟩ := by dsimp [HasOutput]; omega
  exact ⟨checked_active _ hp,active_sem _ hp 0 T ins,(output_shape _ ins T).2.1 hp⟩

theorem signed_decode_witness :
    decode ⟨{w:=8,arith:=.signed,bp:=2},252⟩ = -1 ∧
    decode ⟨{w:=8,arith:=.unsigned,bp:=2},252⟩ = 63 ∧
    decode ⟨{w:=8,arith:=.signed,bp:= -1},252⟩ = -8 := by
  have h1 : TV.val ⟨{w:=8,arith:=.signed,bp:=2},252⟩ = -4 := by decide
  have h2 : TV.val ⟨{w:=8,arith:=.unsigned,bp:=2},252⟩ = 252 := by decide
  have h3 : TV.val ⟨{w:=8,arith:=.signed,bp:= -1},252⟩ = -4 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> simp only [decode, h1, h2, h3] <;> norm_num

end Casper.DelayBram

namespace Casper.DelayBram
namespace Simulink
open Casper.Simulink

open Casper.HW

def inputs (ty : Ty) (async : Bool) : Ports :=
  if async then noSync (join (single ty) (single flagTy)) else single ty

def outputs (ty : Ty) (async : Bool) : Ports :=
  { single ty with hasSync := !async }

variable (ty : Ty)

def encode : (a : Bool) → Stream (inputs ty a) → Nat → Bridge.Bank
  | false, x, t => Bridge.unary x t
  | true, x, t => #[Bridge.history (fun k => (x k).tv (.inl ())) t,
    Bridge.history (fun k => (x k).tv (.inr ())) t]

/-- Sync uses the same admitted history as the payload on a free-running RAM. -/
def decode (p : Config) (x : Stream (inputs ty p.async)) (t : Nat) (ys : Inputs) :
    PortFrame (outputs ty p.async) :=
  ⟨fun _ => Bridge.unpack ty (sample ys 0 t),
    !p.async && historySpec p.delayLen.toNat 0 (fun k => (x k).sync.toNat)
      (fun _ => true) t == 1⟩

def block (p : Config) (_hp : HasOutput p) : SimulinkBlock (inputs ty p.async) (outputs ty p.async) :=
  ⟨fun x t => decode ty p x t (execute p (encode ty p.async x t) t)⟩

theorem spec (p : Config) (hp : HasOutput p) : Spec (block ty p hp) (fun x t =>
    decode ty p x t (specification p (encode ty p.async x t) t)) := by
  intro x
  funext t
  exact congrArg (decode ty p x t) (complete_contract p 0 t (encode ty p.async x t))

theorem sync (p : Config) (hp : HasOutput p) (hs : p.async = false) :
    SyncContract (block ty p hp) p.delayLen.toNat := by
  refine ⟨by simp [inputs, hs, single, bus], by simp [outputs, hs], fun x => ?_⟩
  funext t
  simp only [pulses, PortFrame.sync, block, outputs, decode, hs, Bool.not_false,
    Bool.true_and, historySpec_sync, delayed, shift]
  split <;> simp

end Simulink
end Casper.DelayBram
