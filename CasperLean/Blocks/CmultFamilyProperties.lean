import CasperLean.Blocks.CmultFamilySemantics
import CasperLean.Core.Ports

namespace Casper.CmultFamily

theorem bind_some_identity (x : Option α) : x.bind (fun a => some a) = x := by
  cases x <;> rfl

theorem registers_compose (enable : Enable) (input : Stream α) (first second t : Nat) :
    registers enable (registers enable input first) second t =
      registers enable input (first + second) t := by
  induction t generalizing second with
  | zero => cases second <;> simp [registers]
  | succ t ih =>
    cases second with
    | zero => simp [registers]
    | succ d =>
      rw [show first + (d + 1) = (first + d) + 1 by omega]
      simp only [registers_step, ih]
      simp only [Nat.add_assoc]

theorem serviceIndex_compose (enable : Enable) (first second t : Nat) :
    (serviceIndex second enable t).bind (serviceIndex first enable) =
      serviceIndex (first + second) enable t := by
  have h := registers_compose enable (fun s => some s) first second t
  simpa [registers_history_fun] using h

theorem inputOrigin_free (p : Params) (enable : Enable) (t : Nat)
    (h : p.commonCE = false) : inputOrigin p enable t =
      if p.dataClockDelay ≤ t then some (t - p.dataClockDelay) else none := by
  have hm : multiplierEnable p enable = always := by
    cases ha : p.async <;> cases hp : p.pipelinedEnable <;>
      simp_all [Params.commonCE, multiplierEnable]
  have hd : adderEnable p enable = always := hm
  have hc : converterEnable p enable = always := hm
  simp only [inputOrigin, hm, hd, hc]
  change (serviceIndex p.convertDelay always t).bind (fun c =>
    (serviceIndex p.addDelay always c).bind (fun a =>
      (serviceIndex p.extraDelay always a).bind (fun x =>
        (serviceIndex p.mulDelay always x).bind (fun m =>
          serviceIndex p.inputDelay always m)))) = _
  simp only [serviceIndex_compose]
  exact serviceIndex_clock p.dataClockDelay t

theorem inputOrigin_sync (p : Params) (enable : Enable) (t : Nat)
    (hsync : p.async = false) :
    inputOrigin p enable t =
      if p.dataClockDelay ≤ t then some (t - p.dataClockDelay) else none :=
  inputOrigin_free p enable t (by simp [Params.commonCE, hsync])

theorem execute_sync (p : Params) (input : Stream InputWords) (enable : Enable) (t : Nat)
    (hsync : p.async = false) :
    executeData (generate p) input enable t =
      if p.dataClockDelay ≤ t then
        (input (t - p.dataClockDelay)).map
          (fun value => Packet.mk (t - p.dataClockDelay) (arithmeticSpec p value))
      else none := by
  rw [executeData_contract]
  unfold dataSpec
  rw [inputOrigin_sync p enable t hsync]
  simp [discardSum, hsync]
  split <;> rfl

theorem sync_startup (p : Params) (input : Stream InputWords) (enable : Enable) (t : Nat)
    (hsync : p.async = false) (hfill : t < p.dataClockDelay) :
    executeData (generate p) input enable t = none := by
  rw [execute_sync p input enable t hsync]
  simp [show ¬p.dataClockDelay ≤ t by omega]

/-- Every synchronous input event is delivered at its precise clock, for all
widths, numerical modes, conjugation and implementation selections. -/
theorem sync_delivery (p : Params) (input : Stream InputWords) (enable : Enable) (n : Nat)
    (hsync : p.async = false) :
    executeValid (generate p) enable (n + p.dataClockDelay) = none ∧
    executeData (generate p) input enable (n + p.dataClockDelay) =
      (input n).map (fun value => Packet.mk n (arithmeticSpec p value)) := by
  refine ⟨by simp [executeValid_contract, validSpec, hsync], ?_⟩
  rw [execute_sync p input enable (n + p.dataClockDelay) hsync]
  simp

theorem sync_identity_no_duplication (p : Params) (enable : Enable) (t u n : Nat)
    (hsync : p.async = false)
    (ht : inputOrigin p enable t = some n) (hu : inputOrigin p enable u = some n) :
    t = u := by
  rw [inputOrigin_sync p enable t hsync] at ht
  rw [inputOrigin_sync p enable u hsync] at hu
  split at ht <;> split at hu <;> simp_all <;> omega

theorem sync_identity_order (p : Params) (enable : Enable) (t u n m : Nat)
    (hsync : p.async = false) (htu : t < u)
    (ht : inputOrigin p enable t = some n) (hu : inputOrigin p enable u = some m) :
    n < m := by
  rw [inputOrigin_sync p enable t hsync] at ht
  rw [inputOrigin_sync p enable u hsync] at hu
  split at ht <;> split at hu <;> simp_all <;> omega

theorem clockEnable_zero (enable : Enable) : clockEnable 0 enable = enable := by
  funext t
  simp [clockEnable]

/-- Common CE stalls the embedded product bank along with the arithmetic. -/
theorem inputOrigin_common_enable (p : Params) (enable : Enable) (t : Nat)
    (hasync : p.async = true) (hcommon : p.pipelinedEnable = false) :
    inputOrigin p enable t =
      serviceIndex (p.mulDelay + p.extraDelay + p.addDelay + p.convertDelay) enable t := by
  have hi : p.inputDelay = 0 := by simp [Params.inputDelay, hasync, hcommon]
  simp only [inputOrigin, multiplierEnable, adderEnable, converterEnable,
    hasync, hcommon, Bool.false_eq_true, ite_false, ite_true, hi]
  change (serviceIndex p.convertDelay enable t).bind (fun c =>
    (serviceIndex p.addDelay enable c).bind (fun a =>
      (serviceIndex p.extraDelay enable a).bind (fun x =>
        (serviceIndex p.mulDelay enable x).bind (fun m => some m)))) = _
  simp only [bind_some_identity, serviceIndex_compose]

theorem pipelined_delivery (p : Params) (x : Stream InputWords) (e : Enable) (n : Nat)
    (ha : p.async = true) (hp : p.pipelinedEnable = true) :
    execute (generate p) x e (n + p.dataClockDelay) =
      ⟨(x n).map (fun w => ⟨n, arithmeticSpec p (if discardSum p e n then (0,0) else w)⟩),
       some (e n)⟩ := by
  rw [complete_contract]
  simp [dataSpec, validSpec, inputOrigin_free p e _ (by simp [Params.commonCE, hp]),
    ha, hp, clockEnable]

theorem admitted_delivery (p : Params) (x : Stream InputWords) (e : Enable) (n : Nat)
    (ha : p.async = true) (hp : p.pipelinedEnable = true) (hen : e n = true) :
    execute (generate p) x e (n + p.dataClockDelay) =
      ⟨(x n).map (fun w => ⟨n, arithmeticSpec p w⟩), some true⟩ := by
  rw [pipelined_delivery p x e n ha hp]
  simp [discardSum, hen]

theorem pipelined_startup (p : Params) (x : Stream InputWords) (e : Enable) (t : Nat)
    (ha : p.async = true) (hp : p.pipelinedEnable = true) (ht : t < p.dataClockDelay) :
    execute (generate p) x e t = ⟨none, some false⟩ := by
  rw [complete_contract]
  simp [dataSpec, validSpec, inputOrigin_free p e _ (by simp [Params.commonCE, hp]),
    ha, hp, clockEnable, Nat.not_le.mpr ht]

theorem pipelined_identity (p : Params) (e : Enable) (t n : Nat)
    (ha : p.async = true) (hp : p.pipelinedEnable = true) :
    (inputOrigin p e t = some n ∧ executeValid (generate p) e t = some true) ↔
      t = n + p.dataClockDelay ∧ e n = true := by
  rw [inputOrigin_free p e t (by simp [Params.commonCE, hp]), executeValid_contract]
  simp only [validSpec, ha, hp, Bool.and_true, ite_true, clockEnable]
  split
  · simp only [Option.some.injEq]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨by omega,h⟩
    · rintro ⟨rfl,h⟩
      simp [h]
  · simp
    omega

def serviceCount (enable : Enable) (t : Nat) : Nat := (admissions enable t).length

theorem serviceCount_step (enable : Enable) (t : Nat) :
    serviceCount enable (t + 1) = serviceCount enable t + if enable t then 1 else 0 := by
  by_cases h : enable t = true <;> simp [serviceCount, admissions, h]

theorem serviceCount_mono (enable : Enable) (s t : Nat) (h : s ≤ t) :
    serviceCount enable s ≤ serviceCount enable t := by
  induction t with
  | zero =>
    have hs : s = 0 := by omega
    subst s
    exact Nat.le_refl _
  | succ t ih =>
    by_cases hst : s ≤ t
    · have hh := ih hst
      rw [serviceCount_step]
      omega
    · have : s = t + 1 := by omega
      subst s
      exact Nat.le_refl _

/-- Characterize output identity by input-side service counts, without inspecting
any payload. This also distinguishes intentional holds from duplicate services. -/
theorem serviceIndex_iff (enable : Enable) (depth t n : Nat) :
    serviceIndex (depth + 1) enable t = some n ↔
      n < t ∧ enable n = true ∧
        serviceCount enable t = serviceCount enable (n + 1) + depth := by
  induction t generalizing depth with
  | zero => simp [serviceIndex, admissions]
  | succ t ih =>
    by_cases he : enable t = true
    · cases depth with
      | zero =>
        simp only [serviceIndex, admissions, he, ite_true, List.getElem?_cons_zero,
          Option.some.injEq]
        constructor
        · intro h; subst n; simp [he]
        · rintro ⟨hn, hen, hc⟩
          by_cases hnt : n < t
          · have hm := serviceCount_mono enable (n + 1) t (by omega)
            rw [serviceCount_step enable t, he] at hc
            simp only [ite_true] at hc
            omega
          · omega
      | succ d =>
        have hrec := ih d
        simp only [serviceIndex, admissions, he, ite_true, List.getElem?_cons_succ] at ⊢
        change serviceIndex (d + 1) enable t = some n ↔ _
        rw [hrec]
        rw [serviceCount_step enable t, he]
        simp only [ite_true]
        constructor
        · rintro ⟨hn, hen, hc⟩; exact ⟨by omega, hen, by omega⟩
        · rintro ⟨hn, hen, hc⟩
          have hnt : n < t := by
            apply Nat.lt_of_not_ge
            intro hnot
            have : n = t := by omega
            subst n
            rw [serviceCount_step enable t, he] at hc
            simp only [ite_true] at hc
            omega
          exact ⟨hnt, hen, by omega⟩
    · have hef : enable t = false := Bool.eq_false_iff.mpr he
      simp only [serviceIndex, admissions, he]
      change serviceIndex (depth + 1) enable t = some n ↔ _
      rw [ih depth, serviceCount_step enable t, hef]
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      constructor
      · rintro ⟨hn, hen, hc⟩; exact ⟨by omega, hen, hc⟩
      · rintro ⟨hn, hen, hc⟩
        have hnt : n < t := by
          apply Nat.lt_of_not_ge
          intro hnot
          have : n = t := by omega
          subst n
          simp [hef] at hen
        exact ⟨hnt, hen, hc⟩

theorem serviceCount_reaches (enable : Enable) (target T : Nat)
    (h : target ≤ serviceCount enable T) :
    ∃ t, t ≤ T ∧ serviceCount enable t = target := by
  induction T with
  | zero =>
    have : target = 0 := by simpa [serviceCount, admissions] using h
    exact ⟨0, Nat.le_refl _, by simp [this, serviceCount, admissions]⟩
  | succ T ih =>
    by_cases hp : target ≤ serviceCount enable T
    · obtain ⟨t, ht, heq⟩ := ih hp
      exact ⟨t, by omega, heq⟩
    · refine ⟨T + 1, Nat.le_refl _, ?_⟩
      have hs := serviceCount_step enable T
      split at hs <;> omega

/-- A precise sufficient service condition for every admitted positive-depth
input event. No output behavior is included in the assumptions. -/
theorem service_progress (enable : Enable) (depth n T : Nat)
    (hen : enable n = true)
    (hservice : serviceCount enable (n + 1) + depth ≤ serviceCount enable T) :
    ∃ t, n < t ∧ t ≤ T ∧ serviceIndex (depth + 1) enable t = some n := by
  obtain ⟨t, ht, hc⟩ := serviceCount_reaches enable
    (serviceCount enable (n + 1) + depth) T hservice
  have hnt : n < t := by
    apply Nat.lt_of_not_ge
    intro hnot
    have hm := serviceCount_mono enable t n (by omega)
    have hs := serviceCount_step enable n
    simp [hen] at hs
    omega
  exact ⟨t, hnt, ht, (serviceIndex_iff enable depth t n).2 ⟨hnt, hen, hc⟩⟩

theorem common_enable_progress (p : Params) (input : Stream InputWords)
    (enable : Enable) (n T depth : Nat) (words : InputWords)
    (ha : p.async = true) (hp : p.pipelinedEnable = false)
    (hd : p.mulDelay + p.extraDelay + p.addDelay + p.convertDelay = depth + 1)
    (hi : input n = some words) (hen : enable n = true)
    (hservice : serviceCount enable (n + 1) + depth ≤ serviceCount enable T) :
    ∃ t, n < t ∧ t ≤ T ∧ executeData (generate p) input enable t =
      some ⟨n, arithmeticSpec p words⟩ := by
  obtain ⟨t, hnt, ht, horigin⟩ := service_progress enable depth n T hen hservice
  refine ⟨t, hnt, ht, ?_⟩
  rw [executeData_contract]
  simp only [dataSpec, inputOrigin_common_enable p enable t ha hp, hd, horigin,
    Option.bind_some, hi, Option.map_some]
  simp [discardSum, hen]

/-- Every represented raw parameter tuple receives an explicit adapter outcome.
Only operational tuples execute a nonempty generated circuit. -/
inductive FamilyObservation where
  | empty
  | sourceAbort (reason : FrontResult)
  | boundary (issues : List AdapterIssue)
  | running (observation : Observation)
  deriving DecidableEq, Repr

def evaluateFamily (p : Params) (input : Stream InputWords) (enable : Enable) (t : Nat) :
    FamilyObservation :=
  match adapt p with
  | .empty => .empty
  | .sourceAbort reason => .sourceAbort reason
  | .boundary issues => .boundary issues
  | .operational => .running (execute (generate p) input enable t)

theorem family_contract (p : Params) (input : Stream InputWords) (enable : Enable) (t : Nat) :
    evaluateFamily p input enable t = match adapt p with
      | .empty => .empty
      | .sourceAbort reason => .sourceAbort reason
      | .boundary issues => .boundary issues
      | .operational => .running ⟨dataSpec p input enable t, validSpec p enable t⟩ := by
  unfold evaluateFamily
  cases adapt p <;> simp [complete_contract]

theorem empty_family (input : Stream InputWords) (enable : Enable) (t : Nat) :
    evaluateFamily maskDefaults input enable t = .empty := by
  simp [evaluateFamily, mask_default_adapter_empty]

def positiveLatencyMismatch : Params :=
  { fallbackDefaults with
    nBitsA := 8, nBitsB := 8, nBitsAb := 16,
    binPtA := 0, binPtB := 0, binPtAb := 0,
    async := true, pipelinedEnable := true, multLatency := 1,
    addLatency := 1, convLatency := 2, inLatency := 0 }

theorem positive_latency_valid_alignment :
    adapt positiveLatencyMismatch = .operational ∧
    validSpec positiveLatencyMismatch always 3 = some false ∧
    inputOrigin positiveLatencyMismatch always 3 = none ∧
    inputOrigin positiveLatencyMismatch always 4 = some 0 := by decide

def stalledEmbedded : Params :=
  { positiveLatencyMismatch with
    convLatency := 1,
    multiplierImplementation := "embedded multiplier core",
    pipelineCmultEn := true, pipelineLatency := 2 }

def twoCycleStall : Enable := fun t => decide (t ≠ 2 ∧ t ≠ 3)

theorem embedded_distinct_identity :
    adapt stalledEmbedded = .operational ∧
    inputOrigin stalledEmbedded twoCycleStall 7 = some 2 ∧
    inputOrigin stalledEmbedded twoCycleStall 8 = some 3 ∧
    validSpec stalledEmbedded twoCycleStall 7 = some false ∧
    validSpec stalledEmbedded twoCycleStall 8 = some false := by decide

theorem twoCycleStall_eventually_serves (t : Nat) (h : 4 ≤ t) :
    twoCycleStall t = true := by simp [twoCycleStall]; omega

/-- Equal payloads are distinguished by the independently propagated clock tag. -/
theorem equal_payloads_distinct_origins (p : Params) (words : InputWords)
    (hsync : p.async = false) :
    executeData (generate p) (fun _ => some words) always p.dataClockDelay =
      some ⟨0, arithmeticSpec p words⟩ ∧
    executeData (generate p) (fun _ => some words) always (1 + p.dataClockDelay) =
      some ⟨1, arithmeticSpec p words⟩ := by
  constructor
  · simpa using (sync_delivery p (fun _ => some words) always 0 hsync).2
  · simpa using (sync_delivery p (fun _ => some words) always 1 hsync).2

end Casper.CmultFamily

namespace Casper.CmultFamily
namespace Simulink
open Casper.Simulink

/-- Packed complex buses with separate enable and dvalid pins when present. -/
def inputs (p : Params) : Ports :=
  join (join (single (packed (2 * p.widthA))) (single (packed (2 * p.widthB))))
    (bus (Fin p.async.toNat) flagTy)

def outputs (p : Params) : Ports :=
  join (single (packed (2 * p.outWidth))) (bus (Fin p.hasDvalid.toNat) flagTy)

variable {p : Params}

def encode (x : Casper.Simulink.Stream (inputs p)) : Stream InputWords :=
  fun t => some (((x t).data (.inl (.inl ()))).toNat, ((x t).data (.inl (.inr ()))).toNat)

def enable (x : Casper.Simulink.Stream (inputs p)) : Enable := fun t =>
  if h : p.async then ((x t).data (.inr ⟨0, by simp [h]⟩)).getLsbD 0 else true

/-- Fill and failed numerical conversions read as zero. The origin tracks
clock service independently of the optional dvalid wire. -/
def frame (x : Casper.Simulink.Stream (inputs p)) (y : Observation) : PortFrame (outputs p) :=
  let bits := (y.data.bind fun e => e.value.toOption).getD 0
  ⟨Casper.Simulink.sumCase (fun _ => BitVec.ofNat (2 * p.outWidth) bits)
    (fun _ => BitVec.ofBool (y.dvalid.getD false)),
    (y.data.map fun e => (x e.origin).sync).getD false⟩

def block (p : Params) : SimulinkBlock (inputs p) (outputs p) :=
  ⟨fun x t => frame x (execute (generate p) (encode x) (enable x) t)⟩

theorem spec (p : Params) : Spec (block p) (fun x t => frame x
    ⟨dataSpec p (encode x) (enable x) t, validSpec p (enable x) t⟩) := by
  intro x
  funext t
  simp only [block, complete_contract]

theorem sync (p : Params) (h : p.commonCE = false) :
    SyncContract (block p) p.dataClockDelay := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec p x]
  funext t
  simp only [pulses, dataSpec, inputOrigin_free p _ t h, shift]
  split <;> rfl

end Simulink
end Casper.CmultFamily
