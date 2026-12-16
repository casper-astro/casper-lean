import CasperLean.Blocks.BiplexCplxUnscramblerInit
import CasperLean.Blocks.BiplexCplxUnscramblerPhase
import CasperLean.Blocks.BiplexCplxUnscramblerFamilyHistory

/-! Resolved integer-mask domain for the pinned m2025a initializer.
The negative-size/latency outcomes below classify the mathematical frontend
domain; they do not invent MATLAB exception strings or a vendor diagnostic.
Raw MATLAB expression evaluation and sample-period inference remain external.
-/
namespace Casper.BiplexCplxUnscrambler

open Casper.Blocks Casper.HW

/-- The four public mask fields, before the resolved-domain classification.
The Boolean constant is deliberately a separate, resolved vendor input. -/
structure RawParameters where
  fftSize : Int
  bramLatency : Int
  coeffsBitLimit : Int
  asyncText : String

/-- Actual SID 13 library-mask values. -/
def libraryDefaults : RawParameters := ⟨0, 3, 8, "off"⟩

/-- Values supplied by the initializer's fallback defaults list. -/
def initializerDefaults : RawParameters := ⟨2, 2, 8, "off"⟩

/-- Negative coefficient thresholds clamp to zero without changing the
storage decision for an integral positive FFT size. -/
def normalized (r : RawParameters) (constantDefault : Bool) : BiplexCplxUnscramblerP :=
  { FFTSize := r.fftSize.toNat
    bramLatency := r.bramLatency.toNat
    coeffsBitLimit := r.coeffsBitLimit.toNat
    async := r.asyncText == "on"
    syncEnableDefault := constantDefault }

inductive Resolution
  | cleared
  | outsideCounterWidth
  | outsideLatencyDomain
  | childRejected
  | active (parameters : BiplexCplxUnscramblerP)

/-- Only the child callbacks impose these bounds. In this drawing the
fanout and replication delays are zero and the address slice is F bits. -/
def childFits (r : RawParameters) : Prop :=
  r.bramLatency ≤ 2147483647 ∧ r.fftSize ≤ 9007199254740992

instance childFitsDecidable (r : RawParameters) : Decidable (childFits r) := by
  unfold childFits
  infer_instance

def resolve (r : RawParameters) (constantDefault : Bool) : Resolution :=
  if r.fftSize = 0 then .cleared
  else if r.bramLatency < 0 then .outsideLatencyDomain
  else if r.fftSize < 0 then .outsideCounterWidth
  else if childFits r then .active (normalized r constantDefault)
  else .childRejected

inductive Initialization
  | unchanged
  | wrongMask
  | resolved (result : Resolution)

def initializerOutcome (cached correctMask : Bool) (r : RawParameters) (d : Bool) : Initialization :=
  if !correctMask then .wrongMask
  else if r.fftSize ≠ 0 ∧ r.bramLatency < 0 then .resolved .outsideLatencyDomain
  else if cached then .unchanged else .resolved (resolve r d)

theorem initialization_partition (cached correctMask : Bool) (r : RawParameters) (d : Bool) :
    initializerOutcome cached correctMask r d =
      if correctMask = false then .wrongMask
      else if r.fftSize ≠ 0 ∧ r.bramLatency < 0 then .resolved .outsideLatencyDomain
      else if cached then .unchanged else .resolved (resolve r d) := by
  cases correctMask <;> rfl

theorem mask_precedes_cache (cached : Bool) (r : RawParameters) (d : Bool) :
    initializerOutcome cached false r d = .wrongMask := rfl

theorem zero_priority (r : RawParameters) (d : Bool) (h : r.fftSize = 0) :
    resolve r d = .cleared := by simp [resolve,h]

theorem negative_size (r : RawParameters) (d : Bool) (h : r.fftSize < 0)
    (hb : 0 ≤ r.bramLatency) : resolve r d = .outsideCounterWidth := by
  simp [resolve,h,show r.fftSize ≠ 0 by omega,show ¬r.bramLatency < 0 by omega]

theorem negative_latency (r : RawParameters) (d : Bool)
    (hf : r.fftSize ≠ 0) (hb : r.bramLatency < 0) :
    resolve r d = .outsideLatencyDomain ∧
    initializerOutcome true true r d = .resolved .outsideLatencyDomain := by
  simp [resolve,initializerOutcome,hb,hf]

theorem positive_resolves (r : RawParameters) (d : Bool)
    (hf : 0 < r.fftSize) (hb : 0 ≤ r.bramLatency) (hc : childFits r) :
    resolve r d = .active (normalized r d) := by
  simp [resolve,show r.fftSize ≠ 0 by omega,show ¬r.fftSize < 0 by omega,
    show ¬r.bramLatency < 0 by omega,hc]

theorem resolution_partition (r : RawParameters) (d : Bool) :
    (r.fftSize = 0 ∧ resolve r d = .cleared) ∨
    (r.fftSize ≠ 0 ∧ r.bramLatency < 0 ∧ resolve r d = .outsideLatencyDomain) ∨
    (r.fftSize < 0 ∧ 0 ≤ r.bramLatency ∧ resolve r d = .outsideCounterWidth) ∨
    (0 < r.fftSize ∧ 0 ≤ r.bramLatency ∧ ¬childFits r ∧ resolve r d = .childRejected) ∨
    (0 < r.fftSize ∧ 0 ≤ r.bramLatency ∧ childFits r ∧
      resolve r d = .active (normalized r d)) := by
  unfold resolve
  split_ifs <;> simp_all <;> omega

theorem normalized_positive (r : RawParameters) (d : Bool) (hf : 0 < r.fftSize) :
    0 < (normalized r d).FFTSize := by
  simp only [normalized]
  omega

/-- The source threshold after resolving a signed power-of-two exponent.
For a negative exponent, comparison with the positive fraction is exactly
strict positivity of the integral storage count. -/
def signedStorageThreshold (fftSize : Nat) (limit : Int) : Bool :=
  if limit < 0 then decide (0 < 2 ^ (fftSize - 1) * (fftSize - 1))
  else decide (2 ^ (fftSize - 1) * (fftSize - 1) ≥ 2 ^ limit.toNat)

theorem signed_threshold_normalized (r : RawParameters) (d : Bool) :
    signedStorageThreshold r.fftSize.toNat r.coeffsBitLimit =
      bcuBramMap (normalized r d) := by
  unfold signedStorageThreshold bcuBramMap normalized
  by_cases h : r.coeffsBitLimit < 0
  · have hz : r.coeffsBitLimit.toNat = 0 := by omega
    simp only [h, ite_true, hz, pow_zero]
    apply decide_eq_decide.mpr
    omega
  · simp [h]

inductive MapStorage
  | distributed
  | blockRam
  | blockRamWithMux
  deriving DecidableEq

def mapStorage (r : RawParameters) : MapStorage :=
  if signedStorageThreshold r.fftSize.toNat r.coeffsBitLimit then
    if r.fftSize.toNat - 1 > 11 then .blockRamWithMux else .blockRam
  else .distributed

def MapStorage.latency : MapStorage → Nat
  | .distributed => 0
  | .blockRam => 2
  | .blockRamWithMux => 3

theorem map_latency_correspondence (r : RawParameters) (d : Bool) :
    (mapStorage r).latency = bcuMapLatency (normalized r d) := by
  unfold mapStorage bcuMapLatency
  rw [signed_threshold_normalized r d]
  change (if bcuBramMap (normalized r d) then
      if (normalized r d).FFTSize - 1 > 11 then MapStorage.blockRamWithMux
        else MapStorage.blockRam
      else MapStorage.distributed).latency =
    (if bcuBramMap (normalized r d) then
      if (normalized r d).FFTSize - 1 > 11 then 3 else 2 else 0)
  cases hb : bcuBramMap (normalized r d)
  · simp [MapStorage.latency]
  · by_cases hm : (normalized r d).FFTSize - 1 > 11 <;>
      simp [hm, MapStorage.latency]

/-- Pin every field, including the storage threshold and the async spelling. -/
theorem defaults_exact :
    initializerDefaults = { fftSize := 2, bramLatency := 2, coeffsBitLimit := 8, asyncText := "off" } ∧
    libraryDefaults = { fftSize := 0, bramLatency := 3, coeffsBitLimit := 8, asyncText := "off" } :=
  ⟨rfl, rfl⟩

theorem defaults_distinguished :
    libraryDefaults.fftSize = 0 ∧ libraryDefaults.bramLatency = 3 ∧
    initializerDefaults.fftSize = 2 ∧ initializerDefaults.bramLatency = 2 := by
  decide

theorem empty_default_witness (d : Bool) : resolve libraryDefaults d = .cleared := by
  rfl

theorem async_exact (r : RawParameters) (d : Bool) :
    (normalized r d).async = true ↔ r.asyncText = "on" := by
  simp [normalized]

theorem map_storage_witnesses :
    mapStorage ⟨3, 0, 8, "off"⟩ = .distributed ∧
    mapStorage ⟨2, 0, 0, "on"⟩ = .blockRam ∧
    mapStorage ⟨13, 0, 0, "on"⟩ = .blockRamWithMux ∧
    mapStorage ⟨1, 0, -1, "on"⟩ = .distributed ∧
    mapStorage ⟨2, 0, -1, "on"⟩ = .blockRam := by
  decide

theorem zero_ignores_unused_latency (d : Bool) :
    resolve ⟨0, -7, -12, "on"⟩ d = .cleared := rfl

/-- A genuine reset overrides a simultaneous disabled asynchronous clock. -/
theorem phase_reset_priority (p : BiplexCplxUnscramblerP) (rst en : Nat → Bool)
    (t : Nat) (hr : rst t = true) : bcuPhase p rst en (t+1) = 0 := by
  simp [bcuPhase, twiddleStageTwoPhase, hr]

theorem phase_stall_holds (p : BiplexCplxUnscramblerP) (rst en : Nat → Bool)
    (t : Nat) (ha : p.async = true) (hr : rst t = false) (he : en t = false) :
    bcuPhase p rst en (t+1) = bcuPhase p rst en t := by
  simp [bcuPhase, twiddleStageTwoPhase, ha, hr, he]

/-- Counter recovery under an input-side continuous-service interval, for
either async setting. Earlier reset, enable and data history is unrestricted. -/
theorem phase_after_service (p : BiplexCplxUnscramblerP) (rst en : Nat → Bool)
    (marker T j : Nat)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s = syncImpulse marker s)
    (he : p.async = true → ∀ s, marker < s → s ≤ T → en s = true)
    (ht : marker+1+j ≤ T) :
    bcuPhase p rst en (marker+1+j) = j % 2^p.FFTSize := by
  revert ht
  induction j with
  | zero =>
      intro ht
      have hm := hr marker (Nat.le_refl _) (by omega)
      simp [bcuPhase, twiddleStageTwoPhase, hm, syncImpulse]
  | succ j ih =>
      intro ht
      have hp := ih (by omega)
      have hs : rst (marker+1+j) = false := by
        rw [hr (marker+1+j) (by omega) (by omega)]
        simp [syncImpulse, show marker+1+j ≠ marker by omega]
      have he' : (p.async && !en (marker+1+j)) = false := by
        cases ha : p.async
        · simp
        · simp [he ha (marker+1+j) (by omega) (by omega)]
      change twiddleStageTwoPhase p.FFTSize p.async rst en ((marker+1+j)+1) = _
      change twiddleStageTwoPhase p.FFTSize p.async rst en (marker+1+j) = _ at hp
      simp [twiddleStageTwoPhase, hs, he', hp, Nat.add_mod]

theorem selector_after_service (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (rst en : Nat → Bool) (marker T j : Nat)
    (hr : ∀ s, marker ≤ s → s ≤ T → rst s = syncImpulse marker s)
    (he : p.async = true → ∀ s, marker < s → s ≤ T → en s = true)
    (ht : marker+1+j ≤ T) :
    bcuSelect p rst en (marker+1+j) = (j % 2^p.FFTSize) / 2^(p.FFTSize-1) := by
  rw [bcuSelect_div p hn, phase_after_service p rst en marker T j hr he ht]

end Casper.BiplexCplxUnscrambler
