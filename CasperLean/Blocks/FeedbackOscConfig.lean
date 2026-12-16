import CasperLean.Blocks.FeedbackOscArithmetic

/-!
Resolved public configuration and source drawing for
`casper_library_downconverter/feedback_osc` on branch `refs/heads/m2025a`
(a branch, not a tag), pinned at commit 6989d899ee09873333fdad1b6c182869bcfa027f. The public generated mask has twelve
parameters. `async` and `misc` are not public parameters: both are `on` fallbacks.
The arithmetic interpreter supplies the resolved ROM/rotation words separately;
MATLAB expression evaluation and transcendental coefficient generation remain
external source-to-model boundaries.
-/
namespace Casper.FeedbackOsc

inductive MemoryKind where
  | distributed | blockRam
  deriving DecidableEq, Repr

/-- Integer fields retain invalid and zero cases rather than coercing them away.
`phaseInitial` is a resolved rational phase in turns; all finite binary floating
point source values have such a representation. -/
structure Parameters where
  nBits : Int := 18
  rotationBits : Int := 25
  phaseInitial : Rat := 0
  phaseStepBits : Int := 8
  phaseStepsBits : Int := 8
  refBits : Int := 1
  bramLatency : Int := 3
  multLatency : Int := 2
  addLatency : Int := 1
  convLatency : Int := 1
  memory : MemoryKind := .distributed
  quantization : Rounding := .nearestAway
  deriving DecidableEq, Repr

def fallbackParameters : Parameters := {}

/-- The public library drawing is initially empty; its defaults differ from the
initializer fallback in width, BRAM latency, conversion latency, and rounding. -/
def libraryParameters : Parameters :=
  { nBits := 0, bramLatency := 2, convLatency := 2,
    quantization := .nearestEven }

/-- All twelve initializer fields in mask order, without record defaults. -/
theorem fallback_parameters_exact :
    fallbackParameters =
      ⟨18, 25, 0, 8, 8, 1, 3, 2, 1, 1, .distributed, .nearestAway⟩ := rfl

/-- The generated library instance has its own twelve concrete values. -/
theorem library_parameters_exact :
    libraryParameters =
      ⟨0, 25, 0, 8, 8, 1, 2, 2, 1, 2, .distributed, .nearestEven⟩ := rfl

def clampedReferences (p : Parameters) : Int := max p.refBits 1

def fullLoopLatency (p : Parameters) : Int :=
  6 + p.multLatency + p.addLatency + p.convLatency

def compressedLoopLatency (p : Parameters) : Int :=
  5 + p.multLatency + p.convLatency

/-- Exact ceiling of base-two logarithm on positive integer arguments. Zero is
given a total mathematical value, but `chooseTiming` never treats it as a legal
MATLAB logarithm argument. -/
def ceilingLogTwo (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

theorem log_two_upper_bound (n : Nat) (_hn : 0 < n) :
    n < 2 ^ (Nat.log2 n + 1) := by
  exact Nat.lt_log2_self

theorem log_two_lower_bound (n : Nat) (hn : 0 < n) :
    2 ^ Nat.log2 n ≤ n := by
  exact Nat.log2_self_le (by omega)

/-- The interleaving memory has at least as many addresses as the full loop's
clock latency; this numerical fact is proved from the executable log2 routine. -/
theorem ceiling_log_covers (n : Nat) (_hn : 0 < n) :
    n ≤ 2 ^ ceilingLogTwo n := by
  unfold ceilingLogTwo
  split
  · simp only [Nat.pow_zero]
    omega
  · have hpred : 0 < n - 1 := by omega
    have hu := log_two_upper_bound (n - 1) hpred
    omega

theorem ceiling_log_le_iff (n k : Nat) :
    ceilingLogTwo n ≤ k ↔ n ≤ 2 ^ k := by
  unfold ceilingLogTwo
  split
  · rename_i hn
    constructor
    · intro _
      exact Nat.le_trans hn (Nat.one_le_pow k 2 (by decide))
    · intro _
      exact Nat.zero_le k
  · rename_i hn
    have hp : n - 1 ≠ 0 := by omega
    constructor
    · intro hk
      have hl : Nat.log2 (n - 1) < k := by omega
      have hb := (Nat.log2_lt hp).mp hl
      omega
    · intro hk
      have hb : n - 1 < 2 ^ k := by omega
      have hl := (Nat.log2_lt hp).mpr hb
      omega

structure TimingChoice where
  wcl : Nat
  wclBits : Nat
  muxLatency : Nat
  workingLatency : Nat
  addLatency : Int
  compressed : Bool
  deriving DecidableEq, Repr

def fullTiming (p : Parameters) : TimingChoice :=
  { wcl := (fullLoopLatency p).toNat
    wclBits := ceilingLogTwo (fullLoopLatency p).toNat
    muxLatency := 2, workingLatency := 2,
    addLatency := p.addLatency, compressed := false }

def shortTiming (p : Parameters) : TimingChoice :=
  { wcl := (compressedLoopLatency p).toNat
    wclBits := ceilingLogTwo (compressedLoopLatency p).toNat
    muxLatency := 1, workingLatency := 1,
    addLatency := 1, compressed := true }

def fitsPeriod (p : Parameters) (t : TimingChoice) : Prop :=
  (t.wclBits : Int) + clampedReferences p < p.phaseStepsBits

instance (p : Parameters) (t : TimingChoice) : Decidable (fitsPeriod p t) :=
  inferInstanceAs (Decidable ((t.wclBits : Int) + clampedReferences p < p.phaseStepsBits))

inductive TimingResult where
  | logDomainBoundary
  | tooManyReferences
  | chosen (timing : TimingChoice)
  deriving DecidableEq, Repr

/-- Source order: full timing, conditional reduction, second fit test. An
undefined/nonpositive logarithm is explicitly an adapter boundary, not a source
`error` command invented by this model. -/
def chooseTiming (p : Parameters) : TimingResult :=
  if fullLoopLatency p ≤ 0 then .logDomainBoundary
  else if fitsPeriod p (fullTiming p) then .chosen (fullTiming p)
  else if compressedLoopLatency p ≤ 0 then .logDomainBoundary
  else if fitsPeriod p (shortTiming p) then .chosen (shortTiming p)
  else .tooManyReferences

/-- Declarative source branch specification. It states the guard outcomes and
chosen latency tuple without calling the timing resolver. -/
def TimingSpecification (p : Parameters) : TimingResult → Prop
  | .logDomainBoundary => fullLoopLatency p ≤ 0 ∨
      (0 < fullLoopLatency p ∧ ¬fitsPeriod p (fullTiming p) ∧ compressedLoopLatency p ≤ 0)
  | .tooManyReferences => 0 < fullLoopLatency p ∧ ¬fitsPeriod p (fullTiming p) ∧
      0 < compressedLoopLatency p ∧ ¬fitsPeriod p (shortTiming p)
  | .chosen t =>
      (0 < fullLoopLatency p ∧ fitsPeriod p (fullTiming p) ∧ t = fullTiming p) ∨
      (0 < fullLoopLatency p ∧ ¬fitsPeriod p (fullTiming p) ∧
        0 < compressedLoopLatency p ∧ fitsPeriod p (shortTiming p) ∧ t = shortTiming p)

theorem timing_configuration_contract (p : Parameters) :
    TimingSpecification p (chooseTiming p) := by
  unfold chooseTiming
  split
  · rename_i hp
    exact Or.inl hp
  · rename_i hp
    split
    · rename_i hf
      exact Or.inl ⟨by omega, hf, rfl⟩
    · rename_i hf
      split
      · rename_i hs
        exact Or.inr ⟨by omega, hf, hs⟩
      · rename_i hs
        split
        · rename_i hc
          exact Or.inr ⟨by omega, hf, by omega, hc, rfl⟩
        · rename_i hc
          exact ⟨by omega, hf, by omega, hc⟩

inductive ConfigError where
  | logarithmDomain
  | negativeBramLatency
  deriving DecidableEq, Repr

inductive SourceError where
  | calibrationSize
  | packedWidthAbove64
  | invalidWidth
  | invalidBramLatency
  | invalidChildLatency
  | inexactSliceOffset
  deriving DecidableEq, Repr

structure Effective where
  parameters : Parameters
  timing : TimingChoice
  refBits : Nat
  deriving DecidableEq, Repr

def effective (p : Parameters) (t : TimingChoice) : Effective :=
  ⟨p, t, (clampedReferences p).toNat⟩

inductive ConfigResult where
  | sourceError (error : SourceError)
  | adapterError (error : ConfigError)
  | empty
  | ready (config : Effective)
  deriving DecidableEq, Repr

def maximumBram (t : TimingChoice) : Int := (t.wcl : Int) - t.muxLatency

/-- The final compressed tuple is still inspected when the retry fails. -/
def afterTiming (p : Parameters) (t : TimingChoice) : ConfigResult :=
  if p.bramLatency > maximumBram t then .sourceError .invalidBramLatency
  else if p.rotationBits ≤ 0 ∨ ¬fitsPeriod p t then .sourceError .calibrationSize
  else if p.bramLatency < 0 then .adapterError .negativeBramLatency
  else if p.multLatency < 0 ∨ t.addLatency < 0 ∨ p.convLatency < 0 then
    .sourceError .invalidChildLatency
  else if 4 * p.rotationBits > 9007199254740992 then .sourceError .inexactSliceOffset
  else .ready (effective p t)

def resolveConfig (p : Parameters) : ConfigResult :=
  if p.nBits = 0 ∨ p.rotationBits = 0 then .empty
  else if p.nBits < 0 then .sourceError .invalidWidth
  else if 32 < p.nBits then .sourceError .packedWidthAbove64
  else match chooseTiming p with
    | .logDomainBoundary => .adapterError .logarithmDomain
    | .tooManyReferences => afterTiming p (shortTiming p)
    | .chosen t => afterTiming p t

/-- Includes cmult's effective latency checks and the four signed divisions
of its rotation operand. The latter use bus_expand's exact uint64 offsets. -/
def PrimitiveDomain (p : Parameters) (t : TimingChoice) : Prop :=
  0 < p.nBits ∧ p.nBits ≤ 32 ∧ 0 < p.rotationBits ∧
  0 ≤ p.bramLatency ∧ 0 ≤ p.multLatency ∧ 0 ≤ t.addLatency ∧
  0 ≤ p.convLatency ∧ p.bramLatency + (t.muxLatency : Int) ≤ (t.wcl : Int) ∧
  4 * p.rotationBits ≤ 9007199254740992

theorem references_clamped_positive (p : Parameters) :
    1 ≤ clampedReferences p := by
  simp only [clampedReferences, Int.max_def]
  split <;> omega

theorem references_below_one (p : Parameters) (h : p.refBits < 1) :
    clampedReferences p = 1 := by
  simp only [clampedReferences, Int.max_def]
  split <;> omega

theorem references_at_least_one (p : Parameters) (h : 1 ≤ p.refBits) :
    clampedReferences p = p.refBits := by
  simp only [clampedReferences, Int.max_def]
  split <;> omega

theorem full_loop_sum (p : Parameters) :
    fullLoopLatency p = 1 + 2 + (1 + p.multLatency) + p.addLatency + p.convLatency + 2 := by
  simp only [fullLoopLatency]
  omega

theorem compressed_loop_sum (p : Parameters) :
    compressedLoopLatency p = 1 + 1 + (1 + p.multLatency) + 1 + p.convLatency + 1 := by
  simp only [compressedLoopLatency]
  omega

theorem full_timing_selected (p : Parameters)
    (hp : 0 < fullLoopLatency p) (hf : fitsPeriod p (fullTiming p)) :
    chooseTiming p = .chosen (fullTiming p) := by
  simp [chooseTiming, hf, show ¬fullLoopLatency p ≤ 0 by omega]

theorem compressed_timing_selected (p : Parameters)
    (hp : 0 < fullLoopLatency p) (hf : ¬fitsPeriod p (fullTiming p))
    (hs : 0 < compressedLoopLatency p) (hc : fitsPeriod p (shortTiming p)) :
    chooseTiming p = .chosen (shortTiming p) := by
  simp [chooseTiming, hf, hc, show ¬fullLoopLatency p ≤ 0 by omega,
    show ¬compressedLoopLatency p ≤ 0 by omega]

theorem failed_second_fit (p : Parameters)
    (hp : 0 < fullLoopLatency p) (hf : ¬fitsPeriod p (fullTiming p))
    (hs : 0 < compressedLoopLatency p) (hc : ¬fitsPeriod p (shortTiming p)) :
    chooseTiming p = .tooManyReferences := by
  simp [chooseTiming, hf, hc, show ¬fullLoopLatency p ≤ 0 by omega,
    show ¬compressedLoopLatency p ≤ 0 by omega]

theorem timing_partition (p : Parameters) :
    chooseTiming p = .logDomainBoundary ∨ chooseTiming p = .tooManyReferences ∨
    (∃ t, chooseTiming p = .chosen t) := by
  cases h : chooseTiming p with
  | logDomainBoundary => exact Or.inl rfl
  | tooManyReferences => exact Or.inr (Or.inl rfl)
  | chosen t => exact Or.inr (Or.inr ⟨t, rfl⟩)

theorem chosen_timing_fits (p : Parameters) (t : TimingChoice)
    (h : chooseTiming p = .chosen t) : fitsPeriod p t := by
  unfold chooseTiming at h
  split at h
  · contradiction
  · split at h
    · cases h
      assumption
    · split at h
      · contradiction
      · split at h
        · cases h
          assumption
        · contradiction

theorem chosen_timing_structure (p : Parameters) (t : TimingChoice)
    (h : chooseTiming p = .chosen t) : t = fullTiming p ∨ t = shortTiming p := by
  unfold chooseTiming at h
  split at h
  · contradiction
  · split at h
    · cases h
      exact Or.inl rfl
    · split at h
      · contradiction
      · split at h
        · cases h
          exact Or.inr rfl
        · contradiction

theorem chosen_timing_log (p : Parameters) (t : TimingChoice)
    (h : chooseTiming p = .chosen t) : t.wclBits = ceilingLogTwo t.wcl := by
  rcases chosen_timing_structure p t h with rfl | rfl <;> rfl

theorem chosen_loop_fits_memory (p : Parameters) (t : TimingChoice)
    (h : chooseTiming p = .chosen t) : t.wcl ≤ 2 ^ t.wclBits := by
  rw [chosen_timing_log p t h]
  exact (ceiling_log_le_iff t.wcl (ceilingLogTwo t.wcl)).mp (Nat.le_refl _)

theorem empty_before_preflight (p : Parameters) (hz : p.nBits = 0 ∨ p.rotationBits = 0) :
    resolveConfig p = .empty := by simp [resolveConfig, hz]

theorem empty_after_fit (p : Parameters) (t : TimingChoice)
    (_h : chooseTiming p = .chosen t) (hz : p.nBits = 0 ∨ p.rotationBits = 0) :
    resolveConfig p = .empty := empty_before_preflight p hz

theorem width_preflight (p : Parameters) (hr : p.rotationBits ≠ 0) :
    (p.nBits < 0 → resolveConfig p = .sourceError .invalidWidth) ∧
    (32 < p.nBits → resolveConfig p = .sourceError .packedWidthAbove64) := by
  constructor <;> intro hn <;> simp [resolveConfig, hr, show p.nBits ≠ 0 by omega, hn]
  omega

def finalSchedule (p : Parameters) : Option TimingChoice :=
  match chooseTiming p with
  | .logDomainBoundary => none
  | .tooManyReferences => some (shortTiming p)
  | .chosen t => some t

theorem preflight_order (p : Parameters) (hn : 0 < p.nBits) (hw : p.nBits ≤ 32)
    (hr : p.rotationBits ≠ 0) (t : TimingChoice) (ht : finalSchedule p = some t) :
    resolveConfig p = afterTiming p t := by
  simp [resolveConfig, hr, show p.nBits ≠ 0 by omega, show ¬p.nBits < 0 by omega,
    show ¬32 < p.nBits by omega]
  unfold finalSchedule at ht
  cases hh : chooseTiming p <;> simp [hh] at ht <;> subst t <;> rfl

theorem bram_rejection_iff (p : Parameters) (hn : 0 < p.nBits) (hw : p.nBits ≤ 32)
    (hr : p.rotationBits ≠ 0) (t : TimingChoice) (ht : finalSchedule p = some t) :
    resolveConfig p = .sourceError .invalidBramLatency ↔
      p.bramLatency > (t.wcl : Int) - t.muxLatency := by
  rw [preflight_order p hn hw hr t ht]
  unfold afterTiming maximumBram
  repeat' split
  all_goals simp_all

theorem failed_retry_priority (p : Parameters) (hn : 0 < p.nBits) (hw : p.nBits ≤ 32)
    (hr : p.rotationBits ≠ 0) (ht : chooseTiming p = .tooManyReferences) :
    resolveConfig p = if p.bramLatency > maximumBram (shortTiming p)
      then .sourceError .invalidBramLatency else .sourceError .calibrationSize := by
  have hs := timing_configuration_contract p
  rw [ht] at hs
  rw [preflight_order p hn hw hr (shortTiming p) (by simp [finalSchedule, ht])]
  simp [afterTiming, show ¬fitsPeriod p (shortTiming p) from hs.2.2.2]

theorem productive_configuration (p : Parameters) (t : TimingChoice)
    (ht : chooseTiming p = .chosen t) (hd : PrimitiveDomain p t) :
    resolveConfig p = .ready (effective p t) := by
  rcases hd with ⟨hn, hw, hr, hb, hm, ha, hc, hd, hs⟩
  rw [preflight_order p hn hw (by omega) t (by simp [finalSchedule, ht])]
  simp only [afterTiming, maximumBram, chosen_timing_fits p t ht, not_true_eq_false, or_false]
  repeat' split
  all_goals first | rfl | omega

theorem after_timing_ready_properties (p : Parameters) (t : TimingChoice)
    (e : Effective) (hn : 0 < p.nBits) (hw : p.nBits ≤ 32)
    (h : afterTiming p t = .ready e) :
    PrimitiveDomain p t ∧ e = effective p t := by
  unfold afterTiming maximumBram at h
  repeat' split at h
  all_goals try contradiction
  cases h
  exact ⟨by unfold PrimitiveDomain; omega, rfl⟩

theorem resolved_configuration_iff (p : Parameters) (e : Effective) :
    resolveConfig p = .ready e ↔
    ∃ t, chooseTiming p = .chosen t ∧ PrimitiveDomain p t ∧ e = effective p t := by
  constructor
  · intro h
    have hr : p.rotationBits ≠ 0 := fun h0 => by rw [empty_before_preflight p (.inr h0)] at h; contradiction
    have hn : 0 < p.nBits := by
      apply Classical.byContradiction; intro h0; simp only [Int.not_lt] at h0
      rcases (show p.nBits = 0 ∨ p.nBits < 0 by omega) with hz | hn
      · rw [empty_before_preflight p (.inl hz)] at h; contradiction
      · rw [(width_preflight p hr).1 hn] at h; contradiction
    have hw : p.nBits ≤ 32 := by
      apply Classical.byContradiction; intro h0; simp only [Int.not_le] at h0
      rw [(width_preflight p hr).2 h0] at h; contradiction
    cases ht : chooseTiming p with
    | logDomainBoundary => simp [resolveConfig, ht, hr, show p.nBits ≠ 0 by omega,
        show ¬p.nBits < 0 by omega, show ¬32 < p.nBits by omega] at h
    | tooManyReferences =>
      rw [failed_retry_priority p hn hw hr ht] at h
      split at h <;> contradiction
    | chosen t =>
      rw [preflight_order p hn hw hr t (by simp [finalSchedule, ht])] at h
      exact ⟨t, rfl, after_timing_ready_properties p t e hn hw h⟩
  · rintro ⟨t, ht, hd, rfl⟩
    exact productive_configuration p t ht hd

theorem ready_parameters_preserved (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) : e.parameters = p := by
  rcases (resolved_configuration_iff p e).mp h with ⟨t, _, _, rfl⟩
  rfl

theorem ready_positive_widths (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) : 0 < p.nBits ∧ p.nBits ≤ 32 ∧ 0 < p.rotationBits := by
  rcases (resolved_configuration_iff p e).mp h with ⟨t, _, hd, _⟩
  exact ⟨hd.1, hd.2.1, hd.2.2.1⟩

theorem ready_choice_slice_positive (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) :
    0 < p.phaseStepsBits - ((e.timing.wclBits : Int) + clampedReferences p) := by
  rcases (resolved_configuration_iff p e).mp h with ⟨t, ht, _, rfl⟩
  have hf := chosen_timing_fits p t ht
  unfold fitsPeriod at hf
  simp only [effective]
  omega

theorem ready_reference_count_positive (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) : 1 ≤ e.refBits := by
  rcases (resolved_configuration_iff p e).mp h with ⟨t, _, _, rfl⟩
  have hr := references_clamped_positive p
  simp only [effective]
  omega

theorem configuration_partition (p : Parameters) :
    (∃ e, resolveConfig p = .sourceError e) ∨
    (∃ e, resolveConfig p = .adapterError e) ∨
    resolveConfig p = .empty ∨ (∃ e, resolveConfig p = .ready e) := by
  cases h : resolveConfig p with
  | sourceError e => exact Or.inl ⟨e, rfl⟩
  | adapterError e => exact Or.inr (Or.inl ⟨e, rfl⟩)
  | empty => exact Or.inr (Or.inr (Or.inl rfl))
  | ready e => exact Or.inr (Or.inr (Or.inr ⟨e, rfl⟩))

theorem compressed_overrides_adder (p : Parameters) :
    (shortTiming p).addLatency = 1 ∧ (shortTiming p).muxLatency = 1 ∧
    (shortTiming p).workingLatency = 1 := ⟨rfl, rfl, rfl⟩

theorem fallback_is_ready :
    resolveConfig fallbackParameters = .ready (effective fallbackParameters (fullTiming fallbackParameters)) := by decide

theorem library_is_empty : resolveConfig libraryParameters = .empty := by decide

theorem fallback_timing :
    (fullTiming fallbackParameters).wcl = 10 ∧
    (fullTiming fallbackParameters).wclBits = 4 := by decide

/-- Compression matters: with five period bits the original 10-clock loop does
not fit, whereas the 8-clock compressed loop does. -/
def compressedWitness : Parameters := { phaseStepsBits := 5 }

theorem compressed_witness_ready :
    resolveConfig compressedWitness = .ready (effective compressedWitness (shortTiming compressedWitness)) := by decide

theorem compressed_witness_timing :
    (shortTiming compressedWitness).wcl = 8 ∧
    (shortTiming compressedWitness).wclBits = 3 := by decide

theorem empty_bypasses_bad_period :
    resolveConfig { libraryParameters with phaseStepsBits := 4 } = .empty := by decide

theorem negative_reference_clamped_witness :
    resolveConfig { fallbackParameters with refBits := -10 } =
      .ready (effective { fallbackParameters with refBits := -10 }
        (fullTiming { fallbackParameters with refBits := -10 })) := by decide

theorem too_wide_reference_pack_rejected :
    resolveConfig { fallbackParameters with nBits := 33 } = .sourceError .packedWidthAbove64 := by decide

theorem excessive_bram_rejected :
    resolveConfig { fallbackParameters with bramLatency := 9 } = .sourceError .invalidBramLatency := by decide

theorem zero_width_ignores_child_latencies :
    resolveConfig { libraryParameters with bramLatency := -10 } = .empty := by decide

/-- Positive data/rotation widths form an open useful family, not just one
default witness; all three rounding and both memory implementations are kept. -/
def widthWitness (n r : Int) (q : Rounding) (m : MemoryKind) : Parameters :=
  { nBits := n, rotationBits := r, quantization := q, memory := m }

theorem widths_productive (n r : Int) (q : Rounding) (m : MemoryKind)
    (hn : 0 < n) (hnmax : n ≤ 32) (hr : 0 < r) (hs : 4 * r ≤ 9007199254740992) :
    resolveConfig (widthWitness n r q m) =
      .ready (effective (widthWitness n r q m) (fullTiming (widthWitness n r q m))) := by
  apply productive_configuration
  · apply full_timing_selected
    · simp [fullLoopLatency, widthWitness]
    · simp [fitsPeriod, fullTiming, fullLoopLatency, widthWitness,
        clampedReferences, ceilingLogTwo, Nat.log2_def]
  · simp [PrimitiveDomain, widthWitness, fullTiming, fullLoopLatency, hn, hnmax, hr, hs]

def inputPorts : List String := ["sync", "en", "misci"]
def outputPorts : List String := ["sync_out", "cos", "-sin", "dvalid", "misco"]

theorem public_interface : inputPorts.length = 3 ∧ outputPorts.length = 5 ∧
    outputPorts[1]? = some "cos" ∧ outputPorts[2]? = some "-sin" := by decide

def publicLatency (e : Effective) : Nat := e.timing.wcl + 1
def addressDelay (e : Effective) : Int :=
  maximumBram e.timing - e.parameters.bramLatency
def selectionDelay (e : Effective) : Int :=
  (e.timing.wcl : Int) - 2 - (e.timing.muxLatency : Int)

theorem reference_path_alignment (e : Effective) :
    addressDelay e + e.parameters.bramLatency + (e.timing.muxLatency : Int) = e.timing.wcl := by
  simp only [addressDelay, maximumBram]
  omega

theorem ready_address_delay (p : Parameters) (e : Effective)
    (h : resolveConfig p = .ready e) :
    0 ≤ p.bramLatency ∧ p.bramLatency ≤ maximumBram e.timing ∧
    0 ≤ addressDelay e ∧
    addressDelay e + p.bramLatency + e.timing.muxLatency = (e.timing.wcl : Int) ∧
    (addressDelay e = 0 ↔ p.bramLatency = maximumBram e.timing) := by
  rcases (resolved_configuration_iff p e).mp h with ⟨t, _, hd, rfl⟩
  simp only [PrimitiveDomain] at hd
  simp only [effective, addressDelay, maximumBram]
  omega

theorem bram_limits :
    resolveConfig { fallbackParameters with bramLatency := 8 } =
      .ready (effective { fallbackParameters with bramLatency := 8 } (fullTiming fallbackParameters)) ∧
    resolveConfig { compressedWitness with bramLatency := 8 } = .sourceError .invalidBramLatency ∧
    resolveConfig { compressedWitness with phaseStepsBits := 4, bramLatency := 8 } =
      .sourceError .invalidBramLatency := by decide

theorem selector_path_alignment (e : Effective) :
    1 + selectionDelay e + 1 + (e.timing.muxLatency : Int) = e.timing.wcl := by
  simp only [selectionDelay]
  omega

theorem public_extra_register (e : Effective) :
    publicLatency e = e.timing.wcl + 1 := rfl

structure NodeDescriptor where
  name : String
  blockType : String
  deriving DecidableEq, Repr

def sourceNodes : List NodeDescriptor := [
  ⟨"sync", "built-in/Inport"⟩, ⟨"en", "built-in/Inport"⟩,
  ⟨"misci", "built-in/Inport"⟩, ⟨"count", "xbsIndex_r4/Counter"⟩,
  ⟨"choice", "xbsIndex_r4/Slice"⟩, ⟨"segment", "xbsIndex_r4/Slice"⟩,
  ⟨"offset", "xbsIndex_r4/Slice"⟩, ⟨"concat", "xbsIndex_r4/Concat"⟩,
  ⟨"dconcat", "xbsIndex_r4/Delay"⟩, ⟨"constant", "xbsIndex_r4/Constant"⟩,
  ⟨"select", "xbsIndex_r4/Relational"⟩, ⟨"dselect", "xbsIndex_r4/Delay"⟩,
  ⟨"sel_replicate", "casper_library_bus/bus_replicate"⟩,
  ⟨"reference_values", "xbsIndex_r4/ROM"⟩,
  ⟨"doffset0", "xbsIndex_r4/Delay"⟩, ⟨"doffset1", "xbsIndex_r4/Delay"⟩,
  ⟨"working_values", "xbsIndex_r4/Dual Port RAM"⟩,
  ⟨"arnold", "built-in/Terminator"⟩,
  ⟨"rotation_real", "xbsIndex_r4/Constant"⟩,
  ⟨"rotation_imag", "xbsIndex_r4/Constant"⟩,
  ⟨"ri_to_c", "casper_library_misc/ri_to_c"⟩,
  ⟨"cmult", "casper_library_multipliers/cmult"⟩,
  ⟨"outmux", "casper_library_bus/bus_mux"⟩,
  ⟨"dcoeffs", "xbsIndex_r4/Delay"⟩,
  ⟨"c_to_ri", "casper_library_misc/c_to_ri"⟩,
  ⟨"cos", "built-in/Outport"⟩, ⟨"-sin", "built-in/Outport"⟩,
  ⟨"den0", "xbsIndex_r4/Delay"⟩, ⟨"den1", "xbsIndex_r4/Delay"⟩,
  ⟨"dvalid", "built-in/Outport"⟩, ⟨"dsync", "xbsIndex_r4/Delay"⟩,
  ⟨"sync_out", "built-in/Outport"⟩, ⟨"dmisc", "xbsIndex_r4/Delay"⟩,
  ⟨"misco", "built-in/Outport"⟩]

def sourceEdges : List (String × String) := [
  ("en/1", "count/2"), ("sync/1", "count/1"),
  ("count/1", "choice/1"), ("count/1", "segment/1"),
  ("count/1", "offset/1"), ("segment/1", "concat/1"),
  ("offset/1", "concat/2"), ("concat/1", "dconcat/1"),
  ("constant/1", "select/1"), ("choice/1", "select/2"),
  ("select/1", "dselect/1"), ("dselect/1", "sel_replicate/1"),
  ("dconcat/1", "reference_values/1"), ("offset/1", "doffset0/1"),
  ("offset/1", "doffset1/1"), ("doffset0/1", "working_values/4"),
  ("doffset1/1", "working_values/1"), ("working_values/1", "arnold/1"),
  ("rotation_real/1", "ri_to_c/1"), ("rotation_imag/1", "ri_to_c/2"),
  ("working_values/2", "cmult/1"), ("ri_to_c/1", "cmult/2"),
  ("sel_replicate/1", "outmux/1"), ("reference_values/1", "outmux/2"),
  ("cmult/1", "outmux/3"), ("outmux/1", "working_values/2"),
  ("outmux/1", "dcoeffs/1"), ("dcoeffs/1", "c_to_ri/1"),
  ("c_to_ri/1", "cos/1"), ("c_to_ri/2", "-sin/1"),
  ("en/1", "den0/1"), ("den0/1", "working_values/3"),
  ("en/1", "den1/1"), ("den1/1", "dvalid/1"),
  ("sync/1", "dsync/1"), ("dsync/1", "sync_out/1"),
  ("misci/1", "dmisc/1"), ("dmisc/1", "misco/1")]

theorem drawing_inventory : sourceNodes.length = 34 ∧ sourceEdges.length = 38 := by decide

theorem feedback_write_wiring :
    ("outmux/1", "working_values/2") ∈ sourceEdges ∧
    ("den0/1", "working_values/3") ∈ sourceEdges ∧
    ("doffset1/1", "working_values/1") ∈ sourceEdges := by decide

theorem working_read_wiring :
    ("doffset0/1", "working_values/4") ∈ sourceEdges ∧
    ("working_values/2", "cmult/1") ∈ sourceEdges := by decide

end Casper.FeedbackOsc

namespace Casper.FeedbackOsc

theorem clampedReferences_eq : clampedReferences = (
  fun (p : Parameters) => max p.refBits 1) := rfl

theorem fullLoopLatency_eq : fullLoopLatency = (
  fun (p : Parameters) =>
    6 + p.multLatency + p.addLatency + p.convLatency) := rfl

theorem compressedLoopLatency_eq : compressedLoopLatency = (
  fun (p : Parameters) =>
    5 + p.multLatency + p.convLatency) := rfl

theorem fullTiming_eq : fullTiming = (
  fun (p : Parameters) =>
    { wcl := (fullLoopLatency p).toNat
      wclBits := ceilingLogTwo (fullLoopLatency p).toNat
      muxLatency := 2, workingLatency := 2,
      addLatency := p.addLatency, compressed := false }) := rfl

theorem shortTiming_eq : shortTiming = (
  fun (p : Parameters) =>
    { wcl := (compressedLoopLatency p).toNat
      wclBits := ceilingLogTwo (compressedLoopLatency p).toNat
      muxLatency := 1, workingLatency := 1,
      addLatency := 1, compressed := true }) := rfl

theorem chooseTiming_eq : chooseTiming = (
  fun (p : Parameters) =>
    if fullLoopLatency p ≤ 0 then .logDomainBoundary
    else if fitsPeriod p (fullTiming p) then .chosen (fullTiming p)
    else if compressedLoopLatency p ≤ 0 then .logDomainBoundary
    else if fitsPeriod p (shortTiming p) then .chosen (shortTiming p)
    else .tooManyReferences) := rfl

theorem effective_eq : effective = (
  fun (p : Parameters) (t : TimingChoice) =>
    ⟨p, t, (clampedReferences p).toNat⟩) := rfl

theorem maximumBram_eq : maximumBram = (
  fun (t : TimingChoice) => (t.wcl : Int) - t.muxLatency) := rfl

theorem afterTiming_eq : afterTiming = (
  fun (p : Parameters) (t : TimingChoice) =>
    if p.bramLatency > maximumBram t then .sourceError .invalidBramLatency
    else if p.rotationBits ≤ 0 ∨ ¬fitsPeriod p t then .sourceError .calibrationSize
    else if p.bramLatency < 0 then .adapterError .negativeBramLatency
    else if p.multLatency < 0 ∨ t.addLatency < 0 ∨ p.convLatency < 0 then
      .sourceError .invalidChildLatency
    else if 4 * p.rotationBits > 9007199254740992 then .sourceError .inexactSliceOffset
    else .ready (effective p t)) := rfl

theorem resolveConfig_eq : resolveConfig = (
  fun (p : Parameters) =>
    if p.nBits = 0 ∨ p.rotationBits = 0 then .empty
    else if p.nBits < 0 then .sourceError .invalidWidth
    else if 32 < p.nBits then .sourceError .packedWidthAbove64
    else match chooseTiming p with
      | .logDomainBoundary => .adapterError .logarithmDomain
      | .tooManyReferences => afterTiming p (shortTiming p)
      | .chosen t => afterTiming p t) := rfl

theorem PrimitiveDomain_eq : PrimitiveDomain = (
  fun (p : Parameters) (t : TimingChoice) =>
    0 < p.nBits ∧ p.nBits ≤ 32 ∧ 0 < p.rotationBits ∧
    0 ≤ p.bramLatency ∧ 0 ≤ p.multLatency ∧ 0 ≤ t.addLatency ∧
    0 ≤ p.convLatency ∧ p.bramLatency + (t.muxLatency : Int) ≤ (t.wcl : Int) ∧
    4 * p.rotationBits ≤ 9007199254740992) := rfl

theorem finalSchedule_eq : finalSchedule = (
  fun (p : Parameters) =>
    match chooseTiming p with
    | .logDomainBoundary => none
    | .tooManyReferences => some (shortTiming p)
    | .chosen t => some t) := rfl

theorem inputPorts_eq : inputPorts = (
  ["sync", "en", "misci"]) := rfl

theorem outputPorts_eq : outputPorts = (
  ["sync_out", "cos", "-sin", "dvalid", "misco"]) := rfl

theorem addressDelay_eq : addressDelay = (
  fun (e : Effective) =>
    maximumBram e.timing - e.parameters.bramLatency) := rfl

theorem selectionDelay_eq : selectionDelay = (
  fun (e : Effective) =>
    (e.timing.wcl : Int) - 2 - (e.timing.muxLatency : Int)) := rfl

theorem sourceNodes_eq : sourceNodes = (
  [
    ⟨"sync", "built-in/Inport"⟩, ⟨"en", "built-in/Inport"⟩,
    ⟨"misci", "built-in/Inport"⟩, ⟨"count", "xbsIndex_r4/Counter"⟩,
    ⟨"choice", "xbsIndex_r4/Slice"⟩, ⟨"segment", "xbsIndex_r4/Slice"⟩,
    ⟨"offset", "xbsIndex_r4/Slice"⟩, ⟨"concat", "xbsIndex_r4/Concat"⟩,
    ⟨"dconcat", "xbsIndex_r4/Delay"⟩, ⟨"constant", "xbsIndex_r4/Constant"⟩,
    ⟨"select", "xbsIndex_r4/Relational"⟩, ⟨"dselect", "xbsIndex_r4/Delay"⟩,
    ⟨"sel_replicate", "casper_library_bus/bus_replicate"⟩,
    ⟨"reference_values", "xbsIndex_r4/ROM"⟩,
    ⟨"doffset0", "xbsIndex_r4/Delay"⟩, ⟨"doffset1", "xbsIndex_r4/Delay"⟩,
    ⟨"working_values", "xbsIndex_r4/Dual Port RAM"⟩,
    ⟨"arnold", "built-in/Terminator"⟩,
    ⟨"rotation_real", "xbsIndex_r4/Constant"⟩,
    ⟨"rotation_imag", "xbsIndex_r4/Constant"⟩,
    ⟨"ri_to_c", "casper_library_misc/ri_to_c"⟩,
    ⟨"cmult", "casper_library_multipliers/cmult"⟩,
    ⟨"outmux", "casper_library_bus/bus_mux"⟩,
    ⟨"dcoeffs", "xbsIndex_r4/Delay"⟩,
    ⟨"c_to_ri", "casper_library_misc/c_to_ri"⟩,
    ⟨"cos", "built-in/Outport"⟩, ⟨"-sin", "built-in/Outport"⟩,
    ⟨"den0", "xbsIndex_r4/Delay"⟩, ⟨"den1", "xbsIndex_r4/Delay"⟩,
    ⟨"dvalid", "built-in/Outport"⟩, ⟨"dsync", "xbsIndex_r4/Delay"⟩,
    ⟨"sync_out", "built-in/Outport"⟩, ⟨"dmisc", "xbsIndex_r4/Delay"⟩,
    ⟨"misco", "built-in/Outport"⟩]) := rfl

theorem sourceEdges_eq : sourceEdges = (
  [
    ("en/1", "count/2"), ("sync/1", "count/1"),
    ("count/1", "choice/1"), ("count/1", "segment/1"),
    ("count/1", "offset/1"), ("segment/1", "concat/1"),
    ("offset/1", "concat/2"), ("concat/1", "dconcat/1"),
    ("constant/1", "select/1"), ("choice/1", "select/2"),
    ("select/1", "dselect/1"), ("dselect/1", "sel_replicate/1"),
    ("dconcat/1", "reference_values/1"), ("offset/1", "doffset0/1"),
    ("offset/1", "doffset1/1"), ("doffset0/1", "working_values/4"),
    ("doffset1/1", "working_values/1"), ("working_values/1", "arnold/1"),
    ("rotation_real/1", "ri_to_c/1"), ("rotation_imag/1", "ri_to_c/2"),
    ("working_values/2", "cmult/1"), ("ri_to_c/1", "cmult/2"),
    ("sel_replicate/1", "outmux/1"), ("reference_values/1", "outmux/2"),
    ("cmult/1", "outmux/3"), ("outmux/1", "working_values/2"),
    ("outmux/1", "dcoeffs/1"), ("dcoeffs/1", "c_to_ri/1"),
    ("c_to_ri/1", "cos/1"), ("c_to_ri/2", "-sin/1"),
    ("en/1", "den0/1"), ("den0/1", "working_values/3"),
    ("en/1", "den1/1"), ("den1/1", "dvalid/1"),
    ("sync/1", "dsync/1"), ("dsync/1", "sync_out/1"),
    ("misci/1", "dmisc/1"), ("dmisc/1", "misco/1")]) := rfl

end Casper.FeedbackOsc


/-! Evaluated MATLAB values. Rows and columns are always explicit, including
for empty arrays. The data are in linear indexing order. A complex storage flag
affects validation but does not distinguish equal-valued real arrays. -/
namespace Casper.FeedbackOsc

inductive NumericClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq, BEq

inductive Scalar where
  | finite (value : Rat)
  | nan | posInf | negInf
  deriving DecidableEq, BEq

structure Element where
  re : Scalar
  im : Scalar := .finite 0
  deriving DecidableEq, BEq

structure Shape where
  rows : Nat
  cols : Nat
  deriving DecidableEq, BEq

inductive Matlab where
  | numeric (kind : NumericClass) (shape : Shape) (complexStorage : Bool) (data : List Element)
  | chars (shape : Shape) (units : List UInt16)
  | cell (shape : Shape) (items : List Matlab)

def utf16Unit (c : Char) : List UInt16 :=
  let n := c.toNat
  if n ≤ 65535 then [n.toUInt16] else
    [((n - 65536) / 1024 + 55296).toUInt16, ((n - 65536) % 1024 + 56320).toUInt16]

def textValue (s : String) : Matlab :=
  let u := s.toList.flatMap utf16Unit
  .chars (if u.isEmpty then ⟨0,0⟩ else ⟨1,u.length⟩) u

def scalarValue (k : NumericClass) (x : Rat) : Matlab := .numeric k ⟨1,1⟩ false [{re := .finite x}]
def number (x : Rat) : Matlab := scalarValue .double x
def missingValue : Matlab := .numeric .double ⟨1,1⟩ false [{re := .nan}]
def cellRow (xs : List Matlab) : Matlab := .cell ⟨1,xs.length⟩ xs

inductive ValueClass where
  | numeric (kind : NumericClass)
  | char | cell
  deriving BEq

def valueClass : Matlab → ValueClass
  | .numeric k _ _ _ => .numeric k
  | .chars .. => .char
  | .cell .. => .cell

def valueShape : Matlab → Shape
  | .numeric _ s _ _ | .chars s _ | .cell s _ => s

def emptyValue (v : Matlab) : Bool :=
  (valueShape v).rows == 0 || (valueShape v).cols == 0

/-- A cell header records the dimensions and arity. Only strict snapshot
comparison retains the numeric or char class at every nested leaf. -/
inductive ValueToken where
  | array (kind : Option ValueClass) (shape : Shape) (data : List Element)
  | cells (shape : Shape) (count : Nat)
  deriving BEq

mutual
def valueTokens (strict : Bool) : Matlab → List ValueToken
  | .numeric k s _ xs => [.array (if strict then some (.numeric k) else none) s xs]
  | .chars s u => [.array (if strict then some .char else none) s
      (u.map fun x => {re := .finite x.toNat})]
  | .cell s xs => .cells s xs.length :: tokensOfList strict xs

def tokensOfList (strict : Bool) : List Matlab → List ValueToken
  | [] => []
  | x :: xs => valueTokens strict x ++ tokensOfList strict xs
end

def hasNaN : ValueToken → Bool
  | .array _ _ xs => xs.any fun x => x.re == .nan || x.im == .nan
  | .cells .. => false

def isequaln (a b : Matlab) : Bool := valueTokens false a == valueTokens false b
def isequal (a b : Matlab) : Bool := isequaln a b && !(valueTokens false a).any hasNaN
def sameValues (a b : Matlab) : Bool := valueTokens true a == valueTokens true b
def sameParameter (a b : Matlab) : Bool := valueClass a == valueClass b && isequaln a b

theorem equality_examples :
    isequal (textValue "😀") (.numeric .uint16 ⟨1,2⟩ false
      [{re := .finite 55357}, {re := .finite 56832}]) = true ∧
    isequal (scalarValue .logical 1) (.numeric .single ⟨1,1⟩ true [{re := .finite 1}]) = true ∧
    isequal missingValue missingValue = false ∧ isequaln missingValue missingValue = true ∧
    isequal (.chars ⟨0,2⟩ []) (.chars ⟨2,0⟩ []) = false ∧
    isequal (.cell ⟨0,0⟩ []) (.cell ⟨0,2⟩ []) = false ∧
    sameValues (cellRow [cellRow [number 1]]) (cellRow [cellRow [scalarValue .int8 1]]) = false ∧
    sameParameter (cellRow [number 1]) (cellRow [scalarValue .int8 1]) = true := by decide +kernel

abbrev Arguments := List (String × Matlab)

def serializeArgs (args : Arguments) : Matlab :=
  cellRow (args.flatMap fun pair => [textValue pair.1, pair.2])

def firstKey (name : String) : List Matlab → Option Matlab
  | key :: value :: rest =>
    if sameValues (textValue name) key then some value else firstKey name rest
  | _ => none

mutual
def nesting : Matlab → Nat
  | .cell _ xs => 1 + listDepth xs
  | _ => 0

def listDepth : List Matlab → Nat
  | [] => 0
  | x :: xs => max (nesting x) (listDepth xs)
end

/-- Descend through the first defaults cell only after a complete name-position
search fails. The depth is computed from the very same serialized argument. -/
def lookupDepth (name : String) : Nat → Matlab → Matlab
  | fuel + 1, .cell _ xs =>
    match firstKey name xs with
    | some v => v
    | none =>
      match firstKey "defaults" xs with
      | some inner => lookupDepth name fuel inner
      | none => missingValue
  | _, _ => missingValue

def getVar (name : String) (args : Matlab) : Matlab := lookupDepth name (nesting args) args

/-- A name-position hit returns the original value, including zero. -/
theorem getVar_present (name : String) (s : Shape) (xs : List Matlab) (v : Matlab)
    (found : firstKey name xs = some v) :
    getVar name (.cell s xs) = v := by
  simp only [getVar, nesting, Nat.one_add, lookupDepth, found]

/-- The final miss yields a real scalar double NaN. -/
theorem getVar_absent (name : String) (s : Shape) (xs : List Matlab)
    (miss : firstKey name xs = none) (last : firstKey "defaults" xs = none) :
    getVar name (.cell s xs) = .numeric .double ⟨1,1⟩ false [{re := .nan}] := by
  simp only [getVar, nesting, Nat.one_add, lookupDepth, miss, last, missingValue]

theorem lookup_exhausted (name : String) (args : Matlab) :
    lookupDepth name 0 args = .numeric .double ⟨1,1⟩ false [{re := .nan}] := by
  cases args <;> rfl

/-- Both terminal cases after two levels of serialized defaults. -/
theorem recursive_zero_and_miss :
    let key := serializeArgs [("defaults", serializeArgs [("defaults",
      serializeArgs [("x", number 0)])])]
    getVar "x" key = .numeric .double ⟨1,1⟩ false [{re := .finite 0}] ∧
    getVar "y" key = .numeric .double ⟨1,1⟩ false [{re := .nan}] := ⟨rfl, rfl⟩

theorem recursive_defaults :
    sameValues (getVar "x" (serializeArgs [("a", textValue "x"), ("defaults",
      serializeArgs [("defaults", serializeArgs [("x", number 3), ("x", number 4)])])])) (number 3) = true ∧
    sameValues (getVar "x" (serializeArgs [("defaults", serializeArgs [("x", number 3)]),
      ("x", number 2), ("x", number 1)])) (number 2) = true := by decide +kernel

def oscillatorDefaults : Arguments :=
  [("drawing_version", number 4), ("n_bits", number 18), ("n_bits_rotation", number 25),
   ("phase_initial", number 0), ("phase_step_bits", number 8), ("phase_steps_bits", number 8),
   ("ref_values_bits", number 1), ("bram_latency", number 3), ("mult_latency", number 2),
   ("add_latency", number 1), ("conv_latency", number 1), ("bram", textValue "Distributed memory"),
   ("quantization", textValue "Round  (unbiased: +/- Inf)"), ("overflow", textValue "Saturate"),
   ("async", textValue "on"), ("misc", textValue "on"), ("init_version", number 5),
   ("vmc_parameter_version", number 1)]

def memoryLabel : MemoryKind → String
  | .distributed => "Distributed memory"
  | .blockRam => "Block RAM"

def roundingLabel : Rounding → String
  | .nearestEven => "Round  (unbiased: Even Values)"
  | .nearestAway => "Round  (unbiased: +/- Inf)"
  | .truncate => "Truncate"

def callbackArgs (p : Parameters) : Arguments :=
  [("n_bits", number p.nBits), ("n_bits_rotation", number p.rotationBits),
   ("phase_initial", number p.phaseInitial), ("phase_step_bits", number p.phaseStepBits),
   ("phase_steps_bits", number p.phaseStepsBits), ("ref_values_bits", number p.refBits),
   ("bram_latency", number p.bramLatency), ("mult_latency", number p.multLatency),
   ("add_latency", number p.addLatency), ("conv_latency", number p.convLatency),
   ("bram", textValue (memoryLabel p.memory)), ("quantization", textValue (roundingLabel p.quantization))]

def stateArgs (defaults args : Arguments) : Arguments := ("defaults", serializeArgs defaults) :: args

structure Saved where
  version : Matlab
  state : Option Nat
  snapshot : Matlab
  parameters : Option Arguments
  persistent : Bool

abbrev HashCell := Matlab → Nat

def saveState (hash : HashCell) (library : Bool) (args : Arguments) : Saved :=
  let key := serializeArgs args
  let params := args.foldl (fun acc p => p :: acc.filter (fun q => q.1 != p.1)) []
  ⟨if library then missingValue else number 3, if library then none else some (hash key),
    if library then cellRow [] else key, some params, true⟩

def invalidate (s : Saved) : Saved :=
  if s.parameters.isSome && s.state.isSome then {s with state := none} else s

def sameState (hash : HashCell) (s : Saved) (args : Arguments) : Bool :=
  let key := serializeArgs args
  isequal s.version (number 3) && s.state == some (hash key) && sameValues s.snapshot key

def exactFields (params : Arguments) (args : Arguments) : Bool :=
  params.length == args.length && args.all fun p =>
    match params.lookup p.1 with
    | some v => sameParameter v p.2
    | none => false

def sameStateExact (hash : HashCell) (s : Saved) (args : Arguments) : Bool :=
  sameState hash s args && (s.parameters.any fun ps => exactFields ps args)

/-- An inner none models a re-evaluation exception. A missing edit has an empty string.
Only evaluated fields with empty values and nonempty text are re-evaluated. -/
abbrev Reevaluate := String → Option (Option Matlab)

def evaluatedFields : List String :=
  ["n_bits", "n_bits_rotation", "phase_initial", "phase_step_bits", "phase_steps_bits",
   "ref_values_bits", "bram_latency", "mult_latency", "add_latency", "conv_latency"]

def emptyChecks (evaluated : List String) (edits : Reevaluate) (args : Arguments) : Bool :=
  args.all fun p =>
    if emptyValue p.2 && evaluated.contains p.1 then
      match edits p.1 with
      | none => true
      | some v => v.any emptyValue
    else true

def realScalar (logical : Bool) : Matlab → Option Rat
  | .numeric k ⟨1,1⟩ false [⟨.finite x, .finite y⟩] =>
    if (logical || k != .logical) && y == 0 then some x else none
  | _ => none

def maskInteger (logical : Bool) (v : Matlab) : Option Int := do
  let x ← realScalar logical v
  if x.den = 1 then some x.num else none

def resolveEdits (a : Matlab) : Option Parameters := do
  let n ← maskInteger false (getVar "n_bits" a)
  let r ← maskInteger true (getVar "n_bits_rotation" a)
  let phase ← realScalar true (getVar "phase_initial" a)
  let step ← maskInteger true (getVar "phase_step_bits" a)
  let steps ← maskInteger true (getVar "phase_steps_bits" a)
  let refs ← maskInteger true (getVar "ref_values_bits" a)
  let b ← maskInteger true (getVar "bram_latency" a)
  let m ← maskInteger true (getVar "mult_latency" a)
  let ad ← maskInteger true (getVar "add_latency" a)
  let c ← maskInteger true (getVar "conv_latency" a)
  let memory ← [MemoryKind.distributed, .blockRam].find? fun k =>
    sameValues (getVar "bram" a) (textValue (memoryLabel k))
  let q ← [Rounding.truncate, .nearestAway, .nearestEven].find? fun k =>
    sameValues (getVar "quantization" a) (textValue (roundingLabel k))
  if sameValues (getVar "async" a) (textValue "on") && sameValues (getVar "misc" a) (textValue "on")
    then some ⟨n,r,phase,step,steps,refs,b,m,ad,c,memory,q⟩ else none

inductive Action where
  | maskError | evaluationError | hit | placeholder | invalidEdit
  | preflightError (why : SourceError)
  | childError (why : SourceError)
  | boundary (why : ConfigError)
  | draw (e : Effective)

/-- MATLAB short-circuit operands must have scalar comparison results. -/
def comparableWidth : Matlab → Bool
  | .numeric _ ⟨1,1⟩ _ [_] | .chars ⟨1,1⟩ [_] => true
  | _ => false

theorem comparableWidth_eq : comparableWidth = (fun
  | .numeric _ ⟨1,1⟩ _ [_] | .chars ⟨1,1⟩ [_] => true
  | _ => false) := rfl

def freshAction (key : Matlab) : Action :=
  let n := getVar "n_bits" key
  let r := getVar "n_bits_rotation" key
  if !comparableWidth n then .invalidEdit
  else if isequal n (number 0) then .placeholder
  else if !comparableWidth r then .invalidEdit
  else if isequal r (number 0) then .placeholder
  else match maskInteger false n with
  | none => .invalidEdit
  | some w =>
    if w ≤ 0 then .preflightError .invalidWidth
    else if w > 32 then .preflightError .packedWidthAbove64
    else match resolveEdits key with
    | none => .invalidEdit
    | some p =>
      match resolveConfig p with
      | .empty => .placeholder
      | .sourceError .invalidChildLatency => .childError .invalidChildLatency
      | .sourceError .inexactSliceOffset => .childError .inexactSliceOffset
      | .sourceError err => .preflightError err
      | .adapterError err => .boundary err
      | .ready e => .draw e

/-- An explicit zero overrides the positive fallback and selects the template. -/
theorem zero_width_override :
    let key := serializeArgs (stateArgs oscillatorDefaults [("n_bits", number 0)])
    getVar "n_bits" key = number 0 ∧ freshAction key = .placeholder := by
  dsimp only
  have h : getVar "n_bits" (serializeArgs (stateArgs oscillatorDefaults [("n_bits", number 0)])) =
      number 0 := rfl
  exact ⟨h, by rw [freshAction, h]; rfl⟩

structure Update where
  action : Action
  saved : Saved
  deleteLines : Bool
  clean : Bool

def initializeMask (mask : String) (edits : Reevaluate) (hash : HashCell) (library : Bool)
    (old : Saved) (args : Arguments) : Update :=
  let state := stateArgs oscillatorDefaults args
  if mask != "feedback_osc" then ⟨.maskError, old, false, false⟩
  else if !emptyChecks evaluatedFields edits state then ⟨.evaluationError, old, false, false⟩
  else if sameStateExact hash old state then ⟨.hit, old, false, false⟩
  else
    let stale := invalidate old
    let action := freshAction (serializeArgs state)
    match action with
    | .placeholder | .draw _ => ⟨action, saveState hash library state, true, true⟩
    | .childError _ => ⟨action, stale, true, false⟩
    | _ => ⟨action, stale, false, false⟩

theorem cache_hit_typed (hash : HashCell) (s : Saved) (args : Arguments)
    (h : sameStateExact hash s args = true) :
    isequal s.version (number 3) = true ∧ s.state = some (hash (serializeArgs args)) ∧
    sameValues s.snapshot (serializeArgs args) = true ∧
    (s.parameters.any fun ps => exactFields ps args) = true := by
  simpa only [sameStateExact, sameState, Bool.and_eq_true, beq_iff_eq, and_assoc] using h

theorem preflight_preserves_wiring (edits : Reevaluate) (hash : HashCell) (library : Bool)
    (s : Saved) (args : Arguments) (err : SourceError)
    (h : (initializeMask "feedback_osc" edits hash library s args).action = .preflightError err) :
    let result := initializeMask "feedback_osc" edits hash library s args
    result.saved = invalidate s ∧ result.deleteLines = false ∧ result.clean = false := by
  unfold initializeMask at *
  dsimp only at *
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  all_goals simp_all

end Casper.FeedbackOsc

namespace Casper.FeedbackOsc

def vectorValue (xs : List Int) : Matlab :=
  .numeric .double ⟨1,xs.length⟩ false (xs.map fun (x : Int) => {re := .finite x})

inductive Generator where
  | create | expand | replicate | mux | cmult
  deriving DecidableEq

def generatorDefaults : Generator → Arguments
  | .create => [("inputNum", number 2)]
  | .expand => [("mode", textValue "divisions of equal size"), ("outputNum", number 2),
      ("outputWidth", number 8), ("outputBinaryPt", number 7), ("outputArithmeticType", number 1),
      ("outputToWorkspace", textValue "off"), ("variablePrefix", textValue "out"),
      ("outputToModelAsWell", textValue "off"), ("block_version", number 1), ("draw_version", number 3)]
  | .replicate => [("replication", number 8), ("csp_latency", number 4),
      ("misc", textValue "on"), ("implementation", textValue "core")]
  | .mux => [("n_inputs", number 1), ("n_bits", vectorValue [8,7,3,4]), ("mux_latency", number 0),
      ("cmplx", textValue "off"), ("misc", textValue "off"), ("draw_version", number 4)]
  | .cmult => [("n_bits_a", number 18), ("bin_pt_a", number 17), ("n_bits_b", number 18),
      ("bin_pt_b", number 17), ("n_bits_ab", number 37), ("bin_pt_ab", number 14),
      ("quantization", textValue "Truncate"), ("overflow", textValue "Wrap"),
      ("floating_point", textValue "0"), ("float_type", textValue "single"),
      ("exp_width", number 8), ("frac_width", number 24), ("mult_latency", number 3),
      ("add_latency", number 1), ("conv_latency", number 1), ("in_latency", number 0),
      ("pipeline_cmult_en", textValue "off"), ("pipeline_latency", number 2),
      ("conjugated", textValue "off"), ("async", textValue "off"), ("pipelined_enable", textValue "on"),
      ("multiplier_implementation", textValue "behavioral HDL"), ("reg_retiming", textValue "on"),
      ("draw_version", number 4)]

def enabledEdit (v : Matlab) : Bool :=
  sameValues v (textValue "on") || sameValues v (textValue "1") ||
    isequal v (number 1) || isequal v (scalarValue .logical 1)

def laneIntegers (logical : Bool) : Matlab → Option (List Int)
  | .numeric k s false xs =>
    if (logical || k != .logical) && (s.rows == 1 || s.cols == 1) && s.rows * s.cols == xs.length then
      xs.mapM fun x => maskInteger logical (.numeric k ⟨1,1⟩ false [x])
    else none
  | _ => none

def validFixedPair (args : Matlab) (suffix : String) : Bool :=
  (maskInteger true (getVar ("n_bits_" ++ suffix) args)).any fun w =>
    (maskInteger true (getVar ("bin_pt_" ++ suffix) args)).any fun b =>
      0 < w && 0 ≤ b && b ≤ w

def validCmult (args : Matlab) : Bool :=
  let zeroWidth := fun v => match v with
    | Matlab.numeric .. => isequal v (number 0)
    | _ => false
  !enabledEdit (getVar "floating_point" args) &&
    (zeroWidth (getVar "n_bits_a" args) || zeroWidth (getVar "n_bits_b" args) ||
      (["a","b","ab"].all (validFixedPair args) &&
       ["mult_latency","add_latency","in_latency","conv_latency"].all fun name =>
         (maskInteger true (getVar name args)).any fun x => 0 ≤ x))

def validMux (args : Matlab) : Bool :=
  (maskInteger true (getVar "n_inputs" args)).any fun count =>
    count == 0 || ((0 < count && count ≤ 1024) &&
      (laneIntegers true (getVar "n_bits" args)).any fun widths =>
        !widths.isEmpty && widths.length ≤ 1024 && (widths.all fun w => 0 < w) &&
        widths.sum * (if sameValues (getVar "cmplx" args) (textValue "on") then 2 else 1)
          ≤ 9007199254740992)

def expandFields (equal : Bool) (len : Nat) (v : Matlab) : Option (List Int) := do
  let xs ← laneIntegers false v
  if equal then return [← xs.head?]
  if xs.length == 1 then return List.replicate len (← xs.head?)
  if xs.length == len then return xs
  none

/-- Specialization to the real integer formats generated by the parent and
its multiplier. Equal mode examines the first lane even for vector edits. -/
def validExpand (args : Matlab) : Bool :=
  let equal := sameValues (getVar "mode" args) (textValue "divisions of equal size")
  (laneIntegers false (getVar "outputWidth" args)).any fun widths =>
    let used := if equal then widths.take 1 else widths
    let count := if equal then maskInteger false (getVar "outputNum" args) else some 1
    count.any fun c =>
      0 < c && (!equal || !used.isEmpty) && c * used.sum ≤ 9007199254740992 &&
      (expandFields equal used.length (getVar "outputBinaryPt" args)).any fun pts =>
        (expandFields equal used.length (getVar "outputArithmeticType" args)).any fun kinds =>
          (used.zip (pts.zip kinds)).all fun (w,b,k) =>
            0 < w && b ≤ w && ([0,1,2,9] : List Int).contains k && (k != 2 || (w == 1 && b == 0))

def validGenerator (g : Generator) (args : Matlab) : Bool :=
  match g with
  | .create => (maskInteger false (getVar "inputNum" args)).any fun n => 0 ≤ n
  | .replicate => emptyValue (getVar "replication" args) ||
      ((maskInteger true (getVar "replication" args)).any fun n => 0 ≤ n)
  | .expand => validExpand args
  | .mux => validMux args
  | .cmult => validCmult args

def childFields : Generator → List String
  | .create => ["inputNum"]
  | .replicate => ["replication", "csp_latency"]
  | .expand => ["outputNum","outputWidth","outputBinaryPt","outputArithmeticType"]
  | .mux => ["n_inputs","n_bits","mux_latency"]
  | .cmult => ["n_bits_a","bin_pt_a","n_bits_b","bin_pt_b","n_bits_ab","bin_pt_ab",
      "floating_point","float_type","exp_width","frac_width","in_latency","mult_latency",
      "add_latency","conv_latency","pipeline_cmult_en","pipeline_latency"]

inductive Decision where
  | invalid | badEvaluation | reuse | rebuild
  deriving DecidableEq

def childDecision (g : Generator) (args : Arguments) (edits : Reevaluate)
    (hash : HashCell) (old : Saved) : Decision :=
  let state := stateArgs (generatorDefaults g) args
  let key := serializeArgs state
  if g != .mux && !validGenerator g key then .invalid
  else if !emptyChecks (childFields g) edits state then .badEvaluation
  else if (if g == .expand || g == .mux then sameStateExact hash old state
      else sameState hash old state) then .reuse
  else if g == .mux && !validMux key then .invalid
  else .rebuild

theorem validation_precedes_cache (g : Generator) (args : Arguments) (edits : Reevaluate)
    (hash : HashCell) (s : Saved) (hg : g ≠ .mux)
    (h : validGenerator g (serializeArgs (stateArgs (generatorDefaults g) args)) = false) :
    childDecision g args edits hash s = .invalid := by
  simp [childDecision, h, hg]

end Casper.FeedbackOsc

namespace Casper.FeedbackOsc

theorem utf16Unit_eq : utf16Unit = (
  fun (c : Char) =>
    let n := c.toNat
    if n ≤ 65535 then [n.toUInt16] else
      [((n - 65536) / 1024 + 55296).toUInt16, ((n - 65536) % 1024 + 56320).toUInt16]) := rfl

theorem textValue_eq : textValue = (
  fun (s : String) =>
    let u := s.toList.flatMap utf16Unit
    .chars (if u.isEmpty then ⟨0,0⟩ else ⟨1,u.length⟩) u) := rfl

theorem scalarValue_eq : scalarValue = (
  fun (k : NumericClass) (x : Rat) => .numeric k ⟨1,1⟩ false [{re := .finite x}]) := rfl

theorem number_eq : number = (
  fun (x : Rat) => scalarValue .double x) := rfl

theorem missingValue_eq : missingValue = (
  .numeric .double ⟨1,1⟩ false [{re := .nan}]) := rfl

theorem cellRow_eq : cellRow = (
  fun (xs : List Matlab) => .cell ⟨1,xs.length⟩ xs) := rfl

theorem valueClass_eq : valueClass = (
  fun
    | .numeric k _ _ _ => .numeric k
    | .chars .. => .char
    | .cell .. => .cell) := rfl

theorem valueShape_eq : valueShape = (
  fun
    | .numeric _ s _ _ | .chars s _ | .cell s _ => s) := rfl

theorem emptyValue_eq : emptyValue = (
  fun (v : Matlab) =>
    (valueShape v).rows == 0 || (valueShape v).cols == 0) := rfl

theorem hasNaN_eq : hasNaN = (
  fun
    | .array _ _ xs => xs.any fun x => x.re == .nan || x.im == .nan
    | .cells .. => false) := rfl

theorem isequaln_eq : isequaln = (
  fun (a b : Matlab) => valueTokens false a == valueTokens false b) := rfl

theorem isequal_eq : isequal = (
  fun (a b : Matlab) => isequaln a b && !(valueTokens false a).any hasNaN) := rfl

theorem sameValues_eq : sameValues = (
  fun (a b : Matlab) => valueTokens true a == valueTokens true b) := rfl

theorem sameParameter_eq : sameParameter = (
  fun (a b : Matlab) => valueClass a == valueClass b && isequaln a b) := rfl

theorem serializeArgs_eq : serializeArgs = (
  fun (args : Arguments) =>
    cellRow (args.flatMap fun pair => [textValue pair.1, pair.2])) := rfl

theorem getVar_eq : getVar = (
  fun (name : String) (args : Matlab) => lookupDepth name (nesting args) args) := rfl

theorem oscillatorDefaults_eq : oscillatorDefaults = (
  [("drawing_version", number 4), ("n_bits", number 18), ("n_bits_rotation", number 25),
     ("phase_initial", number 0), ("phase_step_bits", number 8), ("phase_steps_bits", number 8),
     ("ref_values_bits", number 1), ("bram_latency", number 3), ("mult_latency", number 2),
     ("add_latency", number 1), ("conv_latency", number 1), ("bram", textValue "Distributed memory"),
     ("quantization", textValue "Round  (unbiased: +/- Inf)"), ("overflow", textValue "Saturate"),
     ("async", textValue "on"), ("misc", textValue "on"), ("init_version", number 5),
     ("vmc_parameter_version", number 1)]) := rfl

theorem memoryLabel_eq : memoryLabel = (
  fun
    | .distributed => "Distributed memory"
    | .blockRam => "Block RAM") := rfl

theorem roundingLabel_eq : roundingLabel = (
  fun
    | .nearestEven => "Round  (unbiased: Even Values)"
    | .nearestAway => "Round  (unbiased: +/- Inf)"
    | .truncate => "Truncate") := rfl

theorem callbackArgs_eq : callbackArgs = (
  fun (p : Parameters) =>
    [("n_bits", number p.nBits), ("n_bits_rotation", number p.rotationBits),
     ("phase_initial", number p.phaseInitial), ("phase_step_bits", number p.phaseStepBits),
     ("phase_steps_bits", number p.phaseStepsBits), ("ref_values_bits", number p.refBits),
     ("bram_latency", number p.bramLatency), ("mult_latency", number p.multLatency),
     ("add_latency", number p.addLatency), ("conv_latency", number p.convLatency),
     ("bram", textValue (memoryLabel p.memory)), ("quantization", textValue (roundingLabel p.quantization))]) := rfl

theorem stateArgs_eq : stateArgs = (
  fun (defaults args : Arguments) => ("defaults", serializeArgs defaults) :: args) := rfl

theorem saveState_eq : saveState = (
  fun (hash : HashCell) (library : Bool) (args : Arguments) =>
    let key := serializeArgs args
    let params := args.foldl (fun acc p => p :: acc.filter (fun q => q.1 != p.1)) []
    ⟨if library then missingValue else number 3, if library then none else some (hash key),
      if library then cellRow [] else key, some params, true⟩) := rfl

theorem invalidate_eq : invalidate = (
  fun (s : Saved) =>
    if s.parameters.isSome && s.state.isSome then {s with state := none} else s) := rfl

theorem sameState_eq : sameState = (
  fun (hash : HashCell) (s : Saved) (args : Arguments) =>
    let key := serializeArgs args
    isequal s.version (number 3) && s.state == some (hash key) && sameValues s.snapshot key) := rfl

theorem exactFields_eq : exactFields = (
  fun (params : Arguments) (args : Arguments) =>
    params.length == args.length && args.all fun p =>
      match params.lookup p.1 with
      | some v => sameParameter v p.2
      | none => false) := rfl

theorem sameStateExact_eq : sameStateExact = (
  fun (hash : HashCell) (s : Saved) (args : Arguments) =>
    sameState hash s args && (s.parameters.any fun ps => exactFields ps args)) := rfl

theorem evaluatedFields_eq : evaluatedFields = (
  ["n_bits", "n_bits_rotation", "phase_initial", "phase_step_bits", "phase_steps_bits",
     "ref_values_bits", "bram_latency", "mult_latency", "add_latency", "conv_latency"]) := rfl

theorem emptyChecks_eq : emptyChecks = (
  fun (evaluated : List String) (edits : Reevaluate) (args : Arguments) =>
    args.all fun p =>
      if emptyValue p.2 && evaluated.contains p.1 then
        match edits p.1 with
        | none => true
        | some v => v.any emptyValue
      else true) := rfl

theorem realScalar_eq : realScalar = (
  fun (logical : Bool) => fun
    | .numeric k ⟨1,1⟩ false [⟨.finite x, .finite y⟩] =>
      if (logical || k != .logical) && y == 0 then some x else none
    | _ => none) := rfl

theorem maskInteger_eq : maskInteger = (
  fun (logical : Bool) (v : Matlab) => do
    let x ← realScalar logical v
    if x.den = 1 then some x.num else none) := rfl

theorem resolveEdits_eq : resolveEdits = (
  fun (a : Matlab) => do
    let n ← maskInteger false (getVar "n_bits" a)
    let r ← maskInteger true (getVar "n_bits_rotation" a)
    let phase ← realScalar true (getVar "phase_initial" a)
    let step ← maskInteger true (getVar "phase_step_bits" a)
    let steps ← maskInteger true (getVar "phase_steps_bits" a)
    let refs ← maskInteger true (getVar "ref_values_bits" a)
    let b ← maskInteger true (getVar "bram_latency" a)
    let m ← maskInteger true (getVar "mult_latency" a)
    let ad ← maskInteger true (getVar "add_latency" a)
    let c ← maskInteger true (getVar "conv_latency" a)
    let memory ← [MemoryKind.distributed, .blockRam].find? fun k =>
      sameValues (getVar "bram" a) (textValue (memoryLabel k))
    let q ← [Rounding.truncate, .nearestAway, .nearestEven].find? fun k =>
      sameValues (getVar "quantization" a) (textValue (roundingLabel k))
    if sameValues (getVar "async" a) (textValue "on") && sameValues (getVar "misc" a) (textValue "on")
      then some ⟨n,r,phase,step,steps,refs,b,m,ad,c,memory,q⟩ else none) := rfl

theorem freshAction_eq : freshAction = (
  fun (key : Matlab) =>
    let n := getVar "n_bits" key
    let r := getVar "n_bits_rotation" key
    if !comparableWidth n then .invalidEdit
    else if isequal n (number 0) then .placeholder
    else if !comparableWidth r then .invalidEdit
    else if isequal r (number 0) then .placeholder
    else match maskInteger false n with
    | none => .invalidEdit
    | some w =>
      if w ≤ 0 then .preflightError .invalidWidth
      else if w > 32 then .preflightError .packedWidthAbove64
      else match resolveEdits key with
      | none => .invalidEdit
      | some p =>
        match resolveConfig p with
        | .empty => .placeholder
        | .sourceError .invalidChildLatency => .childError .invalidChildLatency
        | .sourceError .inexactSliceOffset => .childError .inexactSliceOffset
        | .sourceError err => .preflightError err
        | .adapterError err => .boundary err
        | .ready e => .draw e) := rfl

theorem initializeMask_eq : initializeMask = (
  fun (mask : String) (edits : Reevaluate) (hash : HashCell) (library : Bool)
      (old : Saved) (args : Arguments) =>
    let state := stateArgs oscillatorDefaults args
    if mask != "feedback_osc" then ⟨.maskError, old, false, false⟩
    else if !emptyChecks evaluatedFields edits state then ⟨.evaluationError, old, false, false⟩
    else if sameStateExact hash old state then ⟨.hit, old, false, false⟩
    else
      let stale := invalidate old
      let action := freshAction (serializeArgs state)
      match action with
      | .placeholder | .draw _ => ⟨action, saveState hash library state, true, true⟩
      | .childError _ => ⟨action, stale, true, false⟩
      | _ => ⟨action, stale, false, false⟩) := rfl

theorem vectorValue_eq : vectorValue = (
  fun (xs : List Int) =>
    .numeric .double ⟨1,xs.length⟩ false (xs.map fun (x : Int) => {re := .finite x})) := rfl

theorem generatorDefaults_eq : generatorDefaults = (
  fun
    | .create => [("inputNum", number 2)]
    | .expand => [("mode", textValue "divisions of equal size"), ("outputNum", number 2),
        ("outputWidth", number 8), ("outputBinaryPt", number 7), ("outputArithmeticType", number 1),
        ("outputToWorkspace", textValue "off"), ("variablePrefix", textValue "out"),
        ("outputToModelAsWell", textValue "off"), ("block_version", number 1), ("draw_version", number 3)]
    | .replicate => [("replication", number 8), ("csp_latency", number 4),
        ("misc", textValue "on"), ("implementation", textValue "core")]
    | .mux => [("n_inputs", number 1), ("n_bits", vectorValue [8,7,3,4]), ("mux_latency", number 0),
        ("cmplx", textValue "off"), ("misc", textValue "off"), ("draw_version", number 4)]
    | .cmult => [("n_bits_a", number 18), ("bin_pt_a", number 17), ("n_bits_b", number 18),
        ("bin_pt_b", number 17), ("n_bits_ab", number 37), ("bin_pt_ab", number 14),
        ("quantization", textValue "Truncate"), ("overflow", textValue "Wrap"),
        ("floating_point", textValue "0"), ("float_type", textValue "single"),
        ("exp_width", number 8), ("frac_width", number 24), ("mult_latency", number 3),
        ("add_latency", number 1), ("conv_latency", number 1), ("in_latency", number 0),
        ("pipeline_cmult_en", textValue "off"), ("pipeline_latency", number 2),
        ("conjugated", textValue "off"), ("async", textValue "off"), ("pipelined_enable", textValue "on"),
        ("multiplier_implementation", textValue "behavioral HDL"), ("reg_retiming", textValue "on"),
        ("draw_version", number 4)]) := rfl

theorem enabledEdit_eq : enabledEdit = (
  fun (v : Matlab) =>
    sameValues v (textValue "on") || sameValues v (textValue "1") ||
      isequal v (number 1) || isequal v (scalarValue .logical 1)) := rfl

theorem laneIntegers_eq : laneIntegers = (
  fun (logical : Bool) => fun
    | .numeric k s false xs =>
      if (logical || k != .logical) && (s.rows == 1 || s.cols == 1) && s.rows * s.cols == xs.length then
        xs.mapM fun x => maskInteger logical (.numeric k ⟨1,1⟩ false [x])
      else none
    | _ => none) := rfl

theorem validFixedPair_eq : validFixedPair = (
  fun (args : Matlab) (suffix : String) =>
    (maskInteger true (getVar ("n_bits_" ++ suffix) args)).any fun w =>
      (maskInteger true (getVar ("bin_pt_" ++ suffix) args)).any fun b =>
        0 < w && 0 ≤ b && b ≤ w) := rfl

theorem validCmult_eq : validCmult = (
  fun (args : Matlab) =>
    let zeroWidth := fun v => match v with
      | Matlab.numeric .. => isequal v (number 0)
      | _ => false
    !enabledEdit (getVar "floating_point" args) &&
      (zeroWidth (getVar "n_bits_a" args) || zeroWidth (getVar "n_bits_b" args) ||
        (["a","b","ab"].all (validFixedPair args) &&
         ["mult_latency","add_latency","in_latency","conv_latency"].all fun name =>
           (maskInteger true (getVar name args)).any fun x => 0 ≤ x))) := rfl

theorem validMux_eq : validMux = (
  fun (args : Matlab) =>
    (maskInteger true (getVar "n_inputs" args)).any fun count =>
      count == 0 || ((0 < count && count ≤ 1024) &&
        (laneIntegers true (getVar "n_bits" args)).any fun widths =>
          !widths.isEmpty && widths.length ≤ 1024 && (widths.all fun w => 0 < w) &&
          widths.sum * (if sameValues (getVar "cmplx" args) (textValue "on") then 2 else 1)
            ≤ 9007199254740992)) := rfl

theorem expandFields_eq : expandFields = (
  fun (equal : Bool) (len : Nat) (v : Matlab) => do
    let xs ← laneIntegers false v
    if equal then return [← xs.head?]
    if xs.length == 1 then return List.replicate len (← xs.head?)
    if xs.length == len then return xs
    none) := rfl

theorem validExpand_eq : validExpand = (
  fun (args : Matlab) =>
    let equal := sameValues (getVar "mode" args) (textValue "divisions of equal size")
    (laneIntegers false (getVar "outputWidth" args)).any fun widths =>
      let used := if equal then widths.take 1 else widths
      let count := if equal then maskInteger false (getVar "outputNum" args) else some 1
      count.any fun c =>
        0 < c && (!equal || !used.isEmpty) && c * used.sum ≤ 9007199254740992 &&
        (expandFields equal used.length (getVar "outputBinaryPt" args)).any fun pts =>
          (expandFields equal used.length (getVar "outputArithmeticType" args)).any fun kinds =>
            (used.zip (pts.zip kinds)).all fun (w,b,k) =>
              0 < w && b ≤ w && ([0,1,2,9] : List Int).contains k && (k != 2 || (w == 1 && b == 0))) := rfl

theorem validGenerator_eq : validGenerator = (
  fun (g : Generator) (args : Matlab) =>
    match g with
    | .create => (maskInteger false (getVar "inputNum" args)).any fun n => 0 ≤ n
    | .replicate => emptyValue (getVar "replication" args) ||
        ((maskInteger true (getVar "replication" args)).any fun n => 0 ≤ n)
    | .expand => validExpand args
    | .mux => validMux args
    | .cmult => validCmult args) := rfl

theorem childFields_eq : childFields = (
  fun
    | .create => ["inputNum"]
    | .replicate => ["replication", "csp_latency"]
    | .expand => ["outputNum","outputWidth","outputBinaryPt","outputArithmeticType"]
    | .mux => ["n_inputs","n_bits","mux_latency"]
    | .cmult => ["n_bits_a","bin_pt_a","n_bits_b","bin_pt_b","n_bits_ab","bin_pt_ab",
        "floating_point","float_type","exp_width","frac_width","in_latency","mult_latency",
        "add_latency","conv_latency","pipeline_cmult_en","pipeline_latency"]) := rfl

theorem childDecision_eq : childDecision = (
  fun (g : Generator) (args : Arguments) (edits : Reevaluate)
      (hash : HashCell) (old : Saved) =>
    let state := stateArgs (generatorDefaults g) args
    let key := serializeArgs state
    if g != .mux && !validGenerator g key then .invalid
    else if !emptyChecks (childFields g) edits state then .badEvaluation
    else if (if g == .expand || g == .mux then sameStateExact hash old state
        else sameState hash old state) then .reuse
    else if g == .mux && !validMux key then .invalid
    else .rebuild) := rfl

end Casper.FeedbackOsc

namespace Casper.FeedbackOsc

theorem numeric_snapshot (strict : Bool) (k : NumericClass) (s : Shape) (c : Bool) (xs : List Element) :
    valueTokens strict (.numeric k s c xs) =
      [.array (if strict then some (.numeric k) else none) s xs] := rfl

theorem character_snapshot (strict : Bool) (s : Shape) (units : List UInt16) :
    valueTokens strict (.chars s units) = [.array (if strict then some .char else none) s
        (units.map fun x => {re := .finite x.toNat})] := rfl

theorem cell_snapshot (strict : Bool) (s : Shape) (xs : List Matlab) :
    valueTokens strict (.cell s xs) = .cells s xs.length :: tokensOfList strict xs := rfl

theorem recursive_snapshot (strict : Bool) (x : Matlab) (xs : List Matlab) :
    tokensOfList strict [] = [] ∧
    tokensOfList strict (x :: xs) = valueTokens strict x ++ tokensOfList strict xs := ⟨rfl,rfl⟩

theorem names_only (name : String) (key value : Matlab) (rest : List Matlab) :
    firstKey name (key :: value :: rest) =
      if sameValues (textValue name) key then some value else firstKey name rest := rfl

theorem lookup_defaults (name : String) (fuel : Nat) (s : Shape) (xs : List Matlab)
    (miss : firstKey name xs = none) (inner : Matlab) (found : firstKey "defaults" xs = some inner) :
    lookupDepth name (fuel+1) (.cell s xs) = lookupDepth name fuel inner := by
  simp [lookupDepth, miss, found]

theorem exact_defaults_depth (s : Shape) (x : Matlab) (xs : List Matlab) :
    nesting (.cell s xs) = 1 + listDepth xs ∧ listDepth [] = 0 ∧
    listDepth (x :: xs) = max (nesting x) (listDepth xs) := ⟨rfl,rfl,rfl⟩

theorem typed_mask_failures (k : NumericClass) (s : Shape) (xs : List Element) :
    maskInteger false (.numeric .logical s false xs) = none ∧
    maskInteger true (.numeric k s true xs) = none ∧
    (s ≠ ⟨1,1⟩ → maskInteger true (.numeric k s false xs) = none) := by
  have h : realScalar false (.numeric .logical s false xs) = none := by
    unfold realScalar
    split
    · rename_i he; cases he; rfl
    · rfl
  have hc : realScalar true (.numeric k s true xs) = none := by
    unfold realScalar
    split
    · rename_i he; cases he
    · rfl
  refine ⟨by simp [maskInteger, h], by simp [maskInteger, hc], ?_⟩
  intro hs
  have he : realScalar true (.numeric k s false xs) = none := by
    unfold realScalar
    split
    · rename_i hx; cases hx; contradiction
    · rfl
  simp [maskInteger, he]

end Casper.FeedbackOsc

namespace Casper.FeedbackOsc

theorem invalid_edit_before_redraw (key : Matlab) (n r : Matlab)
    (hn : getVar "n_bits" key = n) (hr : getVar "n_bits_rotation" key = r)
    (nz : isequal n (number 0) = false) (rz : isequal r (number 0) = false)
    (bad : maskInteger false n = none) : freshAction key = .invalidEdit := by
  simp [freshAction, hn, hr, nz, rz, bad]

theorem typed_ready_action (key : Matlab) (n r : Matlab)
    (hn : getVar "n_bits" key = n) (hr : getVar "n_bits_rotation" key = r)
    (ns : comparableWidth n = true) (rs : comparableWidth r = true)
    (nz : isequal n (number 0) = false) (rz : isequal r (number 0) = false)
    (p : Parameters) (edit : maskInteger false n = some p.nBits)
    (resolved : resolveEdits key = some p) (e : Effective) (ready : resolveConfig p = .ready e) :
    freshAction key = .draw e := by
  have hw := ready_positive_widths p e ready
  simp [freshAction, hn, hr, ns, rs, nz, rz, edit, resolved, ready,
    show ¬p.nBits ≤ 0 by omega, show ¬32 < p.nBits by omega]

end Casper.FeedbackOsc
