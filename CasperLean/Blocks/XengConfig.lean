import CasperLean.Blocks.AutoTapComplete
import CasperLean.Blocks.BaselineTapContract
import CasperLean.Blocks.SampleAndHoldComplete
import CasperLean.Blocks.WindowDelayContract
import CasperLean.Blocks.XengDescrambleContract
import CasperLean.Blocks.XengDescramble4AntContract

/-! Integral source resolution for the pinned xeng initializer. Source errors,
successful empty construction, and child primitive-domain boundaries are distinct.
The raw antenna count distinguishes cleanup and mask back-population. The
drawing, window and TAPs all use the same post-clamp count. -/
namespace Casper.Xeng

structure RawConfig where
  ants : Int
  bits : Int
  accLen : Int
  addLatency : Int
  multLatency : Int
  bramLatency : Int
  useBramDelay : Int
  multTypes : List Int
  demux : Int
  deriving DecidableEq

structure Config where
  rawAnts : Int
  bits : Nat
  accLen : Nat
  addLatency : Nat
  multLatency : Nat
  bramLatency : Int
  useBramDelay : Int
  multTypes : List Int
  demux : Blocks.XengDescramble4Ant.Demux
  bits_pos : 0 < bits
  accLen_pos : 0 < accLen

def antennas (c : Config) : Nat := (max 4 c.rawAnts).toNat
def baselineCount (c : Config) : Nat := antennas c / 2
def frameLength (c : Config) : Nat := antennas c * c.accLen

def multiplier (c : Config) (index : Nat) : Int :=
  if c.multTypes.length = 1 then c.multTypes.headD 1 else c.multTypes[index]?.getD 1

def autoConfig (c : Config) : AutoTap.Config :=
  ⟨antennas c, c.bits, c.accLen, c.addLatency, c.multLatency,
    c.bramLatency, multiplier c 0, decide (c.useBramDelay ≠ 0), 2⟩

def baselineConfig (c : Config) (index : Nat) : CasperLean.BaselineTap.Config :=
  ⟨antennas c, index + 1, c.bits, c.accLen, c.addLatency, c.multLatency,
    c.bramLatency, multiplier c (index + 1), c.useBramDelay⟩

def generalConfig (c : Config) : CasperLean.Blocks.XengDescramble.Config :=
  ⟨antennas c, c.bits, c.accLen, c.demux.factor⟩

def fourConfig (c : Config) : Blocks.XengDescramble4Ant.Config :=
  ⟨c.bits, c.accLen, c.demux, c.accLen_pos, by
    have hb := c.bits_pos
    unfold Blocks.XengDescramble4Ant.resolvedLaneWidth
    omega⟩

def windowDelay (c : Config) : Int :=
  c.addLatency + c.multLatency + c.accLen + (antennas c : Int) / 2 + 2
def windowLag (c : Config) : Nat := (windowDelay c - 1).toNat

def holdConfig (c : Config) : SampleAndHold.Config :=
  ⟨Nat.clog 2 (frameLength c), (frameLength c : Int) - 1⟩

/-- Total primitive execution domain, including configurations rejected by mask preflight.
The fixed initializer additionally enforces DrawLegal before drawing. The child predicates
are explicit width/counter/latency domains, never assumptions about outputs. -/
def Legal (c : Config) : Prop :=
  c.rawAnts ≠ 0 ∧
  (antennas c = 4 ∨ 6 ≤ antennas c) ∧
  baselineCount c + 1 < c.accLen ∧
  (c.multTypes.length = 1 ∨ c.multTypes.length = baselineCount c + 1) ∧
  0 < windowDelay c ∧
  AutoTap.Legal (autoConfig c) ∧
  (∀ j : Fin (baselineCount c), CasperLean.BaselineTap.Legal (baselineConfig c j.val)) ∧
  (antennas c ≠ 4 → CasperLean.Blocks.XengDescramble.Resolved (generalConfig c))

instance (c : Config) : Decidable (Legal c) := by
  unfold Legal
  infer_instance

def rawAntennas (r : RawConfig) : Int := max 4 r.ants
def rawBaselineCount (r : RawConfig) : Int := rawAntennas r / 2

def ofRaw (r : RawConfig) (d : Blocks.XengDescramble4Ant.Demux)
    (hb : 0 < r.bits) (ha : 0 < r.accLen) : Config :=
  ⟨r.ants, r.bits.toNat, r.accLen.toNat, r.addLatency.toNat,
    r.multLatency.toNat, r.bramLatency, r.useBramDelay, r.multTypes, d,
    by omega, by omega⟩

/-- Zeros and ones select hardware just as in the accepted child wrappers.
The parent only permits the three explicit codes. -/
def validCodes (codes : List Int) : Bool :=
  codes.all (fun x => decide (x = 0 ∨ x = 1 ∨ x = 2))

def tapCount (c : Config) : Nat := baselineCount c + 1
def validSlots (c : Config) : Nat := antennas c * tapCount c
def elements (c : Config) : Nat := antennas c * (antennas c + 1) / 2
def wordPeriod (c : Config) : Nat := max 1 (frameLength c / validSlots c / c.demux.factor)
def readClocks (c : Config) : Nat := c.demux.factor * elements c * wordPeriod c
def slotClock (c : Config) (s : Nat) : Nat :=
  (s / tapCount c) * c.accLen + s % tapCount c

/-- Rearrange the signed MATLAB comparison to avoid truncating a negative
right side once the lower triangle has begun. -/
def lastTriangle (c : Config) (s : Nat) : Bool :=
  decide (s % tapCount c + s / tapCount c + 1 < tapCount c)

def lowerWrites (c : Config) : List Nat :=
  ((List.range (validSlots c)).filter (fun s => !lastTriangle c s)).map
    (fun s => slotClock c s + 2)

def upperWrites (c : Config) : List Nat :=
  ((List.range (validSlots c)).filter
    (fun s => lastTriangle c s && decide (s % tapCount c ≠ 0))).map
      (fun s => slotClock c s + 2)

def writeClocks (c : Config) : List Nat :=
  lowerWrites c ++ (upperWrites c).map (fun w => w + frameLength c)

/-- Keep the pivot in quarters. A fractional pivot cannot pass by truncation. -/
def pivotQuarters (c : Config) : Nat := if antennas c = 4 then 36 else 3 * validSlots c

def writeCountsFit (c : Config) : Prop :=
  4 * (lowerWrites c).length = pivotQuarters c ∧
  4 * (upperWrites c).length + pivotQuarters c = 4 * elements c

instance (c : Config) : Decidable (writeCountsFit c) := by unfold writeCountsFit; infer_instance

def readStart (c : Config) : Nat := slotClock c ((3 * validSlots c + 3) / 4 - 1) + 3
def firstRead (c : Config) (address : Nat) : Nat :=
  readStart c + (address * c.demux.factor + 1) * wordPeriod c
def lastRead (c : Config) (address : Nat) : Nat :=
  firstRead c address + (c.demux.factor - 1) * wordPeriod c

def readsInLifetime (c : Config) : Bool :=
  (writeClocks c).zipIdx.all (fun pair =>
    decide (pair.1 < firstRead c pair.2 ∧ lastRead c pair.2 < pair.1 + frameLength c))

def ScheduleFits (c : Config) : Prop :=
  tapCount c * c.demux.factor ≤ c.accLen ∧
  readClocks c ≤ frameLength c ∧ writeCountsFit c ∧ readsInLifetime c = true

instance (c : Config) : Decidable (ScheduleFits c) := by unfold ScheduleFits; infer_instance

/-- Conservative envelope for integer arithmetic before the child checks.
In particular, a qualified slot count is strictly below a frame, giving
headroom for the pivot, demux factors, wrap and read offsets. -/
def ScheduleDomain (c : Config) : Prop :=
  frameLength c ≤ 2^48 ∧ 8 * (2 * c.bits + 1 + Cmac.bitGrowth c.accLen) ≤ 2^53 ∧
  windowDelay c ≤ 2^53

instance (c : Config) : Decidable (ScheduleDomain c) := by unfold ScheduleDomain; infer_instance

def DrawLegal (c : Config) : Prop :=
  Legal c ∧ validCodes c.multTypes = true ∧ ScheduleDomain c ∧ ScheduleFits c

instance (c : Config) : Decidable (DrawLegal c) := by unfold DrawLegal; infer_instance

inductive Resolution where
  | empty
  | fiveAntennasRejected
  | cmacLatencyRejected
  | accumulationRejected
  | bitWidthRejected
  | bramSourceRejection
  | multiplierCountRejected
  | multiplierCodeRejected
  | unsupportedDemuxRejected
  | arithmeticDomainBoundary
  | outputSpaceRejected
  | readCapacityRejected
  | writeCountRejected
  | readLifetimeRejected
  | childDomainBoundary (configuration : Config)
  | resolved (configuration : Config)

/-- The four source schedule guards are successive and short-circuit.
Bounds failures mean the integral correspondence domain is exhausted. -/
def scheduled (c : Config) : Resolution :=
  if ¬ScheduleDomain c then .arithmeticDomainBoundary
  else if c.accLen < tapCount c * c.demux.factor then .outputSpaceRejected
  else if readClocks c > frameLength c then .readCapacityRejected
  else if ¬writeCountsFit c then .writeCountRejected
  else if readsInLifetime c = false then .readLifetimeRejected
  else if Legal c then .resolved c
  else .childDomainBoundary c

def badLatency (r : RawConfig) : Prop :=
  r.addLatency < 0 ∨ r.multLatency < 0 ∨ r.addLatency + r.multLatency < 1

instance (r : RawConfig) : Decidable (badLatency r) := by unfold badLatency; infer_instance

def badBram (r : RawConfig) : Prop :=
  r.useBramDelay ≠ 0 ∧ (r.bramLatency < 1 ∨ r.accLen ≤ r.bramLatency + 1)

instance (r : RawConfig) : Decidable (badBram r) := by unfold badBram; infer_instance

def resolve (r : RawConfig) : Resolution :=
  if r.ants = 0 then .empty
  else if rawAntennas r = 5 then .fiveAntennasRejected
  else if badLatency r then .cmacLatencyRejected
  else if rawBaselineCount r + 1 ≥ r.accLen then .accumulationRejected
  else if hb : 0 < r.bits then
    if badBram r then .bramSourceRejection
    else if r.multTypes.length ≠ 1 ∧ (r.multTypes.length : Int) ≠ rawBaselineCount r + 1 then
      .multiplierCountRejected
    else if validCodes r.multTypes = false then .multiplierCodeRejected
    else match Blocks.XengDescramble4Ant.Demux.ofInt r.demux with
      | none => .unsupportedDemuxRejected
      | some d =>
        if ha : 0 < r.accLen then scheduled (ofRaw r d hb ha)
        else .accumulationRejected
  else .bitWidthRejected

def maskDefault : RawConfig := ⟨0, 4, 128, 1, 1, 2, 1, [1], 4⟩
def fallbackDefault : RawConfig := ⟨8, 4, 128, 1, 1, 2, 1, [1], 1⟩

def maskAdapter (ants bits acc add mul bram useBram : Int)
    (useDedicated : List Int) (demux : Int) : RawConfig :=
  ⟨ants, bits, acc, add, mul, bram, useBram, useDedicated, demux⟩

def withMultiplierOverride (mask : RawConfig) (direct : Option (List Int)) : RawConfig :=
  {mask with multTypes := direct.getD mask.multTypes}

theorem mask_multiplier_forwarded (a b l d m r u x : Int) (p q : List Int) :
    let mask := maskAdapter a b l d m r u p x
    (withMultiplierOverride mask none).multTypes = p ∧
    (withMultiplierOverride mask (some q)).multTypes = q := ⟨rfl, rfl⟩

theorem configuration_coverage (r : RawConfig) :
    resolve r = .empty ∨ resolve r = .fiveAntennasRejected ∨
    resolve r = .cmacLatencyRejected ∨ resolve r = .accumulationRejected ∨
    resolve r = .bitWidthRejected ∨ resolve r = .bramSourceRejection ∨
    resolve r = .multiplierCountRejected ∨ resolve r = .multiplierCodeRejected ∨
    resolve r = .unsupportedDemuxRejected ∨ resolve r = .arithmeticDomainBoundary ∨
    resolve r = .outputSpaceRejected ∨ resolve r = .readCapacityRejected ∨ resolve r = .writeCountRejected ∨
    resolve r = .readLifetimeRejected ∨
    (∃ c, resolve r = .childDomainBoundary c) ∨ (∃ c, resolve r = .resolved c) := by
  cases h : resolve r <;> simp [h]

theorem scheduled_iff (c y : Config) :
    scheduled c = .resolved y ↔ c = y ∧ Legal c ∧ ScheduleDomain c ∧ ScheduleFits c := by
  unfold scheduled ScheduleFits
  split_ifs <;> simp_all <;> rintro rfl <;> omega

theorem resolved_matches_request (r : RawConfig) (c : Config)
    (h : resolve r = .resolved c) :
    DrawLegal c ∧ c.multTypes = r.multTypes ∧ c.rawAnts = r.ants := by
  unfold resolve at h
  repeat' first | split at h | contradiction
  obtain ⟨rfl, hl, hd, hs⟩ := (scheduled_iff _ _).mp h
  exact ⟨⟨hl, Bool.eq_true_of_not_eq_false (by assumption), hd, hs⟩, rfl, rfl⟩

theorem resolved_is_legal (r : RawConfig) (c : Config)
    (h : resolve r = .resolved c) : Legal c := (resolved_matches_request r c h).1.1

theorem resolved_schedule (r : RawConfig) (c : Config) (h : resolve r = .resolved c) :
    readClocks c ≤ frameLength c ∧ (writeClocks c).length = elements c ∧
    ∀ pair ∈ (writeClocks c).zipIdx,
      pair.1 < firstRead c pair.2 ∧ lastRead c pair.2 < pair.1 + frameLength c := by
  obtain ⟨_, cap, ⟨lo, hi⟩, safe⟩ := (resolved_matches_request r c h).1.2.2.2
  refine ⟨cap, ?_, ?_⟩
  · rw [writeClocks, List.length_append, List.length_map]
    omega
  · simpa only [readsInLifetime, List.all_eq_true, decide_eq_true_eq] using safe

theorem cmac_latency_preflight (r : RawConfig) (hn : r.ants ≠ 0) (hf : rawAntennas r ≠ 5)
    (h : r.addLatency < 0 ∨ r.multLatency < 0 ∨ r.addLatency + r.multLatency < 1) :
    resolve r = .cmacLatencyRejected := by
  simp [resolve, hn, hf, show badLatency r from h]

theorem five_preflight (r : RawConfig) (hf : r.ants = 5) :
    resolve r = .fiveAntennasRejected := by
  simp [resolve, rawAntennas, hf]

theorem empty_priority (r : RawConfig) (h : r.ants = 0) : resolve r = .empty := by
  simp [resolve, h]

theorem mask_default_empty : resolve maskDefault = .empty := by rfl

theorem antenna_lower_bound (c : Config) : 4 ≤ antennas c := by
  unfold antennas
  have h : (4 : Int) ≤ max 4 c.rawAnts := le_max_left _ _
  omega

theorem frame_positive (c : Config) : 0 < frameLength c := by
  have h := antenna_lower_bound c
  exact Nat.mul_pos (by omega) c.accLen_pos

theorem auto_legal (c : Config) (h : Legal c) : AutoTap.Legal (autoConfig c) :=
  h.2.2.2.2.2.1

theorem baseline_legal (c : Config) (h : Legal c) (j : Fin (baselineCount c)) :
    CasperLean.BaselineTap.Legal (baselineConfig c j.val) := h.2.2.2.2.2.2.1 j

theorem general_legal (c : Config) (h : Legal c) (hg : antennas c ≠ 4) :
    CasperLean.Blocks.XengDescramble.Resolved (generalConfig c) := h.2.2.2.2.2.2.2 hg

theorem hold_resolves (c : Config) :
    SampleAndHold.resolve (frameLength c) = .ok (holdConfig c) := by
  have hp := frame_positive c
  simp [SampleAndHold.resolve, holdConfig, Nat.ne_of_gt hp]

theorem hold_period (c : Config) : SampleAndHold.period (holdConfig c) = frameLength c :=
  SampleAndHold.resolved_config_period _ _ (hold_resolves c)

theorem window_lag_exact (c : Config) (h : Legal c) :
    (windowLag c : Int) + 1 = windowDelay c := by
  have hp := h.2.2.2.2.1
  unfold windowLag
  omega

theorem multiplier_broadcast (c : Config) (h : c.multTypes.length = 1) (j : Nat) :
    multiplier c j = c.multTypes.headD 1 := by simp [multiplier, h]

theorem multiplier_vector (c : Config) (h : c.multTypes.length ≠ 1) (j : Nat) :
    multiplier c j = c.multTypes[j]?.getD 1 := by simp [multiplier, h]

theorem guarded_child_clocks (c : Config) (h : Legal c) (j : Fin (baselineCount c)) :
    1 ≤ c.addLatency + c.multLatency ∧ AutoTap.BramBounds (autoConfig c) ∧
    frameLength c ≤ 2^53 ∧ (j.val + 1) * c.accLen ≤ 2^53 ∧
    antennas c ≤ 2^48 ∧ c.accLen ≤ 2^48 := by
  have ha := auto_legal c h
  have hl : 0 < c.multLatency + c.addLatency := ha.1.2.2.1
  exact ⟨by omega, ha.2.2.2.2.2.2, (baseline_legal c h j).2.2.2.2.2.2.2⟩

theorem window_tracks_auto (c : Config) :
    windowDelay c = AutoTap.syncLength (autoConfig c) := rfl

theorem postclamp_window (c : Config) (h : c.rawAnts < 4) :
    windowDelay c = c.addLatency + c.multLatency + (c.accLen : Int) + 4 := by
  unfold windowDelay antennas
  rw [max_eq_left (le_of_lt h)]
  omega

end Casper.Xeng
