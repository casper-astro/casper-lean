import CasperLean.Core.Ports
import CasperLean.Fixed.SyncDelayEn.History

namespace Casper.Fixed.SyncDelayEn
open SyncDelay (Storage Stream Input)

def rawTrigger (x : Stream) (t : Nat) : Bool := (x t).sync
def valid (x : Stream) (t : Nat) : Bool := (x t).sync && (x t).en

theorem fixed_zero (k : Storage) (x : Stream) (t : Nat) :
    output (fixed k 0) x t = .bit (x t).sync ∧ (run (fixed k 0) x t).count = 0 := by
  rw [output_pins, count_history _ _ (fixed_legal k 0 x), remaining, balance]
  cases latest _ _ <;> simp [lengthAt, fixed]

theorem fixed_one (k : Storage) (x : Stream) (t : Nat) :
    output (fixed k 1) x (t+1) =
      .bit ((x t).sync || (!(x t).en && (output (fixed k 1) x t).bitVal)) := by
  have h (j : Nat) : output (fixed k 1) x j = SyncDelay.output ⟨k, 1, true, false⟩ x j := by
    rw [output, clock, shared_generator, run_shared]; rfl
  rw [h (t+1), h t]
  simpa using SyncDelay.fixed_one k true x t

theorem startup (k : Storage) (d : Nat) (hd : 0 < d) (x : Stream) :
    output (fixed k d) x 0 = .bit false := by
  simp [output_pins, fixed, Nat.ne_of_gt hd, run, due]

/-- During an `en = false` stall with `sync = false`, `sync_delay_en` freezes its counter
    and preserves any due `Out = 1` level rather than dropping it. -/
theorem fixed_stall (k : Storage) (d : Nat) (hd : 0 < d) (x : Stream) (t : Nat)
    (hs : (x t).sync = false) (he : (x t).en = false) :
    (run (fixed k d) x (t+1)).count = (run (fixed k d) x t).count ∧
    output (fixed k d) x (t+1) = output (fixed k d) x t := by
  have h := disabled_stall (fixed k d) x (fixed_legal k d x) t hs he
  refine ⟨h.1, ?_⟩
  rw [output_pins, output_pins, h.2]
  simp [fixed, Nat.ne_of_gt hd]

/-- Real `.slx` SID 238 timing: `In = 1` loads `d` unconditionally (even when `en = 0`),
    and `Out = 1` holds whenever `d - 1` enabled clocks have elapsed strictly after `u`. -/
theorem fixed_timing (k : Storage) (d : Nat) (hd : 0 < d) (x : Stream) (t : Nat) :
    output (fixed k d) x t = .bit true ↔
      ∃ u, Last (rawTrigger x) u t ∧ d = ticks x t - ticks x (u+1) + 1 := by
  have ht : triggers (fixed k d) x = rawTrigger x := rfl
  rw [output_history _ _ (fixed_legal k d x), SyncDelay.Value.bit.injEq]
  have he := expiry_iff (fixed k d) x t
  rw [ht] at he
  simpa [contract, fixed, Nat.ne_of_gt hd, lengthAt] using he

theorem programmable_timing (k : Storage) (d : Nat) (x : Stream)
    (hx : Legal ⟨k, d, true⟩ x) (t : Nat) :
    output ⟨k, d, true⟩ x t = .bit true ↔
      (∃ u, Last (rawTrigger x) u t ∧ (x u).delay = ticks x t - ticks x (u+1) + 1) ∨
      ((x t).sync = true ∧ (x t).delay = 0) := by
  rw [output_history _ _ hx, SyncDelay.Value.bit.injEq, contract]
  simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [expiry_iff]
  rfl

theorem restart (c : Config) (x : Stream) (hx : Legal c x) (t : Nat)
    (ha : (x t).sync = true) :
    latest (triggers c x) (t+1) = some t ∧ (run c x (t+1)).count = lengthAt c (x t) := by
  have hl : load c (x t) = true := ha
  simp [latest, triggers, count_step c x hx, hl]

/-- Service rank is strictly increasing on clocks following an enabled edge. -/
theorem service_reaches (x : Stream) (u n T : Nat) (hn : ticks x u < n)
    (hu : u ≤ T) (ht : n ≤ ticks x T) :
    ∃ t, u < t ∧ t ≤ T ∧ moved x t = true ∧ ticks x t = n := by
  induction T with
  | zero =>
    have := ticks_mono x 0 u (Nat.zero_le _)
    omega
  | succ T ih =>
    by_cases hb : u ≤ T
    · by_cases h : n ≤ ticks x T
      · obtain ⟨t, h₁, h₂, h₃⟩ := ih hb h
        exact ⟨t, h₁, by omega, h₃⟩
      rw [ticks] at ht
      cases he : (x T).en <;> simp [he] at ht
      · omega
      exact ⟨T+1, by omega, by omega, he, by rw [ticks, he, Bool.toNat_true]; omega⟩
    · have := ticks_mono x (T+1) u (by omega)
      omega

/-- First enabled service clock reaching a target cumulative tick count `n ≥ ticks x u`. -/
theorem enabled_edge_at_tick (x : Stream) (u n T : Nat)
    (hlo : ticks x u ≤ n) (hu : u ≤ T) (hhi : n < ticks x T) :
    ∃ t, u ≤ t ∧ t < T ∧ (x t).en = true ∧ ticks x t = n := by
  obtain ⟨t1, ht1_lo, ht1_hi, hm, htk⟩ :=
    service_reaches x u (n + 1) T (by omega) hu (by omega)
  cases t1 with
  | zero => omega
  | succ t =>
    rw [moved] at hm
    rw [ticks, hm, Bool.toNat_true] at htk
    exact ⟨t, by omega, by omega, hm, by omega⟩

theorem enabled_edge_unique (x : Stream) (a b : Nat)
    (ha : (x a).en = true) (hb : (x b).en = true) (h : ticks x a = ticks x b) : a = b := by
  by_cases h₁ : a < b
  · have hm : ticks x (a + 1) ≤ ticks x b := ticks_mono x (a + 1) b (by omega)
    rw [ticks, ha, Bool.toNat_true] at hm
    omega
  by_cases h₂ : b < a
  · have hm : ticks x (b + 1) ≤ ticks x a := ticks_mono x (b + 1) a (by omega)
    rw [ticks, hb, Bool.toNat_true] at hm
    omega
  omega

theorem after_trigger (k : Storage) (d : Nat) (hd : 0 < d) (x : Stream) (u t : Nat)
    (hl : Last (rawTrigger x) u t) :
    output (fixed k d) x t = .bit true ↔
      ticks x t = ticks x (u+1) + (d - 1) := by
  rw [fixed_timing k d hd]
  constructor
  · rintro ⟨v, hv, h⟩
    have he := ((latest_iff _ _ _).mpr hv).symm.trans ((latest_iff _ _ _).mpr hl)
    cases Option.some.inj he
    have hm := ticks_mono x (u+1) t hl.1
    omega
  · intro h
    exact ⟨u, hl, by omega⟩

/-- **Explicit Non-Drop Behavioral Theorem (Bug #13)**:
    For any `DelayLen = d ≥ 1` and any single sync pulse at clock `u` (`(x u).sync = true`,
    regardless of whether `(x u).en` is `true` or `false`!), with arbitrary `en = false`
    stalls of any duration before or during countdown, once `d` enabled clocks arrive after `u`
    (`ticks x (u + 1) + d ≤ ticks x (T + 1)` with no reload on `(u, T]`), the sync pulse is
    **never dropped**: there exists a unique resumed enabled clock `t` (`u < t ≤ T`) where
    `(x t).en = true` AND `output (fixed k d) x t = .bit true` (so downstream `AND(Out, en)`
    receives an exact single-cycle valid pulse), after which the counter clears to `0`. -/
theorem stalled_sync_never_dropped (k : Storage) (d : Nat) (hd : 1 ≤ d)
    (x : Stream) (u T : Nat)
    (hsync : (x u).sync = true)
    (hquiet : ∀ j, u < j → j ≤ T → (x j).sync = false)
    (hservice : ticks x (u + 1) + d ≤ ticks x (T + 1)) :
    ∃ t, u < t ∧ t ≤ T ∧
      (x t).en = true ∧
      output (fixed k d) x t = .bit true ∧
      (run (fixed k d) x (t + 1)).count = 0 ∧
      ∀ j, u < j → j ≤ T →
        (((output (fixed k d) x j).bitVal && (x j).en) = true ↔ j = t) := by
  have huT : u + 1 ≤ T + 1 := by
    by_cases h : u + 1 ≤ T + 1
    · exact h
    have hm := ticks_mono x (T + 1) (u + 1) (by omega)
    omega
  obtain ⟨t, hlo, hhi, hen, htk⟩ :=
    enabled_edge_at_tick x (u + 1) (ticks x (u + 1) + (d - 1)) (T + 1)
      (by omega) huT (by omega)
  have hlast (j : Nat) (hj1 : u < j) (hj2 : j ≤ T) : Last (rawTrigger x) u j :=
    ⟨hj1, hsync, fun i hi1 hi2 => hquiet i hi1 (by omega)⟩
  have hout : output (fixed k d) x t = .bit true :=
    (after_trigger k d hd x u t (hlast t (by omega) (by omega))).mpr htk
  have hcnt1 : (run (fixed k d) x t).count = 1 := by
    rw [output_pins, due] at hout
    simp only [show (fixed k d).programmable = false from rfl,
      show (fixed k d).delayLen ≠ 0 from Nat.ne_of_gt hd,
      Bool.false_eq_true, ↓reduceIte, SyncDelay.Value.bit.injEq, decide_eq_true_eq] at hout
    exact hout.symm
  have hclear : (run (fixed k d) x (t + 1)).count = 0 := by
    rw [sync_load_priority (fixed k d) x (fixed_legal k d x) t]
    simp [hquiet t (by omega) (by omega), hen, hcnt1]
  refine ⟨t, by omega, by omega, hen, hout, hclear, ?_⟩
  intro j hj1 hj2
  constructor
  · intro hje
    simp only [Bool.and_eq_true] at hje
    have hoj : output (fixed k d) x j = .bit true := by
      rw [output_pins]
      have hbv := hje.1
      rw [output_pins] at hbv
      simpa [SyncDelay.Value.bitVal] using hbv
    have htkj := (after_trigger k d hd x u j (hlast j hj1 hj2)).mp hoj
    exact enabled_edge_unique x j t hje.2 hen (htkj.trans htk.symm)
  · rintro rfl
    simp [hout, hen, SyncDelay.Value.bitVal]

/-- Direct freeze-and-resume lemma: if `Counter == 1` coincides with an arbitrary multi-cycle
    `en = false` stall `[t₁, t₂)` and `en` resumes at `t₂`, `Out` stays `.bit true` throughout
    the stall AND on the resumed clock `t₂`, then clears to `0` at `t₂ + 1`. -/
theorem due_held_across_stall_and_delivered_on_resume (k : Storage) (d : Nat) (hd : 1 ≤ d)
    (x : Stream) (t₁ t₂ : Nat) (hle : t₁ ≤ t₂)
    (hdue : (run (fixed k d) x t₁).count = 1)
    (hstall : ∀ j, t₁ ≤ j → j < t₂ → (x j).sync = false ∧ (x j).en = false)
    (hresume : (x t₂).sync = false ∧ (x t₂).en = true) :
    (∀ j, t₁ ≤ j → j ≤ t₂ →
      (run (fixed k d) x j).count = 1 ∧ output (fixed k d) x j = .bit true) ∧
    (run (fixed k d) x (t₂ + 1)).count = 0 ∧
    output (fixed k d) x (t₂ + 1) = .bit false := by
  have hhold : ∀ m, m ≤ t₂ - t₁ → (run (fixed k d) x (t₁ + m)).count = 1 := by
    intro m hm
    induction m with
    | zero => simpa using hdue
    | succ m ih =>
      have hs := hstall (t₁ + m) (by omega) (by omega)
      rw [show t₁ + (m + 1) = (t₁ + m) + 1 by omega,
        (fixed_stall k d hd x (t₁ + m) hs.1 hs.2).1]
      exact ih (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hj2
    have hc : (run (fixed k d) x j).count = 1 := by
      have := hhold (j - t₁) (by omega)
      simpa [show t₁ + (j - t₁) = j by omega] using this
    refine ⟨hc, ?_⟩
    rw [output_pins, due, hc]
    simp [fixed, Nat.ne_of_gt hd]
  · have hc2 : (run (fixed k d) x t₂).count = 1 := by
      have := hhold (t₂ - t₁) (Nat.le_refl _)
      simpa [show t₁ + (t₂ - t₁) = t₂ by omega] using this
    rw [sync_load_priority (fixed k d) x (fixed_legal k d x) t₂]
    simp [hresume.1, hresume.2, hc2]
  · have hc2 : (run (fixed k d) x t₂).count = 1 := by
      have := hhold (t₂ - t₁) (Nat.le_refl _)
      simpa [show t₁ + (t₂ - t₁) = t₂ by omega] using this
    have hc3 : (run (fixed k d) x (t₂ + 1)).count = 0 := by
      rw [sync_load_priority (fixed k d) x (fixed_legal k d x) t₂]
      simp [hresume.1, hresume.2, hc2]
    rw [output_pins, due, hc3]
    simp [fixed, Nat.ne_of_gt hd]

/-- Concrete witness on the exact `DelayLen = 2` stall-at-`Counter = 1` scenario
    (`t=0: sync=1, en=1`; `t=1: sync=0, en=1`; `t=2: sync=0, en=0` [stall]; `t=3: sync=0, en=1` [resume]):
    `Out(3) = 1` on resume (never dropped!) and `Out(4) = 0`. -/
def stallAtDueTrace : Stream
  | 0 => ⟨true, true, 0⟩
  | 2 => ⟨false, false, 0⟩
  | _ => ⟨false, true, 0⟩

theorem stall_at_due_witness (k : Storage) :
    output (fixed k 2) stallAtDueTrace 0 = .bit false ∧
    output (fixed k 2) stallAtDueTrace 1 = .bit false ∧
    output (fixed k 2) stallAtDueTrace 2 = .bit true ∧
    (stallAtDueTrace 2).en = false ∧
    output (fixed k 2) stallAtDueTrace 3 = .bit true ∧
    (stallAtDueTrace 3).en = true ∧
    output (fixed k 2) stallAtDueTrace 4 = .bit false := by
  simp only [output_history (fixed k 2) stallAtDueTrace (fixed_legal k 2 stallAtDueTrace)]
  cases k <;> decide

theorem productive (c : Config) (u : Nat) :
    Legal c (SyncDelay.impulse u c.delayLen) ∧
    output c (SyncDelay.impulse u c.delayLen) (u+c.delayLen) = .bit true := by
  rw [output, clock, shared_generator, run_shared]
  exact SyncDelay.productive (shared c) u

theorem complete_contract (c : Config) (x : Stream) (hx : Legal c x) (t : Nat) :
    generate c = SyncDelay.layout
      (SyncDelay.rows c.delayLen (max 2 (c.delayLen.log2+1)) true c.programmable) ∧
    c.delayLen < 2^width c ∧ (run c x t).count < 2^width c ∧
    (run c x t).count = remaining c x t ∧
    clock (generate c) c (run c x t) (x t) = (run c x (t+1), .bit (contract c x t)) :=
  ⟨graph_exact c, (load_capacity c).2, counter_bound c x t,
   count_history c x hx t, Prod.ext rfl (output_history c x hx t)⟩

theorem admitted_contract (prior : Option SyncDelay.Graph) (raw : SyncDelay.MaskValue)
    (p : Bool) (c : Config) (hc : resolve raw p = some c) (x : Stream) (hx : Legal c x) (t : Nat) :
    initializeDrawing prior raw p = .drawn (generate c) ∧
    clock (generate c) c (run c x t) (x t) = (run c x (t+1), .bit (contract c x t)) ∧
    (run c x (t+1)).count = remaining c x (t+1) :=
  ⟨by simp [initializeDrawing, hc], (complete_contract c x hx t).2.2.2.2, count_history c x hx _⟩

end Casper.Fixed.SyncDelayEn

namespace Casper.Fixed.SyncDelayEn
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  if c.programmable then join (single flagTy) (single (unsignedTy (width c))) else single flagTy

def outputs : Ports := syncOnly

def encode : (c : Config) → Casper.Simulink.Stream (inputs c) → Nat → SyncDelay.Input
  | ⟨_, _, false⟩, x, t => ⟨(x t).sync, ((x t).data ()).getLsbD 0, 0⟩
  | ⟨_, _, true⟩, x, t =>
    ⟨(x t).sync, ((x t).data (.inl ())).getLsbD 0, ((x t).data (.inr ())).toNat⟩

def block (c : Config) : SimulinkBlock (inputs c) outputs :=
  ⟨fun x t => ⟨fun i => Empty.elim i, (output c (encode c x) t).bitVal⟩⟩

theorem spec (c : Config) : Spec (block c) (fun x t =>
    ⟨fun i => Empty.elim i, contract c (encode c x) t⟩) := by
  intro x
  have hx : Legal c (encode c x) := by
    intro hp t
    rcases c with ⟨k, d, p⟩
    change p = true at hp
    subst p
    exact ((x t).data (.inr ())).isLt
  funext t
  simp only [block, output, (complete_contract c (encode c x) hx t).2.2.2.2, SyncDelay.Value.bitVal]

/-- Only the zero-delay bypass ignores stalls. -/
theorem sync (k : SyncDelay.Storage) : SyncContract (block (fixed k 0)) 0 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change (output (fixed k 0) (encode (fixed k 0) x) t).bitVal = _
  rw [(fixed_zero k (encode (fixed k 0) x) t).1]
  rfl

end Simulink
end Casper.Fixed.SyncDelayEn
