import CasperLean.Core.Ports
import CasperLean.Fixed.SyncDelayEn.History

namespace Casper.Fixed.SyncDelayEn
open SyncDelay (Storage Stream)

def valid (x : Stream) (t : Nat) := (x t).sync && (x t).en

theorem fixed_zero (k : Storage) (x : Stream) (t : Nat) :
    output (fixed k 0) x t = .bit (x t).sync ∧ (run (fixed k 0) x t).count = 0 := by
  rw [output_pins, count_history _ _ (fixed_legal k 0 x), remaining, balance]
  cases latest _ _ <;> simp [lengthAt, fixed]

theorem fixed_one (k : Storage) (x : Stream) (t : Nat) :
    output (fixed k 1) x (t+1) = .bit ((x t).sync && (x t).en) := by
  rw [output, clock, shared_generator, run_shared]
  exact SyncDelay.fixed_one k true x t

theorem startup (k : Storage) (d : Nat) (hd : 0 < d) (x : Stream) :
    output (fixed k d) x 0 = .bit false := by
  simp [output_pins, fixed, Nat.ne_of_gt hd, run, strobe]

theorem fixed_stall (k : Storage) (d : Nat) (hd : 0 < d) (x : Stream) (t : Nat)
    (he : (x t).en = false) :
    (run (fixed k d) x (t+1)).count = (run (fixed k d) x t).count ∧
    output (fixed k d) x (t+1) = .bit false := by
  have h := disabled_stall _ x (fixed_legal k d x) t (by simp [counted, fixed, hd]) he
  refine ⟨h.2.1, ?_⟩
  rw [output_pins, h.2.2.2]
  simp [fixed, Nat.ne_of_gt hd]

/-- Delay d counts enabled edges starting at the latest valid trigger.
    Output is on the wall clock immediately following edge d. -/
theorem fixed_timing (k : Storage) (d : Nat) (hd : 0 < d) (x : Stream) (t : Nat) :
    output (fixed k d) x t = .bit true ↔
      moved x t = true ∧ ∃ u, Last (valid x) u t ∧ ticks x t = ticks x u + d := by
  have hc : counted (fixed k d) = true := by simp [counted, fixed, hd]
  have ht : triggers (fixed k d) x = valid x := by
    funext j
    simp [triggers, load, hc, valid]
  rw [output_history _ _ (fixed_legal k d x), SyncDelay.Value.bit.injEq]
  have he := expiry_iff (fixed k d) x t hc
  rw [ht] at he
  simpa [contract, fixed, Nat.ne_of_gt hd, lengthAt] using he

theorem programmable_timing (k : Storage) (d : Nat) (x : Stream)
    (hx : Legal ⟨k, d, true⟩ x) (t : Nat) :
    output ⟨k, d, true⟩ x t = .bit true ↔
      (moved x t = true ∧ ∃ u, Last (valid x) u t ∧ ticks x t = ticks x u + (x u).delay) ∨
      (valid x t = true ∧ (x t).delay = 0) := by
  rw [output_history _ _ hx, SyncDelay.Value.bit.injEq, contract]
  simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [expiry_iff _ _ _ (by rfl)]
  rfl

theorem restart (c : Config) (x : Stream) (hx : Legal c x) (hc : counted c = true)
    (t : Nat) (ha : valid x t = true) :
    latest (triggers c x) (t+1) = some t ∧ (run c x (t+1)).count = lengthAt c (x t) := by
  have hl : load c (x t) = true := by rw [load, ite_eq_left hc]; exact ha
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

theorem service_unique (x : Stream) (a b : Nat) (ha : moved x a = true)
    (hb : moved x b = true) (h : ticks x a = ticks x b) : a = b := by
  by_cases h₁ : a < b
  · have := ticks_strict x a b h₁ hb
    omega
  by_cases h₂ : b < a
  · have := ticks_strict x b a h₂ ha
    omega
  omega

theorem after_trigger (k : Storage) (d : Nat) (hd : 0 < d) (x : Stream) (u t : Nat)
    (hl : Last (valid x) u t) :
    output (fixed k d) x t = .bit true ↔
      moved x t = true ∧ ticks x t = ticks x u + d := by
  rw [fixed_timing k d hd]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v, hv, h⟩
    have he := ((latest_iff _ _ _).mpr hv).symm.trans ((latest_iff _ _ _).mpr hl)
    cases Option.some.inj he
    exact h
  · exact fun h => ⟨u, hl, h⟩

/-- Finite input-side service suffices. An accepted trigger on the deadline
    itself is permitted, as are arbitrary invalid syncs throughout the interval. -/
theorem unique_delivery (k : Storage) (d : Nat) (hd : 0 < d) (x : Stream) (u T : Nat)
    (ha : valid x u = true) (hq : ∀ j, u < j → j < T → valid x j = false)
    (hs : ticks x u + d ≤ ticks x T) :
    ∃ t, u < t ∧ t ≤ T ∧ output (fixed k d) x t = .bit true ∧
      ∀ j, u < j → j ≤ T → output (fixed k d) x j = .bit true → j = t := by
  have hu : u ≤ T := by
    by_cases h : u ≤ T
    · exact h
    have := ticks_mono x T u (by omega)
    omega
  obtain ⟨t, hut, ht, hm, hn⟩ := service_reaches x u (ticks x u + d) T (by omega) hu hs
  have rule (j : Nat) (hj : u < j) (hT : j ≤ T) :=
    after_trigger k d hd x u j ⟨hj, ha, fun i hi hi' => hq i hi (by omega)⟩
  refine ⟨t, hut, ht, (rule t hut ht).mpr ⟨hm, hn⟩, ?_⟩
  intro j hj hT ho
  obtain ⟨hm', hn'⟩ := (rule j hj hT).mp ho
  exact service_unique x j t hm' hm (hn'.trans hn.symm)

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
