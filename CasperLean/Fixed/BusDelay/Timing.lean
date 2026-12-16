import CasperLean.Fixed.BusDelay.Execution

namespace Casper.Fixed.BusDelay
open Casper.HW Casper.Blocks

def Present (c : Config) (ins : Inputs) (x : Nat → TV) (t : Nat) : Prop :=
  (∀ s ≤ t, BusCreate.sample ins 0 s = some (x s)) ∧
  (∀ s ≤ t, c.ws.sum ≤ (x s).ty.w)

theorem wide (c : Config) (v : BusExpand.Value) (h : Legal c)
    (ins : Inputs) (x : Nat → TV) (t : Nat) (hx : Present c ins x t) :
    (run (install c v) ins t).head? = some (some (busDelayWideOutput c.ws c.delay c.enable x ins t)) := by
  rw [all_histories _ _ h,List.head?_cons,
    busDelay_wide_spec_value _ _ _ h.1 ins x t t (by omega) hx.1 hx.2]

def observed (g : Installed) (ws : List Nat) (ins : Inputs) (t q : Nat) : Option Nat :=
  ((run g ins t).head?.getD none).map fun y => Casper.field ws y.bits q

theorem public_field (c : Config) (v : BusExpand.Value) (h : Legal c)
    (ins : Inputs) (x : Nat → TV) (t q : Nat) (hq : q < c.ws.length) (hx : Present c ins x t) :
    observed (install c v) c.ws ins t q =
      some (if c.enable then enabledPipeline c.delay (busDelayMSBBits c.ws x q)
        (busDelayControlHistory ins q) t else delayed c.delay 0 (busDelayMSBBits c.ws x q) t) := by
  rw [observed,wide _ _ h _ x t hx,Option.getD_some,Option.map_some,
    busDelayWideOutput_field _ _ _ _ _ _ q hq]
  rfl

theorem startup (c : Config) (v : BusExpand.Value) (h : Legal c)
    (ins : Inputs) (x : Nat → TV) (t q : Nat) (hq : q < c.ws.length) (hx : Present c ins x t)
    (early : (if c.enable then enabledCount (busDelayControlHistory ins q) t else t) < c.delay) :
    observed (install c v) c.ws ins t q = some 0 := by
  rw [public_field _ _ h _ x _ _ hq hx]
  split at early
  · rw [ite_eq_left (by assumption),enabledPipeline_startup_count _ _ _ _ early]
  · rw [ite_eq_right (by assumption),delayed,ite_eq_right (by omega)]

theorem hold (c : Config) (v : BusExpand.Value) (h : Legal c)
    (ins : Inputs) (x : Nat → TV) (t q : Nat) (hq : q < c.ws.length) (hx : Present c ins x (t+1))
    (en : c.enable = true) (stall : busDelayControlHistory ins q t = false) :
    observed (install c v) c.ws ins (t+1) q = observed (install c v) c.ws ins t q := by
  have ht : Present c ins x t := ⟨fun s hs => hx.1 s (by omega),fun s hs => hx.2 s (by omega)⟩
  rw [public_field _ _ h _ x _ _ hq hx,public_field _ _ h _ x _ _ hq ht,
    ite_eq_left en,ite_eq_left en,enabledPipeline_hold _ _ _ (h.2.2.2.2 en) _ stall]

theorem service (c : Config) (v : BusExpand.Value) (h : Legal c)
    (ins : Inputs) (x : Nat → TV) (n t q : Nat) (hq : q < c.ws.length) (hx : Present c ins x t)
    (en : c.enable = true) (hn : n < t) (admit : busDelayControlHistory ins q n = true)
    (count : enabledCount (busDelayControlHistory ins q) t =
      enabledCount (busDelayControlHistory ins q) (n+1) + (c.delay-1)) :
    observed (install c v) c.ws ins t q = some (busDelayMSBBits c.ws x q n) := by
  rw [public_field _ _ h _ x _ _ hq hx,ite_eq_left en,
    enabledPipeline_delivery _ (h.2.2.2.2 en) _ _ n t hn admit count]

theorem progress (c : Config) (v : BusExpand.Value) (h : Legal c)
    (ins : Inputs) (x : Nat → TV) (n t q : Nat) (hq : q < c.ws.length) (hx : Present c ins x t)
    (en : c.enable = true) (hn : n < t) (admit : busDelayControlHistory ins q n = true)
    (enough : enabledCount (busDelayControlHistory ins q) (n+1) + (c.delay-1) ≤
      enabledCount (busDelayControlHistory ins q) t) :
    ∃ u, n < u ∧ u ≤ t ∧ observed (install c v) c.ws ins u q = some (busDelayMSBBits c.ws x q n) := by
  obtain ⟨u,hu,ht,hc⟩ := enabledCount_reaches _ _ _ t hn enough
  exact ⟨u,hu,ht,service c v h ins x n u q hq
    ⟨fun s hs => hx.1 s (by omega),fun s hs => hx.2 s (by omega)⟩ en hu admit hc⟩

theorem full_service (l : Nat) (x : Nat → Nat) (e : Nat → Bool) (n : Nat)
    (h : ∀ s, n ≤ s → s < n+l → e s = true) :
    enabledPipeline l x e (n+l) = x n := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← Nat.add_assoc,enabledPipeline_succ_time,ite_eq_left (h _ (by omega) (by omega))]
    exact ih (fun s hs hu => h s hs (by omega))

/-- When every lane advances for this interval, all output bits come from
the same input clock. No assumptions on service before that interval. -/
theorem packed_bits (c : Config) (v : BusExpand.Value) (h : Legal c)
    (ins : Inputs) (x : Nat → TV) (n : Nat) (hx : Present c ins x (n+c.delay))
    (hw : (x n).ty.w = c.ws.sum)
    (full : c.enable = true → ∀ q < c.ws.length, ∀ s, n ≤ s → s < n+c.delay →
      busDelayControlHistory ins q s = true) :
    ∃ y, (run (install c v) ins (n+c.delay)).head? = some (some y) ∧ y.ty = {w := c.ws.sum} ∧
      y.bits = (x n).bits % 2^c.ws.sum ∧
      ∀ j < c.ws.sum, y.bits.testBit j = (x n).bits.testBit j := by
  let y := busDelayWideOutput c.ws c.delay c.enable x ins (n+c.delay)
  have he (i : Nat) (hi : i < c.ws.length) :
      (busDelayWideLaneValue c.ws c.delay c.enable x ins (n+c.delay) i).bits =
        Casper.field c.ws (x n).bits i := by
    have hs := congrArg List.sum (List.take_append_drop (i+1) c.ws)
    rw [List.sum_append,List.sum_take_succ c.ws i hi] at hs
    have ht : (x n).ty.w - (c.ws.take i).sum - c.ws.getD i 0 = (c.ws.drop (i+1)).sum := by
      rw [List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
      omega
    change (if c.enable then enabledPipeline _ _ _ _ else delayed _ _ _ _) = _
    split
    · rw [full_service _ _ _ _ (full (by assumption) i hi),busDelayMSBBits,ht]
      rfl
    · rw [delayed,ite_eq_left (by omega),Nat.add_sub_cancel,busDelayMSBBits,ht]
      rfl
  have hb : y.bits = (x n).bits % 2^c.ws.sum := by
    rw [← concat_busFields]
    unfold y busDelayWideOutput
    apply congrArg Casper.concat
    apply List.ext_getElem
    · simp [busFields]
    · intro i hi _
      have hi' : i < c.ws.length := by simpa using hi
      simp [busFields,he i hi',List.getElem?_eq_getElem hi']
  refine ⟨y,wide _ _ h _ _ _ hx,rfl,hb,?_⟩
  intro j hj
  simp [hb,Nat.testBit_mod_two_pow,hj]

theorem retiming_invariant (c : Config) (v : BusExpand.Value) (h : Legal c)
    (ins : Inputs) (t : Nat) (r : Bool) :
    run (install {c with retime := r} v) ins t = run (install c v) ins t := by
  rw [all_histories _ _ (show Legal {c with retime := r} from h),all_histories c _ h]

end Casper.Fixed.BusDelay
