/-
Public value, numerical, timing, event-identity and productive-operation
consequences of the complete delay_srl runner theorem. The fixed-prefix value
and witness proof patterns adapt the separate delay_slr candidate at PR #2,
09b0a1d26245b98327493682bfb88631622c149b; no declaration from that candidate
is imported or assumed. The two-stage synchronous optional behavior is kept.
-/
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.DelaySrlSemantics

namespace Casper.Blocks.DelaySrl

open Casper.HW

private theorem clockSample_value (L : ℕ) (data : ℕ → Option TV)
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, data s = some ⟨ty, x s⟩) (ht : t ≤ T) :
    clockSample L data t = some ⟨ty, delayed L 0 x t⟩ := by
  simp only [clockSample, hx t ht]
  by_cases hL : L ≤ t
  · simp [hL, hx (t-L) (by omega), delayed]
  · simp [hL, delayed]

/-- The independent contract preserves a present fixed-type input exactly.
This covers zero and every positive length, both modes, and arbitrary enables.
Only the finite prefix needed by this runner invocation is assumed present. -/
theorem spec_value (D : ℕ) (async : Bool) (ins : Inputs) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s) (ht : t ≤ T) :
    spec D async ins t =
      some ⟨ty, if async then enabledPipeline D x en t else delayed D 0 x t⟩ := by
  cases async with
  | false =>
    cases D with
    | zero => simpa [spec, delayed] using hx t ht
    | succ D =>
      cases D with
      | zero =>
        rw [← one_spec false ins t]
        exact clockSample_value 1 _ T t ty x hx ht
      | succ L =>
        rw [← split_spec L false ins t]
        have hs : ∀ s ≤ T,
            stageSpec false 1 (delayEnInput ins 0) (delayEnEnabled ins) s =
              some ⟨ty, delayed 1 0 x s⟩ := by
          intro s hst
          exact clockSample_value 1 _ T s ty x hx hst
        have h := clockSample_value (L+1)
          (stageSpec false 1 (delayEnInput ins 0) (delayEnEnabled ins))
          T t ty (delayed 1 0 x) hs ht
        simpa only [stageSpec, Bool.false_eq_true, ↓reduceIte, delayed_delayed,
          show L+1+1 = L+2 by omega] using h
  | true =>
    by_cases hD : D = 0
    · simpa [spec, hD, enabledPipeline] using hx t ht
    · have hb : initial (delayEnInput ins 0) = some ⟨ty, 0⟩ := by
        simp [initial, hx 0 (by omega), optionalBootTy]
      simp only [spec, hD, ↓reduceIte, hb]
      rw [servicedOutput_congr D (some (⟨ty,0⟩ : TV))
        (delayEnInput ins 0) (fun s => some (⟨ty,x s⟩ : TV))
        (delayEnEnabled ins) en t
        (by intro s hs; exact hx s (by omega))
        (by intro s hs; exact he s (by omega)), servicedOutput_some]

/-- Public runner values, including width, arithmetic type, binary point and
Boolean metadata. No arithmetic conversion or rounding is performed. -/
theorem value (D : ℕ) (async : Bool) (ins : Inputs) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s) (ht : t ≤ T) :
    delayEnInput ((active D async).run ins T) 0 t =
      some ⟨ty, if async then enabledPipeline D x en t else delayed D 0 x t⟩ := by
  rw [active_sample D async ins T t ht]
  exact spec_value D async ins T t ty x en hx he ht

theorem sync_value (D : ℕ) (ins : Inputs) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩) (ht : t ≤ T) :
    delayEnInput ((active D false).run ins T) 0 t = some ⟨ty, delayed D 0 x t⟩ := by
  simpa using value D false ins T t ty x (delayEnEnabled ins) hx (by intros; rfl) ht

theorem async_value (D : ℕ) (ins : Inputs) (T t : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s) (ht : t ≤ T) :
    delayEnInput ((active D true).run ins T) 0 t =
      some ⟨ty, enabledPipeline D x en t⟩ := by
  simpa using value D true ins T t ty x en hx he ht

private theorem enabled_prefix_lt (D : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool)
    (bound t : ℕ) (hb : 0 < bound) (hx : ∀ s ≤ t, x s < bound) :
    enabledPipeline D x en t < bound := by
  induction t generalizing D with
  | zero =>
    cases D with
    | zero => exact hx 0 (by omega)
    | succ D => simpa [enabledPipeline, enabledRegister] using hb
  | succ t ih =>
    cases D with
    | zero => exact hx (t+1) (by omega)
    | succ D =>
      rw [enabledPipeline_succ_time]
      split_ifs <;> apply ih <;> intro s hs <;> exact hx s (by omega)

/-- Canonical bit words remain canonical; the selected bits, all metadata,
and the signed/unsigned integer decoding are exact. Binary points are unchanged.
Thus this delay introduces zero numerical error, with no overflow operation. -/
theorem numerical (D : ℕ) (async : Bool) (ins : Inputs) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s)
    (hbits : ∀ s ≤ T, x s < 2^ty.w) (ht : t ≤ T) :
    ∃ out, delayEnInput ((active D async).run ins T) 0 t = some out ∧
      out.ty = ty ∧
      out.bits = (if async then enabledPipeline D x en t else delayed D 0 x t) ∧
      out.bits < 2^ty.w ∧
      out.val = Casper.Fixed.ofBits (ty.arith = .signed ∧ ¬ty.bool) ty.w out.bits := by
  refine ⟨_, value D async ins T t ty x en hx he ht, rfl, rfl, ?_, rfl⟩
  cases async with
  | false =>
    change delayed D 0 x t < 2^ty.w
    unfold delayed
    split
    · exact hbits (t-D) (by omega)
    · exact Nat.pow_pos (by decide)
  | true =>
    exact enabled_prefix_lt D x en (2^ty.w) t (Nat.pow_pos (by decide))
      (by intro s hs; exact hbits s (by omega))

/-- Exact decoded output; arithmetic type and binary point are unrestricted
model metadata, so signed, unsigned, Boolean and fixed-point words are covered. -/
theorem decoded_value (D : ℕ) (async : Bool) (ins : Inputs) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s) (ht : t ≤ T) :
    (delayEnInput ((active D async).run ins T) 0 t).map TV.val =
      some (Casper.Fixed.ofBits (ty.arith = .signed ∧ ¬ty.bool) ty.w
        (if async then enabledPipeline D x en t else delayed D 0 x t)) := by
  rw [value D async ins T t ty x en hx he ht]
  rfl

private def fits (v : Option TV) : Prop :=
  match v with | none => True | some v => v.bits < 2^v.ty.w

private theorem clockSample_fits (L : ℕ) (data : ℕ → Option TV) (t : ℕ)
    (hx : ∀ s ≤ t, fits (data s)) : fits (clockSample L data t) := by
  unfold clockSample
  cases h : data t with
  | none => trivial
  | some now =>
    split_ifs
    · exact hx (t-L) (by omega)
    · exact Nat.pow_pos (by decide)

private theorem spec_fits (D : ℕ) (async : Bool) (ins : Inputs) (t : ℕ)
    (hx : ∀ s ≤ t, fits (delayEnInput ins 0 s)) : fits (spec D async ins t) := by
  cases async with
  | false =>
    cases D with
    | zero => simpa [spec] using hx t (by omega)
    | succ D =>
      cases D with
      | zero =>
        rw [← one_spec false ins t]
        exact clockSample_fits 1 _ t hx
      | succ L =>
        rw [← split_spec L false ins t]
        apply clockSample_fits (L+1)
        intro s hs
        apply clockSample_fits 1
        intro r hr
        exact hx r (by omega)
  | true =>
    by_cases hD : D = 0
    · simpa [spec, hD] using hx t (by omega)
    · simp only [spec, hD, ↓reduceIte]
      apply servicedOutput_preserves fits
      · exact Nat.pow_pos (by decide)
      · exact hx

/-- The complete optional-value runner preserves canonical word widths even
for varying types, absent data and absent/non-Boolean control values. -/
theorem optional_fits (p : Config) (ins : Inputs) (T t : ℕ) (ht : t ≤ T)
    (hbits : ∀ s ≤ t, match delayEnInput ins 0 s with
      | none => True | some v => v.bits < 2^v.ty.w) :
    match delayEnInput ((drawing p).run ins T) 0 t with
      | none => True | some v => v.bits < 2^v.ty.w := by
  rw [sample_eq_spec p ins T t ht]
  split_ifs
  · trivial
  · exact spec_fits p.delayLen.toNat p.async ins t hbits

theorem zero_bypass (async : Bool) (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    delayEnInput ((active 0 async).run ins T) 0 t = delayEnInput ins 0 t := by
  rw [active_sample 0 async ins T t ht]
  simp [spec]

/-- The contract is causal under extension of both data and control histories.
Only controls strictly before the observation clock affect registered state. -/
theorem spec_congr (D : ℕ) (async : Bool) (ins ins' : Inputs) (t : ℕ)
    (hd : ∀ s ≤ t, delayEnInput ins 0 s = delayEnInput ins' 0 s)
    (he : async = true → ∀ s < t, delayEnEnabled ins s = delayEnEnabled ins' s) :
    spec D async ins t = spec D async ins' t := by
  cases D with
  | zero => simpa [spec] using hd t (by omega)
  | succ D =>
    cases D with
    | zero =>
      rw [← one_spec async ins t, ← one_spec async ins' t]
      exact stageSpec_congr async 1 _ _ _ _ t hd he
    | succ L =>
      rw [← split_spec L async ins t, ← split_spec L async ins' t]
      apply stageSpec_congr
      · intro s hs
        apply stageSpec_congr
        · intro r hr; exact hd r (by omega)
        · intro ha r hr; exact he ha r (by omega)
      · exact he

/-- Arbitrary finite prefixes of one legal infinite history give the same
observations; extending the input arrays and the horizon cannot change them. -/
theorem input_prefix_congr (p : Config) (ins ins' : Inputs) (T U t : ℕ)
    (ht : t ≤ T) (hu : t ≤ U)
    (hd : ∀ s ≤ t, delayEnInput ins 0 s = delayEnInput ins' 0 s)
    (he : p.async = true → ∀ s < t, delayEnEnabled ins s = delayEnEnabled ins' s) :
    delayEnInput ((drawing p).run ins T) 0 t =
      delayEnInput ((drawing p).run ins' U) 0 t := by
  rw [sample_eq_spec p ins T t ht, sample_eq_spec p ins' U t hu]
  split_ifs
  · rfl
  · exact spec_congr p.delayLen.toNat p.async ins ins' t hd he

theorem negative_empty (p : Config) (h : p.delayLen < 0) (ins : Inputs) (T : ℕ) :
    (drawing p).run ins T = #[] := by
  rw [drawing_negative p h, empty_run]

/-- Initial fill follows the explicit optional initial type, including the
one-bit fallback if data is initially absent. -/
theorem async_initial (D : ℕ) (hD : 0 < D) (ins : Inputs) (T : ℕ) :
    delayEnInput ((active D true).run ins T) 0 0 = initial (delayEnInput ins 0) := by
  rw [active_sample D true ins T 0 (by omega)]
  simp [spec, show D ≠ 0 by omega, servicedOutput, admittedHistory]

theorem async_hold (D : ℕ) (hD : 0 < D) (ins : Inputs) (T t : ℕ)
    (ht : t+1 ≤ T) (he : delayEnEnabled ins t = false) :
    delayEnInput ((active D true).run ins T) 0 (t+1) =
      delayEnInput ((active D true).run ins T) 0 t := by
  rw [active_sample D true ins T (t+1) ht, active_sample D true ins T t (by omega)]
  simp only [spec, show D ≠ 0 by omega, ↓reduceIte]
  exact serviced_hold D hD _ _ _ t he

/-- Every enabled child stage has the exact simultaneous register update law;
the pipeline's state obligations are discharged from the executable fold. -/
theorem child_state_step (L : ℕ) (ins : Inputs) (T t : ℕ) (ht : t+1 ≤ T) :
    delayEnInput (childSem true (L+1) ins T) 0 (t+1) =
      if delayEnEnabled ins t then delayEnInput (childSem true L ins T) 0 t
      else delayEnInput (childSem true (L+1) ins T) 0 t := by
  simp only [childSem, ↓reduceIte]
  rw [delayEnLSem_serviced (L+1) ins T (t+1) ht,
    delayEnLSem_serviced L ins T t (by omega),
    delayEnLSem_serviced (L+1) ins T t (by omega), servicedOutput_succ_time]

theorem sync_startup (D : ℕ) (ins : Inputs) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩)
    (ht : t ≤ T) (hs : t < D) :
    delayEnInput ((active D false).run ins T) 0 t = some ⟨ty, 0⟩ := by
  rw [sync_value D ins T t ty x hx ht, delayed_of_lt 0 x hs]

theorem async_startup (D : ℕ) (ins : Inputs) (T t : ℕ) (ht : t ≤ T)
    (hs : enabledCount (delayEnEnabled ins) t < D) :
    delayEnInput ((active D true).run ins T) 0 t = initial (delayEnInput ins 0) := by
  rw [active_sample D true ins T t ht]
  simp only [spec, show D ≠ 0 by omega, ↓reduceIte]
  exact serviced_startup D _ _ _ t hs

/-- Every clock-indexed input has its exact delivery clock, including bypass. -/
theorem sync_delivery (D : ℕ) (ins : Inputs) (T n : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩) (ht : n+D ≤ T) :
    delayEnInput ((active D false).run ins T) 0 (n+D) = some ⟨ty, x n⟩ := by
  rw [sync_value D ins T (n+D) ty x hx ht]
  simp [delayed]

/-- Delivery-clock identity is injective and order preserving independently
of payload values. -/
theorem clock_order (D a b : ℕ) :
    (a+D = b+D ↔ a=b) ∧ (a+D < b+D ↔ a<b) := by omega

theorem sync_decoding {α : Type} (decode : TV → α) (D : ℕ) (ins : Inputs)
    (T n : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩) (ht : n+D ≤ T) :
    (delayEnInput ((active D false).run ins T) 0 (n+D)).map decode =
      (delayEnInput ins 0 n).map decode := by
  rw [sync_delivery D ins T n ty x hx ht, hx n (by omega)]

/-- Mathematical fixed-point decoding of the existing TV metadata. -/
def fixedPoint (v : TV) : ℚ := (v.val : ℚ) / (2 : ℚ)^v.ty.bp

theorem sync_fixedPoint (D : ℕ) (ins : Inputs) (T n : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩) (ht : n+D ≤ T) :
    (delayEnInput ((active D false).run ins T) 0 (n+D)).map fixedPoint =
      (delayEnInput ins 0 n).map fixedPoint :=
  sync_decoding fixedPoint D ins T n ty x hx ht

/-- Restated async event contract at 6989d899e (CASPER-419):
for every legal positive delay `1 ≤ D ≤ maxDelayLen`, `resolve ⟨D, true⟩` succeeds
with explicit data Inport 1 and enable Inport 2 (no repeated Port 1 request), and
the runner delivers the exact payload indexed by `eventAt D`. -/
theorem async_event_contract (D : ℕ) (hD : 0 < D) (hMax : D ≤ maxDelayLen)
    (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    resolve ⟨(D : ℤ), true⟩ = .ok (active D true) ∧
    (active D true).prim .din = some (.inport 1) ∧
    (active D true).prim .en = some (.inport 2) ∧
    delayEnInput ((active D true).run ins T) 0 t =
      ((eventAt D (delayEnEnabled ins) t).map (delayEnInput ins 0)).getD
        (initial (delayEnInput ins 0)) := by
  refine ⟨?_, active_data_port D true, active_enable_port D, ?_⟩
  · have hle : (D : ℤ) ≤ (maxDelayLen : ℤ) := by omega
    rw [resolve_success ⟨(D : ℤ), true⟩ hle, drawing_nat]
  · rw [active_sample D true ins T t ht]
    simp only [spec, show D ≠ 0 by omega, ↓reduceIte]
    exact serviced_eventAt D _ _ _ t

/-- Timestamp tags are observable in the actual runner in both directions.
Tag `s+1` identifies admission clock `s`, while zero is reserved for unfilled
startup. Arbitrary enable histories are allowed; no output premise is assumed. -/
theorem async_tagged_identity (D : ℕ) (hD : 0 < D) (ins : Inputs)
    (T t : ℕ) (ty : Ty)
    (htags : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,s+1⟩)
    (ht : t ≤ T) (n : ℕ) :
    delayEnInput ((active D true).run ins T) 0 t = some ⟨ty,n+1⟩ ↔
      eventAt D (delayEnEnabled ins) t = some n := by
  have hev : delayEnInput ((active D true).run ins T) 0 t =
      ((eventAt D (delayEnEnabled ins) t).map (delayEnInput ins 0)).getD
        (initial (delayEnInput ins 0)) := by
    rw [active_sample D true ins T t ht]
    simp only [spec, show D ≠ 0 by omega, ↓reduceIte]
    exact serviced_eventAt D _ _ _ t
  rw [hev]
  have hb : initial (delayEnInput ins 0) = some ⟨ty,0⟩ := by
    simp [initial, htags 0 (by omega), optionalBootTy]
  cases he : eventAt D (delayEnEnabled ins) t with
  | none => simp [hb, TV.mk.injEq]
  | some k =>
    have hk : k < t := ((eventAt_exact D hD (delayEnEnabled ins) t k).mp he).1
    simp [htags k (by omega), TV.mk.injEq]

/-- An admission, including an absent optional datum, arrives after exactly
D-1 later enabled transitions, with no output-side premise. -/
theorem async_delivery (D : ℕ) (hD : 0 < D) (ins : Inputs) (T n t : ℕ)
    (ht : t ≤ T) (hnt : n < t) (hen : delayEnEnabled ins n = true)
    (hc : enabledCount (delayEnEnabled ins) t =
      enabledCount (delayEnEnabled ins) (n+1)+(D-1)) :
    delayEnInput ((active D true).run ins T) 0 t = delayEnInput ins 0 n := by
  rw [active_sample D true ins T t ht]
  simp only [spec, show D ≠ 0 by omega, ↓reduceIte]
  exact serviced_delivery D hD _ _ _ n t hnt hen hc

/-- Any decoding, including signed/fixed-point or externally defined packed
complex decoding, commutes with delivery because the entire TV is preserved. -/
theorem async_decoding {α : Type} (decode : TV → α) (D : ℕ) (hD : 0 < D)
    (ins : Inputs) (T n t : ℕ) (ht : t ≤ T) (hnt : n < t)
    (hen : delayEnEnabled ins n = true)
    (hc : enabledCount (delayEnEnabled ins) t =
      enabledCount (delayEnEnabled ins) (n+1)+(D-1)) :
    (delayEnInput ((active D true).run ins T) 0 t).map decode =
      (delayEnInput ins 0 n).map decode := by
  rw [async_delivery D hD ins T n t ht hnt hen hc]

theorem async_fixedPoint (D : ℕ) (hD : 0 < D) (ins : Inputs) (T n t : ℕ)
    (ht : t ≤ T) (hnt : n < t) (hen : delayEnEnabled ins n = true)
    (hc : enabledCount (delayEnEnabled ins) t =
      enabledCount (delayEnEnabled ins) (n+1)+(D-1)) :
    (delayEnInput ((active D true).run ins T) 0 t).map fixedPoint =
      (delayEnInput ins 0 n).map fixedPoint :=
  async_decoding fixedPoint D hD ins T n t ht hnt hen hc

/-- Finite sufficient input-side service ensures production within the same
finite prefix. The event identity is provided along with the payload. -/
theorem async_progress (D : ℕ) (hD : 0 < D) (ins : Inputs) (T n : ℕ)
    (hnT : n+1 ≤ T) (hen : delayEnEnabled ins n = true)
    (hc : enabledCount (delayEnEnabled ins) (n+1)+(D-1) ≤
      enabledCount (delayEnEnabled ins) T) :
    ∃ u, n < u ∧ u ≤ T ∧ eventAt D (delayEnEnabled ins) u = some n ∧
      delayEnInput ((active D true).run ins T) 0 u = delayEnInput ins 0 n := by
  obtain ⟨u, hnu, hu, heu, hvalue⟩ :=
    serviced_progress D hD (initial (delayEnInput ins 0)) (delayEnInput ins 0)
      (delayEnEnabled ins) n T hnT hen hc
  refine ⟨u, hnu, hu, heu, ?_⟩
  rw [active_sample D true ins T u hu]
  simpa [spec, show D ≠ 0 by omega] using hvalue

/-- Every event is produced on one unique enabled output-state update, under
finite sufficient input-side service. Held observations are not new arrivals. -/
theorem async_unique_progress (D : ℕ) (hD : 0 < D) (ins : Inputs) (T n : ℕ)
    (hnT : n < T) (hen : delayEnEnabled ins n = true)
    (hc : enabledCount (delayEnEnabled ins) (n+1)+(D-1) ≤
      enabledCount (delayEnEnabled ins) T) :
    ∃ u, n < u ∧ u ≤ T ∧ delayEnEnabled ins (u-1) = true ∧
      eventAt D (delayEnEnabled ins) u = some n ∧
      delayEnInput ((active D true).run ins T) 0 u = delayEnInput ins 0 n ∧
      ∀ v, 0 < v → delayEnEnabled ins (v-1) = true →
        eventAt D (delayEnEnabled ins) v = some n → v = u := by
  obtain ⟨u, hnu, hu, henU, heu, hvalue, hunique⟩ :=
    serviced_unique_progress D hD (initial (delayEnInput ins 0)) (delayEnInput ins 0)
      (delayEnEnabled ins) n T hnT hen hc
  refine ⟨u, hnu, hu, henU, heu, ?_, hunique⟩
  rw [active_sample D true ins T u hu]
  simpa [spec, show D ≠ 0 by omega] using hvalue

/-- A present input event and enough future input-side service produce a
present output, at one unique enabled state update. This is a production
guarantee, with no premise that an output happened to appear. -/
theorem async_present_progress (D : ℕ) (hD : 0 < D) (ins : Inputs) (T n : ℕ)
    (v : TV) (hnT : n < T) (hin : delayEnInput ins 0 n = some v)
    (hen : delayEnEnabled ins n = true)
    (hc : enabledCount (delayEnEnabled ins) (n+1)+(D-1) ≤
      enabledCount (delayEnEnabled ins) T) :
    ∃ u, n < u ∧ u ≤ T ∧ delayEnEnabled ins (u-1) = true ∧
      eventAt D (delayEnEnabled ins) u = some n ∧
      delayEnInput ((active D true).run ins T) 0 u = some v ∧
      ∀ s, 0 < s → delayEnEnabled ins (s-1) = true →
        eventAt D (delayEnEnabled ins) s = some n → s = u := by
  obtain ⟨u, hnu, hu, henU, heu, hout, hunique⟩ :=
    async_unique_progress D hD ins T n hnT hen hc
  exact ⟨u, hnu, hu, henU, heu, hout.trans hin, hunique⟩

theorem async_delivery_order (D : ℕ) (hD : 0 < D) (ins : Inputs)
    (T a b u v : ℕ) (hu : u ≤ T) (hv : v ≤ T) (hab : a < b)
    (ha : eventAt D (delayEnEnabled ins) u = some a)
    (hb : eventAt D (delayEnEnabled ins) v = some b) :
    u < v ∧
      delayEnInput ((active D true).run ins T) 0 u = delayEnInput ins 0 a ∧
      delayEnInput ((active D true).run ins T) 0 v = delayEnInput ins 0 b := by
  refine ⟨eventAt_order D hD _ a b u v hab ha hb, ?_, ?_⟩
  · rw [active_sample D true ins T u hu]
    simp only [spec, show D ≠ 0 by omega, ↓reduceIte, serviced_eventAt, ha]
    rfl
  · rw [active_sample D true ins T v hv]
    simp only [spec, show D ≠ 0 by omega, ↓reduceIte, serviced_eventAt, hb]
    rfl

/-- Always-enabled and synchronous operation agree on present fixed-type
histories. The arbitrary-Option theorem intentionally does not claim this. -/
theorem always_enabled (D : ℕ) (ins : Inputs) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty, x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = true) (ht : t ≤ T) :
    delayEnInput ((active D true).run ins T) 0 t =
      delayEnInput ((active D false).run ins T) 0 t := by
  rw [async_value D ins T t ty x (fun _ => true) hx he ht,
    enabledPipeline_always D x (fun _ => true) (by intros; rfl),
    sync_value D ins T t ty x hx ht]

def controlTV (b : Bool) : TV := ⟨{w := 1, bool := true}, if b then 1 else 0⟩

/-- A finite present data/control prefix with distinct positive timestamp tags.
The caller chooses any enable history; startup zero cannot equal an input tag. -/
def taggedInputs (T : ℕ) (ty : Ty) (en : ℕ → Bool) : Inputs :=
  #[(List.range (T+1)).toArray.map (fun s => some (⟨ty,s+1⟩ : TV)),
    (List.range (T+1)).toArray.map (fun s => some (controlTV (en s)))]

theorem tagged_inputs_shape (T : ℕ) (ty : Ty) (en : ℕ → Bool) :
    (taggedInputs T ty en).size = 2 ∧
      ∀ stream ∈ taggedInputs T ty en, stream.size = T+1 := by
  simp [taggedInputs]

theorem tagged_inputs_data (T : ℕ) (ty : Ty) (en : ℕ → Bool) (s : ℕ) (hs : s ≤ T) :
    delayEnInput (taggedInputs T ty en) 0 s = some ⟨ty,s+1⟩ := by
  simp [taggedInputs, delayEnInput, show s < T+1 by omega]

theorem tagged_inputs_control (T : ℕ) (ty : Ty) (en : ℕ → Bool)
    (s : ℕ) (hs : s ≤ T) :
    delayEnInput (taggedInputs T ty en) 1 s = some (controlTV (en s)) := by
  simp [taggedInputs, delayEnInput, show s < T+1 by omega]

theorem tagged_inputs_enable (T : ℕ) (ty : Ty) (en : ℕ → Bool) (s : ℕ) (hs : s ≤ T) :
    delayEnEnabled (taggedInputs T ty en) s = en s := by
  simp only [delayEnEnabled, tagged_inputs_control T ty en s hs]
  cases en s <;> rfl

/-- The distinct tagged domain has canonical words and Boolean controls for
every finite horizon when the selected word width accommodates the tags. -/
theorem tagged_canonical (T : ℕ) (ty : Ty) (en : ℕ → Bool)
    (hw : T+1 < 2^ty.w) :
    ∀ s ≤ T, delayEnInput (taggedInputs T ty en) 0 s = some ⟨ty,s+1⟩ ∧
      s+1 < 2^ty.w ∧
      delayEnInput (taggedInputs T ty en) 1 s = some (controlTV (en s)) ∧
      (controlTV (en s)).ty = {w := 1, bool := true} ∧
      (controlTV (en s)).bits < 2 ∧ delayEnEnabled (taggedInputs T ty en) s = en s := by
  intro s hs
  refine ⟨tagged_inputs_data T ty en s hs, by omega,
    tagged_inputs_control T ty en s hs, rfl, ?_, tagged_inputs_enable T ty en s hs⟩
  cases en s <;> decide

/-- A sufficiently wide canonical timestamp domain exists for every horizon. -/
theorem tagged_width_exists (T : ℕ) : ∃ ty : Ty, T+1 < 2^ty.w := by
  exact ⟨{w := T+1}, Nat.lt_two_pow_self⟩

/-- Concrete canonical-control executions identify every delivered event in
the public runner. Identical untagged payloads therefore cannot hide a wrong
latency, event order, or duplicate arrival in the proved family contract. -/
theorem tagged_run_identity (D : ℕ) (hD : 0 < D) (en : ℕ → Bool)
    (T t : ℕ) (ty : Ty) (ht : t ≤ T) (n : ℕ) :
    delayEnInput ((active D true).run (taggedInputs T ty en) T) 0 t = some ⟨ty,n+1⟩ ↔
      eventAt D en t = some n := by
  have hh : admittedHistory (fun s : ℕ => s) (delayEnEnabled (taggedInputs T ty en)) t =
      admittedHistory (fun s : ℕ => s) en t := by
    apply admittedHistory_congr
    · intros; rfl
    · intro s hs; exact tagged_inputs_enable T ty en s (by omega)
  have he : eventAt D (delayEnEnabled (taggedInputs T ty en)) t = eventAt D en t := by
    simp only [eventAt, hh]
  rw [async_tagged_identity D hD (taggedInputs T ty en) T t ty
    (fun s hs => tagged_inputs_data T ty en s hs) ht n, he]

/-- A finite mathematical data/control prefix with both streams present.
`legalConstantInputs` below selects the exact public interface of each mode. -/
def constantInputs (T : ℕ) (ty : Ty) (bits : ℕ) (enable : Bool) : Inputs :=
  #[(List.range (T+1)).toArray.map (fun _ => some (⟨ty,bits⟩ : TV)),
    (List.range (T+1)).toArray.map (fun _ => some (controlTV enable))]

theorem constant_delivery (D : ℕ) (async : Bool) (ty : Ty) (bits : ℕ) :
    delayEnInput ((active D async).run (constantInputs D ty bits true) D) 0 D =
      some ⟨ty, bits⟩ := by
  have hx : ∀ s ≤ D, delayEnInput (constantInputs D ty bits true) 0 s =
      some ⟨ty, bits⟩ := by
    intro s hs; simp [constantInputs, delayEnInput, show s < D+1 by omega]
  have he : ∀ s ≤ D, delayEnEnabled (constantInputs D ty bits true) s = true := by
    intro s hs
    simp [constantInputs, delayEnEnabled, delayEnInput, controlTV, show s < D+1 by omega]
  rw [value D async _ D D ty (fun _ => bits) (fun _ => true) hx he (by omega),
    enabledPipeline_always D (fun _ => bits) (fun _ => true) (by intros; rfl)]
  simp [delayed]

/-- Exactly the declared public inputs: data alone in ordinary mode and data
with a canonical Boolean enable in enabled mode, including zero-delay bypass. -/
def legalConstantInputs (T : ℕ) (ty : Ty) (bits : ℕ) (async : Bool) : Inputs :=
  wireInputs async
    ((List.range (T+1)).toArray.map (fun _ => some (⟨ty,bits⟩ : TV)))
    ((List.range (T+1)).toArray.map (fun _ => some (controlTV true)))

theorem legal_constant_shape (T : ℕ) (ty : Ty) (bits : ℕ) (async : Bool) :
    (legalConstantInputs T ty bits async).size = (if async then 2 else 1) ∧
      ∀ stream ∈ legalConstantInputs T ty bits async, stream.size = T+1 := by
  cases async <;> simp [legalConstantInputs, wireInputs]

theorem legal_constant_data (T : ℕ) (ty : Ty) (bits : ℕ) (async : Bool)
    (s : ℕ) (hs : s ≤ T) :
    delayEnInput (legalConstantInputs T ty bits async) 0 s = some ⟨ty,bits⟩ := by
  cases async <;> simp [legalConstantInputs, wireInputs, delayEnInput,
    show s < T+1 by omega]

theorem legal_constant_control (T : ℕ) (ty : Ty) (bits : ℕ) (async : Bool)
    (s : ℕ) (hs : s ≤ T) :
    delayEnInput (legalConstantInputs T ty bits async) 1 s =
      if async then some (controlTV true) else none := by
  cases async <;> simp [legalConstantInputs, wireInputs, delayEnInput,
    show s < T+1 by omega]

theorem legal_constant_delivery (D : ℕ) (async : Bool) (ty : Ty) (bits : ℕ) :
    delayEnInput ((active D async).run (legalConstantInputs D ty bits async) D) 0 D =
      some ⟨ty,bits⟩ := by
  cases async
  · simpa using sync_delivery D (legalConstantInputs D ty bits false) D 0 ty
      (fun _ => bits) (fun s hs => legal_constant_data D ty bits false s hs) (by omega)
  · exact constant_delivery D true ty bits

/-- A nonidentity startup/delivery witness for every positive depth and both
modes, using canonical nonzero data of every positive width. -/
theorem nonidentity (D : ℕ) (async : Bool) (hD : 0 < D) (ty : Ty) (hw : 0 < ty.w) :
    let ins := constantInputs D ty 1 true
    (1 : ℕ) < 2^ty.w ∧
    delayEnInput ((active D async).run ins D) 0 0 = some ⟨ty,0⟩ ∧
    delayEnInput ((active D async).run ins D) 0 D = some ⟨ty,1⟩ := by
  refine ⟨Nat.one_lt_two_pow (by omega), ?_, constant_delivery D async ty 1⟩
  have hx : ∀ s ≤ D, delayEnInput (constantInputs D ty 1 true) 0 s = some ⟨ty,1⟩ := by
    intro s hs; simp [constantInputs, delayEnInput, show s < D+1 by omega]
  have he : ∀ s ≤ D, delayEnEnabled (constantInputs D ty 1 true) s = true := by
    intro s hs
    simp [constantInputs, delayEnEnabled, delayEnInput, controlTV, show s < D+1 by omega]
  rw [value D async _ D 0 ty (fun _ => 1) (fun _ => true) hx he (by omega),
    enabledPipeline_always D (fun _ => 1) (fun _ => true) (by intros; rfl)]
  simp [delayed, show ¬D ≤ 0 by omega]

/-- Every nonnegative delay, every positive word width, and both modes admit
canonical present inputs with a nonzero delivered result. Zero is productive too. -/
theorem productive (D : ℕ) (async : Bool) (ty : Ty) (hw : 0 < ty.w) :
    ∃ ins, (∀ s ≤ D, delayEnInput ins 0 s = some ⟨ty,1⟩) ∧
      (∀ s ≤ D, delayEnEnabled ins s = true) ∧ (1 : ℕ) < 2^ty.w ∧
      delayEnInput ((active D async).run ins D) 0 D = some ⟨ty,1⟩ := by
  refine ⟨constantInputs D ty 1 true, ?_, ?_, Nat.one_lt_two_pow (by omega),
    constant_delivery D async ty 1⟩
  · intro s hs; simp [constantInputs, delayEnInput, show s < D+1 by omega]
  · intro s hs
    simp [constantInputs, delayEnEnabled, delayEnInput, controlTV, show s < D+1 by omega]

/-- Legal useful operation for every nonnegative depth and both modes, with
exact public input count and prefix lengths. Data words are canonical and
nonzero; an enable exists exactly when the source interface declares it. -/
theorem productive_legal (D : ℕ) (async : Bool) (ty : Ty) (hw : 0 < ty.w) :
    ∃ ins, ins.size = (if async then 2 else 1) ∧
      (∀ stream ∈ ins, stream.size = D+1) ∧
      (∀ s ≤ D, delayEnInput ins 0 s = some ⟨ty,1⟩) ∧
      (∀ s ≤ D, delayEnInput ins 1 s = if async then some (controlTV true) else none) ∧
      (1 : ℕ) < 2^ty.w ∧
      delayEnInput ((active D async).run ins D) 0 D = some ⟨ty,1⟩ := by
  obtain ⟨hs, hstreams⟩ := legal_constant_shape D ty 1 async
  exact ⟨legalConstantInputs D ty 1 async, hs, hstreams,
    fun s hs => legal_constant_data D ty 1 async s hs,
    fun s hs => legal_constant_control D ty 1 async s hs,
    Nat.one_lt_two_pow (by omega), legal_constant_delivery D async ty 1⟩

/-- Every legal nonempty finite-rational configuration (`0 ≤ q ≤ maxDelayLen`, integral)
is productive at 6989d899e. -/
theorem rational_productive (q : ℚ) (async : Bool) (ty : Ty) (hw : 0 < ty.w)
    (hi : q.den = 1) (h0 : 0 ≤ q.num) (hmax : q.num ≤ (maxDelayLen : ℤ)) :
    let D := q.num.toNat
    ∃ ins, (∀ s ≤ D, delayEnInput ins 0 s = some ⟨ty,1⟩) ∧
      (∀ s ≤ D, delayEnEnabled ins s = true) ∧ (1 : ℕ) < 2^ty.w ∧
      delayEnInput (Netlist.sem 0 (resolveRational q async) ins D) 0 D = some ⟨ty,1⟩ := by
  have hr : resolveRational q async = .ok (active q.num.toNat async) :=
    rational_integral_active q async hi h0 hmax
  obtain ⟨ins, hd, he, hb, ho⟩ := productive q.num.toNat async ty hw
  refine ⟨ins, hd, he, hb, ?_⟩
  rw [hr]
  exact ho

/-- Every successful nonempty numeric-array configuration at 6989d899e has a canonical
nonzero model delivery witness. -/
theorem numeric_productive (a : NumericArray) (async : Bool) (nl : Netlist Node)
    (ty : Ty) (hw : 0 < ty.w) (hne : nl ≠ empty)
    (h : resolveNumeric a async = .ok nl) :
    ∃ D ins, D ≤ maxDelayLen ∧ nl = active D async ∧
      (∀ s ≤ D, delayEnInput ins 0 s = some ⟨ty,1⟩) ∧
      (∀ s ≤ D, delayEnEnabled ins s = true) ∧ (1 : ℕ) < 2^ty.w ∧
      delayEnInput (Netlist.sem 0 (resolveNumeric a async) ins D) 0 D = some ⟨ty,1⟩ := by
  obtain ⟨_, _, _, _, hemp⟩ | ⟨q, _, _, h0, hm, hnl⟩ := numeric_success a async nl h
  · exact False.elim (hne hemp)
  · obtain ⟨ins, hd, he, hb, ho⟩ := productive q.num.toNat async ty hw
    refine ⟨q.num.toNat, ins, by omega, hnl, hd, he, hb, ?_⟩
    rw [h]
    simpa only [Netlist.sem, hnl] using ho

/-- Every successful nonempty numeric-array drawing at 6989d899e has an executable legal
witness using exactly its public input ports. -/
theorem numeric_productive_legal (a : NumericArray) (async : Bool) (nl : Netlist Node)
    (ty : Ty) (hw : 0 < ty.w) (hne : nl ≠ empty)
    (h : resolveNumeric a async = .ok nl) :
    ∃ D ins, D ≤ maxDelayLen ∧ nl = active D async ∧ ins.size = (inputPorts nl).length ∧
      (∀ stream ∈ ins, stream.size = D+1) ∧
      (∀ s ≤ D, delayEnInput ins 0 s = some ⟨ty,1⟩) ∧
      (∀ s ≤ D, delayEnInput ins 1 s = if async then some (controlTV true) else none) ∧
      (1 : ℕ) < 2^ty.w ∧
      delayEnInput (Netlist.sem 0 (resolveNumeric a async) ins D) 0 D = some ⟨ty,1⟩ := by
  obtain ⟨_, _, _, _, hemp⟩ | ⟨q, _, _, h0, hm, hnl⟩ := numeric_success a async nl h
  · exact False.elim (hne hemp)
  · obtain ⟨ins, hs, hstreams, hd, hc, hb, ho⟩ := productive_legal q.num.toNat async ty hw
    have hports : ins.size = (inputPorts nl).length := by
      rw [hnl, active_input_ports]
      cases async <;> simpa using hs
    refine ⟨q.num.toNat, ins, by omega, hnl, hports, hstreams, hd, hc, hb, ?_⟩
    rw [h]
    simpa only [Netlist.sem, hnl] using ho

/-- At 6989d899e, `NaN` is rejected by `validateattributes(..., {'finite'})` and produces
no public output streams. -/
theorem nan_rejected_sem_witness (async : Bool) :
    resolveScalar .nan async = .error nonfiniteDelayLenError ∧
    Netlist.sem 0 (resolveScalar .nan async) (constantInputs 0 {w:=4} 7 false) 0 = #[] := by
  exact ⟨rfl, rfl⟩

theorem zero_disabled_witness :
    delayEnInput ((active 0 true).run (constantInputs 0 {w:=4} 7 false) 0) 0 0 =
      some ⟨{w:=4},7⟩ := by
  rw [zero_bypass true _ 0 0 (by omega)]
  simp [constantInputs, delayEnInput]

theorem stall_witness :
    let ins : Inputs :=
      #[#[some ⟨{w:=4},7⟩,some ⟨{w:=4},9⟩,some ⟨{w:=4},11⟩,some ⟨{w:=4},13⟩],
        #[some (controlTV false),some (controlTV true),some (controlTV false),some (controlTV false)]]
    delayEnInput ((active 1 true).run ins 3) 0 1 = some ⟨{w:=4},0⟩ ∧
    delayEnInput ((active 1 true).run ins 3) 0 2 = some ⟨{w:=4},9⟩ ∧
    delayEnInput ((active 1 true).run ins 3) 0 3 = some ⟨{w:=4},9⟩ := by
  dsimp only
  rw [active_sample 1 true _ 3 1 (by omega), active_sample 1 true _ 3 2 (by omega),
    active_sample 1 true _ 3 3 (by omega)]
  decide

theorem split_stall_witness :
    let ins : Inputs :=
      #[#[some ⟨{w:=5},7⟩,some ⟨{w:=5},9⟩,some ⟨{w:=5},11⟩,some ⟨{w:=5},13⟩,
          some ⟨{w:=5},15⟩,some ⟨{w:=5},17⟩,some ⟨{w:=5},19⟩],
        #[some (controlTV true),some (controlTV false),some (controlTV true),
          some (controlTV false),some (controlTV true),some (controlTV false),some (controlTV false)]]
    delayEnInput ((active 3 true).run ins 6) 0 4 = some ⟨{w:=5},0⟩ ∧
    delayEnInput ((active 3 true).run ins 6) 0 5 = some ⟨{w:=5},7⟩ ∧
    delayEnInput ((active 3 true).run ins 6) 0 6 = some ⟨{w:=5},7⟩ ∧
    eventAt 3 (delayEnEnabled ins) 5 = some 0 := by
  dsimp only
  rw [active_sample 3 true _ 6 4 (by omega), active_sample 3 true _ 6 5 (by omega),
    active_sample 3 true _ 6 6 (by omega)]
  decide

theorem missing_admission_witness :
    let ins : Inputs :=
      #[#[none,some ⟨{w:=4},9⟩],#[some (controlTV true),some (controlTV false)]]
    delayEnInput ((active 1 true).run ins 1) 0 0 = some ⟨{w:=1},0⟩ ∧
    delayEnInput ((active 1 true).run ins 1) 0 1 = none := by
  dsimp only
  rw [active_sample 1 true _ 1 0 (by omega), active_sample 1 true _ 1 1 (by omega)]
  decide

theorem missing_enable_witness :
    let ins : Inputs := #[#[some ⟨{w:=4},7⟩,some ⟨{w:=4},9⟩],#[none,none]]
    delayEnInput ((active 1 true).run ins 1) 0 1 = some ⟨{w:=4},0⟩ := by
  dsimp only
  rw [active_sample 1 true _ 1 1 (by omega)]
  decide

/-- A real obstruction to collapsing the two synchronous children on the
repository's optional streams: the intermediate presence gate is observable. -/
theorem split_presence_counterexample :
    let ins : Inputs :=
      #[#[some ⟨{w:=4},7⟩,none,some ⟨{w:=4},11⟩,some ⟨{w:=4},13⟩]]
    delayEnInput ((active 3 false).run ins 3) 0 3 = none ∧
    delayEnInput ((delaySlrSync 3).run ins 3) 0 3 = some ⟨{w:=4},7⟩ := by
  dsimp only
  rw [active_sample 3 false _ 3 3 (by omega), delaySlrSync_run 3 (by decide)]
  simp [spec, delayEnInput, delaySlrPrefix]

/-- Startup typing also exposes the two-child structure when metadata varies. -/
theorem varying_metadata_witness :
    let ins : Inputs :=
      #[#[some ⟨{w:=8,arith:=.signed,bp:= -2},5⟩,some ⟨{w:=3,bp:=5},6⟩]]
    delayEnInput ((active 3 false).run ins 1) 0 1 =
      some ⟨{w:=8,arith:=.signed,bp:= -2},0⟩ ∧
    delayEnInput ((delaySlrSync 3).run ins 1) 0 1 = some ⟨{w:=3,bp:=5},0⟩ := by
  dsimp only
  rw [active_sample 3 false _ 1 1 (by omega), delaySlrSync_run 3 (by decide)]
  simp [spec, delayEnInput, delaySlrPrefix]

theorem signed_witness (D : ℕ) (async : Bool) :
    (delayEnInput ((active D async).run
      (constantInputs D {w:=4,arith:=.signed,bp:= -2} 15 true) D) 0 D).map TV.val = some (-1) := by
  rw [constant_delivery]
  decide

end Casper.Blocks.DelaySrl

namespace Casper.Blocks.DelaySrl
namespace Simulink
open Casper.Simulink

open Casper.HW

def inputs (ty : Ty) (async : Bool) : Ports :=
  if async then noSync (join (single ty) (single flagTy)) else single ty

def outputs (ty : Ty) (async : Bool) : Ports :=
  { single ty with hasSync := !async }

variable (ty : Ty) (async : Bool)

def encode : (a : Bool) → Stream (inputs ty a) → Nat → Bridge.Bank
  | false, x, t => Bridge.unary x t
  | true, x, t => #[Bridge.history (fun k => (x k).tv (.inl ())) t,
    Bridge.history (fun k => (x k).tv (.inr ())) t]

variable (D : Nat)

/-- In free-running mode the sync bit traverses a one-bit instance of the delay. -/
def tags (x : Stream (inputs ty async)) (t : Nat) : Bridge.Bank :=
  #[Bridge.history (fun k => ⟨flagTy, (x k).sync.toNat⟩) t]

def decode (x : Stream (inputs ty async)) (t : Nat) (v : Option TV) :
    PortFrame (outputs ty async) :=
  ⟨fun _ => Bridge.unpack ty v, !async &&
    ((delayEnInput ((active D false).run (tags ty async x t) t) 0 t).map TV.bits).getD 0 == 1⟩

def block : SimulinkBlock (inputs ty async) (outputs ty async) :=
  ⟨fun x t => decode ty async D x t
    (delayEnInput ((active D async).run (encode ty async x t) t) 0 t)⟩

/-- Enabled delays select the admitted event. Zero bypasses even during a stall. -/
def expected (ins : Inputs) (t : Nat) : Option TV :=
  if async && D != 0 then
    ((eventAt D (delayEnEnabled ins) t).map (delayEnInput ins 0)).getD
      (initial (delayEnInput ins 0))
  else DelaySrl.spec D async ins t

theorem spec (hMax : D ≤ maxDelayLen) : Spec (block ty async D) (fun x t =>
    decode ty async D x t (expected async D (encode ty async x t) t)) := by
  intro x
  funext t
  apply congrArg (decode ty async D x t)
  unfold expected
  split
  · rename_i h
    simp at h
    obtain ⟨ha, hd⟩ := h
    subst async
    exact (async_event_contract D (by omega) hMax _ t t le_rfl).2.2.2
  · exact active_sample D async _ t t le_rfl

theorem sync : SyncContract (block ty false D) D := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  have tag (k : Nat) (hk : k ≤ t) : delayEnInput (tags ty false x t) 0 k =
      some ⟨flagTy, (x k).sync.toNat⟩ := by
    simp [tags, Bridge.history, delayEnInput, show k < t + 1 by omega]
  change (((delayEnInput
    ((active D false).run (tags ty false x t) t) 0 t).map TV.bits).getD 0 == 1) = _
  rw [sync_value D _ t t flagTy (fun k => (x k).sync.toNat) tag le_rfl]
  simp only [shift, delayed, pulses, Option.map_some, Option.getD_some]
  split
  · cases (x (t - D)).sync <;> rfl
  · rfl

end Simulink
end Casper.Blocks.DelaySrl
