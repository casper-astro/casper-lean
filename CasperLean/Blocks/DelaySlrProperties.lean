import CasperLean.Blocks.DelaySlrFull
import CasperLean.Blocks.DelayEnableLemmas

namespace Casper.Blocks
open Casper.HW

/- These small generic count facts are adapted from SyncDelayEnComplete.
Keeping them private avoids making this family depend on other complete block
families solely for event-count arithmetic. -/
private theorem slrCount_mono (en : ℕ → Bool) : Monotone (enabledCount en) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [enabledCount]
  split_ifs <;> omega

private theorem slrCount_reaches (en : ℕ → Bool) (n k t : ℕ) (hn : n ≤ t)
    (hc : enabledCount en n+k ≤ enabledCount en t) :
    ∃ u, n ≤ u ∧ u ≤ t ∧ enabledCount en u = enabledCount en n+k := by
  induction t with
  | zero =>
    have hn0 : n=0 := by omega
    subst n
    have hk : k=0 := by simpa [enabledCount] using hc
    subst k
    exact ⟨0,by omega,by omega,by omega⟩
  | succ t ih =>
    by_cases hnt : n ≤ t
    · by_cases hct : enabledCount en n+k ≤ enabledCount en t
      · obtain ⟨u,hu,hut,he⟩ := ih hnt hct
        exact ⟨u,hu,by omega,he⟩
      · have hs : enabledCount en (t+1) ≤ enabledCount en t+1 := by
          simp only [enabledCount]
          split_ifs <;> omega
        exact ⟨t+1,hn,by omega,by omega⟩
    · have he : n=t+1 := by omega
      subst n
      have hk : k=0 := by omega
      subst k
      exact ⟨t+1,by omega,by omega,by omega⟩

private def slrControlTV (b : Bool) : TV :=
  ⟨{w := 1,bool := true},if b then 1 else 0⟩

/-- The independently specified delay on a present fixed-type finite prefix.
No output or internal-state premise is required. -/
theorem delaySlrSpec_value (D : ℕ) (async : Bool) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s) (ht : t ≤ T) :
    delaySlrSpec D async ins t =
      some ⟨ty,if async then enabledPipeline D x en t else delayed D 0 x t⟩ := by
  cases async with
  | false =>
    simp only [delaySlrSpec,show D ≠ 0 by omega,↓reduceIte,hx t ht,
      Option.bind_eq_bind,Option.bind_some]
    by_cases hDt : D ≤ t
    · simp [hDt,hx (t-D) (by omega),delayed]
    · simp [hDt,delayed]
  | true =>
    have hb : optionalBootTy (delayEnInput ins 0 0) = ty := by
      rw [hx 0 (by omega)]
      rfl
    simp only [delaySlrSpec,show D ≠ 0 by omega,↓reduceIte,hb]
    rw [servicedOutput_congr D (some (⟨ty,0⟩ : TV))
      (delayEnInput ins 0) (fun s => some (⟨ty,x s⟩ : TV))
      (delayEnEnabled ins) en t
      (by intro s hs; exact hx s (by omega))
      (by intro s hs; exact he s (by omega)),servicedOutput_some]

/-- Actual public runner values for both source modes, all positive delays,
all fixed types and every finite input/control history. Raw bits are preserved. -/
theorem delaySlrFull_value (D : ℕ) (async : Bool) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s) (ht : t ≤ T) :
    delayEnInput ((delaySlrFull D async).run ins T) 0 t =
      some ⟨ty,if async then enabledPipeline D x en t else delayed D 0 x t⟩ := by
  rw [delaySlrFull_sample D async ins T t ht]
  exact delaySlrSpec_value D async hD ins T t ty x en hx he ht

theorem delaySlrFull_sync_value (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,x s⟩) (ht : t ≤ T) :
    delayEnInput ((delaySlrFull D false).run ins T) 0 t =
      some ⟨ty,delayed D 0 x t⟩ := by
  simpa using delaySlrFull_value D false hD ins T t ty x (delayEnEnabled ins)
    hx (by intros; rfl) ht

theorem delaySlrFull_async_value (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s) (ht : t ≤ T) :
    delayEnInput ((delaySlrFull D true).run ins T) 0 t =
      some ⟨ty,enabledPipeline D x en t⟩ := by
  simpa using delaySlrFull_value D true hD ins T t ty x en hx he ht

private theorem slrEnabled_prefix_lt (D : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool)
    (bound t : ℕ) (hb : 0 < bound) (hx : ∀ s ≤ t, x s < bound) :
    enabledPipeline D x en t < bound := by
  induction t generalizing D with
  | zero =>
    cases D with
    | zero => exact hx 0 (by omega)
    | succ D => simpa [enabledPipeline,enabledRegister] using hb
  | succ t ih =>
    cases D with
    | zero => exact hx (t+1) (by omega)
    | succ D =>
      rw [enabledPipeline_succ_time]
      split_ifs <;> apply ih <;> intro s hs <;> exact hx s (by omega)

/-- Delay preserves the whole type and finite-width validity. It introduces
no arithmetic conversion, signedness change, binary-point change or truncation. -/
theorem delaySlrFull_numerical (D : ℕ) (async : Bool) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s)
    (hbits : ∀ s ≤ T, x s < 2^ty.w) (ht : t ≤ T) :
    ∃ out, delayEnInput ((delaySlrFull D async).run ins T) 0 t = some out ∧
      out.ty = ty ∧ out.bits < 2^ty.w := by
  refine ⟨_,delaySlrFull_value D async hD ins T t ty x en hx he ht,rfl,?_⟩
  cases async with
  | false =>
    change delayed D 0 x t < 2^ty.w
    unfold delayed
    split
    · exact hbits (t-D) (by omega)
    · exact Nat.pow_pos (by decide)
  | true =>
    exact slrEnabled_prefix_lt D x en (2^ty.w) t (Nat.pow_pos (by decide))
      (by intro s hs; exact hbits s (by omega))

/-- Optional data retains canonical finite-width validity even when an enabled
transition admits a missing value. The initial zero also satisfies the invariant. -/
theorem delaySlrFull_optional_fits (D : ℕ) (async : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T)
    (hbits : ∀ s ≤ t, match delayEnInput ins 0 s with
      | none => True | some v => v.bits < 2^v.ty.w) :
    match delayEnInput ((delaySlrFull D async).run ins T) 0 t with
      | none => True | some v => v.bits < 2^v.ty.w := by
  rw [delaySlrFull_sample D async ins T t ht]
  by_cases hD : D=0
  · simp [delaySlrSpec,hD]
  · cases async with
    | true =>
      simp only [delaySlrSpec,hD,↓reduceIte]
      apply servicedOutput_preserves (fun value : Option TV => match value with
        | none => True | some v => v.bits < 2^v.ty.w)
      · exact Nat.pow_pos (by decide)
      · exact hbits
    | false =>
      simp only [delaySlrSpec,hD,Bool.false_eq_true,↓reduceIte]
      cases hn : delayEnInput ins 0 t with
      | none => simp
      | some now =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        split_ifs
        · exact hbits (t-D) (by omega)
        · exact Nat.pow_pos (by decide)

theorem delaySlrFull_sync_startup (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,x s⟩)
    (ht : t ≤ T) (hs : t < D) :
    delayEnInput ((delaySlrFull D false).run ins T) 0 t = some ⟨ty,0⟩ := by
  rw [delaySlrFull_sync_value D hD ins T t ty x hx ht,delayed_of_lt 0 x hs]

/-- Enabled startup counts admissions rather than wall-clock cycles. -/
theorem delaySlrFull_async_startup (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s)
    (ht : t ≤ T) (hs : enabledCount en t < D) :
    delayEnInput ((delaySlrFull D true).run ins T) 0 t = some ⟨ty,0⟩ := by
  rw [delaySlrFull_async_value D hD ins T t ty x en hx he ht,
    enabledPipeline_startup_count D x en t hs]

/-- Initialization remains present even if the first external data sample is
missing; that case uses the explicitly specified one-bit fallback type. -/
theorem delaySlrFull_async_initial (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    delayEnInput ((delaySlrFull D true).run ins T) 0 0 =
      some ⟨optionalBootTy (delayEnInput ins 0 0),0⟩ := by
  rw [delaySlrFull_sample D true ins T 0 (by omega)]
  simp [delaySlrSpec,show D ≠ 0 by omega,servicedOutput,admittedHistory]

/-- A disabled transition holds the exact optional value and its metadata,
without requiring a present current data input. -/
theorem delaySlrFull_async_hold (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t+1 ≤ T)
    (he : delayEnEnabled ins t = false) :
    delayEnInput ((delaySlrFull D true).run ins T) 0 (t+1) =
      delayEnInput ((delaySlrFull D true).run ins T) 0 t := by
  cases D with
  | zero => omega
  | succ D =>
    rw [delaySlrFull_sample (D+1) true ins T (t+1) ht,
      delaySlrFull_sample (D+1) true ins T t (by omega)]
    simp only [delaySlrSpec,show D+1 ≠ 0 by omega,↓reduceIte]
    rw [servicedOutput_succ_time,he]
    rfl

/-- Every input sample has a unique fixed delivery clock in ordinary mode. -/
theorem delaySlrFull_sync_delivery (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T n : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,x s⟩) (ht : n+D ≤ T) :
    delayEnInput ((delaySlrFull D false).run ins T) 0 (n+D) = some ⟨ty,x n⟩ := by
  rw [delaySlrFull_sync_value D hD ins T (n+D) ty x hx ht]
  simp [delayed]

theorem delaySlrFull_clock_order (D a b : ℕ) :
    (a+D=b+D ↔ a=b) ∧ (a+D<b+D ↔ a<b) := by omega

/-- Admission rank identifies the original input event, even when values are
equal or themselves missing. No payload inequality premise is used. -/
theorem delaySlr_admitted_identity {α : Type} (data : ℕ → α) (en : ℕ → Bool)
    (n t : ℕ) (hnt : n < t) (hen : en n = true) :
    (admittedHistory data en t)[enabledCount en t-enabledCount en (n+1)]? =
      some (data n) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hnt' : n < t
    · have hp := ih hnt'
      have hc := slrCount_mono en (show n+1 ≤ t by omega)
      cases he : en t
      · simpa [admittedHistory,enabledCount,he] using hp
      · have hi : enabledCount en t+1-enabledCount en (n+1) =
            (enabledCount en t-enabledCount en (n+1))+1 := by omega
        simp only [admittedHistory,he,↓reduceIte]
        rw [show enabledCount en (t+1)=enabledCount en t+1 by simp [enabledCount,he],hi]
        simpa using hp
    · have heq : n=t := by omega
      subst n
      simp [admittedHistory,hen]

/-- Two admitted events have distinct ordered ranks, independent of their
payloads. This tracks event identity independently of payload equality. -/
theorem delaySlr_admission_order {α : Type} (data : ℕ → α) (en : ℕ → Bool)
    (a b t : ℕ) (hab : a < b) (hbt : b < t) (hea : en a = true) (heb : en b = true) :
    (admittedHistory data en t)[enabledCount en t-enabledCount en (a+1)]? = some (data a) ∧
    (admittedHistory data en t)[enabledCount en t-enabledCount en (b+1)]? = some (data b) ∧
    enabledCount en t-enabledCount en (b+1) < enabledCount en t-enabledCount en (a+1) := by
  refine ⟨delaySlr_admitted_identity data en a t (by omega) hea,
    delaySlr_admitted_identity data en b t hbt heb,?_⟩
  have hc := slrCount_mono en (show a+1 ≤ b by omega)
  have hct := slrCount_mono en (show b+1 ≤ t by omega)
  have hstep : enabledCount en (b+1)=enabledCount en b+1 := by simp [enabledCount,heb]
  omega

/-- The public runner delivers the exact admitted optional word after D-1
subsequent enabled transitions; an admitted `none` is preserved as such. -/
theorem delaySlrFull_async_optional_delivery (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T n t : ℕ) (ht : t ≤ T) (hnt : n < t)
    (hen : delayEnEnabled ins n = true)
    (hservice : enabledCount (delayEnEnabled ins) t =
      enabledCount (delayEnEnabled ins) (n+1)+(D-1)) :
    delayEnInput ((delaySlrFull D true).run ins T) 0 t = delayEnInput ins 0 n := by
  rw [delaySlrFull_sample D true ins T t ht]
  simp only [delaySlrSpec,show D ≠ 0 by omega,↓reduceIte,servicedOutput]
  have hi : enabledCount (delayEnEnabled ins) t-
      enabledCount (delayEnEnabled ins) (n+1)=D-1 := by omega
  rw [←hi,delaySlr_admitted_identity (delayEnInput ins 0) (delayEnEnabled ins) n t hnt hen]
  rfl

/-- Enough finite service delivers any admitted optional sample, including
`none`; no fixed type, data-presence or output-side premise is needed. -/
theorem delaySlrFull_async_optional_progress (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T n : ℕ) (hnT : n+1 ≤ T)
    (hen : delayEnEnabled ins n = true)
    (hservice : enabledCount (delayEnEnabled ins) (n+1)+(D-1) ≤
      enabledCount (delayEnEnabled ins) T) :
    ∃ u, n < u ∧ u ≤ T ∧
      delayEnInput ((delaySlrFull D true).run ins T) 0 u = delayEnInput ins 0 n := by
  obtain ⟨u,hnu,hu,hcount⟩ := slrCount_reaches (delayEnEnabled ins)
    (n+1) (D-1) T hnT hservice
  exact ⟨u,by omega,hu,
    delaySlrFull_async_optional_delivery D hD ins T n u hu (by omega) hen hcount⟩

/-- Distinct admitted events reach the terminal output in their original
order, with distinct delivery clocks even if their optional payloads are equal.
An output may still be held across disabled clocks. -/
theorem delaySlrFull_async_delivery_order (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T a b u v : ℕ)
    (hab : a < b) (hau : a < u) (hbv : b < v) (hu : u ≤ T) (hv : v ≤ T)
    (hea : delayEnEnabled ins a = true) (heb : delayEnEnabled ins b = true)
    (hsu : enabledCount (delayEnEnabled ins) u =
      enabledCount (delayEnEnabled ins) (a+1)+(D-1))
    (hsv : enabledCount (delayEnEnabled ins) v =
      enabledCount (delayEnEnabled ins) (b+1)+(D-1)) :
    u < v ∧
      delayEnInput ((delaySlrFull D true).run ins T) 0 u = delayEnInput ins 0 a ∧
      delayEnInput ((delaySlrFull D true).run ins T) 0 v = delayEnInput ins 0 b := by
  have hc := slrCount_mono (delayEnEnabled ins) (show a+1 ≤ b by omega)
  have hb : enabledCount (delayEnEnabled ins) (b+1) =
      enabledCount (delayEnEnabled ins) b+1 := by simp [enabledCount,heb]
  have huv : u < v := by
    by_contra hn
    have hm := slrCount_mono (delayEnEnabled ins) (show v ≤ u by omega)
    omega
  exact ⟨huv,
    delaySlrFull_async_optional_delivery D hD ins T a u hu hau hea hsu,
    delaySlrFull_async_optional_delivery D hD ins T b v hv hbv heb hsv⟩

/-- Finite input-side service suffices for delivery of a present data sample;
there is no assumed output condition or infinite fairness premise. -/
theorem delaySlrFull_async_progress (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T n : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (en : ℕ → Bool)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = en s)
    (hnT : n+1 ≤ T) (hen : en n = true)
    (hservice : enabledCount en (n+1)+(D-1) ≤ enabledCount en T) :
    ∃ u, n < u ∧ u ≤ T ∧
      delayEnInput ((delaySlrFull D true).run ins T) 0 u = some ⟨ty,x n⟩ := by
  obtain ⟨u,hnu,hu,hcount⟩ := slrCount_reaches en (n+1) (D-1) T hnT hservice
  refine ⟨u,by omega,hu,?_⟩
  rw [delaySlrFull_async_value D hD ins T u ty x en hx he hu,
    ←servicedOutput_some D ty x en u]
  unfold servicedOutput
  have hi : enabledCount en u-enabledCount en (n+1)=D-1 := by omega
  rw [ite_eq_right (by omega),←hi,
    delaySlr_admitted_identity (fun s => some (⟨ty,x s⟩ : TV)) en n u (by omega) hen]
  rfl

/-- On a present fixed-type input prefix, always-enabled service agrees with
ordinary delay. The presence premise matters for the model's optional values. -/
theorem delaySlrFull_always_enabled (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, delayEnInput ins 0 s = some ⟨ty,x s⟩)
    (he : ∀ s ≤ T, delayEnEnabled ins s = true) (ht : t ≤ T) :
    delayEnInput ((delaySlrFull D true).run ins T) 0 t =
      delayEnInput ((delaySlrFull D false).run ins T) 0 t := by
  rw [delaySlrFull_async_value D hD ins T t ty x (fun _ => true) hx he ht,
    enabledPipeline_always D x (fun _ => true) (by intros; rfl),
    delaySlrFull_sync_value D hD ins T t ty x hx ht]

/-- A concrete present input history with a common Boolean control value. -/
def delaySlrConstantInputs (T : ℕ) (ty : Ty) (bits : ℕ) (enable : Bool) :
    Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (fun _ => some (⟨ty,bits⟩ : TV)),
    (List.range (T+1)).toArray.map (fun _ => some (slrControlTV enable))]

theorem delaySlrFull_nonidentity (D : ℕ) (async : Bool) (hD : 0 < D) (ty : Ty) :
    let ins := delaySlrConstantInputs D ty 1 true
    delayEnInput ((delaySlrFull D async).run ins D) 0 0 = some ⟨ty,0⟩ ∧
    delayEnInput ((delaySlrFull D async).run ins D) 0 D = some ⟨ty,1⟩ := by
  let ins := delaySlrConstantInputs D ty 1 true
  have hx : ∀ s ≤ D, delayEnInput ins 0 s = some ⟨ty,1⟩ := by
    intro s hs
    simp [ins,delaySlrConstantInputs,delayEnInput,show s<D+1 by omega]
  have he : ∀ s ≤ D, delayEnEnabled ins s = true := by
    intro s hs
    simp [ins,delaySlrConstantInputs,delayEnEnabled,delayEnInput,slrControlTV,show s<D+1 by omega]
  have h0 := delaySlrFull_value D async hD ins D 0 ty (fun _ => 1) (fun _ => true)
    hx he (by omega)
  have hD' := delaySlrFull_value D async hD ins D D ty (fun _ => 1) (fun _ => true)
    hx he (by omega)
  have heq (t : ℕ) : enabledPipeline D (fun _ => 1) (fun _ => true) t =
      delayed D 0 (fun _ => 1) t :=
    enabledPipeline_always D (fun _ => 1) (fun _ => true) (by intros; rfl) t
  constructor
  · simpa [heq,delayed,show ¬D≤0 by omega] using h0
  · simpa [heq,delayed] using hD'

/-- Every positive source delay and both modes admit a canonical, nonzero
delivered value; productivity does not depend on selecting one special depth. -/
theorem delaySlrFull_productive (D : ℕ) (async : Bool) (hD : 0 < D)
    (ty : Ty) (hw : 0 < ty.w) :
    ∃ ins, (∀ s ≤ D, delayEnInput ins 0 s = some ⟨ty,1⟩) ∧
      (1 : ℕ) < 2^ty.w ∧
      delayEnInput ((delaySlrFull D async).run ins D) 0 D = some ⟨ty,1⟩ := by
  refine ⟨delaySlrConstantInputs D ty 1 true,?_,Nat.one_lt_two_pow (by omega),?_⟩
  · intro s hs
    simp [delaySlrConstantInputs,delayEnInput,show s<D+1 by omega]
  · exact (delaySlrFull_nonidentity D async hD ty).2

/-- Stalls hold the old value; the admitted value is the data at the enabled
clock, not the data at the previous wall-clock cycle. -/
theorem delaySlrFull_stall_witness :
    let ins : Array (Array (Option TV)) :=
      #[#[some ⟨{w:=4},7⟩,some ⟨{w:=4},9⟩,some ⟨{w:=4},11⟩,some ⟨{w:=4},13⟩],
        #[some (slrControlTV false),some (slrControlTV true),some (slrControlTV false),some (slrControlTV false)]]
    delayEnInput ((delaySlrFull 1 true).run ins 3) 0 1 = some ⟨{w:=4},0⟩ ∧
    delayEnInput ((delaySlrFull 1 true).run ins 3) 0 2 = some ⟨{w:=4},9⟩ ∧
    delayEnInput ((delaySlrFull 1 true).run ins 3) 0 3 = some ⟨{w:=4},9⟩ := by
  dsimp only
  rw [delaySlrFull_sample 1 true _ 3 1 (by omega),
    delaySlrFull_sample 1 true _ 3 2 (by omega),
    delaySlrFull_sample 1 true _ 3 3 (by omega)]
  decide

/-- Missing input at initialization creates the explicit fallback typed zero;
admitting that missing value subsequently yields `none`, not another zero. -/
theorem delaySlrFull_missing_witness :
    let ins : Array (Array (Option TV)) :=
      #[#[none,some ⟨{w:=4},9⟩],#[some (slrControlTV true),some (slrControlTV false)]]
    delayEnInput ((delaySlrFull 1 true).run ins 1) 0 0 = some ⟨{w:=1},0⟩ ∧
    delayEnInput ((delaySlrFull 1 true).run ins 1) 0 1 = none := by
  dsimp only
  rw [delaySlrFull_sample 1 true _ 1 0 (by omega),
    delaySlrFull_sample 1 true _ 1 1 (by omega)]
  decide

/-- With an absent current input, the enabled register can retain/deliver a
previous present word while the ordinary primitive's presence gate is absent. -/
theorem delaySlrFull_presence_gate_witness :
    let ins : Array (Array (Option TV)) :=
      #[#[some ⟨{w:=4},9⟩,none],#[some (slrControlTV true),some (slrControlTV true)]]
    delayEnInput ((delaySlrFull 1 true).run ins 1) 0 1 = some ⟨{w:=4},9⟩ ∧
    delayEnInput ((delaySlrFull 1 false).run ins 1) 0 1 = none := by
  dsimp only
  rw [delaySlrFull_sample 1 true _ 1 1 (by omega),
    delaySlrFull_sample 1 false _ 1 1 (by omega)]
  decide

end Casper.Blocks

/- Evaluated MATLAB values at the helper boundary. Dimensions are MATLAB size
vectors, elements in linear order. Finite components are the exact values *after*
class conversion. Both signed zeros denote 0 and all NaNs denote nan. -/
namespace Casper.Blocks.DelaySlr

inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  | logical | char
  deriving DecidableEq

inductive Part where
  | finite (q : ℚ) | nan | posInf | negInf
  deriving DecidableEq

abbrev Element := Part × Part
def realPart (q : ℚ) : Element := (.finite q, .finite 0)

inductive Value where
  | array (cls : Class) (dims : List ℕ) (items : List Element)
  | cell (dims : List ℕ) (items : List Value)

def shape : Value → List ℕ
  | .array _ s _ | .cell s _ => s

def classOf : Value → Option Class
  | .array c _ _ => some c
  | .cell .. => none

def isEmpty (x : Value) : Bool := (shape x).contains 0

def row (xs : List Value) : Value := .cell [1,xs.length] xs
def scalar (c : Class) (q : ℚ) : Value := .array c [1,1] [realPart q]
def number (q : ℚ) : Value := scalar .double q
def logical (b : Bool) : Value := scalar .logical (if b then 1 else 0)
def nan : Value := .array .double [1,1] [(.nan,.finite 0)]
def empty : Value := .array .double [0,0] []

def units (c : Char) : List ℕ :=
  if c.toNat < 65536 then [c.toNat]
  else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024]

def utf16 (s : String) : List ℕ := s.toList.flatMap units

def chars (s : String) : Value :=
  let u := utf16 s
  .array .char (if u.isEmpty then [0,0] else [1,u.length]) (u.map fun n => realPart n)

/- The strict flag implements same_values' per-node class check.
The NaN flag distinguishes isequaln from isequal, also inside cells. -/
mutual
def compareValue (strict nans : Bool) : Value → Value → Bool
  | .cell s xs, .cell t ys => s == t && compareItems strict nans xs ys
  | .array c s xs, .array d t ys =>
    (!strict || decide (c = d)) && s == t && decide (xs = ys) &&
      (nans || xs.all fun x => decide (x.1 ≠ .nan ∧ x.2 ≠ .nan))
  | _, _ => false
def compareItems (strict nans : Bool) : List Value → List Value → Bool
  | [], [] => true
  | x::xs, y::ys => compareValue strict nans x y && compareItems strict nans xs ys
  | _, _ => false
end

def isequal := compareValue false false
def isequaln := compareValue false true
def sameValues := compareValue true true

theorem compare_strict (a b : Value) : compareValue true true a b = true ↔ a = b := by
  refine Value.rec
    (motive_1 := fun x => ∀ y, compareValue true true x y = true ↔ x = y)
    (motive_2 := fun xs => ∀ ys, compareItems true true xs ys = true ↔ xs = ys)
    ?_ ?_ ?_ ?_ a b
  · intro c s xs y
    cases y <;> simp [compareValue,and_assoc]
  · intro s xs ih y
    cases y <;> simp [compareValue,ih]
  · intro ys
    cases ys <;> simp [compareItems]
  · intro x xs hx hxs ys
    cases ys <;> simp [compareItems,hx,hxs]

theorem sameValues_iff (a b : Value) : sameValues a b = true ↔ a = b :=
  compare_strict a b

theorem cell_comparison (s t : List ℕ) (xs ys : List Value) (strict nans : Bool) :
    compareValue strict nans (.cell s xs) (.cell t ys) =
      (s == t && compareItems strict nans xs ys) ∧
    compareValue strict nans (.array .double s []) (.cell t ys) = false ∧
    compareValue strict nans (.cell s xs) (.array .char t []) = false :=
  ⟨rfl,rfl,rfl⟩

theorem items_comparison (x y : Value) (xs ys : List Value) (strict nans : Bool) :
    compareItems strict nans (x::xs) (y::ys) =
      (compareValue strict nans x y && compareItems strict nans xs ys) ∧
    compareItems strict nans [] [] = true ∧
    compareItems strict nans [] (y::ys) = false ∧
    compareItems strict nans (x::xs) [] = false := ⟨rfl,rfl,rfl,rfl⟩

theorem array_comparison (c d : Class) (s t : List ℕ) (xs ys : List Element) :
    (isequaln (.array c s xs) (.array d t ys) = true ↔ s = t ∧ xs = ys) ∧
    (isequal (.array c s xs) (.array d t ys) = true ↔
      s = t ∧ xs = ys ∧ ∀ x ∈ xs, x.1 ≠ .nan ∧ x.2 ≠ .nan) ∧
    (sameValues (.array c s xs) (.array d t ys) = true ↔ c = d ∧ s = t ∧ xs = ys) := by
  simp [isequal,isequaln,compareValue,sameValues_iff,and_assoc]

theorem scalar_comparison (c d : Class) (q : ℚ) (i : Part) :
    scalar c q = .array c [1,1] [(.finite q,.finite 0)] ∧
    isequal (scalar c q) (scalar d q) = true ∧
    (isequaln (scalar c q) (.array d [1,1] [(.finite q,i)]) = true ↔ i = .finite 0) ∧
    (sameValues (scalar c q) (scalar d q) = true ↔ c = d) := by
  simp [scalar,realPart,isequal,isequaln,compareValue,sameValues_iff]
  exact eq_comm

theorem empty_shapes (c d : Class) (s t : List ℕ) (xs : List Element) (ys : List Value) :
    (isEmpty (.array c s xs) = true ↔ 0 ∈ s) ∧
    (isEmpty (.cell t ys) = true ↔ 0 ∈ t) ∧
    (isequaln (.array c s []) (.array d t []) = true ↔ s = t) ∧
    (sameValues (.cell s []) (.cell t []) = true ↔ s = t) := by
  simp [isEmpty,shape,isequaln,compareValue,sameValues_iff]

theorem encoding (c : Char) (s : String) (b : Bool) :
    units c = (if c.toNat < 0x10000 then [c.toNat] else
      [0xD800 + (c.toNat - 0x10000) / 1024, 0xDC00 + (c.toNat - 0x10000) % 1024]) ∧
    utf16 s = s.toList.flatMap units ∧
    chars s = .array .char (if (utf16 s).isEmpty then [0,0] else [1,(utf16 s).length])
      ((utf16 s).map fun n => (.finite n,.finite 0)) ∧
    logical b = scalar .logical (if b then 1 else 0) ∧ number 3 = scalar .double 3 ∧
    nan = .array .double [1,1] [(.nan,.finite 0)] ∧ empty = .array .double [0,0] [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem equality_examples :
    utf16 "𝄞" = [55348,56606] ∧ isequal (chars "A") (number 65) = true ∧
    isequaln (logical true) (number 1) = true ∧ isequal nan nan = false ∧
    isequaln nan nan = true ∧ sameValues (row [nan]) (row [nan]) = true ∧
    sameValues (row [row [logical false]]) (row [row [number 0]]) = false ∧
    isequaln (row [row [logical false]]) (row [row [number 0]]) = true ∧
    isequaln (.array .single [0,2] []) (.array .double [2,0] []) = false := by
  decide

/- Alternating name/value cells. A value spelling a name never participates. -/
abbrev Args := List Value

def lookup (key : Value) : Args → Option Value
  | k::v::xs => if sameValues k key then some v else lookup key xs
  | _ => none

theorem lookup_step (k v key : Value) (xs : Args) :
    lookup key (k::v::xs) = (if sameValues k key then some v else lookup key xs) ∧
    lookup key [] = none ∧ lookup key [k] = none := ⟨rfl,rfl,rfl⟩

theorem lookup_smaller (key v : Value) (xs : Args) (h : lookup key xs = some v) :
    sizeOf v < sizeOf xs := by
  induction xs using List.twoStepInduction with
  | nil => simp [lookup] at h
  | singleton => simp [lookup] at h
  | cons_cons k x rest ih _ =>
    simp only [lookup] at h
    split at h
    · cases h
      simp only [List.cons.sizeOf_spec]
      omega
    · have := ih h
      simp only [List.cons.sizeOf_spec]
      omega

def getVar (key : Value) (xs : Args) : Value :=
  match lookup key xs with
  | some v => v
  | none =>
    match _h : lookup (chars "defaults") xs with
    | some (.cell _ more) => getVar key more
    | _ => nan
termination_by sizeOf xs
decreasing_by
  have := lookup_smaller _ _ _ _h
  simp only [Value.cell.sizeOf_spec] at this
  omega

theorem get_explicit (key v : Value) (xs : Args) (h : lookup key xs = some v) :
    getVar key xs = v := by rw [getVar,h]

theorem get_nested (key : Value) (xs more : Args) (s : List ℕ)
    (h : lookup key xs = none) (hd : lookup (chars "defaults") xs = some (.cell s more)) :
    getVar key xs = getVar key more := by rw [getVar,h]; split <;> grind

theorem get_missing (key : Value) (xs : Args) (h : lookup key xs = none)
    (hd : lookup (chars "defaults") xs = none) : getVar key xs = nan := by
  rw [getVar,h]; split <;> grind

def defaults : Value := row [chars "DelayLen",number 9,chars "async",chars "on",
  chars "reg_retiming",chars "on",chars "block_version",number 1]

def keyArgs (args : Args) : Args := chars "defaults" :: defaults :: args
def callback (d a : Value) : Args := [chars "DelayLen",d,chars "async",a]
def maskArgs := callback (number 0) (chars "off")

theorem serialized (xs : Args) (d a : Value) :
    row xs = .cell [1,xs.length] xs ∧
    defaults = .cell [1,8] [chars "DelayLen",number 9,chars "async",chars "on",
      chars "reg_retiming",chars "on",chars "block_version",number 1] ∧
    keyArgs xs = chars "defaults" :: defaults :: xs ∧
    callback d a = [chars "DelayLen",d,chars "async",a] ∧
    maskArgs = [chars "DelayLen",number 0,chars "async",chars "off"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem callback_lookup (d a : Value) (tail : Args) :
    getVar (chars "DelayLen") (keyArgs (callback d a ++ tail)) = d ∧
    getVar (chars "async") (keyArgs (callback d a ++ tail)) = a := by
  constructor <;> apply get_explicit <;> rfl

theorem fallbacks :
    getVar (chars "DelayLen") (keyArgs []) = number 9 ∧
    getVar (chars "async") (keyArgs []) = chars "on" ∧
    getVar (chars "reg_retiming") (keyArgs []) = chars "on" ∧
    getVar (chars "block_version") (keyArgs []) = number 1 := by
  constructor
  · rw [get_nested _ _ _ _ (by rfl) (by rfl)]
    apply get_explicit; rfl
  refine ⟨?_,?_,?_⟩ <;> rw [get_nested _ _ _ _ (by rfl) (by rfl)] <;> apply get_explicit <;> rfl

/-- A change of signedness alone invalidates the ordered snapshot, even when
the numeric comparison succeeds. -/
theorem signed64_snapshot (q : ℚ) :
    isequaln (scalar .uint64 q) (scalar .int64 q) = true ∧
    sameValues (row [scalar .uint64 q]) (row [scalar .int64 q]) = false := by
  constructor
  · simp [isequaln,compareValue,scalar]
  · rw [← Bool.not_eq_true,sameValues_iff]
    simp [row,scalar]

/-- Opposite infinities remain distinct both in parameters and in snapshots. -/
theorem infinity_sign :
    let neg := Value.array .double [1,1] [(.negInf,.finite 0)]
    let pos := Value.array .double [1,1] [(.posInf,.finite 0)]
    isequal neg pos = false ∧ isequaln neg pos = false ∧
      sameValues (row [neg]) (row [pos]) = false := by
  decide

/-- Whole-record equality must still accept NaNs below any number of cells. -/
theorem isequaln_self (v : Value) : isequaln v v = true := by
  refine Value.rec
    (motive_1 := fun x => isequaln x x = true)
    (motive_2 := fun xs => compareItems false true xs xs = true)
    ?_ ?_ ?_ ?_ v
  · intro c s xs
    simp [isequaln,compareValue]
  · intro s xs ih
    simp [isequaln,compareValue,ih]
  · rfl
  · intro x xs hx hxs
    exact Bool.and_eq_true_iff.mpr ⟨hx,hxs⟩

theorem nested_nan :
    isequal (row [row [nan]]) (row [row [nan]]) = false ∧
    isequaln (row [row [nan]]) (row [row [nan]]) = true := by
  decide

end Casper.Blocks.DelaySlr

namespace Casper.Blocks.DelaySlr

/-- The two matches in same_state and eval_param differ. The outer match
needs just "=@". The inner match requires digits and the corresponding style. -/
structure Field where
  raw : String
  evaluated : Bool
  indexedStyle : Option String

structure Workspace where
  block : String
  field : Value → Field
  slResolve : String → String → String → Option Value

inductive Failure where
  | maskTypeMismatch | unresolved (key : Value) | emptyMaskParamError (key : Value)
  | unsupported | negative | multipleBlocks | interrupted

def evalParam (w : Workspace) (f : Field) : Option Value :=
  if f.raw.isEmpty || f.indexedStyle != some "edit" then some (chars f.raw)
  else w.slResolve f.raw w.block "expression"

def checkEmpty (w : Workspace) (k v : Value) : Option Failure :=
  let f := w.field k
  if isEmpty v && f.evaluated && !f.raw.isEmpty then
    match evalParam w f with
    | none => some (.unresolved k)
    | some x => if isEmpty x then none else some (.emptyMaskParamError k)
  else none

def validate (w : Workspace) : Args → Option Failure
  | k::v::xs =>
    match checkEmpty w k v with
    | some e => some e
    | none => validate w xs
  | _ => none

theorem evaluation (w : Workspace) (f : Field) :
    evalParam w f = if f.raw.isEmpty || f.indexedStyle != some "edit"
      then some (chars f.raw) else w.slResolve f.raw w.block "expression" := rfl

theorem validation_step (w : Workspace) (k v : Value) (xs : Args) :
    validate w [] = none ∧ validate w [k] = none ∧
    validate w (k::v::xs) =
      (match checkEmpty w k v with
       | some e => some e
       | none => validate w xs) ∧
    checkEmpty w k v =
      (if isEmpty v && (w.field k).evaluated && !(w.field k).raw.isEmpty then
        match evalParam w (w.field k) with
        | none => some (.unresolved k)
        | some x => if isEmpty x then none else some (.emptyMaskParamError k)
       else none) := ⟨rfl,rfl,rfl,rfl⟩

theorem evaluated_edit (w : Workspace) (k v : Value) (xs : Args)
    (hv : isEmpty v = true) (he : (w.field k).evaluated = true)
    (hr : (w.field k).raw.isEmpty = false) (hs : (w.field k).indexedStyle = some "edit") :
    validate w (k::v::xs) =
      match w.slResolve (w.field k).raw w.block "expression" with
      | none => some (.unresolved k)
      | some x => if isEmpty x then validate w xs else some (.emptyMaskParamError k) := by
  simp only [validate,checkEmpty,evalParam,hv,he,hr,hs]
  cases w.slResolve (w.field k).raw w.block "expression" with
  | none => rfl
  | some x => cases h : isEmpty x <;> simp [h]

/-- The opaque hash input abstracts mat2str/flatstrcell and hashcell.
Even an adversarial constant 27-bit hash satisfies the safety theorem. -/
abbrev Hash := Value → Fin (2^27)
def hashWord (hash : Hash) (key : Value) : Value := scalar .uint32 (hash key).val

abbrev Params := List (Value × Value)
def setField (k v : Value) (p : Params) : Params :=
  (k,v) :: p.filter (fun a => !sameValues a.1 k)
def parameters : Args → Params → Params
  | k::v::xs, p => parameters xs (setField k v p)
  | _, p => p

theorem parameter_step (k v : Value) (xs : Args) (p : Params) :
    parameters [] p = p ∧ parameters (k::v::xs) p =
      parameters xs ((k,v) :: p.filter (fun a => !sameValues a.1 k)) :=
  ⟨rfl,rfl⟩

theorem last_write (k v v' : Value) :
    parameters [k,v,k,v'] [] = [(k,v')] := by
  simp [parameters,setField,(sameValues_iff k k).mpr rfl]

/-- Missing fields differ from present empty arrays. The external shape flag
means scalar struct. Extra fields matter for whole-struct equality only. -/
structure Cache where
  scalarStruct : Bool := true
  state : Option Value := none
  version : Option Value := none
  snapshot : Option Value := none
  params : Option Params := none
  extras : Bool := false
  persistent : Bool := false

def hit (hash : Hash) (old : Cache) (xs : Args) : Bool :=
  match old.version, old.state, old.snapshot with
  | some v, some h, some snap =>
    old.scalarStruct && isequal v (number 3) && !isEmpty h &&
      isequal h (hashWord hash (row xs)) && sameValues snap (row xs)
  | _, _, _ => false

theorem hit_iff (hash : Hash) (old : Cache) (xs : Args) :
    hit hash old xs = true ↔
      old.scalarStruct = true ∧
      (∃ v, old.version = some v ∧ isequal v (number 3) = true) ∧
      (∃ h, old.state = some h ∧ isEmpty h = false ∧
        isequal h (scalar .uint32 (hash (row xs)).val) = true) ∧
      old.snapshot = some (.cell [1,xs.length] xs) := by
  cases hv : old.version <;> cases hh : old.state <;> cases hs : old.snapshot <;>
    simp [hit,hv,hh,hs,sameValues_iff,hashWord,row,and_assoc]

def sameState (w : Workspace) (hash : Hash) (old : Cache) (xs : Args) : Except Failure Bool :=
  match validate w xs with
  | some e => .error e
  | none => .ok (hit hash old xs)

theorem sameState_exact (w : Workspace) (hash : Hash) (old : Cache) (xs : Args) :
    sameState w hash old xs =
      match validate w xs with
      | some e => .error e
      | none => .ok (hit hash old xs) := rfl

theorem collision_free (w : Workspace) (hash : Hash) (old : Cache) (xs ys : Args)
    (hx : sameState w hash old xs = .ok true) (hy : sameState w hash old ys = .ok true) :
    xs = ys := by
  have unique (a : Args) (ha : sameState w hash old a = .ok true) :
      old.snapshot = some (.cell [1,a.length] a) := by
    unfold sameState at ha
    split at ha
    · contradiction
    · exact ((hit_iff ..).mp (Except.ok.inj ha)).2.2.2
  exact (Value.cell.inj (Option.some.inj ((unique xs hx).symm.trans (unique ys hy)))).2

def invalidate (old : Cache) : Cache :=
  match old.state with
  | some h => if old.scalarStruct && old.params.isSome && !isEmpty h
              then {old with state := some empty} else old
  | none => old

theorem invalidate_exact (old : Cache) :
    invalidate old =
      match old.state with
      | some h => if old.scalarStruct && old.params.isSome && !isEmpty h
                  then {old with state := some (.array .double [0,0] [])} else old
      | none => old := rfl

theorem invalidated_miss (hash : Hash) (old : Cache) (xs : Args) (hp : old.params.isSome = true) :
    hit hash (invalidate old) xs = false := by
  cases hs : old.state with
  | none => simp [invalidate,hs,hit_iff,← Bool.not_eq_true]
  | some v =>
    cases hb : old.scalarStruct <;> cases he : isEmpty v <;>
      simp [invalidate,hp,hs,hb,he,← Bool.not_eq_true,hit_iff,show isEmpty empty = true from rfl]

def record (lib : Bool) (hash : Hash) (key : Value) (args : Args) : Cache :=
  let p := some (parameters args [])
  if lib then {state := some empty, params := p, persistent := true}
  else {state := some (hashWord hash key), version := some (number 3),
        snapshot := some key, params := p, persistent := true}

theorem record_exact (hash : Hash) (key : Value) (args : Args) :
    record false hash key args =
      {state := some (scalar .uint32 (hash key).val), version := some (scalar .double 3),
       snapshot := some key, params := some (parameters args []), persistent := true} ∧
    record true hash key args =
      {state := some empty, params := some (parameters args []), persistent := true} :=
  ⟨rfl,rfl⟩

theorem saved_hit_iff (hash : Hash) (xs ys args : Args) :
    (hit hash (record false hash (row xs) args) ys = true ↔ xs = ys) ∧
    hit hash (record true hash (row xs) args) ys = false := by
  refine ⟨?_,rfl⟩
  constructor
  · intro h
    exact (Value.cell.inj (Option.some.inj ((hit_iff ..).mp h).2.2.2)).2
  · rintro rfl
    simp [hit,record,hashWord,sameValues_iff,number,scalar,isequal,compareValue,realPart,isEmpty,shape]

def fieldsMatch (test : Value → Value → Bool) (p q : Params) : Bool :=
  p.all fun a => q.any fun b => sameValues a.1 b.1 && test a.2 b.2

def optEq (a b : Option Value) : Bool :=
  match a,b with
  | some x,some y => isequaln x y
  | none,none => true
  | _,_ => false

/-- Whole struct equality before the extra top-level parameter class guard.
Comparison is against a fresh record, which has no additional fields. -/
def equalRecord (old fresh : Cache) : Bool :=
  old.scalarStruct && !old.extras && optEq old.state fresh.state &&
    optEq old.version fresh.version && optEq old.snapshot fresh.snapshot &&
    match old.params, fresh.params with
    | some p,some q => fieldsMatch isequaln p q && fieldsMatch isequaln q p
    | _,_ => false

def classesMatch (old fresh : Cache) : Bool :=
  match old.params, fresh.params with
  | some p,some q => fieldsMatch (fun x y => decide (classOf x = classOf y)) q p
  | _,_ => false

theorem field_guard (p q : Params) (test : Value → Value → Bool) :
    fieldsMatch test p q = true ↔
      ∀ a ∈ p, ∃ b ∈ q, a.1 = b.1 ∧ test a.2 b.2 = true := by
  simp [fieldsMatch,sameValues_iff]

theorem class_guard (old fresh : Cache) (p q : Params)
    (hp : old.params = some p) (hq : fresh.params = some q) :
    classesMatch old fresh = true ↔ ∀ a ∈ q, ∃ b ∈ p, a.1 = b.1 ∧ classOf a.2 = classOf b.2 := by
  simp [classesMatch,hp,hq,field_guard]

theorem struct_guard (old fresh : Cache) (p q : Params)
    (hp : old.params = some p) (hq : fresh.params = some q) :
    equalRecord old fresh =
      (old.scalarStruct && !old.extras && optEq old.state fresh.state &&
       optEq old.version fresh.version && optEq old.snapshot fresh.snapshot &&
       (fieldsMatch isequaln p q && fieldsMatch isequaln q p)) := by
  simp only [equalRecord,hp,hq]

inductive Save where
  | odd | unchanged | write (next : Cache) | failed (e : Failure)

def separateSave (w : Workspace) (hash : Hash) (old fresh : Cache) (xs : Args) : Save :=
  if old.persistent && equalRecord old fresh then
    match sameState w hash old xs with
    | .error e => .failed e
    | .ok b => if b && classesMatch old fresh then .unchanged else .write fresh
  else .write fresh

def saveState (w : Workspace) (lib : Bool) (hash : Hash) (old : Cache) (args : Args) : Save :=
  match args with
  | .cell s xs :: rest =>
    if rest.length % 2 != 0 then .odd
    else separateSave w hash old (record lib hash (.cell s xs) rest) xs
  | _ => if args.length % 2 != 0 then .odd else .write (record lib hash (row args) args)

theorem separate_key (w : Workspace) (lib : Bool) (hash : Hash) (old : Cache)
    (s : List ℕ) (xs rest : Args) :
    saveState w lib hash old (.cell s xs :: rest) =
      if rest.length % 2 != 0 then .odd
      else separateSave w hash old (record lib hash (.cell s xs) rest) xs := rfl

theorem separate_skip_iff (w : Workspace) (hash : Hash) (old fresh : Cache) (xs : Args) :
    separateSave w hash old fresh xs = .unchanged ↔
      old.persistent = true ∧ equalRecord old fresh = true ∧
      sameState w hash old xs = .ok true ∧ classesMatch old fresh = true := by
  cases h : sameState w hash old xs <;> simp [separateSave,h] <;> split_ifs <;> grind

theorem separate_order (w : Workspace) (hash : Hash) (old fresh : Cache) (xs : Args) :
    separateSave w hash old fresh xs =
      if old.persistent && equalRecord old fresh then
        match sameState w hash old xs with
        | .error e => .failed e
        | .ok b => if b && classesMatch old fresh then .unchanged else .write fresh
      else .write fresh := rfl

theorem ordinary_save (w : Workspace) (lib : Bool) (hash : Hash) (old : Cache) (args : Args) :
    saveState w lib hash old (keyArgs args) =
      if (keyArgs args).length % 2 != 0 then .odd
      else .write (record lib hash (row (keyArgs args)) (keyArgs args)) := rfl

theorem version_scalar (c : Class) (s : List ℕ) (xs : List Element) :
    isequal (.array c s xs) (number 3) = true ↔
      s = [1,1] ∧ xs = [(.finite 3,.finite 0)] := by
  simp only [number,scalar,(array_comparison ..).2.1]
  simp [realPart]
  rintro _ rfl
  simp

theorem class_exact (c : Class) (s : List ℕ) (xs : List Element) (ys : Args) :
    classOf (.array c s xs) = some c ∧ classOf (.cell s ys) = none ∧
    shape (.array c s xs) = s ∧ shape (.cell s ys) = s := ⟨rfl,rfl,rfl,rfl⟩

theorem optional_equality (a b : Value) :
    optEq (some a) (some b) = isequaln a b ∧ optEq none none = true ∧
    optEq (some a) none = false ∧ optEq none (some b) = false := ⟨rfl,rfl,rfl,rfl⟩

theorem ordinary_pairs (w : Workspace) (lib : Bool) (hash : Hash) (old : Cache)
    (c : Class) (s : List ℕ) (xs : List Element) (rest : Args) :
    saveState w lib hash old [] = .write (record lib hash (row []) []) ∧
    saveState w lib hash old (.array c s xs :: rest) =
      (if (rest.length + 1) % 2 != 0 then .odd
       else .write (record lib hash (row (.array c s xs :: rest)) (.array c s xs :: rest))) :=
  ⟨rfl,rfl⟩

/-- A fresh write constructs exactly the expected fields in both contexts. -/
theorem record_no_extras (lib : Bool) (hash : Hash) (key : Value) (args : Args) :
    ({} : Cache).extras = false ∧ (record lib hash key args).extras = false := by
  cases lib <;> exact ⟨rfl,rfl⟩

theorem record_self (lib : Bool) (hash : Hash) (key : Value) (args : Args) :
    let fresh := record lib hash key args
    equalRecord fresh fresh = true ∧ classesMatch fresh fresh = true := by
  let p := parameters args []
  have fields : fieldsMatch isequaln p p = true :=
    (field_guard ..).mpr fun a ha => ⟨a,ha,rfl,isequaln_self a.2⟩
  have opt (v : Option Value) : optEq v v = true := by
    cases v with
    | none => rfl
    | some x => exact isequaln_self x
  have hp : (record lib hash key args).params = some p := by cases lib <;> rfl
  constructor
  · rw [struct_guard _ _ p p hp hp,fields,(record_no_extras ..).2,opt,opt,opt]
    cases lib <;> rfl
  · exact (class_guard _ _ p p hp hp).mpr fun a ha => ⟨a,ha,rfl,rfl⟩

/-- Replaying the same separate drawing key and parameter pairs after a
successful nonlibrary write skips the write, even for nested NaN values. -/
theorem repeat_separate_save (w : Workspace) (hash : Hash) (xs args : Args)
    (valid : validate w xs = none) (even : args.length % 2 = 0) :
    saveState w false hash (record false hash (row xs) args) (row xs :: args) = .unchanged := by
  have ok : hit hash (record false hash (row xs) args) xs = true :=
    (saved_hit_iff ..).1.mpr rfl
  have guards := record_self false hash (row xs) args
  unfold row
  rw [separate_key,ite_eq_right (by simp [even]),separate_skip_iff]
  exact ⟨rfl,guards.1,by rw [sameState_exact,valid]; exact congrArg Except.ok ok,guards.2⟩

end Casper.Blocks.DelaySlr
