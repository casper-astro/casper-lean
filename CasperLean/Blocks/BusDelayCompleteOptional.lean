import CasperLean.Blocks.DelayEnableProofs
namespace Casper.Blocks
open Casper.HW

/-- Input-side history, newest service event first. Values may themselves be
missing: an admitted missing value is different from an unfilled register. -/
def admittedHistory {α : Type} (data : ℕ → α) (en : ℕ → Bool) : ℕ → List α
  | 0 => []
  | t+1 => if en t then data t :: admittedHistory data en t else admittedHistory data en t

/-- Independent event-indexed delay contract; startup uses the given typed
initial word until L events have been serviced. -/
def servicedOutput {α : Type} (L : ℕ) (initial : α) (data : ℕ → α)
    (en : ℕ → Bool) (t : ℕ) : α :=
  if L=0 then data t else (admittedHistory data en t)[L-1]?.getD initial

theorem servicedOutput_succ_time {α : Type} (L : ℕ) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (t : ℕ) :
    servicedOutput (L+1) initial data en (t+1) =
      if en t then servicedOutput L initial data en t else
        servicedOutput (L+1) initial data en t := by
  cases he : en t
  · simp [servicedOutput,admittedHistory,he]
  · cases L <;> simp [servicedOutput,admittedHistory,he]

theorem admittedHistory_congr {α : Type} (data data' : ℕ → α) (en en' : ℕ → Bool)
    (t : ℕ) (hd : ∀ s<t,data s=data' s) (he : ∀ s<t,en s=en' s) :
    admittedHistory data en t = admittedHistory data' en' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [admittedHistory,admittedHistory,he t (by omega),hd t (by omega),
      ih (by intro s hs; apply hd s; omega) (by intro s hs; apply he s; omega)]

theorem servicedOutput_congr {α : Type} (L : ℕ) (initial : α)
    (data data' : ℕ → α) (en en' : ℕ → Bool) (t : ℕ)
    (hd : ∀ s≤t,data s=data' s) (he : ∀ s<t,en s=en' s) :
    servicedOutput L initial data en t = servicedOutput L initial data' en' t := by
  unfold servicedOutput
  rw [hd t (by omega),admittedHistory_congr data data' en en' t
    (by intro s hs; apply hd s; omega) he]

theorem servicedOutput_some (L : ℕ) (ty : Ty) (bits : ℕ → ℕ)
    (en : ℕ → Bool) (t : ℕ) :
    servicedOutput L (some ⟨ty,0⟩) (fun s => some (⟨ty,bits s⟩ : TV)) en t =
      some ⟨ty,enabledPipeline L bits en t⟩ := by
  induction t generalizing L with
  | zero => cases L <;> rfl
  | succ t ih =>
    cases L with
    | zero => rfl
    | succ L =>
      rw [servicedOutput_succ_time,enabledPipeline_succ_time]
      cases he : en t <;> simp [he,ih]

theorem servicedOutput_preserves {α : Type} (P : α → Prop) (L : ℕ) (initial : α)
    (data : ℕ → α) (en : ℕ → Bool) (t : ℕ) (hi : P initial)
    (hd : ∀ s≤t,P (data s)) : P (servicedOutput L initial data en t) := by
  induction t generalizing L with
  | zero =>
    cases L
    · exact hd 0 (by omega)
    · exact hi
  | succ t ih =>
    cases L with
    | zero => exact hd (t+1) (by omega)
    | succ L =>
      rw [servicedOutput_succ_time]
      split_ifs <;> apply ih <;> intro s hs <;> apply hd s <;> omega

def optionalBootTy (input : Option TV) : Ty :=
  match input with | some v => v.ty | none => {w:=1}

private theorem delayEn_initial_boot (ins : Array (Array (Option TV))) :
    delayEnInitialTy ins = optionalBootTy (delayEnInput ins 0 0) := rfl

/-- All optional values and per-cycle types of the actual enabled Delay
hierarchy, not merely fixed-width present traces. The register fill history is
proved from actual executable states; no child correctness law is assumed. -/
theorem delayEnLSem_serviced (L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    ∀ t≤T, delayEnInput (delayEnLSem L ins T) 0 t =
      servicedOutput L (some ⟨optionalBootTy (delayEnInput ins 0 0),0⟩)
        (delayEnInput ins 0) (delayEnEnabled ins) t := by
  induction L with
  | zero => intro t _; rfl
  | succ L ih =>
    let child := #[(delayEnLSem L ins T).getD 0 #[],ins.getD 1 #[]]
    let initial : Option TV := some ⟨optionalBootTy (delayEnInput ins 0 0),0⟩
    have hd : ∀ t≤T, delayEnInput child 0 t =
        servicedOutput L initial (delayEnInput ins 0) (delayEnEnabled ins) t := by
      intro t ht
      simpa [child,delayEnInput,initial] using ih t ht
    have he : ∀ t, delayEnEnabled child t = delayEnEnabled ins t := by
      intro t
      rfl
    have hb : delayEnInitialTy child = optionalBootTy (delayEnInput ins 0 0) := by
      rw [delayEn_initial_boot,hd 0 (by omega)]
      cases L <;> simp [servicedOutput,admittedHistory,initial,optionalBootTy]
    have hs : ∀ t≤T, delayEnState child t =
        servicedOutput (L+1) initial (delayEnInput ins 0) (delayEnEnabled ins) t := by
      intro t ht
      induction t with
      | zero => simp [delayEnState,hb,servicedOutput,admittedHistory,initial]
      | succ t ih =>
        have ht0 : t≤T := by omega
        rw [delayEnState,he,hd t ht0,servicedOutput_succ_time]
        cases hen : delayEnEnabled ins t <;> simp [hen,ih ht0]
    intro t ht
    rw [delayEnLSem_succ,delayEnSem_eq]
    change delayEnInput (#[(List.range (T+1)).toArray.map (delayEnState child)]) 0 t = _
    simpa [delayEnInput,show t<T+1 by omega,initial] using hs t ht

end Casper.Blocks
