/- Concrete continuous frames after one source sync pulse. This discharges
the stock-legal/contract framing hypotheses without an ideal output oracle. -/
import CasperLean.Reorder.HW.Hazard
import CasperLean.Reorder.HW.Order1

namespace Casper.Blocks
open Reorder

/-- An arbitrary data stream, continuously enabled, with one sync pulse. -/
def reorderImpulseInput {α : Type} (t0 : ℕ) (data : ℕ → α) (t : ℕ) : Inp α :=
  {sync:=decide (t=t0),en:=true,din:=data t}

private theorem monitor_unseen {N : ℕ} [NeZero N] {α : Type}
    (t0 : ℕ) (data : ℕ → α) (t : ℕ) (ht : t ≤ t0) :
    (run (fun mo i => Mon.step mo i) (Mon.init : Mon N) (reorderImpulseInput t0 data) t).seen=false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((run (fun mo i => Mon.step mo i) (Mon.init : Mon N)
      (reorderImpulseInput t0 data) t).seen || (reorderImpulseInput t0 data t).sync)=false
    rw [ih (by omega)]
    simp [reorderImpulseInput,show t≠t0 by omega]

/-- A single sync is the first observed epoch marker, hence legal for any order. -/
theorem reorderImpulse_stockLegal {N : ℕ} [NeZero N] {α : Type}
    (r t0 : ℕ) (data : ℕ → α) : StockLegal N r (reorderImpulseInput t0 data) := by
  intro t hs
  have he : t=t0 := by simpa [reorderImpulseInput] using hs
  subst t
  left
  simp [patchedFilter,reorderImpulseInput,monitor_unseen t0 data t0 (Nat.le_refl _)]

theorem reorderImpulse_hbSpec {α : Type} (t0 : ℕ) (data : ℕ → α) :
    HbSpec (reorderImpulseInput t0 data) (fun _ => false) := by
  intro t _ he
  simp [reorderImpulseInput] at he

private theorem contract_unseen {N : ℕ} [NeZero N] {α : Type}
    (cur0 : Fin N → α) (t0 : ℕ) (data : ℕ → α) (t : ℕ) (ht : t ≤ t0) :
    (crun (fun _ => false) (CS.init cur0) (reorderImpulseInput t0 data) t).seen=false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [crun,CS.step,CS.kind,reorderImpulseInput,ih (by omega),show t≠t0 by omega]

private theorem contract_after_sync {N : ℕ} [NeZero N] {α : Type}
    (cur0 : Fin N → α) (t0 : ℕ) (data : ℕ → α) :
    let c := crun (fun _ => false) (CS.init cur0) (reorderImpulseInput t0 data) (t0+1)
    c={CS.init c.cur with seen:=true} := by
  have hs := contract_unseen cur0 t0 data t0 (Nat.le_refl _)
  let c := crun (fun _ => false) (CS.init cur0) (reorderImpulseInput t0 data) t0
  have hk : c.kind (reorderImpulseInput t0 data t0) false=.epochStart := by
    simp [CS.kind,reorderImpulseInput,show c.seen=false from hs]
  change c.step (reorderImpulseInput t0 data t0) false=
    {CS.init (c.step (reorderImpulseInput t0 data t0) false).cur with seen:=true}
  simp only [CS.step,hk,ite_true]
  simp [reorderImpulseInput,CS.init]

/-- After the real marker cycle, the contract is the ordinary free-running
frame stream starting at t0+1, with its seen-sync flag retained. -/
theorem reorderImpulse_contract_suffix {N : ℕ} [NeZero N] {α : Type}
    (cur0 : Fin N → α) (t0 : ℕ) (data : ℕ → α) (k : ℕ) :
    let initial := (crun (fun _ => false) (CS.init cur0) (reorderImpulseInput t0 data) (t0+1)).cur
    crun (fun _ => false) (CS.init cur0) (reorderImpulseInput t0 data) (t0+1+k)=
      {Reorder.HW.freeCS (fun s => data (t0+1+s)) initial k with seen:=true} := by
  dsimp only
  induction k with
  | zero => simpa [Reorder.HW.freeCS,crun] using contract_after_sync cur0 t0 data
  | succ k ih =>
    rw [show t0+1+(k+1)=(t0+1+k)+1 by omega,crun,ih]
    rw [Reorder.HW.freeCS_step]
    simp [CS.step,CS.kind,CS.posA,reorderImpulseInput,show t0+1+k≠t0 by omega]

/-- At every complete post-sync frame the contract selects an explicit sample
of the previous input frame. Initial memory contents have disappeared. -/
theorem reorderImpulse_expected {N : ℕ} [NeZero N] {α : Type}
    (map : Equiv.Perm (Fin N)) (cur0 : Fin N → α) (t0 : ℕ) (data : ℕ → α)
    (k : ℕ) (hk : N ≤ k) :
    (crun (fun _ => false) (CS.init cur0) (reorderImpulseInput t0 data) (t0+1+k)).expected
      map (reorderImpulseInput t0 data (t0+1+k)) false=
      some (data (t0+1+(k-k%N-N)+(map ⟨k%N,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩).val)) := by
  rw [reorderImpulse_contract_suffix]
  dsimp only
  let initial := (crun (fun _ => false) (CS.init cur0) (reorderImpulseInput t0 data) (t0+1)).cur
  have h := Reorder.HW.crun_free (fun s => data (t0+1+s)) initial k
  have hp : (Reorder.HW.freeCS (fun s => data (t0+1+s)) initial k).pos=
      ⟨k%N,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩ := Fin.ext h.1
  change ({Reorder.HW.freeCS (fun s => data (t0+1+s)) initial k with seen:=true} : CS N α).expected _ _ _=_
  simp only [CS.expected,reorderImpulseInput,h.2.2.2,h.2.2.1,hp,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,hk,Option.map_some]
  congr 2
  omega

/-- Frame-index form of the same exact contract permutation. -/
theorem reorderImpulse_expected_frame {N : ℕ} [NeZero N] {α : Type}
    (map : Equiv.Perm (Fin N)) (cur0 : Fin N → α) (t0 : ℕ) (data : ℕ → α)
    (frame : ℕ) (j : Fin N) :
    (crun (fun _ => false) (CS.init cur0) (reorderImpulseInput t0 data)
      (t0+1+((frame+1)*N+j.val))).expected
      map (reorderImpulseInput t0 data (t0+1+((frame+1)*N+j.val))) false=
      some (data (t0+1+frame*N+(map j).val)) := by
  have hk : N ≤ (frame+1)*N+j.val := by rw [Nat.add_mul]; omega
  rw [reorderImpulse_expected map cur0 t0 data _ hk]
  have hm : ((frame+1)*N+j.val)%N=j.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  have hp : (⟨((frame+1)*N+j.val)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩ : Fin N)=j :=
    Fin.ext hm
  rw [hp,hm]
  congr 2
  rw [Nat.add_mul]
  omega

/-- The cycle-accurate stock order-two hardware therefore emits the concrete
permuted preceding frame, at its actual pre-delay plus RAM/fanout latency. -/
theorem reorderImpulse_o2_frame {N ni : ℕ} [NeZero N] {β : Type}
    (c : Reorder.HW.Cfg N ni β) (hN : 2 ≤ N) (map : Equiv.Perm (Fin N))
    (hmap : c.map=map) (hinv : map*map=1) (hv : c.v=.stock)
    (t0 : ℕ) (data : ℕ → Fin ni → β) (hin : c.inp=reorderImpulseInput t0 data)
    (cur0 : Fin N → Fin ni → β) (frame : ℕ) (j : Fin N) :
    c.o2Valid (t0+1+((frame+1)*N+j.val)+c.o2D)=true ∧
      ∀ l, c.o2Dout l (t0+1+((frame+1)*N+j.val)+c.o2D)=
        data (t0+1+frame*N+(map j).val) l := by
  apply c.o2_C3_stock hN map hmap hinv hv 2 (dvd_refl 2)
    (by rw [hin]; exact reorderImpulse_stockLegal 2 t0 data) (fun _ => false)
    (by rw [hin]; exact reorderImpulse_hbSpec t0 data) cur0
  rw [hin]
  exact reorderImpulse_expected_frame map cur0 t0 data frame j

/-- The identity-map path has the same frame contract, using its distinct
source latency and without a reset-sensitive address counter. -/
theorem reorderImpulse_o1_frame {N ni : ℕ} [NeZero N] {β : Type}
    (c : Reorder.HW.Cfg N ni β) (t0 : ℕ) (data : ℕ → Fin ni → β)
    (hin : c.inp=reorderImpulseInput t0 data) (cur0 : Fin N → Fin ni → β)
    (frame : ℕ) (j : Fin N) :
    c.o1Valid (t0+1+((frame+1)*N+j.val)+c.o1D)=true ∧
      ∀ l, c.o1Dout l (t0+1+((frame+1)*N+j.val)+c.o1D)=
        data (t0+1+frame*N+j.val) l := by
  apply c.o1_C3 (fun _ => false) cur0
  rw [hin]
  simpa using reorderImpulse_expected_frame (1 : Equiv.Perm (Fin N)) cur0 t0 data frame j

end Casper.Blocks
