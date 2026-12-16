/- Exact stock order-two frame recovery after an arbitrary earlier history. -/
import CasperLean.Blocks.ReorderImpulseFrame

namespace Reorder
open Reorder.HW

variable {N : ℕ} [NeZero N] {α : Type}

private theorem late_run_shift (map : Equiv.Perm (Fin N)) (inp : ℕ → Inp α)
    (r k : ℕ) (s0 : O2 N α) :
    run (O2.step .stock map) s0 inp (r+k) =
      run (O2.step .stock map) (run (O2.step .stock map) s0 inp r)
        (fun u => inp (r+u)) k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
      rw [show r+(k+1)=r+k+1 by omega,run,run,ih]

private theorem late_run_free (map : Equiv.Perm (Fin N)) (inp : ℕ → Inp α)
    (k : ℕ) (s0 : O2 N α)
    (hs : ∀ u, u<k → (inp u).sync=false)
    (he : ∀ u, u<k → (inp u).en=true) :
    run (O2.step .stock map) s0 inp k =
      run (O2.step .patched map) s0 (HW.freeInp (fun u => (inp u).din)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [run,run,ih (fun u hu => hs u (by omega)) (fun u hu => he u (by omega))]
      have hsync := hs k (by omega)
      have hen := he k (by omega)
      simp [O2.step,addrSync,patchedFilter,HW.freeInp,hsync,hen]

private theorem late_crun_free (data : ℕ → α) (cur0 : Fin N → α) (k : ℕ) :
    crun (fun _ => false) {CS.init cur0 with seen:=true} (HW.freeInp data) k =
      {HW.freeCS data cur0 k with seen:=true} := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [crun,ih,HW.freeCS_step]
      simp [CS.step,CS.kind,CS.posA,HW.freeInp]

private theorem late_free_frame (data : ℕ → α) (cur0 : Fin N → α)
    (map : Equiv.Perm (Fin N)) (frame : ℕ) (j : Fin N) :
    (crun (fun _ => false) {CS.init cur0 with seen:=true} (HW.freeInp data)
      ((frame+1)*N+j.val)).expected map (HW.freeInp data ((frame+1)*N+j.val)) false =
      some (data (frame*N+(map j).val)) := by
  rw [late_crun_free]
  have h := HW.crun_free data cur0 ((frame+1)*N+j.val)
  have hm : ((frame+1)*N+j.val)%N=j.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt j.isLt]
  have hp : (HW.freeCS data cur0 ((frame+1)*N+j.val)).pos=j := Fin.ext (by rw [h.1,hm])
  have hk : N≤(frame+1)*N+j.val := by rw [Nat.add_mul]; omega
  change ({HW.freeCS data cur0 ((frame+1)*N+j.val) with seen:=true} : CS N α).expected _ _ _=_
  simp only [CS.expected, HW.freeInp, h.2.2.2, h.2.2.1, hp, hm,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk, Option.map_some]
  congr 2
  rw [Nat.add_mul]
  omega

/-- After a genuine stock reset, the order-two state consumes a complete new
frame before reading the prior frame's permuted sample. Earlier resets and RAM
contents are unrestricted; the conclusion is the actual hardware state. -/
theorem o2_late_frame {N : ℕ} [NeZero N] {α : Type}
    (hN : 2≤N) (map : Equiv.Perm (Fin N)) (hinv : map*map=1)
    (inp : ℕ → Inp α) (s0 : O2 N α) (marker T : ℕ)
    (hreset : (inp marker).sync=true)
    (hsync : ∀ u, marker<u → u≤T → (inp u).sync=false)
    (hen : ∀ u, marker<u → u≤T → (inp u).en=true)
    (cur0 : Fin N → α) (frame : ℕ) (j : Fin N)
    (ht : marker+1+((frame+1)*N+j.val)≤T) :
    let k := (frame+1)*N+j.val
    let s := run (O2.step .stock map) s0 inp (marker+1+k)
    s.out map (inp (marker+1+k)) =
      some ((inp (marker+1+frame*N+(map j).val)).din) := by
  let k := (frame+1)*N+j.val
  let S := run (O2.step .stock map) s0 inp (marker+1)
  let data : ℕ → α := fun u => (inp (marker+1+u)).din
  have hcnt : S.cnt=0 := by simp [S,run,O2.step,addrSync,cntNext,hreset]
  have hseen : S.seen=true := by simp [S,run,O2.step,addrSync,hreset]
  have hb : HbSpec (HW.freeInp data) (fun _ => false) := by
    intro t hs he; simp [HW.freeInp] at hs
  have hv := late_free_frame data cur0 map frame j
  have hc := order2_correct_from_reset hN map hinv (HW.freeInp data) (fun _ => false)
    hb S {CS.init cur0 with seen:=true} hcnt rfl rfl hseen k _ hv
  have hrun : run (O2.step .stock map) s0 inp (marker+1+k) =
      run (O2.step .patched map) S (HW.freeInp data) k := by
    rw [late_run_shift]
    apply late_run_free map (fun u => inp (marker+1+u)) k S
    · intro u hu; apply hsync <;> omega
    · intro u hu; apply hen <;> omega
  have he : (inp (marker+1+k)).en=true := by apply hen <;> omega
  have he' : (inp (marker+1+((frame+1)*N+j.val))).en=true := by simpa [k] using he
  dsimp only
  rw [hrun]
  simp only [O2.out,he',ite_true]
  simpa [O2.out,HW.freeInp,data,k,Nat.add_assoc] using hc

end Reorder

namespace Casper.Blocks
open Reorder Reorder.HW

/-- The cycle-accurate stock order-two hardware has forgotten arbitrary
pre-marker address and RAM histories after one complete enabled frame.
The output keeps its actual pre-delay, fanout and RAM latency. -/
theorem reorderO2_history_frame {N ni : ℕ} [NeZero N] {β : Type}
    (c : Reorder.HW.Cfg N ni β) (hN : 2≤N) (map : Equiv.Perm (Fin N))
    (hmap : c.map=map) (hinv : map*map=1) (hv : c.v=.stock)
    (marker T : ℕ) (hreset : c.sync marker=true)
    (hsync : ∀ u, marker<u → u≤T → c.sync u=false)
    (hen : ∀ u, marker<u → u≤T → c.en u=true)
    (frame : ℕ) (j : Fin N)
    (ht : marker+1+((frame+1)*N+j.val)≤T) :
    c.o2Valid (marker+1+((frame+1)*N+j.val)+c.o2D)=true ∧
    ∀ l, c.o2Dout l (marker+1+((frame+1)*N+j.val)+c.o2D)=
      c.din l (marker+1+frame*N+(map j).val) := by
  let k := (frame+1)*N+j.val
  have hreset' : (c.inp marker).sync=true := hreset
  have hs' : ∀ u, marker<u → u≤T → (c.inp u).sync=false := hsync
  have he' : ∀ u, marker<u → u≤T → (c.inp u).en=true := hen
  have hc := Reorder.o2_late_frame hN map hinv c.inp
    (O2.init (fun a _ => c.ram0 a)) marker T hreset' hs' he'
    (fun _ _ => c.z) frame j ht
  have hc' : (c.absO2 map (marker+1+k)).out map (c.inp (marker+1+k)) =
      some ((c.inp (marker+1+frame*N+(map j).val)).din) := by
    simpa [Cfg.absO2,hv,k] using hc
  have he : c.en (marker+1+k)=true := hen _ (by omega) (by dsimp [k]; exact ht)
  have hr := c.o2_refines map hmap (marker+1+k)
  constructor
  · simpa [k] using hr.1.trans he
  · intro l
    simp only [O2.out,show (c.inp (marker+1+k)).en=true from he,ite_true,
      Option.some.injEq] at hc'
    rw [hr.2 l]
    have hd := congrFun hc' l
    simpa [Cfg.din,k,Nat.add_assoc] using hd

end Casper.Blocks
