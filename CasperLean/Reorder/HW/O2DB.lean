/-
  Cycle-accurate order-2 (double_buffer = 0, `reorder_init.m` lines 275-297, 368-403) and
  double-buffered (double_buffer = 1 / software_controlled, lines 504-566 and the library
  block `casper_library_reorder/dbl_buffer`) drawings, and their refinement.
-/
import CasperLean.Reorder.HW.InPlaceC3
import CasperLean.Reorder.DB

namespace Reorder
namespace HW
namespace Cfg

variable {N ni : ℕ} {β : Type} [NeZero N] (c : Cfg N ni β)

/-! ### The `map_bits + 1`-bit Counter (order 2 and double buffer) -/

/-- `Slice1` (upper bit) of the `map_bits+order_bits`-bit Counter, `order_bits = 1`. -/
def sel : ℕ → Bool
  | 0 => false
  | t + 1 => if c.asy t then false
             else if c.en t && decide ((c.cnt t).val = N - 1) then !sel t else sel t

/-- The Counter value itself: `rst` = `address_sync`/`sync`, `en` = `en`, wraps at `2N`. -/
def ctr2 : ℕ → ℕ
  | 0 => 0
  | t + 1 => if c.asy t then 0 else if c.en t then (ctr2 t + 1) % (2 * N) else ctr2 t

/-- `Slice1` is the upper bit and `Slice2` (= `cnt`, the filter's `sync_address`) the low
  `map_bits` bits of that counter. -/
theorem ctr2_eq (t : ℕ) : c.ctr2 t = (if c.sel t then N else 0) + (c.cnt t).val := by
  induction t with
  | zero => simp [ctr2, sel, c.cnt_zero]
  | succ t ih =>
    have hs1 : c.sel (t + 1) = (if c.asy t then false else
        if c.en t && decide ((c.cnt t).val = N - 1) then !c.sel t else c.sel t) := rfl
    have hc1 : (c.cnt (t + 1)).val = (if c.asy t then 0 else if c.en t then
        (if (c.cnt t).val + 1 < N then (c.cnt t).val + 1 else 0) else (c.cnt t).val) := by
      rw [c.cnt_succ]; unfold cntNext
      cases c.asy t <;> cases c.en t <;> simp [incr_val]
    have hr : c.ctr2 (t + 1) = (if c.asy t then 0 else
        if c.en t then (c.ctr2 t + 1) % (2 * N) else c.ctr2 t) := rfl
    rw [hr, hs1, hc1, ih]
    have hlt := (c.cnt t).isLt
    by_cases ha : c.asy t
    · simp [ha]
    · by_cases he : c.en t
      · by_cases hl : (c.cnt t).val = N - 1
        · have h1 : ¬ (c.cnt t).val + 1 < N := by omega
          cases hsl : c.sel t
          · simp only [ha, he, hl, h1, hsl, Bool.false_eq_true, ↓reduceIte, decide_true,
              Bool.and_self, Bool.not_false, Nat.zero_add, Nat.add_zero]
            rw [show N - 1 + 1 = N by omega, Nat.mod_eq_of_lt (by omega)]; simp
          · simp only [ha, he, hl, h1, hsl, Bool.false_eq_true, ↓reduceIte, decide_true,
              Bool.and_self, Bool.not_true, Nat.zero_add]
            rw [show N + (N - 1) + 1 = 2 * N by omega, Nat.mod_self, if_neg (by omega)]
        · have h1 : (c.cnt t).val + 1 < N := by omega
          simp only [ha, he, hl, h1, Bool.false_eq_true, ↓reduceIte, decide_false,
            Bool.and_false]
          rw [Nat.mod_eq_of_lt (by split_ifs <;> omega)]; omega
      · simp [ha, he]

/-! ### Order 2 (double_buffer = 0) -/

/-- `Mux` (latency 1): sel = `delay_sel` (ml), d0 = `delay_d0` (ml), d1 = `delay_map1`
  (latency 0) of ROM `map1` (latency ml) of `Slice2`. -/
def o2Mux : ℕ → Fin N :=
  dly 1 0 (fun s => if dly c.ml false c.sel s then dly c.ml 0 (fun u => c.map (c.cnt u)) s
                    else dly c.ml 0 c.cnt s)
/-- `P = pre_delay + rep_latency`, `pre_delay = ml + mux_latency`. -/
def o2P : ℕ := c.ml + 1 + c.rep
def o2Addr : ℕ → Fin N := dly c.rep 0 c.o2Mux
def o2We : ℕ → Bool := dly c.rep false (dly (c.ml + 1) false c.en)
def o2Din (l : Fin ni) : ℕ → β := dly c.o2P c.z (c.din l)
def o2Dout (l : Fin ni) : ℕ → β := c.bufRam c.o2We c.o2Addr (c.o2Din l)
def o2Valid : ℕ → Bool := dly (c.bl + c.fl) false (dly c.o2P false c.en)
def o2D : ℕ := c.o2P + (c.bl + c.fl)

def absO2 (map : Equiv.Perm (Fin N)) : ℕ → O2 N (Fin ni → β) :=
  run (O2.step c.v map) (O2.init (fun a _ => c.ram0 a)) c.inp

theorem ctl_absO2 (map : Equiv.Perm (Fin N)) (t : ℕ) :
    c.cnt t = (c.absO2 map t).cnt ∧ c.seen t = (c.absO2 map t).seen ∧
      c.sel t = (c.absO2 map t).sel := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    have e1 : c.asy t = addrSync c.v (c.absO2 map t).seen (c.absO2 map t).cnt (c.inp t) := by
      unfold asy; rw [ih.1, ih.2.1]
    refine ⟨?_, ?_, ?_⟩
    · rw [c.cnt_succ, e1, ih.1]; rfl
    · rw [c.seen_succ, ih.2.1]; rfl
    · rw [sel, e1, ih.1, ih.2.2]; rfl

theorem o2Addr_eq (map : Equiv.Perm (Fin N)) (hmap : c.map = map) (t : ℕ) :
    c.o2Addr (t + c.o2P) = (c.absO2 map t).addr map (c.absO2 map t).cnt := by
  unfold o2Addr o2P o2Mux
  rw [show t + (c.ml + 1 + c.rep) = (t + c.ml + 1) + c.rep by omega, dly_add, dly_add,
    show t + c.ml = t + c.ml from rfl, dly_add, dly_add, dly_add]
  obtain ⟨h1, -, h3⟩ := c.ctl_absO2 map t
  rw [h1, h3, hmap]; rfl

theorem o2ram_succ (map : Equiv.Perm (Fin N)) (t : ℕ) :
    (c.absO2 map (t + 1)).ram =
      if c.en t then Function.update (c.absO2 map t).ram
        ((c.absO2 map t).addr map (c.absO2 map t).cnt) (c.inp t).din
      else (c.absO2 map t).ram := rfl

theorem o2We_eq : c.o2We = dly c.o2P false c.en := by
  unfold o2We o2P; rw [dly_dly]; congr 1; omega

theorem o2Mem_eq (map : Equiv.Perm (Fin N)) (hmap : c.map = map) (l : Fin ni) (t : ℕ) :
    mem c.ram0 c.o2We c.o2Addr (c.o2Din l) (t + c.o2P) =
      fun a => (c.absO2 map t).ram a l := by
  induction t with
  | zero =>
    rw [Nat.zero_add, mem_of_noWrite _ _ _ _ c.o2P
      (fun s hs => by rw [c.o2We_eq]; exact dly_of_lt _ _ hs) c.o2P le_rfl]
    rfl
  | succ t ih =>
    rw [show t + 1 + c.o2P = (t + c.o2P) + 1 by omega, mem_succ, ih,
      c.o2We_eq, dly_add, c.o2Addr_eq map hmap]
    unfold o2Din
    rw [dly_add, c.o2ram_succ map]
    split_ifs
    · funext a
      by_cases ha : a = (c.absO2 map t).addr map (c.absO2 map t).cnt
      · subst ha; simp [Cfg.din]
      · simp [Function.update_of_ne ha]
    · rfl

/-- **Cycle-accurate refinement (order 2).** -/
theorem o2_refines (map : Equiv.Perm (Fin N)) (hmap : c.map = map) (t : ℕ) :
    c.o2Valid (t + c.o2D) = c.en t ∧
      ∀ l, c.o2Dout l (t + c.o2D) =
        (c.absO2 map t).ram ((c.absO2 map t).addr map (c.absO2 map t).cnt) l := by
  constructor
  · unfold o2Valid o2D; rw [dly_dly, show t + (c.o2P + (c.bl + c.fl)) = t + (c.bl + c.fl + c.o2P)
      by omega, dly_add]
  · intro l
    unfold o2Dout
    rw [c.bufRam_eq _ _ _ (t + c.o2D) (by unfold o2D; omega)]
    unfold spram o2D
    rw [show t + (c.o2P + (c.bl + c.fl)) = (t + c.o2P) + (c.bl + c.fl) by omega, dly_add,
      c.o2Mem_eq map hmap l t, c.o2Addr_eq map hmap]

/-- **C3 (patched, order 2, cycle-accurate).** No latency restriction. -/
theorem o2_C3_patched (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map)
    (hinv : map * map = 1) (hv : c.v = .patched)
    (hb : ℕ → Bool) (hspec : HbSpec c.inp hb) (cur0 : Fin N → Fin ni → β) :
    ∀ t w, (crun hb (CS.init cur0) c.inp t).expected map (c.inp t) (hb t) = some w →
      c.o2Valid (t + c.o2D) = true ∧ ∀ l, c.o2Dout l (t + c.o2D) = w l := by
  intro t w hw
  have h := patched_order2_C3 hN map hinv c.inp hb hspec (fun a _ => c.ram0 a) cur0 t w hw
  rw [← hv] at h
  have hr := c.o2_refines map hmap t
  change (c.absO2 map t).out map (c.inp t) = some w at h
  unfold O2.out at h
  split_ifs at h with he
  cases h
  exact ⟨by rw [hr.1]; exact he, hr.2⟩

theorem o2_C3_stock (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map)
    (hinv : map * map = 1) (hv : c.v = .stock) (r : ℕ) (h2r : 2 ∣ r)
    (hL : StockLegal N r c.inp)
    (hb : ℕ → Bool) (hspec : HbSpec c.inp hb) (cur0 : Fin N → Fin ni → β) :
    ∀ t w, (crun hb (CS.init cur0) c.inp t).expected map (c.inp t) (hb t) = some w →
      c.o2Valid (t + c.o2D) = true ∧ ∀ l, c.o2Dout l (t + c.o2D) = w l := by
  intro t w hw
  have h := stock_order2_C3_on_legal hN map hinv r h2r c.inp hL hb hspec (fun a _ => c.ram0 a) cur0
    t w hw
  rw [← hv] at h
  have hr := c.o2_refines map hmap t
  change (c.absO2 map t).out map (c.inp t) = some w at h
  unfold O2.out at h
  split_ifs at h with he
  cases h
  exact ⟨by rw [hr.1]; exact he, hr.2⟩

/-! ### Double buffer (double_buffer = 1; software_controlled = on forces it)

  `mrd s a` is the map memory word for address `a` as returned by the read issued in cycle
  `s`: the ROM `map1` (`mrd s = map`), or the `shared_bram` sliced to `map_bits`
  (`mrd s a = word s a mod N`, any CPU-written stream). -/

def dbP : ℕ := c.ml + c.rep
/-- `rw_mode` = `delay_sel` (ml + rep). -/
def dbRw : ℕ → Bool := dly (c.ml + c.rep) false c.sel
/-- `wr_addr` = `delay_d0` (ml + rep). -/
def dbWr : ℕ → Fin N := dly (c.ml + c.rep) 0 c.cnt
/-- `rd_addr` = `addr_replicate` (rep) ∘ map memory read (latency ml) of `Slice2`. -/
def dbRd (mrd : ℕ → Fin N → Fin N) : ℕ → Fin N := dly c.rep 0 (dly c.ml 0 (fun s => mrd s (c.cnt s)))
/-- `we` = `we_replicate` (rep) ∘ `delay_we2` (pre_delay = ml). -/
def dbWe : ℕ → Bool := dly c.rep false (dly c.ml false c.en)
def dbDin (l : Fin ni) : ℕ → β := dly c.dbP c.z (c.din l)
def csp : ℕ := c.bl + c.fl

section dbl_buffer
variable (mrd : ℕ → Fin N → Fin N)
/-- `Mux1` -> bram1 we, `Mux3` -> bram0 we, `Mux2` -> bram1 addr, `Mux4` -> bram0 addr
  (all latency 1; d0 when rw_mode = 0). -/
def m1 : ℕ → Bool := dly 1 false (fun s => if c.dbRw s then c.dbWe s else false)
def m3 : ℕ → Bool := dly 1 false (fun s => if c.dbRw s then false else c.dbWe s)
def m2 : ℕ → Fin N := dly 1 0 (fun s => if c.dbRw s then c.dbWr s else c.dbRd mrd s)
def m4 : ℕ → Fin N := dly 1 0 (fun s => if c.dbRw s then c.dbRd mrd s else c.dbWr s)
/-- `Delay`, `Delay1` (1) on din; `bram0`, `bram1`: Single Port RAM, Read Before Write,
  latency `csp_latency = bram_latency + fanout_latency`, init 0. -/
def bram1 (l : Fin ni) : ℕ → β :=
  spram c.csp c.z c.ram0 c.m1 (c.m2 mrd) (dly 1 c.z (c.dbDin l))
def bram0 (l : Fin ni) : ℕ → β :=
  spram c.csp c.z c.ram0 c.m3 (c.m4 mrd) (dly 1 c.z (c.dbDin l))
/-- `Mux5` (latency 1): sel = `Delay2` (csp+1) of rw_mode; d0 = bram1, d1 = bram0. -/
def dbDout (l : Fin ni) : ℕ → β :=
  dly 1 c.z (fun s => if dly (c.csp + 1) false c.dbRw s then c.bram0 mrd l s else c.bram1 mrd l s)
end dbl_buffer

/-- `valid` = `delay_valid` (bl + 2 + fl) ∘ `delay_we1` (P). -/
def dbValid : ℕ → Bool := dly (c.bl + 2 + c.fl) false (dly c.dbP false c.en)
def dbD : ℕ := c.dbP + c.csp + 2

def absDB : ℕ → DBm N (Fin ni → β) := run (DBm.step c.v) (DBm.init (fun a _ => c.ram0 a)) c.inp

theorem ctl_absDB (t : ℕ) :
    c.cnt t = (c.absDB t).cnt ∧ c.seen t = (c.absDB t).seen ∧ c.sel t = (c.absDB t).sel := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    have e1 : c.asy t = addrSync c.v (c.absDB t).seen (c.absDB t).cnt (c.inp t) := by
      unfold asy; rw [ih.1, ih.2.1]
    refine ⟨?_, ?_, ?_⟩
    · rw [c.cnt_succ, e1, ih.1]; rfl
    · rw [c.seen_succ, ih.2.1]; rfl
    · rw [sel, e1, ih.1, ih.2.2]; rfl

section
variable (mrd : ℕ → Fin N → Fin N)

theorem db_at (t : ℕ) :
    c.m1 (t + c.dbP + 1) = (c.sel t && c.en t) ∧
    c.m3 (t + c.dbP + 1) = (!c.sel t && c.en t) ∧
    c.m2 mrd (t + c.dbP + 1) = (if c.sel t then c.cnt t else mrd t (c.cnt t)) ∧
    c.m4 mrd (t + c.dbP + 1) = (if c.sel t then mrd t (c.cnt t) else c.cnt t) := by
  have hrw : c.dbRw (t + c.dbP) = c.sel t := by unfold dbRw dbP; rw [dly_add]
  have hwe : c.dbWe (t + c.dbP) = c.en t := by
    unfold dbWe dbP; rw [show t + (c.ml + c.rep) = (t + c.ml) + c.rep by omega, dly_add, dly_add]
  have hwr : c.dbWr (t + c.dbP) = c.cnt t := by unfold dbWr dbP; rw [dly_add]
  have hrd : c.dbRd mrd (t + c.dbP) = mrd t (c.cnt t) := by
    unfold dbRd dbP; rw [show t + (c.ml + c.rep) = (t + c.ml) + c.rep by omega, dly_add, dly_add]
  unfold m1 m3 m2 m4
  simp only [dly_add, hrw, hwe, hwr, hrd]
  cases c.sel t <;> simp

theorem dbWe_eq : c.dbWe = dly c.dbP false c.en := by
  unfold dbWe dbP; rw [dly_dly]; congr 1; omega

theorem b1_succ (t : ℕ) :
    (c.absDB (t + 1)).b1 = if c.en t && c.sel t then
      Function.update (c.absDB t).b1 (c.cnt t) (c.inp t).din else (c.absDB t).b1 := by
  obtain ⟨hc, -, hs⟩ := c.ctl_absDB t
  rw [hc, hs]; rfl

theorem b0_succ (t : ℕ) :
    (c.absDB (t + 1)).b0 = if c.en t && !c.sel t then
      Function.update (c.absDB t).b0 (c.cnt t) (c.inp t).din else (c.absDB t).b0 := by
  obtain ⟨hc, -, hs⟩ := c.ctl_absDB t
  rw [hc, hs]; rfl

theorem dbMem_eq (l : Fin ni) (t : ℕ) :
    mem c.ram0 c.m1 (c.m2 mrd) (dly 1 c.z (c.dbDin l)) (t + c.dbP + 1) =
      (fun a => (c.absDB t).b1 a l) ∧
    mem c.ram0 c.m3 (c.m4 mrd) (dly 1 c.z (c.dbDin l)) (t + c.dbP + 1) =
      (fun a => (c.absDB t).b0 a l) := by
  have hdin : ∀ t, dly 1 c.z (c.dbDin l) (t + c.dbP + 1) = (c.inp t).din l := by
    intro t; unfold dbDin; rw [dly_add, dly_add]; rfl
  have hwe0 : ∀ s, s < c.dbP → c.dbWe s = false := by
    intro s hs; rw [c.dbWe_eq, dly_of_lt _ _ hs]
  induction t with
  | zero =>
    have hw1 : ∀ s < c.dbP + 1, c.m1 s = false := by
      intro s hs; unfold m1
      by_cases h0 : 1 ≤ s
      · rw [dly_of_le _ _ h0]; simp only [hwe0 (s - 1) (by omega), ite_self]
      · rw [dly_of_lt _ _ (by omega)]
    have hw3 : ∀ s < c.dbP + 1, c.m3 s = false := by
      intro s hs; unfold m3
      by_cases h0 : 1 ≤ s
      · rw [dly_of_le _ _ h0]; simp only [hwe0 (s - 1) (by omega), ite_self]
      · rw [dly_of_lt _ _ (by omega)]
    rw [Nat.zero_add]
    exact ⟨mem_of_noWrite _ _ _ _ _ hw1 _ le_rfl, mem_of_noWrite _ _ _ _ _ hw3 _ le_rfl⟩
  | succ t ih =>
    obtain ⟨h1, h3, h2, h4⟩ := c.db_at mrd t
    rw [show t + 1 + c.dbP + 1 = (t + c.dbP + 1) + 1 by omega]
    constructor
    · rw [mem_succ, ih.1, h1, h2, hdin, c.b1_succ]
      cases hsl : c.sel t <;> cases he : c.en t <;>
        simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Bool.and_self]
      funext a
      by_cases ha : a = c.cnt t
      · subst ha; simp
      · simp [Function.update_of_ne ha]
    · rw [mem_succ, ih.2, h3, h4, hdin, c.b0_succ]
      cases hsl : c.sel t <;> cases he : c.en t <;>
        simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_self]
      funext a
      by_cases ha : a = c.cnt t
      · subst ha; simp
      · simp [Function.update_of_ne ha]

/-- **Cycle-accurate refinement (double buffer).** -/
theorem db_refines (t : ℕ) :
    c.dbValid (t + c.dbD) = c.en t ∧
      ∀ l, c.dbDout mrd l (t + c.dbD) = (c.absDB t).rbank (mrd t (c.absDB t).cnt) l := by
  constructor
  · unfold dbValid dbD csp
    rw [dly_dly, show t + (c.dbP + (c.bl + c.fl) + 2) = t + (c.bl + 2 + c.fl + c.dbP) by omega,
      dly_add]
  · intro l
    obtain ⟨h1, h3, h2, h4⟩ := c.db_at mrd t
    obtain ⟨hc, -, hs⟩ := c.ctl_absDB t
    have hm := c.dbMem_eq mrd l t
    unfold dbDout dbD
    rw [show t + (c.dbP + c.csp + 2) = (t + c.dbP + 1 + c.csp) + 1 by omega, dly_add,
      show t + c.dbP + 1 + c.csp = (t + c.dbP) + (c.csp + 1) by omega, dly_add]
    unfold bram0 bram1 spram
    rw [show t + c.dbP + (c.csp + 1) = (t + c.dbP + 1) + c.csp by omega, dly_add, dly_add,
      hm.1, hm.2, h2, h4]
    have hrw : c.dbRw (t + c.dbP) = c.sel t := by unfold dbRw dbP; rw [dly_add]
    rw [hrw, hs, hc]
    unfold DBm.rbank
    cases (c.absDB t).sel <;> rfl

/-- **Double buffer, any map stream (software_controlled).** Whenever the contract assigns
  source frame `P` to input cycle `t`, `valid` is high `D = ml+rep+bl+fl+2` cycles later and
  `dout<l>` is lane `l` of `P (mrd t pos)`: the map entry for this position, as read in this
  cycle.  Frames never depend on the map at write time. -/
theorem db_hw_correct (hN : 2 ≤ N) (hv : c.v = .patched) (hb : ℕ → Bool)
    (hspec : HbSpec c.inp hb) (cur0 : Fin N → Fin ni → β) (t : ℕ) (P : Fin N → Fin ni → β)
    (hP : (crun hb (CS.init cur0) c.inp t).srcFrame (c.inp t) (hb t) = some P) :
    c.dbValid (t + c.dbD) = true ∧
      ∀ l, c.dbDout mrd l (t + c.dbD) = P (mrd t (crun hb (CS.init cur0) c.inp t).pos) l := by
  have h := db_correct hN mrd c.inp hb hspec (fun a _ => c.ram0 a) cur0 t P hP
  rw [← hv] at h
  change (c.absDB t).out (mrd t) (c.inp t) = _ at h
  have hr := c.db_refines mrd t
  unfold DBm.out at h
  split_ifs at h with he
  have h' := Option.some.inj h
  exact ⟨by rw [hr.1]; exact he, fun l => by rw [hr.2, h']⟩

end

/-- **C3 (patched, double buffer, ROM map).** Any map (a permutation here because the contract
  is stated for permutations), any latency. -/
theorem db_C3_patched (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map)
    (hv : c.v = .patched) (hb : ℕ → Bool) (hspec : HbSpec c.inp hb)
    (cur0 : Fin N → Fin ni → β) :
    ∀ t w, (crun hb (CS.init cur0) c.inp t).expected map (c.inp t) (hb t) = some w →
      c.dbValid (t + c.dbD) = true ∧ ∀ l, c.dbDout (fun _ => c.map) l (t + c.dbD) = w l := by
  intro t w hw
  rw [CS.expected_eq] at hw
  cases hP : (crun hb (CS.init cur0) c.inp t).srcFrame (c.inp t) (hb t) with
  | none => simp [hP] at hw
  | some P =>
    simp only [hP, Option.map_some, Option.some.injEq] at hw
    have := c.db_hw_correct (fun _ => c.map) hN hv hb hspec cur0 t P hP
    exact ⟨this.1, fun l => by rw [this.2, hmap, ← hw]⟩

theorem db_C3_stock (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map)
    (hv : c.v = .stock) (r : ℕ) (h2r : 2 ∣ r) (hL : StockLegal N r c.inp)
    (hb : ℕ → Bool) (hspec : HbSpec c.inp hb) (cur0 : Fin N → Fin ni → β) :
    ∀ t w, (crun hb (CS.init cur0) c.inp t).expected map (c.inp t) (hb t) = some w →
      c.dbValid (t + c.dbD) = true ∧ ∀ l, c.dbDout (fun _ => c.map) l (t + c.dbD) = w l := by
  intro t w hw
  have h := stock_db_C3_on_legal hN map r h2r c.inp hL hb hspec (fun a _ => c.ram0 a) cur0 t w hw
  rw [← hv] at h
  change (c.absDB t).out map (c.inp t) = some w at h
  have hr := c.db_refines (fun _ => c.map) t
  unfold DBm.out at h
  split_ifs at h with he
  have h' := Option.some.inj h
  exact ⟨by rw [hr.1]; exact he, fun l => by rw [hr.2 l, hmap, h']⟩

/-! ### Software-controlled map: exactly which outputs are defined -/

/-- `sw_bram_slice`: low `map_bits` bits of the 32-bit `shared_bram` word. -/
def swSlice (w : ℕ) : Fin N := ⟨w % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩

/-- **Software-controlled map.** For any CPU write stream (the `shared_bram` word seen by
  the read in cycle `s` at address `a` is `word s a`), output `t` is the source frame read at
  the low bits of the entry for its own position *at its own read cycle*.  So a frame is
  `P ∘ m` exactly when every position `j` was read while entry `j` held `m j`; in particular
  frames read entirely under one map are correct, and only frames whose read window sees a
  change of the entry being read deviate (each sample then follows the entry it read). -/
theorem sw_correct (hN : 2 ≤ N) (hv : c.v = .patched) (word : ℕ → Fin N → ℕ)
    (hb : ℕ → Bool) (hspec : HbSpec c.inp hb) (cur0 : Fin N → Fin ni → β) (t : ℕ)
    (P : Fin N → Fin ni → β)
    (hP : (crun hb (CS.init cur0) c.inp t).srcFrame (c.inp t) (hb t) = some P) :
    c.dbValid (t + c.dbD) = true ∧
      ∀ l, c.dbDout (fun s a => swSlice (word s a)) l (t + c.dbD) =
        P (swSlice (word t (crun hb (CS.init cur0) c.inp t).pos)) l :=
  c.db_hw_correct _ hN hv hb hspec cur0 t P hP

/-- Stable map corollary: if the entry for the position of cycle `t` holds `m` (as an
  address) when read, the output is the C3 value for map `m`. -/
theorem sw_stable (hN : 2 ≤ N) (hv : c.v = .patched) (word : ℕ → Fin N → ℕ)
    (m : Equiv.Perm (Fin N)) (hb : ℕ → Bool) (hspec : HbSpec c.inp hb)
    (cur0 : Fin N → Fin ni → β) (t : ℕ)
    (hstab : swSlice (word t (crun hb (CS.init cur0) c.inp t).pos) =
      m (crun hb (CS.init cur0) c.inp t).pos) (w : Fin ni → β)
    (hw : (crun hb (CS.init cur0) c.inp t).expected m (c.inp t) (hb t) = some w) :
    c.dbValid (t + c.dbD) = true ∧
      ∀ l, c.dbDout (fun s a => swSlice (word s a)) l (t + c.dbD) = w l := by
  rw [CS.expected_eq] at hw
  cases hP : (crun hb (CS.init cur0) c.inp t).srcFrame (c.inp t) (hb t) with
  | none => simp [hP] at hw
  | some P =>
    simp only [hP, Option.map_some, Option.some.injEq] at hw
    have := c.sw_correct hN hv word hb hspec cur0 t P hP
    exact ⟨this.1, fun l => by rw [this.2, hstab, ← hw]⟩

/-- T1 for `valid` on these drawings. -/
theorem o2Valid_variant (v' : Variant) : ({ c with v := v' } : Cfg N ni β).o2Valid = c.o2Valid :=
  rfl
theorem dbValid_variant (v' : Variant) : ({ c with v := v' } : Cfg N ni β).dbValid = c.dbValid :=
  rfl

end Cfg
end HW
end Reorder
