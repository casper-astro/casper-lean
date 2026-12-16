import CasperLean.Reorder.Correct

/-!
# Theorem 4: stock and patched are output-identical on stock-legal inputs

Stock-legal (Memo #25 / C2.1, C2.2, read at the cycle level): every sync is
* an epoch start (the first sync, or a misaligned one; Theorem 1 identifies these with
  `address_sync`), or
* aligned and on a multiple of `r·N` enabled samples since the epoch start, where `r` is the
  reorder order (`map ^ r = 1`):
  - on the enabled last sample of a frame (counter `N-1`) that completes the `m+1`-th frame
    of the epoch, with `r ∣ m+1`; or
  - on an idle cycle just before the first sample of a frame (counter 0) after `m` complete
    frames, with `r ∣ m`.
An idle-cycle sync at counter `N-1` after the first sync (C1.2c, or the first cycle of a
held run, C1.2b) is NOT stock-legal: stock reads it as a one-sample-early move, the patch as
aligned (C2.6).  These are the intended behaviour changes.
-/

namespace Reorder

variable {N : ℕ} {α : Type}

/-- Legality monitor: the patched counter, `sync_seen`, and the number `m` of complete frames
  since the last epoch start. -/
structure Mon (N : ℕ) where
  pos  : Fin N
  seen : Bool
  m    : ℕ

def Mon.step [NeZero N] (mo : Mon N) (i : Inp α) : Mon N :=
  let rst := patchedFilter mo.seen mo.pos i
  { pos := cntNext rst i.en mo.pos
    seen := mo.seen || i.sync
    m := if rst then 0 else if i.en && decide (mo.pos.val = N - 1) then mo.m + 1 else mo.m }

def Mon.init [NeZero N] : Mon N := { pos := 0, seen := false, m := 0 }

def StockLegalAt (r : ℕ) (mo : Mon N) (i : Inp α) : Prop :=
  i.sync = true →
    patchedFilter mo.seen mo.pos i = true ∨
    (i.en = true ∧ mo.pos.val = N - 1 ∧ r ∣ mo.m + 1) ∨
    (i.en = false ∧ mo.pos.val = 0 ∧ r ∣ mo.m)

/-- The input stream is stock-legal for reorder order `r`. -/
def StockLegal (N : ℕ) [NeZero N] (r : ℕ) (inp : ℕ → Inp α) : Prop :=
  ∀ t, StockLegalAt r (run (fun mo i => Mon.step mo i) (Mon.init : Mon N) inp t) (inp t)

section
variable [NeZero N]

/-! ## Key lemma: an aligned stock reset at a multiple of `r·N` is a no-op on the
  address state -/

theorem perm_pow_eq_one_of_dvd (map : Equiv.Perm (Fin N)) {r m : ℕ} (hr : map ^ r = 1)
    (hd : r ∣ m) : map ^ m = 1 := by
  obtain ⟨k, rfl⟩ := hd; rw [pow_mul, hr, one_pow]

/-- Patched in-place address state after `m` complete frames of the current epoch:
  positions not yet processed use `map^m`, processed ones have `current_map = map^(m+1)`. -/
def PInv (map : Equiv.Perm (Fin N)) (hp : IP N α) (mo : Mon N) : Prop :=
  hp.cnt = mo.pos ∧ hp.seen = mo.seen ∧ (hp.src = false → mo.m = 0) ∧
  (∀ j : Fin N, mo.pos.val ≤ j.val → hp.addr j = (map ^ mo.m) j) ∧
  (∀ j : Fin N, j.val < mo.pos.val → hp.cm j = (map ^ (mo.m + 1)) j)

/-- Stock and patched address/data states agree where it matters. -/
def SPRel (hs hp : IP N α) : Prop :=
  hs.cnt = hp.cnt ∧ hs.ram = hp.ram ∧
  (∀ j : Fin N, j.val < hp.cnt.val → hs.cm j = hp.cm j) ∧
  (∀ j : Fin N, hp.cnt.val ≤ j.val → hs.addr j = hp.addr j)

/-- **Key lemma (in-place).**  If the patched address table after this cycle is `map^m'` with
  `r ∣ m'` and the counter is at 0, a stock reset leaves every address unchanged: stock's
  `map_src = 0` reads `j`, patched reads `current_map j = map^m' j = j`. -/
theorem stock_reset_noop (map : Equiv.Perm (Fin N)) {r m' : ℕ} (hr : map ^ r = 1)
    (hd : r ∣ m') (hp : IP N α) (haddr : ∀ j : Fin N, hp.addr j = (map ^ m') j)
    (hs : IP N α) (hsrc : hs.src = false) : ∀ j, hs.addr j = hp.addr j := by
  intro j
  rw [haddr, perm_pow_eq_one_of_dvd map hr hd]
  simp [IP.addr, hsrc]

theorem equiv_step (map : Equiv.Perm (Fin N)) (r : ℕ) (hr : map ^ r = 1)
    (hs hp : IP N α) (mo : Mon N) (i : Inp α)
    (hP : PInv map hp mo) (hR : SPRel hs hp) (hL : StockLegalAt r mo i) :
    hs.out i = hp.out i ∧
    PInv map (hp.step .patched map i) (mo.step i) ∧
    SPRel (hs.step .stock map i) (hp.step .patched map i) := by
  obtain ⟨cnt, src, cm, ram, seen⟩ := hp
  obtain ⟨pos, mseen, m⟩ := mo
  obtain ⟨scnt, ssrc, scm, sram, sseen⟩ := hs
  obtain ⟨hpc, hps, hpsrc, hpaddr, hpcm⟩ := hP
  obtain ⟨hrc, hrram, hrcm, hraddr⟩ := hR
  simp only at hpc hps hpsrc hpaddr hpcm hrc hrram hrcm hraddr hL
  subst cnt seen scnt sram
  have haddr0 : (if ssrc then scm pos else pos) = (if src then cm pos else pos) := by
    simpa [IP.addr] using hraddr pos le_rfl
  refine ⟨?_, ?_⟩
  · simp [IP.out, IP.addr, haddr0, IP.addr]
  -- abbreviations for the address used and the patched address facts
  have hpa : ∀ j : Fin N, pos.val ≤ j.val → (if src then cm j else j) = (map ^ m) j :=
    fun j hj => by simpa [IP.addr] using hpaddr j hj
  have hsa : ∀ j : Fin N, pos.val ≤ j.val →
      (if ssrc then scm j else j) = (if src then cm j else j) :=
    fun j hj => by simpa [IP.addr] using hraddr j hj
  by_cases hf : patchedFilter mseen pos i = true
  · -- both reset
    have hsy : i.sync = true := by unfold patchedFilter at hf; cases hs : i.sync <;> simp_all
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      simp [IP.step, Mon.step, addrSync, hf, hsy, cntNext, IP.addr, haddr0, IP.addr]
  · have hf' : patchedFilter mseen pos i = false := by simpa using hf
    by_cases hsy : i.sync = true
    · -- stock resets, patched does not: legal aligned sync at a multiple of r·N
      rcases hL hsy with h1 | ⟨hen, hlast, hd⟩ | ⟨hen, hz, hd⟩
      · exact absurd h1 hf
      · simp only at hlast hd
        -- enabled last sample completing frame m+1, r ∣ m+1
        have hz : incr pos = 0 := Fin.ext (by simpa using (incr_eq_zero_iff pos).2 hlast)
        have hall : ∀ j : Fin N,
            Function.update cm pos (map (if src then cm pos else pos)) j = (map ^ (m + 1)) j := by
          intro j
          by_cases hj : j = pos
          · subst hj; simp [IP.addr, hpa j le_rfl, pow_succ']
          · rw [Function.update_of_ne hj]
            have : j.val < pos.val := by
              have := j.isLt; have : j.val ≠ pos.val := fun e => hj (Fin.ext e); omega
            exact hpcm j this
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
        · simp [IP.step, Mon.step, addrSync, hf', cntNext, hen, hz]
        · simp [IP.step, Mon.step, hsy]
        · simp [IP.step, addrSync, hf', hen, hlast]
        · intro j _
          simp only [IP.step, Mon.step, addrSync, hf', hen, hlast, IP.addr]
          simp [hall j]
        · intro j hj; simp [IP.step, Mon.step, addrSync, hf', cntNext, hen, hz] at hj
        · simp [IP.step, addrSync, hf', hsy, cntNext, hen, hz]
        · simp [IP.step, addrSync, hf', hsy, hen, haddr0, IP.addr]
        · intro j hj; simp [IP.step, addrSync, hf', cntNext, hen, hz] at hj
        · intro j _
          simp only [IP.step, addrSync, hf', hsy, hen, hlast, IP.addr]
          simp [hall j, perm_pow_eq_one_of_dvd map hr hd]
      · simp only at hz hd
        -- idle cycle before the first sample after m frames, r ∣ m
        have hz' : pos = 0 := Fin.ext hz
        subst hz'
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
        · simp [IP.step, Mon.step, addrSync, hf', cntNext, hen]
        · simp [IP.step, Mon.step, hsy]
        · intro h1
          have : src = false := by simpa [IP.step, addrSync, hf', hen] using h1
          simpa [Mon.step, hf', hen] using hpsrc this
        · intro j hj
          have := hpa j (by simp)
          simpa [IP.step, Mon.step, addrSync, hf', hen, IP.addr] using this
        · intro j hj; simp [IP.step, Mon.step, addrSync, hf', cntNext, hen] at hj
        · simp [IP.step, addrSync, hf', hsy, cntNext, hen]
        · simp [IP.step, addrSync, hf', hsy, hen]
        · intro j hj; simp [IP.step, addrSync, hf', cntNext, hen] at hj
        · intro j _
          have := hpa j (by simp)
          rw [perm_pow_eq_one_of_dvd map hr hd] at this
          simp only [IP.step, addrSync, hf', hsy, hen, IP.addr]
          simpa using this.symm
    · -- neither resets: identical transitions
      have hsy' : i.sync = false := by simpa using hsy
      cases hen : i.en
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
        · simp [IP.step, Mon.step, addrSync, hf', cntNext, hen]
        · simp [IP.step, Mon.step]
        · intro h1
          have : src = false := by simpa [IP.step, addrSync, hf', hen] using h1
          simpa [Mon.step, hf', hen] using hpsrc this
        · intro j hj
          have := hpa j (by simpa [Mon.step, hf', cntNext, hen] using hj)
          simpa [IP.step, Mon.step, addrSync, hf', hen, IP.addr] using this
        · intro j hj
          simpa [IP.step, Mon.step, hf', hen] using
            hpcm j (by simpa [Mon.step, hf', cntNext, hen] using hj)
        · simp [IP.step, addrSync, hf', hsy', cntNext, hen]
        · simp [IP.step, hen]
        · intro j hj
          simpa [IP.step, hen] using hrcm j (by simpa [IP.step, addrSync, hf', cntNext, hen] using hj)
        · intro j hj
          have := hsa j (by simpa [IP.step, addrSync, hf', cntNext, hen] using hj)
          simpa [IP.step, addrSync, hf', hsy', hen, IP.addr] using this
      · by_cases hlast : pos.val = N - 1
        · have hz : incr pos = 0 := Fin.ext (by simpa using (incr_eq_zero_iff pos).2 hlast)
          have hall : ∀ j : Fin N,
              Function.update cm pos (map (if src then cm pos else pos)) j =
                (map ^ (m + 1)) j := by
            intro j
            by_cases hj : j = pos
            · subst hj; simp [IP.addr, hpa j le_rfl, pow_succ']
            · rw [Function.update_of_ne hj]
              have : j.val < pos.val := by
                have := j.isLt; have : j.val ≠ pos.val := fun e => hj (Fin.ext e); omega
              exact hpcm j this
          have hsall : ∀ j : Fin N,
              Function.update scm pos (map (if ssrc then scm pos else pos)) j =
              Function.update cm pos (map (if src then cm pos else pos)) j := by
            intro j
            by_cases hj : j = pos
            · subst hj; simp [haddr0, IP.addr]
            · rw [Function.update_of_ne hj, Function.update_of_ne hj]
              have : j.val < pos.val := by
                have := j.isLt; have : j.val ≠ pos.val := fun e => hj (Fin.ext e); omega
              exact hrcm j this
          refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
          · simp [IP.step, Mon.step, addrSync, hf', cntNext, hen]
          · simp [IP.step, Mon.step]
          · simp [IP.step, addrSync, hf', hen, hlast]
          · intro j _
            simp only [IP.step, Mon.step, addrSync, hf', hen, hlast, IP.addr]
            simp [hall j]
          · intro j hj; simp [IP.step, Mon.step, addrSync, hf', cntNext, hen, hz] at hj
          · simp [IP.step, addrSync, hf', hsy', cntNext, hen]
          · simp [IP.step, hen, haddr0, IP.addr]
          · intro j hj; simp [IP.step, addrSync, hf', cntNext, hen, hz] at hj
          · intro j _
            simp only [IP.step, addrSync, hf', hsy', hen, hlast, IP.addr]
            simpa using hsall j
        · have hpos' : (incr pos).val = pos.val + 1 := incr_val_of_lt _ hlast
          refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
          · simp [IP.step, Mon.step, addrSync, hf', cntNext, hen]
          · simp [IP.step, Mon.step]
          · intro h1
            have : src = false := by simpa [IP.step, addrSync, hf', hen, hlast] using h1
            simpa [Mon.step, hf', hen, hlast] using hpsrc this
          · intro j hj
            simp only [Mon.step, hf', cntNext, hen] at hj
            simp only [Bool.false_eq_true, if_false, ite_true] at hj
            rw [hpos'] at hj
            have hjne : j ≠ pos := fun e => by rw [e] at hj; omega
            have := hpa j (by omega)
            simp only [IP.step, Mon.step, addrSync, hf', hen, hlast, IP.addr]
            cases hsr : src
            · simpa [hsr] using this
            · simp only [decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
              rw [Function.update_of_ne hjne]; simpa [hsr] using this
          · intro j hj
            simp only [Mon.step, hf', cntNext, hen] at hj
            simp only [Bool.false_eq_true, if_false, ite_true] at hj
            rw [hpos'] at hj
            simp only [IP.step, Mon.step, hf', hen, hlast, ite_true]
            simp only [Bool.false_eq_true, ite_false, decide_false, Bool.and_false]
            by_cases hjp : j = pos
            · subst hjp; simp [IP.addr, hpa j le_rfl, pow_succ']
            · rw [Function.update_of_ne hjp]
              have : j.val ≠ pos.val := fun e => hjp (Fin.ext e)
              exact hpcm j (by omega)
          · simp [IP.step, addrSync, hf', hsy', cntNext, hen]
          · simp [IP.step, hen, haddr0, IP.addr]
          · intro j hj
            simp only [IP.step, addrSync, hf', cntNext, hen] at hj
            simp only [Bool.false_eq_true, if_false, ite_true] at hj
            rw [hpos'] at hj
            simp only [IP.step, hen, ite_true]
            by_cases hjp : j = pos
            · subst hjp; simp [haddr0, IP.addr]
            · rw [Function.update_of_ne hjp, Function.update_of_ne hjp]
              have : j.val ≠ pos.val := fun e => hjp (Fin.ext e)
              exact hrcm j (by omega)
          · intro j hj
            simp only [IP.step, addrSync, hf', cntNext, hen] at hj
            simp only [Bool.false_eq_true, if_false, ite_true] at hj
            rw [hpos'] at hj
            have hjne : j ≠ pos := fun e => by rw [e] at hj; omega
            have := hsa j (by omega)
            simp only [IP.step, addrSync, hf', hsy', hen, hlast, IP.addr]
            simp only [decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
            simpa [Function.update_of_ne hjne] using this

/-- **Theorem 4 (in-place path).**  On stock-legal inputs (`map ^ r = 1`, e.g.
  `r = orderOf map` = `compute_order(map)`), the stock and patched blocks produce identical
  output streams (`valid` and `dout`, every cycle), from power-up with any RAM contents and
  any `current_map` contents. -/
theorem stock_eq_patched_inplace (map : Equiv.Perm (Fin N)) (r : ℕ) (hr : map ^ r = 1)
    (inp : ℕ → Inp α) (hL : StockLegal N r inp) (h0 : IP N α)
    (hcnt : h0.cnt = 0) (hsrc : h0.src = false) (hseen : h0.seen = false) :
    ∀ t, (run (IP.step .stock map) h0 inp t).out (inp t) =
         (run (IP.step .patched map) h0 inp t).out (inp t) := by
  have key : ∀ t, PInv map (run (IP.step .patched map) h0 inp t)
                    (run (fun mo i => Mon.step mo i) (Mon.init : Mon N) inp t) ∧
                  SPRel (run (IP.step .stock map) h0 inp t) (run (IP.step .patched map) h0 inp t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨⟨by simp [run, Mon.init, hcnt], by simp [run, Mon.init, hseen],
        fun _ => rfl, ?_, ?_⟩, ⟨rfl, rfl, ?_, fun _ _ => rfl⟩⟩
      · intro j _; simp [run, IP.addr, hsrc, Mon.init]
      · intro j hj; simp [run, Mon.init] at hj
      · intro j hj; simp [run, hcnt] at hj
    | succ t ih =>
      have := equiv_step map r hr _ _ _ (inp t) ih.1 ih.2 (hL t)
      exact ⟨this.2.1, this.2.2⟩
  intro t
  exact (equiv_step map r hr _ _ _ (inp t) (key t).1 (key t).2 (hL t)).1

/-! ## Order-2 path: the aligned stock reset is literally a no-op -/

def PInv2 (hp : O2 N α) (mo : Mon N) : Prop :=
  hp.cnt = mo.pos ∧ hp.seen = mo.seen ∧ hp.sel = decide (mo.m % 2 = 1)

theorem equiv2_step (map : Equiv.Perm (Fin N)) (r : ℕ) (h2r : 2 ∣ r)
    (hp : O2 N α) (mo : Mon N) (i : Inp α)
    (hP : PInv2 hp mo) (hL : StockLegalAt r mo i) :
    PInv2 (hp.step .patched map i) (mo.step i) ∧
    hp.step .stock map i = hp.step .patched map i := by
  obtain ⟨sel, cnt, ram, seen⟩ := hp
  obtain ⟨pos, mseen, m⟩ := mo
  obtain ⟨hpc, hps, hpsel⟩ := hP
  simp only at hpc hps hpsel hL
  subst pos seen sel
  by_cases hf : patchedFilter mseen cnt i = true
  · have hsy : i.sync = true := by unfold patchedFilter at hf; cases hs : i.sync <;> simp_all
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp [O2.step, Mon.step, addrSync, hf, hsy, cntNext]
  · have hf' : patchedFilter mseen cnt i = false := by simpa using hf
    by_cases hsy : i.sync = true
    · rcases hL hsy with h1 | ⟨hen, hlast, hd⟩ | ⟨hen, hz, hd⟩
      · exact absurd h1 hf
      · simp only at hlast hd
        have hz : incr cnt = 0 := Fin.ext (by simpa using (incr_eq_zero_iff cnt).2 hlast)
        have hodd : m % 2 = 1 := by
          have := Nat.dvd_trans h2r hd; omega
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · simp [O2.step, Mon.step, addrSync, hf', cntNext, hen, hz]
        · simp [O2.step, Mon.step]
        · have h2 : (m + 1) % 2 = 0 := by omega
          simp [O2.step, Mon.step, addrSync, hf', hen, hlast, hodd, h2]
        · simp [O2.step, addrSync, hf', hsy, cntNext, hen, hz, hlast, hodd]
      · simp only at hz hd
        have heven : m % 2 = 0 := by
          have := Nat.dvd_trans h2r hd; omega
        have hz' : cnt = 0 := Fin.ext hz
        subst hz'
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · simp [O2.step, Mon.step, addrSync, hf', cntNext, hen]
        · simp [O2.step, Mon.step]
        · simp [O2.step, Mon.step, addrSync, hf', hen]
        · simp [O2.step, addrSync, hf', hsy, cntNext, hen, heven]
    · have hsy' : i.sync = false := by simpa using hsy
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp [O2.step, Mon.step, addrSync, hf', cntNext]
      · simp [O2.step, Mon.step]
      · simp only [O2.step, Mon.step, addrSync, hf']
        cases hen : i.en
        · simp
        · by_cases hlast : cnt.val = N - 1
          · rcases Nat.mod_two_eq_zero_or_one m with h | h
            · have h2 : (m + 1) % 2 = 1 := by omega
              simp [hlast, h, h2]
            · have h2 : (m + 1) % 2 = 0 := by omega
              simp [hlast, h, h2]
          · simp [hlast]
      · simp [O2.step, addrSync, hf', hsy']

/-- **Theorem 4 (order-2 path).**  On stock-legal inputs for any even `r` (the order-2 path
  has order 2), stock and patched produce identical output streams from power-up with any
  RAM contents; the full state is equal at every cycle. -/
theorem stock_eq_patched_order2 (map : Equiv.Perm (Fin N)) (r : ℕ) (h2r : 2 ∣ r)
    (inp : ℕ → Inp α) (hL : StockLegal N r inp) (ram0 : Fin N → α) :
    ∀ t, run (O2.step .stock map) (O2.init ram0) inp t =
         run (O2.step .patched map) (O2.init ram0) inp t := by
  have key : ∀ t, PInv2 (run (O2.step .patched map) (O2.init ram0) inp t)
                    (run (fun mo i => Mon.step mo i) (Mon.init : Mon N) inp t) ∧
                  run (O2.step .stock map) (O2.init ram0) inp t =
                    run (O2.step .patched map) (O2.init ram0) inp t := by
    intro t
    induction t with
    | zero => exact ⟨⟨rfl, rfl, by simp [run, O2.init, Mon.init]⟩, rfl⟩
    | succ t ih =>
      have := equiv2_step map r h2r _ _ (inp t) ih.1 (hL t)
      refine ⟨this.1, ?_⟩
      simp only [run]; rw [ih.2]; exact this.2
  exact fun t => (key t).2

end

end Reorder
