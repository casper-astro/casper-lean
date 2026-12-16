import CasperLean.Blocks.FirstTapRealModel

/-!
# Timing, identity, controls, useful operation, and fixed callback/elaboration contracts

Part 1 (`Casper.FirstTapReal`) proves timing, event identity, startup/drain,
retriggerable sync, causality, and productive witnesses over unbounded histories.

Part 2 (`Casper.FirstTapReal.Mask`) proves the fixed `6989d899e` callback,
cache, `reuse_block` (with omitted-parameter preservation), child `delay_bram_init`
(including `tap_child = true` for `first_tap_real`, zero-delay bypass +
`restore_tap_lines` for CASPER-204, formatted diagnostics for CASPER-336), and
short-circuit composite elaboration contracts.
-/
namespace Casper.FirstTapReal

private theorem origin_clock_iff (delay t n : Nat) :
    (if delay ≤ t then some (t - delay) else none) = some n ↔ t = n + delay := by
  by_cases h : delay ≤ t
  · simp only [h, ↓reduceIte, Option.some.injEq]
    omega
  · have hne : t ≠ n + delay := by omega
    simp [h, hne]

theorem data_origin_iff (c : Config) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c input t).dataOrigin = some n ↔ t = n + c.D := by
  rw [data_origin_closed]
  exact origin_clock_iff c.D t n

theorem product_origin_iff (c : Config) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c input t).productOrigin = some n ↔ t = n + c.M := by
  rw [product_origin_closed]
  exact origin_clock_iff c.M t n

theorem coefficient_origin_iff (c : Config) (input : Nat → Input c) (t n : Nat) :
    (runCircuit c input t).coeffOrigin = n ↔ t = n := Iff.rfl

theorem data_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.D)).dout = (input n).din ∧
    (runCircuit c input (n + c.D)).dataOrigin = some n := by
  rw [data_output_closed, data_origin_closed]
  simp

theorem product_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.M)).tapsOut =
      some ⟨arithmeticSpec c (input n), true, c.productBP⟩ ∧
    (runCircuit c input (n + c.M)).productOrigin = some n := by
  rw [product_output_closed, product_origin_closed]
  simp

theorem coefficient_delivery (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input n).coeffOut =
      ⟨BitVec.ofNat (c.K - c.C) ((input n).coeffs.bits.toNat >>> c.C), false, 0⟩ ∧
    (runCircuit c input n).coeffOrigin = n := coefficient_output_closed c input n

/-- Every accepted clock has a future data delivery without a fairness premise. -/
theorem data_progress (c : Config) (input : Nat → Input c) (n : Nat) :
    ∃ t, n < t ∧ (runCircuit c input t).dataOrigin = some n ∧
      (runCircuit c input t).dout = (input n).din := by
  have hd := c.D_pos
  exact ⟨n + c.D, by omega, (data_delivery c input n).2, (data_delivery c input n).1⟩

theorem product_progress (c : Config) (input : Nat → Input c) (n : Nat) :
    ∃ t, n ≤ t ∧ (runCircuit c input t).productOrigin = some n ∧
      (runCircuit c input t).tapsOut =
        some ⟨arithmeticSpec c (input n), true, c.productBP⟩ := by
  exact ⟨n + c.M, by omega, (product_delivery c input n).2,
    (product_delivery c input n).1⟩

theorem data_no_duplication (c : Config) (input : Nat → Input c) (a b n : Nat)
    (ha : (runCircuit c input a).dataOrigin = some n)
    (hb : (runCircuit c input b).dataOrigin = some n) : a = b := by
  rw [data_origin_iff] at ha hb
  omega

theorem product_no_duplication (c : Config) (input : Nat → Input c) (a b n : Nat)
    (ha : (runCircuit c input a).productOrigin = some n)
    (hb : (runCircuit c input b).productOrigin = some n) : a = b := by
  rw [product_origin_iff] at ha hb
  omega

theorem data_no_reordering (c : Config) (input : Nat → Input c) (a b m n : Nat)
    (ha : (runCircuit c input a).dataOrigin = some m)
    (hb : (runCircuit c input b).dataOrigin = some n) (hab : a < b) : m < n := by
  rw [data_origin_iff] at ha hb
  omega

theorem product_no_reordering (c : Config) (input : Nat → Input c) (a b m n : Nat)
    (ha : (runCircuit c input a).productOrigin = some m)
    (hb : (runCircuit c input b).productOrigin = some n) (hab : a < b) : m < n := by
  rw [product_origin_iff] at ha hb
  omega

/-- Value equality cannot hide duplication or reordering of input events. -/
theorem equal_payloads_distinct_origins (c : Config) (input : Nat → Input c)
    (a b : Nat) (hab : a < b) (he : (input a).din = (input b).din) :
    (runCircuit c input (a + c.D)).dout = (runCircuit c input (b + c.D)).dout ∧
    (runCircuit c input (a + c.D)).dataOrigin ≠
      (runCircuit c input (b + c.D)).dataOrigin := by
  have ha := data_delivery c input a
  have hb := data_delivery c input b
  constructor
  · rw [ha.1, hb.1, he]
  · rw [ha.2, hb.2]
    intro h
    have heq := Option.some.inj h
    omega

theorem independent_port_ages (c : Config) (input : Nat → Input c) (t : Nat)
    (hd : c.D ≤ t) (hm : c.M ≤ t) :
    (runCircuit c input t).dataOrigin = some (t - c.D) ∧
    (runCircuit c input t).productOrigin = some (t - c.M) ∧
    (runCircuit c input t).coeffOrigin = t := by
  simp only [data_origin_closed, product_origin_closed,
    (coefficient_output_closed c input t).2, hd, hm, ↓reduceIte, and_self]

theorem distinct_data_product_timing (c : Config) (input : Nat → Input c) (t : Nat)
    (hd : c.D ≤ t) (hm : c.M ≤ t) (hne : c.D ≠ c.M) :
    (runCircuit c input t).dataOrigin ≠ (runCircuit c input t).productOrigin := by
  rw [data_origin_closed, product_origin_closed]
  simp only [hd, hm, ↓reduceIte, ne_eq, Option.some.injEq]
  omega

theorem data_startup (c : Config) (input : Nat → Input c) (t : Nat) (ht : t < c.D) :
    (runCircuit c input t).dout = zeroWord c.N ∧
    (runCircuit c input t).dataOrigin = none ∧
    (runCircuit c input t).syncOut = false := by
  rw [data_output_closed, data_origin_closed, sync_output_closed]
  simp [Nat.not_le.mpr ht,
    Casper.FirstTap.syncOutput_startup c.D (fun n => (input n).sync) t ht]

theorem product_startup (c : Config) (input : Nat → Input c) (t : Nat) (ht : t < c.M) :
    (runCircuit c input t).tapsOut = none ∧
    (runCircuit c input t).productOrigin = none := by
  rw [product_output_closed, product_origin_closed]
  simp [Nat.not_le.mpr ht]

theorem zero_multiplier_latency (c : Config) (input : Nat → Input c) (t : Nat)
    (hm : c.M = 0) :
    (runCircuit c input t).tapsOut =
      some ⟨arithmeticSpec c (input t), true, c.productBP⟩ ∧
    (runCircuit c input t).productOrigin = some t := by
  simpa [hm] using product_delivery c input t

theorem data_drain (c : Config) (input : Nat → Input c) (idle : Word c.N)
    (cutoff t : Nat) (hinput : ∀ n, cutoff ≤ n → (input n).din = idle)
    (ht : cutoff + c.D ≤ t) :
    (runCircuit c input t).dout = idle ∧
    (runCircuit c input t).dataOrigin = some (t - c.D) := by
  rw [data_output_closed, data_origin_closed]
  have hd : c.D ≤ t := by omega
  simp only [hd, ↓reduceIte]
  exact ⟨hinput (t - c.D) (by omega), True.intro⟩

theorem product_drain (c : Config) (input : Nat → Input c)
    (idle : BitVec (c.N + c.C)) (cutoff t : Nat)
    (hinput : ∀ n, cutoff ≤ n → arithmeticSpec c (input n) = idle)
    (ht : cutoff + c.M ≤ t) :
    (runCircuit c input t).tapsOut = some ⟨idle, true, c.productBP⟩ ∧
    (runCircuit c input t).productOrigin = some (t - c.M) := by
  rw [product_output_closed, product_origin_closed]
  have hm : c.M ≤ t := by omega
  simp only [hm, ↓reduceIte, hinput (t - c.M) (by omega), and_self]

theorem sync_delivery (c : Config) (input : Nat → Input c) (n : Nat)
    (hs : (input n).sync = true)
    (hq : ∀ k, n < k → k < n + c.D → (input k).sync = false) :
    (runCircuit c input (n + c.D)).syncOut = true := by
  rw [sync_output_closed]
  exact Casper.FirstTap.syncOutput_quiet_delivery c.D
    (fun k => (input k).sync) n c.D_pos hs hq

/-- The only service premise is a quiet input interval before the due clock. -/
theorem sync_progress (c : Config) (input : Nat → Input c) (n : Nat)
    (hs : (input n).sync = true)
    (hq : ∀ k, n < k → k < n + c.D → (input k).sync = false) :
    ∃ t, n < t ∧ t = n + c.D ∧ (runCircuit c input t).syncOut = true := by
  have hp := c.D_pos
  exact ⟨n + c.D, by omega, rfl, sync_delivery c input n hs hq⟩

theorem sync_retrigger_suppresses (c : Config) (input : Nat → Input c) (n k : Nat)
    (hnk : n < k) (hkd : k < n + c.D) (hs : (input k).sync = true) :
    (runCircuit c input (n + c.D)).syncOut = false := by
  rw [sync_output_closed]
  exact Casper.FirstTap.syncOutput_retrigger_suppresses c.D
    (fun k => (input k).sync) n k hnk hkd hs

theorem sync_due_reload (c : Config) (input : Nat → Input c) (t : Nat)
    (hcounter : (execState c input t).countdown = 1) (hs : (input t).sync = true) :
    (runCircuit c input t).syncOut = true ∧
    (execState c input (t + 1)).countdown = c.D := by
  rw [execState_eq_stateAfter] at hcounter
  rw [sync_output_closed, execState_eq_stateAfter]
  exact Casper.FirstTap.syncOutput_due_reload c.D
    (fun n => (input n).sync) t c.D_pos hcounter hs

/-- Arbitrary repeated triggers are covered, including starvation. -/
theorem sync_continual_retrigger (c : Config) (input : Nat → Input c)
    (hs : ∀ n, (input n).sync = true) (t : Nat) :
    (runCircuit c input t).syncOut = false := by
  rw [sync_output_closed]
  have he : (fun n => (input n).sync) = (fun _ => true) := funext hs
  rw [he]
  exact Casper.FirstTap.syncOutput_continuous_retrigger c.D t
    (by have h := c.delay_gt_latency; omega)

theorem sync_origins_strictly_ordered (c : Config) (input : Nat → Input c) (a b : Nat)
    (ha : (runCircuit c input a).syncOut = true)
    (hb : (runCircuit c input b).syncOut = true) (hab : a < b) :
    a - c.D < b - c.D := by
  rw [sync_output_closed] at ha hb
  exact Casper.FirstTap.syncOutput_origin_order c.D
    (fun n => (input n).sync) a b c.D_pos ha hb hab

theorem arithmetic_input_ext (c : Config) (a b : Input c)
    (hd : a.din = b.din) (hc : a.coeffs = b.coeffs) :
    arithmeticSpec c a = arithmeticSpec c b := by
  simp only [arithmeticSpec, productInteger, hd, hc]

theorem sync_does_not_gate_payloads (c : Config) (a b : Nat → Input c)
    (hd : ∀ n, (a n).din = (b n).din)
    (hc : ∀ n, (a n).coeffs = (b n).coeffs) (t : Nat) :
    (runCircuit c a t).dout = (runCircuit c b t).dout ∧
    (runCircuit c a t).tapsOut = (runCircuit c b t).tapsOut ∧
    (runCircuit c a t).coeffOut = (runCircuit c b t).coeffOut := by
  refine ⟨?_, ?_, ?_⟩
  · rw [data_output_closed, data_output_closed, hd]
  · rw [product_output_closed, product_output_closed,
      arithmetic_input_ext c _ _ (hd _) (hc _)]
  · rw [(coefficient_output_closed c a t).1, (coefficient_output_closed c b t).1, hc]

private theorem output_ext {c : Config} {a b : Output c}
    (hd : a.dout = b.dout) (hs : a.syncOut = b.syncOut)
    (hc : a.coeffOut = b.coeffOut) (hp : a.tapsOut = b.tapsOut)
    (hdo : a.dataOrigin = b.dataOrigin) (hpo : a.productOrigin = b.productOrigin)
    (hco : a.coeffOrigin = b.coeffOrigin) : a = b := by
  cases a
  cases b
  simp_all

theorem run_causal (c : Config) (a b : Nat → Input c) (t : Nat)
    (h : ∀ k, k ≤ t → a k = b k) : runCircuit c a t = runCircuit c b t := by
  apply output_ext
  · rw [data_output_closed, data_output_closed, h (t - c.D) (by omega)]
  · rw [sync_output_closed, sync_output_closed]
    apply Casper.FirstTap.syncOutput_causal
    intro k hk
    rw [h k hk]
  · rw [(coefficient_output_closed c a t).1, (coefficient_output_closed c b t).1, h t (by omega)]
  · rw [product_output_closed, product_output_closed, h (t - c.M) (by omega)]
  · rw [data_origin_closed, data_origin_closed]
  · rw [product_origin_closed, product_origin_closed]
  · rw [(coefficient_output_closed c a t).2, (coefficient_output_closed c b t).2]

theorem run_prefix_agrees (c : Config) (a b : Nat → Input c) (clocks : Nat)
    (h : ∀ k, k < clocks → a k = b k) :
    ∀ t, t < clocks → runCircuit c a t = runCircuit c b t := by
  intro t ht
  exact run_causal c a b t (fun k hk => h k (by omega))

private theorem extract_allOnes (width offset len : Nat) (h : offset + len ≤ width) :
    (BitVec.allOnes width).extractLsb' offset len = BitVec.allOnes len := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have hs : offset + i < width := by omega
  simp [hi, hs]

/-- A nonzero history for every legal width, latency, binary point and flag pair. -/
def productiveInput (c : Config) (sync : Nat → Bool) (t : Nat) : Input c :=
  ⟨⟨BitVec.allOnes c.N, false, -7⟩, sync t, ⟨BitVec.allOnes c.K, true, 99⟩⟩

theorem productive_signed_product (c : Config) (sync : Nat → Bool) (t : Nat) :
    productInteger c (productiveInput c sync t) = 1 := by
  change (BitVec.allOnes c.N).toInt * coefficientInteger c (BitVec.allOnes c.K) = 1
  rw [← coefficient_integer]
  have he : coefficient c (BitVec.allOnes c.K) = BitVec.allOnes c.C :=
    extract_allOnes c.K 0 c.C (by have h := c.C_lt_K; omega)
  rw [he]
  simp [BitVec.toInt_allOnes, c.N_pos, c.C_pos]

theorem productive_family (c : Config) (sync : Nat → Bool) (n : Nat) :
    (runCircuit c (productiveInput c sync) (n + c.D)).dout.bits = BitVec.allOnes c.N ∧
    (runCircuit c (productiveInput c sync) (n + c.D)).dataOrigin = some n ∧
    (runCircuit c (productiveInput c sync) (n + c.M)).tapsOut =
      some ⟨BitVec.ofInt (c.N + c.C) 1, true, c.productBP⟩ ∧
    (runCircuit c (productiveInput c sync) (n + c.M)).productOrigin = some n := by
  have hd := data_delivery c (productiveInput c sync) n
  have hp := product_delivery c (productiveInput c sync) n
  refine ⟨?_, hd.2, ?_, hp.2⟩
  · rw [hd.1]
    rfl
  · rw [hp.1]
    simp only [arithmeticSpec, productive_signed_product]

/-- Minimum legal latency witness at `6989d899e`: `M = 0`, `L = 1`, `D = 3`. -/
theorem min_latency_witness :
    (standardConfig 0 0 0 0 0 0 (-2) true true (by decide)).M = 0 ∧
    (standardConfig 0 0 0 0 0 0 (-2) true true (by decide)).L = 1 ∧
    (standardConfig 0 0 0 0 0 0 (-2) true true (by decide)).D = 3 := by decide

end Casper.FirstTapReal

namespace Casper.FirstTapReal.Mask

/-! ### `reuse_block.m`: direct-child handle resolution and preserved omitted parameters -/

def uniqueHandles : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then uniqueHandles xs else (x :: uniqueHandles xs).mergeSort

theorem unique_mem (h : Nat) (xs : List Nat) : h ∈ uniqueHandles xs ↔ h ∈ xs := by
  induction xs with
  | nil => simp [uniqueHandles]
  | cons x xs ih =>
    rw [uniqueHandles]
    split
    · rename_i hx
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hx) id⟩
    · rw [(List.mergeSort_perm _ _).mem_iff]
      simp [ih]

theorem unique_nodup (xs : List Nat) : (uniqueHandles xs).Nodup := by
  induction xs with
  | nil => simp [uniqueHandles]
  | cons x xs ih =>
    rw [uniqueHandles]
    split
    · exact ih
    · rename_i hx
      rw [(List.mergeSort_perm _ _).nodup_iff, List.nodup_cons, unique_mem]
      exact ⟨hx, ih⟩

theorem unique_ascending (xs : List Nat) : (uniqueHandles xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [uniqueHandles]
  | cons x xs ih =>
    rw [uniqueHandles]
    split
    · exact ih
    · apply List.Pairwise.imp (R := fun a b : Nat => decide (a ≤ b) = true)
        (fun h => of_decide_eq_true h)
      apply List.pairwise_mergeSort
      · simp only [decide_eq_true_eq]
        exact fun _ _ _ => Nat.le_trans
      · simp [Nat.le_total]

structure BlockHit where
  parent : String
  name : String
  handle : Nat
  source : String
  params : List (String × String)
  deriving DecidableEq, Repr

def directHits (parent name : String) (hits : List BlockHit) : List BlockHit :=
  hits.filter fun b => b.parent == parent && b.name == name

def directHandles (parent name : String) (hits : List BlockHit) : List Nat :=
  uniqueHandles ((directHits parent name hits).map BlockHit.handle)

/-- Sequential `set_param(blk, k1, v1, ...)` overlay: updates specified keys in
order and preserves every omitted parameter already present on the block. -/
def applyParamUpdates (base updates : List (String × String)) : List (String × String) :=
  updates.foldl (fun acc (k, v) => (k, v) :: acc.filter (fun p => p.1 != k)) base

def lookupParam (ps : List (String × String)) (k : String) : Option String :=
  ps.lookup k

theorem applyParamUpdates_omitted (base updates : List (String × String)) (k : String)
    (hnot : ∀ p ∈ updates, p.1 ≠ k) :
    lookupParam (applyParamUpdates base updates) k = lookupParam base k := by
  induction updates generalizing base with
  | nil => rfl
  | cons u us ih =>
    rcases u with ⟨uk, uv⟩
    have huk : uk ≠ k := hnot (uk, uv) (List.mem_cons_self ..)
    have hus : ∀ p ∈ us, p.1 ≠ k := fun p hp => hnot p (List.mem_cons_of_mem _ hp)
    change lookupParam (applyParamUpdates ((uk, uv) :: base.filter (fun p => p.1 != uk)) us) k = _
    rw [ih _ hus]
    unfold lookupParam
    have hneq : (k == uk) = false := beq_eq_false_iff_ne.mpr (Ne.symm huk)
    simp only [List.lookup_cons, hneq]
    clear ih hus hnot hneq
    induction base with
    | nil => rfl
    | cons b bs ihb =>
      rcases b with ⟨bk, bv⟩
      by_cases hb : bk = uk
      · subst bk
        have hkb : (k == uk) = false := beq_eq_false_iff_ne.mpr (Ne.symm huk)
        simp [List.lookup_cons, hkb, ihb]
      · have hne : (bk != uk) = true := bne_iff_ne.mpr hb
        simp only [List.filter_cons, hne, ↓reduceIte, List.lookup_cons]
        split
        · rfl
        · exact ihb

theorem applyParamUpdates_set_last (base updates : List (String × String)) (k v : String) :
    lookupParam (applyParamUpdates base (updates ++ [(k, v)])) k = some v := by
  simp [applyParamUpdates, lookupParam, List.foldl_append]

inductive ReuseOutcome where
  | created (path : String) (params : List (String × String))
  | reused (handle : Nat) (params : List (String × String))
  | replaced (oldHandle : Nat) (path : String) (params : List (String × String))
  | multipleError
  deriving DecidableEq, Repr

/-- `reuse_block(blk, name, refblk, updates...)` with exact direct-child filtering,
escaped child path (`/` -> `//`), omitted-parameter preservation on reuse, and
template reset on create/replace. -/
def reuseBlock (parent name refblk : String) (templateParams updates : List (String × String))
    (hits : List BlockHit) (forced : Bool) : ReuseOutcome :=
  let path := parent ++ "/" ++ name.replace "/" "//"
  let direct := directHits parent name hits
  match uniqueHandles (direct.map BlockHit.handle) with
  | [] => .created path (applyParamUpdates templateParams updates)
  | [h] =>
    match direct.find? (fun b => b.handle == h) with
    | some b =>
      if b.source == refblk || forced then
        .reused h (applyParamUpdates b.params updates)
      else
        .replaced h path (applyParamUpdates templateParams updates)
    | none => .created path (applyParamUpdates templateParams updates)
  | _ => .multipleError

theorem reuse_preserves_omitted_param (parent name refblk : String)
    (templateParams updates : List (String × String))
    (b : BlockHit) (forced : Bool)
    (hp : b.parent = parent) (hn : b.name = name)
    (hmatch : b.source = refblk ∨ forced = true)
    (k : String) (homit : ∀ p ∈ updates, p.1 ≠ k) :
    ∃ ps, reuseBlock parent name refblk templateParams updates [b] forced = .reused b.handle ps ∧
      lookupParam ps k = lookupParam b.params k := by
  have hf : (b.parent == parent && b.name == name) = true := by simp [hp, hn]
  have hs : (b.source == refblk || forced) = true := by
    rcases hmatch with h | h <;> simp [h]
  refine ⟨applyParamUpdates b.params updates, ?_, applyParamUpdates_omitted b.params updates k homit⟩
  simp [reuseBlock, directHits, hf, uniqueHandles, hs]

theorem replace_resets_to_template (parent name refblk : String)
    (templateParams updates : List (String × String))
    (b : BlockHit) (hp : b.parent = parent) (hn : b.name = name)
    (hdiff : b.source ≠ refblk) :
    reuseBlock parent name refblk templateParams updates [b] false =
      .replaced b.handle (parent ++ "/" ++ name.replace "/" "//")
        (applyParamUpdates templateParams updates) := by
  have hf : (b.parent == parent && b.name == name) = true := by simp [hp, hn]
  have hs : (b.source == refblk) = false := beq_eq_false_iff_ne.mpr hdiff
  simp [reuseBlock, directHits, hf, uniqueHandles, hs]

theorem create_uses_escaped_path (parent name refblk : String)
    (templateParams updates : List (String × String)) :
    reuseBlock parent name refblk templateParams updates [] false =
      .created (parent ++ "/" ++ name.replace "/" "//")
        (applyParamUpdates templateParams updates) := by
  simp [reuseBlock, directHits, uniqueHandles]

theorem multiple_handles_rejected (parent name refblk : String)
    (templateParams updates : List (String × String))
    (b1 b2 : BlockHit) (hp1 : b1.parent = parent) (hn1 : b1.name = name)
    (hp2 : b2.parent = parent) (hn2 : b2.name = name) (hne : b1.handle ≠ b2.handle) :
    reuseBlock parent name refblk templateParams updates [b1, b2] false = .multipleError := by
  have hf1 : (b1.parent == parent && b1.name == name) = true := by simp [hp1, hn1]
  have hf2 : (b2.parent == parent && b2.name == name) = true := by simp [hp2, hn2]
  by_cases hle : b1.handle ≤ b2.handle <;>
    simp [reuseBlock, directHits, hf1, hf2, uniqueHandles, hne, hle]

/-! ### Child `delay_bram_init.m` callback, tap-child detection, bypass, and line repair -/

def bramDefaults : List Arg :=
  [.pair "DelayLen" (num 0), .pair "bram_latency" (num 2),
   .pair "use_dsp48" (text "off"), .pair "async" (text "off"), .pair "block_version" (num 5)]

def childArgs (d l : Value) : List Arg :=
  [.pair "DelayLen" d, .pair "bram_latency" l,
   .pair "use_dsp48" (text "off"), .pair "async" (text "off")]

def readDelay (args : List Arg) : Value × Value × Value × Value :=
  let all := Arg.defaults bramDefaults :: args
  (getVar "DelayLen" all, getVar "bram_latency" all, getVar "use_dsp48" all, getVar "async" all)

theorem child_callback (d l : Value) :
    childArgs d l = [.pair "DelayLen" d, .pair "bram_latency" l,
      .pair "use_dsp48" (text "off"), .pair "async" (text "off")] ∧
    readDelay (childArgs d l) = (d, l, text "off", text "off") := by
  refine ⟨rfl, ?_⟩
  simp [readDelay, childArgs, getVar, pairs, List.lookup_cons]

theorem child_defaults :
    bramDefaults = [.pair "DelayLen" (num 0), .pair "bram_latency" (num 2),
      .pair "use_dsp48" (text "off"), .pair "async" (text "off"), .pair "block_version" (num 5)] ∧
    readDelay [] = (num 0, num 2, text "off", text "off") := by
  refine ⟨rfl, ?_⟩
  simp [readDelay, getVar, pairs, fallback, bramDefaults, List.lookup_cons]

/-- Exact `tap_child` predicate in `delay_bram_init.m` lines 25–32, using scalar-cell `strcmp`. -/
def isTapChild (asyncVal blockName parentType parentMask : Value) : Bool :=
  strcmpScalar asyncVal "off" &&
  strcmpScalar blockName "delay_bram" &&
  strcmpScalar parentType "block" &&
  (strcmpScalar parentMask "tap" || strcmpScalar parentMask "pfb_tap_real" ||
   strcmpScalar parentMask "first_tap" || strcmpScalar parentMask "first_tap_real")

theorem first_tap_real_is_tap_child :
    isTapChild (text "off") (text "delay_bram") (text "block") (text "first_tap_real") = true ∧
    isTapChild (row [text "off"]) (text "delay_bram") (text "block") (row [text "first_tap_real"]) = true ∧
    isTapChild (text "on") (text "delay_bram") (text "block") (text "first_tap_real") = false := by
  decide

def valueClass : Value → String
  | .cell .. => "cell"
  | .array c .. => className c

def timing (depth latency : Value) (d l : Nat) : Value :=
  if d = 0 then num 0 else row [
    .array .double [1, 2] false [integer d, integer l],
    text (valueClass depth), text (valueClass latency)]

def childState (args : List Arg) (t : Value) : List Arg :=
  [.defaults bramDefaults, .pair "tap_child" (flag true)] ++ args ++ [.pair "exact_bram_timing" t]

def bramHit (host : Host) (args : List Arg) (t : Value) : Bool :=
  let key := flatArgs (childState args t)
  sameState host.cache (host.hash key) key &&
    (host.cache.parameters.lookup "exact_bram_timing").any (fun old => isequal old t)

theorem timing_key (depth latency : Value) (d l : Nat) (hd : d ≠ 0) :
    childState (childArgs depth latency) (timing depth latency d l) =
      [.defaults bramDefaults, .pair "tap_child" (flag true), .pair "DelayLen" depth,
       .pair "bram_latency" latency, .pair "use_dsp48" (text "off"), .pair "async" (text "off"),
       .pair "exact_bram_timing" (row [.array .double [1, 2] false [integer d, integer l],
         text (valueClass depth), text (valueClass latency)])] ∧
    timing depth latency 0 l = num 0 := by
  rw [timing, ite_eq_right hd]
  exact ⟨rfl, rfl⟩

theorem exact_timing_gate (host : Host) (args : List Arg) (t : Value) :
    let key := flatArgs (childState args t)
    bramHit host args t = true ↔
      sameState host.cache (host.hash key) key = true ∧
      ∃ old, host.cache.parameters.lookup "exact_bram_timing" = some old ∧ isequal old t = true := by
  unfold bramHit
  cases h : host.cache.parameters.lookup "exact_bram_timing" <;> simp

inductive InputLine where
  | missing | dangling | driven (source : String)
  deriving DecidableEq, Repr

def restore (source : String) : InputLine → List String × InputLine
  | .missing => (["add"], .driven source)
  | .dangling => (["delete", "add"], .driven source)
  | .driven s => ([], .driven s)

theorem restore_cases (src existing : String) :
    restore src .missing = (["add"], .driven src) ∧
    restore src .dangling = (["delete", "add"], .driven src) ∧
    restore src (.driven existing) = ([], .driven existing) := ⟨rfl, rfl, rfl⟩

inductive Probe where
  | matches | resize | redraw | stillPending | failed (message : String)

structure Child where
  host : Host
  active : Bool
  pending : Bool
  probe : Nat → Nat → Probe
  live : Network
  din : InputLine
  dout : InputLine

inductive Action where
  | reuse | resize | rebuild | bypass
  deriving DecidableEq, Repr

inductive ChildResult where
  | hostError (message : String)
  | reentrant
  | invalid (reason : Diagnostic)
  | cached (unchanged : Network)
  | saved (action : Action) (graph : Network) (input output : List String × InputLine) (cache : Cache)

def commitDraw (child : Child) (state : List Arg) (action : Action) (graph : Network) : ChildResult :=
  .saved action graph (restore "din/1" child.din) (restore "delay_bram/1" child.dout)
    (saveState child.host.library (child.host.hash (flatArgs state)) (flatArgs state) state)

def inspectDraw (child : Child) (state : List Arg) (d l : Nat) : ChildResult :=
  match child.probe d l with
  | .failed msg => .hostError msg
  | .stillPending => .hostError "casper:bramGeometryRecovery"
  | outcome =>
    if d = 0 then commitDraw child state .bypass bypassNetwork
    else match outcome with
    | .matches => commitDraw child state .reuse child.live
    | .resize => commitDraw child state .resize (bramNetwork d)
    | _ => commitDraw child state .rebuild (bramNetwork d)

def afterValidation (child : Child) (args : List Arg) (t : Value) (d l : Nat) : ChildResult :=
  let state := childState args t
  match preflight child.host.evaluation state with
  | some err => .hostError err
  | none =>
    if bramHit child.host args t && !child.pending then .cached child.live
    else inspectDraw child state d l

/-- `delay_bram_init.m` invoked as `first_tap_real/delay_bram` (`tap_child = true`). -/
def childInit (child : Child) (depth latency : Value) : ChildResult :=
  if !child.host.maskOK then .hostError "casper:MaskTypeMismatch"
  else if child.active then .reentrant
  else
    let args := childArgs depth latency
    let (x, y, _, _) := readDelay args
    match validateDelay x y with
    | .reject err => .invalid err
    | .bypass => afterValidation child args (num 0) 0 0
    | .draw d l => afterValidation child args (timing x y d l) d l

theorem validation_before_cache (c : Child) (x y : Value) (e : Diagnostic)
    (ok : c.host.maskOK = true) (idle : c.active = false)
    (bad : validateDelay x y = .reject e) :
    childInit c x y = .invalid e := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback x y).2, bad]

theorem geometry_before_cache (c : Child) (d l : Nat) (ok : c.host.maskOK = true)
    (idle : c.active = false) (hd : 0 < d) (bd : d ≤ 2 ^ 53)
    (hl : 0 < l) (bl : l ≤ 2 ^ 53) (short : d ≤ l + 1) :
    childInit c (num d) (num l) = .invalid (.geometry
      ("delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
        toString l ++ ") by at least two clocks.")) := by
  apply validation_before_cache _ _ _ _ ok idle
  simp [validation_partition, Nat.ne_of_gt hd, Nat.ne_of_gt hl, Nat.not_lt.mpr bd,
    Nat.not_lt.mpr bl, short]

theorem child_guard (c : Child) (x y : Value) :
    childInit { c with host := { c.host with maskOK := false } } x y =
      .hostError "casper:MaskTypeMismatch" ∧
    childInit { c with active := true, host := { c.host with maskOK := true } } x y =
      .reentrant := ⟨rfl, rfl⟩

/-- CASPER-204 direct child contract: `DelayLen = 0` under `first_tap_real` draws
`bypassNetwork` (`din -> dout`) and restores both parent tap lines instead of deleting ports. -/
theorem zero_delay_bypass_restores_tap_lines (c : Child) (l : Value)
    (ok : c.host.maskOK = true) (idle : c.active = false)
    (old : c.host.cache.version = none)
    (checked : preflight c.host.evaluation (childState (childArgs (num 0) l) (num 0)) = none)
    (fresh : c.probe 0 0 = .redraw) :
    let s := childState (childArgs (num 0) l) (num 0)
    childInit c (num 0) l =
      .saved .bypass bypassNetwork (restore "din/1" c.din) (restore "delay_bram/1" c.dout)
        (saveState c.host.library (c.host.hash (flatArgs s)) (flatArgs s) s) := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback _ _).2, zero_skips_latency, afterValidation, checked, bramHit,
    sameState, old, Option.any_none, Bool.false_and, inspectDraw, fresh, commitDraw]

theorem child_path (c : Child) (p : Config) (ok : c.host.maskOK = true) (idle : c.active = false) :
    let args := childArgs (num p.D) (num p.L)
    let t := timing (num p.D) (num p.L) p.D p.L
    childInit c (num p.D) (num p.L) = afterValidation c args t p.D p.L := by
  simp only [childInit, ok, idle, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    (child_callback _ _).2, validated_config]

theorem cache_gate (c : Child) (args : List Arg) (t : Value) (d l : Nat)
    (ok : preflight c.host.evaluation (childState args t) = none) :
    afterValidation c args t d l =
      if bramHit c.host args t = true ∧ c.pending = false then .cached c.live
      else inspectDraw c (childState args t) d l := by
  simp [afterValidation, ok]

theorem probe_paths (c : Child) (s : List Arg) (d l : Nat) (hd : d ≠ 0) :
    (c.probe d l = .matches → inspectDraw c s d l = commitDraw c s .reuse c.live) ∧
    (c.probe d l = .resize → inspectDraw c s d l = commitDraw c s .resize (bramNetwork d)) ∧
    (c.probe d l = .redraw → inspectDraw c s d l = commitDraw c s .rebuild (bramNetwork d)) ∧
    (c.probe 0 0 = .redraw → inspectDraw c s 0 0 = commitDraw c s .bypass bypassNetwork) ∧
    (c.probe d l = .stillPending → inspectDraw c s d l = .hostError "casper:bramGeometryRecovery") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [inspectDraw, h, hd, ↓reduceIte]

theorem no_stale_hit (c : Child) (args : List Arg) (t : Value) (d l : Nat)
    (ok : preflight c.host.evaluation (childState args t) = none)
    (h : c.pending = true ∨ c.host.cache.version = none ∨ c.host.cache.state = none ∨
      c.host.cache.parameters.lookup "exact_bram_timing" = none) :
    afterValidation c args t d l = inspectDraw c (childState args t) d l := by
  rw [cache_gate _ _ _ _ _ ok]
  rcases h with h | h | h | h <;> simp [h, bramHit, sameState]

theorem fresh_graph (c : Child) (p : Config)
    (ok : c.host.maskOK = true) (idle : c.active = false)
    (old : c.host.cache.version = none)
    (checked : preflight c.host.evaluation
      (childState (childArgs (num p.D) (num p.L)) (timing (num p.D) (num p.L) p.D p.L)) = none)
    (fresh : c.probe p.D p.L = .redraw) :
    let args := childArgs (num p.D) (num p.L)
    let s := childState args (timing (num p.D) (num p.L) p.D p.L)
    childInit c (num p.D) (num p.L) =
      .saved .rebuild (generatedGraph p).ram (restore "din/1" c.din) (restore "delay_bram/1" c.dout)
        (saveState c.host.library (c.host.hash (flatArgs s)) (flatArgs s) s) := by
  have hne : p.D ≠ 0 := Nat.ne_of_gt p.D_pos
  rw [child_path c p ok idle, no_stale_hit _ _ _ _ _ checked (.inr (.inl old)),
    (probe_paths c _ _ _ hne).2.2.1 fresh]
  rfl

/-! ### Composite short-circuit elaboration of `first_tap_real` + `delay_bram` -/

inductive ElaborationResult where
  | parentInvalid (reason : Diagnostic)
  | parentError (message : String)
  | childInvalid (reason : Diagnostic)
  | childError (message : String)
  | ok (parent : ParentResult) (child : ChildResult)

/-- Sequential parent-then-child elaboration with explicit short-circuiting on
parent errors and child errors. -/
def elaborate (pHost : Host) (pArgs : List Arg) (child : Child)
    (depth latency : Value) : ElaborationResult :=
  match parentInit pHost pArgs with
  | .invalid err => .parentInvalid err
  | .failure msg => .parentError msg
  | pr =>
    match childInit child depth latency with
    | .invalid err => .childInvalid err
    | .hostError msg => .childError msg
    | cr => .ok pr cr

theorem elaborate_short_circuits_parent_invalid (pHost : Host) (pArgs : List Arg)
    (child : Child) (depth latency : Value) (err : Diagnostic)
    (h : validatePolBlocks (getVar "n_pol_blocks" (.defaults parentDefaults :: pArgs)) = .error err) :
    elaborate pHost pArgs child depth latency = .parentInvalid err := by
  simp [elaborate, parentInit, h]

theorem elaborate_short_circuits_child_invalid (pHost : Host) (pArgs : List Arg)
    (child : Child) (depth latency : Value) (err : Diagnostic)
    (hp : parentInit pHost pArgs = .retained)
    (hok : child.host.maskOK = true) (hidle : child.active = false)
    (hbad : validateDelay depth latency = .reject err) :
    elaborate pHost pArgs child depth latency = .childInvalid err := by
  have hc := validation_before_cache child depth latency err hok hidle hbad
  simp [elaborate, hp, hc]

theorem elaborate_short_circuits_child_host_error (pHost : Host) (pArgs : List Arg)
    (child : Child) (depth latency : Value)
    (hp : parentInit pHost pArgs = .retained)
    (hbad : child.host.maskOK = false) :
    elaborate pHost pArgs child depth latency = .childError "casper:MaskTypeMismatch" := by
  simp [elaborate, hp, childInit, hbad]

/-- End-to-end positive contract tying resolved config validation, drawn BRAM network,
counter ring identity, and unbounded cycle-accurate execution. -/
theorem first_tap_real_contract (c : Config) (i : Nat → Input c) (t : Nat) :
    validatePolBlocks (num c.raw.nPolBlocks) = .ok c.raw.nPolBlocks.toNat ∧
    validateDelay (num c.D) (num c.L) = .draw c.D c.L ∧
    (generatedGraph c).ram = bramNetwork c.D ∧
    (generatedGraph c).counterTerminal + 1 + c.L = c.D ∧
    PublicContract c i t (runCircuit c i t) := by
  have hpol : 0 < c.raw.nPolBlocks := c.legal.2.1
  have hvpol : validatePolBlocks (num c.raw.nPolBlocks) = .ok c.raw.nPolBlocks.toNat := by
    simp only [validatePolBlocks, checkPositiveNumericScalar, num, scalar, integer, isNumericClass]
    change (match (if (1 : Nat) ≠ 1 then Except.error Attribute.integer else
      if c.raw.nPolBlocks ≤ 0 then Except.error Attribute.positive else Except.ok c.raw.nPolBlocks.toNat) with
      | Except.error e => Except.error (Diagnostic.invalid "first_tap_real_init" "n_pol_blocks" e)
      | Except.ok n => Except.ok n) = Except.ok c.raw.nPolBlocks.toNat
    have hnot : ¬ c.raw.nPolBlocks ≤ 0 := by omega
    simp [hnot]
  have hd := c.delay_gt_latency
  refine ⟨hvpol, validated_config c, rfl, ?_, complete_contract c i t⟩
  change c.D - c.L - 1 + 1 + c.L = c.D
  omega

end Casper.FirstTapReal.Mask
