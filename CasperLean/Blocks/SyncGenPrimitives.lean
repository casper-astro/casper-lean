/- Primitive equations for the represented sync_gen drawing. -/
import CasperLean.Blocks.SyncGen
import CasperLean.Core.FixedProofs

namespace Casper.Blocks.SyncGen

open Casper.HW Casper.Fixed

/-- Unsigned fixed-point representation at binary point zero. -/
def unsignedTV (width : Nat) (value : Int) : TV :=
  ⟨{ w := width, arith := .unsigned }, toBits width value⟩

def constantTV (raw : Int) : TV := unsignedTV 32 (saturate32 raw)

def thresholdTV (raw : Int) (x : Inputs) : TV :=
  unsignedTV 32 (threshold raw x)

@[simp] theorem wordTV_value (w : Word) : (wordTV w).val = (w.val : Int) := rfl

@[simp] theorem countTV_value (n : Nat) : (countTV n).val = (n : Int) := rfl

@[simp] theorem wordTV_bits (w : Word) : (wordTV w).bits = w.val := rfl

@[simp] theorem countTV_bits (n : Nat) : (countTV n).bits = n := rfl

theorem wordTV_width (w : Word) : (wordTV w).bits < 2 ^ (wordTV w).ty.w :=
  w.isLt

theorem countTV_width (n : Nat) (hn : n < modulus) :
    (countTV n).bits < 2 ^ (countTV n).ty.w := hn

@[simp] theorem bit_value (b : Bool) : (bit b).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem bit_width (b : Bool) : (bit b).bits < 2 ^ (bit b).ty.w := by
  cases b <;> decide

theorem unsignedTV_width (w : Nat) (z : Int) :
    (unsignedTV w z).bits < 2 ^ (unsignedTV w z).ty.w := toBits_lt w z

theorem unsignedTV_value (w : Nat) (z : Int)
    (hlo : 0 ≤ z) (hhi : z < (2 : Int) ^ w) :
    (unsignedTV w z).val = z := by
  change ofBits false w (toBits w z) = z
  exact ofBits_toBits_unsigned w z hlo hhi

@[simp] theorem constantTV_value (raw : Int) :
    (constantTV raw).val = saturate32 raw := by
  have hlo : 0 ≤ saturate32 raw := saturate32_lower raw
  have hhi : saturate32 raw ≤ 4294967295 := saturate32_upper raw
  apply unsignedTV_value <;> norm_num <;> omega

theorem constant_eval (raw : Int) (expression : String) (declaredArith : Option String) :
    (Prim.constant constantTy raw expression declaredArith).evalComb [] =
      some (constantTV raw) := rfl

theorem slice_count (n : Nat) :
    (Prim.sliceL 1 0 true false).evalComb [countTV n] =
      some (bit (decide (n % 2 = 1))) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    simp [Prim.evalComb, countTV, wordTy, Prim.sliceTy, bit, boolTy, h]

theorem slice_word (w : Word) :
    (Prim.sliceL 1 0 true false).evalComb [wordTV w] = some (bit (lsb w)) :=
  slice_count w.val

theorem inverter_count (n : Nat) :
    (Prim.inverter 0).evalComb [countTV n] =
      some (countTV (modulus - 1 - n)) := rfl

theorem inverter_word (w : Word) :
    (Prim.inverter 0).evalComb [wordTV w] =
      some (countTV (modulus - 1 - w.val)) := inverter_count w.val

/-- Both data ports of the initialized Full Mux are unsigned32. -/
theorem mux_words (raw : Int) (select : Bool) (v : Nat) :
    (Prim.mux 2 0).evalComb [bit select, constantTV raw, countTV v] =
      some (if select then countTV v else constantTV raw) := by
  cases select <;> rfl

theorem mux_value_bounds (raw : Int) (select : Bool) (v : Nat) (hv : v < modulus) :
    0 ≤ (if select then (v : Int) else saturate32 raw) ∧
    (if select then (v : Int) else saturate32 raw) < 4294967296 := by
  have hlo : 0 ≤ saturate32 raw := saturate32_lower raw
  have hhi : saturate32 raw ≤ 4294967295 := saturate32_upper raw
  have vv : (v : Int) < 4294967296 := by
    change v < 4294967296 at hv
    exact_mod_cast hv
  cases select <;> simp <;> omega

theorem mux_word_value (raw : Int) (select : Bool) (v : Nat) (hv : v < modulus) :
    (unsignedTV 32 (if select then (v : Int) else saturate32 raw)).val =
      if select then (v : Int) else saturate32 raw := by
  have bounds := mux_value_bounds raw select v hv
  apply unsignedTV_value <;> norm_num <;> omega

theorem threshold_bounds (raw : Int) (x : Inputs) :
    0 ≤ threshold raw x ∧ threshold raw x < 4294967296 :=
  mux_value_bounds raw (lsb x.syncPeriodSel) x.syncPeriodVar.val x.syncPeriodVar.isLt

theorem mux_threshold (raw : Int) (x : Inputs) :
    (Prim.mux 2 0).evalComb
      [bit (lsb x.syncPeriodSel), constantTV raw, wordTV x.syncPeriodVar] =
      some (thresholdTV raw x) := by
  rw [show wordTV x.syncPeriodVar = countTV x.syncPeriodVar.val from rfl, mux_words]
  unfold thresholdTV threshold
  cases lsb x.syncPeriodSel
  · rfl
  · have h : (x.syncPeriodVar.val : Int) < 2 ^ 32 := by
      exact_mod_cast (show x.syncPeriodVar.val < 2 ^ 32 from x.syncPeriodVar.isLt)
    simp only [ite_true, Option.some.injEq, countTV, unsignedTV, TV.mk.injEq, wordTy, true_and]
    change x.syncPeriodVar.val = ((x.syncPeriodVar.val : Int) % 2 ^ 32).toNat
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) h, Int.toNat_natCast]

@[simp] theorem thresholdTV_value (raw : Int) (x : Inputs) :
    (thresholdTV raw x).val = threshold raw x :=
  mux_word_value raw (lsb x.syncPeriodSel) x.syncPeriodVar.val x.syncPeriodVar.isLt

theorem relational_words (z : Int) (q : Nat)
    (hlo : 0 ≤ z) (hhi : z < 4294967296) :
    (Prim.relational "a>=b" 0).evalComb [countTV q, unsignedTV 32 z] =
      some (bit (decide (z ≤ (q : Int)))) := by
  have hz : (unsignedTV 32 z).val = z := by
    apply unsignedTV_value <;> norm_num <;> omega
  change some (bit (decide ((unsignedTV 32 z).val * 1 ≤ (countTV q).val * 1))) = _
  rw [hz, countTV_value]
  simp

theorem comparison_eval (raw : Int) (x : Inputs) (q : Nat) :
    (Prim.relational "a>=b" 0).evalComb [countTV q, thresholdTV raw x] =
      some (bit (decide (threshold raw x ≤ (q : Int)))) :=
  relational_words (threshold raw x) q (threshold_bounds raw x).1 (threshold_bounds raw x).2

theorem overshoot_eval (raw : Int) (x : Inputs) (q : Nat) :
    (Prim.relational "a>b" 0).evalComb [countTV q, thresholdTV raw x] =
      some (bit (decide (threshold raw x < (q : Int)))) := by
  change some (bit (decide ((thresholdTV raw x).val * 1 < (countTV q).val * 1))) = _
  rw [thresholdTV_value, countTV_value]
  simp

theorem inhibit_eval (a b : Bool) :
    (Prim.logical .and 2 0).evalComb [bit a, bit b] = some (bit (a && b)) := by
  cases a <;> cases b <;> rfl

theorem compReg_stateful (c : CoreConfig) :
    (primitive c .compReg).stateful = true := rfl

theorem compReg_step (prev d reset : Bool) :
    (Prim.regRE true false 0).stepState (some (bit prev))
      [some (bit d), some (bit reset)] =
      some (bit (!reset && d)) := by
  cases prev <;> cases d <;> cases reset <;>
    simp [Prim.stepState, bit, boolTy, toBits]

theorem or_bits (a b : Bool) :
    (Prim.logical .or 2 0).evalComb [bit a, bit b] = some (bit (a || b)) := by
  cases a <;> cases b <;> rfl

theorem nor_bits (a b : Bool) :
    (Prim.logical .nor 2 0).evalComb [bit a, bit b] = some (bit (!(a || b))) := by
  cases a <;> cases b <;> rfl

theorem inverter_bit (a : Bool) :
    (Prim.inverter 0).evalComb [bit a] = some (bit (!a)) := by
  cases a <;> rfl

theorem rising_bits (now past : Bool) :
    (do let inverted ← (Prim.inverter 0).evalComb [bit now]
        (Prim.logical .nor 2 0).evalComb [inverted, bit past]) =
      some (bit (now && !past)) := by
  cases now <;> cases past <;> rfl

/-- Higher positions in the bitwise primitive's fold do not affect bit zero. -/
theorem fold_bits_mod_two (f : Nat → Bool) (w : Nat) (hw : 0 < w) :
    ((List.range w).foldl (fun a i => a + if f i then 2 ^ i else 0) 0) % 2 =
      if f 0 then 1 else 0 := by
  cases w with
  | zero => omega
  | succ w =>
    clear hw
    induction w with
    | zero => cases h : f 0 <;> simp [List.range_succ, h]
    | succ w ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Nat.add_mod, ih]
      cases f (w + 1) <;> cases f 0 <;> simp [Nat.pow_succ]

theorem fold_bits_odd (f : Nat → Bool) (w : Nat) (hw : 0 < w) :
    decide (((List.range w).foldl (fun a i => a + if f i then 2 ^ i else 0) 0) % 2 = 1) =
      f 0 := by
  rw [fold_bits_mod_two f w hw]
  cases f 0 <;> rfl

theorem inverted_count_odd (n : Nat) (hn : n < modulus) :
    decide ((modulus - 1 - n) % 2 = 1) = !decide (n % 2 = 1) := by
  change n < 4294967296 at hn
  change decide ((4294967295 - n) % 2 = 1) = !decide (n % 2 = 1)
  by_cases h : n % 2 = 1
  · have h' : (4294967295 - n) % 2 ≠ 1 := by omega
    simp [h, h']
  · have h' : (4294967295 - n) % 2 = 1 := by omega
    simp [h, h']

theorem nor_counts (a b : Nat) :
    (Prim.logical .nor 2 0).evalComb [countTV a, countTV b] =
      some (countTV ((List.range 32).foldl
        (fun acc i => acc + if !(decide (a / 2 ^ i % 2 = 1) || decide (b / 2 ^ i % 2 = 1))
          then 2 ^ i else 0) 0)) := by
  simp [Prim.evalComb, countTV, wordTy]

/-- Full-word inversion and NOR precede the source's one-bit slice. -/
theorem manual_edge_counts (now past : Nat) (hn : now < modulus) (_hp : past < modulus) :
    (do let inverted ← (Prim.inverter 0).evalComb [countTV now]
        let edge ← (Prim.logical .nor 2 0).evalComb [inverted, countTV past]
        (Prim.sliceL 1 0 true false).evalComb [edge]) =
      some (bit (decide (now % 2 = 1) && !decide (past % 2 = 1))) := by
  rw [inverter_count]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [nor_counts]
  simp only [Option.bind_some]
  rw [slice_count, fold_bits_odd _ 32 (by decide)]
  simp only [pow_zero, Nat.div_one, inverted_count_odd now hn]
  cases decide (now % 2 = 1) <;> cases decide (past % 2 = 1) <;> rfl

theorem manual_edge_slice (now past : Word) :
    (do let inverted ← (Prim.inverter 0).evalComb [wordTV now]
        let edge ← (Prim.logical .nor 2 0).evalComb [inverted, wordTV past]
        (Prim.sliceL 1 0 true false).evalComb [edge]) =
      some (bit (lsb now && !lsb past)) :=
  manual_edge_counts now.val past.val now.isLt past.isLt

theorem counter_initial :
    (Prim.counter counterConfig).initState [] = some (countTV 0) := rfl

theorem counter_step (q : Nat) (reset : Bool) :
    (Prim.counter counterConfig).stepState (some (countTV q)) [some (bit reset)] =
      some (countTV (if reset then 0 else (q + 1) % modulus)) := by
  cases reset <;> simp [Prim.stepState, counterConfig, bit, countTV, wordTy, boolTy, modulus]

theorem counter_reset (q : Nat) :
    (Prim.counter counterConfig).stepState (some (countTV q)) [some (bit true)] =
      some (countTV 0) := by
  simpa using counter_step q true

theorem counter_increment (q : Nat) :
    (Prim.counter counterConfig).stepState (some (countTV q)) [some (bit false)] =
      some (countTV ((q + 1) % modulus)) := by
  simpa using counter_step q false

/-- The custom scheduler advances the manual delay with the entire word. -/
theorem advance_manual_delay (c : CoreConfig) (x : Inputs) (st : Cells) :
    advance c x st .manualDelay = some (wordTV x.sync) := rfl

/-- Boolean edge memory retains the current cause for the next clock. -/
theorem advance_output_delay (c : CoreConfig) (x : Inputs) (st : Cells) :
    advance c x st .outputDelay = incoming c x st .outputDelay 1 := rfl

theorem cells_manual_delay_zero (c : CoreConfig) (xs : Nat → Inputs) :
    cells c xs 0 .manualDelay = some (countTV 0) := rfl

theorem cells_manual_delay_succ (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    cells c xs (t + 1) .manualDelay = some (wordTV (xs t).sync) :=
  advance_manual_delay c (xs t) (cells c xs t)

/-- The registered detector retains a match and masks strict overshoot during reset. -/
theorem advance_comparison (c : CoreConfig) (x : Inputs) (st : Cells) :
    advance c x st .comparison =
      (Prim.regRE true false 0).stepState (st .comparison)
        [incoming c x st .compReg 1, incoming c x st .compReg 2] := rfl

end Casper.Blocks.SyncGen
