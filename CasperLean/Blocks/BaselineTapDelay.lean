import CasperLean.Blocks.DelayBramFamilyState
import CasperLean.Blocks.DelaySlrProperties

/-!
The baseline tap's two synchronous delay replacements execute the accepted
children's actual netlist interpreters. Present fixed-format packed words are
the physical input domain. The auxiliary optional-input theorems retain each
child's distinct missing-value convention outside that domain.
-/

namespace CasperLean.BaselineTap.Delay

open Casper.HW Casper.Blocks

abbrev Inputs := Array (Array (Option TV))

def bramConfig (D B : Nat) : Casper.DelayBram.Config :=
  ⟨(D : Int), (B : Int), false, false⟩

/-- Exactly one external data port, with every physical word present. -/
def inputs (ty : Ty) (data : Nat → Nat) (T : Nat) : Inputs :=
  #[(Array.range (T + 1)).map (fun t => some ⟨ty, data t⟩)]

/-- Actual accepted Netlist.sem / Netlist.run, selected by the parent mask. -/
def run (useBram : Bool) (D B : Nat) (ins : Inputs) (T : Nat) : Inputs :=
  if useBram then Casper.DelayBram.execute (bramConfig D B) ins T
  else (delaySlrFull D false).run ins T

def output (useBram : Bool) (D B : Nat) (ty : Ty) (data : Nat → Nat)
    (T t : Nat) : Option TV :=
  Casper.DelayBram.sample (run useBram D B (inputs ty data T) T) 0 t

/-- Projection is total; output_contract proves that it never hides absence
on the physical input domain and legal configuration domain. -/
def value (useBram : Bool) (D B : Nat) (ty : Ty) (data : Nat → Nat)
    (t : Nat) : Nat :=
  ((output useBram D B ty data t t).map TV.bits).getD 0

/-- Packed dual-polarization word transported by the instantiated delay. -/
def word (useBram : Bool) (D B w : Nat) (data : Nat → BitVec w)
    (t : Nat) : BitVec w :=
  BitVec.ofNat w (value useBram D B {w := w} (fun s => (data s).toNat) t)

theorem inputs_present (ty : Ty) (data : Nat → Nat) (T s : Nat)
    (hs : s ≤ T) :
    Casper.DelayBram.sample (inputs ty data T) 0 s = some ⟨ty, data s⟩ := by
  simp [inputs, Casper.DelayBram.sample, show s < T + 1 by omega]

/-- The fixed BRAM validator requires a positive read latency and an exactly
representable delay length. Its latency upper bound follows from these
premises and the requirement for at least two addresses. -/
theorem bram_has_output (D B : Nat) (hD : 0 < D) (hB : B + 1 < D)
    (hBL : 1 ≤ B) (hMax : D ≤ 2 ^ 53) :
    Casper.DelayBram.HasOutput (bramConfig D B) := by
  dsimp [Casper.DelayBram.HasOutput, bramConfig]
  exact ⟨by omega, by omega, by omega, by exact_mod_cast hMax⟩

/-- Legal parent parameters are accepted by the child's checked source
generator and produce its concrete synchronous BRAM drawing. -/
theorem bram_checked (D B : Nat) (hD : 0 < D) (hB : B + 1 < D)
    (hBL : 1 ≤ B) (hMax : D ≤ 2 ^ 53) :
    Casper.DelayBram.checked (bramConfig D B) =
      .ok (Casper.DelayBram.drawing D B false false) := by
  simpa only [bramConfig, Int.toNat_natCast] using
    Casper.DelayBram.checked_active (bramConfig D B)
      (bram_has_output D B hD hB hBL hMax)

theorem bram_inputs_legal (D B : Nat) (ty : Ty) (data : Nat → Nat) (T : Nat) :
    Casper.DelayBram.InputPrefix (bramConfig D B) (inputs ty data T) T
      ty data (fun _ => true) := by
  constructor
  · intro s hs
    exact inputs_present ty data T s hs
  · simp [bramConfig]

/-- Exact present output, including word metadata and zero initialization.
The two branches are discharged by the accepted physical netlist contracts. -/
theorem output_contract (useBram : Bool) (D B : Nat) (hD : 0 < D)
    (hB : useBram = true → B + 1 < D) (ty : Ty) (data : Nat → Nat)
    (T t : Nat) (ht : t ≤ T)
    (hBL : useBram = true → 1 ≤ B) (hMax : useBram = true → D ≤ 2 ^ 53) :
    output useBram D B ty data T t =
      some ⟨ty, if t < D then 0 else data (t - D)⟩ := by
  cases useBram with
  | false =>
    have h := delaySlrFull_sync_value D hD (inputs ty data T) T t ty data
      (by
        intro s hs
        simpa only [delayEnInput_eq_sample, Casper.DelayBram.sample] using
          inputs_present ty data T s hs) ht
    change Casper.DelayBram.sample ((delaySlrFull D false).run (inputs ty data T) T)
      0 t = _
    unfold Casper.DelayBram.sample
    rw [← delayEnInput_eq_sample, h]
    by_cases htD : t < D
    · simp [delayed, htD, show ¬ D ≤ t by omega]
    · simp [delayed, htD, show D ≤ t by omega]
  | true =>
    have hp := bram_has_output D B hD (hB rfl) (hBL rfl) (hMax rfl)
    have h := Casper.DelayBram.typed_sample (bramConfig D B) hp T t ht
      (inputs ty data T) ty data (fun _ => true) (bram_inputs_legal D B ty data T)
    change Casper.DelayBram.sample
      (Casper.DelayBram.execute (bramConfig D B) (inputs ty data T) T) 0 t = _
    rw [h]
    simp only [Casper.DelayBram.wordSpec, Casper.DelayBram.service, bramConfig,
      Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast, Casper.DelayBram.historySpec_sync]
    by_cases htD : t < D
    · simp [delayed, htD, show ¬ D ≤ t by omega]
    · simp [delayed, htD, show D ≤ t by omega]

theorem value_contract (useBram : Bool) (D B : Nat) (hD : 0 < D)
    (hB : useBram = true → B + 1 < D) (ty : Ty) (data : Nat → Nat) (t : Nat)
    (hBL : useBram = true → 1 ≤ B) (hMax : useBram = true → D ≤ 2 ^ 53) :
    value useBram D B ty data t = if t < D then 0 else data (t - D) := by
  rw [value, output_contract useBram D B hD hB ty data t t (Nat.le_refl t) hBL hMax]
  rfl

/-- Main packed-word API used by the parent front-end. No child correctness
or desired-output premise is assumed. -/
theorem word_contract (useBram : Bool) (D B w : Nat) (data : Nat → BitVec w)
    (t : Nat) (hD : 0 < D) (hB : useBram = true → B + 1 < D)
    (hBL : useBram = true → 1 ≤ B) (hMax : useBram = true → D ≤ 2 ^ 53) :
    word useBram D B w data t = if t < D then 0 else data (t - D) := by
  rw [word, value_contract useBram D B hD hB {w := w} (fun s => (data s).toNat) t hBL hMax]
  split_ifs <;> simp

theorem word_startup (useBram : Bool) (D B w : Nat) (data : Nat → BitVec w)
    (t : Nat) (hD : 0 < D) (hB : useBram = true → B + 1 < D) (ht : t < D)
    (hBL : useBram = true → 1 ≤ B) (hMax : useBram = true → D ≤ 2 ^ 53) :
    word useBram D B w data t = 0 := by
  rw [word_contract useBram D B w data t hD hB hBL hMax, if_pos ht]

/-- Each clock-indexed input word has its exact fixed output clock. -/
theorem word_delivery (useBram : Bool) (D B w : Nat) (data : Nat → BitVec w)
    (n : Nat) (hD : 0 < D) (hB : useBram = true → B + 1 < D)
    (hBL : useBram = true → 1 ≤ B) (hMax : useBram = true → D ≤ 2 ^ 53) :
    word useBram D B w data (n + D) = data n := by
  rw [word_contract useBram D B w data (n + D) hD hB hBL hMax]
  simp

/-- The two implementation choices produce the same stream wherever both
source branches are legal, for every packed payload history. -/
theorem branches_agree (D B w : Nat) (data : Nat → BitVec w) (t : Nat)
    (hD : 0 < D) (hB : B + 1 < D) (hBL : 1 ≤ B) (hMax : D ≤ 2 ^ 53) :
    word true D B w data t = word false D B w data t := by
  rw [word_contract true D B w data t hD (fun _ => hB) (fun _ => hBL) (fun _ => hMax),
    word_contract false D B w data t hD (by simp) (by simp) (by simp)]

/-- Finite runner horizons agree on all overlapping observations. -/
theorem output_prefix (useBram : Bool) (D B : Nat) (hD : 0 < D)
    (hB : useBram = true → B + 1 < D) (ty : Ty) (data : Nat → Nat)
    (T U t : Nat) (ht : t ≤ T) (hu : t ≤ U)
    (hBL : useBram = true → 1 ≤ B) (hMax : useBram = true → D ≤ 2 ^ 53) :
    output useBram D B ty data T t = output useBram D B ty data U t := by
  rw [output_contract useBram D B hD hB ty data T t ht hBL hMax,
    output_contract useBram D B hD hB ty data U t hu hBL hMax]

/-- Missing-value semantics are preserved rather than equated across branches. -/
theorem bram_optional_contract (D B T : Nat) (ins : Inputs) :
    run true D B ins T = Casper.DelayBram.specification (bramConfig D B) ins T :=
  Casper.DelayBram.execute_contract (bramConfig D B) ins T

theorem slr_optional_contract (D B T t : Nat) (ins : Inputs) (ht : t ≤ T) :
    Casper.DelayBram.sample (run false D B ins T) 0 t =
      delaySlrSpec D false ins t := by
  change Casper.DelayBram.sample ((delaySlrFull D false).run ins T) 0 t = _
  unfold Casper.DelayBram.sample
  rw [← delayEnInput_eq_sample]
  exact delaySlrFull_sample D false ins T t ht

/-- State of the synchronous BRAM drawing on its composed child inputs.
`bram_checked` connects this drawing to the checked generator on the legal
parent domain; the raw state function remains total for other parameters. -/
def bramState (D B : Nat) (ins : Inputs) (T t : Nat) : Array Nat × Option TV :=
  spramState (2 ^ delayBramBitwidth D) false
    (Casper.DelayBram.syncRamInputs D B ins T) t

/-- Every physical memory cell and held read refine the independent
last-write memory and read-before-write observation, for arbitrary optional inputs. -/
theorem bram_state_refinement (D B T t : Nat) (hB : B + 1 < D) (ins : Inputs) :
    let ramIns := Casper.DelayBram.syncRamInputs D B ins T
    let depth := 2 ^ delayBramBitwidth D
    (bramState D B ins T t).1.size = depth ∧
    (∀ j, (bramState D B ins T t).1.getD j 0 =
      Casper.DelayBram.optionalMemory depth false ramIns t j) ∧
    (bramState D B ins T t).2 = Casper.DelayBram.optionalRead depth false ramIns t := by
  dsimp only
  unfold bramState
  simp only [(Casper.DelayBram.ram_inputs_composition D B T hB ins).2]
  exact Casper.DelayBram.ram_state_contract D B T t false ins

theorem bram_state_initial (D B T : Nat) (ins : Inputs) :
    bramState D B ins T 0 =
      (Array.replicate (2 ^ delayBramBitwidth D) 0,
       some ⟨spramInitialTy (Casper.DelayBram.syncRamInputs D B ins T), 0⟩) := rfl

theorem bram_state_step (D B T t : Nat) (ins : Inputs) :
    bramState D B ins T (t + 1) =
      spramAdvance (2 ^ delayBramBitwidth D) false
        (Casper.DelayBram.syncRamInputs D B ins T) t (bramState D B ins T t) := rfl

end CasperLean.BaselineTap.Delay

