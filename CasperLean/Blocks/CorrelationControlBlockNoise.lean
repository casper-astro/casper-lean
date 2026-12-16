import Std
import Lean.Elab.Tactic.Omega

namespace CasperLean.CorrelationControlBlock.Noise

/-- Resolved binary seed vectors. Raw MATLAB evaluation is outside this model. -/
abbrev Seed := Nat → Bool
abbrev Word := Nat → Bool
abbrev Seeds := Fin 4 → Fin 14 → Seed

structure Polynomial where
  width : Nat
  tap2 : Nat
  tap3 : Nat
  deriving DecidableEq

/-- The two saved polynomial classes, seven instances each, in every noise bank. -/
def polynomial (bank : Fin 4) (lane : Fin 14) : Polynomial :=
  let first := lane.val < 7
  match bank.val with
  | 0 => ⟨26, if first then 2 else 4, if first then 6 else 9⟩
  | 1 => ⟨27, if first then 2 else 3, if first then 5 else 16⟩
  | 2 => ⟨28, if first then 2 else 3, if first then 12 else 10⟩
  | _ => ⟨29, if first then 2 else 3, if first then 9 else 19⟩

/-- Registers q0..q16 read seed(1)..seed(17); every remaining register
reads seed(18), exactly as saved in the SLX (zero-based indices here). -/
def initial (p : Polynomial) (seed : Seed) : Word :=
  fun i => if i < p.width then seed (if i < 17 then i else 17) else false

/-- Three balanced two-input XOR primitives for each of the four feedback bits. -/
def feedback (p : Polynomial) (q : Word) (j : Nat) : Bool :=
  (q j ^^ q (j + 1)) ^^ (q (j + p.tap2) ^^ q (j + p.tap3))

/-- One clock of the saved four-bit-parallel LFSR; its reset wire is tied low. -/
def step (p : Polynomial) (q : Word) : Word :=
  fun i => if i < p.width - 4 then q (i + 4)
    else if i < p.width then feedback p q (i - (p.width - 4)) else false

/-- Executable clocked register history. -/
def run (p : Polynomial) (seed : Seed) : Nat → Word
  | 0 => initial p seed
  | t + 1 => step p (run p seed t)

/-- Independent simultaneous recurrence, stated in terms of individual saved
registers and XOR equations, without calling the executable transition. -/
def Recurrence (p : Polynomial) (seed : Seed) (q : Nat → Word) : Prop :=
  (∀ i, q 0 i = if i < p.width then seed (if i < 17 then i else 17) else false) ∧
  (∀ t i, i < p.width - 4 → q (t + 1) i = q t (i + 4)) ∧
  (∀ t j, j < 4 → q (t + 1) (p.width - 4 + j) =
    ((q t j ^^ q t (j + 1)) ^^ (q t (j + p.tap2) ^^ q t (j + p.tap3)))) ∧
  (∀ t i, p.width ≤ i → q (t + 1) i = false)

theorem run_recurrence (p : Polynomial) (hwidth : 4 ≤ p.width) (seed : Seed) :
    Recurrence p seed (run p seed) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rfl
  · intro t i hi
    simp [run, step, hi]
  · intro t j hj
    have hlt : p.width - 4 + j < p.width := by omega
    have hge : ¬ p.width - 4 + j < p.width - 4 := by omega
    have hsub : p.width - 4 + j - (p.width - 4) = j := by omega
    simp [run, step, hge, hlt, hsub, feedback]
  · intro t i hi
    have hge : ¬ i < p.width - 4 := by omega
    have hge' : ¬ i < p.width := by omega
    simp [run, step, hge, hge']

/-- The independently stated recurrence has exactly the executable solution. -/
theorem recurrence_unique (p : Polynomial) (hwidth : 4 ≤ p.width) (seed : Seed)
    (q : Nat → Word) (hq : Recurrence p seed q) : q = run p seed := by
  funext t
  induction t with
  | zero =>
      funext i
      exact hq.1 i
  | succ t ih =>
      funext i
      by_cases hshift : i < p.width - 4
      · rw [hq.2.1 t i hshift, ih]
        simp [run, step, hshift]
      · by_cases hinside : i < p.width
        · have hj : i - (p.width - 4) < 4 := by omega
          have hi : p.width - 4 + (i - (p.width - 4)) = i := by omega
          have htail := hq.2.2.1 t (i - (p.width - 4)) hj
          rw [hi, ih] at htail
          simpa [run, step, hshift, hinside, feedback] using htail
        · have hout : p.width ≤ i := by omega
          rw [hq.2.2.2 t i hout]
          simp [run, step, hshift, hinside]

theorem polynomial_width (bank : Fin 4) (lane : Fin 14) :
    26 ≤ (polynomial bank lane).width := by
  unfold polynomial
  split <;> simp_all

/-- Every selected tap and each of its three parallel offsets lies in the register. -/
theorem polynomial_taps (bank : Fin 4) (lane : Fin 14) :
    (polynomial bank lane).tap2 + 3 < (polynomial bank lane).width ∧
    (polynomial bank lane).tap3 + 3 < (polynomial bank lane).width := by
  have hb : bank.val = 0 ∨ bank.val = 1 ∨ bank.val = 2 ∨ bank.val = 3 := by
    have h := bank.isLt
    omega
  by_cases hl : lane.val < 7 <;> rcases hb with h | h | h | h <;> simp [polynomial, h, hl]

/-- Concat receives a3,a2,a1,a0, so a0 is the least-significant output bit. -/
def nibbleNat (p : Polynomial) (q : Word) : Nat :=
  (feedback p q 0).toNat + 2 * (feedback p q 1).toNat +
    4 * (feedback p q 2).toNat + 8 * (feedback p q 3).toNat

theorem bit_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem nibble_bound (p : Polynomial) (q : Word) : nibbleNat p q < 16 := by
  have h0 := bit_le_one (feedback p q 0)
  have h1 := bit_le_one (feedback p q 1)
  have h2 := bit_le_one (feedback p q 2)
  have h3 := bit_le_one (feedback p q 3)
  unfold nibbleNat
  omega

def nibble (p : Polynomial) (q : Word) : Fin 16 :=
  ⟨nibbleNat p q, nibble_bound p q⟩

/-- The source adder tree has fourteen unsigned four-bit inputs. -/
abbrev Samples := Fin 14 → Fin 16

structure Groups where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def pair (x y : Fin 16) : Nat := (x.val + y.val) % 32

def saturatingPair (x y : Fin 16) : Nat := min (x.val + y.val) 31

/-- The first registered level is four groups; the final group has two inputs
and an explicit zero, and the third group contains the saved saturating adder. -/
def firstLevel (v : Samples) : Groups :=
  ⟨(pair (v 0) (v 1) + pair (v 2) (v 3)) % 64,
   (pair (v 4) (v 5) + pair (v 6) (v 7)) % 64,
   (pair (v 8) (v 9) + saturatingPair (v 10) (v 11)) % 64,
   (pair (v 12) (v 13) + 0) % 64⟩

def lastLevel (g : Groups) : Nat :=
  (((g.a + g.b) % 128) + ((g.c + g.d) % 128)) % 256

/-- Independent ungrouped sum, in public child order lfsr_1 through lfsr_14. -/
def total (v : Samples) : Nat :=
  (v 0).val + (v 1).val + (v 2).val + (v 3).val +
  (v 4).val + (v 5).val + (v 6).val + (v 7).val +
  (v 8).val + (v 9).val + (v 10).val + (v 11).val +
  (v 12).val + (v 13).val

theorem pair_exact (x y : Fin 16) : pair x y = x.val + y.val := by
  unfold pair
  apply Nat.mod_eq_of_lt
  have hx := x.isLt
  have hy := y.isLt
  omega

theorem saturation_inactive (x y : Fin 16) :
    saturatingPair x y = x.val + y.val := by
  apply Nat.min_eq_left
  have hx := x.isLt
  have hy := y.isLt
  omega

theorem firstLevel_exact (v : Samples) :
    firstLevel v = ⟨(v 0).val + (v 1).val + (v 2).val + (v 3).val,
      (v 4).val + (v 5).val + (v 6).val + (v 7).val,
      (v 8).val + (v 9).val + (v 10).val + (v 11).val,
      (v 12).val + (v 13).val⟩ := by
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  have h3 := (v 3).isLt
  have h4 := (v 4).isLt
  have h5 := (v 5).isLt
  have h6 := (v 6).isLt
  have h7 := (v 7).isLt
  have h8 := (v 8).isLt
  have h9 := (v 9).isLt
  have h10 := (v 10).isLt
  have h11 := (v 11).isLt
  have h12 := (v 12).isLt
  have h13 := (v 13).isLt
  simp only [firstLevel, pair_exact, saturation_inactive, Nat.add_zero]
  congr 1 <;> omega

theorem total_bound (v : Samples) : total v ≤ 210 := by
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  have h3 := (v 3).isLt
  have h4 := (v 4).isLt
  have h5 := (v 5).isLt
  have h6 := (v 6).isLt
  have h7 := (v 7).isLt
  have h8 := (v 8).isLt
  have h9 := (v 9).isLt
  have h10 := (v 10).isLt
  have h11 := (v 11).isLt
  have h12 := (v 12).isLt
  have h13 := (v 13).isLt
  unfold total
  omega

theorem tree_exact (v : Samples) : lastLevel (firstLevel v) = total v := by
  rw [firstLevel_exact]
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  have h3 := (v 3).isLt
  have h4 := (v 4).isLt
  have h5 := (v 5).isLt
  have h6 := (v 6).isLt
  have h7 := (v 7).isLt
  have h8 := (v 8).isLt
  have h9 := (v 9).isLt
  have h10 := (v 10).isLt
  have h11 := (v 11).isLt
  have h12 := (v 12).isLt
  have h13 := (v 13).isLt
  simp only [lastLevel, total]
  omega

structure TreeState where
  first : Option Groups
  last : Option Nat
  deriving DecidableEq

def treeInitial : TreeState := ⟨none, none⟩

def treeStep (s : TreeState) (v : Samples) : TreeState :=
  ⟨some (firstLevel v), s.first.map lastLevel⟩

def treeRun (input : Nat → Samples) : Nat → TreeState
  | 0 => treeInitial
  | t + 1 => treeStep (treeRun input t) (input t)

theorem tree_first (input : Nat → Samples) (t : Nat) :
    (treeRun input (t + 1)).first = some (firstLevel (input t)) := by rfl

theorem tree_latency (input : Nat → Samples) (t : Nat) :
    (treeRun input (t + 2)).last = some (total (input t)) := by
  simp [treeRun, treeStep, tree_exact]

def samples (seeds : Seeds) (t : Nat) (bank : Fin 4) : Samples :=
  fun lane => nibble (polynomial bank lane) (run (polynomial bank lane) (seeds bank lane) t)

/-- The saved signed-eight-bit subtracter removes 105. Its range theorem
below proves the represented subtraction cannot wrap for any reachable sum. -/
def centered (n : Nat) : Int := (n : Int) - 105

def output (seeds : Seeds) (t : Nat) (bank : Fin 4) : Option Int :=
  ((treeRun (fun k => samples seeds k bank) t).last).map centered

theorem output_startup (seeds : Seeds) (bank : Fin 4) :
    output seeds 0 bank = none ∧ output seeds 1 bank = none := by
  constructor <;> rfl

/-- Exact public noise observation for arbitrary resolved seeds and every clock. -/
theorem output_exact (seeds : Seeds) (bank : Fin 4) (t : Nat) :
    output seeds (t + 2) bank = some ((total (samples seeds t bank) : Int) - 105) := by
  simp [output, tree_latency, centered]

theorem centered_range (v : Samples) :
    -105 ≤ centered (total v) ∧ centered (total v) ≤ 105 := by
  have h := total_bound v
  unfold centered
  omega

/-- Useful operation needs no fairness assumption: every clock produces a
sample after two fill clocks, for all four banks and every seed configuration. -/
theorem productive (seeds : Seeds) (bank : Fin 4) (t : Nat) :
    ∃ y : Int, output seeds (t + 2) bank = some y ∧ -105 ≤ y ∧ y ≤ 105 := by
  refine ⟨centered (total (samples seeds t bank)), ?_, ?_⟩
  · exact output_exact seeds bank t
  · exact centered_range _

/-- All 56 child trajectories satisfy the independent register recurrence. -/
theorem all_children (seeds : Seeds) (bank : Fin 4) (lane : Fin 14) :
    Recurrence (polynomial bank lane) (seeds bank lane)
      (run (polynomial bank lane) (seeds bank lane)) := by
  apply run_recurrence
  have h := polynomial_width bank lane
  omega

def zeroSeed : Seed := fun _ => false

theorem initial_zero (p : Polynomial) : initial p zeroSeed = zeroSeed := by
  funext i
  simp [initial, zeroSeed]

theorem step_zero (p : Polynomial) : step p zeroSeed = zeroSeed := by
  funext i
  simp [step, feedback, zeroSeed]

theorem zero_absorbing (p : Polynomial) (t : Nat) : run p zeroSeed t = zeroSeed := by
  induction t with
  | zero => exact initial_zero p
  | succ t ih => simp [run, ih, step_zero]

/-- A nonzero entry at MATLAB seed(19) is never read by any saved register. -/
def ignoredBitSeed : Seed := fun i => decide (i = 18)

theorem ignored_seed_nonzero : ignoredBitSeed 18 = true := by decide

theorem ignored_seed_initial (p : Polynomial) : initial p ignoredBitSeed = zeroSeed := by
  funext i
  simp only [initial, ignoredBitSeed, zeroSeed]
  split
  · split <;> simp_all <;> omega
  · rfl

theorem ignored_seed_absorbing (p : Polynomial) (t : Nat) :
    run p ignoredBitSeed t = zeroSeed := by
  induction t with
  | zero => exact ignored_seed_initial p
  | succ t ih => simp [run, ih, step_zero]

/-- A zero-state word distinguishes the missing high seed bits from repaired
initialization; no statistical randomness premise is introduced. -/
theorem ignored_seed_output_zero (p : Polynomial) (t : Nat) :
    nibbleNat p (run p ignoredBitSeed t) = 0 := by
  rw [ignored_seed_absorbing]
  simp [nibbleNat, feedback, zeroSeed]

/-- The two saved polynomial classes differ observably on a one-hot state. -/
theorem polynomial_classes_distinct (bank : Fin 4) :
    feedback (polynomial bank 0) (fun i => decide (i = 2)) 0 = true ∧
    feedback (polynomial bank 7) (fun i => decide (i = 2)) 0 = false := by
  have hb : bank.val = 0 ∨ bank.val = 1 ∨ bank.val = 2 ∨ bank.val = 3 := by
    have h := bank.isLt
    omega
  rcases hb with h | h | h | h <;> simp [polynomial, h, feedback] <;> decide


/-- Exact saved seed vectors packed least-significant-first; all configured
bits are retained even though the source registers ignore positions 18 and up. -/
def defaultSeedWords : Array (Array Nat) :=
  #[#[46130456, 19949181, 65896106, 55119078, 50976845, 63406978, 46411921, 10074809, 37256222, 16334066, 789972, 43733357, 39432373, 4772271],
    #[87757876, 116272754, 80174228, 112198418, 43579488, 100028599, 86347943, 64277540, 91269068, 11761990, 5218031, 93844129, 60981229, 58623545],
    #[126396698, 171024592, 133254234, 75407546, 2013586, 190705716, 246843424, 199858802, 66079103, 6016830, 22953599, 32990856, 242914451, 140903956],
    #[175169374, 66303028, 298101784, 256883518, 308211583, 272047141, 321366180, 143951911, 174247813, 322672298, 241442423, 129752632, 409165725, 442426003]]

def defaultSeeds : Seeds :=
  fun bank lane i => (((defaultSeedWords.getD bank.val #[]).getD lane.val 0).testBit i)

/-- Each of the 56 saved defaults actually initializes a nonzero register word. -/
theorem default_nonzero : ∀ bank : Fin 4, ∀ lane : Fin 14,
    ∃ i : Fin 18, initial (polynomial bank lane) (defaultSeeds bank lane) i.val = true := by
  decide

end CasperLean.CorrelationControlBlock.Noise
