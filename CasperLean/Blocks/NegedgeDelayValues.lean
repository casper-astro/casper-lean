import CasperLean.Blocks.NegedgeDelayConfig
import CasperLean.Blocks.NegedgeDelaySpec

namespace Casper.Blocks.NegedgeDelay
open Casper.HW

theorem edge_boolean (x : ℕ → Bool) (t : ℕ) :
    EdgeWordContract .falling true (fun u => some (bit (x u))) t =
      some (bit (falling x t)) := by
  by_cases hz : t=0
  · subst t
    cases h : x 0 <;>
      simp [EdgeWordContract,edgeWordValue,edgeWordPredicate,bit,edgeBit,falling,previous,h]
  · cases hn : x t <;> cases hp : x (t-1) <;>
      simp [EdgeWordContract,edgeWordValue,edgeWordPredicate,bit,edgeBit,falling,previous,hz,hn,hp]

def decoded (x : ℕ → Option TV) (t : ℕ) : Bool :=
  ((EdgeWordContract .falling true x t).map low).getD false

def healthy (x : ℕ → Option TV) (t : ℕ) : Bool :=
  (List.range t).all fun u => (EdgeWordContract .falling true x u).isSome

theorem healthy_succ (x : ℕ → Option TV) (t : ℕ) :
    healthy x (t+1)=(healthy x t && (EdgeWordContract .falling true x t).isSome) := by
  simp [healthy,List.range_succ]

theorem healthy_iff (x : ℕ → Option TV) (t : ℕ) :
    healthy x t=true ↔ ∀ u, u<t → (EdgeWordContract .falling true x u).isSome=true := by
  simp [healthy,List.all_eq_true]

/-- Total optional-state characterization from the input history. Absence is
the repository's semantic convention; it is not a physical validity signal. -/
theorem optional_count (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (t : ℕ) :
    wordCount w raw x t =
      if healthy x t then some (count w (limit w raw) (decoded x) t) else none := by
  induction t with
  | zero => simp [wordCount,healthy,count]
  | succ t ih =>
    rw [wordCount,ih,healthy_succ]
    cases hh : healthy x t
    · simp [countNext]
    · simp only [↓reduceIte,Bool.true_and]
      cases he : EdgeWordContract .falling true x t with
      | none => simp [countNext,he]
      | some v => simp [countNext,count,decoded,he]

/-- Closed input-history state for the entire optional-word family. The branch
is exhaustive because constant saturation always yields K<2^w. -/
theorem optional_state_closed (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : 2*t+4≤f) :
    (drawing w raw).eval inp f t .counter 1 =
      if healthy (inp 1) t then
        some ⟨{w:=w},if limit w raw+1<2^w then
          min (age (decoded (inp 1)) t) (limit w raw+1)
          else age (decoded (inp 1)) t % 2^w⟩
      else none := by
  rw [state_contract w raw inp t f hf,optional_count,
    count_closed w (limit w raw) (decoded (inp 1)) t (limit_lt w raw)]
  cases healthy (inp 1) t <;> rfl

theorem missing_edge_poison (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (r t : ℕ)
    (hr : r<t) (he : EdgeWordContract .falling true x r=none) :
    wordCount w raw x t=none := by
  rw [optional_count]
  have hh : healthy x t=false := by
    cases h : healthy x t
    · rfl
    · have hu := (healthy_iff x t).mp h r hr
      simp [he] at hu
  simp [hh]

/-- Model absence persists through the strict three-input OR even if a later
input is high. It is not an enable stall or a resettable hardware X. -/
theorem missing_edge_output (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (r t : ℕ)
    (hr : r<t) (he : EdgeWordContract .falling true x r=none) : execute w raw x t=none := by
  rw [execute_contract]
  unfold WordContract
  rw [missing_edge_poison w raw x r t hr he]
  cases x t <;> cases previousWord x t <;> rfl

theorem boolean_count (w : ℕ) (raw : ℤ) (x : ℕ → Bool) (t : ℕ) :
    wordCount w raw (fun u => some (bit (x u))) t =
      some (count w (limit w raw) (falling x) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wordCount,ih,edge_boolean]
    simp [countNext,count]

theorem previous_boolean (x : ℕ → Bool) (t : ℕ) :
    previousWord (fun u => some (bit (x u))) t=some (bit (previous x t)) := by
  by_cases ht : t=0
  · subst t
    cases x 0 <;> rfl
  · simp [previousWord,previous,ht]

theorem output_boolean (K c : ℕ) (a b : Bool) :
    wordOutput K (some c) (some (bit a)) (some (bit b)) =
      some (bit (a || b || decide (c≤K))) := by
  simp [wordOutput]

/-- Arbitrary Boolean histories are productive at every clock, for every
resolved width/constant, including wrapping and zero-width configurations. -/
theorem boolean_contract (w : ℕ) (raw : ℤ) (x : ℕ → Bool) (t : ℕ) :
    execute w raw (fun u => some (bit (x u))) t =
      some (bit (level w (limit w raw) x t)) := by
  rw [execute_contract]
  unfold WordContract
  rw [boolean_count,previous_boolean,output_boolean]
  rfl

theorem boolean_run_contract (w : ℕ) (raw : ℤ) (x : ℕ → Bool) (T t : ℕ) (ht : t≤T) :
    (((run w raw (fun u => some (bit (x u))) T)[0]?.bind (·[t]?)).getD none) =
      some (bit (level w (limit w raw) x t)) := by
  simp [run,show t<T+1 by omega,boolean_contract]

theorem boolean_productive (w : ℕ) (raw : ℤ) (x : ℕ → Bool) (t : ℕ) :
    ∃ b, execute w raw (fun u => some (bit (x u))) t=some (bit b) :=
  ⟨_,boolean_contract w raw x t⟩

/-- Every present output is exactly one Boolean bit, with unsigned arithmetic,
binary point zero and canonical bits, even on noncanonical optional inputs. -/
theorem output_metadata (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (t : ℕ) (v : TV)
    (hv : execute w raw x t=some v) :
    v.ty=boolTy ∧ v.bits<2 ∧ (v.val=0 ∨ v.val=1) := by
  have metadata (b : Bool) :
      (bit b).ty=boolTy ∧ (bit b).bits<2 ∧ ((bit b).val=0 ∨ (bit b).val=1) := by
    cases b <;> decide
  rw [execute_contract] at hv
  unfold WordContract wordOutput at hv
  cases hn : x t <;> simp [hn] at hv
  cases hp : previousWord x t <;> simp [hp] at hv
  cases hq : wordCount w raw x t <;> simp [hq] at hv
  rw [← hv.2]
  exact metadata _

theorem edge_prefix (a b : ℕ → Option TV) (t : ℕ) (h : ∀ u, u≤t → a u=b u) :
    EdgeWordContract .falling true a t=EdgeWordContract .falling true b t := by
  simp [EdgeWordContract,h t (Nat.le_refl _),h (t-1) (by omega)]

theorem wordCount_prefix (w : ℕ) (raw : ℤ) (a b : ℕ → Option TV) (t : ℕ)
    (h : ∀ u, u<t → a u=b u) : wordCount w raw a t=wordCount w raw b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wordCount,wordCount,ih (by intro u hu; exact h u (by omega)),
      edge_prefix a b t (by intro u hu; exact h u (by omega))]

theorem input_prefix (w : ℕ) (raw : ℤ) (a b : ℕ → Option TV) (t : ℕ)
    (h : ∀ u, u≤t → a u=b u) : execute w raw a t=execute w raw b t := by
  rw [execute_contract,execute_contract]
  simp [WordContract,wordCount_prefix w raw a b t (by intro u hu; exact h u (by omega)),
    previousWord,h t (Nat.le_refl _),h (t-1) (by omega)]

theorem run_prefix (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (T U t : ℕ)
    (ht : t≤T) (hu : t≤U) :
    (((run w raw x T)[0]?.bind (·[t]?)).getD none) =
      (((run w raw x U)[0]?.bind (·[t]?)).getD none) := by
  rw [run_contract w raw x T t ht,run_contract w raw x U t hu]

theorem fuel_stable (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (t f g : ℕ)
    (hf : fuel t≤f) (hg : fuel t≤g) :
    (drawing w raw).eval inp f t .out 1=(drawing w raw).eval inp g t .out 1 := by
  rw [family_contract w raw inp t f hf,family_contract w raw inp t g hg]

end Casper.Blocks.NegedgeDelay
