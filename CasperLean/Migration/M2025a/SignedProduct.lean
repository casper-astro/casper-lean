/- Word-level signed multiplier and captured positive-edge pipeline semantics.
The HDL/Yosys frontend and primitive interpretation remain explicit boundaries. -/
import CasperLean.Migration.M2025a.Stage3Packing
import CasperLean.Core.FixedProofs

namespace Casper.Migration.M2025a.SignedProduct
open Casper.Fixed

inductive Field | real | imaginary deriving DecidableEq, Repr

def select : Field → Fin (2^36) → Fin (2^18)
  | .real,w => ⟨Casper.field [18,18] w.val 0,by simpa using Casper.field_lt [18,18] w.val 0⟩
  | .imaginary,w => ⟨Casper.field [18,18] w.val 1,by simpa using Casper.field_lt [18,18] w.val 1⟩

structure Register where
  width : Nat
  init : Nat
  clock : Nat
  ce : Bool
  clockPositive : Bool
  enablePositive : Bool
  deriving DecidableEq, Repr

structure Config where
  aSigned : Bool
  bSigned : Bool
  aWidth : Nat
  bWidth : Nat
  yWidth : Nat
  aField : Field
  bField : Field
  stages : List Register
  deriving DecidableEq, Repr

def positiveRegister : Register := ⟨36,0,0,true,true,true⟩

def canonical (a b : Field) : Config := ⟨true,true,18,18,36,a,b,[positiveRegister,positiveRegister]⟩

/-- Only positive-edge register events are represented; negative clock polarity
returns none and cannot satisfy the captured canonical-configuration certificate. -/
def registersRun (input : Nat → Nat) (rise : Nat → Nat → Bool) : List Register → Nat → Option Nat
  | [], t => some (input t)
  | r::_, 0 => some (r.init % 2^r.width)
  | r::rs, t+1 => if !r.clockPositive then none else
      if (if r.enablePositive then r.ce else !r.ce) && rise r.clock t then
        (registersRun input rise rs t).map (· % 2^r.width)
      else registersRun input rise (r::rs) t
termination_by _stages t => t

def raw (cfg : Config) (a b : Fin (2^36)) : Nat :=
  toBits cfg.yWidth (ofBits cfg.aSigned cfg.aWidth (select cfg.aField a).val *
    ofBits cfg.bSigned cfg.bWidth (select cfg.bField b).val)

def run (cfg : Config) (a b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool) (t : Nat) : Option Nat :=
  registersRun (fun s => raw cfg (a s) (b s)) rise cfg.stages t

/-- Every signed18 product fits the captured signed36 output, including the
minimum signed operands. This derives the range instead of assuming no overflow. -/
theorem product_range (a b : Fin (2^18)) :
    -(2: Int)^35 ≤ ofBits true 18 a.val * ofBits true 18 b.val ∧
    ofBits true 18 a.val * ofBits true 18 b.val < (2:Int)^35 := by
  have ha := ofBits_signed_bounds 18 a.val (by decide) a.isLt
  have hb := ofBits_signed_bounds 18 b.val (by decide) b.isLt
  norm_num at ha hb
  have aa : |ofBits true 18 a.val| ≤ (131072:Int) := abs_le.mpr ⟨ha.1,by omega⟩
  have ab : |ofBits true 18 b.val| ≤ (131072:Int) := abs_le.mpr ⟨hb.1,by omega⟩
  have hp : |ofBits true 18 a.val * ofBits true 18 b.val| ≤ (131072:Int)*131072 := by
    rw [abs_mul]
    exact mul_le_mul aa ab (abs_nonneg _) (by decide)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hp
  norm_num at hlo hhi ⊢
  omega

theorem decode_product (a b : Fin (2^18)) :
    ofBits true 36 (toBits 36 (ofBits true 18 a.val * ofBits true 18 b.val)) =
      ofBits true 18 a.val * ofBits true 18 b.val :=
  ofBits_toBits_signed 36 _ (by decide) (product_range a b).1 (product_range a b).2

/-- Exact startup and two-clock raw word timing for arbitrary legal packed
coefficient/data histories. No pin-value or arithmetic-result premise occurs. -/
theorem canonical_run (af bf : Field) (a b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) :
    run (canonical af bf) a b rise t =
      some (if 2≤t then raw (canonical af bf) (a (t-2)) (b (t-2)) else 0) := by
  cases t with
  | zero => simp [run,canonical,positiveRegister,registersRun]
  | succ t =>
    cases t with
    | zero => simp [run,canonical,positiveRegister,registersRun,clock0]
    | succ t =>
      have hf := toBits_lt 36 (ofBits true 18 (select af (a t)).val * ofBits true 18 (select bf (b t)).val)
      simp [run,canonical,positiveRegister,registersRun,clock0,raw,
        show t+1+1-2=t by omega]
      simpa using hf

theorem canonical_decoded (af bf : Field) (a b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 2≤t) :
    ∃ word, run (canonical af bf) a b rise t = some word ∧
      ofBits true 36 word = ofBits true 18 (select af (a (t-2))).val *
        ofBits true 18 (select bf (b (t-2))).val := by
  refine ⟨raw (canonical af bf) (a (t-2)) (b (t-2)),?_,?_⟩
  · simp [canonical_run af bf a b rise clock0 t,ht]
  · exact decode_product _ _

#print axioms product_range
#print axioms canonical_run
#print axioms canonical_decoded
end Casper.Migration.M2025a.SignedProduct
