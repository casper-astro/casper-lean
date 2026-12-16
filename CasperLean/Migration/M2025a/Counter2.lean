/- Represented actual2-bit sync/reset counter and its ordered bit-reversal wires.
Continuous clock/CE high is a theorem domain, not functional-enable substitution.
Raw HDL/Yosys and primitive interpretation remain external boundaries. -/
import CasperLean.Migration.M2025a.TwiddleArithmetic
import CasperLean.Blocks.CoeffGenStageSharedInputs
import CasperLean.FFT.FftBiplexEightResolvedStageGraph

namespace Casper.Migration.M2025a.Counter2
open Casper.Fixed Casper.Blocks Casper.FFT

structure Config where
  width : Nat
  init : Nat
  clock : Nat
  clockPositive : Bool
  enableSource : Nat
  enablePositive : Bool
  resetPositive : Bool
  resetValue : Nat
  resetAnd : Bool
  resetCESource : Nat
  resetSyncSource : Nat
  resetMuxA : Bool
  resetMuxB : Bool
  addASigned : Bool
  addBSigned : Bool
  addAWidth : Nat
  addBWidth : Nat
  addYWidth : Nat
  increment : Nat
  thetaBits : List Nat
  deriving DecidableEq, Repr

def canonical : Config :=
  ⟨2,0,0,true,0,true,true,0,true,0,0,false,true,false,false,2,2,2,1,[1,0]⟩

/-- Source0 is the actual named input; sources1/2 are constant low/high. -/
def control (source : Nat) (input : Bool) : Bool := if source=0 then input else source=2

def resetLevel (cfg : Config) (sync ce : Bool) : Bool :=
  let s := control cfg.resetSyncSource sync
  let r := if s then cfg.resetMuxB else cfg.resetMuxA
  let e := control cfg.resetCESource ce
  if cfg.resetAnd then e && r else e || r

def incremented (cfg : Config) (count : Nat) : Nat :=
  toBits cfg.addYWidth (ofBits cfg.addASigned cfg.addAWidth count +
    ofBits cfg.addBSigned cfg.addBWidth cfg.increment)

/-- Positive-edge SDFFE semantics with enable enclosing synchronous reset.
The retained raw reset cone includes CE itself; CE-high results below do not
claim equivalence to the source's optional functional async enable in all modes. -/
def run (cfg : Config) (sync ce : Nat → Bool) (rise : Nat → Nat → Bool) : Nat → Nat
  | 0 => cfg.init % 2^cfg.width
  | t+1 => if cfg.clockPositive && rise cfg.clock t &&
      (control cfg.enableSource (ce t) == cfg.enablePositive) then
    if (resetLevel cfg (sync t) (ce t) == cfg.resetPositive) then cfg.resetValue % 2^cfg.width
    else incremented cfg (run cfg sync ce rise t) % 2^cfg.width
  else run cfg sync ce rise t

/-- Bit0 is the low output bit; the list is the exact ordered input-bit map. -/
def thetaValue (cfg : Config) (sync ce : Nat → Bool) (rise : Nat → Nat → Bool) (t : Nat) : Nat :=
  ((cfg.thetaBits.zipIdx).map fun p => bitAt (run cfg sync ce rise t) p.1 * 2^p.2).sum

theorem incremented_canonical (n : Nat) : incremented canonical n = (n+1)%4 := by
  norm_num [incremented,canonical,ofBits,toBits]
  omega

theorem initial (sync ce : Nat → Bool) (rise : Nat → Nat → Bool) : run canonical sync ce rise 0=0 := by rfl

theorem recurrence (sync ce : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true) (t : Nat) :
    run canonical sync ce rise (t+1) = if sync t then 0 else (run canonical sync ce rise t+1)%4 := by
  simp only [run,canonical,clock0,ceHigh,control,resetLevel]
  cases h : sync t <;> simp [h,incremented,canonical,ofBits,toBits]
  omega

theorem bound (sync ce : Nat → Bool) (rise : Nat → Nat → Bool) (t : Nat) : run canonical sync ce rise t<4 := by
  induction t with
  | zero => norm_num [run,canonical]
  | succ t ih =>
    unfold run
    split
    · split
      · decide +kernel
      · exact Nat.mod_lt _ (by decide)
    · exact ih

theorem source_phase (sync ce en : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true) (t : Nat) :
    run canonical sync ce rise t = twiddleStageTwoPhase 2 false sync en t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [recurrence sync ce rise clock0 ceHigh t,twiddleStageTwoPhase,ih]; simp

def reverse2 (n : Fin 4) : Fin 4 :=
  ⟨bitAt n.val 1+2*bitAt n.val 0,by fin_cases n <;> decide +kernel⟩

theorem reverse2_source (n : Fin 4) : (reverse2 n).val = reverseBits 2 n.val := by
  fin_cases n <;> decide +kernel

theorem reverse2_table : (List.finRange 4).map (fun n => (reverse2 n).val) = [0,2,1,3] := by decide +kernel

def theta (sync ce : Nat → Bool) (rise : Nat → Nat → Bool) (t : Nat) : Fin 4 :=
  reverse2 ⟨run canonical sync ce rise t,bound sync ce rise t⟩

theorem thetaValue_canonical (sync ce : Nat → Bool) (rise : Nat → Nat → Bool) (t : Nat) :
    thetaValue canonical sync ce rise t = (theta sync ce rise t).val := by
  simp [thetaValue,canonical,theta,reverse2,Nat.mul_comm]

theorem theta_source (sync ce en : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true) (t : Nat) :
    (theta sync ce rise t).val = reverseBits 2 (twiddleStageTwoPhase 2 false sync en t) := by
  rw [theta,reverse2_source]
  change reverseBits 2 (run canonical sync ce rise t) = _
  rw [source_phase sync ce en rise clock0 ceHigh t]

/-- Connect to the existing source address function at its exact required mask.
The source's functional enable history remains arbitrary because async=false. -/
theorem address_source (c : CGTableContext) (hbits : c.plan.tableBits=2)
    (hstep : c.p.stepPeriod=0) (hasync : c.p.async=false) (horder : c.plan.inorder=true)
    (sync ce en : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true) (t : Nat) :
    (theta sync ce rise t).val = cgtAddressIndex c sync en t := by
  rw [theta_source sync ce en rise clock0 ceHigh t]
  simp only [cgtAddressIndex,horder,ite_true,cgBitRev_eq_reverseBits,cgtTableIndex,hbits,hstep,hasync,
    Nat.add_zero,pow_zero,Nat.div_one,Int.toNat_natCast]
  have hb : twiddleStageTwoPhase 2 false sync en t < 4 := by
    rw [←source_phase sync ce en rise clock0 ceHigh t]; exact bound sync ce rise t
  norm_num only [Nat.reducePow]
  rw [Nat.mod_eq_of_lt hb]

theorem reset_phase_zero (sync ce : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true) (s : Nat) (hs : sync s=true) :
    run canonical sync ce rise (s+1)=0 ∧ (theta sync ce rise (s+1)).val=0 := by
  have hr := recurrence sync ce rise clock0 ceHigh s
  simp only [hs,ite_true] at hr
  refine ⟨hr,?_⟩
  simp [theta,reverse2,hr,bitAt]

-- Executable semantic controls distinguish global CE from the old async flag,
-- and distinguish the state sampled on a reset cycle from its next state.
theorem global_CE_matters :
    run canonical (fun _ => false) (fun _ => false) (fun _ _ => true) 1=0 ∧
    twiddleStageTwoPhase 2 false (fun _ => false) (fun _ => false) 1=1 := by decide +kernel

theorem reset_cycle_boundary :
    run canonical (fun t => t==1) (fun _ => true) (fun _ _ => true) 1=1 ∧
    run canonical (fun t => t==1) (fun _ => true) (fun _ _ => true) 2=0 ∧
    (theta (fun t => t==1) (fun _ => true) (fun _ _ => true) 1).val=2 ∧
    (theta (fun t => t==1) (fun _ => true) (fun _ _ => true) 2).val=0 := by decide +kernel

#print axioms global_CE_matters
#print axioms reset_cycle_boundary
#print axioms recurrence
#print axioms source_phase
#print axioms reverse2_table
#print axioms address_source
#print axioms reset_phase_zero
end Casper.Migration.M2025a.Counter2
