import CasperLean.Core.Ports
import CasperLean.Blocks.XpsAdcConv

namespace CasperLean.XpsAdcConv

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simpa only [Nat.pow_succ] using Nat.mul_pos ih (by decide : 0 < 2)

theorem run_eq_publicSpec (c : Config) (u : Input c) :
    run c u = publicSpec c u := by
  rw [run_eq_composed]
  by_cases h : u.val < 2 ^ c.inputPred <;>
    simp [publicSpec, inputHalf, outputHalf, inputWord, msb, lowSlice,
      invert1, concat, reinterpret, h, Nat.add_comm]

theorem output_metadata (c : Config) (u : Input c) :
    (run c u).width = c.outputPred + 1 ∧
    (run c u).signed = true ∧
    (run c u).binPoint = c.outputPred := by
  rw [run_eq_publicSpec]
  exact ⟨rfl, rfl, rfl⟩

theorem low_slice_bound (c : Config) (u : Input c) :
    (lowSlice c.outputPred (inputWord c u)).raw < outputHalf c := by
  exact Nat.mod_lt _ (pow2_pos _)

theorem msb_is_bit (c : Config) (u : Input c) :
    (msb (inputWord c u)).raw = 0 ∨
    (msb (inputWord c u)).raw = 1 := by
  unfold msb inputWord
  split <;> simp

theorem inverter_complements_msb (c : Config) (u : Input c) :
    (invert1 (msb (inputWord c u))).raw + (msb (inputWord c u)).raw = 1 := by
  rcases msb_is_bit c u with h | h <;> simp [invert1, h]

theorem output_raw_bound (c : Config) (u : Input c) :
    (run c u).raw < 2 ^ (c.outputPred + 1) := by
  have hlo : u.val % outputHalf c < outputHalf c := Nat.mod_lt _ (pow2_pos _)
  rw [run_eq_publicSpec]
  change (if u.val < inputHalf c then outputHalf c + u.val % outputHalf c
    else u.val % outputHalf c) < 2 ^ (c.outputPred + 1)
  have hp : 2 ^ (c.outputPred + 1) = outputHalf c + outputHalf c := by
    simp [outputHalf, Nat.pow_succ, Nat.mul_two]
  rw [hp]
  split <;> omega

theorem numerical_contract (c : Config) (u : Input c) :
    signedNumerator (run c u) = publicNumerator c u := by
  have hlo : u.val % 2 ^ c.outputPred < 2 ^ c.outputPred :=
    Nat.mod_lt _ (pow2_pos _)
  have hnot : ¬(2 ^ c.outputPred + u.val % 2 ^ c.outputPred <
      2 ^ c.outputPred) := by omega
  rw [run_eq_publicSpec]
  by_cases h : u.val < inputHalf c <;>
    simp [signedNumerator, publicSpec, publicNumerator, outputHalf,
      h, hnot, hlo, Nat.pow_succ] <;> omega

theorem output_range (c : Config) (u : Input c) :
    -Int.ofNat (outputHalf c) ≤ signedNumerator (run c u) ∧
    signedNumerator (run c u) < Int.ofNat (outputHalf c) := by
  have hlo : u.val % outputHalf c < outputHalf c := Nat.mod_lt _ (pow2_pos _)
  rw [numerical_contract]
  unfold publicNumerator
  change -(outputHalf c : Int) ≤
      ((u.val % outputHalf c : Nat) : Int) -
        (if u.val < inputHalf c then (outputHalf c : Int) else 0) ∧
    ((u.val % outputHalf c : Nat) : Int) -
        (if u.val < inputHalf c then (outputHalf c : Int) else 0) <
      (outputHalf c : Int)
  split <;> omega

theorem scaled_contract (c : Config) (u : Input c) :
    (signedNumerator (run c u), 2 ^ (run c u).binPoint) =
      (publicNumerator c u, outputHalf c) := by
  rw [numerical_contract, run_eq_publicSpec]
  rfl

theorem matching_width_contract (c : Config) (u : Input c)
    (h : c.inputPred = c.outputPred) :
    signedNumerator (run c u) = Int.ofNat u.val - Int.ofNat (outputHalf c) := by
  rw [numerical_contract]
  have hupper : 2 ^ (c.inputPred + 1) ≤ outputHalf c + outputHalf c := by
    simp [h, outputHalf, Nat.pow_succ, Nat.mul_two]
  have hu2 : u.val < outputHalf c + outputHalf c :=
    Nat.lt_of_lt_of_le u.isLt hupper
  have hh : inputHalf c = outputHalf c := by simp [inputHalf, outputHalf, h]
  unfold publicNumerator
  rw [hh]
  by_cases hs : u.val < outputHalf c
  · rw [if_pos hs, Nat.mod_eq_of_lt hs]
  · have hle : outputHalf c ≤ u.val := by omega
    have hsub : u.val - outputHalf c < outputHalf c := by omega
    have hm : u.val % outputHalf c = u.val - outputHalf c := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub]
    rw [if_neg hs, hm]
    change ((u.val - outputHalf c : Nat) : Int) - 0 =
      (u.val : Int) - (outputHalf c : Int)
    omega

theorem full_contract (c : Config) (u : Input c) :
    run c u = publicSpec c u ∧
    signedNumerator (run c u) = publicNumerator c u ∧
    (run c u).raw < 2 ^ (c.outputPred + 1) ∧
    (run c u).width = c.outputPred + 1 ∧
    (run c u).signed = true ∧
    (run c u).binPoint = c.outputPred ∧
    -Int.ofNat (outputHalf c) ≤ signedNumerator (run c u) ∧
    signedNumerator (run c u) < Int.ofNat (outputHalf c) := by
  exact ⟨run_eq_publicSpec c u, numerical_contract c u, output_raw_bound c u,
    (output_metadata c u).1, (output_metadata c u).2.1,
    (output_metadata c u).2.2, (output_range c u).1, (output_range c u).2⟩

end CasperLean.XpsAdcConv

namespace CasperLean.XpsAdcConv
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports := single (unsignedTy (c.inputPred + 1))
def outputs (c : Config) : Ports := single (signedTy (c.outputPred + 1) c.outputPred)

def word (c : Config) (x : PortFrame (inputs c)) : Input c :=
  ⟨(x.data ()).toNat, (x.data ()).isLt⟩

def frame (c : Config) (v : Word) (pulse : Bool) : PortFrame (outputs c) :=
  ⟨fun _ => BitVec.ofNat _ v.raw, pulse⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (run c (word c (x t))) (x t).sync⟩

theorem spec (c : Config) :
    Spec (block c) (fun x t => frame c (publicSpec c (word c (x t))) (x t).sync) := by
  intro x
  funext t
  exact congrArg (fun v => frame c v (x t).sync) (full_contract c (word c (x t))).1

theorem sync (c : Config) : SyncContract (block c) 0 :=
  ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end CasperLean.XpsAdcConv
