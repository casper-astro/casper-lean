import CasperLean.Core.Ports
import CasperLean.Blocks.U2nModel

namespace Casper.U2n

/-- Independent public address specification: a quarter turn of the previous
high two bits, concatenated with the CURRENT low nine bits. -/
def cosineAddress (previous current : Nat) : Nat :=
  ((previous % 2048 / 512 + 1) % 4) * 512 + current % 512

def radialIndex (c : Config) (word : Nat) : Nat :=
  word / 2 ^ (c.inputWidth - 11) % 2048

/-- Independent integer/word specification, with no interpreter or state call. -/
def productWordSpec (width r s : Nat) : Nat :=
  ((((r % 2 ^ width : Nat) : Int) *
    (if s % 256 < 128 then ((s % 256 : Nat) : Int)
     else ((s % 256 : Nat) : Int) - 256)) % (2 ^ (width + 8) : Int)).toNat

def radialSpec (c : Config) (images : Images) (input : Signal) (t : Nat) : Option Nat :=
  if t < 7 then some 0
  else (input (t-7)).map (fun w => radialRaw c.logWidth images.radial (radialIndex c w))

def sineSpec (images : Images) (input : Signal) (t : Nat) : Option Nat :=
  if t < 2 then some 0
  else if t < 3 then some (sineRaw images.sine 0)
  else (input (t-3)).map (fun w => sineRaw images.sine (w % 2048))

def cosineSpec (images : Images) (input : Signal) (t : Nat) : Option Nat :=
  if t < 2 then some 0
  else if t < 3 then (input (t-2)).map (fun w => sineRaw images.sine (w % 512))
  else (combine cosineAddress (input (t-3)) (input (t-2))).map (sineRaw images.sine)

/-- Complete startup/missing-value contract directly in terms of input clocks
and resolved table words, independent of eval, run, and register execution. -/
def rawSpec (c : Config) (images : Images) (input : Signal) (t : Nat) :
    Option Nat × Option Nat :=
  if t < 3 then (some 0, some 0)
  else (combine (productWordSpec c.logWidth) (radialSpec c images input (t-3))
      (sineSpec images input (t-3)),
    combine (productWordSpec c.logWidth) (radialSpec c images input (t-3))
      (cosineSpec images input (t-3)))

def specification (c : Config) (images : Images) (input : Signal) (t : Nat) :
    Option Word × Option Word :=
  ((rawSpec c images input t).1.map (fun w => ⟨w, c.logWidth+8, c.logBinaryPoint+7, true⟩),
   (rawSpec c images input t).2.map (fun w => ⟨w, c.logWidth+8, c.logBinaryPoint+7, true⟩))

theorem cosineAddress_lt (previous current : Nat) : cosineAddress previous current < 2048 := by
  unfold cosineAddress
  have hq := Nat.mod_lt (previous % 2048 / 512 + 1) (by decide : 0 < 4)
  have hr := Nat.mod_lt current (by decide : 0 < 512)
  omega

theorem phase_bit_identity (previous current : Nat) :
    (((previous % 2048 / 1024 % 2 % 2 + previous % 2048 / 512 % 2 % 2) % 2) * 2 +
      (1 - previous % 2048 / 512 % 2 % 2) % 2) * 512 +
      (current % 2048 % 512) % 512 = cosineAddress previous current := by
  unfold cosineAddress
  omega

theorem phase_cosine_contract (c : Config) (images : Images) (input : Signal) (t : Nat) :
    eval c images input phaseCos t =
      if t = 0 then (input 0).map (fun w => w % 512)
      else combine cosineAddress (input (t-1)) (input t) := by
  cases t with
  | zero =>
    cases h : input 0 <;>
      simp [phaseCos, phaseXor, phaseInv, low9, bottom, eval, delaySignal, combine, h,
        Nat.mod_mod_of_dvd _ (by decide : 512 ∣ 2048)]
  | succ t =>
    cases hprev : input t <;> cases hnow : input (t+1) <;>
      simp [phaseCos, phaseXor, phaseInv, low9, bit10, bit9, bottom, eval,
        delaySignal, combine, hprev, hnow, phase_bit_identity] <;>
      (unfold cosineAddress; omega)

theorem radial_contract (c : Config) (images : Images) (input : Signal) (t : Nat) :
    eval c images input radialDelay t = radialSpec c images input t := by
  change delaySignal 1 (delaySignal 6 _) t = _
  rw [← delaySignal_add]
  simp [radialSpec, radialIndex, top, eval, delaySignal, Option.map_map, Function.comp_def]

theorem sine_contract (c : Config) (images : Images) (input : Signal) (t : Nat) :
    eval c images input sineDelay t = sineSpec images input t := by
  cases t with
  | zero => simp [sineDelay, eval, delaySignal, sineSpec]
  | succ t =>
    cases t with
    | zero => simp [sineDelay, sineRamA, eval, delaySignal, sineSpec]
    | succ t =>
      cases t with
      | zero => simp [sineDelay, sineRamA, phaseSin, eval, delaySignal, sineSpec]
      | succ t =>
        simp [sineDelay, sineRamA, phaseSin, bottom, eval, delaySignal, sineSpec,
          Option.map_map, Function.comp_def]

theorem cosine_contract (c : Config) (images : Images) (input : Signal) (t : Nat) :
    eval c images input cosineDelay t = cosineSpec images input t := by
  cases t with
  | zero => simp [cosineDelay, eval, delaySignal, cosineSpec]
  | succ t =>
    cases t with
    | zero => simp [cosineDelay, sineRamB, eval, delaySignal, cosineSpec]
    | succ t =>
      simp only [cosineDelay, sineRamB, eval, delaySignal,
        show ¬ t + 1 + 1 < 1 by omega, if_false,
        show t+1+1-1=t+1 by omega, show ¬ t+1<1 by omega,
        show t+1-1=t by omega]
      rw [phase_cosine_contract]
      cases t with
      | zero => simp [cosineSpec, Option.map_map, Function.comp_def]
      | succ t => simp [cosineSpec]

/-- Principal executable-to-independent-contract result. Every configuration,
every resolved image, every optional history and every natural clock. -/
theorem complete_contract (c : Config) (images : Images) (input : Signal) (t : Nat) :
    output c images input t = specification c images input t := by
  unfold output specification rawSpec
  by_cases ht : t < 3
  · simp [n1, n2, eval, delaySignal, ht, pack]
  · simp only [n1, n2, eval, delaySignal, if_neg ht]
    rw [radial_contract, sine_contract, cosine_contract]
    rfl

theorem run_contract (c : Config) (images : Images) (input : Signal) (horizon : Nat) :
    run c images input horizon =
      #[Array.ofFn (fun t : Fin (horizon+1) => (specification c images input t).1),
        Array.ofFn (fun t : Fin (horizon+1) => (specification c images input t).2)] := by
  simp [run, complete_contract]

/-- The filled output makes the unequal source-event offsets explicit. -/
theorem filled_contract (c : Config) (images : Images) (input : Signal) (t : Nat) :
    rawSpec c images input (t+10) =
      (combine (productWordSpec c.logWidth)
        ((input t).map (fun w => radialRaw c.logWidth images.radial (radialIndex c w)))
        ((input (t+4)).map (fun w => sineRaw images.sine (w % 2048))),
       combine (productWordSpec c.logWidth)
        ((input t).map (fun w => radialRaw c.logWidth images.radial (radialIndex c w)))
        ((combine cosineAddress (input (t+4)) (input (t+5))).map (sineRaw images.sine))) := by
  simp [rawSpec, radialSpec, sineSpec, cosineSpec, show ¬ t + 10 < 3 by omega,
    show ¬ t + 7 < 3 by omega]

theorem event_identity (t : Nat) :
    origins n1 (t+10) = [t, t+4] ∧
    origins n2 (t+10) = [t, t+4, t+4, t+4, t+5] := by
  simp [n1, n2, origins, radialDelay, radialRom, top, sineDelay, sineRamA,
    cosineDelay, sineRamB, phaseSin, phaseCos, phaseXor, phaseInv, bit10, bit9, low9, bottom]

/-- Per-role event clocks are injective and strictly ordered. The three uses of
the older cosine event correspond to two XOR inputs and the inverter input. -/
theorem event_order (i j : Nat) (h : i < j) :
    i+10 < j+10 ∧ i+4 < j+4 ∧ i+5 < j+5 := by omega

theorem event_no_duplication (i j : Nat) :
    (i+10=j+10 ↔ i=j) ∧ (i+4=j+4 ↔ i=j) ∧ (i+5=j+5 ↔ i=j) := by omega

/-- Every represented primitive is causal. This gives arbitrary-length prefix
consistency rather than a fixed finite collection of test traces. -/
theorem eval_prefix (c : Config) (images : Images) (x y : Signal) (e : Expr) (t : Nat)
    (h : ∀ k, k ≤ t → x k = y k) : eval c images x e t = eval c images y e t := by
  induction e generalizing t with
  | input => exact h t (by omega)
  | constant w => rfl
  | slice lo bits a ih => simp only [eval, ih t h]
  | top a ih => simp only [eval, ih t h]
  | radial a ih => simp only [eval, ih t h]
  | sine a ih => simp only [eval, ih t h]
  | xor1 a b iha ihb => simp only [eval, iha t h, ihb t h]
  | invert1 a ih => simp only [eval, ih t h]
  | concat bits a b iha ihb => simp only [eval, iha t h, ihb t h]
  | multiply a b iha ihb => simp only [eval, iha t h, ihb t h]
  | delay d a ih =>
    simp only [eval, delaySignal]
    split_ifs with ht
    · rfl
    · exact ih (t-d) (fun k hk => h k (by omega))

theorem output_prefix (c : Config) (images : Images) (x y : Signal) (t : Nat)
    (h : ∀ k, k ≤ t → x k = y k) : output c images x t = output c images y t := by
  simp only [output, eval_prefix c images x y n1 t h, eval_prefix c images x y n2 t h]

/-- Missing samples are never interpreted as hold enables. A total input service
stream gives a present word at every primitive and every output, unboundedly. -/
theorem eval_present (c : Config) (images : Images) (input : Signal)
    (h : ∀ t, ∃ w, input t = some w) (e : Expr) (t : Nat) :
    ∃ w, eval c images input e t = some w := by
  induction e generalizing t with
  | input => exact h t
  | constant w => exact ⟨w, rfl⟩
  | slice lo bits a ih | top a ih | radial a ih | sine a ih | invert1 a ih =>
    obtain ⟨w, hw⟩ := ih t
    simp [eval, hw]
  | xor1 a b iha ihb | concat bits a b iha ihb | multiply a b iha ihb =>
    obtain ⟨u, hu⟩ := iha t
    obtain ⟨v, hv⟩ := ihb t
    simp [eval, hu, hv, combine]
  | delay d a ih =>
    by_cases ht : t < d
    · exact ⟨0, by simp [eval, delaySignal, ht]⟩
    · obtain ⟨w, hw⟩ := ih (t-d)
      exact ⟨w, by simp [eval, delaySignal, ht, hw]⟩

theorem output_progress (c : Config) (images : Images) (input : Signal)
    (h : ∀ t, ∃ w, input t = some w) (t : Nat) :
    ∃ a b, output c images input t = (some a, some b) := by
  obtain ⟨a, ha⟩ := eval_present c images input h n1 t
  obtain ⟨b, hb⟩ := eval_present c images input h n2 t
  exact ⟨pack c a, pack c b, by simp [output, ha, hb]⟩

theorem delayed_product_bound (c : Config) (images : Images) (input : Signal)
    (a b : Expr) (d t raw : Nat)
    (h : eval c images input (.delay d (.multiply a b)) t = some raw) :
    raw < 2 ^ (c.logWidth+8) := by
  by_cases ht : t < d
  · have hz : raw = 0 := by simpa [eval, delaySignal, ht] using h.symm
    subst raw
    exact Nat.two_pow_pos _
  · change (if t < d then some 0 else combine (fullProduct c.logWidth)
      (eval c images input a (t-d)) (eval c images input b (t-d))) = some raw at h
    rw [if_neg ht] at h
    cases ha : eval c images input a (t-d) with
    | none => simp [ha, combine] at h
    | some x =>
      cases hb : eval c images input b (t-d) with
      | none => simp [ha, hb, combine] at h
      | some y =>
        have he : fullProduct c.logWidth x y = raw := by simpa [ha, hb, combine] using h
        rw [← he]
        exact fullProduct_lt _ _ _

/-- Every present public output is canonical in the advertised signed width. -/
theorem public_words_fit (c : Config) (images : Images) (input : Signal)
    (t : Nat) (word : Word) :
    ((output c images input t).1 = some word ∨
     (output c images input t).2 = some word) →
      word.width = c.logWidth+8 ∧ word.binaryPoint = c.logBinaryPoint+7 ∧
      word.signed = true ∧ word.raw < 2 ^ word.width := by
  intro h
  rcases h with h | h
  · change (eval c images input n1 t).map (pack c) = some word at h
    cases he : eval c images input n1 t with
    | none => simp [he] at h
    | some raw =>
      have hw : pack c raw = word := by simpa [he] using h
      subst word
      exact ⟨rfl, rfl, rfl, delayed_product_bound c images input radialDelay sineDelay 3 t raw he⟩
  · change (eval c images input n2 t).map (pack c) = some word at h
    cases he : eval c images input n2 t with
    | none => simp [he] at h
    | some raw =>
      have hw : pack c raw = word := by simpa [he] using h
      subst word
      exact ⟨rfl, rfl, rfl, delayed_product_bound c images input radialDelay cosineDelay 3 t raw he⟩

theorem input_overlap_11 (word : Nat) :
    word / 2 ^ (11-11) % 2048 = word % 2048 := by simp

theorem discarded_middle_bit :
    (2048 : Nat) / 2 ^ (32-11) % 2048 = 0 ∧ (2048 : Nat) % 2048 = 0 := by decide

/-- A concrete low-bit-bypass counterexample independent of coefficient values. -/
theorem cosine_bypass_counterexample :
    cosineAddress 256 384 = 896 ∧ cosineAddress 256 256 = 768 ∧
    cosineAddress 256 384 ≠ cosineAddress 256 256 := by decide

theorem unequal_event_counterexample :
    origins n1 10 = [0, 4] ∧ origins n2 10 = [0, 4, 4, 4, 5] ∧
    origins n1 10 ≠ [0, 0] := by
  refine ⟨(event_identity 0).1, (event_identity 0).2, ?_⟩
  rw [(event_identity 0).1]
  decide

end Casper.U2n

namespace Casper.U2n
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  single (if c.inputSigned then signedTy c.inputWidth c.inputBinaryPoint
    else unsignedTy c.inputWidth c.inputBinaryPoint)

def outputs (c : Config) : Ports :=
  bus (Fin 2) (signedTy (c.logWidth + 8) (c.logBinaryPoint + 7))

def pins (c : Config) (x : Stream (inputs c)) : Signal :=
  fun t => some ((x t).data ()).toNat

/-- The first of the two n1 origins is the radial sample shared with n2.
The later angular sample can be present alone during pipeline fill. -/
def radialClock (t : Nat) : Option Nat :=
  match origins n1 t with
  | [r, _] => some r
  | _ => none

def frame (c : Config) (pulse : Bool) (y : Option Word × Option Word) : PortFrame (outputs c) :=
  ⟨fun i => BitVec.ofNat _ (((if i.val = 0 then y.1 else y.2).map Word.raw).getD 0), pulse⟩

def block (c : Config) (images : Images) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (((radialClock t).map (pulses x)).getD false)
    (output c images (pins c x) t)⟩

theorem spec (c : Config) (images : Images) :
    Spec (block c images) (fun x t => frame c (shift 10 false (pulses x) t)
      (specification c images (pins c x) t)) := by
  intro x
  funext t
  have ht : radialClock t = if 10 ≤ t then some (t - 10) else none := by
    by_cases h : 10 ≤ t
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 10 := ⟨t - 10, by omega⟩
      simp [radialClock, (event_identity k).1]
    · interval_cases t <;> rfl
  simp only [block, complete_contract, ht, shift]
  split <;> rfl

theorem sync (c : Config) (images : Images) : SyncContract (block c images) 10 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c images x]
  funext t
  exact Bool.true_and _

end Simulink
end Casper.U2n
