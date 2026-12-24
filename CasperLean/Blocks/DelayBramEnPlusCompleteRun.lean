/- Exact optional semantics of the original seven-node executable graph. -/
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.DelayBramEnPlusCompleteModel

namespace Casper.Blocks.DelayBramEnPlusComplete
open Casper.HW Casper.HW.Netlist

/-- Actual child inputs in the original execution order. -/
def ramInputs (D : ℕ) (ins : Inputs) (T : ℕ) : Inputs :=
  #[bpeAt (bpeCount D ins T) T 0,
    bpeAt (bpeInput ins T 0) T 0,bpeAt (bpeInput ins T 1) T 0]

theorem input_lookup (ins : Inputs) (T k s : ℕ) (hs : s ≤ T) :
    (bpeAt (bpeInput ins T k) T 0).getD s none = sample ins k s := by
  rw [sample_eq]
  simp [bpeAt,bpeInput,runBlockStreams,Array.getD_eq_getD_getElem?,show s<T+1 by omega]

/-- Exact-natural counter output, ring range, terminal capacity, and two-bit width floor. -/
theorem counter_value (D : ℕ) (hD : 0 < D) (ins : Inputs) (T s : ℕ) (hs : s ≤ T) :
    (bpeAt (bpeCount D ins T) T 0).getD s none =
      some ⟨{w:=delayBramBitwidth D},address D ins s⟩ ∧
    address D ins s < D ∧
    D - 1 < 2 ^ delayBramBitwidth D ∧
    2 ≤ delayBramBitwidth D := by
  have hlim : D-1 < 2^delayBramBitwidth D := by
    have := delayBramBitwidth_fits D
    omega
  have hen : ∀ n ≤ T, countLimitedEnabled true
      #[bpeAt (bpeInput ins T 1) T 0] n = enabled ins n := by
    intro n hn
    cases h : sample ins 1 n <;>
      simp [countLimitedEnabled,input_lookup ins T 1 n hn,enabled,h]
  have hc := countLimitedState_enabled (delayBramBitwidth D) (D-1) T hlim
    #[bpeAt (bpeInput ins T 1) T 0] (enabled ins) hen s (by omega)
  refine ⟨?_, address_lt D hD ins s, hlim, bitwidth_ge_two D⟩
  simpa [bpeAt,bpeCount,delayBramEnPlusCounter,runBlockStreams,countLimitedSem_eq,
    Array.getD_eq_getD_getElem?,show s<T+1 by omega,show D-1+1=D by omega,address]
    using congrArg (fun n => some (⟨{w:=delayBramBitwidth D},n⟩ : TV)) hc

theorem ram_address (D : ℕ) (hD : 0 < D) (ins : Inputs) (T s : ℕ) (hs : s ≤ T) :
    spramInput (ramInputs D ins T) 0 s =
      some ⟨{w:=delayBramBitwidth D},address D ins s⟩ := by
  simpa [spramInput,ramInputs] using (counter_value D hD ins T s hs).1

theorem ram_data (D : ℕ) (ins : Inputs) (T s : ℕ) (hs : s ≤ T) :
    spramInput (ramInputs D ins T) 1 s = sample ins 0 s := by
  simpa [spramInput,ramInputs] using input_lookup ins T 0 s hs

theorem ram_write (D : ℕ) (ins : Inputs) (T s : ℕ) (hs : s ≤ T) :
    spramInput (ramInputs D ins T) 2 s = sample ins 1 s := by
  simpa [spramInput,ramInputs] using input_lookup ins T 1 s hs

theorem ram_type (D : ℕ) (ins : Inputs) (T : ℕ) :
    spramInitialTy (ramInputs D ins T) = bootTy ins := by
  cases h : sample ins 0 0 <;>
    simp [spramInitialTy,ram_data D ins T 0 (by omega),bootTy,h]

theorem memory_size (D : ℕ) (ins : Inputs) (T t : ℕ) :
    (spramState (2^delayBramBitwidth D) false (ramInputs D ins T) t).1.size =
      2^delayBramBitwidth D := by
  induction t with
  | zero => simp [spramState]
  | succ t ih =>
    rw [spramState]
    unfold spramAdvance spramEnabled
    cases ha : spramInput (ramInputs D ins T) 0 t <;>
      cases hd : spramInput (ramInputs D ins T) 1 t <;>
      cases hw : spramInput (ramInputs D ins T) 2 t <;>
      simp_all only [Bool.not_false,Bool.true_or,ite_true]
    split_ifs <;> simp_all

/-- Every physical memory location equals the payload selected by the independent
last-write event log. This discharges storage, missing data, wrap and stalls. -/
theorem memory_contract (D : ℕ) (hD : 0 < D) (ins : Inputs) (T t a : ℕ)
    (ht : t ≤ T+1) (ha : a < 2^delayBramBitwidth D) :
    (spramState (2^delayBramBitwidth D) false (ramInputs D ins T) t).1[a]! =
      cellValue D ins t a := by
  induction t with
  | zero => simp [spramState,cellValue,lastWrite,ha]
  | succ t ih =>
    have hs : t ≤ T := by omega
    have hadr : address D ins t < 2^delayBramBitwidth D :=
      lt_of_lt_of_le (address_lt D hD ins t) (delayBramBitwidth_fits D)
    rw [spramState,cellValue_step]
    simp only [spramAdvance,spramEnabled,ram_address D hD ins T t hs,ram_data D ins T t hs,
      ram_write D ins T t hs,Bool.not_false,Bool.true_or,ite_true]
    cases hd : sample ins 0 t <;> cases he : sample ins 1 t <;> simp only
    all_goals try exact ih (by omega)
    rename_i d e
    by_cases hw : e.bits = 0
    · simp [hw,ih (by omega)]
    · have hwrite : (e.bits != 0) = true := by simp [hw]
      simp only [hwrite,ne_eq,hw,not_false_eq_true,↓reduceIte,true_and]
      rw [Nat.mod_eq_of_lt hadr]
      by_cases heq : address D ins t = a
      · subst a
        rw [Array.getElem!_set!_self _ _ _ (by rw [memory_size]; exact hadr)]
        simp
      · rw [Array.getElem!_set!_ne _ _ _ _ heq]
        simp [heq,ih (by omega)]

/-- Current unpipelined old-word read, before the simultaneous write. -/
theorem read_contract (D : ℕ) (hD : 0 < D) (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    (spramState (2^delayBramBitwidth D) false (ramInputs D ins T) (t+1)).2 =
      (do
        let _ ← sample ins 0 t
        let _ ← sample ins 1 t
        pure (⟨bootTy ins,cellValue D ins t (address D ins t)⟩ : TV)) := by
  have hadr : address D ins t < 2^delayBramBitwidth D :=
    lt_of_lt_of_le (address_lt D hD ins t) (delayBramBitwidth_fits D)
  have hm := memory_contract D hD ins T t (address D ins t) (by omega) hadr
  rw [spramState]
  simp only [spramAdvance,spramEnabled,ram_address D hD ins T t ht,ram_data D ins T t ht,
    ram_write D ins T t ht,Bool.not_false,Bool.true_or,ite_true,ram_type]
  cases hd : sample ins 0 t <;> cases he : sample ins 1 t <;> simp only
  all_goals try rfl
  simpa [Array.getElem!_eq_getD,Nat.mod_eq_of_lt hadr] using
    (congrArg (fun n => some (⟨bootTy ins,n⟩ : TV)) hm)

/-- Every optional data output of the original RAM child, including startup. -/
theorem data_sample (D L : ℕ) (hD : 0 < D) (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    sample ((delayBramEnPlusDrawing D L).run ins T) 0 t = optionalDataSpec D L ins t := by
  rw [delayBramEnPlusDrawing_run]
  have hr := spramSem_no_en_trace_value (2^delayBramBitwidth D) L T t (ramInputs D ins T) ht
  have hdata : sample (bpeOutputs D L ins T) 0 t =
      ((spramSem (2^delayBramBitwidth D) L false (ramInputs D ins T) T)[0]?.bind (·[t]?)).getD none := by
    simp [sample,bpeOutputs,bpeAt,bpeRam,delayBramEnPlusRam,runBlockStreams,ramInputs,
      spramSem_trace,Array.getD_eq_getD_getElem?]
  rw [hdata,hr,ram_type]
  unfold optionalDataSpec
  split_ifs with hL
  · rfl
  · exact read_contract D hD ins T (t-L) (by omega)

/-- Every public validity word, including the core current-presence convention. -/
theorem valid_sample (D L : ℕ) (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    sample ((delayBramEnPlusDrawing D L).run ins T) 1 t = optionalValidSpec L ins t := by
  rw [delayBramEnPlusDrawing_run]
  have hnow : ((bpeAt (bpeInput ins T 1) T 0)[t]?).getD none = sample ins 1 t := by
    simpa only [Array.getD_eq_getD_getElem?] using input_lookup ins T 1 t ht
  have hpast : ((bpeAt (bpeInput ins T 1) T 0)[t-L]?).getD none =
      sample ins 1 (t-L) := by
    simpa only [Array.getD_eq_getD_getElem?] using
      input_lookup ins T 1 (t-L) (by omega)
  change ((List.range (T+1)).toArray.map (fun s => do
    let now ← ((bpeAt (bpeInput ins T 1) T 0)[s]?).getD none
    if L ≤ s then ((bpeAt (bpeInput ins T 1) T 0)[s-L]?).getD none
    else some {now with bits := 0})).getD t none = _
  simp [Array.getD_eq_getD_getElem?,show t<T+1 by omega,hnow,hpast,optionalValidSpec]

theorem output_shape (D L : ℕ) (ins : Inputs) (T : ℕ) :
    ((delayBramEnPlusDrawing D L).run ins T).size = 2 ∧
    ∀ j < 2, (((delayBramEnPlusDrawing D L).run ins T).getD j #[]).size = T+1 := by
  rw [delayBramEnPlusDrawing_run]
  constructor
  · rfl
  · intro j hj
    interval_cases j <;>
      simp [bpeOutputs,bpeAt,bpeRam,bpeValid,delayBramEnPlusRam,runBlockStreams,
        spramSem_trace,Array.getD_eq_getD_getElem?]

private theorem stream_of_samples (xs : Array (Option TV)) (T : ℕ)
    (f : ℕ → Option TV) (hsize : xs.size = T+1)
    (h : ∀ t ≤ T, xs.getD t none = f t) :
    xs = (List.range (T+1)).toArray.map f := by
  apply Array.ext
  · simp [hsize]
  · intro t ht ht'
    have hval := h t (by omega)
    simpa [Array.getD_eq_getD_getElem?,ht,show t<T+1 by omega] using hval

/-- Complete original Netlist.run contract for every positive ring depth,
every natural RAM latency, every horizon and every optional input array. -/
theorem run_contract (D L : ℕ) (hD : 0 < D) (ins : Inputs) (T : ℕ) :
    (delayBramEnPlusDrawing D L).run ins T = outputSpec D L ins T := by
  have hs := output_shape D L ins T
  rw [delayBramEnPlusDrawing_run] at hs ⊢
  change #[bpeAt (bpeRam D L ins T) T 0,bpeAt (bpeValid L ins T) T 0] = _
  have hd : bpeAt (bpeRam D L ins T) T 0 =
      (List.range (T+1)).toArray.map (optionalDataSpec D L ins) := by
    apply stream_of_samples
    · simpa [bpeOutputs] using hs.2 0 (by omega)
    · intro t ht
      have h := data_sample D L hD ins T t ht
      rw [delayBramEnPlusDrawing_run] at h
      simpa [sample,bpeOutputs] using h
  have hv : bpeAt (bpeValid L ins T) T 0 =
      (List.range (T+1)).toArray.map (optionalValidSpec L ins) := by
    apply stream_of_samples
    · simpa [bpeOutputs] using hs.2 1 (by omega)
    · intro t ht
      have h := valid_sample D L ins T t ht
      rw [delayBramEnPlusDrawing_run] at h
      simpa [sample,bpeOutputs] using h
  rw [hd,hv]
  rfl

end Casper.Blocks.DelayBramEnPlusComplete

namespace Casper.Blocks.DelayBramEnPlusComplete
namespace Simulink
open Casper.Simulink

open Casper.HW

def inputs (ty : Ty) : Ports := noSync (join (single ty) (single flagTy))
def outputs (ty : Ty) : Ports := noSync (join (single ty) (single flagTy))

variable (ty : Ty) (D L : Nat)

def encode (x : Stream (inputs ty)) (t : Nat) : Inputs :=
  #[Bridge.history (fun k => (x k).tv (.inl ())) t,
    Bridge.history (fun k => (x k).tv (.inr ())) t]

/-- Output 1 is the delayed write enable. It is a valid bit, independent of sync. -/
def decode (t : Nat) (ys : Inputs) : PortFrame (outputs ty) :=
  ⟨fun i => Bridge.unpack ((outputs ty).ty i)
    (sample ys (Sum.elim (fun _ => 0) (fun _ => 1) i) t), false⟩

def block : SimulinkBlock (inputs ty) (outputs ty) :=
  ⟨fun x t => decode ty t ((delayBramEnPlusDrawing D L).run (encode ty x t) t)⟩

theorem spec (hD : 0 < D) : Spec (block ty D L) (fun x t =>
    decode ty t (outputSpec D L (encode ty x t) t)) := by
  intro x
  funext t
  exact congrArg (decode ty t) (run_contract D L hD (encode ty x t) t)

end Simulink
end Casper.Blocks.DelayBramEnPlusComplete
