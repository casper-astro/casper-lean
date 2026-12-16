/- Independent value specification of every optional-word runner sample. -/
import CasperLean.Blocks.PosedgeRun
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem posedge_comb (now past : TV) :
    (Prim.logical .and 2 0).evalComb
      [⟨past.ty, 2^past.ty.w - 1 - past.bits⟩, now] =
      if now.ty = past.ty then some (posedgeWordValue now past) else none := by
  simp [Prim.evalComb,posedgeWordValue]

/-- Exact inverter child, including absence. -/
theorem posedge_inverter_complete (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) :
    (posedgeRunInvert ins T)[t]?.getD none =
      (PosedgeMemory (fun u => (ins[0]?.bind (·[u]?)).getD none) t).map
        (fun past => ⟨past.ty, 2^past.ty.w - 1 - past.bits⟩) := by
  have hd := posedge_memory_complete ins T t ht
  unfold posedgeRunInvert
  rw [run_sample_default]
  cases hm : PosedgeMemory (fun u => (ins[0]?.bind (·[u]?)).getD none) t <;>
    simp [runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
      hd,hm,Prim.evalComb]

/-- Independent closed form of every actual logical-node sample. No input
domain restriction, size positivity or fixed-type assumption is hidden here. -/
theorem posedgeRunStream_word (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) :
    (posedgeRunStream ins T)[t]?.getD none =
      PosedgeWordContract (fun u => (ins[0]?.bind (·[u]?)).getD none) t := by
  have hi := posedgeRunInput_sample ins T t ht
  have hv := posedge_inverter_complete ins T t ht
  unfold posedgeRunStream
  rw [run_sample_default]
  cases hn : (ins[0]?.bind (·[t]?)).getD none with
  | none =>
    simp [runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
      hi,hv,PosedgeMemory,PosedgeWordContract,hn]
  | some now =>
    by_cases hz : t = 0
    · subst t
      simp [runBlockStreams,Prim.stateful,Prim.latency,
        hi,hv,PosedgeMemory,PosedgeWordContract,hn]
      simpa using posedge_comb now {now with bits:=0}
    · cases hp : (ins[0]?.bind (·[t-1]?)).getD none <;>
        simp [runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
          hi,hv,PosedgeMemory,PosedgeWordContract,hn,hz,hp,posedge_comb]

/-- Complete contract for the optimized public runner, not only a reference
recurrence: every optional-word input array, horizon and in-horizon clock. -/
theorem posedge_word_complete (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) :
    ((posedge.run ins T)[0]?.bind (·[t]?)).getD none =
      PosedgeWordContract (fun u => (ins[0]?.bind (·[u]?)).getD none) t := by
  rw [posedge_run]
  simpa using posedgeRunStream_word ins T t ht

theorem posedgeRunStream_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (posedgeRunStream ins T).size = T + 1 := by
  simp [posedgeRunStream,runBlockStreams,Prim.stateful,Prim.latency]

/-- Exactly one output port and exactly T+1 samples, including absent samples. -/
theorem posedge_output_shape (ins : Array (Array (Option TV))) (T : ℕ) :
    (posedge.run ins T).size = 1 ∧
      ((posedge.run ins T)[0]?.getD #[]).size = T+1 := by
  simp [posedge_run,posedgeRunStream_size]

/-- Full array equality to the independent specification, with shape included. -/
theorem posedge_run_exact (ins : Array (Array (Option TV))) (T : ℕ) :
    posedge.run ins T =
      #[(List.range (T+1)).toArray.map
        (PosedgeWordContract (fun u => (ins[0]?.bind (·[u]?)).getD none))] := by
  have hs : posedgeRunStream ins T = (List.range (T+1)).toArray.map
      (PosedgeWordContract (fun u => (ins[0]?.bind (·[u]?)).getD none)) := by
    apply Array.ext
    · simp [posedgeRunStream_size]
    · intro i hi hj
      have ht : i ≤ T := by
        simp only [Array.size_map,List.size_toArray,List.length_range] at hj
        omega
      have h := posedgeRunStream_word ins T i ht
      simpa [Array.getElem?_eq_getElem hi,show i<T+1 by omega] using h
  rw [posedge_run,hs]

/-- Supplying longer prefixes cannot change any earlier output sample. -/
theorem posedge_prefix_consistent (a b : Array (Array (Option TV)))
    (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U)
    (hprefix : ∀ s ≤ t, (a[0]?.bind (·[s]?)).getD none =
      (b[0]?.bind (·[s]?)).getD none) :
    ((posedge.run a T)[0]?.bind (·[t]?)).getD none =
      ((posedge.run b U)[0]?.bind (·[t]?)).getD none := by
  rw [posedge_word_complete a T t ht,posedge_word_complete b U t hu]
  simp only [PosedgeWordContract,hprefix t (by omega),hprefix (t-1) (by omega)]

/-- The public pointwise API uses the same optimized runner and input port. -/
theorem posedge_out_word (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    posedge.out inp fuel 1 t = PosedgeWordContract (inp 1) t := by
  simpa [Netlist.out,posedge,PosedgeWordContract,show t-1<t+1 by omega] using
    (posedge_word_complete #[(List.range (t+1)).toArray.map (fun s => inp 1 s)]
      t t (Nat.le_refl t))

/-- Width-zero and noncanonical words remain in the total model contract;
Boolean legality is imposed only in the public Boolean corollary. -/
theorem posedge_word_zero_width (now past : TV) (hw : past.ty.w = 0) :
    posedgeWordValue now past = ⟨past.ty,0⟩ := by
  simp [posedgeWordValue,hw]

/-- Output metadata is exactly the predecessor metadata; the full contract
requires it to agree with the current sample before an output can be present. -/
theorem posedge_word_metadata (now past : TV) :
    (posedgeWordValue now past).ty = past.ty := rfl

private theorem posedge_bit_sum_bound (p : ℕ → Bool) (w : ℕ) :
    (List.range w).foldl (fun a i => a + if p i then 2^i else 0) 0 < 2^w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    rw [Nat.pow_succ]
    split <;> omega

/-- Every output of the word-level arithmetic fits the declared width, even
when the input TV values themselves were noncanonical. -/
theorem posedge_word_fits (now past : TV) :
    (posedgeWordValue now past).bits < 2^past.ty.w :=
  posedge_bit_sum_bound _ _

/-- Modeled delay startup requires only the current input, whose type is kept. -/
theorem posedge_memory_startup (x : ℕ → Option TV) :
    PosedgeMemory x 0 = (x 0).map (fun v => {v with bits := 0}) := by
  unfold PosedgeMemory
  cases x 0 <;> rfl

/-- Clock-by-clock state evolution: the prior input is stored without an
enable, while output observation retains the current-input gate. -/
theorem posedge_memory_succ (x : ℕ → Option TV) (t : ℕ) :
    PosedgeMemory x (t+1) = (x (t+1)).bind (fun _ => x t) := by
  simp [PosedgeMemory]

/-- Complete absence of the current sample always propagates. -/
theorem posedge_missing_current (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (h : inp 1 t = none) : posedge.out inp fuel 1 t = none := by
  rw [posedge_out_word]
  simp [PosedgeWordContract,h]

/-- Missing predecessors do not become an enable/stall or a retained state. -/
theorem posedge_missing_previous (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (ht : 0 < t) (h : inp 1 (t-1) = none) : posedge.out inp fuel 1 t = none := by
  rw [posedge_out_word]
  cases hn : inp 1 t <;> simp [PosedgeWordContract,hn,h,show t≠0 by omega]

/-- Type disagreement is an explicit modeled absence, not an implicit cast. -/
theorem posedge_type_mismatch (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (now past : TV) (ht : 0 < t) (hn : inp 1 t = some now)
    (hp : inp 1 (t-1) = some past) (hne : now.ty ≠ past.ty) :
    posedge.out inp fuel 1 t = none := by
  rw [posedge_out_word]
  simp [PosedgeWordContract,hn,hp,hne,show t≠0 by omega]

/-- Every present public output has the current input's metadata and fits its
width. This is a theorem about the runner output, not just the word formula. -/
theorem posedge_present_format (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (v : TV) (h : posedge.out inp fuel 1 t = some v) :
    ∃ now, inp 1 t = some now ∧ v.ty = now.ty ∧ v.bits < 2^v.ty.w := by
  rw [posedge_out_word] at h
  unfold PosedgeWordContract at h
  cases hn : inp 1 t with
  | none => simp [hn] at h
  | some now =>
    by_cases hz : t = 0
    · subst t
      have hv : posedgeWordValue now {now with bits:=0} = v := by
        simpa [hn] using h
      subst v
      exact ⟨now,rfl,rfl,posedge_word_fits now _⟩
    · cases hp : inp 1 (t-1) with
      | none => simp [hn,hz,hp] at h
      | some past =>
        by_cases hty : now.ty = past.ty
        · have hv : posedgeWordValue now past = v := by simpa [hn,hz,hp,hty] using h
          subst v
          exact ⟨now,rfl,hty.symm,posedge_word_fits now past⟩
        · simp [hn,hz,hp,hty] at h

/-- Exact four-case Boolean arithmetic is discharged from the independent
word formula. -/
theorem posedgeWordValue_boolean (now past : Bool) :
    posedgeWordValue (edgeBit now) (edgeBit past) =
      edgeBit (posedgeSpec now past) := by
  cases now <;> cases past <;> decide

theorem posedgeWordContract_boolean (x : ℕ → Bool) (t : ℕ) :
    PosedgeWordContract (fun u => some (edgeBit (x u))) t =
      some (edgeBit (posedgeSpec (x t) (posedgePrevious x t))) := by
  by_cases hz : t = 0
  · subst t
    cases h : x 0 <;> simp [PosedgeWordContract,posedgePrevious,posedgeWordValue,
      edgeBit,posedgeSpec,h]
  · have hty : (edgeBit (x t)).ty = (edgeBit (x (t-1))).ty := rfl
    simp [PosedgeWordContract,posedgePrevious,hz,hty,posedgeWordValue_boolean]

/-- Arbitrary Boolean histories, every cycle, no initial-low restriction, no
service/fairness assumptions: the pointwise Netlist.run API is exact. -/
theorem posedge_out_boolean (inp : ℕ → ℕ → Option TV) (x : ℕ → Bool)
    (hx : ∀ t, inp 1 t = some (edgeBit (x t))) (fuel t : ℕ) :
    posedge.out inp fuel 1 t =
      some (edgeBit (posedgeSpec (x t) (posedgePrevious x t))) := by
  rw [posedge_out_word]
  have h : inp 1 = fun u => some (edgeBit (x u)) := funext hx
  rw [h]
  exact posedgeWordContract_boolean x t

/-- Finite-prefix Boolean public contract. All clocks are quantified; the
input is not required to be low or absent at startup. -/
theorem posedge_boolean_complete (ins : Array (Array (Option TV))) (T t : ℕ)
    (x : ℕ → Bool) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (edgeBit (x s))) :
    ((posedge.run ins T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit (posedgeSpec (x t) (posedgePrevious x t))) := by
  rw [posedge_word_complete ins T t ht]
  have h := posedgeWordContract_boolean x t
  simpa only [PosedgeWordContract,hx t ht,hx (t-1) (by omega)] using h

end Casper.Blocks

namespace Casper.Blocks.Posedge.Simulink
open Casper.Simulink Casper.HW

def inputs (ty : Ty) : Ports := noSync (single ty)
def outputs (ty : Ty) : Ports := noSync (single ty)

def encode (ty : Ty) (x : Stream (inputs ty)) (t : Nat) : Bridge.Bank :=
  #[Bridge.history (fun k => (x k).tv ()) t]

def decode (ty : Ty) (v : Option TV) : PortFrame (outputs ty) :=
  ⟨fun _ => Bridge.unpack ty v, false⟩

def block (ty : Ty) : SimulinkBlock (inputs ty) (outputs ty) :=
  Bridge.lift (.ok posedge) (encode ty) (fun _ _ y => decode ty (y 0))

theorem spec (ty : Ty) :
    Spec (block ty) (fun x t => decode ty
      (PosedgeWordContract (Bridge.read (encode ty x t) 0) t)) := by
  intro x
  funext t
  exact congrArg (decode ty) (posedge_word_complete (encode ty x t) t t le_rfl)

end Casper.Blocks.Posedge.Simulink
