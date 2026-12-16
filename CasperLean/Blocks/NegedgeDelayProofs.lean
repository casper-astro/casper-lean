import CasperLean.Blocks.NegedgeDelay
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks.NegedgeDelay
open Casper.HW Casper.HW.Netlist Casper.Fixed

@[simp] theorem bit_type (b : Bool) : (bit b).ty = boolTy := rfl
@[simp] theorem low_bit (b : Bool) : low (bit b) = b := by cases b <;> rfl
@[simp] theorem bit_injective (a b : Bool) : bit a = bit b ↔ a=b := by
  cases a <;> cases b <;> decide

theorem structure_complete (w : ℕ) (raw : ℤ) :
    (drawing w raw).blocks.length = 10 ∧ (drawing w raw).wires.length = 13 ∧
    ((drawing w raw).blocks.map Prod.fst).Nodup := by
  refine ⟨rfl,rfl,?_⟩
  simp [drawing]

theorem public_ports (w : ℕ) (raw : ℤ) :
    ((drawing w raw).blocks.filterMap fun (n,p) => match p with
      | .inport k => some (n,k) | _ => none) = [(.inp,1)] ∧
    ((drawing w raw).blocks.filterMap fun (n,p) => match p with
      | .outport k => some (n,k) | _ => none) = [(.out,1)] := by
  exact ⟨rfl,rfl⟩

theorem parent_wiring (w : ℕ) (raw : ℤ) :
    (drawing w raw).driver .counter 1 = some (.edge,1) ∧
    (drawing w raw).driver .counter 2 = some (.rel,1) ∧
    (drawing w raw).driver .rel 1 = some (.counter,1) ∧
    (drawing w raw).driver .rel 2 = some (.constant,1) ∧
    (drawing w raw).driver .delay 1 = some (.inp,1) ∧
    (drawing w raw).driver .gate 1 = some (.inp,1) ∧
    (drawing w raw).driver .gate 2 = some (.delay,1) ∧
    (drawing w raw).driver .gate 3 = some (.rel,1) ∧
    (drawing w raw).driver .out 1 = some (.gate,1) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem parent_delay_primitive (w : ℕ) (raw : ℤ) :
    (drawing w raw).prim .delay = some (.delay 1 true) := rfl

theorem child_structure (w : ℕ) (raw : ℤ) :
    (drawing w raw).prim .childDelay = some (.delay 1 false) ∧
    (drawing w raw).prim .invert = some (.inverter 0) ∧
    (drawing w raw).prim .edge = some (.logical .and 2 0) ∧
    (drawing w raw).driver .childDelay 1 = some (.inp,1) ∧
    (drawing w raw).driver .invert 1 = some (.inp,1) ∧
    (drawing w raw).driver .edge 1 = some (.invert,1) ∧
    (drawing w raw).driver .edge 2 = some (.childDelay,1) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem limit_lt (w : ℕ) (raw : ℤ) : limit w raw < 2^w := by
  have hp : 0 < (2:ℕ)^w := pow_pos (by decide) _
  have hm := min_le_right raw.toNat (2^w-1)
  unfold limit
  omega

/-- Signed raw constants saturate to the unsigned range, including negatives. -/
theorem constant_value (w : ℕ) (raw : ℤ) :
    (constant w raw).evalComb [] = some ⟨{w:=w},limit w raw⟩ := by
  have hp : 0 < (2:ℕ)^w := pow_pos (by decide) _
  have hcast : ((2^w-1:ℕ):ℤ) = (2:ℤ)^w-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_pow]
    norm_num
  have hK : (limit w raw : ℤ) = min (max raw 0) ((2:ℤ)^w-1) := by
    have hnat : (raw.toNat:ℤ)=max raw 0 := by omega
    simp [limit,Nat.cast_min,hcast,hnat]
  have hfit : fit .saturate false w raw = (limit w raw:ℤ) := by
    simp only [fit,lo,hi,Bool.false_eq_true,↓reduceIte]
    rw [hK]
    have hpZ : (0:ℤ) < 2^w := by positivity
    omega
  have hk : (limit w raw:ℤ) < (2:ℤ)^w := by exact_mod_cast limit_lt w raw
  simp [constant,Prim.evalComb,hfit,toBits,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hk]

theorem eval_input (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing w raw).eval inp (f+1) t .inp 1 = inp 1 t :=
  (drawing w raw).eval_inport inp (by rfl) f t 1

theorem eval_constant (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing w raw).eval inp (f+1) t .constant 1 = some ⟨{w:=w},limit w raw⟩ := by
  rw [(drawing w raw).eval_constant inp (by rfl)]
  exact constant_value w raw

theorem eval_invert (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing w raw).eval inp (f+2) t .invert 1 =
      (inp 1 t).map fun x => ⟨x.ty,2^x.ty.w-1-x.bits⟩ := by
  rw [(drawing w raw).eval_unary0 inp (p := .inverter 0) (s := .inp) (q := 1)
    (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),eval_input]
  cases inp 1 t <;> rfl

theorem eval_childDelay (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing w raw).eval inp (f+2) t .childDelay 1 = previousWord (inp 1) t := by
  rw [(drawing w raw).eval_delay inp (L := 1) (r := false) (s := .inp) (q := 1)
    (by rfl) (by rfl),eval_input]
  by_cases h : t=0
  · simp [previousWord,h]
  · simp [previousWord,h,show 1≤t by omega,eval_input]

theorem eval_delay (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing w raw).eval inp (f+2) t .delay 1 = previousWord (inp 1) t := by
  rw [(drawing w raw).eval_delay inp (L := 1) (r := true) (s := .inp) (q := 1)
    (by rfl) (by rfl),eval_input]
  by_cases h : t=0
  · simp [previousWord,h]
  · simp [previousWord,h,show 1≤t by omega,eval_input]

/-- The actual flattened falling-edge child, on every optional word history. -/
theorem child_contract (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing w raw).eval inp (f+3) t .edge 1 = EdgeWordContract .falling true (inp 1) t := by
  rw [(drawing w raw).eval_binary0 inp (p := .logical .and 2 0)
    (s₁ := .invert) (q₁ := 1) (s₂ := .childDelay) (q₂ := 1)
    (by rfl) (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),
    eval_invert,eval_childDelay]
  cases hn : inp 1 t with
  | none => simp [hn,previousWord,EdgeWordContract]
  | some now =>
    by_cases hz : t=0
    · subst t
      simp [hn,previousWord,EdgeWordContract,Prim.evalComb,edgeWordValue,edgeWordPredicate]
    · cases hp : inp 1 (t-1) with
      | none => simp [hn,hz,hp,previousWord,EdgeWordContract]
      | some past =>
        simp [hn,hz,hp,previousWord,EdgeWordContract,Prim.evalComb,edgeWordValue,edgeWordPredicate]

theorem compare_primitive (w K c : ℕ) :
    (Prim.relational "a<=b" 0).evalComb [⟨{w:=w},c⟩,⟨{w:=w},K⟩] =
      some (bit (decide (c≤K))) := by
  simp [Prim.evalComb,bit,edgeBit,TV.val,ofBits]

theorem eval_compare (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (f t : ℕ)
    (q : Option ℕ)
    (hq : (drawing w raw).eval inp (f+1) t .counter 1 = q.map (fun c => ⟨{w:=w},c⟩)) :
    (drawing w raw).eval inp (f+2) t .rel 1 = q.map (fun c => bit (decide (c≤limit w raw))) := by
  rw [(drawing w raw).eval_binary0 inp (p := .relational "a<=b" 0)
    (s₁ := .counter) (q₁ := 1) (s₂ := .constant) (q₂ := 1)
    (by rfl) (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),hq,eval_constant]
  cases q <;> simp [compare_primitive]

/-- Exact finite-width transition, with reset priority over feedback enable. -/
theorem counter_primitive (w K : ℕ) (q : Option ℕ) (e : Option TV) :
    (counter w).stepState (q.map (fun c => ⟨{w:=w},c⟩))
      [e,q.map (fun c => bit (decide (c≤K)))] =
      (countNext w K q e).map (fun c => ⟨{w:=w},c⟩) := by
  cases q with
  | none => rfl
  | some c =>
    cases e with
    | none => simp [counter,Prim.stepState,countNext]
    | some e =>
      by_cases hr : e.bits%2=1 <;> by_cases hc : c≤K <;>
        simp [counter,Prim.stepState,countNext,low,bit,edgeBit,hr,hc]

theorem counter_transition (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (drawing w raw).eval inp (f+1) (t+1) .counter 1 =
      (counter w).stepState ((drawing w raw).eval inp f t .counter 1)
        [(drawing w raw).eval inp f t .edge 1,(drawing w raw).eval inp f t .rel 1] := by
  rw [(drawing w raw).eval_stateful inp (p := counter w) (by rfl) rfl rfl]
  simp [Netlist.inputs,counter,Prim.arity,drawing,Netlist.driver,List.range_succ]

theorem state_contract (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : 2*t+4≤f) :
    (drawing w raw).eval inp f t .counter 1 =
      (wordCount w raw (inp 1) t).map (fun c => ⟨{w:=w},c⟩) := by
  induction t generalizing f with
  | zero =>
    obtain ⟨g,rfl⟩ : ∃ g, f=g+1 := ⟨f-1,by omega⟩
    rw [(drawing w raw).eval_counter_zero inp (by rfl)]
    simp [counter,wordCount]
  | succ t ih =>
    obtain ⟨g,rfl⟩ : ∃ g, f=g+4 := ⟨f-4,by omega⟩
    rw [counter_transition,ih (g+3) (by omega)]
    have he := child_contract w raw inp g t
    have hc := eval_compare w raw inp (g+1) t (wordCount w raw (inp 1) t)
      (ih (g+2) (by omega))
    rw [he,hc,counter_primitive]
    rfl

theorem gate_primitive (K : ℕ) (q : Option ℕ) (now past : Option TV) :
    (do let now ← now; let past ← past; let c ← q
        (Prim.logical .or 3 0).evalComb [now,past,bit (decide (c≤K))]) =
      wordOutput K q now past := by
  cases now with
  | none => rfl
  | some now =>
    cases past with
    | none => rfl
    | some past =>
      cases q with
      | none => rfl
      | some c =>
        by_cases ht : past.ty=now.ty ∧ boolTy=now.ty
        · have hb : now.ty=boolTy := ht.2.symm
          by_cases hn : now.bits%2=1 <;> by_cases hp : past.bits%2=1 <;>
            by_cases hc : c≤K <;>
            simp [Prim.evalComb,wordOutput,ht,hb,bit,edgeBit,boolTy,low,hn,hp,hc]
        · have hne : ¬(past.ty = now.ty ∧ { w := 1, bool := true } = now.ty) := ht
          simp [Prim.evalComb,wordOutput,bit,edgeBit,boolTy,hne]

theorem eval_gate (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (f t : ℕ)
    (q : Option ℕ)
    (hq : (drawing w raw).eval inp (f+2) t .counter 1 = q.map (fun c => ⟨{w:=w},c⟩)) :
    (drawing w raw).eval inp (f+4) t .gate 1 =
      wordOutput (limit w raw) q (inp 1 t) (previousWord (inp 1) t) := by
  rw [(drawing w raw).eval_comb0 inp (p := .logical .or 3 0)
    (by rfl) rfl rfl rfl (by intro n h; cases h)]
  have hc := eval_compare w raw inp (f+1) t q hq
  have hi := eval_input w raw inp (f+2) t
  have hd := eval_delay w raw inp (f+1) t
  have hd1 : (drawing w raw).driver .gate 1 = some (.inp,1) := rfl
  have hd2 : (drawing w raw).driver .gate 2 = some (.delay,1) := rfl
  have hd3 : (drawing w raw).driver .gate 3 = some (.rel,1) := rfl
  simpa [Netlist.inputsAll,Prim.arity,List.range_succ,hd1,hd2,hd3,
    hi,hd,hc,Option.bind_assoc,Option.bind_map,Function.comp_def] using
    gate_primitive (limit w raw) q (inp 1 t) (previousWord (inp 1) t)

/-- Principal executable-to-independent contract for all widths, signed raw
constants, optional typed histories, clocks and sufficient fuel budgets. -/
theorem family_contract (w : ℕ) (raw : ℤ) (inp : ℕ → ℕ → Option TV) (t f : ℕ)
    (hf : fuel t≤f) :
    (drawing w raw).eval inp f t .out 1 = WordContract w raw (inp 1) t := by
  dsimp [fuel] at hf
  obtain ⟨g,rfl⟩ : ∃ g, f=g+5 := ⟨f-5,by omega⟩
  rw [(drawing w raw).eval_outport inp (n := 1) (s := .gate) (q := 1) (by rfl) (by rfl)]
  exact eval_gate w raw inp g t _ (state_contract w raw inp t (g+2) (by omega))

theorem execute_contract (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (t : ℕ) :
    execute w raw x t = WordContract w raw x t := by
  simpa [execute] using family_contract w raw (fun p u => if p=1 then x u else none)
    t (fuel t) (Nat.le_refl _)

theorem run_shape (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (T : ℕ) :
    (run w raw x T).size = 1 ∧ ((run w raw x T)[0]!).size = T+1 := by simp [run]

theorem run_contract (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (T t : ℕ) (ht : t≤T) :
    (((run w raw x T)[0]?.bind (·[t]?)).getD none) = WordContract w raw x t := by
  simp [run,show t<T+1 by omega,execute_contract]

end Casper.Blocks.NegedgeDelay

namespace Casper.Blocks.NegedgeDelay.Simulink
open Casper.Simulink Casper.HW

def inputs : Ports := noSync (single flagTy)
def outputs : Ports := noSync (single flagTy)

def encode (x : Stream inputs) (t : Nat) : Option TV := some ((x t).tv ())

def decode (y : Option TV) : PortFrame outputs :=
  ⟨fun _ => Bridge.unpack flagTy y, false⟩

/-- The falling-edge detector controls a counter, so its output is a level. -/
def block (w : Nat) (raw : Int) : SimulinkBlock inputs outputs :=
  ⟨fun x t => decode (execute w raw (encode x) t)⟩

theorem spec (w : Nat) (raw : Int) :
    Spec (block w raw) (fun x t => decode (WordContract w raw (encode x) t)) := by
  intro x
  funext t
  exact congrArg decode (execute_contract w raw (encode x) t)

end Casper.Blocks.NegedgeDelay.Simulink
