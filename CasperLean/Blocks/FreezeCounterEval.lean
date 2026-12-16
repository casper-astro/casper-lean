import CasperLean.Blocks.FreezeCounter
import CasperLean.Core.EvalLemmas
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks.FreezeCounter
open Casper.HW Casper.HW.Netlist

@[simp] theorem bit_type (b : Bool) : (bit b).ty = boolTy := rfl
@[simp] theorem low_bit (b : Bool) : low (bit b) = b := by cases b <;> rfl

theorem structure_complete (w : Nat) :
    (drawing w).blocks.length = 12 ∧ (drawing w).wires.length = 13 ∧
    ((drawing w).blocks.map Prod.fst).Nodup := by
  refine ⟨rfl, rfl, ?_⟩
  change [Node.en, Node.rst, Node.counter, Node.notReset, Node.notDone,
    Node.writeGate, Node.countGate, Node.addrSlice, Node.doneSlice,
    Node.addr, Node.we, Node.done].Nodup
  decide

/-- Exhaust the node type, check each SLX identity and rule out hidden
second drivers that a first-match lookup alone would miss. -/
theorem graph_inventory (w : Nat) :
    (∀ n : Node, n ∈ (drawing w).blocks.map Prod.fst) ∧
    ((drawing w).blocks.map fun b => (b.1, (drawing w).name b.1)) =
      [(.en,"en"), (.rst,"rst"), (.counter,"Counter3"),
       (.notReset,"Inverter"), (.notDone,"Inverter1"), (.writeGate,"Logical1"),
       (.countGate,"Logical5"), (.addrSlice,"enable"), (.doneSlice,"enable1"),
       (.addr,"addr"), (.we,"we"), (.done,"done")] ∧
    ((drawing w).wires.map fun e => (e.dst, e.dp)).Nodup := by
  refine ⟨?_, rfl, ?_⟩
  · intro n
    cases n <;> simp [drawing]
  · change [(Node.countGate,2), (.addr,1), (.counter,1), (.notReset,1),
      (.counter,2), (.writeGate,2), (.countGate,1), (.done,1), (.notDone,1),
      (.addrSlice,1), (.doneSlice,1), (.writeGate,1), (.we,1)].Nodup
    decide

/-- Constrain the shared encodings independently of both output contracts. -/
theorem io_encoding (w q : Nat) (b : Bool) (en rst : Nat → Bool) (p t : Nat) :
    capacity w = 2^w ∧
    word w q = ⟨⟨w, .unsigned, 0, false⟩, q⟩ ∧
    bit b = ⟨⟨1, .unsigned, 0, true⟩, b.toNat⟩ ∧
    inputs en rst p t = (match p with
      | 1 => some (bit (en t))
      | 2 => some (bit (rst t))
      | _ => none) := by
  refine ⟨rfl, rfl, by cases b <;> rfl, ?_⟩
  match p with
  | 0 | 1 | 2 | _ + 3 => rfl

theorem public_ports (w : Nat) :
    ((drawing w).blocks.filterMap fun (n,p) => match p with
      | .inport k => some (n,k) | _ => none) = [(.en,1),(.rst,2)] ∧
    ((drawing w).blocks.filterMap fun (n,p) => match p with
      | .outport k => some (n,k) | _ => none) = [(.addr,1),(.we,2),(.done,3)] := by
  exact ⟨rfl,rfl⟩

theorem primitive_parameters (w : Nat) :
    (drawing w).prim .counter = some (.counter {w := w+1, rst := true, en := true}) ∧
    (drawing w).prim .addrSlice = some (.sliceL w 0 false) ∧
    (drawing w).prim .doneSlice = some (.sliceU 1 0 true) ∧
    (drawing w).prim .notReset = some (.inverter 0) ∧
    (drawing w).prim .notDone = some (.inverter 0) ∧
    (drawing w).prim .writeGate = some (.logical .and 2 0) ∧
    (drawing w).prim .countGate = some (.logical .and 2 0) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem control_wiring (w : Nat) :
    (drawing w).driver .counter 1 = some (.rst,1) ∧
    (drawing w).driver .counter 2 = some (.countGate,1) ∧
    (drawing w).driver .countGate 1 = some (.en,1) ∧
    (drawing w).driver .countGate 2 = some (.notDone,1) ∧
    (drawing w).driver .notDone 1 = some (.doneSlice,1) ∧
    (drawing w).driver .doneSlice 1 = some (.counter,1) ∧
    (drawing w).driver .addrSlice 1 = some (.counter,1) ∧
    (drawing w).driver .writeGate 1 = some (.notReset,1) ∧
    (drawing w).driver .writeGate 2 = some (.countGate,1) ∧
    (drawing w).driver .notReset 1 = some (.rst,1) ∧
    (drawing w).driver .addr 1 = some (.addrSlice,1) ∧
    (drawing w).driver .we 1 = some (.writeGate,1) ∧
    (drawing w).driver .done 1 = some (.doneSlice,1) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resolve_complete (z : Int) :
    (z < 0 ∧ resolve z = .error "freeze_cntr: negative resolved width") ∨
    (0 ≤ z ∧ resolve z = .ok z.toNat ∧ (z.toNat : Int) = z) := by
  by_cases h : z < 0
  · exact Or.inl ⟨h, by simp [resolve,h]⟩
  · exact Or.inr ⟨by omega, by simp [resolve,h], Int.toNat_of_nonneg (by omega)⟩

theorem next_bound (w : Nat) (q : Option Nat) (e r : Option TV)
    (hq : ∀ n, q = some n → n ≤ capacity w) :
    ∀ n, next w q e r = some n → n ≤ capacity w := by
  intro n h
  cases q with
  | none => simp [next] at h
  | some q =>
    have hb := hq q rfl
    cases e with
    | none => simp [next] at h
    | some e =>
      cases r with
      | none => simp [next] at h
      | some r =>
        by_cases he : e.ty = boolTy
        · cases hr : low r with
          | true => simp [next,he,hr] at h; omega
          | false =>
            cases he' : low e with
            | false => simp [next,he,hr,he'] at h; omega
            | true =>
              by_cases inc : q < capacity w
              · simp [next,he,hr,he',inc] at h; omega
              · simp [next,he,hr,he',inc] at h; omega
        · simp [next,he] at h

theorem state_bound (w : Nat) (e r : Nat → Option TV) (t : Nat) :
    ∀ q, state w e r t = some q → q ≤ capacity w := by
  induction t with
  | zero => simp [state]
  | succ t ih => exact next_bound w _ _ _ ih

/-- Internal gate truth table, including malformed enable metadata. -/
def gate (w : Nat) (q : Option Nat) (e : Option TV) : Option TV := do
  let q ← q
  let e ← e
  if e.ty = boolTy then some (bit (low e && decide (q < capacity w))) else none

theorem slice_address (w q : Nat) :
    (Prim.sliceL w 0 false).evalComb [word (w+1) q] =
      some (word w (q % capacity w)) := by
  simp [Prim.evalComb,word,Prim.sliceTy,capacity]

theorem slice_done (w q : Nat) (hq : q ≤ capacity w) :
    (Prim.sliceU 1 0 true).evalComb [word (w+1) q] =
      some (bit (decide (capacity w ≤ q))) := by
  simp only [capacity] at hq
  by_cases h : q < 2^w
  · simp [Prim.evalComb,word,Prim.sliceTy,bit,boolTy,capacity,
      Nat.div_eq_of_lt h,show ¬ 2^w ≤ q by omega]
  · have heq : q = 2^w := by omega
    subst q
    simp [Prim.evalComb,word,Prim.sliceTy,bit,boolTy,capacity]

theorem inverter_bit (b : Bool) :
    (Prim.inverter 0).evalComb [bit b] = some (bit (!b)) := by
  cases b <;> rfl

theorem and_right_bit (e : TV) (b : Bool) :
    (Prim.logical .and 2 0).evalComb [e,bit b] =
      if e.ty = boolTy then some (bit (low e && b)) else none := by
  by_cases h : e.ty = boolTy
  · cases b <;> simp [Prim.evalComb,bit,boolTy,low,h]
  · simp [Prim.evalComb,bit,h,Ne.symm h]

theorem gate_primitive (w : Nat) (q : Option Nat) (e : Option TV)
    (hq : ∀ n, q = some n → n ≤ capacity w) :
    (do
      let e ← e
      let q ← q.map (word (w+1))
      let d ← (Prim.sliceU 1 0 true).evalComb [q]
      let nd ← (Prim.inverter 0).evalComb [d]
      (Prim.logical .and 2 0).evalComb [e,nd]) = gate w q e := by
  cases q with
  | none => cases e <;> rfl
  | some q =>
    cases e with
    | none => rfl
    | some e =>
      have hn : (!decide (capacity w ≤ q)) = decide (q < capacity w) := by
        by_cases h : q < capacity w
        · simp [h,show ¬ capacity w ≤ q by omega]
        · simp [h,show capacity w ≤ q by omega]
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,slice_done w q (hq q rfl),
        inverter_bit,and_right_bit]
      simp only [hn]
      simp [gate]

theorem counter_primitive (w : Nat) (q : Option Nat) (e r : Option TV)
    (hq : ∀ n, q = some n → n ≤ capacity w) :
    (Prim.counter (counterCfg w)).stepState (q.map (word (w+1)))
      [r,gate w q e] = (next w q e r).map (word (w+1)) := by
  cases q with
  | none => rfl
  | some q =>
    have hb := hq q rfl
    cases e with
    | none => cases r <;> simp [Prim.stepState,gate,next,counterCfg]
    | some e =>
      cases r with
      | none => simp [Prim.stepState,next,counterCfg]
      | some r =>
        by_cases he : e.ty = boolTy
        · by_cases hr : r.bits % 2 = 1
          · simp [Prim.stepState,gate,next,counterCfg,he,hr,low,word,bit,boolTy]
          · by_cases hg : e.bits % 2 = 1 ∧ q < capacity w
            · have hlt : q < capacity w := hg.2
              have hfit : q+1 < 2^(w+1) := by
                have hp : 0 < 2^w := Nat.two_pow_pos w
                simp only [capacity,pow_succ] at hlt ⊢
                omega
              simp [Prim.stepState,gate,next,counterCfg,he,hr,hg,low,word,bit,boolTy,
                Nat.mod_eq_of_lt hfit]
            · simp [Prim.stepState,gate,next,counterCfg,he,hr,hg,low,word,bit,boolTy]
        · simp [Prim.stepState,gate,next,counterCfg,he]

theorem write_primitive (w : Nat) (q : Option Nat) (e r : Option TV) :
    (do
      let r ← r
      let nr ← (Prim.inverter 0).evalComb [r]
      let g ← gate w q e
      (Prim.logical .and 2 0).evalComb [nr,g]) = write w q e r := by
  cases q with
  | none => cases r <;> rfl
  | some q =>
    cases e with
    | none => cases r <;> rfl
    | some e =>
      cases r with
      | none => rfl
      | some r =>
        by_cases he : e.ty = boolTy
        · by_cases hr : r.ty = boolTy
          · have hn : (1 - r.bits) % 2 = 1 ↔ r.bits = 0 := by omega
            by_cases hc : e.bits % 2 = 1 ∧ q < capacity w
            <;> simp [Prim.evalComb,gate,write,he,hr,bit,boolTy,low,hn,hc,
              Bool.and_assoc]
          · simp [Prim.evalComb,gate,write,he,hr,bit,Ne.symm hr]
        · simp [Prim.evalComb,gate,write,he]

theorem eval_en (w : Nat) (inp : Nat → Nat → Option TV) (f t : Nat) :
    (drawing w).eval inp (f+1) t .en 1 = inp 1 t :=
  (drawing w).eval_inport inp (by rfl) f t 1

theorem eval_rst (w : Nat) (inp : Nat → Nat → Option TV) (f t : Nat) :
    (drawing w).eval inp (f+1) t .rst 1 = inp 2 t :=
  (drawing w).eval_inport inp (by rfl) f t 1

theorem eval_notReset (w : Nat) (inp : Nat → Nat → Option TV) (f t : Nat) :
    (drawing w).eval inp (f+2) t .notReset 1 =
      (do let r ← inp 2 t; (Prim.inverter 0).evalComb [r]) := by
  rw [(drawing w).eval_unary0 inp (p := .inverter 0) (s := .rst) (q := 1)
    (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),eval_rst]
  rfl

theorem eval_countGate (w : Nat) (inp : Nat → Nat → Option TV) (f t : Nat)
    (q : Option Nat) (hq : ∀ n, q = some n → n ≤ capacity w)
    (hc : (drawing w).eval inp (f+1) t .counter 1 = q.map (word (w+1))) :
    (drawing w).eval inp (f+4) t .countGate 1 = gate w q (inp 1 t) := by
  rw [(drawing w).eval_binary0 inp (p := .logical .and 2 0)
    (s₁ := .en) (q₁ := 1) (s₂ := .notDone) (q₂ := 1)
    (by rfl) (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),eval_en]
  rw [(drawing w).eval_unary0 inp (p := .inverter 0) (s := .doneSlice) (q := 1)
    (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h)]
  rw [(drawing w).eval_unary0 inp (p := .sliceU 1 0 true) (s := .counter) (q := 1)
    (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),hc]
  simpa only [Option.bind_eq_bind,Option.bind_assoc] using gate_primitive w q (inp 1 t) hq

theorem counter_transition (w : Nat) (inp : Nat → Nat → Option TV) (f t : Nat) :
    (drawing w).eval inp (f+1) (t+1) .counter 1 =
      (Prim.counter (counterCfg w)).stepState ((drawing w).eval inp f t .counter 1)
        [(drawing w).eval inp f t .rst 1,(drawing w).eval inp f t .countGate 1] := by
  rw [(drawing w).eval_stateful inp (p := .counter (counterCfg w)) (by rfl) rfl rfl]
  simp [Netlist.inputs,Prim.arity,counterCfg,drawing,Netlist.driver,List.range_succ]

/-- No presence, Boolean-input, or child-correctness hypothesis is needed. -/
theorem state_contract (w : Nat) (inp : Nat → Nat → Option TV) (t f : Nat)
    (hf : 4*t+1 ≤ f) :
    (drawing w).eval inp f t .counter 1 =
      (state w (inp 1) (inp 2) t).map (word (w+1)) := by
  induction t generalizing f with
  | zero =>
    obtain ⟨g,rfl⟩ : ∃ g, f=g+1 := ⟨f-1,by omega⟩
    rw [(drawing w).eval_counter_zero inp (c := counterCfg w) (by rfl)]
    simp [state,counterCfg,word]
  | succ t ih =>
    obtain ⟨g,rfl⟩ : ∃ g, f=g+5 := ⟨f-5,by omega⟩
    rw [counter_transition,ih (g+4) (by omega),eval_rst]
    rw [eval_countGate w inp g t _ (state_bound w _ _ t) (ih (g+1) (by omega))]
    rw [counter_primitive w _ _ _ (state_bound w _ _ t)]
    rfl

theorem address_contract (w : Nat) (inp : Nat → Nat → Option TV) (t f : Nat)
    (hf : 4*t+3 ≤ f) :
    (drawing w).eval inp f t .addr 1 = address w (state w (inp 1) (inp 2) t) := by
  obtain ⟨g,rfl⟩ : ∃ g, f=g+3 := ⟨f-3,by omega⟩
  rw [(drawing w).eval_outport inp (n := 1) (s := .addrSlice) (q := 1)
    (by rfl) (by rfl)]
  rw [(drawing w).eval_unary0 inp (p := .sliceL w 0 false) (s := .counter) (q := 1)
    (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),
    state_contract w inp t (g+1) (by omega)]
  cases state w (inp 1) (inp 2) t <;> simp [address,slice_address]

theorem done_contract (w : Nat) (inp : Nat → Nat → Option TV) (t f : Nat)
    (hf : 4*t+3 ≤ f) :
    (drawing w).eval inp f t .done 1 = finished w (state w (inp 1) (inp 2) t) := by
  obtain ⟨g,rfl⟩ : ∃ g, f=g+3 := ⟨f-3,by omega⟩
  rw [(drawing w).eval_outport inp (n := 3) (s := .doneSlice) (q := 1)
    (by rfl) (by rfl)]
  rw [(drawing w).eval_unary0 inp (p := .sliceU 1 0 true) (s := .counter) (q := 1)
    (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),
    state_contract w inp t (g+1) (by omega)]
  cases hq : state w (inp 1) (inp 2) t with
  | none => rfl
  | some q => simpa [finished] using slice_done w q (state_bound w _ _ t q hq)

theorem write_contract (w : Nat) (inp : Nat → Nat → Option TV) (t f : Nat)
    (hf : 4*t+6 ≤ f) :
    (drawing w).eval inp f t .we 1 =
      write w (state w (inp 1) (inp 2) t) (inp 1 t) (inp 2 t) := by
  obtain ⟨g,rfl⟩ : ∃ g, f=g+6 := ⟨f-6,by omega⟩
  rw [(drawing w).eval_outport inp (n := 2) (s := .writeGate) (q := 1)
    (by rfl) (by rfl)]
  rw [(drawing w).eval_binary0 inp (p := .logical .and 2 0)
    (s₁ := .notReset) (q₁ := 1) (s₂ := .countGate) (q₂ := 1)
    (by rfl) (by rfl) (by rfl) rfl rfl rfl rfl (by intro n h; cases h),
    eval_notReset w inp (g+2) t]
  rw [eval_countGate w inp g t _ (state_bound w _ _ t)
    (state_contract w inp t (g+1) (by omega))]
  simpa only [Option.bind_eq_bind,Option.bind_assoc] using write_primitive w (state w (inp 1) (inp 2) t)
    (inp 1 t) (inp 2 t)

/-- Principal total contract: every optional typed history, every natural width,
every clock and every public port. No environmental premise is assumed. -/
theorem execute_contract (w : Nat) (inp : Nat → Nat → Option TV) (port t : Nat) :
    execute w inp port t = Contract w (inp 1) (inp 2) port t := by
  match port with
  | 0 => rfl
  | 1 => exact address_contract w inp t (fuel t) (by unfold fuel; omega)
  | 2 => exact write_contract w inp t (fuel t) (by unfold fuel; omega)
  | 3 => exact done_contract w inp t (fuel t) (by unfold fuel; omega)
  | _ + 4 => rfl

theorem run_shape (w : Nat) (inp : Nat → Nat → Option TV) (T : Nat) :
    (run w inp T).size = 3 ∧ ∀ p < 3, ((run w inp T)[p]!).size = T+1 := by
  constructor
  · simp [run]
  · intro p hp
    have hsize : p < (run w inp T).size := by simpa [run] using hp
    rw [getElem!_pos (run w inp T) p hsize]
    simp [run]

theorem run_contract (w : Nat) (inp : Nat → Nat → Option TV) (T p t : Nat)
    (hp : p < 3) (ht : t ≤ T) :
    (((run w inp T)[p]?.bind (·[t]?)).getD none) =
      Contract w (inp 1) (inp 2) (p+1) t := by
  simp [run,hp,show t<T+1 by omega,execute_contract]

theorem prefix_consistency (w : Nat) (inp : Nat → Nat → Option TV) (T U p t : Nat)
    (hp : p < 3) (ht : t ≤ T) (hTU : T ≤ U) :
    (((run w inp T)[p]?.bind (·[t]?)).getD none) =
    (((run w inp U)[p]?.bind (·[t]?)).getD none) := by
  rw [run_contract w inp T p t hp ht,run_contract w inp U p t hp (by omega)]

end Casper.Blocks.FreezeCounter

namespace Casper.Blocks.FreezeCounter.Simulink
open Casper.Simulink Casper.HW

inductive Control | en | rst
inductive Output | addr | we | done

def inputs : Ports := noSync (bus Control flagTy)
def outputs (w : Nat) : Ports :=
  ⟨Output, fun pin => match pin with
    | .addr => unsignedTy w
    | .we | .done => flagTy, false⟩

def encode (x : Stream inputs) (p t : Nat) : Option TV :=
  match p with
  | 1 => some ((x t).tv .en)
  | 2 => some ((x t).tv .rst)
  | _ => none

def port : Output → Nat
  | .addr => 1
  | .we => 2
  | .done => 3

def decode (w : Nat) (y : Nat → Option TV) : PortFrame (outputs w) :=
  ⟨fun i => Bridge.unpack ((outputs w).ty i) (y (port i)), false⟩

def block (w : Nat) : SimulinkBlock inputs (outputs w) :=
  ⟨fun x t => decode w (fun p => execute w (encode x) p t)⟩

theorem spec (w : Nat) :
    Spec (block w) (fun x t => decode w
      (fun p => Contract w (encode x 1) (encode x 2) p t)) := by
  intro x
  funext t
  exact congrArg (decode w) (funext fun p => execute_contract w (encode x) p t)

theorem resolved (z : Int) (hz : 0 ≤ z) : resolve z = .ok z.toNat :=
  ((resolve_complete z).resolve_left (fun h => (not_lt_of_ge hz) h.1)).2.1

end Casper.Blocks.FreezeCounter.Simulink
