import CasperLean.Blocks.BusRelationalProofs
import CasperLean.Blocks.BusDelayCompleteOptional
import CasperLean.Blocks.DelayEnableLemmas
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW

/-- Executable CE register with statically specified initial state. Unlike the
old data-inferred Delay callback, a missing comparison at t=0 does not change
the Boolean output register's static type. -/
def fixedEnRegisterSem (initial : Option TV) (ins : Array (Array (Option TV)))
    (T : ℕ) : Array (Array (Option TV)) :=
  #[((List.range (T+1)).foldl (fun (st : Option TV × Array (Option TV)) t =>
    (if delayEnEnabled ins t then delayEnInput ins 0 t else st.1,st.2.push st.1)) (initial,#[])).2]

def fixedEnPipelineSem (L : ℕ) (initial : Option TV)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  (List.range L).foldl (fun acc _ =>
    fixedEnRegisterSem initial #[acc.getD 0 #[],ins.getD 1 #[]] T) #[ins.getD 0 #[]]

private def fixedEnState (initial : Option TV) (ins : Array (Array (Option TV))) : ℕ → Option TV
  | 0 => initial
  | t+1 => if delayEnEnabled ins t then delayEnInput ins 0 t else fixedEnState initial ins t

private theorem fixed_fold_states {α : Type} (s : ℕ → α) (step : ℕ → α → α)
    (hs : ∀ t, step t (s t)=s (t+1)) (n : ℕ) :
    (List.range n).foldl (fun acc t => (step t acc.1,acc.2.push acc.1)) (s 0,#[]) =
      (s n,(List.range n).toArray.map s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,hs]
    congr 1
    apply Array.toList_inj.mp
    simp

private theorem fixedEnRegisterSem_eq (initial ins T) :
    fixedEnRegisterSem initial ins T =
      #[(List.range (T+1)).toArray.map (fixedEnState initial ins)] := by
  have h := fixed_fold_states (fixedEnState initial ins)
    (fun t st => if delayEnEnabled ins t then delayEnInput ins 0 t else st)
    (fun _ => rfl) (T+1)
  exact congrArg (fun p : Option TV × Array (Option TV) => #[p.2]) h

theorem fixedEnPipelineSem_succ (L initial ins T) :
    fixedEnPipelineSem (L+1) initial ins T =
      fixedEnRegisterSem initial #[(fixedEnPipelineSem L initial ins T).getD 0 #[],ins.getD 1 #[]] T := by
  simp [fixedEnPipelineSem,List.range_succ,List.foldl_append]

/-- Exact independent newest-event history, for arbitrary missing samples,
missing enables, type changes, horizons and initialization. -/
theorem fixedEnPipelineSem_serviced (L initial ins T) :
    ∀ t≤T, delayEnInput (fixedEnPipelineSem L initial ins T) 0 t =
      servicedOutput L initial (delayEnInput ins 0) (delayEnEnabled ins) t := by
  induction L with
  | zero => intro t _; rfl
  | succ L ih =>
    let child := #[(fixedEnPipelineSem L initial ins T).getD 0 #[],ins.getD 1 #[]]
    have hd : ∀ t≤T, delayEnInput child 0 t =
        servicedOutput L initial (delayEnInput ins 0) (delayEnEnabled ins) t := by
      intro t ht
      simpa [child,delayEnInput] using ih t ht
    have he : ∀ t, delayEnEnabled child t=delayEnEnabled ins t := by intro t; rfl
    have hs : ∀ t≤T, fixedEnState initial child t =
        servicedOutput (L+1) initial (delayEnInput ins 0) (delayEnEnabled ins) t := by
      intro t ht
      induction t with
      | zero => simp [fixedEnState,servicedOutput,admittedHistory]
      | succ t ih =>
        rw [fixedEnState,he,hd t (by omega),servicedOutput_succ_time]
        cases hen : delayEnEnabled ins t <;> simp [hen,ih (by omega)]
    intro t ht
    rw [fixedEnPipelineSem_succ,fixedEnRegisterSem_eq]
    change delayEnInput (#[(List.range (T+1)).toArray.map (fixedEnState initial child)]) 0 t = _
    simpa [delayEnInput,show t<T+1 by omega] using hs t ht

/-- The canonical Boolean comparison at the current cycle. Missing operands
remain missing; all six signed/fixed-point modes use the proved comparator. -/
def enabledRelationalCompare (r : BusRelation) (ins : Array (Array (Option TV))) (t : ℕ) : Option TV := do
  let x ← delayEnInput ins 0 t
  let y ← delayEnInput ins 1 t
  (Prim.relational r.mode 0).evalComb [x,y]

def enabledRelationalInputs (r : BusRelation) (ins : Array (Array (Option TV))) (T : ℕ) :=
  #[(List.range (T+1)).toArray.map (enabledRelationalCompare r ins), ins.getD 2 #[]]

def enabledRelationalSem (r : BusRelation) (L : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  fixedEnPipelineSem L (some ⟨{w:=1,bool:=true},0⟩) (enabledRelationalInputs r ins T) T

/-- Explicit category-1 shared-CE primitive model. The vendor CE/refinement
bridge is separate from this executable and its kernel-checked semantics. -/
def enabledRelational (r : BusRelation) (L : ℕ) : Prim :=
  .lib "xbsIndex_r4/Relational" [("mode",r.mode),("latency",toString L),("en","on")]
    3 1 (enabledRelationalSem r L)

private theorem servicedOutput_prefix {α : Type} (L : ℕ) (initial : α)
    (x y : ℕ → α) (en f : ℕ → Bool) (T : ℕ)
    (hx : ∀ s≤T,x s=y s) (he : ∀ s≤T,en s=f s) (t : ℕ) (ht : t≤T) :
    servicedOutput L initial x en t=servicedOutput L initial y f t := by
  induction t generalizing L with
  | zero => cases L <;> simp [servicedOutput,admittedHistory,hx 0 (by omega)]
  | succ t ih =>
    cases L with
    | zero => simpa [servicedOutput] using hx (t+1) ht
    | succ L =>
      rw [servicedOutput_succ_time,servicedOutput_succ_time,he t (by omega)]
      cases hf : f t <;> simp [hf,ih L (by omega),ih (L+1) (by omega)]

def enabledRelationalCE (ins : Array (Array (Option TV))) (t : ℕ) : Bool :=
  match delayEnInput ins 2 t with | some v => v.bits != 0 | none => false

/-- Full optional-value result, including explicit initialized Boolean registers
when t=0 operands are missing, and L=0 combinational comparison ignoring CE. -/
theorem enabledRelationalSem_serviced (r L ins T t) (ht : t≤T) :
    delayEnInput (enabledRelationalSem r L ins T) 0 t =
      servicedOutput L (some ⟨{w:=1,bool:=true},0⟩)
        (enabledRelationalCompare r ins) (enabledRelationalCE ins) t := by
  rw [enabledRelationalSem,fixedEnPipelineSem_serviced L _ _ T t ht]
  apply servicedOutput_prefix _ _ _ _ _ _ T _ _ t ht
  · intro s hs
    simp [enabledRelationalInputs,delayEnInput,show s<T+1 by omega]
  · intro s hs
    rfl

private theorem servicedOutput_boolean (L : ℕ) (x : ℕ → ℕ) (en : ℕ → Bool) (t : ℕ) :
    servicedOutput L (some (⟨{w:=1,bool:=true},0⟩ : TV))
      (fun s => some ⟨{w:=1,bool:=true},x s⟩) en t =
      some ⟨{w:=1,bool:=true},enabledPipeline L x en t⟩ := by
  induction t generalizing L with
  | zero => cases L <;> rfl
  | succ t ih =>
    cases L with
    | zero => rfl
    | succ L =>
      rw [servicedOutput_succ_time,enabledPipeline_succ_time]
      cases en t <;> simp [ih]

theorem enabledRelationalSem_value (r : BusRelation) (L : ℕ)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (x y : ℕ → TV) (en : ℕ → Bool)
    (hx : ∀ s≤T,delayEnInput ins 0 s=some (x s))
    (hy : ∀ s≤T,delayEnInput ins 1 s=some (y s))
    (he : ∀ s≤T,enabledRelationalCE ins s=en s) (ht : t≤T) :
    delayEnInput (enabledRelationalSem r L ins T) 0 t =
      some ⟨{w:=1,bool:=true},enabledPipeline L (fun s => r.bit (x s) (y s)) en t⟩ := by
  rw [enabledRelationalSem_serviced r L ins T t ht]
  have h := servicedOutput_prefix L (some (⟨{w:=1,bool:=true},0⟩ : TV))
    (enabledRelationalCompare r ins)
    (fun s => some (⟨{w:=1,bool:=true},r.bit (x s) (y s)⟩ : TV))
    (enabledRelationalCE ins) en T (by
      intro s hs
      simp [enabledRelationalCompare,hx s hs,hy s hs,BusRelation.evalComb]) he t ht
  exact h.trans (servicedOutput_boolean L _ en t)

theorem enabledRelationalSem_zero (r ins T t) (ht : t≤T) :
    delayEnInput (enabledRelationalSem r 0 ins T) 0 t=enabledRelationalCompare r ins t := by
  rw [enabledRelationalSem_serviced r 0 ins T t ht]
  rfl

theorem enabledRelationalSem_initial (r : BusRelation) (L : ℕ) (hL : 0<L) (ins T) :
    delayEnInput (enabledRelationalSem r L ins T) 0 0=some ⟨{w:=1,bool:=true},0⟩ := by
  rw [enabledRelationalSem_serviced r L ins T 0 (by omega)]
  simp [servicedOutput,admittedHistory,show L≠0 by omega]

theorem enabledRelationalSem_hold (r : BusRelation) (L : ℕ) (hL : 0<L)
    (ins T t) (ht : t+1≤T) (he : enabledRelationalCE ins t=false) :
    delayEnInput (enabledRelationalSem r L ins T) 0 (t+1)=
      delayEnInput (enabledRelationalSem r L ins T) 0 t := by
  rw [enabledRelationalSem_serviced r L ins T (t+1) ht,
    enabledRelationalSem_serviced r L ins T t (by omega)]
  cases L with
  | zero => omega
  | succ L => simp [servicedOutput_succ_time,he]

/-- Every admitted event is stored in newest-first order, including an admitted
missing comparison; it can never be silently replaced by a neighboring event. -/
theorem enabledRelationalSem_event_order (r : BusRelation) (L : ℕ) (hL : 0<L)
    (ins T t) (ht : t≤T) :
    delayEnInput (enabledRelationalSem r L ins T) 0 t =
      (admittedHistory (enabledRelationalCompare r ins) (enabledRelationalCE ins) t)[L-1]?.getD
        (some ⟨{w:=1,bool:=true},0⟩) := by
  rw [enabledRelationalSem_serviced r L ins T t ht]
  simp [servicedOutput,show L≠0 by omega]

/-- Canonical type, decoded value and bit bound under input-only presence.
Operand widths, types, signedness and BP may vary independently every cycle. -/
theorem enabledRelationalSem_boolean (r : BusRelation) (L : ℕ) (ins T t)
    (x y : ℕ → TV) (en : ℕ → Bool)
    (hx : ∀ s≤T,delayEnInput ins 0 s=some (x s))
    (hy : ∀ s≤T,delayEnInput ins 1 s=some (y s))
    (he : ∀ s≤T,enabledRelationalCE ins s=en s) (ht : t≤T) :
    ∃ v, delayEnInput (enabledRelationalSem r L ins T) 0 t=some v ∧
      v.ty={w:=1,bool:=true} ∧ v.bits<2 ∧ v.val=(v.bits:ℤ) := by
  refine ⟨_,enabledRelationalSem_value r L ins T t x y en hx hy he ht,rfl,?_,?_⟩
  · exact enabledPipeline_lt L _ en 2 (by omega) (fun s => r.bit_lt (x s) (y s)) t
  · simp [TV.val,Casper.Fixed.ofBits]

theorem enabledRelationalSem_always (r : BusRelation) (L : ℕ) (ins T t)
    (x y : ℕ → TV)
    (hx : ∀ s≤T,delayEnInput ins 0 s=some (x s))
    (hy : ∀ s≤T,delayEnInput ins 1 s=some (y s))
    (he : ∀ s≤T,enabledRelationalCE ins s=true) (ht : t≤T) :
    delayEnInput (enabledRelationalSem r L ins T) 0 t =
      some ⟨{w:=1,bool:=true},delayed L 0 (fun s => r.bit (x s) (y s)) t⟩ := by
  rw [enabledRelationalSem_value r L ins T t x y (fun _ => true) hx hy he ht,
    enabledPipeline_always L _ (fun _ => true) (fun _ => rfl)]

/-- Concrete guaranteed delivery after L clock cycles when CE is continuously
asserted, with comparison identity preserved at the exact source time. -/
theorem enabledRelationalSem_delivery (r : BusRelation) (L : ℕ) (ins T t)
    (x y : ℕ → TV)
    (hx : ∀ s≤T,delayEnInput ins 0 s=some (x s))
    (hy : ∀ s≤T,delayEnInput ins 1 s=some (y s))
    (he : ∀ s≤T,enabledRelationalCE ins s=true) (ht : t≤T) (hf : L≤t) :
    delayEnInput (enabledRelationalSem r L ins T) 0 t =
      some ⟨{w:=1,bool:=true},r.bit (x (t-L)) (y (t-L))⟩ := by
  rw [enabledRelationalSem_always r L ins T t x y hx hy he ht,delayed_of_le 0 _ hf]

private theorem fixedEnPipelineSem_shape (L initial ins T) :
    ∃ stream, fixedEnPipelineSem L initial ins T=#[stream] := by
  cases L with
  | zero => exact ⟨_,rfl⟩
  | succ L => rw [fixedEnPipelineSem_succ]; exact ⟨_,rfl⟩

/-- The actual library-block runner executes this callback on its three actual
source streams; no pin/output/child contract is assumed. -/
theorem enabledRelational_runBlockStreams (r : BusRelation) (L : ℕ)
    (external : Array (Array (Option TV))) (T : ℕ) (srcs : List (Array (Option TV))) :
    Netlist.runBlockStreams external T (enabledRelational r L) srcs =
      enabledRelationalSem r L srcs.toArray T := by
  obtain ⟨stream,hs⟩ := fixedEnPipelineSem_shape L (some (⟨{w:=1,bool:=true},0⟩ : TV))
    (enabledRelationalInputs r srcs.toArray T) T
  simp [enabledRelational,Netlist.runBlockStreams,enabledRelationalSem,hs]

/-- On present operands the canonical fixed-Boolean execution agrees sample
for sample with the existing proved shared-enable Delay chain. -/
theorem enabledRelationalSem_delayEnLSem (r : BusRelation) (L : ℕ) (ins T t)
    (x y : ℕ → TV) (en : ℕ → Bool)
    (hx : ∀ s≤T,delayEnInput ins 0 s=some (x s))
    (hy : ∀ s≤T,delayEnInput ins 1 s=some (y s))
    (he : ∀ s≤T,enabledRelationalCE ins s=en s) (ht : t≤T) :
    delayEnInput (enabledRelationalSem r L ins T) 0 t =
      delayEnInput (delayEnLSem L (enabledRelationalInputs r ins T) T) 0 t := by
  rw [enabledRelationalSem_value r L ins T t x y en hx hy he ht]
  symm
  rw [delayEnInput_eq_sample]
  apply delayEnLSem_value L _ T {w:=1,bool:=true} (fun s => r.bit (x s) (y s)) en _ _ t ht
  · intro s hs
    have hh : delayEnInput (enabledRelationalInputs r ins T) 0 s=enabledRelationalCompare r ins s := by
      simp [enabledRelationalInputs,delayEnInput,show s<T+1 by omega]
    rw [hh]
    simp [enabledRelationalCompare,hx s hs,hy s hs,BusRelation.evalComb]
  · intro s hs
    exact he s hs

theorem enabledRelationalSem_startup_count (r : BusRelation) (L : ℕ) (ins T t)
    (x y : ℕ → TV) (en : ℕ → Bool)
    (hx : ∀ s≤T,delayEnInput ins 0 s=some (x s))
    (hy : ∀ s≤T,delayEnInput ins 1 s=some (y s))
    (he : ∀ s≤T,enabledRelationalCE ins s=en s) (ht : t≤T)
    (hc : enabledCount en t<L) :
    delayEnInput (enabledRelationalSem r L ins T) 0 t=some ⟨{w:=1,bool:=true},0⟩ := by
  rw [enabledRelationalSem_value r L ins T t x y en hx hy he ht,
    enabledPipeline_startup_count L _ en t hc]

/-- Explicit useful optional-data witness: even with no operands the positive
latency register starts as Boolean zero, then an enabled missing comparison
becomes absent. This distinguishes missing data, CE hold, and initial fill. -/
theorem enabledRelationalSem_missing_witness :
    delayEnInput (enabledRelationalSem .lt 1 #[#[],#[],#[some ⟨{w:=1,bool:=true},1⟩]] 1) 0 0 =
      some ⟨{w:=1,bool:=true},0⟩ ∧
    delayEnInput (enabledRelationalSem .lt 1 #[#[],#[],#[some ⟨{w:=1,bool:=true},1⟩]] 1) 0 1 = none := by
  constructor
  · exact enabledRelationalSem_initial .lt 1 (by omega) _ _
  · rw [enabledRelationalSem_serviced .lt 1 _ 1 1 (by omega)]
    simp [servicedOutput,admittedHistory,enabledRelationalCE,enabledRelationalCompare,delayEnInput]

/-- Three canonical operands/CE inputs, exactly one internal Boolean output. -/
theorem enabledRelational_interface (r : BusRelation) (L : ℕ) :
    (enabledRelational r L).arity=3 ∧ (enabledRelational r L).outPorts=1 ∧
    (enabledRelational r L).params=[("mode",r.mode),("latency",toString L),("en","on")] := by
  exact ⟨rfl,rfl,rfl⟩

/-- Nonempty all-present canonical input witnesses at every latency/horizon,
including the combinational L=0 case. -/
theorem enabledRelationalSem_productive (r : BusRelation) (L T t : ℕ) (ht : t≤T) :
    ∃ ins v, (∀ s≤T, delayEnInput ins 0 s=some ⟨{w:=1},0⟩ ∧
        delayEnInput ins 1 s=some ⟨{w:=1},0⟩ ∧ enabledRelationalCE ins s=true) ∧
      delayEnInput (enabledRelationalSem r L ins T) 0 t=some v ∧
      v.ty={w:=1,bool:=true} ∧ v.bits<2 := by
  let input := (List.range (T+1)).toArray.map fun _ => some (⟨{w:=1},0⟩ : TV)
  let ce := (List.range (T+1)).toArray.map fun _ => some (⟨{w:=1,bool:=true},1⟩ : TV)
  let ins := #[input,input,ce]
  have hx : ∀ s≤T,delayEnInput ins 0 s=some (⟨{w:=1},0⟩ : TV) := by
    intro s hs; simp [ins,input,delayEnInput,show s<T+1 by omega]
  have hy : ∀ s≤T,delayEnInput ins 1 s=some (⟨{w:=1},0⟩ : TV) := by
    intro s hs; simp [ins,input,delayEnInput,show s<T+1 by omega]
  have he : ∀ s≤T,enabledRelationalCE ins s=true := by
    intro s hs; simp [enabledRelationalCE,ins,ce,delayEnInput,show s<T+1 by omega]
  obtain ⟨v,hv,hty,hb,_⟩ := enabledRelationalSem_boolean r L ins T t
    (fun _ => ⟨{w:=1},0⟩) (fun _ => ⟨{w:=1},0⟩) (fun _ => true) hx hy he ht
  exact ⟨ins,v,(by intro s hs; exact ⟨hx s hs,hy s hs,he s hs⟩),hv,hty,hb⟩

theorem enabledRelational_runBlockStreams_serviced (r : BusRelation) (L : ℕ)
    (external : Array (Array (Option TV))) (T : ℕ) (srcs : List (Array (Option TV)))
    (t : ℕ) (ht : t≤T) :
    delayEnInput (Netlist.runBlockStreams external T (enabledRelational r L) srcs) 0 t =
      servicedOutput L (some ⟨{w:=1,bool:=true},0⟩)
        (enabledRelationalCompare r srcs.toArray) (enabledRelationalCE srcs.toArray) t := by
  rw [enabledRelational_runBlockStreams]
  exact enabledRelationalSem_serviced r L srcs.toArray T t ht

private theorem servicedOutput_predicate {α : Type} (P : α → Prop) (L : ℕ)
    (initial : α) (data : ℕ → α) (en : ℕ → Bool)
    (hi : P initial) (hx : ∀ s,P (data s)) (t : ℕ) :
    P (servicedOutput L initial data en t) := by
  induction t generalizing L with
  | zero => cases L <;> simp [servicedOutput,admittedHistory,hi,hx]
  | succ t ih =>
    cases L with
    | zero => exact hx (t+1)
    | succ L =>
      rw [servicedOutput_succ_time]
      cases en t <;> simp [ih]

/-- Unconditional optional-value type/numerical invariant: whenever an output
is present it is canonical Boolean 0/1, even with missing operands/CE or
arbitrarily changing input metadata. This does not assume output correctness. -/
theorem enabledRelationalSem_optional_boolean (r : BusRelation) (L : ℕ) (ins T t)
    (ht : t≤T) :
    match delayEnInput (enabledRelationalSem r L ins T) 0 t with
    | none => True
    | some v => v.ty={w:=1,bool:=true} ∧ v.bits<2 ∧ v.val=(v.bits:ℤ) := by
  rw [enabledRelationalSem_serviced r L ins T t ht]
  let P : Option TV → Prop := fun a => match a with
    | none => True
    | some v => v.ty={w:=1,bool:=true} ∧ v.bits<2 ∧ v.val=(v.bits:ℤ)
  apply servicedOutput_predicate P L _ _ _
  · exact ⟨rfl,by decide,by simp [TV.val,Casper.Fixed.ofBits]⟩
  · intro s
    cases ha : delayEnInput ins 0 s with
    | none => simp [P,enabledRelationalCompare,ha]
    | some a =>
      cases hb : delayEnInput ins 1 s with
      | none => simp [P,enabledRelationalCompare,hb,ha]
      | some b =>
        simpa [P,enabledRelationalCompare,ha,hb,BusRelation.evalComb,TV.val,Casper.Fixed.ofBits]
          using r.bit_lt a b

end Casper.Blocks
