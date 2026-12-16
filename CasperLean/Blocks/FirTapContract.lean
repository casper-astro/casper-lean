/- Complete recursive-evaluator contract for fir_tap. -/
import CasperLean.Blocks.FirTapModel
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.FirTap
open Casper.HW Casper.Fixed

theorem eval_input (c : Config) (input : Inputs) (lane : Lane) (fuel t : ℕ) :
    (drawing c).eval input (fuel+1) t lane.inputNode 1 = input lane.port t :=
  Netlist.eval_inport _ _ (input_prim c lane) fuel t 1

theorem eval_coefficient (c : Config) (input : Inputs) (fuel t : ℕ) :
    (drawing c).eval input (fuel+1) t .coefficient 1 = some (coefficient c) := by
  simpa [coefficient,coefficientType] using
    Netlist.eval_constant (drawing c) input (coefficient_prim c) fuel t 1

theorem primitive_product (c : Config) (lane : Lane) (k x : TV) :
    (multiplier c lane).evalComb [k,x] = some (product (lane.precision c) k x) := by
  unfold multiplier
  cases lane.precision c <;> rfl

theorem eval_register (c : Config) (input : Inputs) (lane : Lane) (fuel t : ℕ) :
    (drawing c).eval input (fuel+2) t lane.registerNode 1 =
      delaySpec 1 id (input lane.port) t := by
  rw [Netlist.eval_register (drawing c) input (register_prim c lane)
    (register_driver c lane) (fuel+1)]
  simp [eval_input,delaySpec]

theorem multiplier_special (c : Config) (lane : Lane) :
    (multiplier c lane).special = false := by
  unfold multiplier; cases lane.precision c <;> rfl

theorem multiplier_not_outport (c : Config) (lane : Lane) (n : ℕ) :
    multiplier c lane ≠ .outport n := by
  unfold multiplier; cases lane.precision c <;> simp

theorem multiplier_inputs (c : Config) (input : Inputs) (lane : Lane) (fuel t : ℕ) :
    (drawing c).inputsAll input (fuel+1) lane.multNode (multiplier c lane).arity t =
      (input lane.port t).map (fun x => [coefficient c,x]) := by
  simp [Netlist.inputsAll,List.range_succ,eval_coefficient,eval_input]
  cases input lane.port t <;> rfl

theorem eval_multiplier (c : Config) (input : Inputs) (lane : Lane) (fuel t : ℕ) :
    (drawing c).eval input (fuel+2) t lane.multNode 1 =
      delaySpec c.latency (product (lane.precision c) (coefficient c)) (input lane.port) t := by
  rw [Netlist.eval_comb (drawing c) input (mult_prim c lane)
    (multiplier_special c lane) (multiplier_stateful c lane)
    (multiplier_not_outport c lane) (fuel+1)]
  simp only [multiplier_inputs,multiplier_latency]
  cases hn : input lane.port t with
  | none => simp [hn,delaySpec]
  | some now =>
    by_cases hz : c.latency = 0
    · simp [hz,hn,primitive_product,delaySpec]
    · by_cases hl : c.latency ≤ t
      · cases hp : input lane.port (t-c.latency) <;>
          simp [hn,hp,hz,hl,primitive_product,delaySpec]
      · simp [hn,hz,hl,primitive_product,delaySpec]

/-- All four outputs, all times and arbitrary optional histories. The only fuel
condition is circuit depth, independent of time or history length. -/
theorem eval_contract (c : Config) (input : Inputs) (o : Output) (fuel t : ℕ) :
    (drawing c).eval input (fuel+3) t o.node 1 = spec c input o t := by
  cases o with
  | aOut =>
    show (drawing c).eval input (fuel+2+1) t .aOut 1 = _
    rw [Netlist.eval_outport (drawing c) input (b := .aOut) (s := .regA)
      (n := 1) (q := 1) rfl rfl (fuel+2) t 1]
    exact eval_register c input .a fuel t
  | bOut =>
    show (drawing c).eval input (fuel+2+1) t .bOut 1 = _
    rw [Netlist.eval_outport (drawing c) input (b := .bOut) (s := .regB)
      (n := 2) (q := 1) rfl rfl (fuel+2) t 1]
    exact eval_register c input .b fuel t
  | real =>
    show (drawing c).eval input (fuel+2+1) t .real 1 = _
    rw [Netlist.eval_outport (drawing c) input (b := .real) (s := .multA)
      (n := 3) (q := 1) rfl rfl (fuel+2) t 1]
    exact eval_multiplier c input .a fuel t
  | imag =>
    show (drawing c).eval input (fuel+2+1) t .imag 1 = _
    rw [Netlist.eval_outport (drawing c) input (b := .imag) (s := .multB)
      (n := 4) (q := 1) rfl rfl (fuel+2) t 1]
    exact eval_multiplier c input .b fuel t

theorem eval_sufficient_fuel (c : Config) (input : Inputs) (o : Output) (fuel t : ℕ)
    (hf : 3 ≤ fuel) : (drawing c).eval input fuel t o.node 1 = spec c input o t := by
  have h : fuel = (fuel-3)+3 := by omega
  rw [h]; exact eval_contract c input o (fuel-3) t

theorem execute_correct (c : Config) (input : Inputs) (o : Output) (t : ℕ) :
    execute c input o t = spec c input o t := eval_contract c input o 0 t

/-- The prefix adapter executes the graph; its contract contains only independent
input-history formulas. This is not a claim about the optimized Netlist.run. -/
theorem run_correct (c : Config) (input : Inputs) (T : ℕ) :
    run c input T = #[
      (List.range (T+1)).toArray.map (spec c input .aOut),
      (List.range (T+1)).toArray.map (spec c input .bOut),
      (List.range (T+1)).toArray.map (spec c input .real),
      (List.range (T+1)).toArray.map (spec c input .imag)] := by
  simp [run,execute_correct]

theorem run_shape (c : Config) (input : Inputs) (T : ℕ) :
    (run c input T).size = 4 ∧ ∀ s ∈ run c input T, s.size = T+1 := by
  simp [run]

theorem run_sample (c : Config) (input : Inputs) (o : Output) (T t : ℕ) (ht : t ≤ T) :
    ((run c input T).getD (o.port-1) #[]).getD t none = spec c input o t := by
  cases o <;> simp [run,Output.port,execute_correct,show t < T+1 by omega]

theorem prefix_consistent (c : Config) (input : Inputs) (o : Output)
    (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    ((run c input T).getD (o.port-1) #[]).getD t none =
      ((run c input U).getD (o.port-1) #[]).getD t none := by
  rw [run_sample c input o T t ht,run_sample c input o U t hu]

theorem delay_delivery (D : ℕ) (f : TV → TV) (x : ℕ → Option TV)
    (s : ℕ) (v now : TV) (hv : x s = some v) (hn : x (s+D) = some now) :
    delaySpec D f x (s+D) = some (f v) := by
  simp [delaySpec,hn,hv]

theorem delay_startup (D : ℕ) (f : TV → TV) (x : ℕ → Option TV)
    (t : ℕ) (v : TV) (ht : t < D) (hv : x t = some v) :
    delaySpec D f x t = some {f v with bits := 0} := by
  simp [delaySpec,hv,show ¬D ≤ t by omega]

theorem delay_absent (D : ℕ) (f : TV → TV) (x : ℕ → Option TV)
    (t : ℕ) (h : x t = none) : delaySpec D f x t = none := by
  simp [delaySpec,h]

theorem output_delivery (c : Config) (input : Inputs) (o : Output) (s : ℕ)
    (v now : TV) (hv : input o.lane.port s = some v)
    (hn : input o.lane.port (s+o.delay c) = some now) :
    execute c input o (s+o.delay c) = some (o.transform c v) := by
  rw [execute_correct]; exact delay_delivery _ _ _ s v now hv hn

theorem output_startup (c : Config) (input : Inputs) (o : Output) (t : ℕ)
    (v : TV) (ht : t < o.delay c) (hv : input o.lane.port t = some v) :
    execute c input o t = some {o.transform c v with bits := 0} := by
  rw [execute_correct]; exact delay_startup _ _ _ t v ht hv

/-- An input-side service condition, with no output-validity assumption. -/
def TotalInputs (input : Inputs) : Prop := ∀ lane : Lane, ∀ t, ∃ v, input lane.port t = some v

theorem progress (c : Config) (input : Inputs) (h : TotalInputs input) (o : Output) (s : ℕ) :
    ∃ v, input o.lane.port s = some v ∧
      execute c input o (s+o.delay c) = some (o.transform c v) := by
  obtain ⟨v,hv⟩ := h o.lane s
  obtain ⟨now,hn⟩ := h o.lane (s+o.delay c)
  exact ⟨v,hv,output_delivery c input o s v now hv hn⟩

theorem total_witness (a b : TV) :
    TotalInputs (fun port _ => if port = 1 then some a else some b) := by
  intro lane t
  cases lane <;> simp [Lane.port]

theorem causal (c : Config) (x y : Inputs) (o : Output) (t : ℕ)
    (h : ∀ s ≤ t, x o.lane.port s = y o.lane.port s) :
    execute c x o t = execute c y o t := by
  simp only [execute_correct,spec,delaySpec,h t (by omega),h (t-o.delay c) (by omega)]

/-- Public input arrays are extended with modeled absence outside their bounds. -/
def arrayInputs (xs : Array (Array (Option TV))) : Inputs :=
  fun port t => (xs.getD (port-1) #[]).getD t none

def runArrays (c : Config) (xs : Array (Array (Option TV))) (T : ℕ) := run c (arrayInputs xs) T

theorem arrays_contract (c : Config) (xs : Array (Array (Option TV))) (o : Output)
    (T t : ℕ) (ht : t ≤ T) :
    ((runArrays c xs T).getD (o.port-1) #[]).getD t none = spec c (arrayInputs xs) o t :=
  run_sample c (arrayInputs xs) o T t ht

/-- The complete resolved initializer, including its empty success and explicit
adapter errors, is connected to the executed public contract. -/
def resolvedExecute (p : Params) (r : Inherited) (input : Inputs) (o : Output) (t : ℕ) :
    Except ResolveError (Option TV) :=
  (resolve p r).map fun c => c.bind fun c => execute c input o t

theorem resolved_contract (p : Params) (r : Inherited) (input : Inputs) (o : Output) (t : ℕ) :
    resolvedExecute p r input o t =
      if p.coeffWidth = 0 then .ok none
      else if p.coeffWidth < 0 then .error .negativeWidth
      else if p.latency < 0 then .error .negativeLatency
      else .ok (spec ⟨p.coeffWidth.toNat,p.coeffBP,p.factorCode,p.latency.toNat,r⟩ input o t) := by
  unfold resolvedExecute resolve
  split_ifs <;> simp [Except.map,execute_correct]

/-! The expanded 65-bit coefficient pipeline. -/

def InRange : Route → Prop
  | .direct _ => True
  | .wide z => -9223372036854775808 ≤ z ∧ z < 18446744073709551616

theorem split_reconstruction (z : ℤ) (hz : -9223372036854775808 ≤ z)
    (hu : z < 18446744073709551616) :
    ofBits true 65 ((highWord z).toNat * 4294967296 + (lowWord z).toNat) = z := by
  unfold highWord lowWord ofBits
  norm_num
  split <;> omega

theorem unsigned_piece (w : ℕ) (x : ℤ) (h : 0 ≤ x) (u : x < 2^w) :
    toBits w (fit .saturate false w x) = x.toNat := by
  change (max 0 (min (2^w-1) x) % 2^w).toNat = x.toNat
  simp [min_eq_right (show x ≤ 2^w-1 by omega),max_eq_right h,
    Int.emod_eq_of_lt h u]

theorem wide_constants (c : Config) (z : ℤ) (i : Inputs) (f t : ℕ) :
    (sourceDrawing c (.wide z)).eval i (f+1) t .high 1 =
      some ⟨⟨33,.unsigned,0,false⟩,(highWord z).toNat⟩ ∧
    (sourceDrawing c (.wide z)).eval i (f+1) t .low 1 =
      some ⟨⟨32,.unsigned,0,false⟩,(lowWord z).toNat⟩ := by
  constructor
  · rw [Netlist.eval_constant (sourceDrawing c (.wide z)) i (b := .high) (ty := ⟨33,.unsigned,0,false⟩)
      (raw := highWord z) (str := toString (highWord z)) (atxt := some "Unsigned") rfl]
    exact congrArg (fun b => some (TV.mk ⟨33,.unsigned,0,false⟩ b))
      (unsigned_piece _ _ (by unfold highWord; omega) (by unfold highWord; norm_num; omega))
  · rw [Netlist.eval_constant (sourceDrawing c (.wide z)) i (b := .low) (ty := ⟨32,.unsigned,0,false⟩)
      (raw := lowWord z) (str := toString (lowWord z)) (atxt := some "Unsigned") rfl]
    exact congrArg (fun b => some (TV.mk ⟨32,.unsigned,0,false⟩ b))
      (unsigned_piece _ _ (by unfold lowWord; omega) (by unfold lowWord; norm_num; omega))

theorem wide_concat (c : Config) (z : ℤ) (i : Inputs) (f t : ℕ) :
    (sourceDrawing c (.wide z)).eval i (f+2) t .concat 1 =
      some ⟨⟨65,.unsigned,0,false⟩,(highWord z).toNat * 4294967296 + (lowWord z).toNat⟩ := by
  let nl := sourceDrawing c (.wide z)
  have ins : nl.inputsAll i (f+1) .concat 2 t =
      some [⟨⟨33,.unsigned,0,false⟩,(highWord z).toNat⟩,⟨⟨32,.unsigned,0,false⟩,(lowWord z).toNat⟩] := by
    have d1 : nl.driver .concat 1 = some (.high,1) := rfl
    have d2 : nl.driver .concat 2 = some (.low,1) := rfl
    simp [Netlist.inputsAll,List.range_succ,d1,d2]
    simp [nl,
      (wide_constants c z i f t).1,(wide_constants c z i f t).2]
  rw [Netlist.eval_comb nl i (b := .concat) (p := .concat 2) rfl rfl rfl
    (by intro n; simp) (f+1) t 1,Prim.arity,ins]
  simp [Prim.latency,Prim.evalComb,Prim.concatOk,List.foldl]

theorem wide_signed (c : Config) (z : ℤ) (i : Inputs) (f t : ℕ) :
    (sourceDrawing c (.wide z)).eval i (f+3) t .signedWord 1 =
      some ⟨⟨65,.signed,0,false⟩,(highWord z).toNat * 4294967296 + (lowWord z).toNat⟩ := by
  let nl := sourceDrawing c (.wide z)
  have d : nl.driver .signedWord 1 = some (.concat,1) := rfl
  have he := wide_concat c z i f t
  have ins : nl.inputsAll i (f+2) .signedWord 1 t =
      some [⟨⟨65,.unsigned,0,false⟩,(highWord z).toNat * 4294967296 + (lowWord z).toNat⟩] := by
    simp [Netlist.inputsAll,List.range_succ,d]
    simp [nl,he]
  rw [Netlist.eval_comb nl i (b := .signedWord) (p := .reinterpret .signed 0) rfl rfl rfl
    (by intro n; simp) (f+2) t 1,Prim.arity,ins]
  rfl

theorem source_coefficient (c : Config) (r : Route) (i : Inputs) (f t : ℕ) (h : InRange r) :
    (sourceDrawing c r).eval i (f+4) t r.driver 1 = some (coefficient (folded c r)) := by
  cases r with
  | direct integer =>
    exact Netlist.eval_constant (sourceDrawing c (.direct integer)) i (b := .coefficient) (ty := ⟨c.width,.signed,c.bp,false⟩)
      (raw := c.code) (str := if integer then "double(factor)" else "factor")
      (atxt := some "Signed (2's comp)") rfl (f+3) t 1
  | wide z =>
    let nl := sourceDrawing c (.wide z)
    let x : TV := ⟨⟨65,.signed,0,false⟩,(highWord z).toNat * 4294967296 + (lowWord z).toNat⟩
    have hx : x.val = z := split_reconstruction z h.1 h.2
    have d : nl.driver .format 1 = some (.signedWord,1) := rfl
    have he : nl.eval i (f+3) t .signedWord 1 = some x := wide_signed c z i f t
    have ins : nl.inputsAll i (f+3) .format 1 t = some [x] := by
      simp [Netlist.inputsAll,List.range_succ,d,he]
    change nl.eval i (f+3+1) t .format 1 = _
    rw [Netlist.eval_comb nl i (b := .format)
      (p := .xconvert .signed c.width c.bp .roundInf .saturate 0) rfl rfl rfl
      (by intro n; simp) (f+3) t 1,Prim.arity,ins]
    change some (TV.mk ⟨c.width,.signed,c.bp,false⟩
      (toBits c.width (fit .saturate true c.width (requant .roundInf x.val 0 c.bp)))) = _
    rw [hx]
    rfl

theorem source_input (c : Config) (r : Route) (i : Inputs) (l : Lane) (f t : ℕ) :
    (sourceDrawing c r).eval i (f+1) t l.inputNode 1 = i l.port t :=
  Netlist.eval_inport _ _ (by cases l <;> rfl) f t 1

theorem source_operands (c : Config) (r : Route) (i : Inputs) (l : Lane)
    (f t : ℕ) (h : InRange r) :
    (sourceDrawing c r).inputsAll i (f+4) l.multNode 2 t =
      (i l.port t).map fun x => [coefficient (folded c r),x] := by
  have d1 : (sourceDrawing c r).driver l.multNode 1 = some (r.driver,1) := by
    cases l <;> cases r <;> rfl
  have d2 : (sourceDrawing c r).driver l.multNode 2 = some (l.inputNode,1) := by
    cases l <;> cases r <;> rfl
  simp [Netlist.inputsAll,List.range_succ,d1,d2,source_coefficient c r i f t h,
    source_input c r i l (f+3)]
  cases i l.port t <;> rfl

theorem source_mult (c : Config) (r : Route) (i : Inputs) (l : Lane)
    (f t : ℕ) (h : InRange r) :
    (sourceDrawing c r).eval i (f+5) t l.multNode 1 =
      delaySpec c.latency (product (l.precision c) (coefficient (folded c r))) (i l.port) t := by
  have hp : (sourceDrawing c r).prim l.multNode = some (multiplier c l) := by
    cases l <;> cases r <;> rfl
  rw [Netlist.eval_comb _ i hp (multiplier_special c l) (multiplier_stateful c l)
    (multiplier_not_outport c l) (f+4)]
  simp only [multiplier_latency,multiplier_arity,fun s => source_operands c r i l f s h]
  cases hn : i l.port t with
  | none => simp [hn,delaySpec]
  | some now =>
    by_cases hz : c.latency = 0
    · simp [hz,hn,primitive_product,delaySpec]
    · by_cases hl : c.latency ≤ t
      · cases hpast : i l.port (t-c.latency) <;>
          simp [hn,hpast,hz,hl,primitive_product,delaySpec]
      · simp [hn,hz,hl,primitive_product,delaySpec]

theorem source_register (c : Config) (r : Route) (i : Inputs) (l : Lane) (f t : ℕ) :
    (sourceDrawing c r).eval i (f+5) t l.registerNode 1 = delaySpec 1 id (i l.port) t := by
  have hp : (sourceDrawing c r).prim l.registerNode = some .register := by
    cases l <;> cases r <;> rfl
  have hd : (sourceDrawing c r).driver l.registerNode 1 = some (l.inputNode,1) := by
    cases l <;> cases r <;> rfl
  rw [Netlist.eval_register _ i hp hd (f+4)]
  simp [source_input,delaySpec]

theorem source_eval (c : Config) (r : Route) (i : Inputs) (o : Output) (f t : ℕ)
    (h : InRange r) :
    (sourceDrawing c r).eval i (f+6) t o.node 1 = spec (folded c r) i o t := by
  cases o with
  | aOut =>
    change (sourceDrawing c r).eval i (f+5+1) t .aOut 1 = _
    rw [Netlist.eval_outport (sourceDrawing c r) i (b := Node.aOut) (s := .regA) (n := 1) (q := 1)
      (by cases r <;> rfl) (by cases r <;> rfl)]
    exact source_register c r i .a f t
  | bOut =>
    change (sourceDrawing c r).eval i (f+5+1) t .bOut 1 = _
    rw [Netlist.eval_outport (sourceDrawing c r) i (b := Node.bOut) (s := .regB) (n := 2) (q := 1)
      (by cases r <;> rfl) (by cases r <;> rfl)]
    exact source_register c r i .b f t
  | real =>
    change (sourceDrawing c r).eval i (f+5+1) t .real 1 = _
    rw [Netlist.eval_outport (sourceDrawing c r) i (b := Node.real) (s := .multA) (n := 3) (q := 1)
      (by cases r <;> rfl) (by cases r <;> rfl)]
    exact source_mult c r i .a f t h
  | imag =>
    change (sourceDrawing c r).eval i (f+5+1) t .imag 1 = _
    rw [Netlist.eval_outport (sourceDrawing c r) i (b := Node.imag) (s := .multB) (n := 4) (q := 1)
      (by cases r <;> rfl) (by cases r <;> rfl)]
    exact source_mult c r i .b f t h

theorem source_execution (c : Config) (r : Route) (i : Inputs) (o : Output) (t : ℕ)
    (h : InRange r) :
    sourceExecute c r i o t = execute (folded c r) i o t := by
  rw [execute_correct]
  exact source_eval c r i o 0 t h


/-- Public input ports start at one. Array rows start at zero. -/
theorem array_input_ports (xs : Array (Array (Option TV))) (j t : ℕ) :
    arrayInputs xs (j+1) t = (xs.getD j #[]).getD t none := rfl

theorem array_output_ports (c : Config) (xs : Array (Array (Option TV))) (o : Output)
    (T t : ℕ) (ht : t ≤ T) :
    ((runArrays c xs T).getD (o.port-1) #[]).getD t none =
      delaySpec (o.delay c) (o.transform c)
        (fun s => (xs.getD (if o.lane = .a then 0 else 1) #[]).getD s none) t := by
  rw [arrays_contract c xs o T t ht]
  cases o <;> rfl

end Casper.FirTap

namespace Casper.FirTap
namespace Simulink
open Casper.Simulink

open Casper.HW

def inputs (ty : Lane → Ty) : Ports := ⟨Lane, ty, true⟩

def outputs (c : Config) (ty : Lane → Ty) : Ports :=
  ⟨Output, fun o => (o.transform c ⟨ty o.lane, 0⟩).ty, true⟩

def encode {ty : Lane → Ty} (x : Stream (inputs ty)) : Inputs
  | 1, t => some ((x t).tv .a)
  | 2, t => some ((x t).tv .b)
  | _, _ => none

/-- The marker refers to the multiplier pair. The two forward pins
independently advance by one register. -/
def frame (c : Config) (ty : Lane → Ty) (y : Output → Option TV) (pulse : Bool) :
    PortFrame (outputs c ty) :=
  ⟨fun o => Bridge.unpack ((outputs c ty).ty o) (y o), pulse⟩

def block (c : Config) (ty : Lane → Ty) : SimulinkBlock (inputs ty) (outputs c ty) :=
  ⟨fun x t => frame c ty (fun o => execute c (encode x) o t)
    (shift (Output.real.delay c) false (pulses x) t)⟩

theorem spec (c : Config) (ty : Lane → Ty) :
    Spec (block c ty) (fun x t => frame c ty (fun o => Casper.FirTap.spec c (encode x) o t)
      (shift c.latency false (pulses x) t)) := by
  intro x
  funext t
  simp only [block, execute_correct, Output.delay]

theorem sync (c : Config) (ty : Lane → Ty) : SyncContract (block c ty) c.latency :=
  ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end Casper.FirTap
