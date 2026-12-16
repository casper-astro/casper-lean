import CasperLean.Blocks.Conv
import CasperLean.Blocks.ConvContract
import CasperLean.Blocks.ConvArithmetic
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks.Conv
open Casper.HW Casper.HW.Netlist

/-- The source graph contains exactly the two public ports and five primitives. -/
theorem structure_exact :
    drawing.blocks = [(.input, .inport 1), (.high, .sliceU 1 0 false),
      (.invert, .inverter 0), (.low, .sliceL 7 0 false),
      (.pack, .concat 2), (.cast, .reinterpret .signed 7), (.output, .outport 1)] ∧
    drawing.wires.map (fun w => (w.src, w.sp, w.dst, w.dp)) =
      [(.input, 1, .high, 1), (.input, 1, .low, 1), (.high, 1, .invert, 1),
       (.invert, 1, .pack, 1), (.low, 1, .pack, 2),
       (.pack, 1, .cast, 1), (.cast, 1, .output, 1)] := by
  constructor <;> rfl

/-- There is no state, clock latency, or enabled/reset primitive in this graph. -/
theorem stateless (b : Node) (p : Prim) (h : (b, p) ∈ drawing.blocks) :
    p.stateful = false ∧ p.latency = 0 := by
  simp only [drawing, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor <;> rfl

theorem public_ports :
    drawing.blocks.filterMap (fun x => match x.2 with | .inport k => some k | _ => none) = [1] ∧
    drawing.blocks.filterMap (fun x => match x.2 with | .outport k => some k | _ => none) = [1] := by
  constructor <;> rfl

private def inputStream (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.inport 1) [])[0]?.getD (Array.replicate (T+1) none)

private def highStream (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.sliceU 1 0 false) [inputStream ins T])[0]?.getD
    (Array.replicate (T+1) none)

private def invertStream (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.inverter 0) [highStream ins T])[0]?.getD
    (Array.replicate (T+1) none)

private def lowStream (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.sliceL 7 0 false) [inputStream ins T])[0]?.getD
    (Array.replicate (T+1) none)

private def packStream (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.concat 2) [invertStream ins T,lowStream ins T])[0]?.getD
    (Array.replicate (T+1) none)

private def outputStream (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.reinterpret .signed 7) [packStream ins T])[0]?.getD
    (Array.replicate (T+1) none)

private def state (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[inputStream ins T],some #[highStream ins T],some #[invertStream ins T],
    some #[lowStream ins T],some #[packStream ins T],some #[outputStream ins T],
    some #[outputStream ins T]]

private theorem scan (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan drawing ins T (Array.replicate 7 none) = (state ins T,true) := by
  rw [runScan_eq_foldl]
  simp [drawing,runStep,runInputs,runPrim,runDrivers,Netlist.driver,
    Prim.arity,List.findIdx?_cons,List.range_succ,runBlockStreams,
    Prim.stateful,Prim.latency,inputStream,highStream,invertStream,lowStream,
    packStream,outputStream,state,
    show (Array.replicate 7 none : RunState) = #[none,none,none,none,none,none,none] from rfl]

/-- Every scheduler slot is computed from actual primitive callbacks in one
forward scan, for arbitrary optional input histories. This discharges the child
composition and scheduling obligations, rather than assuming their outputs. -/
theorem schedule (ins : Array (Array (Option TV))) (T : ℕ) :
    (runSchedule drawing ins T).size = 7 ∧
    ∀ i < 7, ((runSchedule drawing ins T)[i]!).isSome = true := by
  let states := fun k => if k = 0 then Array.replicate 7 none else state ins T
  have h := runSchedule_of_scans drawing ins T 1 states
    (by simp [drawing]) (by simp [states,drawing]) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using scan ins T)
    (by simp [states,state,drawing]) (by
      intro i hi
      change i < 7 at hi
      interval_cases i <;> simp [states,state])
  have he : runSchedule drawing ins T = state ins T := by simpa [states] using h
  rw [he]
  constructor
  · rfl
  · intro i hi
    interval_cases i <;> rfl

private theorem schedule_exact (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule drawing ins T = state ins T := by
  let states := fun k => if k = 0 then Array.replicate 7 none else state ins T
  have h := runSchedule_of_scans drawing ins T 1 states
    (by simp [drawing]) (by simp [states,drawing]) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using scan ins T)
    (by simp [states,state,drawing]) (by
      intro i hi
      change i < 7 at hi
      interval_cases i <;> simp [states,state])
  simpa [states] using h

private theorem run_streams (ins : Array (Array (Option TV))) (T : ℕ) :
    run ins T = #[outputStream ins T] := by
  rw [run, run_eq_schedule, schedule_exact]
  simp [runCollect,drawing,state,List.findIdx?_cons,List.range_succ]

/-- Actual combinational child composition, retained separately from the
independent arithmetic contract. -/
def evaluateSample (x : Option TV) : Option TV := do
  let v ← x
  let h ← (Prim.sliceU 1 0 false).evalComb [v]
  let i ← (Prim.inverter 0).evalComb [h]
  let l ← (Prim.sliceL 7 0 false).evalComb [v]
  let p ← (Prim.concat 2).evalComb [i,l]
  (Prim.reinterpret .signed 7).evalComb [p]

/-- All represented primitive/type/error cases refine the independent word
formula. In particular, width zero is not coerced into a legal input. -/
theorem children_refine (x : Option TV) : evaluateSample x = sample x := by
  cases x with
  | none => rfl
  | some v =>
    by_cases hw : 7 ≤ v.ty.w
    · have h1 : 1 ≤ v.ty.w := by omega
      simp [evaluateSample,Prim.evalComb,Prim.sliceTy,Prim.concatOk,h1,
        sample,hw,word,outputTy,highBit,Nat.add_comm,Nat.mul_comm]
    · by_cases hp : 0 ≤ (v.ty.w : ℤ) - 1
      · have h7 : ¬ (7 : ℤ) ≤ v.ty.w := by omega
        simp [evaluateSample,Prim.evalComb,Prim.sliceTy,hp,h7,sample,hw]
      · simp [evaluateSample,Prim.evalComb,hp,sample,hw]

private theorem outputStream_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (outputStream ins T).size = T + 1 := by
  simp [outputStream,runBlockStreams,Prim.stateful,Prim.latency]

private theorem outputStream_sample (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) : (outputStream ins T)[t]?.getD none = sample (inputAt ins t) := by
  have ht' : t < T + 1 := by omega
  rw [← children_refine]
  simp only [outputStream,packStream,lowStream,invertStream,highStream,inputStream,
    runBlockStreams,Prim.stateful,Prim.latency]
  simp only [↓reduceIte]
  simp [ht',evaluateSample,inputAt,List.mapM_cons,List.mapM_nil]
  cases hx : (ins[0]?.bind (·[t]?)).getD none <;>
    simp [Option.bind_assoc]

/-- Principal complete contract: the actual public optimized runner equals
the independent arithmetic trace specification. No input, width, canonicality,
metadata, output, scheduling, or child-correctness premise is assumed. -/
theorem run_contract (ins : Array (Array (Option TV))) (T : ℕ) :
    run ins T = trace ins T := by
  rw [run_streams]
  unfold trace
  apply congrArg (fun xs : Array (Option TV) => #[xs])
  apply Array.ext_getElem?
  intro t
  by_cases ht : t < T + 1
  · have hs := outputStream_sample ins T t (by omega)
    have he := Array.getElem?_eq_some_getElem! (outputStream ins T) t
      (by rw [outputStream_size]; exact ht)
    rw [he] at hs
    simpa [trace,he,ht] using congrArg some hs
  · have hnone : (outputStream ins T)[t]? = none :=
      Array.getElem?_eq_none (by rw [outputStream_size]; omega)
    simp [hnone,ht]

end Casper.Blocks.Conv

namespace Casper.Blocks.Conv.Simulink
open Casper.Simulink Casper.HW

def inputs (ty : Ty) : Ports := single ty
def outputs : Ports := single outputTy

/-- The two slices, inversion and reinterpretation are combinational. -/
def block (ty : Ty) : SimulinkBlock (inputs ty) outputs :=
  Bridge.dataBlock (.ok drawing) Bridge.unary (fun _ => 0) 0

def model (ty : Ty) (x : Stream (inputs ty)) (t : Nat) : PortFrame outputs :=
  ⟨fun _ => Bridge.unpack outputTy (Bridge.read (trace (Bridge.unary x t) t) 0 t),
    (x t).sync⟩

theorem spec (ty : Ty) : Spec (block ty) (model ty) := by
  intro x
  funext t
  exact congrArg (fun y => (⟨fun _ => Bridge.unpack outputTy (Bridge.read y 0 t),
    (x t).sync⟩ : PortFrame outputs)) (run_contract (Bridge.unary x t) t)

theorem sync (ty : Ty) : SyncContract (block ty) 0 :=
  Bridge.data_sync _ _ _ _ rfl rfl

end Casper.Blocks.Conv.Simulink
