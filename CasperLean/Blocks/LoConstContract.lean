import CasperLean.Blocks.LoConst
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.LoConst
open Casper.HW Casper.HW.Netlist Casper.Fixed

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem runPrim_zero (r : Resolved) :
    runPrim (circuit r) 0 = constantPrimitive true r.sin := by simp [runPrim, circuit]
private theorem runPrim_one (r : Resolved) :
    runPrim (circuit r) 1 = constantPrimitive false r.cos := by simp [runPrim, circuit]
private theorem runPrim_two (r : Resolved) : runPrim (circuit r) 2 = .outport 1 := by
  simp [runPrim, circuit]
private theorem runPrim_three (r : Resolved) : runPrim (circuit r) 3 = .outport 2 := by
  simp [runPrim, circuit]

private theorem sources_zero (r : Resolved) (T : Nat)
    (table : Array (Array (Array (Option TV)))) :
    forwardSources (circuit r) T table 0 = [] := by
  simp [forwardSources, runPrim, circuit, constantPrimitive, Prim.arity]
private theorem sources_one (r : Resolved) (T : Nat)
    (table : Array (Array (Array (Option TV)))) :
    forwardSources (circuit r) T table 1 = [] := by
  simp [forwardSources, runPrim, circuit, constantPrimitive, Prim.arity]
private theorem sources_two (r : Resolved) (T : Nat)
    (table : Array (Array (Array (Option TV)))) :
    forwardSources (circuit r) T table 2 = [forwardRead T table (some (0, 1))] := by
  simp [forwardSources, runPrim, runDrivers, circuit, constantPrimitive, Prim.arity,
    Netlist.driver, List.findIdx?_cons]
private theorem sources_three (r : Resolved) (T : Nat)
    (table : Array (Array (Array (Option TV)))) :
    forwardSources (circuit r) T table 3 = [forwardRead T table (some (1, 1))] := by
  simp [forwardSources, runPrim, runDrivers, circuit, constantPrimitive, Prim.arity,
    Netlist.driver, List.findIdx?_cons]

/-- Scheduling legality follows from the two concrete source wires. -/
theorem circuit_topological (r : Resolved) : RunTopological (circuit r) := by
  intro i hi j hj s q hd
  have hi' : i < 4 := by simpa [circuit] using hi
  interval_cases i
  · simp [runPrim, circuit, constantPrimitive, Prim.arity] at hj
  · simp [runPrim, circuit, constantPrimitive, Prim.arity] at hj
  · have hj1 : j < 1 := by simpa only [runPrim_two, Prim.arity] using hj
    have hj' : j = 0 := by omega
    subst j
    simp [runDrivers, circuit, constantPrimitive, Prim.arity, Netlist.driver,
      List.findIdx?_cons] at hd
    omega
  · have hj1 : j < 1 := by simpa only [runPrim_three, Prim.arity] using hj
    have hj' : j = 0 := by omega
    subst j
    simp [runDrivers, circuit, constantPrimitive, Prim.arity, Netlist.driver,
      List.findIdx?_cons] at hd
    omega

private theorem outport_run (ins : Array (Array (Option TV))) (T k : Nat)
    (xs : Array (Option TV)) :
    runBlockStreams ins T (.outport k) [xs] = #[xs] := rfl

private theorem forward_table (r : Resolved) (ins : Array (Array (Option TV))) (T : Nat) :
    forwardPrefix (circuit r) ins T 4 =
      #[#[stream r.sin T], #[stream r.cos T], #[stream r.sin T], #[stream r.cos T]] := by
  simp [forwardPrefix, sources_zero, sources_one, sources_two, sources_three,
    runPrim_zero, runPrim_one, runPrim_two, runPrim_three,
    constant_run, forwardRead, outport_run]

/-- Actual optimized Netlist.run, not recursive eval or a replacement
interpreter, executes both Constant children and source-ordered outports. -/
theorem circuit_run (r : Resolved) (ins : Array (Array (Option TV))) (T : Nat) :
    (circuit r).run ins T = #[stream r.sin T, stream r.cos T] := by
  rw [run_eq_schedule, runSchedule_forwardPrefix (circuit r) ins T
    (circuit_topological r) (by simp [circuit])]
  change runCollect (circuit r) T ((forwardPrefix (circuit r) ins T 4).map some) = _
  rw [forward_table]
  simp [runCollect, circuit, constantPrimitive, List.findIdx?_cons,
    show Array.range 2 = #[0, 1] by decide]

theorem empty_run (ins : Array (Array (Option TV))) (T : Nat) :
    empty.run ins T = #[] := by
  rw [run_eq_schedule]
  simp [empty, runCollect]

/-- Complete execution contract over every requested integer width, both
effective descriptors, arbitrary optional external arrays, and every horizon.
No child-correctness, coefficient correctness or output-production premise. -/
theorem full_contract (p : Request) (r : Resolved)
    (ins : Array (Array (Option TV))) (T : Nat) :
    (full p r).run ins T = spec p r T ∧
    (value r.sin).ty = r.sin.ty ∧ (value r.cos).ty = r.cos.ty ∧
    (value r.sin).bits < 2 ^ r.sin.ty.w ∧
    (value r.cos).bits < 2 ^ r.cos.ty.w := by
  refine ⟨?_, rfl, rfl, constant_bits_lt r.sin, constant_bits_lt r.cos⟩
  by_cases hz : p.nBits = 0
  · simp [full, spec, hz, empty_run]
  · simp [full, spec, hz, circuit_run]

/-- Exactly two public streams for construction, each containing T+1 samples;
the cleared branch has no streams. There is no runtime valid sideband. -/
theorem output_shape (p : Request) (r : Resolved)
    (ins : Array (Array (Option TV))) (T : Nat) :
    ((full p r).run ins T).size = (if p.nBits = 0 then 0 else 2) ∧
    (p.nBits ≠ 0 → ∀ port < 2,
      (((full p r).run ins T)[port]?.getD #[]).size = T + 1) := by
  rw [(full_contract p r ins T).1]
  constructor
  · by_cases hz : p.nBits = 0 <;> simp [spec, hz]
  · intro hz port hp
    interval_cases port <;> simp [spec, hz, stream]

/-- Public sample identity uses the requested public port and exact clock
index. Invalid ports and out-of-horizon samples are absent in the finite model. -/
theorem output_presence (p : Request) (r : Resolved)
    (ins : Array (Array (Option TV))) (T port t : Nat) :
    sample ((full p r).run ins T) port t =
      if p.nBits = 0 then none
      else if port = 0 ∧ t ≤ T then some (value r.sin)
      else if port = 1 ∧ t ≤ T then some (value r.cos)
      else none := by
  rw [(full_contract p r ins T).1]
  by_cases hz : p.nBits = 0
  · simp [spec, hz, sample]
  · by_cases hp0 : port = 0
    · subst port
      by_cases ht : t ≤ T <;>
        simp [spec, hz, sample, stream, ht]
    · by_cases hp1 : port = 1
      · subst port
        by_cases ht : t ≤ T <;>
          simp [spec, hz, sample, stream, ht]
      · have hp : ¬port < 2 := by omega
        have hnone : (#[stream r.sin T, stream r.cos T])[port]? = none :=
          Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt hp)
        simp [spec, hz, sample, hp0, hp1, hnone]

/-- Changing the horizon and any irrelevant external history preserves every
already represented clock. This supplies consistent unbounded operation. -/
theorem prefix_consistency (p : Request) (r : Resolved)
    (ins other : Array (Array (Option TV))) (T U port t : Nat)
    (ht : t ≤ T) (hu : t ≤ U) :
    sample ((full p r).run ins T) port t = sample ((full p r).run other U) port t := by
  simp [output_presence, ht, hu]

theorem input_independence (p : Request) (r : Resolved)
    (ins other : Array (Array (Option TV))) (T : Nat) :
    (full p r).run ins T = (full p r).run other T := by
  rw [(full_contract p r ins T).1, (full_contract p r other T).1]

theorem zero_priority (phase : String) (r : Resolved)
    (ins : Array (Array (Option TV))) (T : Nat) :
    (full ⟨0, phase⟩ r).run ins T = #[] := by simp [full, empty_run]

theorem negative_width_forwarded (p : Request) (r : Resolved) (hn : p.nBits < 0) :
    full p r = circuit r := by simp [full, ne_of_lt hn]

/-- One useful, signed Q1.n configuration for every positive effective width.
The resolved pair represents exactly (-1, 0), the ideal quarter-turn values;
this witness does not assert that a vendor frontend produced the descriptors. -/
def useful (n : Nat) : Resolved :=
  ⟨⟨{w := n + 1, arith := .signed, bp := n}, -(2 : Int) ^ n⟩,
   ⟨{w := n + 1, arith := .signed, bp := n}, 0⟩⟩

theorem useful_codes (n : Nat) :
    code (useful n).sin = -(2 : Int) ^ n ∧ code (useful n).cos = 0 := by
  have hp : (0 : Int) < 2 ^ n := by positivity
  constructor
  · apply in_range_exact
    · change -(2 : Int) ^ n ≤ -(2 : Int) ^ n
      exact le_refl _
    · change -(2 : Int) ^ n ≤ (2 : Int) ^ n - 1
      omega
  · apply in_range_exact
    · change -(2 : Int) ^ n ≤ 0
      omega
    · change (0 : Int) ≤ (2 : Int) ^ n - 1
      omega

theorem productive_witness (n T t : Nat) (ht : t ≤ T)
    (ins : Array (Array (Option TV))) :
    AsRequested ⟨(n : Int) + 1, "pi/2"⟩ (useful n) ∧
    sample ((full ⟨(n : Int) + 1, "pi/2"⟩ (useful n)).run ins T) 0 t =
      some (value (useful n).sin) ∧
    sample ((full ⟨(n : Int) + 1, "pi/2"⟩ (useful n)).run ins T) 1 t =
      some (value (useful n).cos) ∧
    (value (useful n).sin).val = -(2 : Int) ^ n ∧ (value (useful n).cos).val = 0 := by
  have hn : (n : Int) + 1 ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [AsRequested, useful]
  · simp [output_presence, hn, ht]
  · simp [output_presence, hn, ht]
  · rw [constant_decoded _ (by simp [useful])]
    exact (useful_codes n).1
  · rw [constant_decoded _ (by simp [useful])]
    exact (useful_codes n).2

def distinguishing : Resolved :=
  ⟨⟨{w := 4, arith := .signed, bp := 3}, -2⟩,
   ⟨{w := 4, arith := .signed, bp := 3}, 3⟩⟩

theorem port_order_witness (ins : Array (Array (Option TV))) :
    sample ((full ⟨4, "resolved witness"⟩ distinguishing).run ins 0) 0 0 =
      some ⟨{w := 4, arith := .signed, bp := 3}, 14⟩ ∧
    sample ((full ⟨4, "resolved witness"⟩ distinguishing).run ins 0) 1 0 =
      some ⟨{w := 4, arith := .signed, bp := 3}, 3⟩ := by
  simp [output_presence]; decide

/-- Positive one cannot be represented by a signed Q1.n word; the repository
Constant saturates a resolved positive endpoint to the greatest positive code. -/
theorem positive_endpoint_saturates (n : Nat) :
    code ⟨{w := n + 1, arith := .signed, bp := n}, (2 : Int) ^ n⟩ =
      (2 : Int) ^ n - 1 := by
  have hp : (0 : Int) < 2 ^ n := by positivity
  change max (-(2 : Int) ^ n) (min ((2 : Int) ^ n - 1) ((2 : Int) ^ n)) =
    (2 : Int) ^ n - 1
  rw [min_eq_left (by omega), max_eq_right (by omega)]

/-- Width zero has one possible bit pattern. The signed saturation interval
uses Nat subtraction and may contain -1, so decoded=clamped needs positive width. -/
theorem zero_width_decode_obstruction :
    let c : ConstantData := ⟨{w := 0, arith := .signed}, -1⟩
    code c = -1 ∧ (value c).bits = 0 ∧ (value c).val = 0 ∧ (value c).val ≠ code c := by
  decide

/-- Effective Boolean descriptors follow the repository's unsigned convention,
even when their arithmetic tag is signed. -/
theorem boolean_resolution_witness :
    let c : ConstantData := ⟨{w := 1, arith := .signed, bool := true}, -1⟩
    code c = 0 ∧ (value c).bits = 0 := by decide

/-- Requested text does not secretly supply a vendor coefficient theorem:
changing it while keeping resolved descriptors leaves this resolved execution. -/
theorem phase_resolution_boundary (w : Int) (a b : String) (r : Resolved)
    (ins : Array (Array (Option TV))) (T : Nat) :
    (full ⟨w, a⟩ r).run ins T = (full ⟨w, b⟩ r).run ins T := rfl

/-! ## Ordered editor actions

Search results describe the direct parent, handle and source reported by
Simulink. The four requested names need no slash escaping. -/

inductive Link where
  | inactive (ancestor : String)
  | resolved (reference : String)
  | unlinked (kind : String)
  | implicitLink (ancestor kind : String)
  | other

def builtinSource (k : String) : String :=
  if k == "SubSystem" || k == "S-Function" then "" else "built-in/" ++ k

def linkSource : Link → String
  | .inactive a | .resolved a => a
  | .unlinked k => builtinSource k
  | .implicitLink a k => if a.isEmpty then builtinSource k else a
  | .other => ""

structure Found where
  parent : String
  name : String
  handle : Nat
  link : Link

inductive Reuse where
  | create | keep | replace | forced | multiple

def reuse (parent name ref : String) (found : List Found) (force : Bool) : Reuse :=
  let children := found.filter (fun b => b.name == name && b.parent == parent)
  match (children.map Found.handle).eraseDups with
  | [] => .create
  | [_] =>
    let src := children.head?.map (fun b => linkSource b.link) |>.getD ""
    let normalized := src.toList.map fun c => if c.toNat == 10 then Char.ofNat 32 else c.toLower
    if normalized == ref.toList.map Char.toLower then .keep
    else if force then .forced else .replace
  | _ => .multiple

theorem reuse_contract (force : Bool) :
    let b : Found := ⟨"top", "sin", 1, .unlinked "Outport"⟩
    let decideReuse := reuse "top" "sin" "built-in/Outport"
    decideReuse [{b with parent := "parent"}, {b with name := "cos"}] force = .create ∧
    decideReuse [b, b] force = .keep ∧
    decideReuse [b, {b with handle := 2}] force = .multiple ∧
    decideReuse [{b with link := .inactive "BUILT-IN/Outport"}] force = .keep ∧
    decideReuse [{b with link := .resolved "other"}] false = .replace ∧
    decideReuse [{b with link := .implicitLink "" "Outport"}] force = .keep ∧
    decideReuse [{b with link := .implicitLink "other" "Outport"}] true = .forced ∧
    linkSource (.unlinked "SubSystem") = "" ∧ linkSource (.unlinked "S-Function") = "" ∧
    linkSource .other = "" := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

structure Editor where
  parent : String
  mask : String
  library : Bool
  found : List Found
  force : Bool
  data : UserData
  drawing : Netlist Nat

inductive Action where
  | checkMask (expected : String)
  | mismatch
  | checkEdit (name : String) (result : Validation)
  | compareKey (key : Mat)
  | hit (old : Netlist Nat) (data : UserData)
  | munge (disableLink : Bool)
  | readVar (name : String) (result : Option Mat)
  | invalidateCache (data : UserData)
  | deleteLines
  | reuseChild (name ref : String) (decision : Reuse)
  | setParams (name : String) (params : List (String × String))
  | wire (src dst routing : String)
  | clean
  | save (requested : Netlist Nat) (data : UserData)

def child (e : Editor) (name ref : String) (params : List (String × String))
    (rest : List Action) : List Action :=
  let d := reuse e.parent name ref e.found e.force
  .reuseChild name ref d :: match d with
    | .multiple => []
    | _ => .setParams name params :: rest

def draw (e : Editor) (r : Resolved) (rest : List Action) : List Action :=
  child e "const1" "xbsIndex_r4/Constant" (constantPrimitive true r.sin).params <|
  child e "const" "xbsIndex_r4/Constant" (constantPrimitive false r.cos).params <|
  child e "sin" "built-in/Outport" [("Port", "1"), ("Position", "[235 48 265 62]")] <|
  child e "cos" "built-in/Outport" [("Port", "2"), ("Position", "[235 78 265 92]")] <|
  .wire "const1/1" "sin/1" "on" :: .wire "const/1" "cos/1" "on" :: rest

theorem construction_order (e : Editor) (r : Resolved) (tail : List Action) :
    draw e r tail =
      (child e "const1" "xbsIndex_r4/Constant"
        [("const", "-imag(exp(double(phase)*1j))"), ("n_bits", "double(n_bits)"),
         ("bin_pt", "double(n_bits) - 1"), ("explicit_period", "on"),
         ("Position", "[145 37 205 63]")] <|
       child e "const" "xbsIndex_r4/Constant"
        [("const", "real(exp(double(phase)*1j))"), ("n_bits", "double(n_bits)"),
         ("bin_pt", "double(n_bits) - 1"), ("explicit_period", "on"),
         ("Position", "[145 77 205 103]")] <|
       child e "sin" "built-in/Outport" [("Port", "1"), ("Position", "[235 48 265 62]")] <|
       child e "cos" "built-in/Outport" [("Port", "2"), ("Position", "[235 78 265 92]")] <|
       .wire "const1/1" "sin/1" "on" :: .wire "const/1" "cos/1" "on" :: tail) := rfl

theorem child_dispatch (e : Editor) (n ref : String) (ps tail) :
    child e n ref ps tail =
      let d := reuse e.parent n ref e.found e.force
      .reuseChild n ref d :: match d with
        | .multiple => []
        | _ => .setParams n ps :: tail := rfl

def redraw (e : Editor) (w p : Mat) (h : Nat) (r : Resolved) : List Action :=
  let key := callbackArgs w p
  let width := getVar "n_bits" key
  let data := saveState e.library h w p
  .munge (!e.library) :: .readVar "n_bits" width :: .readVar "phase" (getVar "phase" key) ::
    .invalidateCache (invalidate e.data) :: .deleteLines ::
    if isequal (width.getD missing) (scalar .double 0) then [.clean, .save empty data]
    else draw e r [.clean, .save (circuit r) data]

def callback (e : Editor) (w p : EditField) (h : Nat) (r : Resolved) : List Action :=
  let key := callbackArgs w.value p.value
  .checkMask "lo_const" ::
    if e.mask != "lo_const" then [.mismatch] else
    .checkEdit "n_bits" (validate w) :: match validate w with
    | .ok => .checkEdit "phase" (validate p) :: match validate p with
      | .ok => .compareKey key ::
          if sameState e.data h key then [.hit e.drawing e.data]
          else redraw e w.value p.value h r
      | _ => []
    | _ => []

theorem callback_order (e : Editor) (w p : EditField) (h : Nat) (r : Resolved) :
    callback e w p h r =
      let args := callbackArgs w.value p.value
      .checkMask "lo_const" ::
        if e.mask != "lo_const" then [.mismatch] else
        .checkEdit "n_bits" (validate w) :: match validate w with
        | .ok => .checkEdit "phase" (validate p) :: match validate p with
          | .ok => .compareKey args ::
              if sameState e.data h args then [.hit e.drawing e.data]
              else redraw e w.value p.value h r
          | _ => []
        | _ => [] := rfl

theorem valid_callback (e : Editor) (w p : EditField) (h : Nat) (r : Resolved)
    (hm : e.mask = "lo_const") (hw : validate w = .ok) (hp : validate p = .ok) :
    callback e w p h r =
      [.checkMask "lo_const", .checkEdit "n_bits" .ok, .checkEdit "phase" .ok,
       .compareKey (callbackArgs w.value p.value)] ++
        (if sameState e.data h (callbackArgs w.value p.value) then [.hit e.drawing e.data]
         else redraw e w.value p.value h r) := by
  simp [callback, hm, hw, hp]

theorem redraw_order (e : Editor) (w p : Mat) (h : Nat) (r : Resolved) :
    redraw e w p h r =
      [.munge (!e.library), .readVar "n_bits" (some w), .readVar "phase" (some p),
       .invalidateCache (invalidate e.data), .deleteLines] ++
      (if isequal w (scalar .double 0) then [.clean, .save empty (saveState e.library h w p)]
       else draw e r [.clean, .save (circuit r) (saveState e.library h w p)]) := rfl

theorem width_zero_test (c : Numeric) (w : Int) :
    isequal (scalar c w) (scalar .double 0) = true ↔ w = 0 := by
  simp [isequal, isequaln, scalar, frames, hasNaN]

/-- The caller's evaluated width chooses exactly the same requested drawing
as full, while the cache retains both evaluated arguments before casting. -/
theorem redraw_full (e : Editor) (q : Request) (c : Numeric) (p : Mat) (h : Nat) (r : Resolved) :
    let w := scalar c q.nBits
    let finish := [Action.clean, Action.save (full q r) (saveState e.library h w p)]
    redraw e w p h r =
      [.munge (!e.library), .readVar "n_bits" (some w), .readVar "phase" (some p),
       .invalidateCache (invalidate e.data), .deleteLines] ++
      (if q.nBits = 0 then finish else draw e r finish) := by
  simp only [redraw_order, width_zero_test, full]
  split <;> rfl

end Casper.LoConst

namespace Casper.LoConst
namespace Simulink
open Casper.Simulink

def inputs : Ports := Casper.Simulink.empty

/-- Zero width clears the drawing. Otherwise the ports are sine then cosine. -/
def outputs (p : Request) (r : Resolved) : Ports :=
  ⟨Fin (if p.nBits = 0 then 0 else 2),
    fun i => if i.val = 0 then r.sin.ty else r.cos.ty, false⟩

def frame (p : Request) (r : Resolved) (t : Nat) (bank : Bridge.Bank) :
    PortFrame (outputs p r) :=
  ⟨fun i => Bridge.unpack ((outputs p r).ty i) (sample bank i.val t), false⟩

def block (p : Request) (r : Resolved) : SimulinkBlock inputs (outputs p r) :=
  ⟨fun _ t => frame p r t ((full p r).run #[] t)⟩

theorem spec (p : Request) (r : Resolved) :
    Spec (block p r) (fun _ t => frame p r t (Casper.LoConst.spec p r t)) := by
  intro _
  funext t
  exact congrArg (frame p r t) (full_contract p r #[] t).1

end Simulink
end Casper.LoConst
