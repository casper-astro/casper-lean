import CasperLean.Blocks.BusRegisterContract
import CasperLean.Blocks.BusRegisterInterface
import CasperLean.Blocks.BusRegisterValidation
import CasperLean.Blocks.BusRegisterProvenance
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

namespace BusRegister

/-- The checked public contract retains initializer errors. The successful empty
configuration has no interface; positive configurations use the independent
history specification. This definition does not call a generator or runner. -/
def resolvedContract (ws : List ℤ) (r e m : Bool) (ins : Outputs) (T : ℕ) :
    Except String Outputs :=
  if ws=[] then .ok #[]
  else if ∀ w∈ws, 0<w then
    if (ws.map Int.toNat).sum ≤ 2^53 then .ok (specStreams (ws.map Int.toNat) r e m ins T)
    else .error "Total bus width exceeds the exact integer range for Slice offsets"
  else .error "bus_register_init: invalid n_bits"

/-- Complete checked-entry-point contract, including empty success and every
nonpositive integer error. There is no child, scheduling, or refinement premise. -/
theorem resolved_contract (ws : List ℤ) (r e m : Bool) (ins : Outputs) (T : ℕ) :
    (busRegisterResolved ws r e m).map (fun nl => nl.run ins T)=
      resolvedContract ws r e m ins T := by
  by_cases hn : ws=[]
  · subst ws
    simp only [busRegisterResolved,resolvedContract,
      Except.map]
    simp [empty,Netlist.run]
  · by_cases hp : ∀ w∈ws, 0<w
    · have hlen : 0<(ws.map Int.toNat).length := by
        simpa using List.length_pos_iff.mpr hn
      have hw : ∀ w∈ws.map Int.toNat, 0<w := by
        intro w hm
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
        exact Int.pos_iff_toNat_pos.mp (hp z hz)
      simp only [busRegisterResolved,resolvedContract,ite_eq_right hn,ite_eq_left hp,fits_zero]
      split <;> simp only [Except.map,drawing_run_contract _ hlen hw]
    · simp only [busRegisterResolved,resolvedContract,ite_eq_right hn,ite_eq_right hp,Except.map]

/-- The source's raw integer-mask adapter covers both real and doubled complex
lanes and all sixteen switch settings, including rejected negative widths. -/
theorem integer_mask_contract (p : BusRegisterP) (ins : Outputs) (T : ℕ) :
    (busRegister p).map (fun nl => nl.run ins T)=
      resolvedContract (widths p) p.reset p.enable p.misc ins T :=
  resolved_contract _ _ _ _ _ _

/-- Positive inputs may exceed the child's inclusive Slice limit. -/
theorem rejected_child (ws : List ℤ) (r e m : Bool) (hp : ∀ w∈ws, 0<w)
    (h : 2^53 < (ws.map Int.toNat).sum) :
    busRegisterResolved ws r e m =
      .error "Total bus width exceeds the exact integer range for Slice offsets" := by
  have hn : ws ≠ [] := by intro he; simp [he] at h
  simp only [busRegisterResolved,ite_eq_right hn,ite_eq_left hp,fits_zero,ite_eq_right (not_le.mpr h)]

/-- Internal register output tables are those of the actual parent schedule,
not a separately evaluated reference circuit. -/
theorem register_table_contract (ws : List ℕ) (hn : 0<ws.length)
    (hw : ∀ w∈ws,0<w) (r e m : Bool) (ins : Outputs) (T q : ℕ) (hq : q<ws.length) :
    (runSchedule (drawing ws r e m) ins T)[index ws r e m (.reg q)]?=
      some (some #[(List.range (T+1)).toArray.map (laneSpec ws r e ins q)]) := by
  rw [schedule]
  simp [table_get ws r e m ins T (.reg q) (by simp [nodes,hq]),streams,
    lane_run ws hn hw r e ins T q hq]

def laneLive (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) : Bool :=
  BusRegisterHistory.live r e (dataHistory ws ins q) (resetHistory ws.length ins q)
    (enableHistory ws.length r ins q) t

def laneSupplied (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) : Bool :=
  BusRegisterHistory.supplied r e (dataHistory ws ins q t)
    (resetHistory ws.length ins q t) (enableHistory ws.length r ins q t)

def resetAt (N : ℕ) (r : Bool) (ins : Outputs) (q t : ℕ) : Bool :=
  BusRegisterHistory.resetActive r (resetHistory N ins q t)

def enableAt (N : ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) : Bool :=
  BusRegisterHistory.enableActive e (enableHistory N r ins q t)

theorem laneLive_succ (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) :
    laneLive ws r e ins q (t+1)=
      (laneLive ws r e ins q t && laneSupplied ws r e ins q t) :=
  BusRegisterHistory.live_succ _ _ _ _ _ _

theorem lane_state (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) :
    laneSpec ws r e ins q t=BusRegisterHistory.registerState r e
      (dataHistory ws ins q) (resetHistory ws.length ins q)
      (enableHistory ws.length r ins q) t :=
  (BusRegisterHistory.registerState_eq_historySpec _ _ _ _ _ _).symm

/-- Proof-only causal annotation of the actual lane register. Erasing the
annotation preserves the existing model; no public hardware port is added. -/
def laneAnnotated (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) :
    Option BusRegisterProvenance.Annotated :=
  BusRegisterProvenance.annotatedState r e (dataHistory ws ins q)
    (resetHistory ws.length ins q) (enableHistory ws.length r ins q) t

theorem lane_annotated_erase (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) :
    (laneAnnotated ws r e ins q t).map Prod.fst = laneSpec ws r e ins q t := by
  rw [lane_state]
  exact BusRegisterProvenance.annotatedState_erase _ _ _ _ _ _

/-- The operational tag follows the independent event search. Equal payloads
are never used to infer which reset or load event produced the stored value. -/
theorem lane_annotated_origin (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) :
    (laneAnnotated ws r e ins q t).map Prod.snd =
      if laneLive ws r e ins q t then some (laneOrigin ws.length r e ins q t)
      else none :=
  BusRegisterProvenance.annotatedState_origin _ _ _ _ _ _

/-- The actual parent schedule's lane table is the value erasure of operational
ghost execution, whose tags equal the independent history for every clock. -/
theorem register_table_provenance (ws : List ℕ) (hn : 0<ws.length)
    (hw : ∀ w∈ws,0<w) (r e m : Bool) (ins : Outputs) (T q : ℕ) (hq : q<ws.length) :
    (runSchedule (drawing ws r e m) ins T)[index ws r e m (.reg q)]?=
      some (some #[(List.range (T+1)).toArray.map
        (fun t => (laneAnnotated ws r e ins q t).map Prod.fst)]) ∧
    ∀ t,(laneAnnotated ws r e ins q t).map Prod.snd =
      if laneLive ws r e ins q t then some (laneOrigin ws.length r e ins q t)
      else none := by
  constructor
  · simpa only [lane_annotated_erase] using
      register_table_contract ws hn hw r e m ins T q hq
  · exact lane_annotated_origin ws r e ins q

/-- The actual packed public runner output is composed from the erased
operational lane states. This connects the causal annotations to `Netlist.run`
without adding an identity port or assuming a child refinement. -/
theorem data_output_provenance (ws : List ℕ) (hn : 0<ws.length)
    (hw : ∀ w∈ws,0<w) (r e m : Bool) (ins : Outputs) (T t : ℕ) (ht : t≤T) :
    (((drawing ws r e m).run ins T)[0]?.bind (·[t]?)).getD none=
      packSample ((List.range ws.length).map
        (fun q => (laneAnnotated ws r e ins q t).map Prod.fst)) := by
  rw [data_output ws hn hw r e m ins T t ht]
  simp only [lane_annotated_erase, dataSpec]

theorem lane_annotated_load (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ)
    (hl : laneLive ws r e ins q t=true) (hs : laneSupplied ws r e ins q t=true)
    (hr : resetAt ws.length r ins q t=false) (he : enableAt ws.length r e ins q t=true) :
    laneAnnotated ws r e ins q (t+1)=
      (dataHistory ws ins q t).map (fun v => (v,BusRegisterHistory.Origin.loadedAt t)) :=
  BusRegisterProvenance.annotated_load _ _ _ _ _ _ hl hs hr he

theorem lane_startup (ws : List ℕ) (r e : Bool) (ins : Outputs) (q : ℕ) :
    laneSpec ws r e ins q 0=(dataHistory ws ins q 0).map BusRegisterHistory.zero := by
  rw [lane_state,BusRegisterHistory.registerState_zero]

/-- Presence is an exact input-history predicate. No conclusion about an output
is assumed: startup data and all previous active ports are inspected. -/
theorem lane_presence (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) :
    (laneSpec ws r e ins q t).isSome=laneLive ws r e ins q t := by
  rw [lane_state,BusRegisterHistory.registerState_isSome]
  rfl

/-- Full state transition, including reset priority and the interpreter's
permanent absence convention. It imposes no well-formedness hypothesis. -/
theorem lane_transition (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ) :
    laneSpec ws r e ins q (t+1)=
      if laneLive ws r e ins q t && laneSupplied ws r e ins q t then
        if resetAt ws.length r ins q t then
          (dataHistory ws ins q t).map BusRegisterHistory.zero
        else if enableAt ws.length r e ins q t then dataHistory ws ins q t
        else laneSpec ws r e ins q t
      else none := by
  simp only [lane_state,BusRegisterHistory.registerState,BusRegisterHistory.primitive_step,
    BusRegisterHistory.registerState_isSome]
  rfl

/-- Every enabled, non-reset input event appears after exactly one clock. Its
provenance clock is proved independently of any equality of input payloads. -/
theorem lane_load_delivery (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ)
    (hl : laneLive ws r e ins q t=true) (hs : laneSupplied ws r e ins q t=true)
    (hr : resetAt ws.length r ins q t=false) (he : enableAt ws.length r e ins q t=true) :
    laneSpec ws r e ins q (t+1)=dataHistory ws ins q t ∧
    laneOrigin ws.length r e ins q (t+1)=.loadedAt t := by
  refine ⟨by simp [lane_transition,hl,hs,hr,he],?_⟩
  exact BusRegisterHistory.origin_load _ _ _ _ _ hr he

/-- A simultaneous reset and stall (or reset and load) is a reset event. -/
theorem lane_reset_priority (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ)
    (hl : laneLive ws r e ins q t=true) (hs : laneSupplied ws r e ins q t=true)
    (hr : resetAt ws.length r ins q t=true) :
    laneSpec ws r e ins q (t+1)=(dataHistory ws ins q t).map BusRegisterHistory.zero ∧
    laneOrigin ws.length r e ins q (t+1)=.resetAt t := by
  exact ⟨by simp [lane_transition,hl,hs,hr],BusRegisterHistory.origin_reset _ _ _ _ _ hr⟩

theorem lane_hold (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t : ℕ)
    (hl : laneLive ws r e ins q t=true) (hs : laneSupplied ws r e ins q t=true)
    (hr : resetAt ws.length r ins q t=false) (he : enableAt ws.length r e ins q t=false) :
    laneSpec ws r e ins q (t+1)=laneSpec ws r e ins q t ∧
    laneOrigin ws.length r e ins q (t+1)=laneOrigin ws.length r e ins q t := by
  refine ⟨by simp [lane_transition,hl,hs,hr,he],?_⟩
  exact BusRegisterHistory.origin_quiet r e _ _ t 1 (by
    intro k hk;have hk0 : k=0 := by omega
    simpa [hk0,resetAt,enableAt] using And.intro hr he)

/-- A missing register state never recovers, even when later cycles reset it.
This is the optional-value interpreter boundary, not physical missing wires. -/
theorem lane_poison (ws : List ℕ) (r e : Bool) (ins : Outputs) (q t n : ℕ)
    (h : laneSpec ws r e ins q t=none) : laneSpec ws r e ins q (t+n)=none := by
  rw [lane_state] at h ⊢
  exact BusRegisterHistory.registerState_none_add _ _ _ _ _ _ _ h

/-- Per-lane event order is chronological. A stalled stored event may be observed
on several clocks; this block has no packet queue or de-duplication protocol. -/
theorem lane_order (N : ℕ) (r e : Bool) (ins : Outputs) (q : ℕ) :
    Monotone (fun t => (laneOrigin N r e ins q t).stamp) ∧
    ∀ t,(laneOrigin N r e ins q t).stamp≤t :=
  ⟨BusRegisterHistory.origin_stamp_mono _ _ _ _,BusRegisterHistory.origin_stamp_le _ _ _ _⟩

/-- Input arrays may be extended or replaced after this observed prefix. -/
theorem lane_prefix (ws : List ℕ) (r e : Bool) (ins ins' : Outputs) (q t : ℕ)
    (h : ∀ p k,k≤t → sample ins p k=sample ins' p k) :
    laneSpec ws r e ins q t=laneSpec ws r e ins' q t := by
  apply BusRegisterHistory.historySpec_congr_prefix
  · intro k hk;simp [dataHistory,h 1 k hk]
  · intro k hk;simp [resetHistory,h resetPort k hk]
  · intro k hk;simp [enableHistory,h (enablePort r) k hk]

theorem data_prefix (ws : List ℕ) (r e : Bool) (ins ins' : Outputs) (t : ℕ)
    (h : ∀ p k,k≤t → sample ins p k=sample ins' p k) :
    dataSpec ws r e ins t=dataSpec ws r e ins' t := by
  unfold dataSpec
  congr 1
  apply List.map_congr_left
  intro q hq
  exact lane_prefix ws r e ins ins' q t h

theorem misc_prefix (r e : Bool) (ins ins' : Outputs) (t : ℕ)
    (h : ∀ p k,k≤t → sample ins p k=sample ins' p k) :
    miscSpec r e ins t=miscSpec r e ins' t := by
  simp [miscSpec,h (miscPort r e) t (by omega),h (miscPort r e) (t-1) (by omega)]

/-- Data, reset and enable histories may change arbitrarily without affecting
misc. Only the two misc samples relevant to the Delay are constrained. -/
theorem misc_controls_irrelevant (ws : List ℕ) (hn : 0<ws.length)
    (hw : ∀ w∈ws,0<w) (r e : Bool) (ins ins' : Outputs) (T t : ℕ) (ht : t≤T)
    (hnow : sample ins (miscPort r e) t=sample ins' (miscPort r e) t)
    (hprev : sample ins (miscPort r e) (t-1)=sample ins' (miscPort r e) (t-1)) :
    (((drawing ws r e true).run ins T)[1]?.bind (·[t]?)).getD none=
      (((drawing ws r e true).run ins' T)[1]?.bind (·[t]?)).getD none := by
  rw [misc_output ws hn hw r e ins T t ht,misc_output ws hn hw r e ins' T t ht]
  simp [miscSpec,hnow,hprev]

/-- Consistency for arbitrary finite prefixes, including different array
representations and horizons. This justifies unbounded stream operation. -/
theorem run_prefix (ws : List ℕ) (hn : 0<ws.length) (hw : ∀ w∈ws,0<w)
    (r e m : Bool) (ins ins' : Outputs) (T U t : ℕ) (ht : t≤T) (hu : t≤U)
    (h : ∀ p k,k≤t → sample ins p k=sample ins' p k) :
    (((drawing ws r e m).run ins T)[0]?.bind (·[t]?)).getD none=
      (((drawing ws r e m).run ins' U)[0]?.bind (·[t]?)).getD none ∧
    (m=true → (((drawing ws r e m).run ins T)[1]?.bind (·[t]?)).getD none=
      (((drawing ws r e m).run ins' U)[1]?.bind (·[t]?)).getD none) := by
  constructor
  · rw [data_output ws hn hw r e m ins T t ht,data_output ws hn hw r e m ins' U t hu]
    exact data_prefix ws r e ins ins' t h
  · intro hm;subst m
    rw [misc_output ws hn hw r e ins T t ht,misc_output ws hn hw r e ins' U t hu]
    exact misc_prefix r e ins ins' t h

end BusRegister
end Casper.Blocks

namespace Casper.Blocks.BusRegister.Mask
open Casper.HW

def flag (b : Bool) := text (if b then "on" else "off")

def defaults : Args :=
  [("drawing_revision",scalar 4),("n_bits",scalar 8),("reset",text "on"),
   ("cmplx",text "on"),("enable",text "on"),("misc",text "on")]

def callback (x : Value) (r e c m : Bool) : Args :=
  [("reset",flag r),("enable",flag e),("cmplx",flag c),("n_bits",x),("misc",flag m)]

def libraryArgs := callback (.array .double 0 0 []) true true true true

def parent (a : Args) : Args := ("defaults",key defaults) :: a

def expandDefaults : Args :=
  [("mode",text "divisions of equal size"),("outputNum",scalar 2),("outputWidth",scalar 8),
   ("outputBinaryPt",scalar 7),("outputArithmeticType",scalar 1),
   ("outputToWorkspace",text "off"),("variablePrefix",text "out"),
   ("outputToModelAsWell",text "off"),("block_version",scalar 1),("draw_version",scalar 3)]

def doubles (ws : List ℕ) : Value :=
  .array .double 1 ws.length (ws.map fun (w : ℕ) => number w)

def expandArgs (mode : String) (n w bp t : Value) : Args :=
  [("defaults",key expandDefaults),("mode",text mode),("outputNum",n),("outputWidth",w),
   ("outputBinaryPt",bp),("outputArithmeticType",t),("show_format",text "on"),
   ("outputToWorkspace",text "off"),("variablePrefix",text ""),("outputToModelAsWell",text "on")]

/-- The arbitrary-size data mask does not assign outputNum. It remains
in the key even though bus_expand uses length(outputWidth) to draw. -/
def dataArgs (ws : List ℕ) (inherited : Value) :=
  let zeros := doubles (List.replicate ws.length 0)
  expandArgs "divisions of arbitrary size" inherited (doubles ws) zeros zeros

def controlArgs (n : ℕ) :=
  expandArgs "divisions of equal size" (scalar n) (scalar 1) (scalar 0) (scalar 2)

def createArgs (n : ℕ) : Args :=
  [("defaults",key [("inputNum",scalar 2)]),("inputNum",scalar n)]

theorem parent_arguments (x : Value) (r e c m : Bool) :
    parent (callback x r e c m) =
      [("defaults",key [("drawing_revision",scalar 4),("n_bits",scalar 8),("reset",text "on"),
        ("cmplx",text "on"),("enable",text "on"),("misc",text "on")]),
       ("reset",flag r),("enable",flag e),("cmplx",flag c),("n_bits",x),("misc",flag m)] ∧
    libraryArgs = [("reset",text "on"),("enable",text "on"),("cmplx",text "on"),
      ("n_bits",.array .double 0 0 []),("misc",text "on")] ∧
    flag false = text "off" ∧ flag true = text "on" ∧
    scalar 4 = .array .double 1 1 [number 4] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem child_arguments (ws : List ℕ) (u : Value) :
    let n := ws.length
    let zero := Value.array .double 1 n (List.replicate n (number 0))
    expandDefaults =
      [("mode",text "divisions of equal size"),("outputNum",scalar 2),("outputWidth",scalar 8),
       ("outputBinaryPt",scalar 7),("outputArithmeticType",scalar 1),
       ("outputToWorkspace",text "off"),("variablePrefix",text "out"),
       ("outputToModelAsWell",text "off"),("block_version",scalar 1),("draw_version",scalar 3)] ∧
    dataArgs ws u =
      [("defaults",key expandDefaults),("mode",text "divisions of arbitrary size"),
       ("outputNum",u),("outputWidth",.array .double 1 n (ws.map fun (w : ℕ) => number w)),
       ("outputBinaryPt",zero),("outputArithmeticType",zero),("show_format",text "on"),
       ("outputToWorkspace",text "off"),("variablePrefix",text ""),("outputToModelAsWell",text "on")] ∧
    controlArgs n =
      [("defaults",key expandDefaults),("mode",text "divisions of equal size"),
       ("outputNum",scalar n),("outputWidth",scalar 1),("outputBinaryPt",scalar 0),
       ("outputArithmeticType",scalar 2),("show_format",text "on"),("outputToWorkspace",text "off"),
       ("variablePrefix",text ""),("outputToModelAsWell",text "on")] ∧
    createArgs n = [("defaults",key [("inputNum",scalar 2)]),("inputNum",scalar n)] := by
  refine ⟨rfl,?_,rfl,rfl⟩
  have hz : doubles (List.replicate ws.length 0) =
      .array .double 1 ws.length (List.replicate ws.length (number 0)) := by simp only [doubles,List.length_replicate,List.map_replicate]; rfl
  unfold dataArgs
  rw [hz]
  rfl

structure Input where
  bits : Value
  reset : Bool
  enable : Bool
  cmplx : Bool
  misc : Bool

def readMask (a : Args) : Input :=
  let xs := items (parent a)
  let reset := getVar "reset" xs
  let enable := getVar "enable" xs
  let cmplx := getVar "cmplx" xs
  let bits := getVar "n_bits" xs
  let misc := getVar "misc" xs
  ⟨bits,sameValues reset (text "on"),sameValues enable (text "on"),
    sameValues cmplx (text "on"),sameValues misc (text "on")⟩

theorem flag_on (b : Bool) : sameValues (flag b) (text "on") = b := by
  cases b <;> simp only [flag,sameValues,text,view,↓reduceIte] <;> decide

theorem lookup_found (k : String) (xs : List Value) (v : Value)
    (h : findPair k xs = some v) : getVar k xs = v := by rw [getVar,h]

set_option maxHeartbeats 1200000 in
theorem read_callback (x : Value) (r e c m : Bool) :
    readMask (callback x r e c m) = ⟨x,r,e,c,m⟩ := by
  let xs := items (parent (callback x r e c m))
  have hr : getVar "reset" xs = flag r := by
    apply lookup_found
    simp +decide only [xs,items,parent,callback,List.flatMap_cons,List.cons_append,List.nil_append,findPair,
      sameValues,text,view,↓reduceIte]
  have he : getVar "enable" xs = flag e := by
    apply lookup_found
    simp +decide only [xs,items,parent,callback,List.flatMap_cons,List.cons_append,List.nil_append,findPair,
      sameValues,text,view,↓reduceIte]
  have hc : getVar "cmplx" xs = flag c := by
    apply lookup_found
    simp +decide only [xs,items,parent,callback,List.flatMap_cons,List.cons_append,List.nil_append,findPair,
      sameValues,text,view,↓reduceIte]
  have hn : getVar "n_bits" xs = x := by
    apply lookup_found
    simp +decide only [xs,items,parent,callback,List.flatMap_cons,List.cons_append,List.nil_append,findPair,
      sameValues,text,view,↓reduceIte]
  have hm : getVar "misc" xs = flag m := by
    apply lookup_found
    simp +decide only [xs,items,parent,callback,List.flatMap_cons,List.cons_append,List.nil_append,findPair,
      sameValues,text,view,↓reduceIte]
  change Input.mk (getVar "n_bits" xs) (sameValues (getVar "reset" xs) _) (sameValues (getVar "enable" xs) _)
    (sameValues (getVar "cmplx" xs) _) (sameValues (getVar "misc" xs) _) = _
  rw [hn,hr,he,hc,hm,flag_on,flag_on,flag_on,flag_on]

end Casper.Blocks.BusRegister.Mask

namespace Casper.Blocks.BusRegister.Mask
open Casper.HW

/-- Positive integer conversion to binary64, rounding halfway to even.
Any finite result above flintmax will fail the expander guard. -/
def doubleInt (n : ℕ) :=
  if n ≤ 2^53 then n else
  let step := 2^(n.log2 - 52)
  let q := n / step
  let twice := 2 * (n % step)
  (if twice > step ∨ (twice = step ∧ q % 2 = 1) then q+1 else q) * step

theorem double_boundary :
    doubleInt (2^53) = 2^53 ∧ doubleInt (2^53+1) = 2^53 ∧
    doubleInt (2^53+3) = 2^53+4 := by decide

def positive : Number → Option ℕ
  | ⟨.finite q, none⟩ =>
    if q.den = 1 ∧ 0 < q.num then some (doubleInt q.num.toNat) else none
  | _ => none

def normalize : Value → Option (List ℕ)
  | .array _ _ _ [] | .cell _ _ [] => some []
  | .array k r c xs =>
    if k ≠ .char ∧ (r = 1 ∨ c = 1) ∧ r*c = xs.length then xs.mapM positive else none
  | .cell .. => none

def scale (c : Bool) (xs : List ℕ) := xs.map fun w => if c then 2*w else w
def effective (p : Input) := (normalize p.bits).map (scale p.cmplx)

def generate (p : Input) (ws : List ℕ) :=
  busRegisterResolved (ws.map Int.ofNat) p.reset p.enable p.misc

def evaluate (p : Input) : Except String (Netlist Node) :=
  match effective p with
  | none => .error "bus_register_init: invalid n_bits"
  | some ws => generate p ws

theorem validation (k : Class) (r c : ℕ) (xs : List Number) :
    normalize (.array k r c xs) =
      if xs = [] then some []
      else if k ≠ .char ∧ (r = 1 ∨ c = 1) ∧ r*c = xs.length
        then xs.mapM positive else none := by
  cases xs <;> rfl

theorem positive_exact (q : Rat) (z : Component) (i : Component) :
    positive ⟨.finite q,none⟩ =
      (if q.den = 1 ∧ 0 < q.num then some (doubleInt q.num.toNat) else none) ∧
    positive ⟨z,some i⟩ = none ∧ positive ⟨.posInf,none⟩ = none ∧
    positive ⟨.negInf,none⟩ = none ∧ positive ⟨.nan,none⟩ = none := by
  cases z <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem row_column (k : Class) (xs : List Number) (r e c m : Bool) :
    let col := Input.mk (.array k xs.length 1 xs) r e c m
    let hor := Input.mk (.array k 1 xs.length xs) r e c m
    effective col = effective hor ∧ evaluate col = evaluate hor ∧
    (sameValues col.bits hor.bits = true ↔ xs.length = 1) := by
  have h : normalize (.array k xs.length 1 xs) = normalize (.array k 1 xs.length xs) := by
    simp only [validation,mul_one,one_mul,or_true,true_or]
  dsimp only
  refine ⟨congrArg (Option.map (scale c)) h,?_,?_⟩
  · simp only [evaluate,effective,h,generate]
  · rw [typed_arrays]
    simp [eq_comm]

/-- Full column-vector path from an evaluated callback to the ordered
effective widths. Complex pairs share a single control and register. -/
theorem column_contract (k : Class) (hk : k ≠ .char) (xs : List Number) (ws : List ℕ)
    (hx : xs.mapM positive = some ws) (r e c m : Bool) :
    let a := callback (.array k xs.length 1 xs) r e c m
    let out := ws.map (fun w => if c then 2*w else w)
    effective (readMask a) = some out ∧
    evaluate (readMask a) = busRegisterResolved (out.map Int.ofNat) r e m ∧
    dataArgs out (scalar 2) = expandArgs "divisions of arbitrary size" (scalar 2)
      (.array .double 1 out.length (out.map fun (w : ℕ) => number w))
      (doubles (List.replicate out.length 0)) (doubles (List.replicate out.length 0)) := by
  have h : normalize (.array k xs.length 1 xs) = some ws := by
    cases xs with
    | nil => exact hx
    | cons x more => simp [validation,hk,hx]
  dsimp only
  rw [read_callback]
  simp only [evaluate,effective,h,Option.map_some,scale,generate]
  exact ⟨trivial,trivial,rfl⟩

end Casper.Blocks.BusRegister.Mask

namespace Casper.Blocks.BusRegister.Mask
open Casper.HW

structure Environment where
  hash : Hash
  library : Bool
  mask : String := "bus_register"
  /-- Empty evaluated edit checked by same_state, including slResolve. -/
  emptyOK : Bool := true
  interrupted : Bool := false
  inherited : Value := scalar 2
  children : Node → Cache := fun _ => {}

structure Child where
  node : Node
  args : Args
  hit : Bool
  cache : Cache

def child (env : Environment) (k : Node) (a : Args) : Child :=
  let old := env.children k
  let hit := if k = .doutCompress then sameState env.hash old a else sameStateExact env.hash old a
  ⟨k,a,hit,if hit then old else save env.hash env.library a⟩

def children (env : Environment) (ws : List ℕ) (r e : Bool) :=
  let ctl := controlArgs ws.length
  [child env .dinExpand (dataArgs ws env.inherited)] ++
    (if r then [child env .rstExpand ctl] else []) ++
    (if e then [child env .enExpand ctl] else []) ++
    [child env .doutCompress (createArgs ws.length)]

theorem child_dispatch (env : Environment) (ws : List ℕ) (r e : Bool) :
    let ctl := controlArgs ws.length
    let data := dataArgs ws env.inherited
    let pack := createArgs ws.length
    (children env ws r e).map (fun t => (t.node,t.args,t.hit)) =
      [(.dinExpand,data,sameStateExact env.hash (env.children .dinExpand) data)] ++
      (if r then [(.rstExpand,ctl,sameStateExact env.hash (env.children .rstExpand) ctl)] else []) ++
      (if e then [(.enExpand,ctl,sameStateExact env.hash (env.children .enExpand) ctl)] else []) ++
      [(.doutCompress,pack,sameState env.hash (env.children .doutCompress) pack)] ∧
    (∀ k a, (child env k a).cache =
      if (child env k a).hit then env.children k else save env.hash env.library a) := by
  cases r <;> cases e <;> exact ⟨rfl,fun _ _ => rfl⟩

inductive Event where
  | maskError | evaluationError | hit | invalid | expire | munge | deleteLines
  | interrupt | childError | draw | clean | save
  deriving DecidableEq

structure Result where
  cache : Cache
  events : List Event
  graph : Option (Netlist Node)
  calls : List Child := []

def beginRedraw : List Event := [.expire,.munge,.deleteLines]

def redraw (env : Environment) (s : Cache) (a : Args) (p : Input) (ws : List ℕ) : Result :=
  if env.interrupted then ⟨expire s,beginRedraw ++ [.interrupt],none,[]⟩ else
  match generate p ws with
  | .error _ => ⟨expire s,beginRedraw ++ [.childError],none,[]⟩
  | .ok nl =>
    let calls := if ws = [] then [] else children env ws p.reset p.enable
    let log := if ws = [] then [] else [Event.draw]
    ⟨save env.hash env.library (parent a),beginRedraw ++ log ++ [.clean,.save],some nl,calls⟩

def isEmpty : Value → Bool
  | .cell _ _ xs => xs.isEmpty
  | .array _ _ _ xs => xs.isEmpty

def guardOK (env : Environment) (a : Args) : Bool :=
  a.all fun p => !(p.1 == "n_bits" && isEmpty p.2) || env.emptyOK

def init (env : Environment) (s : Cache) (old : Netlist Node) (a : Args) : Result :=
  if env.mask ≠ "bus_register" then ⟨s,[.maskError],some old,[]⟩
  else if !guardOK env a then ⟨s,[.evaluationError],some old,[]⟩
  else if sameState env.hash s (parent a) then ⟨s,[.hit],some old,[]⟩
  else
    let p := readMask a
    match effective p with
    | none => ⟨s,[.invalid],some old,[]⟩
    | some ws => redraw env s a p ws

theorem entry_order (env : Environment) (s : Cache) (old : Netlist Node) (a : Args) :
    init env s old a =
      if env.mask ≠ "bus_register" then ⟨s,[.maskError],some old,[]⟩
      else if !(a.all fun x => !(x.1 == "n_bits" && isEmpty x.2) || env.emptyOK) then
        ⟨s,[.evaluationError],some old,[]⟩
      else if sameState env.hash s (("defaults",key defaults)::a) then ⟨s,[.hit],some old,[]⟩
      else match effective (readMask a) with
        | none => ⟨s,[.invalid],some old,[]⟩
        | some ws => redraw env s a (readMask a) ws := rfl

theorem redraw_order (env : Environment) (s : Cache) (a : Args) (p : Input) (ws : List ℕ) :
    redraw env s a p ws =
      if env.interrupted then ⟨expire s,[.expire,.munge,.deleteLines,.interrupt],none,[]⟩ else
      match busRegisterResolved (ws.map Int.ofNat) p.reset p.enable p.misc with
      | .error _ => ⟨expire s,[.expire,.munge,.deleteLines,.childError],none,[]⟩
      | .ok nl =>
        ⟨save env.hash env.library (("defaults",key defaults)::a),
          [.expire,.munge,.deleteLines] ++ (if ws = [] then [] else [.draw]) ++ [.clean,.save],
          some nl, if ws = [] then [] else children env ws p.reset p.enable⟩ := rfl

theorem parent_collision (env : Environment) (s : Cache) (old : Netlist Node) (a : Args)
    (hm : env.mask = "bus_register") (hg : guardOK env a = true)
    (diff : s.snapshot.map (view true) ≠ some (view true (key (parent a)))) :
    init env s old a =
      match effective (readMask a) with
      | none => ⟨s,[.invalid],some old,[]⟩
      | some ws => redraw env s a (readMask a) ws := by
  simp [init,hm,hg,(collision_refused env.hash s (parent a) diff).1]

theorem column_redraw (env : Environment) (s : Cache) (old : Netlist Node)
    (k : Class) (hk : k ≠ .char) (xs : List Number) (ws : List ℕ)
    (hx : xs.mapM positive = some ws) (r e c m : Bool)
    (hm : env.mask = "bus_register") (hg : env.emptyOK = true)
    (hi : env.interrupted = false)
    (miss : sameState env.hash s (parent (callback (.array k xs.length 1 xs) r e c m)) = false)
    (hn : 0 < (scale c ws).length) (hp : ∀ w∈scale c ws, 0<w) (hb : (scale c ws).sum ≤ 2^53) :
    let a := callback (.array k xs.length 1 xs) r e c m
    init env s old a =
      ⟨save env.hash env.library (parent a),[.expire,.munge,.deleteLines,.draw,.clean,.save],
       some (drawing (scale c ws) r e m),children env (scale c ws) r e⟩ := by
  have ok (a : Args) : guardOK env a = true := by simp [guardOK,hg]
  have h := (column_contract k hk xs ws hx r e c m).1
  change effective _ = some (scale c ws) at h
  dsimp only
  simp only [init,hm,ne_eq,not_true_eq_false,ok,miss,Bool.not_true,Bool.false_eq_true,↓reduceIte,h]
  rw [read_callback]
  simp [redraw,hi,generate,busRegisterResolved_positive _ r e m hn hp hb,
    List.ne_nil_of_length_pos hn,beginRedraw]

end Casper.Blocks.BusRegister.Mask

namespace Casper.Blocks.BusRegister.Mask
open Casper.HW

theorem no_key (k : String) (xs : List Value)
    (h : findPair k xs = none) (d : findPair "defaults" xs = none) :
    getVar k xs = .array .double 1 1 [⟨.nan,none⟩] := by
  rw [getVar]
  simp only [h]
  split <;> grind [missing]

theorem ordered_key (a : Args) :
    key a = .cell 1 (2*a.length) (a.flatMap fun p => [text p.1,p.2]) := by
  have h : (items a).length = 2*a.length := by
    induction a with
    | nil => rfl
    | cons p a ih =>
      change (text p.1 :: p.2 :: items a).length = _
      simp only [List.length_cons,ih]
      omega
  unfold key row
  rw [h]
  rfl

theorem typed_collision (hash : Hash) (pre post : Args) (name : String) (k l : Class)
    (r c u v : ℕ) (xs ys : List Number)
    (diff : k ≠ l ∨ r ≠ u ∨ c ≠ v ∨ xs.map components ≠ ys.map components) :
    let s := save hash false (pre ++ (name,.array k r c xs)::post)
    let request := pre ++ (name,.array l u v ys)::post
    sameState hash s request = false ∧ sameStateExact hash s request = false := by
  apply collision_refused
  simp [save,key,row,items,view]
  grind

theorem version_required (hash : Hash) (s : Cache) (a : Args) :
    sameState hash {s with version := none} a = false ∧
    sameStateExact hash {s with version := none} a = false := by
  simp [sameStateExact,sameState]

theorem field_lookup (a : Args) (unique : (a.map Prod.fst).Nodup)
    (p : String × Value) (hp : p ∈ a) : a.lookup p.1 = some p.2 := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp hp with he | hm
    · subst p; cases x; simp
    · have hn : p.1 ≠ x.1 := by
        intro h
        exact unique.1 (h ▸ List.mem_map_of_mem hm)
      rw [show x = (x.1,x.2) from rfl,List.lookup_cons,beq_eq_false_iff_ne.mpr hn]
      exact ih unique.2 hm

theorem exact_saved (hash : Hash) (a : Args) (unique : (a.map Prod.fst).Nodup) :
    sameStateExact hash (save hash false a) a = true := by
  rw [same_state_exact_iff]
  refine ⟨(saved_state_iff _ _ _).mpr ⟨rfl,rfl⟩,a,?_,?_,?_⟩
  · simp [save,unique_fields a unique]
  · rw [List.dedup_eq_self.mpr unique,List.length_map]
  · exact fun x hx => ⟨x.2,field_lookup a unique x hx,rfl,rfl⟩

theorem fallback_lookup (k : String) (v : Value)
    (h : sameValues (text "defaults") (text k) = false)
    (found : findPair k (items defaults) = some v) :
    getVar k (items (parent [])) = v := by
  refine (recurse_defaults k _ (items defaults) 1 (items defaults).length ?_ ?_).trans
    (lookup_found _ _ _ found)
  · simp [items,parent,findPair,h]
  · simp [items,parent,findPair,sameValues,key,row]

set_option maxHeartbeats 1400000 in
theorem read_fallback : readMask [] = ⟨scalar 8,true,true,true,true⟩ := by
  have h1 : getVar "reset" (items (parent [])) = text "on" := by
    apply fallback_lookup <;> simp +decide only [defaults,items,List.flatMap_cons,List.cons_append,
      List.nil_append,findPair,sameValues,text,view,↓reduceIte]
  have h2 : getVar "enable" (items (parent [])) = text "on" := by
    apply fallback_lookup <;> simp +decide only [defaults,items,List.flatMap_cons,List.cons_append,
      List.nil_append,findPair,sameValues,text,view,↓reduceIte]
  have h3 : getVar "cmplx" (items (parent [])) = text "on" := by
    apply fallback_lookup <;> simp +decide only [defaults,items,List.flatMap_cons,List.cons_append,
      List.nil_append,findPair,sameValues,text,view,↓reduceIte]
  have h4 : getVar "n_bits" (items (parent [])) = scalar 8 := by
    apply fallback_lookup <;> simp +decide only [defaults,items,List.flatMap_cons,List.cons_append,
      List.nil_append,findPair,sameValues,text,view,↓reduceIte]
  have h5 : getVar "misc" (items (parent [])) = text "on" := by
    apply fallback_lookup <;> simp +decide only [defaults,items,List.flatMap_cons,List.cons_append,
      List.nil_append,findPair,sameValues,text,view,↓reduceIte]
  simp [readMask,h1,h2,h3,h4,h5,sameValues]

theorem evaluated_defaults :
    evaluate (readMask []) = .ok (drawing [16] true true true) ∧
    evaluate (readMask libraryArgs) = .ok empty := by
  rw [read_fallback,libraryArgs,read_callback]
  exact ⟨rfl,rfl⟩

theorem doubleInt_exact (n : ℕ) :
    doubleInt n = n ↔ n ≤ 2^53 ∨ 2^(n.log2 - 52) ∣ n := by
  unfold doubleInt
  split
  · rename_i h
    exact ⟨fun _ => Or.inl h,fun _ => rfl⟩
  · rename_i h
    constructor
    · intro he
      exact Or.inr ⟨_,he.symm.trans (Nat.mul_comm _ _)⟩
    · intro he
      have hd := he.resolve_left h
      have hp : 0 < 2^(n.log2 - 52) := Nat.two_pow_pos _
      simp only [Nat.mod_eq_zero_of_dvd hd,Nat.mul_zero]
      rw [ite_eq_right (by omega)]
      exact Nat.div_mul_cancel hd

theorem unit_widths (r e m : Bool) :
    let col := readMask (callback (.array .double 2 1 [number 1,number 3]) r e false m)
    let bit := readMask (callback (.array .logical 1 1 [number 1]) r e true m)
    effective col = some [1,3] ∧ evaluate col = .ok (drawing [1,3] r e m) ∧
    effective bit = some [2] ∧ evaluate bit = .ok (drawing [2] r e m) := by
  dsimp only
  rw [read_callback,read_callback]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem nonempty_cell (u v : ℕ) (x : Value) (xs : List Value) (r e c m : Bool) :
    normalize (.cell u v (x :: xs)) = none ∧
    evaluate (readMask (callback (.cell u v (x :: xs)) r e c m)) =
      .error "bus_register_init: invalid n_bits" := by
  rw [read_callback]
  exact ⟨rfl,rfl⟩

theorem nonempty_cell_invalid (env : Environment) (s : Cache) (old : Netlist Node)
    (u v : ℕ) (x : Value) (xs : List Value) (r e c m : Bool)
    (hm : env.mask = "bus_register")
    (miss : sameState env.hash s (parent (callback (.cell u v (x :: xs)) r e c m)) = false) :
    init env s old (callback (.cell u v (x :: xs)) r e c m) = ⟨s,[.invalid],some old,[]⟩ := by
  have hg : guardOK env (callback (.cell u v (x :: xs)) r e c m) = true := by
    simp [guardOK,callback,isEmpty]
  simp [init,hm,hg,miss,read_callback,effective,normalize]

private theorem empty_dims {α : Type} (u v : ℕ) (xs : List α) (shape : u*v = xs.length) :
    xs.isEmpty = true ↔ 0 ∈ [u,v] := by
  have h : xs.isEmpty = true ↔ xs.length = 0 := by cases xs <;> simp
  rw [h,← shape]
  simp [eq_comm]

theorem isEmpty_array (k : Class) (u v : ℕ) (xs : List Number) (shape : u*v = xs.length) :
    isEmpty (.array k u v xs) = true ↔ 0 ∈ [u,v] :=
  empty_dims u v xs shape

theorem isEmpty_cell (u v : ℕ) (xs : List Value) (shape : u*v = xs.length) :
    isEmpty (.cell u v xs) = true ↔ 0 ∈ [u,v] :=
  empty_dims u v xs shape

theorem empty_shapes (k : Class) (x : Number) :
    isEmpty (.array k 0 0 []) = true ∧ isEmpty (.array k 0 2 []) = true ∧
    isEmpty (.array k 2 0 []) = true ∧ isEmpty (.array k 1 1 [x]) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem empty_expression_error (env : Environment) (s : Cache) (old : Netlist Node)
    (x : Value) (r e c m : Bool) (hm : env.mask = "bus_register")
    (bad : env.emptyOK = false) (hx : isEmpty x = true) :
    init env s old (callback x r e c m) = ⟨s,[.evaluationError],some old,[]⟩ := by
  simp [init,hm,guardOK,callback,bad,hx]

end Casper.Blocks.BusRegister.Mask

namespace Casper.Blocks.BusRegister

theorem inventory_exact (ws : List ℕ) (r e m : Bool) :
    nodes ws r e m = inventory ws.length r e m := rfl

/-- A column supplied as a mask expression has the same operational
contract as the corresponding row, at every horizon. -/
theorem column_run (k : Mask.Class) (hk : k ≠ .char) (xs : List Mask.Number) (ws : List ℕ)
    (hx : xs.mapM Mask.positive = some ws) (r e c m : Bool) (ins : Outputs) (T : ℕ) :
    let args := Mask.callback (.array k xs.length 1 xs) r e c m
    (Mask.evaluate (Mask.readMask args)).map (fun nl => nl.run ins T) =
      resolvedContract ((ws.map fun w => if c then 2*w else w).map Int.ofNat) r e m ins T := by
  dsimp only
  rw [(Mask.column_contract k hk xs ws hx r e c m).2.1]
  exact resolved_contract _ _ _ _ _ _

end Casper.Blocks.BusRegister

namespace Casper.Blocks.BusRegister
namespace Simulink
open Casper.Simulink Casper.HW

variable (ws : List Int) (r e m : Bool) (miscTy : Ty)

/-- Empty and rejected initializations have no streaming pins. -/
def active : Bool := !ws.isEmpty && (busRegisterResolved ws r e m).toOption.isSome

def pinTypes : List Ty :=
  if active ws r e m then
    [packed (ws.map Int.toNat).sum] ++ (if r then [packed ws.length] else []) ++
      (if e then [packed ws.length] else []) ++ (if m then [miscTy] else [])
  else []

def inputs : Ports :=
  let pins := pinTypes ws r e m miscTy
  ⟨Fin pins.length, pins.get, active ws r e m && !r && !e⟩

def outputs : Ports :=
  let n := if active ws r e m then 1 + m.toNat else 0
  ⟨Fin n, fun i => if i.val = 0 then packed (ws.map Int.toNat).sum else miscTy,
    active ws r e m && !r && !e⟩

def encode (x : Casper.Simulink.Stream (inputs ws r e m miscTy)) (t : Nat) : Bridge.Bank :=
  (List.ofFn fun i : Fin (pinTypes ws r e m miscTy).length =>
    Bridge.history (fun k => (x k).tv i) t).toArray

def decode (x : Casper.Simulink.Stream (inputs ws r e m miscTy)) (t : Nat)
    (ys : Except String Outputs) : PortFrame (outputs ws r e m miscTy) :=
  ⟨fun i => Bridge.unpack ((outputs ws r e m miscTy).ty i)
    (Bridge.read (ys.toOption.getD #[]) i.val t), shift 1 false (pulses x) t⟩

def block : SimulinkBlock (inputs ws r e m miscTy) (outputs ws r e m miscTy) :=
  ⟨fun x t => decode ws r e m miscTy x t
    ((busRegisterResolved ws r e m).map fun nl => nl.run (encode ws r e m miscTy x t) t)⟩

theorem spec :
    Spec (block ws r e m miscTy) (fun x t => decode ws r e m miscTy x t
      (resolvedContract ws r e m (encode ws r e m miscTy x t) t)) := by
  intro x
  funext t
  exact congrArg (decode ws r e m miscTy x t) (resolved_contract ws r e m _ t)

/-- Free-running registers load every lane each cycle. -/
theorem sync (h : active ws false false m = true) :
    SyncContract (block ws false false m miscTy) 1 := by
  refine ⟨by simp [inputs, h], by simp [outputs, h], fun x => ?_⟩
  funext t
  simp only [pulses, PortFrame.sync, block, decode, inputs, outputs, h, Bool.not_false,
    Bool.true_and]

end Simulink
end Casper.Blocks.BusRegister
