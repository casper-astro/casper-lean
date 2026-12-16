import CasperLean.Blocks.DelayBramFamilyState

namespace Casper.DelayBram

open Casper.Blocks Casper.HW

/-- A single stall immediately after the first admission distinguishes clock
delay from enabled-event delay, and distinguishes the skipped input clock. -/
def witnessEnable (t : ℕ) : Bool := t != 1

/-- Provenance can itself be carried as a payload through the actual circuit.
Clock IDs are encoded as n+1, reserving zero for unfilled storage. This ghost
execution is separate from any equality or inequality of ordinary payloads. -/
theorem identity_stream (p : Config) (hp : HasOutput p) (ty : Ty)
    (en : ℕ → Bool) (T t : ℕ) (ht : t ≤ T) :
    sample (execute p (streamInputs ty (fun n => n+1) en T) T) 0 t =
      some ⟨ty,((origin p.delayLen.toNat (service p en) t).map (fun n => n+1)).getD 0⟩ := by
  rw [stream_contract p hp ty (fun n => n+1) en T t ht]
  simp [wordSpec,historySpec_origin]

/-- Both legal synchronous latency choices at depth four. -/
theorem synchronous_latency_choices (L : ℕ) (hL : 1 ≤ L ∧ L ≤ 2) (dsp : Bool)
    (ty : Ty) (data : ℕ → ℕ) (en : ℕ → Bool) (n : ℕ) :
    sample (execute ⟨4,L,dsp,false⟩ (streamInputs ty data en (n+4)) (n+4)) 0 (n+4) =
      some ⟨ty,data n⟩ := by
  have hp : HasOutput (⟨4,L,dsp,false⟩ : Config) := by
    simp [HasOutput]
    omega
  rw [stream_contract _ hp ty data en (n+4) (n+4) (Nat.le_refl _)]
  simpa [wordSpec,service] using
    congrArg (fun bits => some (⟨ty,bits⟩ : TV))
      (historySpec_sync_delivery 4 (by decide) 0 data n)

/-- The actual D=4,L=2 enabled drawing is still unfilled at clock 4 after the
stall at clock 1; it delivers input clock 0 at clock 5 and input clock 2 at 6.
The payloads 1 and 3 expose accidental admission of the disabled input clock. -/
theorem enabled_stall_netlist (dsp : Bool) :
    let p : Config := ⟨4,2,dsp,true⟩
    let ty : Ty := {w:=8}
    let ins := streamInputs ty (fun t => t+1) witnessEnable 6
    origin 4 witnessEnable 4 = none ∧
    origin 4 witnessEnable 5 = some 0 ∧
    origin 4 witnessEnable 6 = some 2 ∧
    sample (execute p ins 6) 0 4 = some ⟨ty,0⟩ ∧
    sample (execute p ins 6) 0 5 = some ⟨ty,1⟩ ∧
    sample (execute p ins 6) 0 6 = some ⟨ty,3⟩ := by
  dsimp only
  have hp : HasOutput (⟨4,2,dsp,true⟩ : Config) := by simp [HasOutput]
  refine ⟨by decide,by decide,by decide,?_,?_,?_⟩
  · rw [stream_contract _ hp _ _ _ 6 4 (by decide)]
    decide +revert
  · rw [stream_contract _ hp _ _ _ 6 5 (by decide)]
    decide +revert
  · rw [stream_contract _ hp _ _ _ 6 6 (by decide)]
    decide +revert

/-- Equal payloads in adjacent real outputs retain distinct input identities.
This is paired with identity_stream, so equality of payloads is not used as
evidence that the internal admission order is correct. -/
theorem equal_payload_netlist (dsp : Bool) :
    let p : Config := ⟨4,2,dsp,false⟩
    let ty : Ty := {w:=8}
    let ins := streamInputs ty (fun _ => 7) (fun _ => true) 5
    origin 4 (fun _ => true) 4 = some 0 ∧
    origin 4 (fun _ => true) 5 = some 1 ∧
    sample (execute p ins 5) 0 4 = some ⟨ty,7⟩ ∧
    sample (execute p ins 5) 0 5 = some ⟨ty,7⟩ := by
  dsimp only
  have hp : HasOutput (⟨4,2,dsp,false⟩ : Config) := by simp [HasOutput]
  refine ⟨by decide,by decide,?_,?_⟩
  · rw [stream_contract _ hp _ _ _ 5 4 (by decide)]
    decide +revert
  · rw [stream_contract _ hp _ _ _ 5 5 (by decide)]
    decide +revert

/-- The saved library default is productive while the initializer fallback is
empty. This distinguishes the two defaults at the actual execution entry. -/
theorem defaults_netlist (ins : Inputs) (T : ℕ) :
    execute fallbackDefaults ins T = #[] ∧
    sample (execute maskDefaults
      (streamInputs {w:=8} (fun t => t+1) (fun _ => false) 4) 4) 0 4 =
        some ⟨{w:=8},1⟩ := by
  constructor
  · exact checked_zero_run fallbackDefaults rfl 0 T ins
  · have hp : HasOutput maskDefaults := by decide
    rw [stream_contract maskDefaults hp _ _ _ 4 4 (by decide)]
    decide

theorem latency_one_constructed (dsp : Bool) (ins : Inputs) (T : ℕ) :
    checked ⟨3,1,dsp,true⟩ = .ok (directDrawing 3 dsp) ∧
    publicInputs (directDrawing 3 dsp) = [1,2] ∧
    publicOutputs (directDrawing 3 dsp) = [1] ∧
    (directDrawing 3 dsp).driver .dout 1 = some (.ram,1) ∧
    execute ⟨3,1,dsp,true⟩ ins T = #[optionalRamArray 3 1 true ins T] := by
  have h := latency_one_output 3 (by decide) (by decide) dsp ins T
  have d := direct_structure 3 dsp
  exact ⟨h.1,d.1,d.2.1,d.2.2.1,h.2.1⟩

/-- Raw optional histories differ from physical fixed-format signals. The RAM
retains the first sample's metadata while storing later raw bits without a
width mask. A 16-bit value 300 thus returns with the original 8-bit metadata.
The computation below reduces only the independent specification after the
whole-netlist refinement theorem, not Netlist.run. -/
def metadataChangeInputs : Inputs :=
  #[#[some ⟨{w:=8},1⟩,some ⟨{w:=16},300⟩,
      some ⟨{w:=16},3⟩,some ⟨{w:=16},4⟩,
      some ⟨{w:=16},5⟩,some ⟨{w:=16},6⟩]]

theorem metadata_change_netlist :
    sample (execute maskDefaults metadataChangeInputs 5) 0 4 = some ⟨{w:=8},1⟩ ∧
    sample (execute maskDefaults metadataChangeInputs 5) 0 5 = some ⟨{w:=8},300⟩ := by
  simp only [execute_contract]
  decide +kernel

/-- A missing raw data sample makes that RAM read absent and suppresses its
write. On the next wrap the previous word remains in memory. No such absence
is admitted by InputPrefix for a useful physical-input delay guarantee. -/
def missingDataInputs : Inputs :=
  #[#[some ⟨{w:=8},1⟩,some ⟨{w:=8},2⟩,none,some ⟨{w:=8},4⟩,
      some ⟨{w:=8},5⟩,some ⟨{w:=8},6⟩,some ⟨{w:=8},7⟩]]

theorem missing_data_netlist :
    sample (execute maskDefaults missingDataInputs 6) 0 0 = some ⟨{w:=8},0⟩ ∧
    sample (execute maskDefaults missingDataInputs 6) 0 4 = none ∧
    sample (execute maskDefaults missingDataInputs 6) 0 6 = some ⟨{w:=8},1⟩ := by
  simp only [execute_contract]
  decide +kernel

end Casper.DelayBram
namespace Casper.DelayBram.Mask
open Casper.Blocks Casper.HW

structure Candidate where
  parent : String
  name : String
  handle : ℕ
  isBlock : Bool

def handles (rows : List Candidate) (parent name : String) : List ℕ :=
  ((rows.filter fun r => r.isBlock && r.parent == parent && r.name == name).map
    Candidate.handle).dedup.mergeSort (fun a b => decide (a ≤ b))

theorem handles_exact (rows : List Candidate) (parent name : String) :
    (handles rows parent name).Nodup ∧
    (handles rows parent name).Pairwise (· ≤ ·) ∧
    (∀ h, h ∈ handles rows parent name ↔ ∃ r ∈ rows,
      r.isBlock = true ∧ r.parent = parent ∧ r.name = name ∧ r.handle = h) := by
  unfold handles
  refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _),
    List.pairwise_mergeSort' _ _,?_⟩
  simp [and_assoc]

inductive Action
  | create (path : String) | reuse (handle : ℕ) | replace (handle : ℕ) (path : String)
  | forced (handle : ℕ) | multiple

/-- source supplies the resolved reference after link-status dispatch. -/
def choose (rows : List Candidate) (parent : String) (source : ℕ → String)
    (force : Bool) (child : Child) :=
  let name := nodeName child.id
  let path := parent ++ "/" ++ name.replace "/" "//"
  match handles rows parent name with
  | [] => Action.create path
  | [h] => if ((source h).replace "\n" " ").toLower = child.source.toLower then .reuse h
           else if force then .forced h else .replace h path
  | _ => .multiple

theorem choose_exact (rows : List Candidate) (parent : String) (source : ℕ → String)
    (force : Bool) (child : Child) :
    choose rows parent source force child =
      match handles rows parent (nodeName child.id) with
      | [] => .create (parent ++ "/" ++ (nodeName child.id).replace "/" "//")
      | [h] => if ((source h).replace "\n" " ").toLower = child.source.toLower then .reuse h
               else if force then .forced h
               else .replace h (parent ++ "/" ++ (nodeName child.id).replace "/" "//")
      | _ => .multiple := rfl

structure Context where
  maskType : String
  busy : Bool
  name : String
  parentBlock : Bool
  parentMask : String
  library : Bool

def tapChild (ctx : Context) (xs : Args) : Bool :=
  sameValues (getVar "async" xs) (text "off") && ctx.name == "delay_bram" &&
    ctx.parentBlock && ["tap","pfb_tap_real","first_tap","first_tap_real"].contains ctx.parentMask

theorem tap_iff (ctx : Context) (xs : Args) :
    tapChild ctx xs = true ↔ sameValues (getVar "async" xs) (text "off") = true ∧
      ctx.name = "delay_bram" ∧ ctx.parentBlock = true ∧
      (ctx.parentMask = "tap" ∨ ctx.parentMask = "pfb_tap_real" ∨
       ctx.parentMask = "first_tap" ∨ ctx.parentMask = "first_tap_real") := by
  simp [tapChild,and_assoc]

def emptyValue : Value → Bool
  | .chars s => s.isEmpty
  | .array _ dims .. | .cell dims _ => dims.contains 0

/-- External result for a nonempty evaluated edit expression. -/
inductive Evaluation
  | skip | failed | evaluated (v : Value)

def emptyOK (eval : Value → Evaluation) : Args → Bool
  | k :: v :: rest =>
    (if emptyValue v then match eval k with
      | .skip => true
      | .failed => false
      | .evaluated x => emptyValue x
    else true) && emptyOK eval rest
  | _ => true

theorem empty_checks (eval : Value → Evaluation) (k v : Value) (rest : Args) :
    emptyOK eval (k::v::rest) =
      ((if emptyValue v then match eval k with
        | .skip => true
        | .failed => false
        | .evaluated x => emptyValue x
      else true) && emptyOK eval rest) := rfl

inductive Probe
  | failed | matches | resize | rebuild (pendingAfter : Bool)

/-- Live graph checks and expression evaluation are external observations.
The graph here is the resolved datapath, ignoring presentation and link metadata. -/
structure Live where
  graph : Netlist DelayBramV
  cache : Cache
  pending : Bool

inductive Event
  | mask | guard | resolve | validate | evalEmpty | cache | probe | munge | resize
  | invalidate | deleteLines | place | restore | clean | save

inductive Outcome
  | wrongMask | reentrant | rejected (diagnostic : String) | evalError | hit
  | preflightError | retained | resized | rebuilt

structure Result where
  outcome : Outcome
  live : Live
  trace : List Event

def prefixEvents : List Event := [.mask,.guard,.resolve,.validate]
def cacheEvents : List Event := prefixEvents ++ [.evalEmpty,.cache]

def target (p : Config) (tap : Bool) : Netlist DelayBramV :=
  if p.delayLen = 0 then (if tap then tapWire else emptyDrawing)
  else drawing p.delayLen.toNat p.bramLatency.toNat p.useDsp48 p.async

def finish (h : Hash) (ctx : Context) (old : Live) (xs : Args) (p : Config)
    (tap : Bool) (probe : Probe) : Result :=
  let pre := cacheEvents ++ [.probe]
  let restore := if tap then [Event.restore] else []
  let saved := save h ctx.library (stateArgs xs tap p)
  let stop : Result := ⟨.preflightError,old,pre⟩
  let ready : Live := ⟨target p tap,saved,false⟩
  let rebuild : Result := ⟨.rebuilt,ready,pre ++ [.munge,.invalidate,.deleteLines] ++
    (if p.delayLen = 0 ∧ tap = false then [] else [.place]) ++ restore ++ [.clean,.save]⟩
  match probe with
  | .failed => stop
  | .matches => if p.delayLen > 0 then
      ⟨.retained,{old with cache := saved,pending := false},pre ++ [.munge] ++ restore ++ [.save]⟩
    else rebuild
  | .resize => if p.delayLen > 0 then
      ⟨.resized,ready,pre ++ [.munge,.resize] ++ restore ++ [.save]⟩
    else rebuild
  | .rebuild pending => if pending then stop else rebuild

def applyEdit (h : Hash) (ctx : Context) (old : Live) (xs : Args)
    (eval : Value → Evaluation) (probe : Config → Probe) : Result :=
  if ctx.maskType ≠ "delay_bram" then ⟨.wrongMask,old,[.mask]⟩
  else if ctx.busy then ⟨.reentrant,old,[.mask,.guard]⟩
  else match resolve xs with
    | .error e => ⟨.rejected e,old,prefixEvents⟩
    | .ok p =>
      let tap := tapChild ctx xs
      if !emptyOK eval (stateArgs xs tap p) then ⟨.evalError,old,prefixEvents ++ [.evalEmpty]⟩
      else if sameBram h old.cache xs tap p && !old.pending then ⟨.hit,old,cacheEvents⟩
      else finish h ctx old xs p tap (probe p)

theorem rejected_unchanged (h : Hash) (ctx : Context) (old : Live) (xs : Args)
    (eval : Value → Evaluation) (probe : Config → Probe) (e : String)
    (hm : ctx.maskType = "delay_bram") (hb : ctx.busy = false) (he : resolve xs = .error e) :
    applyEdit h ctx old xs eval probe =
      ⟨.rejected e,old,[.mask,.guard,.resolve,.validate]⟩ := by
  simp [applyEdit,hm,hb,he,prefixEvents]

theorem cache_order (h : Hash) (ctx : Context) (old : Live) (xs : Args)
    (eval : Value → Evaluation) (probe : Config → Probe) (p : Config)
    (hm : ctx.maskType = "delay_bram") (hb : ctx.busy = false) (he : resolve xs = .ok p) :
    let tap := tapChild ctx xs
    applyEdit h ctx old xs eval probe =
      if emptyOK eval (stateArgs xs tap p) = false then
        ⟨.evalError,old,[.mask,.guard,.resolve,.validate,.evalEmpty]⟩
      else if sameBram h old.cache xs tap p = true ∧ old.pending = false then
        ⟨.hit,old,[.mask,.guard,.resolve,.validate,.evalEmpty,.cache]⟩
      else finish h ctx old xs p tap (probe p) := by
  simp [applyEdit,hm,hb,he,cacheEvents,prefixEvents]

theorem empty_array_iff (k : Kind) (dims : List ℕ) (data : List Number) (b : Bool) :
    emptyValue (.array k dims data b) = true ↔ 0 ∈ dims := by
  simp [emptyValue]

theorem empty_cell_iff (dims : List ℕ) (xs : Args) :
    emptyValue (.cell dims xs) = true ↔ 0 ∈ dims := by
  simp [emptyValue]

/-- Zero depth skips geometry checks on latency. An empty latency still
triggers expression evaluation before cache lookup and graph inspection. -/
theorem zero_empty_latency_failed (h : Hash) (ctx : Context) (old : Live)
    (eval : Value → Evaluation) (probe : Config → Probe) (k : Kind) (dims : List ℕ)
    (hm : ctx.maskType = "delay_bram") (hb : ctx.busy = false)
    (hd : 0 ∈ dims) (he : eval (text "bram_latency") = .failed) :
    applyEdit h ctx old
      (callback (double 0) (.array k dims [] false) (text "off") (text "off")) eval probe =
      ⟨.evalError,old,[.mask,.guard,.resolve,.validate,.evalEmpty]⟩ := by
  let xs := callback (double 0) (.array k dims [] false) (text "off") (text "off")
  have hz : resolve xs = .ok ⟨0,0,false,false⟩ := by
    unfold xs
    rw [resolve_callback]
    rfl
  rw [cache_order _ _ _ _ _ _ _ hm hb hz]
  refine (ite_eq_left ?_).trans rfl
  change emptyOK eval (text "bram_latency" :: .array k dims [] false :: _) = false
  rw [empty_checks,ite_eq_left ((empty_array_iff ..).mpr hd),he]
  rfl

theorem redraw_exact (h : Hash) (ctx : Context) (old : Live) (xs : Args) (p : Config) (tap : Bool) :
    finish h ctx old xs p tap (.rebuild true) =
      ⟨.preflightError,old,cacheEvents ++ [.probe]⟩ ∧
    finish h ctx old xs p tap (.rebuild false) =
      ⟨.rebuilt,⟨target p tap,save h ctx.library (stateArgs xs tap p),false⟩,
        cacheEvents ++ [.probe,.munge,.invalidate,.deleteLines] ++
        (if p.delayLen = 0 ∧ tap = false then [] else [.place]) ++
        (if tap then [.restore] else []) ++ [.clean,.save]⟩ := ⟨rfl,rfl⟩

theorem target_exact (p : Config) (tap : Bool) :
    target p tap =
      if p.delayLen = 0 then (if tap then tapWire else emptyDrawing)
      else drawing p.delayLen.toNat p.bramLatency.toNat p.useDsp48 p.async := rfl

theorem rebuilt_contract (h : Hash) (ctx : Context) (old : Live) (xs : Args)
    (eval : Value → Evaluation) (probe : Config → Probe) (p : Config)
    (hm : ctx.maskType = "delay_bram") (hb : ctx.busy = false) (he : resolve xs = .ok p)
    (hp : p.delayLen ≠ 0) (hv : emptyOK eval (stateArgs xs (tapChild ctx xs) p) = true)
    (hc : sameBram h old.cache xs (tapChild ctx xs) p = false ∨ old.pending = true)
    (hg : probe p = .rebuild false) (ins : Inputs) (T : ℕ) :
    let res := applyEdit h ctx old xs eval probe
    res.outcome = .rebuilt ∧ checked p = .ok res.live.graph ∧
    res.live.graph.run ins T = specification p ins T ∧
    res.live.cache = save h ctx.library (stateArgs xs (tapChild ctx xs) p) := by
  dsimp only
  rw [cache_order _ _ _ _ _ _ _ hm hb he,hv,hg]
  have hmiss : ¬(sameBram h old.cache xs (tapChild ctx xs) p = true ∧ old.pending = false) := by
    rcases hc with hc | hc <;> simp [hc]
  simp only [Bool.true_eq_false,ite_false,hmiss,finish,target,hp]
  have act := (accepted_typed xs p he).resolve_left hp
  exact ⟨rfl,checked_active _ act,checked_run_contract _ _ (checked_active _ act) _ _,rfl⟩


theorem text_not_nan (s : String) : (snapshot false (text s)).any hasNaN = false := by
  simp [text,snapshot,hasNaN,num]

theorem timing_reflexive (xs : Args) (p : Config) : isequal (timing xs p) (timing xs p) = true := by
  unfold timing
  split
  · simp only [isequal,isequaln,decide_true,row, snapshot, snapshots, List.append_nil,
      List.cons_append,List.nil_append,List.any_cons]
    simp [text,snapshot,hasNaN,num]
  · simp [isequal,isequaln,double,scalar,num,snapshot,hasNaN]

theorem version_compatibility (k : Kind) (b : Bool) (xs : Args) (h : Hash) :
    sameState h ⟨some (h xs),some (.array k [1,1] [num 3] b),some (row xs),none,false⟩ xs = true := by
  simp [sameState,sameValues,isequal,isequaln,scalar,double,snapshot,hasNaN,num]

theorem malformed_version (h : Hash) (xs : Args) (dims : List ℕ) (hd : dims ≠ [1,1])
    (c : Cache) :
    sameState h {c with version := some (.array .double dims [num 3])} xs = false := by
  simp [sameState,isequal,isequaln,scalar,double,snapshot,hd]

theorem guards (h : Hash) (ctx : Context) (old : Live) (xs : Args)
    (eval : Value → Evaluation) (probe : Config → Probe) :
    (ctx.maskType ≠ "delay_bram" → applyEdit h ctx old xs eval probe = ⟨.wrongMask,old,[.mask]⟩) ∧
    (ctx.maskType = "delay_bram" → ctx.busy = true →
      applyEdit h ctx old xs eval probe = ⟨.reentrant,old,[.mask,.guard]⟩) := by
  constructor
  · intro e; simp [applyEdit,e]
  · intro e b; simp [applyEdit,e,b]

theorem invalid_preserves (h : Hash) (ctx : Context) (old : Live) (xs : Args)
    (eval : Value → Evaluation) (probe : Config → Probe)
    (bad : ∀ p, resolve xs ≠ .ok p) :
    (applyEdit h ctx old xs eval probe).live = old := by
  unfold applyEdit
  split_ifs <;> try rfl
  cases e : resolve xs with
  | error => rfl
  | ok p => exact (bad p e).elim

theorem retained_or_resized (h : Hash) (ctx : Context) (old : Live) (xs : Args) (p : Config)
    (tap : Bool) (hp : 0 < p.delayLen) :
    let c := save h ctx.library (stateArgs xs tap p)
    let post := (if tap then [Event.restore] else []) ++ [.save]
    finish h ctx old xs p tap .matches =
      ⟨.retained,⟨old.graph,c,false⟩,cacheEvents ++ [.probe,.munge] ++ post⟩ ∧
    finish h ctx old xs p tap .resize =
      ⟨.resized,⟨target p tap,c,false⟩,cacheEvents ++ [.probe,.munge,.resize] ++ post⟩ := by
  cases tap <;> simp [finish,hp,cacheEvents,prefixEvents]

theorem tap_run (ins : Inputs) (T : ℕ) :
    tapWire.run ins T = #[optionalPrefix ins T 0] := by
  have hf : ∀ (i : ℕ) (_h : i < 2), [false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp [hf,Netlist.run,tapWire,Netlist.driver,Prim.arity,Prim.outPorts,Prim.stateful,
    Prim.latency,Prim.evalComb,List.range_succ,List.findIdx?_cons,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?,optionalPrefix]

theorem width_exponent (D : ℕ) (hd : 1 ≤ D) :
    let e := Nat.log 2 D
    delayBramBitwidth D = max 2 (e+1 - (if D = 2^e then 1 else 0)) := by
  dsimp only
  split
  · next he =>
    rw [width_exact]
    conv => lhs; arg 2; arg 2; rw [he]
    rw [Nat.clog_pow _ _ (by decide)]
    simp
  · next he =>
    have hlo := Nat.pow_log_le_self 2 (show D ≠ 0 by omega)
    have : 0 < 2^Nat.log 2 D := by positivity
    have heq : Nat.log 2 (D-1) = Nat.log 2 D :=
      le_antisymm (Nat.log_mono_right (by omega))
        ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega))
    simp [delayBramBitwidth,Nat.log2_eq_log_two,heq]


theorem save_hit (h : Hash) (xs : Args) (p : Config) (tap : Bool)
    (he : xs.length % 2 = 0) :
    sameBram h (save h false (stateArgs xs tap p)) xs tap p = true :=
  bram_roundtrip h xs p tap he (timing_reflexive xs p)

theorem missing_key (key : String) :
    lookup key [] = .array .double [1,1] [(.nan,.finite 0)] false ∧
    first key [] = none := ⟨rfl,rfl⟩

theorem lookup_defaults (key : String) (xs : Args) :
    getVar key xs = lookup key (text "defaults" :: .cell [1,10] defaults :: xs) := rfl

theorem raw_two_addresses (l : ℤ) (hl : 1 ≤ l) (hu : l+2 ≤ 2^53)
    (d latency : Value) (hd : integer d = some (l+2)) (hm : integer latency = some l)
    (dsp a : Bool) :
    validate d latency dsp a = .ok ⟨l+2,l,dsp,a⟩ :=
  (validation_exact _ _ _ _ _).mpr (.inr ⟨hd,hm,rfl,rfl,by dsimp [HasOutput]; omega⟩)

theorem raw_invalid_depth (d latency : Value) (hd : integer d = none) (dsp a : Bool) :
    validate d latency dsp a = .error addressError := by simp [validate,hd]

theorem raw_zero (d latency : Value) (hd : integer d = some 0) (dsp a : Bool) :
    validate d latency dsp a = .ok ⟨0,0,dsp,a⟩ :=
  (validation_exact _ _ _ _ _).mpr (.inl ⟨hd,rfl⟩)

theorem node_names (k : ℕ) :
    [DelayBramV.din,.en,.const,.counter,.ram,.d (k+1),.dout].map nodeName =
      ["din","en","constant","counter","ram",s!"d{k+1}","dout"] := rfl

end Casper.DelayBram.Mask
