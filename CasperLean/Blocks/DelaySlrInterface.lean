/- Input-prefix and decoded-number consequences of the complete delay_slr run contract.
These statements quantify arbitrary optional words, controls and metadata. -/
import CasperLean.Blocks.DelaySlrProperties
import CasperLean.Blocks.DelaySlrStructure

namespace Casper.Blocks
open Casper.HW

/-- Canonical finite observation of two arbitrary, potentially infinite input streams.
The second stream is ignored by the ordinary drawing. -/
def delaySlrStreamInputs (data control : ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map data, (List.range (T+1)).toArray.map control]

theorem delaySlrStreamInputs_data (data control : ℕ → Option TV) (T t : ℕ)
    (ht : t ≤ T) :
    delayEnInput (delaySlrStreamInputs data control T) 0 t = data t := by
  simp [delaySlrStreamInputs,delayEnInput,show t<T+1 by omega]

theorem delaySlrStreamInputs_enable (data control : ℕ → Option TV) (T t : ℕ)
    (ht : t ≤ T) :
    delayEnEnabled (delaySlrStreamInputs data control T) t =
      (match control t with | none => false | some v => v.bits != 0) := by
  cases h : control t <;>
    simp [delaySlrStreamInputs,delayEnEnabled,delayEnInput,show t<T+1 by omega,h]

/-- The public specification depends only on the used input prefix. Current enable
does not affect the current state; its first possible effect is the next cycle. -/
theorem delaySlrSpec_input_prefix (D : ℕ) (async : Bool)
    (ins ins' : Array (Array (Option TV))) (t : ℕ)
    (hd : ∀ s ≤ t, delayEnInput ins 0 s = delayEnInput ins' 0 s)
    (he : ∀ s < t, delayEnEnabled ins s = delayEnEnabled ins' s) :
    delaySlrSpec D async ins t = delaySlrSpec D async ins' t := by
  by_cases hD : D=0
  · simp [delaySlrSpec,hD]
  · cases async with
    | false =>
      simp only [delaySlrSpec,hD,Bool.false_eq_true,↓reduceIte]
      rw [hd t (by omega),hd (t-D) (by omega)]
    | true =>
      simp only [delaySlrSpec,hD,↓reduceIte]
      rw [hd 0 (by omega)]
      exact servicedOutput_congr D _ _ _ _ _ t hd he

/-- Changing or extending the input arrays and evaluation horizon cannot alter a
sample whose input prefix agrees. Missing words and changing metadata are allowed. -/
theorem delaySlrFull_input_prefix (D : ℕ) (async : Bool)
    (ins ins' : Array (Array (Option TV))) (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U)
    (hd : ∀ s ≤ t, delayEnInput ins 0 s = delayEnInput ins' 0 s)
    (he : ∀ s < t, delayEnEnabled ins s = delayEnEnabled ins' s) :
    delayEnInput ((delaySlrFull D async).run ins T) 0 t =
      delayEnInput ((delaySlrFull D async).run ins' U) 0 t := by
  rw [delaySlrFull_sample D async ins T t ht,delaySlrFull_sample D async ins' U t hu]
  exact delaySlrSpec_input_prefix D async ins ins' t hd he

/-- Direct stream form of the actual-run contract. The right side has no finite
horizon: every finite call observes the same arbitrary infinite input history. -/
theorem delaySlrFull_stream_contract (D : ℕ) (async : Bool)
    (data control : ℕ → Option TV) (T t : ℕ) (ht : t ≤ T) :
    delayEnInput ((delaySlrFull D async).run (delaySlrStreamInputs data control T) T) 0 t =
      if D=0 then none else if async then
        servicedOutput D (some ⟨optionalBootTy (data 0),0⟩) data
          (fun s => match control s with | none => false | some v => v.bits != 0) t
      else (do
        let now ← data t
        if D ≤ t then data (t-D) else some {now with bits := 0}) := by
  rw [delaySlrFull_sample D async _ T t ht]
  by_cases hD : D=0
  · simp [delaySlrSpec,hD]
  · cases async with
    | false =>
      simp only [delaySlrSpec,hD,Bool.false_eq_true,↓reduceIte]
      rw [delaySlrStreamInputs_data data control T t ht,
        delaySlrStreamInputs_data data control T (t-D) (by omega)]
    | true =>
      simp only [delaySlrSpec,hD,↓reduceIte]
      rw [delaySlrStreamInputs_data data control T 0 (by omega)]
      apply servicedOutput_congr
      · intro s hs
        exact delaySlrStreamInputs_data data control T s (by omega)
      · intro s hs
        exact delaySlrStreamInputs_enable data control T s (by omega)

/-- All finite prefixes of arbitrary infinite inputs agree on their overlap;
no eventual end of service or finite bound on operation is assumed. -/
theorem delaySlrFull_stream_prefix (D : ℕ) (async : Bool)
    (data control : ℕ → Option TV) (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    delayEnInput ((delaySlrFull D async).run (delaySlrStreamInputs data control T) T) 0 t =
      delayEnInput ((delaySlrFull D async).run (delaySlrStreamInputs data control U) U) 0 t := by
  rw [delaySlrFull_stream_contract D async data control T t ht,
    delaySlrFull_stream_contract D async data control U t hu]

/-- Exact fixed-point interpretation. `TV.val` already implements unsigned,
two's-complement signed and Boolean decoding; the binary point is any integer. -/
def delaySlrDecode (v : TV) : ℚ := (v.val : ℚ) / (2 : ℚ) ^ v.ty.bp

/-- Ordinary-mode optional delivery has one essential premise: the current data
word is present at the delivery clock. Its type may differ from the source word.
Without this premise the primitive's current-presence gate may suppress delivery. -/
theorem delaySlrFull_sync_optional_delivery (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T n : ℕ) (ht : n+D ≤ T) (now : TV)
    (hnow : delayEnInput ins 0 (n+D) = some now) :
    delayEnInput ((delaySlrFull D false).run ins T) 0 (n+D) = delayEnInput ins 0 n := by
  rw [delaySlrFull_sample D false ins T (n+D) ht]
  simp [delaySlrSpec,show D≠0 by omega,hnow]

/-- The full metadata, decoded integer, and rational fixed-point value of the
delivered optional word are unchanged. No signedness, width, binary-point,
rounding, saturation, truncation or overflow hypothesis is required by a delay. -/
theorem delaySlrFull_sync_decoded_delivery (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T n : ℕ) (ht : n+D ≤ T) (now : TV)
    (hnow : delayEnInput ins 0 (n+D) = some now) :
    (delayEnInput ((delaySlrFull D false).run ins T) 0 (n+D)).map TV.ty =
        (delayEnInput ins 0 n).map TV.ty ∧
      (delayEnInput ((delaySlrFull D false).run ins T) 0 (n+D)).map TV.val =
        (delayEnInput ins 0 n).map TV.val ∧
      (delayEnInput ((delaySlrFull D false).run ins T) 0 (n+D)).map delaySlrDecode =
        (delayEnInput ins 0 n).map delaySlrDecode := by
  rw [delaySlrFull_sync_optional_delivery D hD ins T n ht now hnow]
  exact ⟨rfl,rfl,rfl⟩

/-- Enabled delivery preserves every bit and metadata field, hence both decoded
number interpretations, even with missing words or changing types elsewhere. -/
theorem delaySlrFull_async_decoded_delivery (D : ℕ) (hD : 0 < D)
    (ins : Array (Array (Option TV))) (T n t : ℕ) (ht : t ≤ T) (hnt : n < t)
    (hen : delayEnEnabled ins n = true)
    (hservice : enabledCount (delayEnEnabled ins) t =
      enabledCount (delayEnEnabled ins) (n+1)+(D-1)) :
    (delayEnInput ((delaySlrFull D true).run ins T) 0 t).map TV.ty =
        (delayEnInput ins 0 n).map TV.ty ∧
      (delayEnInput ((delaySlrFull D true).run ins T) 0 t).map TV.val =
        (delayEnInput ins 0 n).map TV.val ∧
      (delayEnInput ((delaySlrFull D true).run ins T) 0 t).map delaySlrDecode =
        (delayEnInput ins 0 n).map delaySlrDecode := by
  rw [delaySlrFull_async_optional_delivery D hD ins T n t ht hnt hen hservice]
  exact ⟨rfl,rfl,rfl⟩

/-- Four-bit signed 1101 is -3 and, at binary point 2, -3/4. Both drawings
preserve this negative value, distinguishing two's-complement from unsigned use. -/
theorem delaySlrFull_signed_decode_witness (async : Bool) :
    let ty : Ty := {w:=4,arith:=.signed,bp:=2}
    let data : ℕ → Option TV := fun _ => some ⟨ty,13⟩
    let control : ℕ → Option TV := fun _ => some ⟨{w:=1,bool:=true},1⟩
    (delayEnInput ((delaySlrFull 1 async).run (delaySlrStreamInputs data control 1) 1) 0 1).map
      (fun v => (v.ty,v.val,delaySlrDecode v)) = some (ty,-3,(-3 : ℚ)/4) := by
  dsimp only
  rw [delaySlrFull_stream_contract 1 async _ _ 1 1 (by omega)]
  cases async <;> norm_num [servicedOutput,admittedHistory,delaySlrDecode,TV.val,Casper.Fixed.ofBits]

/-- Unsigned 13 at binary point -2 is 52. Negative binary points do not cause
a conversion or a change of scaling through either drawing. -/
theorem delaySlrFull_unsigned_decode_witness (async : Bool) :
    let ty : Ty := {w:=4,arith:=.unsigned,bp:= -2}
    let data : ℕ → Option TV := fun _ => some ⟨ty,13⟩
    let control : ℕ → Option TV := fun _ => some ⟨{w:=1,bool:=true},1⟩
    (delayEnInput ((delaySlrFull 1 async).run (delaySlrStreamInputs data control 1) 1) 0 1).map
      (fun v => (v.ty,v.val,delaySlrDecode v)) = some (ty,13,(52 : ℚ)) := by
  dsimp only
  rw [delaySlrFull_stream_contract 1 async _ _ 1 1 (by omega)]
  cases async <;> norm_num [servicedOutput,admittedHistory,delaySlrDecode,TV.val,Casper.Fixed.ofBits]

end Casper.Blocks

namespace Casper.Blocks.DelaySlr
open Casper.HW

/-- The library callback inherits Evaluate=on for DelayLen only. The raw
expressions and the block-local slResolve result come from the workspace. -/
def maskWorkspace (block delay async : String)
    (resolve : String → String → String → Option Value) : Workspace :=
  ⟨block, fun k => if sameValues k (chars "DelayLen") then ⟨delay,true,some "edit"⟩
                   else if sameValues k (chars "async") then ⟨async,false,none⟩
                   else ⟨"",false,none⟩, resolve⟩

theorem mask_fields (block delay async : String)
    (resolve : String → String → String → Option Value) :
    let w := maskWorkspace block delay async resolve
    w.block = block ∧ w.slResolve = resolve ∧
    w.field (chars "DelayLen") = ⟨delay,true,some "edit"⟩ ∧
    w.field (chars "async") = ⟨async,false,none⟩ := ⟨rfl,rfl,rfl,rfl⟩

def integer : Value → Option ℤ
  | .array c [1,1] [(.finite q,.finite i)] =>
    if c ≠ .char ∧ q.den = 1 ∧ i = 0 then some q.num else none
  | _ => none

/-- Nearest-even integer after the child's binary64 conversion. All finite
integer sources above flintmax have a power-of-two spacing. -/
def doubleDepth (n : ℕ) : ℕ :=
  if n ≤ 2^53 then n else
    let step := 2^(n.log2 - 52)
    let k := n / step
    let twice := 2 * (n % step)
    if twice < step ∨ (twice = step ∧ k % 2 = 0) then k * step else (k+1) * step

theorem double_exact (n : ℕ) :
    doubleDepth n =
      (if n ≤ 2^53 then n else
        let step := 2^(n.log2 - 52)
        let k := n / step
        let twice := 2 * (n % step)
        if twice < step ∨ (twice = step ∧ k % 2 = 0) then k * step else (k+1) * step) ∧
    doubleDepth (2^53+1) = 2^53 ∧ doubleDepth (2^53+3) = 2^53+4 :=
  ⟨rfl,by decide,by decide⟩

def resolved (args : Args) : Except Failure (ℕ × Bool) :=
  let d := getVar (chars "DelayLen") (keyArgs args)
  let a := getVar (chars "async") (keyArgs args)
  match integer d with
  | none => .error .unsupported
  | some z => if z < 0 then .error .negative
              else .ok (doubleDepth z.toNat, sameValues a (chars "on"))

theorem integer_exact (v : Value) :
    integer v = match v with
      | .array c [1,1] [(.finite q,.finite i)] =>
        if c ≠ .char ∧ q.den = 1 ∧ i = 0 then some q.num else none
      | _ => none := rfl

theorem resolve_callback (c : Class) (z : ℤ) (a : Value) (xs : Args) (hc : c ≠ .char) :
    resolved (callback (scalar c z) a ++ xs) =
      if z < 0 then .error .negative
      else .ok (doubleDepth z.toNat,sameValues a (chars "on")) := by
  unfold resolved
  rw [(callback_lookup ..).1,(callback_lookup ..).2]
  simp [integer,scalar,realPart,hc]

theorem resolve_defaults :
    resolved [] = .ok (9,true) ∧ resolved maskArgs = .ok (0,false) := by
  constructor
  · unfold resolved
    rw [fallbacks.1,fallbacks.2.1]
    rfl
  · exact resolve_callback .double 0 (chars "off") [] (by decide)

structure Context where
  w : Workspace
  maskType : String
  library : Bool
  hash : Hash
  old : Cache
  lines : List Handle
  search : ℕ → Request → Search
  interrupted : Bool

inductive Event where
  | log (message : String) (tags : List String)
  | defaults (v : Value) | checkMask (expected : String) | same (xs : Args)
  | munge (args : Args) | get (name : String) (xs : Args)
  | invalidate (expired : Cache) | readLines | deleteLine (handle : Handle)
  | reuse (q : Request) (action : Action) | addLine (wire : Wire DelaySlrFullV)
  | clean | save (xs : Args)

inductive Outcome where
  | skipped | failed (reason : Failure)
  | drawn (graph : Netlist DelaySlrFullV)

structure Result where
  events : List Event
  cache : Cache
  outcome : Outcome

def entering := Event.log "entering delay_slr_init" ["trace","delay_slr_init_debug"]
def exiting := Event.log "exiting delay_slr_init" ["trace","delay_slr_init_debug"]

def beforeMask := [entering, Event.defaults defaults, Event.checkMask "delay_slr"]
def beforeCache (args : Args) := beforeMask ++ [Event.same (keyArgs args)]

def deleteLines (c : Context) : List Event :=
  [.invalidate (invalidate c.old),.readLines] ++ c.lines.map Event.deleteLine

def beforeDrawing (c : Context) (args : Args) : List Event :=
  beforeCache args ++ [.munge args,.get "DelayLen" (keyArgs args),
    .get "async" (keyArgs args)] ++ deleteLines c

/-- Search results are supplied for each call, so the second dvi call
can see the handle created by the first. Stop at the first duplicate. -/
def runRequests (c : Context) (i : ℕ) : List Request → List Event × Bool
  | [] => ([],true)
  | q::qs =>
    let a := reuse c.w.block q (c.search i q)
    match a with
    | .multiple => ([.reuse q .multiple],false)
    | _ =>
      let rest := runRequests c (i+1) qs
      (.reuse q a :: rest.1,rest.2)

theorem calls_step (c : Context) (i : ℕ) (q : Request) (qs : List Request) :
    runRequests c i [] = ([],true) ∧
    runRequests c i (q::qs) =
      (let a := reuse c.w.block q (c.search i q)
       match a with
       | .multiple => ([.reuse q .multiple],false)
       | _ => (.reuse q a :: (runRequests c (i+1) qs).1,(runRequests c (i+1) qs).2)) :=
  ⟨rfl,rfl⟩

def afterSave (old : Cache) : Save → Cache
  | .write next => next
  | _ => old

def redraw (c : Context) (args : Args) (D : ℕ) (b : Bool) : Result :=
  let expired := invalidate c.old
  let calls := runRequests c 0 (requests D b)
  let pre := beforeDrawing c args ++ calls.1
  if !calls.2 then ⟨pre,expired,.failed .multipleBlocks⟩
  else if c.interrupted then ⟨pre,expired,.failed .interrupted⟩
  else
    let saved := saveState c.w c.library c.hash expired (keyArgs args)
    ⟨pre ++ (routes D b).map Event.addLine ++ [.clean,.save (keyArgs args),exiting],
      afterSave expired saved,.drawn (delaySlrFull D b)⟩

def initBlock (c : Context) (args : Args) : Result :=
  if c.maskType != "delay_slr" then ⟨beforeMask,c.old,.failed .maskTypeMismatch⟩
  else
    match sameState c.w c.hash c.old (keyArgs args) with
    | .error e => ⟨beforeCache args,c.old,.failed e⟩
    | .ok true => ⟨beforeCache args,c.old,.skipped⟩
    | .ok false =>
      match resolved args with
      | .error e => ⟨beforeDrawing c args,invalidate c.old,.failed e⟩
      | .ok (D,b) => redraw c args D b

theorem attribution :
    entering = Event.log "entering delay_slr_init" ["trace","delay_slr_init_debug"] ∧
    exiting = Event.log "exiting delay_slr_init" ["trace","delay_slr_init_debug"] ∧
    beforeMask = [entering,Event.defaults defaults,Event.checkMask "delay_slr"] :=
  ⟨rfl,rfl,rfl⟩

theorem callback_order (c : Context) (args : Args) :
    beforeCache args = beforeMask ++ [Event.same (chars "defaults" :: defaults :: args)] ∧
    deleteLines c = [.invalidate (invalidate c.old),.readLines] ++ c.lines.map Event.deleteLine ∧
    beforeDrawing c args = beforeCache args ++
      [.munge args,.get "DelayLen" (keyArgs args),.get "async" (keyArgs args)] ++ deleteLines c :=
  ⟨rfl,rfl,rfl⟩

theorem dispatch (c : Context) (args : Args) :
    initBlock c args =
      if c.maskType != "delay_slr" then ⟨beforeMask,c.old,.failed .maskTypeMismatch⟩
      else
        match sameState c.w c.hash c.old (keyArgs args) with
        | .error e => ⟨beforeCache args,c.old,.failed e⟩
        | .ok true => ⟨beforeCache args,c.old,.skipped⟩
        | .ok false =>
          match resolved args with
          | .error e => ⟨beforeDrawing c args,invalidate c.old,.failed e⟩
          | .ok (D,b) => redraw c args D b := rfl

theorem validation_first (c : Context) (args : Args) (e : Failure)
    (hm : c.maskType = "delay_slr") (he : validate c.w (keyArgs args) = some e) :
    initBlock c args = ⟨beforeCache args,c.old,.failed e⟩ := by
  simp [initBlock,hm,sameState,he]

theorem skip_iff (c : Context) (args : Args) :
    (initBlock c args).outcome = .skipped ↔ c.maskType = "delay_slr" ∧
      validate c.w (keyArgs args) = none ∧ hit c.hash c.old (keyArgs args) = true := by
  by_cases hm : c.maskType = "delay_slr"
  · cases hv : validate c.w (keyArgs args) with
    | some e => simp [initBlock,hm,sameState,hv]
    | none =>
      cases hc : hit c.hash c.old (keyArgs args) with
      | true => simp [initBlock,hm,sameState,hv,hc]
      | false =>
        simp only [initBlock,hm,bne_self_eq_false,sameState,hv,hc]
        cases hr : resolved args with
        | error e => simp
        | ok p => simp [redraw]; split_ifs <;> simp
  · simp [initBlock,hm]

theorem interrupted_redraw (c : Context) (args : Args) (D : ℕ) (b : Bool)
    (bad : (runRequests c 0 (requests D b)).2 = false ∨ c.interrupted = true) :
    redraw c args D b =
      ⟨beforeDrawing c args ++ (runRequests c 0 (requests D b)).1,invalidate c.old,
       .failed (if (runRequests c 0 (requests D b)).2 then .interrupted else .multipleBlocks)⟩ := by
  cases h : (runRequests c 0 (requests D b)).2 <;> simp_all [redraw]

theorem redraw_success (c : Context) (args : Args) (D : ℕ) (b : Bool)
    (hm : c.maskType = "delay_slr") (hv : validate c.w (keyArgs args) = none)
    (hc : hit c.hash c.old (keyArgs args) = false)
    (hr : resolved args = .ok (D,b))
    (ha : (runRequests c 0 (requests D b)).2 = true) (hi : c.interrupted = false)
    (he : (keyArgs args).length % 2 = 0) :
    initBlock c args =
      ⟨beforeDrawing c args ++ (runRequests c 0 (requests D b)).1 ++
        (routes D b).map Event.addLine ++
        [.clean,.save (keyArgs args),.log "exiting delay_slr_init" ["trace","delay_slr_init_debug"]],
       record c.library c.hash (row (keyArgs args)) (keyArgs args),.drawn (delaySlrFull D b)⟩ := by
  simp [initBlock,hm,sameState,hv,hc,hr,redraw,ha,hi,ordinary_save,he,afterSave,exiting]

theorem zero_exit (c : Context) (args : Args) (b : Bool)
    (hm : c.maskType = "delay_slr") (hv : validate c.w (keyArgs args) = none)
    (hc : hit c.hash c.old (keyArgs args) = false)
    (hr : resolved args = .ok (0,b)) (hi : c.interrupted = false)
    (he : (keyArgs args).length % 2 = 0) :
    (initBlock c args).events = beforeDrawing c args ++
      [.clean,.save (keyArgs args),.log "exiting delay_slr_init" ["trace","delay_slr_init_debug"]] := by
  rw [redraw_success c args 0 b hm hv hc hr rfl hi he]
  simp [requests,runRequests,routes]

theorem redraw_persists (c : Context) (args : Args) (D : ℕ) (b : Bool)
    (hm : c.maskType = "delay_slr") (hv : validate c.w (keyArgs args) = none)
    (hc : hit c.hash c.old (keyArgs args) = false) (hl : c.library = false)
    (hr : resolved args = .ok (D,b))
    (ha : (runRequests c 0 (requests D b)).2 = true) (hi : c.interrupted = false)
    (he : (keyArgs args).length % 2 = 0) (next : Args) :
    hit c.hash (initBlock c args).cache (keyArgs next) = true ↔ args = next := by
  rw [redraw_success c args D b hm hv hc hr ha hi he,hl]
  exact (saved_hit_iff ..).1.trans (by simp [keyArgs])

theorem resolve_exact (args : Args) :
    resolved args =
      match integer (getVar (chars "DelayLen") (keyArgs args)) with
      | none => .error .unsupported
      | some z => if z < 0 then .error .negative
                  else .ok (doubleDepth z.toNat,
                    sameValues (getVar (chars "async") (keyArgs args)) (chars "on")) := rfl

theorem resolved_run (c : Context) (args : Args) (D : ℕ) (b : Bool)
    (hm : c.maskType = "delay_slr") (hv : validate c.w (keyArgs args) = none)
    (hc : hit c.hash c.old (keyArgs args) = false)
    (hr : resolved args = .ok (D,b))
    (ha : (runRequests c 0 (requests D b)).2 = true) (hi : c.interrupted = false)
    (he : (keyArgs args).length % 2 = 0) (ins : Array (Array (Option TV))) (T : ℕ) :
    ∃ graph, (initBlock c args).outcome = .drawn graph ∧
      graph.run ins T =
        if D = 0 then #[] else #[(List.range (T+1)).toArray.map (delaySlrSpec D b ins)] := by
  rw [redraw_success c args D b hm hv hc hr ha hi he]
  exact ⟨_,rfl,delaySlrFull_run D b ins T⟩

theorem redraw_exact (c : Context) (args : Args) (D : ℕ) (b : Bool) :
    redraw c args D b =
      (let expired := invalidate c.old
       let calls := runRequests c 0 (requests D b)
       let pre := beforeDrawing c args ++ calls.1
       if !calls.2 then ⟨pre,expired,.failed .multipleBlocks⟩
       else if c.interrupted then ⟨pre,expired,.failed .interrupted⟩
       else
         let saved := saveState c.w c.library c.hash expired (keyArgs args)
         ⟨pre ++ (routes D b).map Event.addLine ++ [.clean,.save (keyArgs args),exiting],
          afterSave expired saved,.drawn (delaySlrFull D b)⟩) := rfl

end Casper.Blocks.DelaySlr

namespace Casper.Blocks.DelaySlr

/-- Wrongly supplied [] for an evaluated edit rejects even a matching cache. -/
theorem suspect_value_rejected (c : Context) (d a : Value) (e : Failure)
    (hm : c.maskType = "delay_slr") (he : checkEmpty c.w (chars "DelayLen") d = some e) :
    initBlock c (callback d a) =
      ⟨beforeCache (callback d a),c.old,.failed e⟩ := by
  apply validation_first _ _ _ hm
  have hd : checkEmpty c.w (chars "defaults") defaults = none := by
    simp [checkEmpty,show isEmpty defaults = false from rfl]
  simp [keyArgs,callback,validate,hd,he]

theorem saved_parameters (c : Context) (d a : Value) :
    saveState c.w c.library c.hash (invalidate c.old) (keyArgs (callback d a)) =
      .write (record c.library c.hash (row (keyArgs (callback d a))) (keyArgs (callback d a))) ∧
    parameters (keyArgs (callback d a)) [] =
      [(chars "async",a),(chars "DelayLen",d),(chars "defaults",defaults)] := by
  constructor
  · rw [ordinary_save]
    simp [keyArgs,callback]
  · rfl

theorem legacy_miss (hash : Hash) (xs : Args) (old : Cache) (h : old.version = none) :
    hit hash old xs = false := by simp [hit,h]

theorem save_effect (c d : Cache) (e : Failure) :
    afterSave c (.write d) = d ∧ afterSave c .odd = c ∧ afterSave c .unchanged = c ∧
      afterSave c (.failed e) = c := ⟨rfl,rfl,rfl,rfl⟩

end Casper.Blocks.DelaySlr
