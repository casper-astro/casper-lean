/- Cache state for the evaluated mask call, with the parent and leaf keys
   separate. The hash is arbitrary, including a constant collision function. -/
import CasperLean.Blocks.TwiddleCoeffZeroTyped

namespace Casper.Blocks.TwiddleCoeffZero
open Casper.HW

inductive Field
  | scalar (v : Scalar)
  | flag (v : Setting)
  | defaults (values : List (String × Scalar)) (async : Setting)
  | extra (className : String) (shape : List Nat) (contents : List String)
  deriving DecidableEq

abbrev Args := List (String × Field)

def fallback : Field :=
  .defaults [("n_inputs", ⟨.double,1⟩), ("add_latency", ⟨.double,1⟩),
    ("mult_latency", ⟨.double,2⟩), ("bram_latency", ⟨.double,2⟩),
    ("conv_latency", ⟨.double,2⟩)] (.chars "off")

/-- Exact argument order, including the defaults cell inside the key. -/
def Mask.key (m : Mask) : Args :=
  [("defaults",fallback), ("n_inputs",.scalar m.nInputs), ("add_latency",.scalar m.add),
   ("mult_latency",.scalar m.mult), ("bram_latency",.scalar m.bram),
   ("conv_latency",.scalar m.conv), ("async",.flag m.async)]

theorem key_injective (x y : Mask) : x.key = y.key ↔ x = y := by
  cases x; cases y
  simp [Mask.key]
  tauto

def getVar (name : String) (args defaults : Args) : Option Field :=
  (args.lookup name).or (defaults.lookup name)

theorem first_name_wins (name : String) (v : Field) (pre rest defaults : Args)
    (h : pre.lookup name = none) :
    getVar name (pre ++ (name,v) :: rest) defaults = some v := by
  simp [getVar,List.lookup_append,h]

theorem fallback_lookup (name : String) (args defaults : Args) (h : args.lookup name = none) :
    getVar name args defaults = defaults.lookup name := by simp [getVar,h]

/-- Resolve an omitted lane count from the defaults cell actually saved in
    the mask key. An explicit zero on the library mask still takes priority. -/
theorem initializer_fallback (m : Mask) (args : Args) (h : args.lookup "n_inputs" = none) :
    m.key.lookup "defaults" = some (.defaults
      [("n_inputs", ⟨.double,1⟩), ("add_latency", ⟨.double,1⟩),
       ("mult_latency", ⟨.double,2⟩), ("bram_latency", ⟨.double,2⟩),
       ("conv_latency", ⟨.double,2⟩)] (.chars "off")) ∧
    (match m.key.lookup "defaults" with
     | some (.defaults values _) =>
         getVar "n_inputs" args (values.map fun p => (p.1, .scalar p.2))
     | _ => none) = some (.scalar ⟨.double,1⟩) ∧
    getVar "n_inputs" ({} : Mask).key args = some (.scalar ⟨.double,0⟩) := by
  refine ⟨rfl, ?_, rfl⟩
  simp [Mask.key, fallback, getVar, h]

/-- save_state uses setfield in order. A repeated field is overwritten. -/
def savedField (key : Args) (name : String) := key.reverse.lookup name

theorem last_saved (args : Args) (name : String) (v : Field) :
    savedField (args ++ [(name,v)]) name = some v := by simp [savedField]

theorem mask_reads (m : Mask) (defaults : Args) :
    getVar "n_inputs" m.key defaults = some (.scalar m.nInputs) ∧
    getVar "add_latency" m.key defaults = some (.scalar m.add) ∧
    getVar "bram_latency" m.key defaults = some (.scalar m.bram) ∧
    getVar "mult_latency" m.key defaults = some (.scalar m.mult) ∧
    getVar "conv_latency" m.key defaults = some (.scalar m.conv) ∧
    getVar "async" m.key defaults = some (.flag m.async) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Cache where
  version : Option Nat := none
  state : Option Nat := none
  snapshot : Option Args := none
  parameters : Args := []
  persistent : Bool := false

abbrev HashKey := Args → Nat

def Cache.hit (c : Cache) (hash : HashKey) (key : Args) : Bool :=
  c.version == some 3 && c.state == some (hash key) && c.snapshot == some key

def Cache.invalidate (c : Cache) : Cache := {c with state := none}

/-- Both the leaf and butterfly use ordinary name/value keys here. Neither
    passes save_state an optional leading cell as a separate drawing key. -/
def publish (lib : Bool) (hash : HashKey) (key : Args) : Cache :=
  if lib then {parameters := key, persistent := true}
  else ⟨some 3, some (hash key), some key, key, true⟩

theorem cache_hit_iff (c : Cache) (hash : HashKey) (key : Args) :
    c.hit hash key = true ↔
    c.version = some 3 ∧ c.state = some (hash key) ∧ c.snapshot = some key := by
  simp [Cache.hit, and_assoc]

theorem cache_roundtrip (lib : Bool) (hash : HashKey) (x y : Mask) :
    (publish lib hash x.key).hit hash y.key = true ↔ lib = false ∧ x = y := by
  cases lib <;> simp [cache_hit_iff,publish,key_injective]
  exact fun h => by rw [h]

theorem invalidated_before_rewire (c : Cache) (hash : HashKey) (key : Args) :
    c.invalidate.hit hash key = false ∧ c.invalidate.parameters = c.parameters ∧
    c.invalidate.snapshot = c.snapshot ∧ c.invalidate.persistent = c.persistent := by
  simp [Cache.invalidate, Cache.hit]

/-- class, shape and ordered values are in the snapshot, even on a hash collision. -/
theorem changed_class_misses (hash : HashKey) (m : Mask) (t : Class) (h : m.mult.tag ≠ t) :
    (publish false hash m.key).hit hash
      {m with mult := {m.mult with tag := t}}.key = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have he := (cache_roundtrip _ _ _ _).mp e
  exact h (congrArg (fun p => p.mult.tag) he.2)

/-- The source may reuse a direct child even when the search returns the
    parent or duplicates. Handles, not decimal renderings, determine identity. -/
structure Found where
  parent : String
  name : String
  handle : Nat

def handles (parent name : String) (found : List Found) : List Nat :=
  ((found.filter (fun f => f.parent == parent && f.name == name)).map Found.handle).eraseDups

inductive Reuse
  | create | keep (handle : Nat) | replace (handle : Nat)
  | forced (handle : Nat) | ambiguous
  deriving DecidableEq

def reuse (source : Nat → String) (ref : String) (force : Bool) : List Nat → Reuse
  | [] => .create
  | [n] => if ((source n).replace "\n" " ").toLower == ref.toLower then .keep n
           else if force then .forced n else .replace n
  | _ => .ambiguous

theorem parent_filtered (parent name : String) (f : Found) (xs : List Found)
    (h : f.parent ≠ parent) : handles parent name (f::xs) = handles parent name xs := by
  simp [handles,h]

theorem duplicate_direct (parent name : String) (h : Nat) :
    handles parent name [⟨parent,name,h⟩,⟨parent,name,h⟩] = [h] := by
  simp [handles,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]

theorem reuse_contract (source : Nat → String) (ref : String) (force : Bool) (n m : Nat)
    (xs : List Nat) :
    reuse source ref force [] = .create ∧
    reuse source ref force [n] =
      (if ((source n).replace "\n" " ").toLower = ref.toLower then .keep n
       else if force then .forced n else .replace n) ∧
    reuse source ref force (n::m::xs) = .ambiguous := by simp [reuse]

structure Saved where
  cache : Cache := {}
  graph : Netlist Node := empty

inductive Outcome
  | retained (s : Saved)
  | drawn (s : Saved)
  | failed (expired : Cache) (reason : String)

/-- A post-invalidation exception cannot publish a partly rewired graph.
    The mask type check and munge are assumed to complete on this path. -/
def refresh (hash : HashKey) (lib : Bool) (old : Saved) (m : Mask)
    (rewireError : Option String) : Outcome :=
  if old.cache.hit hash m.key then .retained old else
  let expired := old.cache.invalidate
  match rewireError with
  | some err => .failed expired err
  | none =>
    match generateTyped m with
    | .error e => .failed expired e
    | .ok g => .drawn ⟨publish lib hash m.key, g⟩

theorem hit_keeps_graph (hash : HashKey) (lib : Bool) (old : Saved) (m : Mask)
    (err : Option String) (h : old.cache.hit hash m.key = true) :
    refresh hash lib old m err = .retained old := by simp [refresh,h]

theorem miss_failure (hash : HashKey) (lib : Bool) (old : Saved) (m : Mask) (e : String)
    (h : old.cache.hit hash m.key = false) :
    refresh hash lib old m (some e) = .failed old.cache.invalidate e ∧
    old.cache.invalidate.hit hash m.key = false := by
  exact ⟨by simp [refresh,h], (invalidated_before_rewire _ _ _).1⟩

theorem miss_success (hash : HashKey) (lib : Bool) (old : Saved) (m : Mask) (g : Netlist Node)
    (h : old.cache.hit hash m.key = false) (hg : generateTyped m = .ok g) :
    refresh hash lib old m none = .drawn ⟨publish lib hash m.key,g⟩ ∧
    (publish lib hash m.key).persistent = true ∧
    (publish lib hash m.key).parameters = m.key ∧
    ((publish lib hash m.key).hit hash m.key = true ↔ lib = false) := by
  simp [refresh,h,hg,cache_roundtrip]
  cases lib <;> simp [publish]

/-- The butterfly's defaults cell is represented by its ordered evaluated
    contents. drawing_version = 6 is inside it, draw_version = 2 outside. -/
def butterflyKey (defaultsTail : List String) (args : Args) : Args :=
  ("defaults", .extra "cell" [1,2 + defaultsTail.length]
    ("drawing_version"::"double(6)"::defaultsTail)) ::
    ("draw_version",.scalar ⟨.double,2⟩) :: args

inductive Visit
  | skip (child : Saved)
  | visit (parentExpired : Cache) (result : Outcome)
  | foreign (parentExpired : Cache) (handle : Nat)
  | conflict (parentExpired : Cache)

/-- A visit to the optimized child, up to return to butterfly_direct. A forced
    foreign child is never silently treated as the optimized drawing. -/
def visitChild (hash : HashKey) (parent : Cache) (key : Args) (old : Saved)
    (action : Reuse) (m : Mask) : Visit :=
  if parent.hit hash key then .skip old
  else match action with
    | .keep _ => .visit parent.invalidate (refresh hash false old m none)
    | .create | .replace _ => .visit parent.invalidate (refresh hash false {} m none)
    | .forced h => .foreign parent.invalidate h
    | .ambiguous => .conflict parent.invalidate

theorem independent_visits (hash : HashKey) (parent : Cache) (key : Args) (old : Saved)
    (m : Mask) (n : Nat) (hp : parent.hit hash key = false) :
    visitChild hash parent key old (.keep n) m =
      .visit parent.invalidate (refresh hash false old m none) ∧
    visitChild hash parent key old (.replace n) m =
      .visit parent.invalidate (refresh hash false {} m none) ∧
    visitChild hash parent key old .create m =
      .visit parent.invalidate (refresh hash false {} m none) ∧
    visitChild hash parent key old (.forced n) m = .foreign parent.invalidate n ∧
    visitChild hash parent key old .ambiguous m = .conflict parent.invalidate := by
  simp [visitChild,hp]

theorem retained_on_child_hit (hash : HashKey) (parent : Cache) (key : Args) (old : Saved)
    (m : Mask) (n : Nat) (hp : parent.hit hash key = false)
    (hc : old.cache.hit hash m.key = true) :
    visitChild hash parent key old (.keep n) m = .visit parent.invalidate (.retained old) := by
  simp [visitChild,hp,refresh,hc]

theorem parent_short_circuit (hash : HashKey) (parent : Cache) (key : Args) (old : Saved)
    (m : Mask) (a : Reuse) (hp : parent.hit hash key = true) :
    visitChild hash parent key old a m = .skip old := by simp [visitChild,hp]

theorem butterfly_version (tail : List String) (args : Args) :
    (butterflyKey tail args).take 2 =
     [("defaults", .extra "cell" [1,2 + tail.length] ("drawing_version"::"double(6)"::tail)),
      ("draw_version",.scalar ⟨.double,2⟩)] := rfl

theorem stale_or_fresh_draw (hash : HashKey) (parent : Cache) (key : Args) (old : Saved)
    (m : Mask) (n : Nat) (hp : parent.hit hash key = false)
    (hc : old.cache.hit hash m.key = false) (q : Scalar) (L : Nat)
    (hn : m.nInputs.value ≠ 0) (ha : m.aggregate = some q) (hl : q.value = L) :
    let result := Visit.visit parent.invalidate
      (.drawn ⟨publish false hash m.key, drawing L (m.async.matches "on")⟩)
    visitChild hash parent key old (.keep n) m = result ∧
    visitChild hash parent key old .create m = result ∧
    visitChild hash parent key old (.replace n) m = result := by
  have hg := (typed_success m hn q L ha hl).1
  have hf : ({} : Saved).cache.hit hash m.key = false := rfl
  simp [visitChild, hp, refresh, hc, hf, hg]

theorem empty_redraw (hash : HashKey) (lib : Bool) (old : Saved) (m : Mask)
    (h : old.cache.hit hash m.key = false) (hz : m.nInputs.value = 0) :
    refresh hash lib old m none = .drawn ⟨publish lib hash m.key,empty⟩ := by
  simp [refresh, h, generateTyped, hz]

/-- For this ordered calling convention, the parent keeps the original six
    classes and values. Other name/value pairs are part of the key as well. -/
def TimingInputs.key (r : TimingInputs) (defaultsTail : List String) (rest : Args) : Args :=
  butterflyKey defaultsTail
    ([("mult_latency",.scalar r.mult), ("add_latency",.scalar r.add),
      ("bram_latency",.scalar r.bram), ("conv_latency",.scalar r.conv),
      ("add_pipe_latency",.scalar r.addPipe), ("mult_pipe_latency",.scalar r.multPipe)] ++ rest)

theorem parent_timing_snapshot (hash : HashKey) (x y : TimingInputs) (tail : List String)
    (args : Args) :
    (publish false hash (x.key tail args)).hit hash (y.key tail args) = true ↔ x = y := by
  have inj : x.key tail args = y.key tail args ↔ x = y := by
    cases x; cases y
    simp [TimingInputs.key,butterflyKey]
  simp [cache_hit_iff,publish,inj]
  exact fun h => by rw [h]

theorem widening_bindings (r : TimingInputs) (base p : Singleton) (h : r.widen base = some p) :
    round64 r.mult.value = some p.mult ∧ round64 r.add.value = some p.add ∧
    round64 r.bram.value = some p.bram ∧ round64 r.conv.value = some p.conv ∧
    round64 r.addPipe.value = some p.addPipe ∧ round64 r.multPipe.value = some p.multPipe ∧
    p.route = base.route ∧ p.async = base.async ∧ p.floatSetting = base.floatSetting ∧
    p.useHDL = base.useHDL ∧ p.embedded = base.embedded ∧ p.dspAdders = base.dspAdders := by
  simp [TimingInputs.widen, Option.bind_eq_some_iff] at h
  obtain ⟨_,h₁,_,h₂,_,h₃,_,h₄,_,h₅,_,h₆,rfl⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A fresh child or a reused child after a miss runs the aligned graph.
    A real child hit preserves the stored graph, even if manually damaged.
    No correctness property of the pre-existing graph is assumed here. -/
theorem singleton_visit (hash : HashKey) (parent : Cache) (key : Args) (old : Saved)
    (n : Nat) (hp : parent.hit hash key = false)
    (p : Singleton) (h : p.route = .coeffZero) (he : p.ExactSums)
    (L : Nat) (hl : p.generalCycles = L) (ins : Streams) (T : Nat) :
    ∃ m, p.workspace = some m ∧
      let g := drawing L (p.async.matches "on")
      let fresh := Visit.visit parent.invalidate (.drawn ⟨publish false hash m.key,g⟩)
      visitChild hash parent key old .create m = fresh ∧
      visitChild hash parent key old (.replace n) m = fresh ∧
      visitChild hash parent key old (.keep n) m =
        (if old.cache.hit hash m.key then .visit parent.invalidate (.retained old) else fresh) ∧
      g.run ins T = spec L (p.async.matches "on") ins T := by
  obtain ⟨m,hw,_,hg,_⟩ := typed_singleton_contract p h he L hl ins T
  refine ⟨m,hw,?_⟩
  have hf : ({} : Saved).cache.hit hash m.key = false := rfl
  cases hc : old.cache.hit hash m.key <;>
    simp [visitChild, hp, refresh, hc, hf, hg, drawing_run_spec]

/- Nonvacuity at a narrow-class boundary. The double transport avoids the
    direct mask's signed 8-bit saturation and includes both extra pipelines. -/
set_option maxRecDepth 4096 in
theorem widened_pipeline_example :
    let raw : TimingInputs := ⟨⟨.integer true .b8,127⟩,⟨.integer true .b8,-1⟩,
      ⟨.double,2⟩,⟨.double,0⟩,⟨.integer false .b8,3⟩,⟨.single,2⟩⟩
    let base : Singleton := {embedded := .cell "on", async := .cell "on"}
    let p := {base with mult := 127, add := -1, conv := 0, addPipe := 3, multPipe := 2}
    raw.widen base = some p ∧ p.route = .coeffZero ∧ p.ExactSums ∧ p.generalCycles = 132 := by
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  unfold Singleton.ExactSums
  decide +kernel

end Casper.Blocks.TwiddleCoeffZero
