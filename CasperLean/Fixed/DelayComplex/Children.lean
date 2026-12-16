import CasperLean.Fixed.DelayComplex.Graph

namespace Casper.Fixed.DelayComplex

def required (p : Config) : List String :=
  if p.depth = 0 then [] else if p.bram then ["DelayLen","bram_latency","use_dsp48","async"]
  else ["DelayLen","async"]

def settings (p : Config) : List (String × String) :=
  if p.depth = 0 then [] else if p.bram then
    [("DelayLen","delay"), ("bram_latency","bram_latency"), ("async","off")]
  else [("DelayLen","delay"), ("async","off")]

def position (component : Nat) : List Nat :=
  let y := 25 + 70*(component-1)
  [160,y,205,y+40]

def bramDefaults : Value := .defaults [("DelayLen", .number 0), ("bram_latency", .number 2),
  ("use_dsp48", .text "off"), ("async", .text "off"), ("block_version", .number 5)]

def slrDefaults : Value := .defaults [("DelayLen", .number 9), ("async", .text "on"),
  ("reg_retiming", .text "on"), ("block_version", .number 1)]

/-- Explicit child calls. Positive BRAM validation has normalized both operands to double. -/
def childKey (a : Args) (p : Config) (dsp : Bool) : Args :=
  if p.bram then
    [("defaults", bramDefaults), ("tap_child", .logical false),
     ("DelayLen", .num .double p.depth), ("bram_latency", .num .double p.latency),
     ("use_dsp48", .text (if dsp then "on" else "off")), ("async", .text "off"),
     ("exact_bram_timing", .typedTiming p.depth p.latency .double .double)]
  else [("defaults", slrDefaults), ("DelayLen", get "delay" a), ("async", .text "off")]

theorem zero_settings (p : Config) (hd : p.depth = 0) :
    mode p = "bypass" ∧ required p = [] ∧ settings p = [] := by
  simp [required, settings, mode, hd]

theorem bram_settings (a : Args) (p : Config) (dsp : Bool) (hd : p.depth ≠ 0)
    (hb : p.bram = true) :
    mode p = "delay_bram" ∧ required p = ["DelayLen","bram_latency","use_dsp48","async"] ∧
    settings p = [("DelayLen","delay"), ("bram_latency","bram_latency"), ("async","off")] ∧
    childKey a p dsp = [("defaults", .defaults [("DelayLen", .number 0),
      ("bram_latency", .number 2), ("use_dsp48", .text "off"), ("async", .text "off"),
      ("block_version", .number 5)]), ("tap_child", .logical false),
      ("DelayLen", .num .double p.depth), ("bram_latency", .num .double p.latency),
      ("use_dsp48", .text (if dsp then "on" else "off")), ("async", .text "off"),
      ("exact_bram_timing", .typedTiming p.depth p.latency .double .double .double)] := by
  simp [mode, required, settings, childKey, bramDefaults, hd, hb]

theorem slr_settings (a : Args) (p : Config) (dsp : Bool) (hd : p.depth ≠ 0)
    (hb : p.bram = false) :
    mode p = "delay_slr" ∧ required p = ["DelayLen","async"] ∧
    settings p = [("DelayLen","delay"), ("async","off")] ∧
    childKey a p dsp = [("defaults", .defaults [("DelayLen", .number 9), ("async", .text "on"),
      ("reg_retiming", .text "on"), ("block_version", .number 1)]),
      ("DelayLen", get "delay" a), ("async", .text "off")] := by
  simp [mode, required, settings, childKey, slrDefaults, hd, hb]

structure Child where
  maskType : String
  names : List String
  dsp : Bool
  linked : Bool
  cache : Cache
  circuit : Core
  active : Bool
  pending : Bool
  resizable : Bool
  rectangle : List Nat
  bindings : List (String × String)

inductive Choice
  | absent | remove | add | replace | reuse
  deriving DecidableEq

def choose (p : Config) (old : Option Child) : Choice :=
  match old with
  | none => if p.depth = 0 then .absent else .add
  | some c =>
    if p.depth = 0 then .remove
    else if c.maskType != mode p || !(required p).all (fun name => c.names.contains name)
    then .replace else .reuse

theorem choices (p : Config) (c : Child) :
    choose p none = (if p.depth = 0 then .absent else .add) ∧
    choose p (some c) = (if p.depth = 0 then .remove else
      if c.maskType = mode p ∧ (∀ name ∈ required p, name ∈ c.names) then .reuse else .replace) := by
  simp [choose]
  grind

def selected (p : Config) (old : Option Child) : Option Child :=
  if choose p old = .reuse then old else none

theorem selection (p : Config) (old : Option Child) (c : Child) :
    selected p old = some c ↔ old = some c ∧ p.depth ≠ 0 ∧ c.maskType = mode p ∧
      (∀ name ∈ required p, name ∈ c.names) := by
  cases old with
  | none => simp [selected]
  | some prior =>
    unfold selected
    rw [(choices p prior).2]
    split <;> simp_all
    grind

inductive Action
  | skip | guarded | hit | intact | resize | rebuild
  deriving DecidableEq

/-- Inspection represents the successful, post-recovery synchronous core.
The active guard belongs only to the BRAM child. -/
def action (h : Hash) (a : Args) (p : Config) (prior : Option Child) : Action :=
  if p.depth = 0 then .skip else
  match prior with
  | none => .rebuild
  | some c =>
    let k := childKey a p c.dsp
    if p.bram then
      if c.active then .guarded
      else if sameBram h c.cache k (.typedTiming p.depth p.latency .double .double) && !c.pending
        then .hit
      else if c.circuit = core p c.dsp then .intact
      else if c.resizable then .resize else .rebuild
    else if sameState h c.cache k then .hit else .rebuild

theorem bram_action (h : Hash) (a : Args) (p : Config) (c : Child)
    (hd : p.depth ≠ 0) (hb : p.bram = true) :
    action h a p (some c) =
      if c.active then .guarded else
      if sameBram h c.cache (childKey a p c.dsp) (.typedTiming p.depth p.latency .double .double)
        = true ∧ c.pending = false then .hit else
      if c.circuit = core p c.dsp then .intact else if c.resizable then .resize else .rebuild := by
  simp [action, hd, hb]

theorem slr_action (h : Hash) (a : Args) (p : Config) (c : Child)
    (hd : p.depth ≠ 0) (hb : p.bram = false) :
    action h a p (some c) =
      if sameState h c.cache (childKey a p c.dsp) then .hit else .rebuild := by
  simp [action, hd, hb]

structure Installed where
  choice : Choice
  step : Action
  unlink : Bool
  parameters : List (String × String)
  rectangle : List Nat
  child : Option Child

def install (h : Hash) (lib : Bool) (a : Args) (p : Config) (j : Nat) (old : Option Child) :
    Installed :=
  let prior := selected p old
  let step := action h a p prior
  if p.depth = 0 then ⟨choose p old,step,false,[],[],none⟩ else
  let dsp := (prior.map Child.dsp).getD false
  let link := (prior.map Child.linked).getD true
  let fresh : Child := ⟨mode p,required p,dsp,false,save h lib (childKey a p dsp),
    core p dsp,false,false,false,position j,settings p⟩
  let result := match prior with
    | none => fresh
    | some c => if step = .hit ∨ step = .guarded then { c with linked := false, rectangle := position j, bindings := settings p }
                else { fresh with names := c.names }
  ⟨choose p old,step,link,settings p,position j,some result⟩

theorem positions : position 1 = [160,25,205,65] ∧ position 2 = [160,95,205,135] := ⟨rfl,rfl⟩

theorem clear_child (h : Hash) (lib : Bool) (a : Args) (p : Config) (j : Nat)
    (old : Option Child) (hz : p.depth = 0) :
    install h lib a p j old = ⟨if old.isSome then .remove else .absent,.skip,false,[],[],none⟩ := by
  cases old <;> simp [install, choose, action, hz]

theorem new_child (h : Hash) (lib : Bool) (a : Args) (p : Config) (j : Nat)
    (old : Option Child) (hd : p.depth ≠ 0) (hs : selected p old = none) :
    install h lib a p j old = ⟨choose p old,.rebuild,true,settings p,position j,
      some ⟨mode p,required p,false,false,save h lib (childKey a p false),
        core p false,false,false,false,position j,settings p⟩⟩ := by
  simp [install, action, hs, hd]

theorem retained_child (h : Hash) (lib : Bool) (a : Args) (p : Config) (j : Nat)
    (old : Option Child) (c : Child) (hd : p.depth ≠ 0) (hs : selected p old = some c) :
    let step := action h a p (some c)
    install h lib a p j old = ⟨choose p old,step,c.linked,settings p,position j,
      some (if step = .hit ∨ step = .guarded then { c with linked := false, rectangle := position j, bindings := settings p }
        else ⟨mode p,c.names,c.dsp,false,save h lib (childKey a p c.dsp),
          core p c.dsp,false,false,false,position j,settings p⟩)⟩ := by
  simp [install, hs, hd]

end Casper.Fixed.DelayComplex
