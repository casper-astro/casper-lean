import CasperLean.Fixed.Pipeline.Recognition
import CasperLean.Fixed.Pipeline.Init

namespace Casper.Fixed.Pipeline

abbrev Fields := List (String × String)

inductive Method where
  | workspace | slResolve

structure Binding where
  parameter : String
  expression : String
  method : Method

/-- Live fields win within each name. Modern wins across both sets of names.
    Only unresolved links contribute InstanceData. -/
def choose (m : Mask) (saved : Fields) : Option Binding :=
  let unresolved := m.status == "unresolved"
  let method := if unresolved then Method.slResolve else Method.workspace
  let names := m.live ++ (if unresolved then saved else [])
  match names.lookup "csp_latency" with
  | some expr => some ⟨"csp_latency",expr,method⟩
  | none => (names.lookup "latency").map fun expr => ⟨"latency",expr,method⟩

theorem workspace_choice (m : Mask) (saved : Fields) (h : m.status ≠ "unresolved") :
    choose m saved =
    match m.live.lookup "csp_latency" with
    | some s => some ⟨"csp_latency",s,.workspace⟩
    | none => (m.live.lookup "latency").map (fun s => ⟨"latency",s,.workspace⟩) := by
  simp [choose,h]

theorem unresolved_choice (m : Mask) (saved : Fields) (h : m.status = "unresolved") :
    choose m saved =
    match m.live.lookup "csp_latency", saved.lookup "csp_latency",
        m.live.lookup "latency", saved.lookup "latency" with
    | some s, _, _, _ | _, some s, _, _ => some ⟨"csp_latency",s,.slResolve⟩
    | _, _, some s, _ | _, _, _, some s => some ⟨"latency",s,.slResolve⟩
    | _, _, _, _ => none := by
  simp only [choose,h,beq_self_eq_true,↓reduceIte,List.lookup_append]
  cases m.live.lookup "csp_latency" <;> cases saved.lookup "csp_latency" <;>
    cases m.live.lookup "latency" <;> cases saved.lookup "latency" <;> rfl

/-- Adapter for the updater after source identification. The host supplies
    results of expression evaluation and installation, including exceptions. -/
structure Plan where
  target : String
  expression : String
  args : Args
  drawing : Graph

structure Installed where
  expression : String
  value : Value

structure Host where
  replacementNames : List String
  inputs : Nat
  outputs : Nat
  extraPort : Bool
  evaluate : Binding → Except String Value
  install : Plan → Except String Installed

def stage (install : Plan → Except String Installed) (expr : String) (v : Value) :
    Except String Plan :=
  match resolve v with
  | none => .error "validateattributes"
  | some n =>
    let plan : Plan := ⟨"csp_latency",expr,callback v,generate n⟩
    match install plan with
    | .error e => .error e
    | .ok result =>
      if result.expression = expr ∧ amount result.value = amount v then .ok plan
      else .error "casper:pipelineLatency"

def upgrade (h : Host) (b : Binding) : Except String Plan :=
  if b.parameter = "latency" ∧ "csp_latency" ∉ h.replacementNames then
    .error "casper:pipelineUpgradeIncomplete"
  else if h.inputs ≠ 1 ∨ h.outputs ≠ 1 then .error "casper:pipelinePorts"
  else match h.evaluate b with
    | .error e => .error e
    | .ok v => if h.extraPort then .error "casper:unsupportedDelayPort"
               else stage h.install b.expression v

def migrate (m : Mask) (paths : List String) (saved : Except String Fields)
    (h : Host) : Except String (Option Plan) :=
  match identify m paths with
  | .error e => .error e
  | .ok false => .ok none
  | .ok true =>
    match saved with
    | .error e => .error e
    | .ok fields =>
      match choose m fields with
      | none => .error "casper:pipelineUpgradeIncomplete"
      | some b => (upgrade h b).map some

variable (m : Mask) (paths : List String) (h : Host)

theorem migration_error (saved : Except String Fields) (e : String)
    (bad : identify m paths = .error e) :
    migrate m paths saved h = .error e := by simp [migrate,bad]

theorem ignore_foreign (saved : Except String Fields) (no : identify m paths = .ok false) :
    migrate m paths saved h = .ok none := by simp [migrate,no]

theorem unreadable_mask (e : String) (yes : identify m paths = .ok true) :
    migrate m paths (.error e) h = .error e := by simp [migrate,yes]

theorem no_latency (fields : Fields) (yes : identify m paths = .ok true)
    (absent : choose m fields = none) :
    migrate m paths (.ok fields) h = .error "casper:pipelineUpgradeIncomplete" := by
  simp [migrate,yes,absent]

theorem upgrade_result (fields : Fields) (yes : identify m paths = .ok true)
    (b : Binding) (sel : choose m fields = some b) :
    migrate m paths (.ok fields) h =
      match upgrade h b with
      | .error e => .error e
      | .ok plan => .ok (some plan) := by
  simp only [migrate,yes,sel]
  cases upgrade h b <;> rfl

theorem missing_target (s : String) (method : Method) (bad : "csp_latency" ∉ h.replacementNames) :
    upgrade h ⟨"latency",s,method⟩ = .error "casper:pipelineUpgradeIncomplete" := by
  simp [upgrade,bad]

theorem checked_upgrade (b : Binding)
    (has : b.parameter = "latency" → "csp_latency" ∈ h.replacementNames) :
    upgrade h b =
    if h.inputs = 1 ∧ h.outputs = 1 then
      match h.evaluate b with
      | .error e => .error e
      | .ok v => if h.extraPort then .error "casper:unsupportedDelayPort"
        else stage h.install b.expression v
    else .error "casper:pipelinePorts" := by
  unfold upgrade
  split <;> split <;> grind

variable (install : Plan → Except String Installed) (s : String) (v : Value)

theorem bad_value (bad : resolve v = none) :
    stage install s v = .error "validateattributes" := by simp [stage,bad]

theorem install_error (n : Nat) (ok : resolve v = some n) (e : String)
    (bad : install ⟨"csp_latency",s,[("latency",v)],generate n⟩ = .error e) :
    stage install s v = .error e := by simp [stage,ok,callback,bad]

theorem verify_latency (n : Nat) (ok : resolve v = some n) (r : Installed)
    (done : install ⟨"csp_latency",s,[("latency",v)],generate n⟩ = .ok r) :
    stage install s v =
      if r.expression ≠ s ∨ amount r.value ≠ amount v then .error "casper:pipelineLatency"
      else .ok ⟨"csp_latency",s,[("latency",v)],generate n⟩ := by
  simp only [stage,ok,callback,done]
  split <;> split <;> grind

theorem legacy_upgrade (p : Signature) (style : p.style = "edit") (ev : p.evaluate = "on")
    (call : legacyCall p.init = true) (target : "csp_latency" ∈ h.replacementNames)
    (ports : h.inputs = 1 ∧ h.outputs = 1 ∧ h.extraPort = false)
    (eval : h.evaluate ⟨"latency",s,.workspace⟩ = .ok v) :
    migrate ⟨"none","pipeline",[("latency",s)],"latency=@1;",.ok p⟩ paths (.ok []) h =
      (stage h.install s v).map some := by
  simp [migrate,identify,unlinked,style,ev,call,choose,upgrade,target,ports,eval]
  <;> rfl

theorem modern_upgrade (fields : Fields) (yes : identify m paths = .ok true)
    (method : Method) (sel : choose m fields = some ⟨"csp_latency",s,method⟩)
    (ports : h.inputs = 1 ∧ h.outputs = 1 ∧ h.extraPort = false)
    (eval : h.evaluate ⟨"csp_latency",s,method⟩ = .ok v) :
    migrate m paths (.ok fields) h = (stage h.install s v).map some := by
  simp [migrate,yes,sel,upgrade,ports,eval]

theorem evaluation_error (fields : Fields) (yes : identify m paths = .ok true)
    (b : Binding) (sel : choose m fields = some b)
    (target : "csp_latency" ∈ h.replacementNames)
    (ports : h.inputs = 1 ∧ h.outputs = 1)
    (e : String) (bad : h.evaluate b = .error e) :
    migrate m paths (.ok fields) h = .error e := by
  simp [migrate,yes,sel,upgrade,target,ports,bad]
  <;> rfl

end Casper.Fixed.Pipeline
