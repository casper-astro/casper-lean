import CasperLean.Candidates

namespace FixedPipelineClient
open Casper.Fixed.Pipeline

variable (hash : Hash) (lib : Bool) (old : Diagram) (v : Value) (n : Nat)

example : defaults = [("block_version",.number .double 2)] ∧
    getVar "block_version" [] = .number .double 2 ∧ getVar "latency" [] = .nonfinite ∧
    getVar "latency" [("csp_latency",.number .double 3)] = .nonfinite := fallback_values

example : getVar "latency" [("other",.nonfinite),("latency",v),("latency",.logical true)] = v :=
  by rw [skip_other _ _ _ _ (by decide), first_name]

example : key (callback v) =
    [("defaults",.cell [("block_version",.number .double 2)]), ("latency",.scalar v)] :=
  key_order v

example : resolve v = some n ↔
    (∃ k m, v = .number k (.ofNat m) ∧ n = latency k m) ∨
    (v = .logical false ∧ n = 0) ∨ (v = .logical true ∧ n = 1) := config_coverage v n

example : resolve (.logical false) = some 0 ∧ resolve (.logical true) = some 1 := logical_exact
example : resolve (.number .single (.ofNat n)) = some n ∧
    resolve (.number .double (.ofNat n)) = some n := floating_exact n
example : resolve (.number (.integer "uint64") (.ofNat 9007199254740993)) = some 9007199254740992 := by
  rw [integer_rounding]
  decide

example (k : Storage) :
    let noEdit := fun a => initializeDrawing hash lib old "pipeline" a = ⟨.invalidLatency,old,[]⟩
    noEdit [] ∧ noEdit [("csp_latency",.number .double 3)] ∧
    noEdit [("latency",.number k (.negSucc n))] ∧ noEdit [("latency",.fractional)] ∧
    noEdit [("latency",.complex)] ∧ noEdit [("latency",.nonfinite)] ∧
    noEdit [("latency",.nonscalar)] ∧ noEdit [("latency",.nonnumeric)] :=
  rejected_edits hash lib old k n

example : initializeDrawing hash lib old "other" (callback v) = ⟨.maskMismatch,old,[]⟩ :=
  wrong_mask hash lib old _ (by decide) _

example (c : Cache) (k : Key) :
    sameState hash c k = true ↔ c.version = some 3 ∧ c.state = some (hash k) ∧
      c.snapshot = some k := state_iff hash c k

example (k k' : Key) (h : k ≠ k') (ps : Option Key) :
    let c : Cache := ⟨some 3,some (hash k'),some k,ps,true⟩
    sameState hash c k' = false ∧ sameStateExact hash c k' = false :=
  collision_miss hash k k' h ps

example (ps : Option Key) :
    let k := key (callback v)
    sameStateExact hash ⟨some 3,some (hash k),some k,ps,true⟩ k = true ↔
    ∃ fields, ps = some fields ∧ fields.length = 2 ∧
      (fields.lookup "defaults").map fieldValue =
        some (.cell [("block_version",.number .double 2)]) ∧
      fields.lookup "latency" = some (.scalar v) := exact_fields hash v ps

example (k : Key) :
    saveState hash false k = ⟨some 3,some (hash k),some k,some k,true⟩ ∧
    saveState hash true k = ⟨none,none,none,some k,true⟩ := save_fields hash k

example (g : Graph) (h : resolve v = some n) :
    initializeDrawing hash lib ⟨g,saveState hash false (key (callback v))⟩ "pipeline"
      (callback v) = ⟨.hit,⟨g,saveState hash false (key (callback v))⟩,[]⟩ :=
  cache_hit hash lib _ v n h rfl rfl rfl

example (h : resolve v = some n) (miss : old.data.snapshot ≠ some (key (callback v))) :
    initializeDrawing hash lib old "pipeline" (callback v) =
      ⟨.redrawn,⟨generate n,saveState hash lib
        [("defaults",.cell [("block_version",.number .double 2)]), ("latency",.scalar v)]⟩,
       [.clearUserData,.munge,.deleteLines,.install n,.clean,.save]⟩ :=
  redraw_miss hash lib old v n h (.inr (.inr miss))

example (m : Mask) :
    unlinked m = .ok true ↔ m.status = "none" ∧ m.kind = "pipeline" ∧
    m.live.map Prod.fst = ["latency"] ∧ m.variables = "latency=@1;" ∧
    ∃ p, m.inspection = .ok p ∧ p.style = "edit" ∧ p.evaluate = "on" ∧
      legacyCall p.init = true := unlinked_iff m

example : legacyCall "pipeline_init(gcb(),'latency',latency);" = true :=
  callback_examples.2.2.2.1
example : legacyCall "pipeline_init(gcb,'latency',2*latency);" = false :=
  callback_examples.2.2.2.2.1
example : linked ["casper_library/Delays/pipeline","casper_library_delays/pipeline"] = true := by decide
example : linked ["casper_library_delays/pipeline","other"] = false := by decide

variable (host : Host) (paths : List String) (s e : String)

example : migrate ⟨"none","pipeline",[("latency",s)],"latency=@1;",.error e⟩ paths (.ok []) host =
    .error e := migration_error _ paths host _ e rfl

example : migrate ⟨"none","pipeline",[("latency",s)],"latency=&1;",.error e⟩ paths (.ok []) host =
    .ok none := ignore_foreign _ paths host _ rfl

example : choose ⟨"unresolved","",[("latency","old")],"",.error e⟩ [("csp_latency",s)] =
    some ⟨"csp_latency",s,.slResolve⟩ := rfl
example : choose ⟨"unresolved","",[],"",.error e⟩ [("latency",s)] =
    some ⟨"latency",s,.slResolve⟩ := rfl
example : choose ⟨"resolved","pipeline",[("latency",s)],"",.error e⟩ [("csp_latency","other")] =
    some ⟨"latency",s,.workspace⟩ := rfl
example : choose ⟨"inactive","pipeline",[("latency","old"),("csp_latency",s)],"",.error e⟩ [] =
    some ⟨"csp_latency",s,.workspace⟩ := rfl

example (m : Mask) (found : identify m paths = .ok true)
    (missing : choose m [] = none) :
    migrate m paths (.ok []) host = .error "casper:pipelineUpgradeIncomplete" :=
  no_latency m paths host [] found missing

example (bad : "csp_latency" ∉ host.replacementNames) :
    upgrade host ⟨"latency",s,.workspace⟩ = .error "casper:pipelineUpgradeIncomplete" :=
  missing_target host s .workspace bad

example (b : Binding) (has : "csp_latency" ∈ host.replacementNames)
    (bad : host.inputs ≠ 1 ∨ host.outputs ≠ 1) :
    upgrade host b = .error "casper:pipelinePorts" := by
  rw [checked_upgrade host b (fun _ => has)]
  split <;> grind

example (b : Binding) (has : "csp_latency" ∈ host.replacementNames)
    (data : host.inputs = 1 ∧ host.outputs = 1)
    (ev : host.evaluate b = .ok v) (extra : host.extraPort = true) :
    upgrade host b = .error "casper:unsupportedDelayPort" := by
  rw [checked_upgrade host b (fun _ => has)]
  simp [data,ev,extra]

example (m : Mask) (found : identify m paths = .ok true) (b : Binding)
    (sel : choose m [] = some b) (target : "csp_latency" ∈ host.replacementNames)
    (ports : host.inputs = 1 ∧ host.outputs = 1) (bad : host.evaluate b = .error e) :
    migrate m paths (.ok []) host = .error e :=
  evaluation_error m paths host [] found b sel target ports e bad

example : stage host.install s .fractional = .error "validateattributes" :=
  bad_value host.install s .fractional rfl

example (p : Signature) (style : p.style = "edit") (ev : p.evaluate = "on")
    (call : legacyCall p.init = true) (target : "csp_latency" ∈ host.replacementNames)
    (ports : host.inputs = 1 ∧ host.outputs = 1 ∧ host.extraPort = false)
    (eval : host.evaluate ⟨"latency",s,.workspace⟩ = .ok v)
    (ok : resolve v = some n)
    (bad : host.install ⟨"csp_latency",s,[("latency",v)],generate n⟩ = .error e) :
    migrate ⟨"none","pipeline",[("latency",s)],"latency=@1;",.ok p⟩ paths (.ok []) host =
      .error e := by
  rw [legacy_upgrade paths host s v p style ev call target ports eval,
    install_error host.install s v n ok e bad]
  rfl

example (ok : resolve v = some n) :
    stage (fun _ => .ok ⟨s,v⟩) s v = .ok ⟨"csp_latency",s,[("latency",v)],generate n⟩ := by
  rw [verify_latency _ _ _ n ok ⟨s,v⟩ rfl]
  simp

example (ok : resolve v = some n) (ne : e ≠ s) :
    stage (fun _ => .ok ⟨e,v⟩) s v = .error "casper:pipelineLatency" := by
  rw [verify_latency _ _ _ n ok ⟨e,v⟩ rfl]
  simp [ne]

example : stage (fun _ => .ok ⟨s,.logical true⟩) s (.logical false) =
    .error "casper:pipelineLatency" := by
  rw [verify_latency _ _ _ 0 rfl ⟨s,.logical true⟩ rfl]
  simp [amount]

example : (generate 0).wires = [⟨.d,1,.q,1⟩] := by rw [bypass_graph]
example : (generate (n+1)).wires =
    (List.range n).map (fun i => ⟨.reg i,1,.reg (i+1),1⟩) ++
    [⟨.d,1,.reg 0,1⟩,⟨.reg n,1,.q,1⟩] := by rw [chain_graph]

variable {α : Type} [Zero α] (x : Nat → α) (t : Nat)

example : output (generate 0) x t = some (x t) := bypass_output x t
example : output (generate (n+1)) x t = some (if t < n+1 then 0 else x (t-(n+1))) :=
  chain_output n x t
example (i : Nat) (hi : i ≤ n) : run (generate (n+1)) x t i =
    some (if t ≤ i then 0 else x (t-(i+1))) := stage_history n i hi x t
example : output (generate n) x (t+n) = some (x t) := delivery n x t
example : savedArgs = [("latency",.number .double 3)] := mask_disclosure.2
example : output savedGraph x t = some (if t < 3 then 0 else x (t-3)) := saved_timing x t
example : (initializeDrawing hash lib ⟨savedGraph,savedData⟩ savedMask.kind savedArgs).edits =
    [.clearUserData,.munge,.deleteLines,.install 3,.clean,.save] := by rw [saved_redraw]

end FixedPipelineClient
