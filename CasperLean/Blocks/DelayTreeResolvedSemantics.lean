import CasperLean.Blocks.DelayTreeResolvedCore

/-!
# Structural origin and exact execution of every resolved delay-tree graph

Names may alias, nodes may be undriven, and cycles are permitted. Root paths
are facts about primitive and driver lookup only. They contain no stream law.
-/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

/-- A primitive returned by lookup occurs in the actual block list. -/
theorem prim_mem {nl : Netlist Node} {n : Node} {p : Prim}
    (h : nl.prim n = some p) : (n,p) ∈ nl.blocks := by
  unfold Netlist.prim at h
  obtain ⟨⟨m,q⟩,hf,hq⟩ := Option.map_eq_some_iff.mp h
  have hn : m = n := by simpa using List.find?_some hf
  cases hn
  cases hq
  exact List.mem_of_find?_eq_some hf

theorem lookup_fits {nl : Netlist Node} (wf : WellFormed nl) {n : Node} {p : Prim}
    (h : nl.prim n = some p) : Fits n p := wf.blocks n p (prim_mem h)

/-- Every actual driver has the source role and port proved by construction. -/
theorem driver_source {nl : Netlist Node} (wf : WellFormed nl) {n s : Node} {q : ℕ}
    (h : nl.driver n 1 = some (s,q)) : q = 1 ∧ isSource s = true := by
  unfold Netlist.driver at h
  obtain ⟨w,hw,he⟩ := Option.map_eq_some_iff.mp h
  have hf := wf.wires w (List.mem_of_find?_eq_some hw)
  have hp := Prod.mk.inj he
  exact ⟨hp.2.symm.trans hf.1, by simpa [← hp.1] using hf.2.2⟩

/-- A finite path from the actual input. Rank counts wires, including the final
outport wire; a register at rank k therefore has k one-cycle delays. -/
inductive RootPath (nl : Netlist Node) : Node → ℕ → Prop
  | input (hp : nl.prim .input = some (.inport 1)) : RootPath nl .input 0
  | reg {c r : String} {parent : Node} {rank : ℕ} {rt : Bool}
      (hp : nl.prim (.reg c r) = some (.delay 1 rt))
      (hd : nl.driver (.reg c r) 1 = some (parent,1))
      (hs : isSource parent = true) (path : RootPath nl parent rank) :
      RootPath nl (.reg c r) (rank+1)
  | output {r : String} {parent : Node} {rank port : ℕ}
      (hp : nl.prim (.output r) = some (.outport port))
      (hd : nl.driver (.output r) 1 = some (parent,1))
      (hs : isSource parent = true) (path : RootPath nl parent rank) :
      RootPath nl (.output r) (rank+1)

/-- Deterministic lookup makes the input distance unique, even when the graph
contains arbitrary unrelated cycles and duplicate block-list entries. -/
theorem rootPath_unique {nl : Netlist Node} {n : Node} {a b : ℕ}
    (ha : RootPath nl n a) (hb : RootPath nl n b) : a = b := by
  induction ha generalizing b with
  | input hp => cases hb; rfl
  | reg hp hd hs path ih =>
      cases hb with
      | reg hp' hd' hs' path' =>
          have he := (Prod.mk.inj (Option.some.inj (hd.symm.trans hd'))).1
          cases he
          exact congrArg (fun k => k+1) (ih path')
  | output hp hd hs path ih =>
      cases hb with
      | output hp' hd' hs' path' =>
          have he := (Prod.mk.inj (Option.some.inj (hd.symm.trans hd'))).1
          cases he
          exact congrArg (fun k => k+1) (ih path')

theorem rootPath_mem {nl : Netlist Node} {n : Node} {k : ℕ}
    (h : RootPath nl n k) : n ∈ nl.blocks.map Prod.fst := by
  cases h with
  | input hp => exact List.mem_map_of_mem (prim_mem hp)
  | reg hp hd hs path => exact List.mem_map_of_mem (prim_mem hp)
  | output hp hd hs path => exact List.mem_map_of_mem (prim_mem hp)

/-- A root path supplies distinct actual block identities, one at each rank.
This is a structural finite-graph fact, independent of data or execution. -/
theorem rootPath_chain {nl : Netlist Node} {n : Node} {k : ℕ}
    (h : RootPath nl n k) :
    ∃ ns : List Node, ns.length = k+1 ∧ ns.Nodup ∧
      ∀ m ∈ ns, ∃ j ≤ k, RootPath nl m j := by
  induction h with
  | input hp =>
      refine ⟨[.input],rfl,by simp,?_⟩
      intro m hm
      have hm' : m = .input := by simpa using hm
      subst m
      exact ⟨0,le_rfl,.input hp⟩
  | @reg c r parent k rt hp hd hs path ih =>
      obtain ⟨ns,hlen,hnd,hall⟩ := ih
      have current : RootPath nl (.reg c r) (k+1) := .reg hp hd hs path
      refine ⟨.reg c r :: ns,by simp [hlen],?_,?_⟩
      · apply List.nodup_cons.mpr
        refine ⟨?_,hnd⟩
        intro hm
        obtain ⟨j,hj,hp'⟩ := hall (.reg c r) hm
        have he := rootPath_unique current hp'
        omega
      · intro m hm
        rcases List.mem_cons.mp hm with hm | hm
        · subst m; exact ⟨k+1,le_rfl,current⟩
        · obtain ⟨j,hj,hp'⟩ := hall m hm
          exact ⟨j,by omega,hp'⟩
  | @output r parent k port hp hd hs path ih =>
      obtain ⟨ns,hlen,hnd,hall⟩ := ih
      have current : RootPath nl (.output r) (k+1) := .output hp hd hs path
      refine ⟨.output r :: ns,by simp [hlen],?_,?_⟩
      · apply List.nodup_cons.mpr
        refine ⟨?_,hnd⟩
        intro hm
        obtain ⟨j,hj,hp'⟩ := hall (.output r) hm
        have he := rootPath_unique current hp'
        omega
      · intro m hm
        rcases List.mem_cons.mp hm with hm | hm
        · subst m; exact ⟨k+1,le_rfl,current⟩
        · obtain ⟨j,hj,hp'⟩ := hall m hm
          exact ⟨j,by omega,hp'⟩

/-- No hidden fuel or bounded-time hypothesis: every rooted path is shorter
than the finite actual block list. Cycles cannot constitute a root path. -/
theorem rootPath_rank_lt_blocks {nl : Netlist Node} {n : Node} {k : ℕ}
    (h : RootPath nl n k) : k < nl.blocks.length := by
  obtain ⟨ns,hlen,hnd,hall⟩ := rootPath_chain h
  have hsub : ns ⊆ nl.blocks.map Prod.fst := by
    intro m hm
    obtain ⟨j,hj,hp⟩ := hall m hm
    exact rootPath_mem hp
  have hlen' := hnd.length_le_of_subset hsub
  simp only [List.length_map,hlen] at hlen'
  omega

/-- Outports do not add a delay; registers and the input use their path rank. -/
def delayOf (n : Node) (rank : ℕ) : ℕ :=
  if isSource n then rank else rank-1

noncomputable def rootRank (nl : Netlist Node) (n : Node) : Option ℕ := by
  classical
  exact if h : ∃ k, RootPath nl n k then some (Nat.find h) else none

/-- The origin descriptor is a delay count obtained from structural reachability,
not from a sample value or an execution result. -/
noncomputable def origin (nl : Netlist Node) (n : Node) : Option ℕ :=
  (rootRank nl n).map (delayOf n)

theorem rootRank_some_iff (nl : Netlist Node) (n : Node) (k : ℕ) :
    rootRank nl n = some k ↔ RootPath nl n k := by
  classical
  unfold rootRank
  split_ifs with h
  · constructor
    · intro he
      have hk := Option.some.inj he
      simpa [← hk] using Nat.find_spec h
    · intro hp
      exact congrArg some (rootPath_unique (Nat.find_spec h) hp)
  · constructor
    · intro he; contradiction
    · intro hp; exact False.elim (h ⟨k,hp⟩)

theorem rootRank_none_iff (nl : Netlist Node) (n : Node) :
    rootRank nl n = none ↔ ¬ ∃ k, RootPath nl n k := by
  classical
  by_cases h : ∃ k, RootPath nl n k <;> simp [rootRank,h]

theorem origin_some_iff (nl : Netlist Node) (n : Node) (d : ℕ) :
    origin nl n = some d ↔ ∃ k, RootPath nl n k ∧ delayOf n k = d := by
  simp [origin, Option.map_eq_some_iff, rootRank_some_iff]

theorem origin_none_iff (nl : Netlist Node) (n : Node) :
    origin nl n = none ↔ ¬ ∃ k, RootPath nl n k := by
  simp [origin, rootRank_none_iff]

/-- Independent closed-form semantics: rooted nodes use the input-history
formula for their path delay; nodes with no RootPath are absent, including
delay dependency cycles. Ignored graph edges do not determine this criterion. -/
noncomputable def nodeSpec (nl : Netlist Node) (x : ℕ → Option TV) (n : Node) (t : ℕ) :
    Option TV := (origin nl n).bind fun d => historySpec zeroTV d x t

/-- A structural root path is sufficient to derive the actual recursive
interpreter result at every clock and every additional fuel amount. -/
theorem eval_of_rootPath {nl : Netlist Node} {n : Node} {k : ℕ}
    (path : RootPath nl n k) (inp : ℕ → ℕ → Option TV) (extra t : ℕ) :
    nl.eval inp (extra+k+1) t n 1 =
      cascade zeroTV (delayOf n k) (inp 1) t := by
  induction path generalizing extra t with
  | input hp =>
      rw [nl.eval_inport inp hp]
      simp [delayOf,isSource,cascade]
  | @reg c r parent k rt hp hd hs path ih =>
      rw [show extra+(k+1)+1 = (extra+k+1)+1 by omega,
        nl.eval_delay inp hp hd]
      have hx : ∀ u, nl.eval inp (extra+k+1) u parent 1 = cascade zeroTV k (inp 1) u := by
        intro u
        simpa only [delayOf,hs,↓reduceIte] using ih extra u
      cases t <;> simp [hx,delayOf,isSource,cascade,delaySample,zeroTV]
  | @output r parent k port hp hd hs path ih =>
      rw [show extra+(k+1)+1 = (extra+k+1)+1 by omega,
        nl.eval_outport inp hp hd]
      have hx := ih extra t
      simp only [delayOf,hs,↓reduceIte] at hx
      simpa [delayOf,isSource] using hx

/-- A node with no RootPath has no value at ANY fuel or clock. This includes
delay dependency cycles, without a hidden sufficient-fuel assumption; unrelated
or ignored cycle edges alone do not make a rooted node absent. -/
theorem eval_none_of_no_path (nl : Netlist Node) (wf : WellFormed nl)
    (inp : ℕ → ℕ → Option TV) (n : Node) (h : ¬ ∃ k, RootPath nl n k)
    (fuel t : ℕ) : nl.eval inp fuel t n 1 = none := by
  induction fuel generalizing n t with
  | zero => rfl
  | succ fuel ih =>
      cases hp : nl.prim n with
      | none => exact nl.eval_none inp hp fuel t 1
      | some p =>
          have hf := lookup_fits wf hp
          cases n with
          | input =>
              change p = .inport 1 at hf
              subst p
              exact False.elim (h ⟨0,.input hp⟩)
          | reg c r =>
              obtain ⟨rt,rfl⟩ := hf
              cases hd : nl.driver (.reg c r) 1 with
              | none => simp [Netlist.eval,hp,hd]
              | some pair =>
                  rcases pair with ⟨parent,q⟩
                  obtain ⟨rfl,hs⟩ := driver_source wf hd
                  have hn : ¬ ∃ k, RootPath nl parent k := by
                    rintro ⟨k,hk⟩
                    exact h ⟨k+1,.reg hp hd hs hk⟩
                  simp only [nl.eval_delay inp hp hd, ih (n := parent) (t := t) hn,
                    Option.bind_none]
          | output r =>
              obtain ⟨port,rfl⟩ := hf
              cases hd : nl.driver (.output r) 1 with
              | none => simp [Netlist.eval,hp,hd,Prim.stateful,Prim.arity]
              | some pair =>
                  rcases pair with ⟨parent,q⟩
                  obtain ⟨rfl,hs⟩ := driver_source wf hd
                  have hn : ¬ ∃ k, RootPath nl parent k := by
                    rintro ⟨k,hk⟩
                    exact h ⟨k+1,.output hp hd hs hk⟩
                  rw [nl.eval_outport inp hp hd]
                  exact ih (n := parent) (t := t) hn
          | terminator r =>
              change p = .sink "built-in/terminator" [] at hf
              subst p
              exact nl.eval_sink inp hp fuel t 1

/-- The complete formula is stable at every sufficiently large structural
fuel, including the decremented fuel used by primitive transition equations. -/
theorem eval_contract_fuel (nl : Netlist Node) (wf : WellFormed nl)
    (inp : ℕ → ℕ → Option TV) (n : Node) (t fuel : ℕ)
    (hfu : nl.blocks.length+1 ≤ fuel) :
    nl.eval inp fuel t n 1 = nodeSpec nl (inp 1) n t := by
  classical
  by_cases h : ∃ k, RootPath nl n k
  · obtain ⟨k,hk⟩ := h
    have ho : origin nl n = some (delayOf n k) :=
      (origin_some_iff nl n _).mpr ⟨k,hk,rfl⟩
    have hb := rootPath_rank_lt_blocks hk
    have he := eval_of_rootPath hk inp (fuel-k-1) t
    have hfe : (fuel-k-1)+k+1 = fuel := by omega
    rw [hfe] at he
    rw [he,nodeSpec,ho,Option.bind_some,
      cascade_eq_historySpec zeroTV zeroTV_idempotent]
  · rw [eval_none_of_no_path nl wf inp n h,
      nodeSpec,(origin_none_iff nl n).mpr h]
    rfl

/-- Complete actual-evaluator contract, including arbitrary aliases, cycles,
missing nodes and undriven paths. The structural premise is builder invariant. -/
theorem eval_contract (nl : Netlist Node) (wf : WellFormed nl)
    (inp : ℕ → ℕ → Option TV) (n : Node) (t : ℕ) :
    nl.eval inp (nl.blocks.length+2) t n 1 = nodeSpec nl (inp 1) n t :=
  eval_contract_fuel nl wf inp n t (nl.blocks.length+2) (by omega)

/-- The public interface records each surviving actual outport block and its
resolved port metadata, in block-list order. It does not invent missing ports. -/
def outputPorts (nl : Netlist Node) : Array (Node × ℕ) :=
  (nl.blocks.filterMap fun (n,p) => match p with
    | .outport port => some (n,port)
    | _ => none).toArray

def outputNode (nl : Netlist Node) (r : Fin (outputPorts nl).size) : Node :=
  ((outputPorts nl)[r]).1

/-- Finite prefixes of actual Netlist.eval, with a proved graph-size fuel bound. -/
def execute (nl : Netlist Node) (x : ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  Array.ofFn fun r : Fin (outputPorts nl).size => Array.ofFn fun t : Fin (T+1) =>
    nl.eval (fun _ => x) (nl.blocks.length+2) t.val (outputNode nl r) 1

def sample (nl : Netlist Node) (x : ℕ → Option TV) (T r t : ℕ) : Option TV :=
  ((execute nl x T)[r]?.bind fun ys => ys[t]?).getD none

noncomputable def contract (nl : Netlist Node) (x : ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  Array.ofFn fun r : Fin (outputPorts nl).size => Array.ofFn fun t : Fin (T+1) =>
    nodeSpec nl x (outputNode nl r) t.val

theorem execute_contract (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T : ℕ) : execute nl x T = contract nl x T := by
  apply congrArg Array.ofFn
  funext r
  apply congrArg Array.ofFn
  funext t
  exact eval_contract nl wf (fun _ => x) (outputNode nl r) t.val

theorem sample_contract (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r t : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T) :
    sample nl x T r t = nodeSpec nl x (outputNode nl ⟨r,hr⟩) t := by
  simp only [sample,execute,Array.getElem?_ofFn,hr,dite_eq_left,
    Option.bind_some,show t < T+1 by omega,Option.getD_some]
  exact eval_contract nl wf (fun _ => x) (outputNode nl ⟨r,hr⟩) t

/-- All-node observation; in particular every generated register is included. -/
def state (nl : Netlist Node) (x : ℕ → Option TV) (n : Node) (t : ℕ) : Option TV :=
  nl.eval (fun _ => x) (nl.blocks.length+2) t n 1

theorem state_contract (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (n : Node) (t : ℕ) :
    state nl x n t = nodeSpec nl x n t :=
  eval_contract nl wf (fun _ => x) n t

end Casper.Blocks.DelayTree.Resolved
