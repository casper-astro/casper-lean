import CasperLean.Blocks.DelayTreeResolvedSemantics
import CasperLean.Blocks.DelayTreeComplete

/-!
# Public clauses for every resolved construction graph

The graph supplies only primitive and driver lookup. Its independent origin
descriptor determines each surviving output's own delay, including aliases
that change depth and nodes with no RootPath that cannot produce data.
-/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

theorem execute_shape (nl : Netlist Node) (x : ℕ → Option TV) (T : ℕ) :
    (execute nl x T).size = (outputPorts nl).size ∧
      ∀ r : Fin (outputPorts nl).size,
        ((execute nl x T)[r.val]'(by simp [execute])).size = T+1 := by
  simp [execute]

theorem sample_outside_interface (nl : Netlist Node) (x : ℕ → Option TV)
    (T r t : ℕ) (h : (outputPorts nl).size ≤ r ∨ T < t) :
    sample nl x T r t = none := by
  rcases h with hr | ht
  · simp [sample,execute,show ¬ r < (outputPorts nl).size by omega]
  · by_cases hr : r < (outputPorts nl).size
    · simp [sample,execute,hr,show ¬ t < T+1 by omega]
    · simp [sample,execute,hr]

/-- A rooted output uses its actual graph-derived delay, not the initializer's
annotation or a nominal depth supplied as a behavioral hypothesis. -/
theorem sample_cascade (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r t d : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T)
    (ho : origin nl (outputNode nl ⟨r,hr⟩) = some d) :
    sample nl x T r t = cascade zeroTV d x t := by
  rw [sample_contract nl wf x T r t hr ht,nodeSpec,ho,Option.bind_some]
  exact (cascade_eq_historySpec zeroTV zeroTV_idempotent d x t).symm

theorem unrooted_output (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r t : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T)
    (ho : origin nl (outputNode nl ⟨r,hr⟩) = none) :
    sample nl x T r t = none := by
  rw [sample_contract nl wf x T r t hr ht,nodeSpec,ho]
  rfl

/-- Exact presence includes both reachability and every required input clock.
No fairness or value-correctness assumption is hidden in this classification. -/
theorem presence (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r t : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T) :
    (sample nl x T r t).isSome = true ↔
      ∃ d, origin nl (outputNode nl ⟨r,hr⟩) = some d ∧ PresentWindow x d t := by
  cases ho : origin nl (outputNode nl ⟨r,hr⟩) with
  | none => simp [unrooted_output nl wf x T r t hr ht ho]
  | some d =>
      rw [sample_cascade nl wf x T r t d hr ht ho]
      simpa [ho] using cascade_isSome_iff zeroTV zeroTV_idempotent d x t

/-- A missing sample is either an unrooted graph component or a hole in the
precise inclusive history window. These alternatives cover arbitrary histories. -/
theorem missing (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r t : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T) :
    sample nl x T r t = none ↔
      origin nl (outputNode nl ⟨r,hr⟩) = none ∨
        ∃ d, origin nl (outputNode nl ⟨r,hr⟩) = some d ∧
          ∃ k, t-d ≤ k ∧ k ≤ t ∧ x k = none := by
  cases ho : origin nl (outputNode nl ⟨r,hr⟩) with
  | none => simp [unrooted_output nl wf x T r t hr ht ho]
  | some d =>
      rw [sample_cascade nl wf x T r t d hr ht ho]
      simpa [ho] using cascade_none_iff zeroTV zeroTV_idempotent d x t

/-- Input-side service alone suffices for delivery. Every rooted output has its
own exact delivery clock, including all alias-induced differences in depth. -/
theorem delivery (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r k d : ℕ)
    (hr : r < (outputPorts nl).size) (ht : k+d ≤ T)
    (ho : origin nl (outputNode nl ⟨r,hr⟩) = some d)
    (service : ∀ j, k ≤ j → j ≤ k+d → (x j).isSome = true) :
    sample nl x T r (k+d) = x k := by
  rw [sample_cascade nl wf x T r (k+d) d hr ht ho]
  apply cascade_delivery zeroTV zeroTV_idempotent
  intro j hj hj'
  exact service j (by omega) hj'

theorem progress (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r k d : ℕ) (v : TV)
    (hr : r < (outputPorts nl).size) (ht : k+d ≤ T)
    (ho : origin nl (outputNode nl ⟨r,hr⟩) = some d) (hx : x k = some v)
    (service : ∀ j, k ≤ j → j ≤ k+d → (x j).isSome = true) :
    ∃ t ≤ T, t = k+d ∧ sample nl x T r t = some v := by
  exact ⟨k+d,ht,rfl,(delivery nl wf x T r k d hr ht ho service).trans hx⟩

theorem total_value (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → TV) (T r t d : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T)
    (ho : origin nl (outputNode nl ⟨r,hr⟩) = some d) :
    sample nl (fun k => some (x k)) T r t =
      some (if d ≤ t then x (t-d) else zeroTV (x 0)) := by
  rw [sample_cascade nl wf (fun k => some (x k)) T r t d hr ht ho]
  exact cascade_total zeroTV zeroTV_idempotent d x t

/-- Exact TV equality preserves width, signedness, binary point, raw bits and
decoded value. There is no numerical operation or accumulated error. -/
theorem numerical (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → TV) (T r k d : ℕ)
    (hr : r < (outputPorts nl).size) (ht : k+d ≤ T)
    (ho : origin nl (outputNode nl ⟨r,hr⟩) = some d) :
    (sample nl (fun j => some (x j)) T r (k+d)).map (fun v => (v.ty,v.bits,v.val)) =
      some ((x k).ty,(x k).bits,(x k).val) := by
  rw [total_value nl wf x T r (k+d) d hr ht ho]
  simp

theorem output_value_cases (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r t : ℕ) (v : TV)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T)
    (hv : sample nl x T r t = some v) :
    ∃ d, origin nl (outputNode nl ⟨r,hr⟩) = some d ∧
      ((d ≤ t ∧ x (t-d) = some v) ∨
        (t < d ∧ ∃ a, x 0 = some a ∧ v = zeroTV a)) := by
  classical
  cases ho : origin nl (outputNode nl ⟨r,hr⟩) with
  | none => simp [unrooted_output nl wf x T r t hr ht ho] at hv
  | some d =>
      refine ⟨d,rfl,?_⟩
      rw [sample_contract nl wf x T r t hr ht,nodeSpec,ho,Option.bind_some] at hv
      unfold historySpec at hv
      split_ifs at hv with hw hd
      · exact Or.inl ⟨hd,hv⟩
      · apply Or.inr
        refine ⟨by omega,?_⟩
        obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hv
        exact ⟨a,ha,he.symm⟩

/-- Canonical bit width is preserved for all optional histories, including
changing metadata, signed and unsigned formats, and width zero. -/
theorem canonical_bits (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (fit : ∀ k v, x k = some v → v.bits < 2^v.ty.w)
    (T r t : ℕ) (v : TV) (hr : r < (outputPorts nl).size) (ht : t ≤ T)
    (hv : sample nl x T r t = some v) : v.bits < 2^v.ty.w := by
  obtain ⟨d,ho,hcases⟩ := output_value_cases nl wf x T r t v hr ht hv
  rcases hcases with ⟨_,hx⟩ | ⟨_,a,ha,rfl⟩
  · exact fit _ _ hx
  · simp [zeroTV]

/-- The identical graph also evaluates clock-tagged shadow inputs. Absence is
unchanged, so equal payloads cannot conceal a different source event. -/
theorem tagged_refinement (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r t : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T) :
    (sample nl (tagInput x) T r t).isSome = (sample nl x T r t).isSome := by
  have h : (sample nl (tagInput x) T r t).isSome = true ↔
      (sample nl x T r t).isSome = true := by
    rw [presence nl wf (tagInput x) T r t hr ht,presence nl wf x T r t hr ht]
    simp only [tagInput_window]
  cases ha : (sample nl (tagInput x) T r t).isSome <;>
    cases hb : (sample nl x T r t).isSome <;> simp_all

theorem tagged_origin (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r t d : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T)
    (ho : origin nl (outputNode nl ⟨r,hr⟩) = some d)
    (hm : d ≤ t) (service : PresentWindow x d t) :
    sample nl x T r t = x (t-d) ∧
      sample nl (tagInput x) T r t = some ⟨{w:=t-d+1},t-d⟩ := by
  have hs' : PresentWindow (tagInput x) d t := (tagInput_window x d t).mpr service
  constructor
  · rw [sample_contract nl wf x T r t hr ht,nodeSpec,ho,Option.bind_some]
    simp [historySpec,service,hm]
  · rw [sample_contract nl wf (tagInput x) T r t hr ht,nodeSpec,ho,Option.bind_some]
    simp only [historySpec,hs',hm,↓reduceIte]
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (service (t-d) (by omega) (by omega))
    simp [tagInput,hv]

/-- Every mature tagged event is delivered exactly once on each rooted lane
under total service. The lane's graph-derived delay fixes its delivery clock. -/
theorem tagged_delivery_iff (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → TV) (T r t k d : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T)
    (ho : origin nl (outputNode nl ⟨r,hr⟩) = some d) (hm : d ≤ t) :
    (sample nl (tagInput (fun j => some (x j))) T r t).map TV.bits = some k ↔
      t = k+d := by
  rw [(tagged_origin nl wf (fun j => some (x j)) T r t d hr ht ho hm
    (by intro j _ _; rfl)).2]
  simp only [Option.map_some,Option.some.injEq]
  omega

theorem identity_order (d i j : ℕ) :
    (i+d = j+d ↔ i=j) ∧ (i+d < j+d ↔ i<j) := by omega

/-- Alignment is exact when two actual paths have equal delay. Different
resolved path lengths are exposed explicitly instead of being called aligned. -/
theorem alignment (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (T r s t d : ℕ)
    (hr : r < (outputPorts nl).size) (hs : s < (outputPorts nl).size) (ht : t ≤ T)
    (hor : origin nl (outputNode nl ⟨r,hr⟩) = some d)
    (hos : origin nl (outputNode nl ⟨s,hs⟩) = some d) :
    sample nl x T r t = sample nl x T s t := by
  rw [sample_cascade nl wf x T r t d hr ht hor,sample_cascade nl wf x T s t d hs ht hos]

/-- Arbitrary finite prefixes agree, establishing unbounded operation without
fixing a trace length or placing a bound on the number of cycles. -/
theorem prefix_consistent (nl : Netlist Node) (wf : WellFormed nl)
    (x y : ℕ → Option TV) (T U r t : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T) (hu : t ≤ U)
    (hxy : ∀ j ≤ t, x j = y j) : sample nl x T r t = sample nl y U r t := by
  rw [sample_contract nl wf x T r t hr ht,sample_contract nl wf y U r t hr hu]
  cases ho : origin nl (outputNode nl ⟨r,hr⟩) with
  | none => simp [nodeSpec,ho]
  | some d =>
      simp only [nodeSpec,ho,Option.bind_some]
      rw [← cascade_eq_historySpec zeroTV zeroTV_idempotent,
        ← cascade_eq_historySpec zeroTV zeroTV_idempotent]
      exact cascade_prefix_congr zeroTV zeroTV_idempotent d t x y hxy

/-- There exists productive nonzero operation at every positive width for
every rooted surviving lane, without an assumed child or output contract. -/
theorem useful_operation (nl : Netlist Node) (wf : WellFormed nl)
    (r d w : ℕ) (hr : r < (outputPorts nl).size)
    (ho : origin nl (outputNode nl ⟨r,hr⟩) = some d) (hw : 0 < w) :
    ∃ x : ℕ → TV,
      (∀ k, (x k).bits < 2^(x k).ty.w) ∧
      ∀ k, sample nl (fun j => some (x j)) (k+d) r (k+d) = some ⟨{w:=w},1⟩ := by
  let x : ℕ → TV := fun _ => ⟨{w:=w},1⟩
  refine ⟨x,?_,?_⟩
  · intro k
    change 1 < 2^w
    exact Nat.one_lt_two_pow (by omega)
  · intro k
    rw [total_value nl wf x (k+d) r (k+d) d hr le_rfl ho]
    simp [x]

/-- Rootedness is exactly the useful-operation condition, not an unexplained
assumption: the reverse direction follows from every actual present execution. -/
theorem productive_iff_rooted (nl : Netlist Node) (wf : WellFormed nl)
    (r : ℕ) (hr : r < (outputPorts nl).size) :
    (∃ x T t, t ≤ T ∧ (sample nl x T r t).isSome = true) ↔
      ∃ d, origin nl (outputNode nl ⟨r,hr⟩) = some d := by
  constructor
  · rintro ⟨x,T,t,ht,hp⟩
    obtain ⟨d,ho,_⟩ := (presence nl wf x T r t hr ht).mp hp
    exact ⟨d,ho⟩
  · rintro ⟨d,ho⟩
    refine ⟨fun _ => some ⟨{w:=1},1⟩,d,d,le_rfl,?_⟩
    apply (presence nl wf _ d r d hr le_rfl).mpr
    exact ⟨d,ho,by intro j _ _; rfl⟩

theorem zero_width_productive (nl : Netlist Node) (wf : WellFormed nl)
    (T r t d : ℕ) (hr : r < (outputPorts nl).size) (ht : t ≤ T)
    (ho : origin nl (outputNode nl ⟨r,hr⟩) = some d) :
    sample nl (fun _ => some ⟨{w:=0},0⟩) T r t = some ⟨{w:=0},0⟩ := by
  rw [total_value nl wf (fun _ => ⟨{w:=0},0⟩) T r t d hr ht ho]
  split_ifs <;> rfl

/-- The public finite-array adapter supplies absence past its input length.
There is no separate stall or drain mode in this primitive model. -/
def executeArray (nl : Netlist Node) (ins : Array (Array (Option TV))) (T : ℕ) :=
  execute nl (fromArray ins) T

theorem short_array_absent (nl : Netlist Node) (wf : WellFormed nl)
    (ins : Array (Array (Option TV))) (T r t : ℕ)
    (hr : r < (outputPorts nl).size) (ht : t ≤ T) (hx : fromArray ins t = none) :
    sample nl (fromArray ins) T r t = none := by
  apply (missing nl wf (fromArray ins) T r t hr ht).mpr
  cases ho : origin nl (outputNode nl ⟨r,hr⟩) with
  | none => exact Or.inl rfl
  | some d => exact Or.inr ⟨d,rfl,t,by omega,le_rfl,hx⟩

/-- The graph-size fuel is stable at every node and every clock. This bridge
allows the actual interpreter's recursive child calls to describe public state. -/
theorem state_fuel (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (n : Node) (t : ℕ) :
    nl.eval (fun _ => x) (nl.blocks.length+1) t n 1 = state nl x n t := by
  rw [eval_contract_fuel nl wf (fun _ => x) n t _ le_rfl,state_contract nl wf x n t]

theorem state_input (nl : Netlist Node) (x : ℕ → Option TV) (t : ℕ)
    (hp : nl.prim .input = some (.inport 1)) : state nl x .input t = x t := by
  exact nl.eval_inport (fun _ => x) hp (nl.blocks.length+1) t 1

/-- Initialization is exactly zero in the present upstream word's metadata.
An absent upstream word stays absent; a cycle does not invent startup values. -/
theorem state_initial (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (c r : String) (rt : Bool) (parent : Node)
    (hp : nl.prim (.reg c r) = some (.delay 1 rt))
    (hd : nl.driver (.reg c r) 1 = some (parent,1)) :
    state nl x (.reg c r) 0 = (state nl x parent 0).map zeroTV := by
  rw [state,show nl.blocks.length+2 = (nl.blocks.length+1)+1 by omega,
    nl.eval_delay (fun _ => x) hp hd,state_fuel nl wf x parent 0]
  cases state nl x parent 0 <;> rfl

/-- Exact current-presence-guarded state transition of each one-cycle child.
There is no enable, reset or backpressure input in this block interface. -/
theorem state_step (nl : Netlist Node) (wf : WellFormed nl)
    (x : ℕ → Option TV) (c r : String) (rt : Bool) (parent : Node) (t : ℕ)
    (hp : nl.prim (.reg c r) = some (.delay 1 rt))
    (hd : nl.driver (.reg c r) 1 = some (parent,1)) :
    state nl x (.reg c r) (t+1) =
      (state nl x parent (t+1)).bind (fun _ => state nl x parent t) := by
  rw [state,show nl.blocks.length+2 = (nl.blocks.length+1)+1 by omega,
    nl.eval_delay (fun _ => x) hp hd,state_fuel nl wf x parent (t+1)]
  simp [state_fuel nl wf x parent t]

theorem state_undriven (nl : Netlist Node) (x : ℕ → Option TV)
    (c r : String) (rt : Bool) (t : ℕ)
    (hp : nl.prim (.reg c r) = some (.delay 1 rt))
    (hd : nl.driver (.reg c r) 1 = none) : state nl x (.reg c r) t = none := by
  simp [state,Netlist.eval,hp,hd]

end Casper.Blocks.DelayTree.Resolved
