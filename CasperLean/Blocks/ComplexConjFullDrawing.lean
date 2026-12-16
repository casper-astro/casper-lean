import CasperLean.Blocks.ComplexConjFullConfig
import CasperLean.Blocks.ComplexConjFullArithmetic
import CasperLean.Blocks.BusNegateFullDrawing

/-! Source-shaped routing and child-operation interpreter. The two munge
permutations and bus split/join are composed into explicit input field indices;
the interpreter executes those indices and each actual scalar operation list.
It is a family-local represented circuit, not the legacy Netlist.run model.
-/
namespace CasperLean.ComplexConjFull

open Casper.BusNegateFull (Lane Mode Overflow ArithmeticError Word
  NamedOperation laneOperations runOperations laneOutputMetadata laneExec)

/-- Source munge_in: evens followed by odds, indexed in the grouped bus. -/
def inputOrder (n j : Nat) : Nat := if j < n then 2 * j else 2 * (j - n) + 1
/-- Source munge_out: the MATLAB column-major reshape of [0:n-1; n:2*n-1]. -/
def outputOrder (n j : Nat) : Nat := if j % 2 = 0 then j / 2 else n + j / 2

theorem real_routing (n i : Nat) (hi : i < n) :
    inputOrder n (outputOrder n (2 * i)) = 2 * i := by
  simp [inputOrder, outputOrder, hi]

theorem imag_routing (n i : Nat) (_hi : i < n) :
    inputOrder n (outputOrder n (2 * i + 1)) = 2 * i + 1 := by
  have hd : (2 * i + 1) / 2 = i := by omega
  have hm : (2 * i + 1) % 2 = 1 := by omega
  simp [inputOrder, outputOrder, hd, hm]

theorem routing_bijection (n j : Nat) (hj : j < 2 * n) :
    inputOrder n (outputOrder n j) = j := by
  unfold inputOrder outputOrder
  split_ifs <;> omega

theorem input_order_range (n j : Nat) (hj : j < 2 * n) : inputOrder n j < 2 * n := by
  unfold inputOrder
  split_ifs <;> omega

theorem output_order_range (n j : Nat) (hj : j < 2 * n) : outputOrder n j < 2 * n := by
  unfold outputOrder
  split_ifs <;> omega

theorem no_lane_alias (n i j : Nat) (hi : i < n) (hj : j < n) :
    inputOrder n (outputOrder n (2 * i)) = inputOrder n (outputOrder n (2 * j)) ↔ i = j := by
  rw [real_routing n i hi, real_routing n j hj]
  omega

structure PairPath where
  index : Nat
  realField : Nat
  imagField : Nat
  lane : Lane
  realLatency : Nat
  operations : List NamedOperation
  deriving DecidableEq, Repr

def compilePath (c : Circuit) (i : Nat) : PairPath :=
  { index := i
    realField := inputOrder c.count (outputOrder c.count (2 * i))
    imagField := inputOrder c.count (outputOrder c.count (2 * i + 1))
    lane := c.lane, realLatency := c.latency
    operations := laneOperations c.mode c.fracWidth c.latency i c.lane }

structure Drawing where
  inputPorts : List (String × Nat)
  outputPorts : List (String × Nat)
  nodes : List (String × String)
  edges : List (String × Nat × String × Nat)
  inputPermutation : List Nat
  outputPermutation : List Nat
  splitterWidths : List Nat
  child : Casper.BusNegateFull.Circuit
  paths : List PairPath
  width : Nat
  deriving DecidableEq, Repr

def compile (c : Circuit) : Drawing :=
  { inputPorts := [("z", 1)], outputPorts := [("z*", 1)]
    nodes := [("z", "built-in/Inport"),
      ("munge_in", "casper_library_flow_control/munge"),
      ("bus_expand", "casper_library_flow_control/bus_expand"),
      ("real_delay", "xbsIndex_r4/Delay"),
      ("imag_negate", "casper_library_bus/bus_negate"),
      ("bus_create", "casper_library_flow_control/bus_create"),
      ("munge_out", "casper_library_flow_control/munge"),
      ("z*", "built-in/Outport")]
    edges := [("z", 1, "munge_in", 1), ("munge_in", 1, "bus_expand", 1),
      ("bus_expand", 1, "real_delay", 1), ("bus_expand", 2, "imag_negate", 1),
      ("real_delay", 1, "bus_create", 1), ("imag_negate", 1, "bus_create", 2),
      ("bus_create", 1, "munge_out", 1), ("munge_out", 1, "z*", 1)]
    inputPermutation := (List.range (2 * c.count)).map (inputOrder c.count)
    outputPermutation := (List.range (2 * c.count)).map (outputOrder c.count)
    splitterWidths := [c.count * c.width, c.count * c.width]
    child := childCircuit c
    paths := (List.range c.count).map (compilePath c)
    width := c.width }

/-- The inherited input width is explicit: Slice uses its MSB, as upstream. -/
def pathExec (inputWidth : Nat) (p : PairPath) (bits : Nat) :
    Except ArithmeticError ComplexWord :=
  let re := Casper.sliceMSB inputWidth (p.realField * p.lane.width) p.lane.width bits
  let im := Casper.sliceMSB inputWidth (p.imagField * p.lane.width) p.lane.width bits
  (runOperations p.operations ⟨im, p.lane.width, .signedFixed p.lane.bp⟩).map
    (fun out => ⟨re, out.bits⟩)

/-- Collect every lane in order, or report the first failing imaginary lane.
These diagnostics are not additional output ports. -/
def collect : Nat → List (Except ArithmeticError ComplexWord) → Except Nat (List ComplexWord)
  | _, [] => .ok []
  | i, x :: xs => match x with
    | .error _ => .error i
    | .ok y => match collect (i + 1) xs with
      | .error j => .error j
      | .ok ys => .ok (y :: ys)

def fields (w : Nat) : List ComplexWord → List (Nat × Nat)
  | [] => []
  | z :: zs => (z.re, w) :: (z.im, w) :: fields w zs
def pack (w : Nat) (zs : List ComplexWord) : Nat := Casper.concat (fields w zs)

def evalDrawing (inputWidth : Nat) (d : Drawing) (bits : Nat) : Except Nat Nat :=
  (collect 0 (d.paths.map (fun p => pathExec inputWidth p bits))).map (pack d.width)

def eval (inputWidth : Nat) (c : Circuit) (bits : Nat) : Except Nat Nat :=
  evalDrawing inputWidth (compile c) bits

/-- Public field extraction: adjacent real then imaginary words from the MSB.
No routing permutation, generated path or primitive evaluator occurs here. -/
def inputPair (inputWidth : Nat) (c : Circuit) (bits i : Nat) : ComplexWord :=
  ⟨bits / 2 ^ (inputWidth - (2 * i + 1) * c.width) % 2 ^ c.width,
   bits / 2 ^ (inputWidth - (2 * i + 2) * c.width) % 2 ^ c.width⟩

def busSpec (inputWidth : Nat) (c : Circuit) (bits : Nat) : Except Nat Nat :=
  (collect 0 ((List.range c.count).map
    (fun i => pairSpec c.mode c.lane (inputPair inputWidth c bits i)))).map (pack c.width)

theorem path_correct (inputWidth : Nat) (c : Circuit) (hc : c.Valid)
    (bits i : Nat) (hi : i < c.count) :
    pathExec inputWidth (compilePath c i) bits =
      pairSpec c.mode c.lane (inputPair inputWidth c bits i) := by
  have hre := real_routing c.count i hi
  have him := imag_routing c.count i hi
  have he2 : inputWidth - (2 * i + 1) * c.width - c.width =
      inputWidth - (2 * i + 2) * c.width := by
    have : (2 * i + 2) * c.width = (2 * i + 1) * c.width + c.width := by ring
    omega
  have hreal : (2 * i + 1) * c.width = 2 * i * c.width + c.width := by ring
  have he1' : inputWidth - 2 * i * c.width - c.width =
      inputWidth - (2 * i + 1) * c.width := by omega
  unfold pathExec compilePath
  simp only [hre, him, Casper.BusNegateFull.laneOperations_exec]
  rw [← pair_correct c.mode c.lane (inputPair inputWidth c bits i) hc.2.1]
  simp only [pairExec, Circuit.lane, Casper.sliceMSB, inputPair, he1', he2]
  cases he : laneExec c.mode c.lane
      (bits / 2 ^ (inputWidth - (2 * i + 2) * c.width) % 2 ^ c.width) <;>
    simp only [Circuit.lane] at he <;>
    simp [Except.map, he]

/-- Every generated path executes the independently specified adjacent lane.
The proof resolves both source permutations and each child operation list. -/
theorem drawing_correct (inputWidth : Nat) (c : Circuit) (hc : c.Valid) (bits : Nat) :
    eval inputWidth c bits = busSpec inputWidth c bits := by
  unfold eval evalDrawing compile busSpec
  congr 2
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact path_correct inputWidth c hc bits i (List.mem_range.mp hi)

theorem compile_interface (c : Circuit) :
    (compile c).inputPorts = [("z", 1)] ∧
    (compile c).outputPorts = [("z*", 1)] ∧
    (compile c).nodes.length = 8 ∧ (compile c).edges.length = 8 ∧
    (compile c).paths.length = c.count := by simp [compile]

theorem compile_latency (c : Circuit) (i : Nat) :
    (compilePath c i).realLatency = c.latency ∧
    ((compilePath c i).operations.filterMap (fun op =>
      match op.operation with | .negate _ _ L => some L | _ => none)) = [c.latency] := by
  exact ⟨rfl, Casper.BusNegateFull.laneOperations_latency _ _ _ _ _⟩

theorem fields_width (w : Nat) (zs : List ComplexWord) :
    ((fields w zs).map Prod.snd).sum = 2 * zs.length * w := by
  induction zs with
  | nil => simp [fields]
  | cons z zs ih =>
    simp only [fields, List.map_cons, List.sum_cons, ih, List.length_cons]
    ring

theorem fields_fits (w : Nat) (zs : List ComplexWord)
    (h : ∀ z ∈ zs, z.re < 2 ^ w ∧ z.im < 2 ^ w) : Casper.Fits (fields w zs) := by
  induction zs with
  | nil => simp [fields, Casper.Fits]
  | cons z zs ih =>
    have hz := h z (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    intro p hp
    simp only [fields, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hz.1
    · exact hz.2
    · exact hr p hp

theorem pack_width (w : Nat) (zs : List ComplexWord)
    (h : ∀ z ∈ zs, z.re < 2 ^ w ∧ z.im < 2 ^ w) :
    pack w zs < 2 ^ (2 * zs.length * w) := by
  simpa [pack, fields_width] using Casper.concat_lt (fields w zs) (fields_fits w zs h)

/-- Packing and independently slicing all output fields recovers all real/imag
components, so equal values cannot mask duplication or lane reordering. -/
theorem packed_fields (w : Nat) (zs : List ComplexWord)
    (h : ∀ z ∈ zs, z.re < 2 ^ w ∧ z.im < 2 ^ w) :
    Casper.busFields ((fields w zs).map Prod.snd) (pack w zs) = fields w zs := by
  exact Casper.busFields_concat _ (fields_fits w zs h)

theorem collect_length (xs : List (Except ArithmeticError ComplexWord))
    (i : Nat) (zs : List ComplexWord) (h : collect i xs = .ok zs) : zs.length = xs.length := by
  induction xs generalizing i zs with
  | nil => simp [collect] at h; subst zs; rfl
  | cons x xs ih =>
    cases x with
    | error e => simp [collect] at h
    | ok z =>
      cases ht : collect (i + 1) xs with
      | error e => simp [collect, ht] at h
      | ok ys =>
        simp only [collect, ht, Except.ok.injEq] at h
        subst zs
        simp [ih (i + 1) ys ht]

theorem collect_member (xs : List (Except ArithmeticError ComplexWord))
    (i : Nat) (zs : List ComplexWord) (h : collect i xs = .ok zs)
    (z : ComplexWord) (hz : z ∈ zs) : (.ok z : Except ArithmeticError ComplexWord) ∈ xs := by
  induction xs generalizing i zs with
  | nil => simp [collect] at h; subst zs; simp at hz
  | cons x xs ih =>
    cases x with
    | error e => simp [collect] at h
    | ok y =>
      cases ht : collect (i + 1) xs with
      | error e => simp [collect, ht] at h
      | ok ys =>
        simp only [collect, ht, Except.ok.injEq] at h
        subst zs
        rcases List.mem_cons.mp hz with rfl | hz
        · simp
        · exact List.mem_cons_of_mem _ (ih _ _ ht hz)

theorem output_width (inputWidth : Nat) (c : Circuit) (hc : c.Valid)
    (bits out : Nat) (h : eval inputWidth c bits = .ok out) : out < 2 ^ c.totalWidth := by
  rw [drawing_correct inputWidth c hc bits] at h
  unfold busSpec at h
  cases hs : collect 0 ((List.range c.count).map
      (fun i => pairSpec c.mode c.lane (inputPair inputWidth c bits i))) with
  | error e => simp [hs, Except.map] at h
  | ok zs =>
    simp only [hs, Except.map, Except.ok.injEq] at h
    subst out
    have hl := collect_length _ 0 zs hs
    simp only [List.length_map, List.length_range] at hl
    have hf : ∀ z ∈ zs, z.re < 2 ^ c.width ∧ z.im < 2 ^ c.width := by
      intro z hz
      have hm := collect_member _ 0 zs hs z hz
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
      rw [← pair_correct c.mode c.lane _ hc.2.1] at hi
      exact pair_width c.mode c.lane _ z hi
    simpa [Circuit.totalWidth, hl] using pack_width c.width zs hf

def witnessCircuit (o : Overflow) (L : Nat := 0) : Circuit :=
  ⟨2, 4, 3, .fixed, o, L, 8, 24⟩

theorem routing_witness :
    eval 16 (witnessCircuit .wrap) 0x1234 = .ok 0x1e3c := by decide
theorem wide_input_witness :
    eval 20 (witnessCircuit .wrap) 0x1234f = .ok 0x1e3c := by decide
theorem overflow_witnesses :
    eval 16 (witnessCircuit .wrap) 0x1834 = .ok 0x183c ∧
    eval 16 (witnessCircuit .saturate) 0x1834 = .ok 0x173c ∧
    eval 16 (witnessCircuit .flagError) 0x1834 = .error 0 := by decide

/-! ## Inherited-width crop correspondence -/

private theorem crop_field (W total ending width bits : Nat)
    (ht : total ≤ W) (hk : ending ≤ total) :
    bits / 2 ^ (W - ending) % 2 ^ width =
      (bits / 2 ^ (W - total)) / 2 ^ (total - ending) % 2 ^ width := by
  have he : W - ending = (W - total) + (total - ending) := by omega
  rw [he, pow_add, ← Nat.div_div_eq_div_mul]

/-- An inherited wider word contributes precisely its top configured bus.
The extra low bits are discarded before interpreting the adjacent complex lanes. -/
theorem inputPair_crop (inputWidth : Nat) (c : Circuit) (bits i : Nat)
    (hw : c.totalWidth ≤ inputWidth) (hi : i < c.count) :
    inputPair inputWidth c bits i =
      inputPair c.totalWidth c (bits / 2 ^ (inputWidth - c.totalWidth)) i := by
  have hr : (2 * i + 1) * c.width ≤ c.totalWidth := by
    exact Nat.mul_le_mul_right c.width (by omega : 2 * i + 1 ≤ 2 * c.count)
  have him : (2 * i + 2) * c.width ≤ c.totalWidth := by
    exact Nat.mul_le_mul_right c.width (by omega : 2 * i + 2 ≤ 2 * c.count)
  unfold inputPair
  congr 1
  · exact crop_field inputWidth c.totalWidth ((2 * i + 1) * c.width) c.width bits hw hr
  · exact crop_field inputWidth c.totalWidth ((2 * i + 2) * c.width) c.width bits hw him

/-- Complete mathematical bus semantics for an inherited width is exactly the
configured-width semantics of its top bits, for every arithmetic policy and lane. -/
theorem busSpec_crop (inputWidth : Nat) (c : Circuit) (bits : Nat)
    (hw : c.totalWidth ≤ inputWidth) :
    busSpec inputWidth c bits =
      busSpec c.totalWidth c (bits / 2 ^ (inputWidth - c.totalWidth)) := by
  have hp : (List.range c.count).map
        (fun i => pairSpec c.mode c.lane (inputPair inputWidth c bits i)) =
      (List.range c.count).map
        (fun i => pairSpec c.mode c.lane
          (inputPair c.totalWidth c (bits / 2 ^ (inputWidth - c.totalWidth)) i)) := by
    apply List.map_congr_left
    intro i hi
    rw [inputPair_crop inputWidth c bits i hw (List.mem_range.mp hi)]
  simp only [busSpec, hp]

/-- The executable represented drawing has the same inherited-width crop
behavior; it is proved through both independent arithmetic refinements. -/
theorem eval_crop (inputWidth : Nat) (c : Circuit) (hc : c.Valid) (bits : Nat)
    (hw : c.totalWidth ≤ inputWidth) :
    eval inputWidth c bits =
      eval c.totalWidth c (bits / 2 ^ (inputWidth - c.totalWidth)) := by
  rw [drawing_correct inputWidth c hc, drawing_correct c.totalWidth c hc]
  exact busSpec_crop inputWidth c bits hw

/-! ## Bus-level composition with resealed Level-0 `BusNegateFull` -/

/-- Packed `c.count * c.width`-bit imaginary bus emitted by `bus_expand/2` into
`imag_negate` (`casper_library_bus/bus_negate`). -/
def imagBus (inputWidth : Nat) (c : Circuit) (bits : Nat) : Nat :=
  Casper.concat ((List.range c.count).map fun i => ((inputPair inputWidth c bits i).im, c.width))

/-- Packed imaginary output bus extracted from `complex_conj`'s compiled paths. -/
def imagOutputBus (inputWidth : Nat) (c : Circuit) (bits : Nat) : Except Nat Nat :=
  (collect 0 ((compile c).paths.map (fun p => pathExec inputWidth p bits))).map
    (fun zs => Casper.concat (zs.map fun z => (z.im, c.width)))

private theorem fieldsSpec_add_mul (mode : Mode) (lanes : List Lane) (idx q y : Nat) :
    Casper.BusNegateFull.fieldsSpec mode (q * 2 ^ (lanes.map (·.width)).sum + y) idx lanes =
      Casper.BusNegateFull.fieldsSpec mode y idx lanes := by
  induction lanes generalizing idx q with
  | nil => rfl
  | cons l rest ih =>
    simp only [Casper.BusNegateFull.fieldsSpec, List.map_cons, List.sum_cons]
    have hsplit : q * 2 ^ (l.width + (rest.map (·.width)).sum) + y =
        (q * 2 ^ l.width) * 2 ^ (rest.map (·.width)).sum + y := by
      rw [pow_add]; ring
    have hp : 0 < 2 ^ (rest.map (·.width)).sum := by positivity
    have hmod : (q * 2 ^ (l.width + (rest.map (·.width)).sum) + y) /
        2 ^ (rest.map (·.width)).sum % 2 ^ l.width =
        y / 2 ^ (rest.map (·.width)).sum % 2 ^ l.width := by
      rw [hsplit, Nat.mul_comm (q * 2 ^ l.width) _, Nat.mul_add_div hp,
        Nat.mul_comm q _, Nat.mul_add_mod]
    rw [hmod]
    cases Casper.BusNegateFull.laneSpec mode l (y / 2 ^ (rest.map (·.width)).sum % 2 ^ l.width) with
    | error _ => rfl
    | ok _ =>
      rw [hsplit, ih (idx + 1) (q * 2 ^ l.width)]

private theorem collect_pairSpec_im (mode : Mode) (l : Lane) (idx : Nat) (zs : List ComplexWord) :
    (collect idx (zs.map fun z => pairSpec mode l z)).map (fun ys => ys.map fun y => (y.im, l.width)) =
    (collect idx (zs.map fun z => pairSpec mode l ⟨0, z.im⟩)).map
      (fun ys => ys.map fun y => (y.im, l.width)) := by
  induction zs generalizing idx with
  | nil => rfl
  | cons z rest ih =>
    simp only [List.map_cons, collect]
    rw [show pairSpec mode l z = (Casper.BusNegateFull.laneSpec mode l z.im).map
          (fun y => ⟨z.re % 2 ^ l.width, y⟩) from rfl,
        show pairSpec mode l ⟨0, z.im⟩ = (Casper.BusNegateFull.laneSpec mode l z.im).map
          (fun y => ⟨0 % 2 ^ l.width, y⟩) from rfl]
    cases h : Casper.BusNegateFull.laneSpec mode l z.im with
    | error _ => rfl
    | ok v =>
      simp only [Except.map]
      have hih := ih (idx + 1)
      cases hc1 : collect (idx + 1) (rest.map fun z => pairSpec mode l z) <;>
      cases hc2 : collect (idx + 1) (rest.map fun z => pairSpec mode l ⟨0, z.im⟩) <;>
        simp [hc1, hc2, Except.map] at hih ⊢ <;>
        exact hih

private theorem fieldsSpec_concat_uniform (mode : Mode) (l : Lane)
    (idx : Nat) (xs : List Nat) (hxs : ∀ x ∈ xs, x < 2 ^ l.width) :
    Casper.BusNegateFull.fieldsSpec mode (Casper.concat (xs.map fun x => (x, l.width)))
      idx (List.replicate xs.length l) =
    (collect idx (xs.map fun x => pairSpec mode l ⟨0, x⟩)).map
      (fun zs => zs.map fun z => (z.im, l.width)) := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x rest ih =>
    have hx : x < 2 ^ l.width := hxs x (by simp)
    have hrest : ∀ y ∈ rest, y < 2 ^ l.width := fun y hy => hxs y (by simp [hy])
    have hfits : Casper.Fits (rest.map fun y => (y, l.width)) := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      exact hrest y hy
    have hsum : ((rest.map fun y => (y, l.width)).map Prod.snd).sum =
        ((List.replicate rest.length l).map (·.width)).sum := by
      simp [List.map_map, Function.comp_def]
    have hlt : Casper.concat (rest.map fun y => (y, l.width)) <
        2 ^ ((List.replicate rest.length l).map (·.width)).sum := by
      rw [← hsum]
      exact Casper.concat_lt (rest.map fun y => (y, l.width)) hfits
    have hpowPos : 0 < 2 ^ ((List.replicate rest.length l).map (·.width)).sum := by positivity
    have hconcat : Casper.concat ((x :: rest).map fun y => (y, l.width)) =
        x * 2 ^ ((List.replicate rest.length l).map (·.width)).sum +
          Casper.concat (rest.map fun y => (y, l.width)) := by
      rw [← hsum]
      rfl
    have hmod : (x * 2 ^ ((List.replicate rest.length l).map (·.width)).sum +
          Casper.concat (rest.map fun y => (y, l.width))) /
        2 ^ ((List.replicate rest.length l).map (·.width)).sum % 2 ^ l.width = x := by
      rw [Nat.mul_comm x _, Nat.mul_add_div hpowPos, Nat.div_eq_of_lt hlt, Nat.add_zero,
        Nat.mod_eq_of_lt hx]
    rw [hconcat]
    simp only [List.length_cons, List.replicate_succ, Casper.BusNegateFull.fieldsSpec,
      hmod, List.map_cons, collect]
    rw [show pairSpec mode l ⟨0, x⟩ =
        (Casper.BusNegateFull.laneSpec mode l x).map (fun y => ⟨0 % 2 ^ l.width, y⟩) from rfl]
    cases hl : Casper.BusNegateFull.laneSpec mode l x with
    | error _ => rfl
    | ok v =>
      simp only [Except.map]
      rw [fieldsSpec_add_mul, ih (idx + 1) hrest]
      cases hc : collect (idx + 1) (rest.map fun x => pairSpec mode l ⟨0, x⟩) with
      | error _ => rfl
      | ok _ => rfl

/-- True Level-1 → Level-0 bus-level composition: the packed imaginary output bus of
`complex_conj`'s drawing equals the resealed Level-0 `BusNegateFull.busSpec` on the
sliced imaginary bus `imagBus` (including exact Flag-as-error lane index diagnostics). -/
theorem imag_bus_eq_child_busSpec (inputWidth : Nat) (c : Circuit) (hc : c.Valid) (bits : Nat) :
    imagOutputBus inputWidth c bits =
      Casper.BusNegateFull.busSpec (childCircuit c) (imagBus inputWidth c bits) := by
  have hpaths : (compile c).paths.map (fun p => pathExec inputWidth p bits) =
      (List.range c.count).map (fun i => pairSpec c.mode c.lane (inputPair inputWidth c bits i)) := by
    unfold compile
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact path_correct inputWidth c hc bits i (List.mem_range.mp hi)
  let zs := (List.range c.count).map (inputPair inputWidth c bits)
  have hxs : ∀ x ∈ zs.map ComplexWord.im, x < 2 ^ c.lane.width := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact Nat.mod_lt _ (by positivity)
  have hlen : (zs.map ComplexWord.im).length = c.count := by simp [zs]
  have hconcat_eq : Casper.concat ((zs.map ComplexWord.im).map fun x => (x, c.lane.width)) =
      imagBus inputWidth c bits := by
    simp [imagBus, zs, List.map_map, Function.comp_def, Circuit.lane]
  have hf := fieldsSpec_concat_uniform c.mode c.lane 0 (zs.map ComplexWord.im) hxs
  rw [hlen, hconcat_eq] at hf
  have hmap1 : (List.range c.count).map (fun i => pairSpec c.mode c.lane (inputPair inputWidth c bits i)) =
      zs.map (fun z => pairSpec c.mode c.lane z) := by
    simp [zs, List.map_map, Function.comp_def]
  have hmap2 : (zs.map ComplexWord.im).map (fun x => pairSpec c.mode c.lane ⟨0, x⟩) =
      zs.map (fun z => pairSpec c.mode c.lane ⟨0, z.im⟩) := by
    simp [List.map_map, Function.comp_def]
  unfold imagOutputBus Casper.BusNegateFull.busSpec
  rw [hpaths, hmap1]
  simp only [childCircuit]
  rw [hf, hmap2, ← collect_pairSpec_im c.mode c.lane 0 zs]
  cases collect 0 (zs.map fun z => pairSpec c.mode c.lane z) <;> simp [Except.map, Circuit.lane]

/-- True Level-1 → Level-0 executable drawing composition: `imagOutputBus` equals
`Casper.BusNegateFull.busExec (childCircuit c) (imagBus inputWidth c bits)`. -/
theorem imag_bus_eq_child_busExec (inputWidth : Nat) (c : Circuit) (hc : c.Valid) (bits : Nat) :
    imagOutputBus inputWidth c bits =
      Casper.BusNegateFull.busExec (childCircuit c) (imagBus inputWidth c bits) := by
  rw [Casper.BusNegateFull.bus_correct (childCircuit c) (child_valid c hc)]
  exact imag_bus_eq_child_busSpec inputWidth c hc bits

end CasperLean.ComplexConjFull
