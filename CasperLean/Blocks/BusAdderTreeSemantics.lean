import CasperLean.Blocks.BusAdderTreeSource
import CasperLean.Blocks.AdderTreeFixed
import CasperLean.Blocks.AdderTreeFloat

/-!
Composed interpreter for the resolved bus_adder_tree drawing. Each fixed child
executes the accepted optional-data pair tree (proved equal to Netlist.run);
each floating child executes the accepted source-expression interpreter. This
module does not identify that composition with an unbuilt flattened netlist.
The independent public specifications are a sum for fixed lanes, a rounded
frame tree for floating lanes, and right-associated positional bus packing.
-/
namespace Casper.BusAdderTree

open Casper.HW Casper.Fixed Casper.Blocks Casper.Blocks.AdderTreeFamily

def laneTy (l : Lane) : Ty :=
  { w := l.width.toNat, bp := l.bp,
    arith := if l.dtype = 1 then .signed else .unsigned,
    bool := l.dtype == 2 }

def componentTy (r : Resolved) (j : Fin r.lanes.length) : Ty := laneTy (r.lanes.get j)

def inputWidth (r : Resolved) : Nat := (r.lanes.map (fun l => l.width.toNat)).sum

def fieldOffset (r : Resolved) (j : Fin r.lanes.length) : Nat :=
  ((r.lanes.drop (j.val + 1)).map (fun l => l.width.toNat)).sum

/-- MSB-first Slice interpretation; the unset vendor Slice-mode bridge is external. -/
def fieldBits (r : Resolved) (j : Fin r.lanes.length) (word : Nat) : Nat :=
  word / 2 ^ fieldOffset r j % 2 ^ (componentTy r j).w

def expanded (r : Resolved) (j : Fin r.lanes.length) (word : Nat) : TV :=
  ⟨componentTy r j, fieldBits r j word⟩

theorem fieldBits_fit (r : Resolved) (j : Fin r.lanes.length) (word : Nat) :
    fieldBits r j word < 2 ^ (componentTy r j).w :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem expanded_fitted (r : Resolved) (j : Fin r.lanes.length)
    (hw : 0 < (r.lanes.get j).width) (word : Nat) : FixedFitted (expanded r j word) := by
  constructor
  · intro hs
    have hd : r.lanes[j.val].dtype = 1 := by
      simpa [expanded, componentTy, laneTy] using hs
    constructor
    · simp [expanded, componentTy, laneTy, hd]
    · simp only [expanded, componentTy, laneTy]
      omega
  · exact fieldBits_fit r j word

def totalLatency (r : Resolved) : Nat := ceilLog2 r.nBusses * r.latency

theorem sourceStages_eq_ceilLog2 (n : Nat) : sourceStages n = ceilLog2 n := by
  match n with
  | 0 => simp [sourceStages, ceilLog2]
  | 1 => simp [sourceStages, ceilLog2]
  | n + 2 =>
      rw [sourceStages, sourceStages_eq_ceilLog2,
        ceilLog2_half (n + 2) (by omega)]
      congr 2
      omega
termination_by n

theorem child_latency_exact (r : Resolved) :
    treeDepth r.nBusses * r.latency = totalLatency r := by
  simp [treeDepth, sourceStages_eq_ceilLog2, totalLatency]

theorem misc_request_latency_exact (r : Resolved) :
    (miscDelayRequest r).latency = totalLatency r := by
  simp [miscDelayRequest, sourceStages_eq_ceilLog2, totalLatency, Nat.mul_comm]

/-- There is one packed bus per public data input; Option is modeled absence,
not a public valid signal or a physical unknown-voltage claim. -/
abbrev PackedHistory := Nat → Nat → Option Nat

def fullHistory (x : Nat → Nat → Nat) : PackedHistory := fun i t => some (x i t)

def componentInput (r : Resolved) (j : Fin r.lanes.length)
    (ins : PackedHistory) (i t : Nat) : Option TV :=
  (ins i t).map (expanded r j)

def fixedExec (r : Resolved) (j : Fin r.lanes.length)
    (ins : PackedHistory) (t : Nat) : Option TV :=
  evalOptFixedTree r.latency
    (List.ofFn fun i : Fin r.nBusses => componentInput r j ins i.val) t

def floatInput (r : Resolved) (j : Fin r.lanes.length)
    (ins : PackedHistory) (i t : Nat) : Option WireVal :=
  (ins i t).map fun word =>
    ⟨.fixed (componentTy r j).w ((r.lanes.get j).dtype == 1) (r.lanes.get j).bp,
      fieldBits r j word⟩

def floatOutput (v : WireVal) : TV := ⟨{ w := v.ty.width }, v.bits⟩

def floatExec (r : Resolved) (j : Fin r.lanes.length)
    (ins : PackedHistory) (t : Nat) : Option TV :=
  (evalFloatForConfig (childConfig r) (fun _ => true) (floatInput r j ins) t).map floatOutput

def componentExec (r : Resolved) (j : Fin r.lanes.length)
    (ins : PackedHistory) (t : Nat) : Option TV :=
  if r.floating then floatExec r j ins t else fixedExec r j ins t

/-- Sequential concatenation of bus_create inputs in their source port order. -/
def packAccumulator : Nat → List TV → Nat
  | acc, [] => acc
  | acc, v :: rest => packAccumulator (acc * 2 ^ v.ty.w + v.bits) rest

def packedWidth : List TV → Nat
  | [] => 0
  | v :: rest => v.ty.w + packedWidth rest

/-- Independent positional notation, read from most significant field to least. -/
def packedInteger : List TV → Nat
  | [] => 0
  | v :: rest => v.bits * 2 ^ packedWidth rest + packedInteger rest

def packExec (xs : List TV) : TV := ⟨{ w := packedWidth xs }, packAccumulator 0 xs⟩

def packSpec (xs : List TV) : TV := ⟨{ w := packedWidth xs }, packedInteger xs⟩

theorem packAccumulator_spec (acc : Nat) (xs : List TV) :
    packAccumulator acc xs = acc * 2 ^ packedWidth xs + packedInteger xs := by
  induction xs generalizing acc with
  | nil => simp [packAccumulator, packedWidth, packedInteger]
  | cons v rest ih =>
      simp only [packAccumulator, packedWidth, packedInteger, ih, Nat.pow_add]
      ring

theorem packExec_eq_spec (xs : List TV) : packExec xs = packSpec xs := by
  simp [packExec, packSpec, packAccumulator_spec]

theorem packedInteger_fit (xs : List TV) (h : ∀ v ∈ xs, v.bits < 2 ^ v.ty.w) :
    packedInteger xs < 2 ^ packedWidth xs := by
  induction xs with
  | nil => simp [packedInteger, packedWidth]
  | cons v rest ih =>
      have hv := h v (by simp)
      have ht := ih (fun u hu => h u (by simp [hu]))
      have hmul : (v.bits + 1) * 2 ^ packedWidth rest ≤
          2 ^ v.ty.w * 2 ^ packedWidth rest :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [packedInteger, packedWidth, Nat.pow_add]
      nlinarith

def typesWidth : List Ty → Nat
  | [] => 0
  | ty :: rest => ty.w + typesWidth rest

def unpackExec : List Ty → Nat → List TV
  | [], _ => []
  | ty :: rest, word =>
      ⟨ty, word / 2 ^ typesWidth rest % 2 ^ ty.w⟩ ::
        unpackExec rest (word % 2 ^ typesWidth rest)

theorem typesWidth_map (xs : List TV) : typesWidth (xs.map TV.ty) = packedWidth xs := by
  induction xs <;> simp [typesWidth, packedWidth, *]

/-- Packing preserves every fitted field, its type, and its order. -/
theorem unpack_pack_roundtrip (xs : List TV) (h : ∀ v ∈ xs, v.bits < 2 ^ v.ty.w) :
    unpackExec (xs.map TV.ty) (packExec xs).bits = xs := by
  rw [packExec_eq_spec]
  change unpackExec (xs.map TV.ty) (packedInteger xs) = xs
  induction xs with
  | nil => rfl
  | cons v rest ih =>
      have hv := h v (by simp)
      have ht := packedInteger_fit rest (fun u hu => h u (by simp [hu]))
      have hq : (v.bits * 2 ^ packedWidth rest + packedInteger rest) /
          2 ^ packedWidth rest = v.bits := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt ht, Nat.zero_add]
      have hm : (v.bits * 2 ^ packedWidth rest + packedInteger rest) %
          2 ^ packedWidth rest = packedInteger rest := by
        simp [Nat.add_mod, Nat.mod_eq_of_lt ht]
      simp only [List.map_cons, unpackExec, typesWidth_map, packedInteger, hq, hm,
        Nat.mod_eq_of_lt hv]
      exact congrArg (List.cons v) (ih (fun u hu => h u (by simp [hu])))

def collect : List (Option TV) → Option (List TV)
  | [] => some []
  | x :: rest => do
      let v ← x
      let vs ← collect rest
      pure (v :: vs)

theorem collect_map_some (xs : List TV) : collect (xs.map some) = some xs := by
  induction xs <;> simp [collect, *]

theorem collect_ofFn_some {n : Nat} (f : Fin n → TV) :
    collect (List.ofFn fun i => some (f i)) = some (List.ofFn f) := by
  simpa only [List.map_ofFn, Function.comp_def] using collect_map_some (List.ofFn f)

theorem collect_present (xs : List (Option TV)) :
    (collect xs).isSome ↔ ∀ x ∈ xs, x.isSome := by
  induction xs with
  | nil => simp [collect]
  | cons x rest ih =>
      cases x <;> cases hr : collect rest <;> simp_all [collect]

def dataExec (r : Resolved) (ins : PackedHistory) (t : Nat) : Option TV :=
  (collect (List.ofFn fun j => componentExec r j ins t)).map packExec

structure Output where
  data : Option TV
  misc : Option TV
  deriving DecidableEq, Repr

def run (r : Resolved) (ins : PackedHistory) (miscIn : Nat → Option TV) (t : Nat) : Output :=
  { data := dataExec r ins t,
    misc := if r.misc then optDelayStep (totalLatency r) miscIn t else none }

def miscSpec (r : Resolved) (miscIn : Nat → TV) (t : Nat) : Option TV :=
  if r.misc then
    some (if totalLatency r ≤ t then miscIn (t - totalLatency r)
      else { miscIn t with bits := 0 })
  else none

theorem misc_contract (r : Resolved) (ins : PackedHistory) (miscIn : Nat → TV) (t : Nat) :
    (run r ins (fun s => some (miscIn s)) t).misc = miscSpec r miscIn t := by
  by_cases hm : r.misc = true <;> by_cases ht : totalLatency r ≤ t <;>
    simp [run, miscSpec, optDelayStep, hm, ht]

theorem misc_optional_presence (r : Resolved) (hm : r.misc = true)
    (ins : PackedHistory) (miscIn : Nat → Option TV) (t : Nat) :
    (run r ins miscIn t).misc.isSome ↔
      (miscIn t).isSome ∧ (totalLatency r ≤ t → (miscIn (t - totalLatency r)).isSome) := by
  simpa [run, hm] using optDelayStep_isSome (totalLatency r) miscIn t

/-- No implementation tree is called by this arithmetic specification. -/
def fixedSpecComponent (r : Resolved) (j : Fin r.lanes.length)
    (x : Nat → Nat → Nat) (t : Nat) : TV :=
  generalFixedWord r.nBusses r.latency (fun _ => componentTy r j)
    (fun i s => fieldBits r j (x i.val s)) t

def fixedSpecOutput (r : Resolved) (x : Nat → Nat → Nat) (t : Nat) : TV :=
  packSpec (List.ofFn fun j => fixedSpecComponent r j x t)

theorem fixed_component_contract (r : Resolved) (j : Fin r.lanes.length)
    (hn : 0 < r.nBusses) (hw : 0 < (r.lanes.get j).width)
    (x : Nat → Nat → Nat) (t : Nat) :
    fixedExec r j (fullHistory x) t = some (fixedSpecComponent r j x t) := by
  obtain ⟨v, hv, hty, hfit, hval⟩ := evalOptFixedTree_general r.nBusses r.latency
    (fun _ => componentTy r j) (fun i s => fieldBits r j (x i.val s)) t hn
    (fun i s _ => expanded_fitted r j hw (x i.val s))
    (fun i => componentInput r j (fullHistory x) i.val)
    (fun _ _ _ => rfl) t le_rfl
  rw [fixedExec, hv, hfit.eq_toBits_val, hval, hty]
  rfl

theorem fixed_component_numerical (r : Resolved) (j : Fin r.lanes.length)
    (hn : 0 < r.nBusses) (hw : 0 < (r.lanes.get j).width)
    (x : Nat → Nat → Nat) (t : Nat) :
    FixedFitted (fixedSpecComponent r j x t) ∧
    (fixedSpecComponent r j x t).val =
      if totalLatency r ≤ t then
        ∑ i : Fin r.nBusses, (expanded r j (x i.val (t - totalLatency r))).val
      else 0 := by
  have h := general_fixed_decoded_sum r.nBusses r.latency
    (fun _ => componentTy r j) (fun i s => fieldBits r j (x i.val s)) t hn
    (fun i s _ => expanded_fitted r j hw (x i.val s)) t le_rfl
  constructor
  · exact h.1
  · change (generalFixedWord r.nBusses r.latency (fun _ => componentTy r j)
      (fun i s => fieldBits r j (x i.val s)) t).val = _
    rw [h.2]
    simp [generalFrameSum, totalLatency,
      maxBp_uniform (fun _ : Fin r.nBusses => componentTy r j) (componentTy r j).bp hn
        (fun _ => rfl), expanded]
    rfl

theorem fixed_data_contract (r : Resolved) (hf : r.floating = false)
    (hn : 0 < r.nBusses) (hw : ∀ j : Fin r.lanes.length, 0 < (r.lanes.get j).width)
    (x : Nat → Nat → Nat) (t : Nat) :
    dataExec r (fullHistory x) t = some (fixedSpecOutput r x t) := by
  have he : (fun j : Fin r.lanes.length => componentExec r j (fullHistory x) t) =
      (fun j => some (fixedSpecComponent r j x t)) := by
    funext j
    simpa [componentExec, hf] using fixed_component_contract r j hn (hw j) x t
  simp [dataExec, he, collect_ofFn_some, packExec_eq_spec, fixedSpecOutput]

theorem fixed_complete_contract (r : Resolved) (hf : r.floating = false)
    (hn : 0 < r.nBusses) (hw : ∀ j : Fin r.lanes.length, 0 < (r.lanes.get j).width)
    (x : Nat → Nat → Nat) (miscIn : Nat → TV) (t : Nat) :
    run r (fullHistory x) (fun s => some (miscIn s)) t =
      ⟨some (fixedSpecOutput r x t), miscSpec r miscIn t⟩ := by
  apply congrArg₂ Output.mk
  · exact fixed_data_contract r hf hn hw x t
  · exact misc_contract r (fullHistory x) miscIn t

theorem fixed_component_optional_presence (r : Resolved) (j : Fin r.lanes.length)
    (hn : 0 < r.nBusses) (ins : PackedHistory) (t : Nat) :
    (fixedExec r j ins t).isSome ↔
      ∀ i : Fin r.nBusses, ∀ k ≤ ceilLog2 r.nBusses, k * r.latency ≤ t →
        (ins i.val (t - k * r.latency)).isSome := by
  rw [fixedExec, evalOptFixedTree_isSome _ _ (by simpa using hn)]
  simp only [List.length_ofFn]
  constructor
  · intro h i k hk ht
    simpa [componentInput] using h _ (List.mem_ofFn.mpr ⟨i, rfl⟩) k hk ht
  · intro h f hf k hk ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    simpa [componentInput] using h i k hk ht

theorem fixed_pack_decodes (r : Resolved) (hn : 0 < r.nBusses)
    (hw : ∀ j : Fin r.lanes.length, 0 < (r.lanes.get j).width)
    (x : Nat → Nat → Nat) (t : Nat) :
    unpackExec ((List.ofFn fun j => fixedSpecComponent r j x t).map TV.ty)
      (fixedSpecOutput r x t).bits = List.ofFn fun j => fixedSpecComponent r j x t := by
  rw [fixedSpecOutput, ← packExec_eq_spec]
  apply unpack_pack_roundtrip
  intro v hv
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
  exact (fixed_component_numerical r j hn (hw j) x t).1.bits_lt

/-- The fixed interpreter used by the parent is the actual generated child
Netlist.run on its supplied finite prefix, including arbitrary absent data. -/
theorem fixed_child_run_bridge (N L : Nat) (first : Bool) (impl : String)
    (hn : 0 < N) (nl : Netlist AddV)
    (hg : adderTree (adderTreeParams N L first impl) = .ok nl)
    (ins : Array ATRStream) (T t : Nat) (ht : t ≤ T) :
    ((nl.run ins T)[1]?.bind (·[t]?)).getD none =
      evalOptFixedTree L ((List.range N).map fun i =>
        fun u => (ins[i + 1]?.bind (·[u]?)).getD none) t :=
  (adderTree_run_optional_exact N L first impl hn nl hg ins T t ht).1

def floatFormat (r : Resolved) (j : Fin r.lanes.length) : FloatFormat :=
  effectiveFormat (childConfig r) (componentTy r j).w

theorem float_fold_present (f : FloatFormat) (xs : List Nat) (hn : 0 < xs.length) :
    ∃ word, floatTreeFold f xs = some word := by
  match xs with
  | [] => simp at hn
  | [a] => exact ⟨a, floatTreeFold_singleton f a⟩
  | a :: b :: rest =>
      rw [floatTreeFold_cons_cons]
      apply float_fold_present
      rw [floatTreeStage_length]
      simp only [List.length_cons]
      omega
termination_by xs.length
decreasing_by
  rw [floatTreeStage_length]
  simp only [List.length_cons]
  omega

def floatSpecComponent (r : Resolved) (j : Fin r.lanes.length)
    (x : Nat → Nat → Nat) (t : Nat) : TV :=
  ⟨{ w := (componentTy r j).w },
    if t < totalLatency r then 0
    else (floatTreeFold (floatFormat r j)
      (inputFrame (fun i s => fieldBits r j (x i s)) r.nBusses
        (t - totalLatency r))).getD 0⟩

def floatSpecOutput (r : Resolved) (x : Nat → Nat → Nat) (t : Nat) : TV :=
  packSpec (List.ofFn fun j => floatSpecComponent r j x t)

theorem floating_component_contract (r : Resolved) (j : Fin r.lanes.length)
    (hf : r.floating = true) (hr : r.Valid)
    (hv : (floatFormat r j).Valid) (x : Nat → Nat → Nat) (t : Nat) :
    floatExec r j (fullHistory x) t = some (floatSpecComponent r j x t) := by
  have hw : Casper.Blocks.AdderTreeFamily.packedWidth (childConfig r) = none ∨
      Casper.Blocks.AdderTreeFamily.packedWidth (childConfig r) = some (componentTy r j).w := by
    have hw := ((hr.format hf).2.2.1 (r.lanes.get j) (List.get_mem _ _)).1
    change r.lanes[j.val].width = _ at hw
    cases h : r.custom <;>
      simp [Casper.Blocks.AdderTreeFamily.packedWidth, childConfig, hf, h, componentTy, laneTy, hw]
  have hn := hr.count
  have hval := (floating_full_family_contract (childConfig r) hf (by simp [childConfig, hn])
    hr.child (componentTy r j).w hw hv (fun _ => true) (floatInput r j (fullHistory x))
    (fun i s => fieldBits r j (x i s)) (by
      intro i hi s
      exact ⟨.fixed (componentTy r j).w ((r.lanes.get j).dtype == 1) (r.lanes.get j).bp,
        rfl, rfl⟩) (.fixed 1 false 0) (fun _ => 0) t).1
  have hd : Nat.clog 2 r.nBusses * r.latency = totalLatency r := by
    rw [← stages_exact, sourceStages_eq_ceilLog2]; rfl
  simp only [show (childConfig r).dvalidEn = false from rfl,
    show (childConfig r).latency.toNat = r.latency from Int.toNat_natCast _,
    show (childConfig r).nInputs.toNat = r.nBusses from Int.toNat_natCast _,
    Bool.false_eq_true, ↓reduceIte, hd, clockOriginStep] at hval
  rw [floatExec, hval]
  by_cases ht : t < totalLatency r
  · simp [Nat.not_le.mpr ht, ht, floatSpecComponent, floatOutput, WireType.width]
    exact floatTreeFold_replicate_zero _ hv r.nBusses (by omega)
  · obtain ⟨word, hword⟩ := float_fold_present (floatFormat r j)
      (inputFrame (fun i s => fieldBits r j (x i s)) r.nBusses (t - totalLatency r))
      (by simp [inputFrame]; omega)
    change floatTreeFold (effectiveFormat (childConfig r) (componentTy r j).w) _ = some word at hword
    simp [floatSpecComponent, floatFormat, ht, Nat.le_of_not_lt ht, hword, floatOutput, WireType.width]

theorem floating_data_contract (r : Resolved) (hf : r.floating = true)
    (hr : r.Valid)
    (hv : ∀ j : Fin r.lanes.length, (floatFormat r j).Valid)
    (x : Nat → Nat → Nat) (t : Nat) :
    dataExec r (fullHistory x) t = some (floatSpecOutput r x t) := by
  have he : (fun j : Fin r.lanes.length => componentExec r j (fullHistory x) t) =
      (fun j => some (floatSpecComponent r j x t)) := by
    funext j
    simpa [componentExec, hf] using floating_component_contract r j hf hr (hv j) x t
  simp [dataExec, he, collect_ofFn_some, packExec_eq_spec, floatSpecOutput]

theorem floating_complete_contract (r : Resolved) (hf : r.floating = true)
    (hr : r.Valid)
    (hv : ∀ j : Fin r.lanes.length, (floatFormat r j).Valid)
    (x : Nat → Nat → Nat) (miscIn : Nat → TV) (t : Nat) :
    run r (fullHistory x) (fun s => some (miscIn s)) t =
      ⟨some (floatSpecOutput r x t), miscSpec r miscIn t⟩ := by
  apply congrArg₂ Output.mk
  · exact floating_data_contract r hf hr hv x t
  · exact misc_contract r (fullHistory x) miscIn t

/-- Existing rounding theorem is discharged, not assumed as a primitive oracle. -/
theorem floating_primitive_numerical (r : Resolved) (j : Fin r.lanes.length)
    (hv : (floatFormat r j).Valid) (a b : Nat) :
    FloatAddContract (floatFormat r j) a b (addFloat (floatFormat r j) a b) :=
  addFloat_contract (floatFormat r j) hv a b

theorem all_floating_leaves_cast (r : Resolved) (hr : r.Valid) (hf : r.floating = true) :
    ∃ tree, sourceForConfig (childConfig r) = some (.unsignedCast tree) ∧
      tree.leafCastWrapped = (List.range r.nBusses).map (fun i => (i,true)) ∧
      (tree.hasDelay = false ↔ ∃ k, r.nBusses = 2 ^ k) := by
  obtain ⟨tree, ht, hl⟩ := floating_all_cast (childConfig r) hf r.nBusses hr.count
  refine ⟨tree, ?_, hl, dataSource_no_delay_iff_pow2 _ _ (.unsignedCast tree) ht⟩
  rw [sourceForConfig, ite_eq_left hr.child]
  simpa only [childConfig, Int.toNat_natCast] using ht

theorem child_contributors (r : Resolved) (hr : r.Valid) :
    ∃ tree, sourceForConfig (childConfig r) = some tree ∧ tree.lanes = List.range r.nBusses := by
  simpa [childConfig] using sourceForConfig_lanes (childConfig r) hr.child

def eventOrigin (r : Resolved) (t : Nat) : Option Nat :=
  if totalLatency r ≤ t then some (t - totalLatency r) else none

def eventIds (r : Resolved) (j t : Nat) : List (Nat × Nat × Nat) :=
  match eventOrigin r t with
  | none => []
  | some s => (List.range r.nBusses).map fun i => (s, i, j)

theorem delivery_origin (r : Resolved) (s : Nat) : eventOrigin r (s + totalLatency r) = some s := by
  simp [eventOrigin]

theorem delivery_events (r : Resolved) (s j : Nat) :
    eventIds r j (s + totalLatency r) = (List.range r.nBusses).map (fun i => (s, i, j)) := by
  simp [eventIds, delivery_origin]

theorem delivery_clock_injective (r : Resolved) : Function.Injective (fun s : Nat => s + totalLatency r) := by
  intro s t h
  dsimp at h
  omega

theorem delivery_clock_order (r : Resolved) (s t : Nat) :
    s + totalLatency r < t + totalLatency r ↔ s < t := by omega

theorem fixed_delivery (r : Resolved) (hf : r.floating = false) (hn : 0 < r.nBusses)
    (hw : ∀ j : Fin r.lanes.length, 0 < (r.lanes.get j).width)
    (x : Nat → Nat → Nat) (s : Nat) :
    dataExec r (fullHistory x) (s + totalLatency r) =
      some (fixedSpecOutput r x (s + totalLatency r)) :=
  fixed_data_contract r hf hn hw x _

theorem floating_delivery (r : Resolved) (hf : r.floating = true)
    (hr : r.Valid)
    (hv : ∀ j : Fin r.lanes.length, (floatFormat r j).Valid)
    (x : Nat → Nat → Nat) (s : Nat) :
    dataExec r (fullHistory x) (s + totalLatency r) =
      some (floatSpecOutput r x (s + totalLatency r)) :=
  floating_data_contract r hf hr hv x _

theorem fixed_component_startup (r : Resolved) (j : Fin r.lanes.length)
    (hn : 0 < r.nBusses) (hw : 0 < (r.lanes.get j).width)
    (x : Nat → Nat → Nat) (t : Nat) (ht : t < totalLatency r) :
    fixedExec r j (fullHistory x) t =
      some ⟨treeFixedTy (fun _ : Fin r.nBusses => componentTy r j), 0⟩ := by
  have h := fixed_component_contract r j hn hw x t
  simpa [fixedSpecComponent, generalFixedWord, totalLatency,
    show ¬ ceilLog2 r.nBusses * r.latency ≤ t by exact Nat.not_le.mpr ht, toBits] using h

theorem floating_component_startup (r : Resolved) (j : Fin r.lanes.length)
    (hf : r.floating = true) (hr : r.Valid)
    (hv : (floatFormat r j).Valid) (x : Nat → Nat → Nat) (t : Nat)
    (ht : t < totalLatency r) :
    floatExec r j (fullHistory x) t = some ⟨{ w := (componentTy r j).w }, 0⟩ := by
  simpa [floatSpecComponent, ht] using floating_component_contract r j hf hr hv x t

theorem misc_delivery (r : Resolved) (hm : r.misc = true) (ins : PackedHistory)
    (miscIn : Nat → TV) (s : Nat) :
    (run r ins (fun t => some (miscIn t)) (s + totalLatency r)).misc = some (miscIn s) := by
  rw [misc_contract]
  simp [miscSpec, hm]

theorem misc_startup (r : Resolved) (hm : r.misc = true) (ins : PackedHistory)
    (miscIn : Nat → TV) (t : Nat) (ht : t < totalLatency r) :
    (run r ins (fun s => some (miscIn s)) t).misc = some { miscIn t with bits := 0 } := by
  rw [misc_contract]
  simp [miscSpec, hm, Nat.not_le.mpr ht]

/-- A finite input prefix determines every fixed sample in that prefix. -/
theorem fixed_spec_prefix (r : Resolved) (j : Fin r.lanes.length)
    (x y : Nat → Nat → Nat) (t : Nat)
    (h : ∀ i s, s ≤ t → x i s = y i s) :
    fixedSpecComponent r j x t = fixedSpecComponent r j y t := by
  unfold fixedSpecComponent generalFixedWord
  apply congrArg (fun z : Int =>
    (⟨treeFixedTy (fun _ : Fin r.nBusses => componentTy r j),
      toBits (treeFixedTy (fun _ : Fin r.nBusses => componentTy r j)).w z⟩ : TV))
  split_ifs
  · unfold generalFrameSum
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [h i.val _ (Nat.sub_le _ _)]
  · rfl

theorem fixed_prefix_consistent (r : Resolved) (hf : r.floating = false)
    (hn : 0 < r.nBusses) (hw : ∀ j : Fin r.lanes.length, 0 < (r.lanes.get j).width)
    (x y : Nat → Nat → Nat) (t : Nat)
    (h : ∀ i s, s ≤ t → x i s = y i s) :
    dataExec r (fullHistory x) t = dataExec r (fullHistory y) t := by
  rw [fixed_data_contract r hf hn hw x, fixed_data_contract r hf hn hw y]
  apply congrArg some
  apply congrArg packSpec
  apply congrArg List.ofFn
  funext j
  exact fixed_spec_prefix r j x y t h

theorem floating_spec_prefix (r : Resolved) (j : Fin r.lanes.length)
    (x y : Nat → Nat → Nat) (t : Nat)
    (h : ∀ i s, s ≤ t → x i s = y i s) :
    floatSpecComponent r j x t = floatSpecComponent r j y t := by
  have hs : (fun i => fieldBits r j (x i (t - totalLatency r))) =
      (fun i => fieldBits r j (y i (t - totalLatency r))) := by
    funext i
    rw [h i _ (Nat.sub_le _ _)]
  simp only [floatSpecComponent, inputFrame, hs]

theorem floating_prefix_consistent (r : Resolved) (hf : r.floating = true)
    (hr : r.Valid)
    (hv : ∀ j : Fin r.lanes.length, (floatFormat r j).Valid)
    (x y : Nat → Nat → Nat) (t : Nat)
    (h : ∀ i s, s ≤ t → x i s = y i s) :
    dataExec r (fullHistory x) t = dataExec r (fullHistory y) t := by
  rw [floating_data_contract r hf hr hv x,
    floating_data_contract r hf hr hv y]
  apply congrArg some
  apply congrArg packSpec
  apply congrArg List.ofFn
  funext j
  exact floating_spec_prefix r j x y t h

/-- The source leaf-clock computation gives the same event for every bus,
including odd tails carried through ordinary delays. No payload is inspected. -/
theorem child_leaf_clock (r : Resolved) (i t : Nat) :
    floatLeafClock (floatCfgAddStep (childConfig r) (fun _ => true))
      (floatCfgDelayStep (childConfig r) (fun _ => true)) r.nBusses i t = eventOrigin r t := by
  have ha : floatCfgAddStep (childConfig r) (fun _ => true) = clockOriginStep r.latency := by
    simp [floatCfgAddStep, gate, childConfig]
  have hd : floatCfgDelayStep (childConfig r) (fun _ => true) = clockOriginStep r.latency := by
    simp [floatCfgDelayStep, gate, childConfig]
  rw [ha, hd, floatLeafClock, floatLeafClockOpt_same_step, Option.bind_some, iterStep_clockOriginStep,
    child_latency_exact]
  rfl

theorem child_event_correspondence (r : Resolved) (hr : r.Valid) (s j : Nat) :
    ∃ tree, sourceForConfig (childConfig r) = some tree ∧
      tree.lanes.map (fun i => (s, i, j)) = eventIds r j (s + totalLatency r) := by
  obtain ⟨tree, ht, hl⟩ := child_contributors r hr
  exact ⟨tree, ht, by rw [hl, delivery_events]⟩

theorem delivery_event_ids_nodup (r : Resolved) (s j : Nat) :
    (eventIds r j (s + totalLatency r)).Nodup := by
  rw [delivery_events]
  apply List.Nodup.map
  · intro a b h
    exact congrArg (fun z : Nat × Nat × Nat => z.2.1) h
  · exact List.nodup_range

theorem float_stage_fit (f : FloatFormat) (xs : List Nat)
    (h : ∀ w ∈ xs, w < 2 ^ f.width) :
    ∀ w ∈ floatTreeStage f xs, w < 2 ^ f.width := by
  match xs with
  | [] => simp [floatTreeStage]
  | [a] => simpa [floatTreeStage] using h
  | a :: b :: rest =>
      intro w hw
      simp only [floatTreeStage, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact addFloat_bound f a b
      · exact float_stage_fit f rest (fun z hz => h z (by simp [hz])) w hw
termination_by xs.length

theorem float_fold_fit (f : FloatFormat) (xs : List Nat) (word : Nat)
    (h : ∀ w ∈ xs, w < 2 ^ f.width) (hv : floatTreeFold f xs = some word) :
    word < 2 ^ f.width := by
  match xs with
  | [] => simp [floatTreeFold] at hv
  | [a] =>
      rw [floatTreeFold_singleton] at hv
      cases hv
      exact h word (by simp)
  | a :: b :: rest =>
      rw [floatTreeFold_cons_cons] at hv
      exact float_fold_fit f (floatTreeStage f (a :: b :: rest)) word
        (float_stage_fit f _ h) hv
termination_by xs.length
decreasing_by
  rw [floatTreeStage_length]
  simp only [List.length_cons]
  omega

theorem floating_spec_fitted (r : Resolved) (j : Fin r.lanes.length)
    (hn : 0 < r.nBusses) (hv : (floatFormat r j).Valid)
    (x : Nat → Nat → Nat) (t : Nat) : FixedFitted (floatSpecComponent r j x t) := by
  constructor
  · intro h
    cases h
  · change (if t < totalLatency r then 0 else _) < 2 ^ (componentTy r j).w
    split_ifs with ht
    · exact Nat.two_pow_pos _
    · obtain ⟨word, hword⟩ := float_fold_present (floatFormat r j)
        (inputFrame (fun i s => fieldBits r j (x i s)) r.nBusses (t - totalLatency r))
        (by simpa [inputFrame] using hn)
      rw [hword]
      simp only [Option.getD_some]
      have hw := effectiveFormat_width (childConfig r) (componentTy r j).w hv
      rw [← hw]
      apply float_fold_fit _ _ _ _ hword
      intro w hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
      simpa [floatFormat, hw] using fieldBits_fit r j (x i (t - totalLatency r))

theorem floating_pack_decodes (r : Resolved) (hn : 0 < r.nBusses)
    (hv : ∀ j : Fin r.lanes.length, (floatFormat r j).Valid)
    (x : Nat → Nat → Nat) (t : Nat) :
    unpackExec ((List.ofFn fun j => floatSpecComponent r j x t).map TV.ty)
      (floatSpecOutput r x t).bits = List.ofFn fun j => floatSpecComponent r j x t := by
  rw [floatSpecOutput, ← packExec_eq_spec]
  apply unpack_pack_roundtrip
  intro v hmem
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
  exact (floating_spec_fitted r j hn (hv j) x t).bits_lt

theorem floating_zero_witness (r : Resolved) (j : Fin r.lanes.length)
    (hf : r.floating = true) (hr : r.Valid)
    (hv : (floatFormat r j).Valid) (t : Nat) :
    floatExec r j (fullHistory (fun _ _ => 0)) t =
      some ⟨{ w := (componentTy r j).w }, 0⟩ := by
  rw [floating_component_contract r j hf hr hv]
  have hz : inputFrame (fun _ _ => fieldBits r j 0) r.nBusses (t - totalLatency r) =
      List.replicate r.nBusses 0 := by
    simp [inputFrame, fieldBits]
  simp [floatSpecComponent, hz,
    floatTreeFold_replicate_zero (floatFormat r j) hv r.nBusses (by have := hr.count; omega)]

/-- Uniform unsigned unit inputs give a nonzero exact sum for every positive
bus count and every positive input width, at every chosen latency. -/
def unsignedWitness (n L w : Nat) (bp : Int) : Resolved :=
  { nBusses := n, lanes := [⟨w, bp, 0⟩], latency := L,
    floating := false, exponent := 8, fraction := 24,
    firstStageHdl := true, adderImp := "Behavioral", misc := true }

theorem unsigned_productive_witness (n L w : Nat) (bp : Int) (hn : 0 < n) (hw : 0 < w) :
    let r := unsignedWitness n L w bp
    let j : Fin r.lanes.length := ⟨0, by simp [r, unsignedWitness]⟩
    fixedExec r j (fullHistory (fun _ _ => 1)) (totalLatency r) =
      some (fixedSpecComponent r j (fun _ _ => 1) (totalLatency r)) ∧
    (fixedSpecComponent r j (fun _ _ => 1) (totalLatency r)).val = n ∧
    (fixedSpecComponent r j (fun _ _ => 1) (totalLatency r)).val ≠ 0 := by
  intro r j
  have hwidth : 0 < (r.lanes.get j).width := by simpa [r, j, unsignedWitness] using hw
  have hn' : 0 < r.nBusses := hn
  have hsum := (fixed_component_numerical r j hn' hwidth (fun _ _ => 1) (totalLatency r)).2
  have hv : (fixedSpecComponent r j (fun _ _ => 1) (totalLatency r)).val = n := by
    have hunit : (expanded r j 1).val = 1 := by
      simp [r, j, unsignedWitness, expanded, componentTy, laneTy, fieldBits, fieldOffset,
        TV.val, ofBits, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')]
    simp only [le_refl, ite_true] at hsum
    simp_rw [hunit] at hsum
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      show r.nBusses = n from rfl] using hsum
  exact ⟨fixed_component_contract r j hn' hwidth _ _, hv, by rw [hv]; omega⟩

end Casper.BusAdderTree
