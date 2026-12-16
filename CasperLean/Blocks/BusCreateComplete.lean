import CasperLean.Blocks.BusCreateRunProofs

namespace Casper.Blocks
open Casper.HW

/-- Independent complete bus packing specification: canonical output metadata,
bounded bits, and recovery of every input field in original port order. -/
def BusCreateWord (inputs : List TV) (output : TV) : Prop :=
  output.ty = {w := (inputs.map (·.ty.w)).sum} ∧
  output.bits < 2^(inputs.map (·.ty.w)).sum ∧
  (∀ q (hq : q < inputs.length), Casper.field (inputs.map (·.ty.w)) output.bits q = (inputs[q]).bits) ∧
  output.val = (output.bits:ℤ)

/-- Every independently chosen positive-width and metadata word is admissible
when its payload fits. No equal-width/signed/BP/Boolean restriction is imposed. -/
def BusCreateInputs (inputs : List TV) : Prop :=
  ∀ v ∈ inputs, 0<v.ty.w ∧ v.bits<2^v.ty.w

theorem busCreate_word_pack (inputs : List TV) (hi : BusCreateInputs inputs) :
    BusCreateWord inputs ⟨{w := (inputs.map (·.ty.w)).sum},
      Casper.concat (inputs.map fun v => (v.bits,v.ty.w))⟩ := by
  have hf : Casper.Fits (inputs.map fun v => (v.bits,v.ty.w)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact (hi v hv).2
  refine ⟨rfl,?_,?_,?_⟩
  · simpa [List.map_map,Function.comp_def] using Casper.concat_lt _ hf
  · intro q hq
    have h := Casper.field_concat (inputs.map fun v => (v.bits,v.ty.w)) hf q (by simpa using hq)
    simpa [List.map_map,Function.comp_def] using h
  · simp [TV.val,Casper.Fixed.ofBits]

theorem busCreate_complete (N : ℕ) (hN : 0<N) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (v : ℕ → TV) (ht : t≤T)
    (hv : ∀ q<N, 0<(v q).ty.w ∧ (v q).bits<2^(v q).ty.w)
    (hx : ∀ q<N, (ins[q]?.bind (·[t]?)).getD none=some (v q)) :
    ∃ y, ((Netlist.sem fuel (busCreate N) ins T)[0]?.bind (·[t]?)).getD none=some y ∧
      BusCreateWord ((List.range N).map v) y := by
  refine ⟨_,busCreate_sem_value N hN fuel T t ins v ht hx,?_⟩
  have hi : BusCreateInputs ((List.range N).map v) := by
    intro x h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact hv q (List.mem_range.mp hq)
  simpa [List.map_map,Function.comp_def] using busCreate_word_pack ((List.range N).map v) hi

/-- Nonpositive resolved integer input counts draw no lanes; cleanup removes the
undriven bus_out. This is successful empty topology, not a fabricated error. -/
theorem busCreate_nonpositive (n : ℤ) (hn : n≤0) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    ∃ nl, busCreate n=.ok nl ∧ nl.blocks=[] ∧ nl.wires=[] ∧
      Netlist.sem fuel (busCreate n) ins T=#[] := by
  have ht : n.toNat=0 := Int.toNat_eq_zero.mpr hn
  have hg : ¬n>1 := by omega
  have he : busCreate n = busCreate 0 := by
    simp [busCreate,ht,hg]
  have hz : busCreate (0:ℤ)=.ok ((bcBase 0).clean) := by simpa using busCreate_eq 0
  rw [he,hz]
  refine ⟨(bcBase 0).clean,rfl,?_,?_,?_⟩ <;>
    simp [bcBase,Netlist.clean,Netlist.remove,Netlist.driver,Prim.arity,
      Prim.outPorts,Netlist.sem,Netlist.run]


/-- Whole resolved-integer configuration partition, including the empty branch.
The positive branch uses the actual generated optimized hierarchical semantics. -/
theorem busCreate_configuration_coverage (n : ℤ) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    (n≤0 ∧ ∃ nl, busCreate n=.ok nl ∧ nl.blocks=[] ∧ nl.wires=[] ∧
      Netlist.sem fuel (busCreate n) ins T=#[]) ∨
    (0<n ∧ Netlist.sem fuel (busCreate n) ins T=busCreateRunStreams n.toNat ins T) := by
  by_cases hn : n≤0
  · exact Or.inl ⟨hn,busCreate_nonpositive n hn fuel T ins⟩
  · refine Or.inr ⟨by omega,?_⟩
    have he : (n.toNat:ℤ)=n := Int.toNat_of_nonneg (by omega)
    rw [←he]
    exact busCreate_sem n.toNat (by omega) fuel T ins

/-- Actual primitive whitelist excludes delays, state and hidden controls. -/
theorem busCreate_interface (N : ℕ) (hN : 0<N) :
    ∃ nl, busCreate N=.ok nl ∧
    (∀ b p, (b,p)∈nl.blocks → p.stateful=false ∧ p.latency=0) ∧
    (∀ b k, (b,.inport k)∈nl.blocks → 1≤k ∧ k≤N) ∧
    (∀ b k, (b,.outport k)∈nl.blocks → k=1) := by
  have hg : busCreate (N:ℤ)=.ok (bcBase N) := by rw [busCreate_eq,bc_clean N hN]
  refine ⟨bcBase N,hg,?_,?_,?_⟩
  · intro b p hp
    rcases (bc_mem_blocks N (b,p)).mp hp with h | ⟨_,h⟩ | ⟨q,hq,h|h⟩ <;>
      cases h <;> exact ⟨rfl,rfl⟩
  · intro b k hp
    rcases (bc_mem_blocks N (b,.inport k)).mp hp with h | ⟨_,h⟩ | ⟨q,hq,h|h⟩ <;>
      cases h
    omega
  · intro b k hp
    rcases (bc_mem_blocks N (b,.outport k)).mp hp with h | ⟨_,h⟩ | ⟨q,hq,h|h⟩ <;>
      cases h
    rfl

/-- Explicit legal nonempty history for every positive count and every width,
with arbitrary input type metadata; all outputs are immediately productive. -/
theorem busCreate_admissible_productive (N w : ℕ) (hN : 0<N) (hw : 0<w)
    (a : Arith) (bp : ℤ) (bo : Bool) (fuel T t : ℕ) (ht : t≤T) :
    ∃ v y, v.ty.w=w ∧ BusCreateInputs (List.replicate N v) ∧
      ((Netlist.sem fuel (busCreate N)
        ((List.range N).toArray.map fun _ => (List.range (T+1)).toArray.map fun _ => some v) T)[0]?.bind (·[t]?)).getD none=some y ∧
      BusCreateWord (List.replicate N v) y := by
  let v : TV := ⟨{w:=w,arith:=a,bp:=bp,bool:=bo},0⟩
  have hv : ∀ q<N, 0<v.ty.w ∧ v.bits<2^v.ty.w := fun _ _ => ⟨hw,Nat.pow_pos (by omega)⟩
  obtain ⟨y,hy,hword⟩ := busCreate_complete N hN fuel T t
    ((List.range N).toArray.map fun _ => (List.range (T+1)).toArray.map fun _ => some v)
    (fun _ => v) ht hv (by intro q hq;simp [hq,show t<T+1 by omega])
  have hl : (List.range N).map (fun _ => v)=List.replicate N v := by simp
  rw [hl] at hword
  refine ⟨v,y,rfl,?_,hy,hword⟩
  intro x hx
  have : x=v := List.mem_replicate.mp hx |>.2
  subst x
  exact ⟨hw,Nat.pow_pos (by omega)⟩

/-- Every original input bit occupies its correct MSB-first offset. -/
theorem busCreate_word_bits (inputs : List TV) (output : TV) (h : BusCreateWord inputs output)
    (q : ℕ) (hq : q < inputs.length) (j : ℕ)
    (hj : j < (inputs.map (·.ty.w)).getD q 0) :
    output.bits.testBit ((inputs.map (·.ty.w)).drop (q+1) |>.sum |>.add j) =
      (inputs[q]).bits.testBit j := by
  have hb := congrArg (fun n : ℕ => n.testBit j) (h.2.2.1 q hq)
  unfold Casper.field at hb
  rw [Nat.testBit_mod_two_pow] at hb
  simp only [show decide (j < (inputs.map (·.ty.w)).getD q 0)=true from decide_eq_true hj,
    Bool.true_and] at hb
  simpa [Nat.testBit_div_two_pow,Nat.add_comm] using hb

/-- One output sample slot per clock for every positive configuration, even on
missing data. This is a quantified horizon theorem, not a bounded trace test. -/
theorem busCreate_output_shape (N : ℕ) (hN : 0 < N) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    ∃ stream, Netlist.sem fuel (busCreate N) ins T=#[stream] ∧ stream.size=T+1 := by
  rw [busCreate_sem N hN fuel T ins]
  unfold busCreateRunStreams
  split <;> refine ⟨_,rfl,?_⟩ <;>
    change ((List.range (T+1)).toArray.map _).size=T+1 <;> simp

/-- Identical present current input lanes give identical output despite arbitrary
prefixes/histories; no reset/startup/control gate is assumed. -/
theorem busCreate_same_cycle (N : ℕ) (hN : 0 < N) (fuel fuel' T U t u : ℕ)
    (ins other : Array (Array (Option TV))) (v : ℕ → TV) (ht : t≤T) (hu : u≤U)
    (hx : ∀ q<N, (ins[q]?.bind (·[t]?)).getD none=some (v q))
    (hy : ∀ q<N, (other[q]?.bind (·[u]?)).getD none=some (v q)) :
    ((Netlist.sem fuel (busCreate N) ins T)[0]?.bind (·[t]?)).getD none =
      ((Netlist.sem fuel' (busCreate N) other U)[0]?.bind (·[u]?)).getD none := by
  rw [busCreate_sem_value N hN fuel T t ins v ht hx,
    busCreate_sem_value N hN fuel' U u other v hu hy]

/-- Source port order is observable on unequal-width inputs at cycle0. -/
theorem busCreate_nonidentity :
    ((Netlist.sem 0 (busCreate 2)
      #[#[some ⟨{w:=1},1⟩],#[some ⟨{w:=2},0⟩]] 0)[0]?.bind (·[0]?)).getD none =
      some ⟨{w:=3},4⟩ ∧
    ((Netlist.sem 0 (busCreate 2)
      #[#[some ⟨{w:=2},0⟩],#[some ⟨{w:=1},1⟩]] 0)[0]?.bind (·[0]?)).getD none =
      some ⟨{w:=3},1⟩ := by
  constructor
  · have h := busCreate_sem_value 2 (by omega) 0 0 0
      #[#[some ⟨{w:=1},1⟩],#[some ⟨{w:=2},0⟩]]
      (fun q => if q=0 then (⟨{w:=1},1⟩ : TV) else ⟨{w:=2},0⟩) (by omega)
      (by intro q hq;interval_cases q <;> rfl)
    simpa [Casper.concat,List.range_succ] using h
  · have h := busCreate_sem_value 2 (by omega) 0 0 0
      #[#[some ⟨{w:=2},0⟩],#[some ⟨{w:=1},1⟩]]
      (fun q => if q=0 then (⟨{w:=2},0⟩ : TV) else ⟨{w:=1},1⟩) (by omega)
      (by intro q hq;interval_cases q <;> rfl)
    simpa [Casper.concat,List.range_succ] using h

theorem busCreate_nonpositive_sem (n : ℤ) (hn : n≤0) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) : Netlist.sem fuel (busCreate n) ins T=#[] := by
  obtain ⟨nl,hg,hb,hw,hs⟩ := busCreate_nonpositive n hn fuel T ins
  exact hs

end Casper.Blocks
