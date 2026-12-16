/- Physical output interface for the actual static general-twiddle hierarchy. -/
import CasperLean.Blocks.TwiddleGeneralValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def tgOutInputs (p : TwiddleP) (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array TGStream :=
  (List.range (if p.async then 4 else 3)).toArray.map fun j =>
    (List.range (T+1)).toArray.map fun t => inp (j+1) t

theorem tgOutInputs_sample (p : TwiddleP) (inp : ℕ → ℕ → Option TV)
    (T j t : ℕ) (hj : j < if p.async then 4 else 3) (ht : t≤T) :
    ((tgOutInputs p inp T)[j]?.bind (·[t]?)).getD none = inp (j+1) t := by
  simp [tgOutInputs,hj,show t<T+1 by omega]

private theorem tgo_input_ports (c : TwiddleGeneralRunContext) :
    (c.graph.blocks.filterMap (fun x => match x.2 with | .inport k => some k | _ => none)).foldl max 0 =
      if c.p.async then 4 else 3 := by
  cases ha : c.p.async <;>
    simp [TwiddleGeneralRunContext.graph,twiddleGeneralRaw,ha]

/-- Exact public output selection from the original optional-stream scheduler. -/
theorem twiddleGeneralRaw_out (c : TwiddleGeneralRunContext)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    c.graph.out inp fuel port t =
      ((twiddleGeneralRunStreams c (tgOutInputs c.p inp t) t)[port-1]?.bind (·[t]?)).getD none := by
  have h : c.graph.out inp fuel port t =
      (((c.graph).run (tgOutInputs c.p inp t) t)[port-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun src => (((c.graph).run src t)[port-1]?.bind (·[t]?)).getD none)
    change (List.range ((c.graph.blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map fun s => inp (k+1) s) = _
    rw [tgo_input_ports]
    rfl
  rw [h,twiddleGeneralRaw_run]

/-- Physical B output of the generated static-coefficient twiddle. -/
theorem twiddleGeneralStatic_out_value (p : TwiddleP) (k : ℤ)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize) (hi : 0 < p.inputBitWidth)
    (hc : 0 < p.coeffBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfan : 0 < p.maxFanout) (hfloat : p.floatingPoint = false) (hk : p.coeffs = [k])
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q) (ho : p.overflow = twiddleGeneralOverflowString o)
    (override : Option (Array TGStream → ℕ → Array TGStream))
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (a b s en : ℕ → TV)
    (H : TwiddleGeneralInputPrefix p (tgOutInputs p inp t) t a b s en)
    (nl : Netlist TW) (hg : twiddleGeneral p override = .ok nl) :
    nl.out inp fuel 2 t = some (tgStaticOutput p k q o b t) := by
  rw [twiddleGeneralStatic_generate p k hn hf hi hc hbp hfan hfloat hk q o hq ho override] at hg
  cases Except.ok.inj hg
  change (twiddleGeneralStaticContext p k q o).graph.out inp fuel 2 t = _
  rw [twiddleGeneralRaw_out]
  have h := tgConvertStatic_value p k q o hn hi hc hbp hfan (tgOutInputs p inp t) t t a b s en (Nat.le_refl t) H
  cases ha : p.async <;> simpa [twiddleGeneralRunStreams,twiddleGeneralStaticContext,ha] using h

/-- Physical A/sync/optional-valid outputs, with exact total active latency. -/
theorem twiddleGeneralStatic_out_controls (p : TwiddleP) (k : ℤ)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize) (hi : 0 < p.inputBitWidth)
    (hc : 0 < p.coeffBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfan : 0 < p.maxFanout) (hfloat : p.floatingPoint = false) (hk : p.coeffs = [k])
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q) (ho : p.overflow = twiddleGeneralOverflowString o)
    (override : Option (Array TGStream → ℕ → Array TGStream))
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (a b s en : ℕ → TV)
    (H : TwiddleGeneralInputPrefix p (tgOutInputs p inp t) t a b s en)
    (nl : Netlist TW) (hg : twiddleGeneral p override = .ok nl) :
    let L := p.multLatency+p.addLatency+p.convLatency
    nl.out inp fuel 1 t = some ⟨{w:=tgDataWidth p},delayed L 0 (fun u => (a u).bits) t⟩ ∧
    nl.out inp fuel 3 t = some ⟨{w:=1,bool:=true},delayed L 0 (fun u => (s u).bits) t⟩ ∧
    (p.async=true → nl.out inp fuel 4 t = some ⟨{w:=1,bool:=true},delayed L 0 (fun u => (en u).bits) t⟩) := by
  rw [twiddleGeneralStatic_generate p k hn hf hi hc hbp hfan hfloat hk q o hq ho override] at hg
  cases Except.ok.inj hg
  change (twiddleGeneralStaticContext p k q o).graph.out inp fuel 1 t = _ ∧
    (twiddleGeneralStaticContext p k q o).graph.out inp fuel 3 t = _ ∧
    (p.async=true → (twiddleGeneralStaticContext p k q o).graph.out inp fuel 4 t = _)
  simp only [twiddleGeneralRaw_out]
  have h := tgExpand1Static_controls p k q o hn hi hc hbp hfan (tgOutInputs p inp t) t t a b s en (Nat.le_refl t) H
  cases ha : p.async <;> simpa [twiddleGeneralRunStreams,twiddleGeneralStaticContext,ha] using h


/-- The packed converter result always fits its declared physical width. -/
theorem tgStaticOutput_fits (p : TwiddleP) (k : ℤ) (q : BusConvertQuant) (o : Ovf)
    (b : ℕ → TV) (t : ℕ) :
    (tgStaticOutput p k q o b t).bits < 2^(2*p.nInputs*(p.inputBitWidth+1)) := by
  let ls := busConvertUniformRealLanes p.nInputs (p.inputBitWidth+p.coeffBitWidth+1)
    (p.inputBitWidth+1) (p.binPtIn+p.coeffBitWidth-1) p.binPtIn true true q o
  let x := fun u => (tgStaticProduct p k b u).bits
  have hw := busConvertOutput_width ls p.convLatency x t
  have hw' : (busConvertOutput ls p.convLatency x t).ty.w = 2*p.nInputs*(p.inputBitWidth+1) := by
    simpa [ls,busConvertUniform_output_widths,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hw
  have hf : Casper.Fits (((List.range ls.length).map (fun i => busConvertLaneValue ls p.convLatency x t i)).map
      fun v => (v.bits,v.ty.w)) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    simp only [busConvertLaneValue,BusConvertLane.outputTy]
    unfold delayed
    split_ifs
    · exact toBits_lt _ _
    · positivity
  have hb : (busConvertOutput ls p.convLatency x t).bits <
      2^(busConvertOutput ls p.convLatency x t).ty.w := by
    change Casper.concat (((List.range ls.length).map (fun i => busConvertLaneValue ls p.convLatency x t i)).map
      fun v => (v.bits,v.ty.w)) < 2^((((List.range ls.length).map
        (fun i => busConvertLaneValue ls p.convLatency x t i)).map (·.ty.w)).sum)
    simpa [List.map_map,Function.comp_def] using Casper.concat_lt _ hf
  rw [hw'] at hb
  exact hb

/-- The actual generated B output has no overflow beyond its packed width. -/
theorem twiddleGeneralStatic_sem_fitted (p : TwiddleP) (k : ℤ)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize) (hi : 0 < p.inputBitWidth)
    (hc : 0 < p.coeffBitWidth) (hbp : p.binPtIn ≤ p.inputBitWidth)
    (hfan : 0 < p.maxFanout) (hfloat : p.floatingPoint = false) (hk : p.coeffs = [k])
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q) (ho : p.overflow = twiddleGeneralOverflowString o)
    (override : Option (Array TGStream → ℕ → Array TGStream))
    (fuel T t : ℕ) (ins : Array TGStream) (a b s en : ℕ → TV) (ht : t≤T)
    (H : TwiddleGeneralInputPrefix p ins T a b s en) :
    ∃ v, ((Netlist.sem fuel (twiddleGeneral p override) ins T)[1]?.bind (·[t]?)).getD none = some v ∧
      v.bits < 2^(2*p.nInputs*(p.inputBitWidth+1)) := by
  exact ⟨tgStaticOutput p k q o b t,
    twiddleGeneralStatic_sem_value p k hn hf hi hc hbp hfan hfloat hk q o hq ho override fuel T t ins a b s en ht H,
    tgStaticOutput_fits p k q o b t⟩


/-- Construct the finite input prefix directly from the physical port function. -/
theorem tgOutInputs_prefix (p : TwiddleP) (inp : ℕ → ℕ → Option TV) (T : ℕ)
    (a b s en : ℕ → TV)
    (hAw : ∀ u≤T, (a u).ty.w = tgDataWidth p)
    (hBw : ∀ u≤T, (b u).ty.w = tgDataWidth p)
    (hSw : ∀ u≤T, (s u).ty.w = 1)
    (hEw : ∀ u≤T, p.async=true → (en u).ty.w = 1)
    (hAf : ∀ u≤T, (a u).bits < 2^(tgDataWidth p))
    (hBf : ∀ u≤T, (b u).bits < 2^(tgDataWidth p))
    (hSf : ∀ u≤T, (s u).bits < 2)
    (hEf : ∀ u≤T, p.async=true → (en u).bits < 2)
    (hA : ∀ u≤T, inp 1 u = some (a u))
    (hB : ∀ u≤T, inp 2 u = some (b u))
    (hS : ∀ u≤T, inp 3 u = some (s u))
    (hE : ∀ u≤T, p.async=true → inp 4 u = some (en u)) :
    TwiddleGeneralInputPrefix p (tgOutInputs p inp T) T a b s en := by
  refine ⟨hAw,hBw,hSw,hEw,hAf,hBf,hSf,hEf,?_,?_,?_,?_⟩
  · intro u hu
    rw [tgOutInputs_sample p inp T 0 u (by by_cases hh:p.async=true <;> simp [hh]) hu]
    exact hA u hu
  · intro u hu
    rw [tgOutInputs_sample p inp T 1 u (by by_cases hh:p.async=true <;> simp [hh]) hu]
    exact hB u hu
  · intro u hu
    rw [tgOutInputs_sample p inp T 2 u (by by_cases hh:p.async=true <;> simp [hh]) hu]
    exact hS u hu
  · intro u hu ha
    rw [tgOutInputs_sample p inp T 3 u (by simp [ha]) hu]
    exact hE u hu ha

end Casper.Blocks
