import CasperLean.Blocks.BusMuxCompleteWitnesses
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem mux_complex_positive (ws : List ℕ) (hw : ∀w∈ws,0<w) :
    ∀w∈busMuxComplexWidths ws,0<w := by
  intro w hm
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  have := hw v hv
  omega

/-- Complex mode doubles every field width, preserving field/selector order,
port count and the independent timing contract. -/
theorem busMux_complex_multi_optional (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0<ws.length) (hw : ∀w∈ws,0<w)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t ≤ T) :
    ((Netlist.sem fuel (busMux (busMuxComplexParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none =
      busMuxMultiOutputSpec n (busMuxComplexWidths ws) L ins t := by
  rw [busMux_complex_eq_real]
  exact busMux_multi_optional_allwidth n _ L m hn (by simpa [busMuxComplexWidths] using hN)
    (mux_complex_positive ws hw) fuel T t ins ht

theorem busMux_complex_single_optional (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2 ≤ ws.length) (hw : ∀w∈ws,0<w)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t ≤ T) :
    ((Netlist.sem fuel (busMux (busMuxComplexParams 1 ws L m)) ins T)[0]?.bind (·[t]?)).getD none =
      busMuxSingleOutputSpec (busMuxComplexWidths ws) L ins t := by
  rw [busMux_complex_eq_real]
  exact busMux_single_optional_allwidth _ L m (by simpa [busMuxComplexWidths] using hN)
    (mux_complex_positive ws hw) fuel T t ins ht

theorem busMux_complex_multi_misc_optional (n : ℕ) (ws : List ℕ) (L : ℕ) (hn : 2 ≤ n)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t ≤ T) :
    ((Netlist.sem fuel (busMux (busMuxComplexParams n ws L true)) ins T)[1]?.bind (·[t]?)).getD none =
      busDelayClockSample L (busMuxRaw ins (n+1)) t := by
  rw [busMux_complex_eq_real]
  exact busMux_multi_misc_optional n _ L hn fuel T t ins ht

theorem busMux_complex_single_misc_optional (ws : List ℕ) (L : ℕ)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t ≤ T) :
    ((Netlist.sem fuel (busMux (busMuxComplexParams 1 ws L true)) ins T)[1]?.bind (·[t]?)).getD none =
      busDelayClockSample L (busMuxRaw ins 2) t := by
  rw [busMux_complex_eq_real]
  exact busMux_single_misc_optional _ L fuel T t ins ht

/-- Canonical output tags are proved for every optional execution, including
surplus raw input widths, unequal single-input fields and startup. -/
theorem busMux_multi_output_canonical (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0<ws.length) (hw : ∀w∈ws,0<w)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t ≤ T) :
    match ((Netlist.sem fuel (busMux (busMuxParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none with
    | none => True
    | some v => v.ty.arith=.unsigned ∧ v.ty.bp=0 ∧ v.ty.bool=false := by
  rw [busMux_multi_optional_allwidth n ws L m hn hN hw fuel T t ins ht]
  exact busPackOptional_canonical _

theorem busMux_single_output_canonical (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2 ≤ ws.length) (hw : ∀w∈ws,0<w)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t ≤ T) :
    match ((Netlist.sem fuel (busMux (busMuxParams 1 ws L m)) ins T)[0]?.bind (·[t]?)).getD none with
    | none => True
    | some v => v.ty.arith=.unsigned ∧ v.ty.bp=0 ∧ v.ty.bool=false := by
  rw [busMux_single_optional_allwidth ws L m hN hw fuel T t ins ht]
  exact busPackOptional_canonical _

/-- Nonempty widths with one choice and one field are the explicit zero-width
selector child failure; the source does not silently invent a selector bit. -/
theorem busMux_full_single_one_error (w L : ℕ) (m c : Bool) (hw : 0<w) :
    ∃e,busMuxFullResolve {nInputs:=1,nBits:=[(w:ℤ)],latency:=L,misc:=m,cmplx:=c}=.error e := by
  refine ⟨"Need non-zero selector division width!",?_⟩
  cases c <;> simp [busMuxFullResolve,busMuxDecodeWidths,show w≠0 by omega,show ¬(w:ℤ) ≤ 0 by omega,
    bind,pure,Except.bind,Except.pure] <;> rfl

/-- Every nonzero-input empty field vector fails selector/data initialization. -/
theorem busMux_full_empty_error (p : BusMuxP) (hn : p.nInputs≠0) (hw : p.nBits=[]) :
    ∃e,busMuxFullResolve p=.error e := by
  refine ⟨"Selector/data component vector is empty",?_⟩
  simp [busMuxFullResolve,hn,hw,busMuxDecodeWidths,bind,pure,Except.bind,Except.pure]
  rfl

/-- Zero inputs returns before validating field vectors or creating misc ports. -/
theorem busMux_full_zero_priority (p : BusMuxP) (h : p.nInputs=0) :
    busMuxFullResolve p=.ok none := by simp [busMuxFullResolve,h]
end Casper.Blocks
