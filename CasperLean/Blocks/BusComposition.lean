/- Compositional bus contracts, with explicit raw-bit bounds and generator links. -/
import CasperLean.Core.BusAlgebra
import CasperLean.Blocks.BusCreateProofs

namespace Casper.Blocks
open Casper.HW

/-- The packing theorem applied to any netlist returned by the actual generator. -/
theorem busCreate_eval (N : ℕ) (hN : 1 ≤ N) (nl : Netlist BC)
    (hgen : busCreate (N : ℤ) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (v : ℕ → TV) (t f : ℕ)
    (hv : ∀ q < N, inp (q + 1) t = some (v q)) (hf : 4 ≤ f) :
    nl.eval inp f t .busOut 1 =
      some ⟨{ w := ((List.range N).map fun q => (v q).ty.w).sum },
        Casper.concat ((List.range N).map fun q => ((v q).bits, (v q).ty.w))⟩ := by
  obtain ⟨nl', hgen', hout⟩ := busCreate_correct N hN inp v t f hv hf
  have he : nl' = nl := Except.ok.inj (hgen'.symm.trans hgen)
  simpa [he] using hout

/-- Reading any field from the generated bus_create output recovers that input's
raw bits, provided every input fits its width. Inputs may have different widths,
signedness and binary points; the output bus itself is unsigned with binary point zero. -/
theorem busCreate_field (N : ℕ) (hN : 1 ≤ N) (nl : Netlist BC)
    (hgen : busCreate (N : ℤ) = .ok nl)
    (inp : ℕ → ℕ → Option TV) (v : ℕ → TV) (t f : ℕ)
    (hv : ∀ q < N, inp (q + 1) t = some (v q)) (hf : 4 ≤ f)
    (hfit : ∀ q < N, (v q).bits < 2 ^ (v q).ty.w) (i : ℕ) (hi : i < N) :
    (nl.eval inp f t .busOut 1).map
      (fun x => field ((List.range N).map fun q => (v q).ty.w) x.bits i) =
        some (v i).bits := by
  rw [busCreate_eval N hN nl hgen inp v t f hv hf]
  simp only [Option.map_some]
  apply congrArg some
  let words := (List.range N).map fun q => ((v q).bits, (v q).ty.w)
  have hw : Fits words := by
    rintro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hfit q (List.mem_range.mp hq)
  have he := field_concat words hw i (by simpa [words] using hi)
  simpa [words, List.map_map, Function.comp_def] using he

end Casper.Blocks
