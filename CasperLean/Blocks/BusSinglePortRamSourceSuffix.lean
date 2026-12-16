/- Source prefix/suffix boundaries around the unformalized numerical layout loop.
Pinned bus_single_port_ram_init.m (0b8150e7e), SHA256
fb21a65d44443951eed30f56211ee50b9eba5cd5bb7b523bf30acc9a7c2b3c0b.

The prefix preserves the actual early return and dimension error order. Its
continuation includes architecture selection and ALL translation attempts; it
must not be replaced by the final successful attempt when an earlier one fails.
The suffix starts only after that loop has succeeded and terminated. Explicit
matrix dimensions and resolved memory words are supplied, not computed here.
-/
import CasperLean.Blocks.BusSinglePortRamUserDataBinding

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Resolved successful translation output with its actual dimensions. The
word interpretation of MATLAB doubles/uint64 remains an explicit boundary. -/
structure BusSpramTranslationOutput where
  rows : ℕ
  columns : ℕ
  words : Fin rows → Fin columns → ℕ

/-- Exact source prechecks for a nonempty row width vector. The continuation
begins at architecture selection, before any call to doubles2unsigned. -/
def busSpramSourcePrefix (first : ℕ) (rest : List ℕ)
    (binPointColumns inputColumns : ℕ)
    (layoutAndDraw : Unit → Except String (Netlist BSR)) : Except String (Netlist BSR) := do
  if first=0 then return Netlist.mk [] [] busSpramZeroName
  let widths := rest.length+1
  if (widths≠1 ∧ binPointColumns≠1) ∧
      (inputColumns≠widths ∨ inputColumns≠binPointColumns) then
    throw "The number of columns in initialisation vector must match the number of values in binary point and number of bits parameter specifications"
  layoutAndDraw ()

/-- Early cleanup precedes dimension validation and any translation. -/
theorem busSpramSourcePrefix_empty (rest : List ℕ) (bp cols : ℕ)
    (next : Unit → Except String (Netlist BSR)) :
    busSpramSourcePrefix 0 rest bp cols next=.ok (Netlist.mk [] [] busSpramZeroName) := by
  simp [busSpramSourcePrefix,pure,Except.pure]

/-- The original dimension error is emitted before the layout continuation. -/
theorem busSpramSourcePrefix_dimensions (first : ℕ) (rest : List ℕ) (bp cols : ℕ)
    (next : Unit → Except String (Netlist BSR)) (hf : first≠0)
    (hd : (rest.length+1≠1 ∧ bp≠1) ∧ (cols≠rest.length+1 ∨ cols≠bp)) :
    busSpramSourcePrefix first rest bp cols next =
      .error "The number of columns in initialisation vector must match the number of values in binary point and number of bits parameter specifications" := by
  unfold busSpramSourcePrefix
  rw [ite_eq_right hf]
  dsimp only
  rw [ite_eq_left hd]
  rfl

/-- On the supported prefix, later failures are propagated without reordering
or replacing the source translation continuation. -/
theorem busSpramSourcePrefix_continue (first : ℕ) (rest : List ℕ) (bp cols : ℕ)
    (next : Unit → Except String (Netlist BSR)) (hf : first≠0)
    (hd : ¬((rest.length+1≠1 ∧ bp≠1) ∧ (cols≠rest.length+1 ∨ cols≠bp))) :
    busSpramSourcePrefix first rest bp cols next=next () := by
  unfold busSpramSourcePrefix
  rw [ite_eq_right hf]
  dsimp only
  rw [ite_eq_right hd]

/-- Source depth comes from the translation output's row count `rtiv`. -/
def busSpramSuffixParams (p : BusSinglePortRamZeroP) (out : BusSpramTranslationOutput) :
    BusSinglePortRamZeroP := {p with depth:=out.rows}

/-- Shape conversion only: the expected column count is explicit, and no
claim is made that a particular numerical translator satisfies it. -/
def busSpramSuffixImage (p : BusSinglePortRamZeroP) (word : ℕ)
    (out : BusSpramTranslationOutput) (hc : out.columns=busSpramZeroCount p word) :
    BusSpramResolvedImage (busSpramSuffixParams p out) word :=
  ⟨fun r i => out.words r ⟨i.val,by simpa [hc,busSpramSuffixParams,busSpramZeroCount,busSpramZeroBits] using i.isLt⟩⟩

/-- The source drawing suffix after the successful terminating layout loop.
`p.lanes` is the source-expanded width/BP vector and `word` the selected width.
The output matrix is bound as structured UserData, not replaced by zeros. -/
def busSpramSourceSuffix (p : BusSinglePortRamZeroP) (word : ℕ)
    (out : BusSpramTranslationOutput) (hc : out.columns=busSpramZeroCount p word) :
    Except String (Netlist BSR) :=
  .ok (busSpramUserDataRaw (busSpramSuffixParams p out) word
    (busSpramSuffixImage p word out hc)).clean

/-- Each source bank binds the matching translated matrix column. -/
theorem busSpramSourceSuffix_column (p : BusSinglePortRamZeroP) (word : ℕ)
    (out : BusSpramTranslationOutput) (hc : out.columns=busSpramZeroCount p word)
    (i : Fin out.columns) (r : Fin out.rows) :
    (busSpramResolvedUserData (busSpramSuffixParams p out) word
      (busSpramSuffixImage p word out hc) i.val).initVector.getD r.val 0 = out.words r i := by
  have hi : i.val<busSpramZeroCount (busSpramSuffixParams p out) word := by
    simpa [hc,busSpramSuffixParams,busSpramZeroCount,busSpramZeroBits] using i.isLt
  rw [busSpramResolvedUserData_entry _ _ _ i.val hi r]
  rfl

/-- Exact child generation after source translation, with real cleanup. -/
theorem busSpramSourceSuffix_generate (p : BusSinglePortRamZeroP) (word : ℕ)
    (out : BusSpramTranslationOutput) (hc : out.columns=busSpramZeroCount p word)
    (hn : 0<out.columns) :
    busSpramSourceSuffix p word out hc =
      .ok (busSpramInitRaw (busSpramSuffixParams p out) word
        (busSpramResolvedInit (busSpramSuffixParams p out) word
          (busSpramSuffixImage p word out hc))) := by
  unfold busSpramSourceSuffix
  rw [busSpramUserDataRaw_eq,busSpramInitRaw_clean]
  have hn' : 0<busSpramZeroCount p word := by omega
  simpa [busSpramSuffixParams,busSpramZeroCount,busSpramZeroBits] using hn'

/-- Actual runner of this successful suffix, retaining optional/type-varying
inputs and the supplied initial memory payload. -/
theorem busSpramSourceSuffix_sem (p : BusSinglePortRamZeroP) (word : ℕ)
    (out : BusSpramTranslationOutput) (hc : out.columns=busSpramZeroCount p word)
    (hn : 0<out.columns) (fuel T : ℕ) (ins : Array BszStream) :
    Netlist.sem fuel (busSpramSourceSuffix p word out hc) ins T =
      busSpramInitOutputs (busSpramSuffixParams p out) word
        (busSpramResolvedInit (busSpramSuffixParams p out) word
          (busSpramSuffixImage p word out hc)) ins T := by
  rw [busSpramSourceSuffix_generate p word out hc hn]
  exact busSpramInitRaw_run _ _ _ _ _

end Casper.Blocks
