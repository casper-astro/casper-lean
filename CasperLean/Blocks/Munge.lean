/-
  `casper_library_flow_control/munge` (`casper_library/munge_init.m`).

  What the init script draws, for divisions of non-zero width `ws` (most significant first)
  and an output order `ord`:

    din -> Reinterpret(Unsigned) -> bus_expand -> bus_create -> Reinterpret(arith_type_out) -> dout

  * `bus_expand` output port `p` (1-based) is a `Slice` of `ws[p-1]` bits at offset
    `(ws.take (p-1)).sum` below the MSB (`bus_expand_init.m`: `bit1 = -acc_bits`, port
    number = loop index `p`). By `sliceMSB_eq_field` that is `field ws x (p-1)`.
  * `bus_create` is a `Concat` whose input `i` is driven by `split/(ord[i]+1)`
    (`munge_init.m`: `add_line(blk, ['split/', num2str(output_order_mod(div)+1)], ['join/', num2str(div)])`).
  * The `Reinterpret` blocks change the type, never the bits.

  So the output word is `concat` of the selected fields, and **output field `i` (from the MSB)
  is input field `ord[i]`** (`munge_field`).

  The init script also removes zero-width divisions before drawing (`orderMod`). That
  bookkeeping agrees with the intended result in the example with one zero-width division,
  but can be wrong with two (`orderMod_counterexample`).
-/
import CasperLean.Core.Bits

namespace Casper.Munge

/-- `bus_expand`: the fields of `x`, most significant first. -/
def busExpand (ws : List ℕ) (x : ℕ) : List ℕ := (List.range ws.length).map (field ws x)

-- [B2] Each output position selects the input field named by the corresponding `ord` entry.
/-- The word the drawn `munge` outputs. -/
def out (ws ord : List ℕ) (x : ℕ) : ℕ := concat (ord.map fun j => (field ws x j, ws.getD j 0))

/-- Widths of the output fields. -/
def outWidths (ws ord : List ℕ) : List ℕ := ord.map fun j => ws.getD j 0

/-- Element `p` (0-based) is the `Slice` drawn for `bus_expand` port `p + 1`. -/
theorem busExpand_slice (ws : List ℕ) (x p : ℕ) (hp : p < ws.length) :
    (busExpand ws x)[p]'(by simpa [busExpand] using hp) =
      sliceMSB ws.sum (ws.take p).sum (ws.getD p 0) x := by
  simp only [busExpand, List.getElem_map, List.getElem_range]
  exact (sliceMSB_eq_field ws x p).symm

/-- **munge contract.** Output field `i`, counted from the MSB, is input field `ord[i]`. -/
theorem munge_field (ws ord : List ℕ) (x i : ℕ) (hi : i < ord.length) :
    field (outWidths ws ord) (out ws ord x) i = field ws x (ord[i]'hi) := by
  have hfits : Fits (ord.map fun j => (field ws x j, ws.getD j 0)) := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    exact field_lt ws x j
  have hw : outWidths ws ord = (ord.map fun j => (field ws x j, ws.getD j 0)).map Prod.snd := by
    simp [outWidths, Function.comp_def]
  rw [hw, out, field_concat _ hfits i (by simpa using hi)]
  simp

/-- The output is exactly as wide as the selected fields. -/
theorem out_lt (ws ord : List ℕ) (x : ℕ) : out ws ord x < 2 ^ (outWidths ws ord).sum := by
  have := concat_lt (ord.map fun j => (field ws x j, ws.getD j 0)) (by
    intro p hp; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp; exact field_lt ws x j)
  simpa [out, outWidths, Function.comp_def] using this

/-! ### The RFSoC sample-order fix (`fe_munge` in feng4el)

The RFDC packs 8 samples of 16 bits per clock, earliest sample in the least significant bits.
`fe_munge` uses `div_size = 16` (8 equal divisions) and `order = [7 6 5 4 3 2 1 0]`, and
`busx` (a `bus_expand` with 8 outputs of 16 bits) follows it. -/

/-- RFDC sample `k` of a 128-bit AXI-stream word: earliest sample (`k = 0`) in the LSBs. -/
def rfdcSample (x k : ℕ) : ℕ := x / 2 ^ (16 * k) % 2 ^ 16

def feWs : List ℕ := List.replicate 8 16
def feOrd : List ℕ := [7, 6, 5, 4, 3, 2, 1, 0]

/-- **After `fe_munge`, `busx` port `p+1` carries RFDC sample `p`**: earliest sample first, as
the PFB expects. -/
theorem fe_munge_busx (x p : ℕ) (hp : p < 8) :
    field (outWidths feWs feOrd) (out feWs feOrd x) p = rfdcSample x p := by
  rw [munge_field _ _ _ _ (by simpa [feOrd] using hp)]
  interval_cases p <;> simp [feWs, feOrd, field, rfdcSample]

/-! ### The init script's zero-width bookkeeping, transcribed

`munge_init.m` lines "adjust output_order based on zeros found in div_size":
```
zero_i = find(div_size == 0);
output_order_mod = output_order;
for n = 1:length(zero_i),
  indices = find(output_order >= (zero_i(n) - 1));
  if ~isempty(indices), output_order_mod(indices) = output_order_mod(indices) - 1; end
end
for m = 1:length(zero_i),
  indices = find(output_order == (zero_i(m)-1));
  output_order_mod(indices) = [];
end
```
Indices are 0-based here. `find` on `output_order` is evaluated on the *original* vector, but
the deletion acts on `output_order_mod`, which is already shorter after the first deletion.
MATLAB's `x(idx) = []` errors if an index exceeds `numel(x)`: that is `none`. -/

/-- Positions (0-based) where `p` holds. -/
def findIdx (l : List ℤ) (p : ℤ → Bool) : List ℕ :=
  ((List.range l.length).filter fun i => p (l.getD i 0))

/-- MATLAB `x(idx) = []`. -/
def deleteAt (l : List ℤ) (idx : List ℕ) : Option (List ℤ) :=
  if idx.all (· < l.length) then
    some ((List.range l.length).filterMap fun i => if i ∈ idx then none else l[i]?)
  else none

-- [B4] `orderMod` is the transcription; `intended` below states the comparison behavior.
/-- The transcribed bookkeeping: zero-width divisions are `zs` (0-based positions). -/
def orderMod (zs : List ℕ) (ord : List ℤ) : Option (List ℤ) :=
  let dec := zs.foldl (fun m z => (List.range m.length).map fun i =>
      if ord.getD i 0 ≥ z then m.getD i 0 - 1 else m.getD i 0) ord
  zs.foldlM (fun m z => deleteAt m (findIdx ord (· == (z : ℤ)))) dec

/-- What it should produce: drop the zero-width divisions and renumber the rest. -/
def intended (zs : List ℕ) (ord : List ℤ) : List ℤ :=
  (ord.filter fun o => (o.toNat ∉ zs)).map fun o => o - ((zs.filter (· < o.toNat)).length : ℤ)

/-- With one zero-width division (the default `div_size = [32 0 16 16]`, `order = [3 0 1 2]`)
the bookkeeping is right. -/
example : orderMod [1] [3, 0, 1, 2] = some (intended [1] [3, 0, 1, 2]) := by decide

/-- **Bug.** With two zero-width divisions it silently mis-wires: `div_size = [0 8 0 8]`,
`order = [0 1 2 3]` should give the two 8-bit fields in order, `[0, 1]`, but the drawing
connects the first field twice. -/
theorem orderMod_counterexample :
    orderMod [0, 2] [0, 1, 2, 3] = some [0, 0] ∧ intended [0, 2] [0, 1, 2, 3] = [0, 1] := by
  decide

/-- Another silent mis-wire: `order = [0 2 2 3]` should select field 1 once; the drawing selects
field 0. Confirmed in MATLAB R2021a: `join` input 1 is driven
by `split/1`, as for the previous case (`join <- [0 0]`). -/
example : orderMod [0, 2] [0, 2, 2, 3] = some [0] ∧ intended [0, 2] [0, 2, 2, 3] = [1] := by decide

/-- And in other cases it fails outright (MATLAB deletion index out of range). -/
example : orderMod [0, 1] [0, 2, 1] = none := by decide

end Casper.Munge
