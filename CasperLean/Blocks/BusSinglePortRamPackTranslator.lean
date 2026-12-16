/- Matched-vector doubles2unsigned frontend around the proved packing loop.
Float quantization and uint64 conversion are a fallible resolved-column callback;
Float-created masks are a separate fallible callback. Final bank-aware word
resolution explicitly represents uint64→double→Xilinx interpretation. None of
these numerical boundaries is replaced by a zero or Float identity. -/
import CasperLean.Blocks.BusSinglePortRamPackShape

namespace Casper.Blocks

abbrev BusSpramResolvedColumns (rows cols : ℕ) := Fin rows → Fin cols → UInt64

/-- Explicit final numerical interpretation, parameterized by selected maximum
bank width, original row, and packed bank index. The resolver may capture the
source widths to interpret a leading short bank. -/
abbrev BusSpramPackResolve := ℕ → ℕ → ℕ → UInt64 → ℕ

/-- Pair each original width with its resolved uint64 input column. -/
def busSpramPackInputs (rows : ℕ) (widths : List ℕ)
    (values : BusSpramResolvedColumns rows widths.length) :
    List (ℕ × BusSpramPackColumn rows) :=
  List.ofFn (fun i : Fin widths.length => (widths[i],fun r => values r i))

/-- Real packed words supplied to the explicit final numerical interpreter. -/
def busSpramPackOutput {rows : ℕ} (width : ℕ) (resolve : BusSpramPackResolve)
    (s : BusSpramPackState rows) : BusSpramTranslationOutput :=
  ⟨rows,s.columns.size,fun r i => resolve width r.val i.val (s.columns[i] r)⟩

/-- Source error ordering for matched explicit vectors: check width/BP length,
then maximum bank width, then resolve Float columns, then run the actual packing
loops. The source success status is zero. Scalar broadcasting is not asserted. -/
def busSpramPackTranslator (rows : ℕ) (widths : List ℕ) (binPoints : List ℤ)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve) : BusSpramTranslator := fun width =>
  if widths.length≠binPoints.length then
    .error "Number of bits and binary point vectors must be the same dimensions"
  else if 64<width then
    .error "We can't generate a bit width greater than 64 bits"
  else do
    let values ← toUnsigned ()
    let s ← busSpramPack width mask (busSpramPackInputs rows widths values)
    return ⟨0,busSpramPackOutput width resolve s⟩

theorem busSpramPackInputs_widths (rows : ℕ) (widths : List ℕ)
    (values : BusSpramResolvedColumns rows widths.length) :
    (busSpramPackInputs rows widths values).map Prod.fst=widths := by
  simp only [busSpramPackInputs,List.map_ofFn]
  change List.ofFn (fun i : Fin widths.length => widths[i])=widths
  exact List.ofFn_getElem

/-- Source dimension failure comes before the width guard and both callbacks. -/
theorem busSpramPackTranslator_dimensions (rows : ℕ) (widths : List ℕ) (binPoints : List ℤ)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve) (width : ℕ)
    (h : widths.length≠binPoints.length) :
    busSpramPackTranslator rows widths binPoints toUnsigned mask resolve width=
      .error "Number of bits and binary point vectors must be the same dimensions" := by
  simp [busSpramPackTranslator,h]

/-- The >64 source error precedes Float-column and mask resolution. -/
theorem busSpramPackTranslator_width (rows : ℕ) (widths : List ℕ) (binPoints : List ℤ)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve) (width : ℕ)
    (h : widths.length=binPoints.length) (hw : 64<width) :
    busSpramPackTranslator rows widths binPoints toUnsigned mask resolve width=
      .error "We can't generate a bit width greater than 64 bits" := by
  simp [busSpramPackTranslator,h,hw]

/-- Every actual successful translation returns exactly the original rows and
ceiling-sized columns. This uses real packing/write invariants, not a shape
assumption on the final translator callback. -/
theorem busSpramPackTranslator_success (rows : ℕ) (widths : List ℕ) (binPoints : List ℤ)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve) (width : ℕ) (hw : 0<width)
    (reply : BusSpramTranslationReply)
    (h : busSpramPackTranslator rows widths binPoints toUnsigned mask resolve width=.ok reply) :
    reply.status=0 ∧ reply.output.rows=rows ∧
      reply.output.columns=busSpramBankCount widths.sum width := by
  unfold busSpramPackTranslator at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hv : toUnsigned () with
      | error e => simp [hv,bind,Except.bind] at h
      | ok values =>
        simp only [hv,bind,Except.bind] at h
        cases hp : busSpramPack width mask (busSpramPackInputs rows widths values) with
        | error e => simp [hp] at h
        | ok s =>
          simp only [hp,pure,Except.pure,Except.ok.injEq] at h
          subst reply
          refine ⟨rfl,rfl,?_⟩
          have hc := busSpramPack_columns width hw mask _ s hp
          simpa [busSpramPackOutput,busSpramPackInputs_widths] using hc

/-- The complete resolved source translator discharges the layout callback's
column-shape premise, retaining all possible earlier numeric failures. -/
theorem busSpramPackTranslator_shape (rows : ℕ) (widths : List ℕ) (binPoints : List ℤ)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve) :
    BusSpramTranslatorShape (busSpramPackTranslator rows widths binPoints toUnsigned mask resolve)
      widths.sum := by
  intro width hm reply h _
  have hw : 0<width := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hm; omega
  exact (busSpramPackTranslator_success rows widths binPoints toUnsigned mask resolve width hw reply h).2.2

/-- An explicitly resolved successful column conversion and packing execution
returns those same packed words, with no zeroing or numerical reinterpretation
except the caller-supplied final source word resolver. -/
theorem busSpramPackTranslator_value (rows : ℕ) (widths : List ℕ) (binPoints : List ℤ)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve) (width : ℕ)
    (hd : widths.length=binPoints.length) (hw : width ≤ 64)
    (values : BusSpramResolvedColumns rows widths.length)
    (hv : toUnsigned ()=.ok values) (s : BusSpramPackState rows)
    (hp : busSpramPack width mask (busSpramPackInputs rows widths values)=.ok s) :
    busSpramPackTranslator rows widths binPoints toUnsigned mask resolve width=
      .ok ⟨0,busSpramPackOutput width resolve s⟩ := by
  simp only [busSpramPackTranslator,hd,ne_eq,not_true_eq_false,↓reduceIte,
    show ¬64<width by omega,hv,bind,Except.bind,hp,pure,Except.pure]

/-- Resolved Float-column errors are propagated before any packing masks. -/
theorem busSpramPackTranslator_unsigned_error (rows : ℕ) (widths : List ℕ) (binPoints : List ℤ)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve) (width : ℕ)
    (hd : widths.length=binPoints.length) (hw : width ≤ 64) (e : String)
    (he : toUnsigned ()=.error e) :
    busSpramPackTranslator rows widths binPoints toUnsigned mask resolve width=.error e := by
  simp only [busSpramPackTranslator,hd,ne_eq,not_true_eq_false,↓reduceIte,
    show ¬64<width by omega,he,bind,Except.bind]

end Casper.Blocks
