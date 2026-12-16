/- Successful source packing retains its allocated matrix shape and safe writes. -/
import CasperLean.Blocks.BusSinglePortRamPackLoop

namespace Casper.Blocks

/-- The source ceiling allocation holds all declared input bits. -/
theorem busSpramPack_capacity (total width : ℕ) (hw : 0<width) :
    total ≤ busSpramBankCount total width*width := by
  have hm := Nat.mod_lt (total+width-1) hw
  have he := Nat.mod_add_div (total+width-1) width
  rw [Nat.mul_comm width] at he
  unfold busSpramBankCount
  omega

/-- All writes by the actual reverse-column packing while loops, including
the final partial store, stay inside the original ceiling-sized allocation.
Rows are preserved by the column-vector type, independently of numeric values. -/
theorem busSpramPack_spec {rows : ℕ} (width : ℕ) (hw : 0<width)
    (mask : BusSpramPackMask) (inputs : List (ℕ × BusSpramPackColumn rows))
    (out : BusSpramPackState rows) (h : busSpramPack width mask inputs=.ok out) :
    BusSpramPackInvariant width (busSpramBankCount (inputs.map Prod.fst).sum width) out ∧
      out.rawBits=0 ∧ busSpramPackUsed width out=(inputs.map Prod.fst).sum := by
  let total := (inputs.map Prod.fst).sum
  let count := busSpramBankCount total width
  let s : BusSpramPackState rows := ⟨0,0,fun _=>0,fun _=>0,0,Array.replicate count (fun _=>0),[]⟩
  have hs : BusSpramPackInvariant width count s := ⟨hw,by simp [s],by simp [s]⟩
  have hu : busSpramPackUsed width s=0 := by simp [s,busSpramPackUsed]
  have htotal : (inputs.reverse.map Prod.fst).sum=total := by simp [total]
  change (do let v ← busSpramPackColumns width mask inputs.reverse s
             pure (busSpramPackFlush v))=.ok out at h
  cases hv : busSpramPackColumns width mask inputs.reverse s with
  | error e => simp [hv,bind,Except.bind] at h
  | ok v =>
    simp only [hv,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
    subst out
    obtain ⟨hi,hr,he⟩ := busSpramPackColumns_spec width count total mask inputs.reverse s v hs rfl
      (by rw [hu,htotal]; omega) (busSpramPack_capacity total width hw) hv
    have hev : busSpramPackUsed width v=total := by simpa [hu,htotal] using he
    refine ⟨busSpramPackFlush_spec width count total v hi (by omega)
      (busSpramPack_capacity total width hw),?_,?_⟩
    · simp only [busSpramPackFlush]
      split <;> exact hr
    · simp only [busSpramPackFlush]
      split <;> exact hev

/-- Matrix columns are exactly the allocated `ceil(sum(n_bits)/word)` count. -/
theorem busSpramPack_columns {rows : ℕ} (width : ℕ) (hw : 0<width)
    (mask : BusSpramPackMask) (inputs : List (ℕ × BusSpramPackColumn rows))
    (out : BusSpramPackState rows) (h : busSpramPack width mask inputs=.ok out) :
    out.columns.size=busSpramBankCount (inputs.map Prod.fst).sum width :=
  (busSpramPack_spec width hw mask inputs out h).1.columns_size

/-- No set operation in the recorded source execution needs MATLAB's implicit
array extension, and no natural-subtraction underflow is used as a destination. -/
theorem busSpramPack_writes {rows : ℕ} (width : ℕ) (hw : 0<width)
    (mask : BusSpramPackMask) (inputs : List (ℕ × BusSpramPackColumn rows))
    (out : BusSpramPackState rows) (h : busSpramPack width mask inputs=.ok out) :
    ∀ i∈out.writes, i<busSpramBankCount (inputs.map Prod.fst).sum width :=
  (busSpramPack_spec width hw mask inputs out h).1.writes_lt

/-- The complete bit budget occupies exactly the allocated number of full
and, if needed, final partial words. -/
theorem busSpramPack_completed_count {rows : ℕ} (width : ℕ) (hw : 0<width)
    (mask : BusSpramPackMask) (inputs : List (ℕ × BusSpramPackColumn rows))
    (out : BusSpramPackState rows) (h : busSpramPack width mask inputs=.ok out) :
    out.wordCount+(if out.bits=0 then 0 else 1)=
      busSpramBankCount (inputs.map Prod.fst).sum width := by
  obtain ⟨hi,hr,he⟩ := busSpramPack_spec width hw mask inputs out h
  have hb := hi.bits_lt
  unfold busSpramPackUsed at he
  rw [hr,Nat.add_zero] at he
  unfold busSpramBankCount
  rw [← he]
  symm
  apply (Nat.div_eq_iff hw).2
  by_cases hz : out.bits=0
  · simp only [hz,↓reduceIte,Nat.add_zero]
    constructor <;> omega
  · simp only [hz,↓reduceIte]
    constructor <;> simp only [Nat.add_mul,Nat.one_mul] <;> omega

end Casper.Blocks
