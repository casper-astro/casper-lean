/- Actual source architecture/layout loop with an explicit numeric translator.
All width attempts and failures are retained. No numeric translation or zero
initializer identity is asserted. The scalar expansion prefix remains separate;
subsequent proofs specialize to matched positive expanded vectors. -/
import CasperLean.Blocks.BusSinglePortRamSourceSuffix
import Init.Internal.Order.While

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The translator can throw its own exception or return its source status and
resolved output matrix. Nonzero status is handled by the caller's source error. -/
structure BusSpramTranslationReply where
  status : ℤ
  output : BusSpramTranslationOutput

abbrev BusSpramTranslator := ℕ → Except String BusSpramTranslationReply

/-- Literal source escalation, including the fixed point at word width 36. -/
def busSpramNextWord (w : ℕ) : ℕ :=
  if w=1 then 2 else if w=2 then 4 else if w=4 then 9 else if w=9 then 18 else 36

structure BusSpramSourceLoopState where
  word : ℕ
  output : Option BusSpramTranslationOutput

def busSpramSourceColumns (s : BusSpramSourceLoopState) : ℕ :=
  s.output.map (·.columns) |>.getD 0

def busSpramSourceContinue (s : BusSpramSourceLoopState) : Prop :=
  busSpramSourceColumns s=0 ∨ 8192<busSpramSourceColumns s*40
instance (s : BusSpramSourceLoopState) : Decidable (busSpramSourceContinue s) :=
  inferInstanceAs (Decidable (_ = 0 ∨ _ < _))

def busSpramSourceAttempt (s : BusSpramSourceLoopState) : ℕ :=
  if 8192<busSpramSourceColumns s*40 then busSpramNextWord s.word else s.word

/-- Exact while body: test old column count, possibly increase word width,
call translation, reject nonzero status, then update the matrix dimensions. -/
def busSpramSourceLoopBody (translate : BusSpramTranslator) (_ : Unit)
    (s : BusSpramSourceLoopState) : Except String (ForInStep BusSpramSourceLoopState) := do
  if ¬busSpramSourceContinue s then return .done s
  let w := busSpramSourceAttempt s
  let reply ← translate w
  if reply.status≠0 then throw "error translating initialisation matrix"
  return .yield ⟨w,some reply.output⟩

def busSpramSourceLayoutLoop (translate : BusSpramTranslator)
    (s : BusSpramSourceLoopState) : Except String BusSpramSourceLoopState :=
  forIn ({} : Lean.Loop) s (busSpramSourceLoopBody translate)

/-- Source loop starts with ctiv=0 and the exact architecture-selected width. -/
def busSpramSourceLayout (depth : ℕ) (optimization : String)
    (translate : BusSpramTranslator) : Except String BusSpramSourceLoopState :=
  busSpramSourceLayoutLoop translate ⟨busSpramInitialWordSize depth optimization,none⟩

theorem busSpramSourceLoop_unfold (translate : BusSpramTranslator) (s : BusSpramSourceLoopState) :
    busSpramSourceLayoutLoop translate s = (do
      match ← busSpramSourceLoopBody translate () s with
      | .done result => pure result
      | .yield next => busSpramSourceLayoutLoop translate next) := by
  unfold busSpramSourceLayoutLoop
  change Lean.Loop.forIn {} s (busSpramSourceLoopBody translate) = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  apply bind_congr
  intro step
  cases step <;> rfl

/-- A complete local execution trace, including every callback attempt and its
result. It does not replace the actual loop; the following theorem proves the
loop equation for every finite trace. -/
inductive BusSpramSourceLoopTrace (translate : BusSpramTranslator) :
    BusSpramSourceLoopState → Except String BusSpramSourceLoopState → Prop
  | done (s) (h : ¬busSpramSourceContinue s) :
      BusSpramSourceLoopTrace translate s (.ok s)
  | callbackError (s) (hc : busSpramSourceContinue s) (e)
      (he : translate (busSpramSourceAttempt s)=.error e) :
      BusSpramSourceLoopTrace translate s (.error e)
  | statusError (s) (hc : busSpramSourceContinue s) (reply)
      (he : translate (busSpramSourceAttempt s)=.ok reply) (hs : reply.status≠0) :
      BusSpramSourceLoopTrace translate s (.error "error translating initialisation matrix")
  | next (s) (hc : busSpramSourceContinue s) (reply)
      (he : translate (busSpramSourceAttempt s)=.ok reply) (hs : reply.status=0)
      (result) (tail : BusSpramSourceLoopTrace translate
        ⟨busSpramSourceAttempt s,some reply.output⟩ result) :
      BusSpramSourceLoopTrace translate s result

/-- Finite source traces execute through the actual unbounded while loop. -/
theorem BusSpramSourceLoopTrace.actual {translate : BusSpramTranslator}
    {s : BusSpramSourceLoopState} {result : Except String BusSpramSourceLoopState}
    (h : BusSpramSourceLoopTrace translate s result) :
    busSpramSourceLayoutLoop translate s=result := by
  induction h with
  | done s hc =>
    rw [busSpramSourceLoop_unfold]
    simp [busSpramSourceLoopBody,hc]
    rfl
  | callbackError s hc e he =>
    rw [busSpramSourceLoop_unfold]
    simp [busSpramSourceLoopBody,hc,he,bind,Except.bind]
  | statusError s hc reply he hs =>
    rw [busSpramSourceLoop_unfold]
    simp [busSpramSourceLoopBody,hc,he,hs,bind,Except.bind]
    rfl
  | next s hc reply he hs result tail ih =>
    rw [busSpramSourceLoop_unfold]
    simp only [busSpramSourceLoopBody,hc,not_true_eq_false,↓reduceIte,he,hs,
      ne_eq,bind,Except.bind]
    exact ih

/-- Every successful complete trace has passed the source nonempty/capacity
condition. Earlier failed attempts cannot disappear from the trace. -/
theorem BusSpramSourceLoopTrace.accepted {translate : BusSpramTranslator}
    {s final : BusSpramSourceLoopState}
    (h : BusSpramSourceLoopTrace translate s (.ok final)) :
    0<busSpramSourceColumns final ∧ busSpramSourceColumns final*40≤8192 := by
  generalize hr : Except.ok final = result at h
  induction h with
  | done s hc => cases Except.ok.inj hr; unfold busSpramSourceContinue at hc; omega
  | callbackError s hc e he => cases hr
  | statusError s hc reply he hs => cases hr
  | next s hc reply he hs result tail ih => exact ih hr

/-- The matched-vector translator shape obligation. Numeric values and rows
remain unrestricted, and callback errors/nonzero statuses are not excluded. -/
def BusSpramTranslatorShape (translate : BusSpramTranslator) (bits : ℕ) : Prop :=
  ∀ w ∈ [1,2,4,9,18,36], ∀ reply, translate w=.ok reply → reply.status=0 →
    reply.output.columns=busSpramBankCount bits w

private theorem next_mem (w : ℕ) : busSpramNextWord w ∈ [1,2,4,9,18,36] := by
  unfold busSpramNextWord
  split_ifs <;> simp

private theorem attempt_mem (s : BusSpramSourceLoopState)
    (h : s.word∈[1,2,4,9,18,36]) : busSpramSourceAttempt s∈[1,2,4,9,18,36] := by
  unfold busSpramSourceAttempt
  split_ifs
  · exact next_mem _
  · exact h

private theorem next_progress (w : ℕ) (hw : w∈[1,2,4,9,18,36]) (hn : w≠36) :
    w<busSpramNextWord w ∧ busSpramNextWord w≤36 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [busSpramNextWord] at *

/-- Every supported positive-width source layout has a finite execution. The
proof uses the actual word escalation, not an iteration budget. -/
theorem busSpramSourceLoop_terminates (translate : BusSpramTranslator) (bits : ℕ)
    (hb : 0<bits) (hcap : bits≤7344) (hshape : BusSpramTranslatorShape translate bits)
    (s : BusSpramSourceLoopState) (hw : s.word∈[1,2,4,9,18,36]) :
    ∃ result, BusSpramSourceLoopTrace translate s result := by
  by_cases hc : busSpramSourceContinue s
  · cases he : translate (busSpramSourceAttempt s) with
    | error e => exact ⟨_,.callbackError s hc e he⟩
    | ok reply =>
      by_cases hs : reply.status=0
      · let u : BusSpramSourceLoopState := ⟨busSpramSourceAttempt s,some reply.output⟩
        by_cases hu : busSpramSourceContinue u
        · have ham := attempt_mem s hw
          have ha : 0<busSpramSourceAttempt s := by simp only [List.mem_cons,List.not_mem_nil,or_false] at ham; omega
          have hcols := hshape _ ham reply he hs
          have hpos := busSpramBankCount_positive bits _ hb ha
          have htall : 8192<reply.output.columns*40 := by
            simpa [busSpramSourceContinue,busSpramSourceColumns,u,hcols,
              Nat.ne_of_gt hpos] using hu
          have hn : busSpramSourceAttempt s≠36 := by
            intro hh
            rw [hh] at hcols
            unfold busSpramBankCount at hcols
            omega
          have hp := next_progress _ ham hn
          have hum : u.word∈[1,2,4,9,18,36] := ham
          have hmeasure : 36-busSpramSourceAttempt u < 36-busSpramSourceAttempt s := by
            have hueq : busSpramSourceAttempt u=busSpramNextWord (busSpramSourceAttempt s) := by
              simp only [busSpramSourceAttempt,busSpramSourceColumns,u,Option.map_some,
                Option.getD_some,htall,↓reduceIte]
            rw [hueq]
            omega
          obtain ⟨result,hr⟩ := busSpramSourceLoop_terminates translate bits hb hcap hshape u hum
          exact ⟨result,.next s hc reply he hs result hr⟩
        · exact ⟨_,.next s hc reply he hs _ (.done u hu)⟩
      · exact ⟨_,.statusError s hc reply he hs⟩
  · exact ⟨_,.done s hc⟩
termination_by 36-busSpramSourceAttempt s

/-- Shape and selected-width invariants of a complete successful trace. -/
theorem BusSpramSourceLoopTrace.shape {translate : BusSpramTranslator} (bits : ℕ)
    (hshape : BusSpramTranslatorShape translate bits)
    {s final : BusSpramSourceLoopState}
    (h : BusSpramSourceLoopTrace translate s (.ok final))
    (hw : s.word∈[1,2,4,9,18,36])
    (hs : ∀ out, s.output=some out → out.columns=busSpramBankCount bits s.word) :
    final.word∈[1,2,4,9,18,36] ∧
      ∀ out, final.output=some out → out.columns=busSpramBankCount bits final.word := by
  generalize hr : Except.ok final = result at h
  induction h with
  | done s hc => cases Except.ok.inj hr; exact ⟨hw,hs⟩
  | callbackError s hc e he => cases hr
  | statusError s hc reply he he0 => cases hr
  | next s hc reply he he0 result tail ih =>
    apply ih (attempt_mem s hw) _ hr
    intro out hout
    cases Option.some.inj hout
    exact hshape _ (attempt_mem s hw) reply he he0

/-- A successful actual supported loop returns a nonempty accepted matrix,
the selected legal word width, and exactly the callback's column shape. -/
theorem busSpramSourceLayout_success (depth bits : ℕ) (optimization : String)
    (translate : BusSpramTranslator) (hb : 0<bits) (hcap : bits≤7344)
    (hshape : BusSpramTranslatorShape translate bits) (final : BusSpramSourceLoopState)
    (h : busSpramSourceLayout depth optimization translate=.ok final) :
    ∃ out, final.output=some out ∧ final.word∈[1,2,4,9,18,36] ∧
      out.columns=busSpramBankCount bits final.word ∧
      0<out.columns ∧ out.columns*40≤8192 := by
  obtain ⟨result,hr⟩ := busSpramSourceLoop_terminates translate bits hb hcap hshape
    ⟨busSpramInitialWordSize depth optimization,none⟩
    (busSpramInitialWordSize_mem depth optimization)
  have he : result=.ok final := hr.actual.symm.trans h
  subst result
  have ha := hr.accepted
  have hv := hr.shape bits hshape (busSpramInitialWordSize_mem depth optimization)
    (by simp)
  cases hout : final.output with
  | none => simp [busSpramSourceColumns,hout] at ha
  | some out =>
    refine ⟨out,rfl,hv.1,hv.2 out hout,?_⟩
    simpa [busSpramSourceColumns,hout] using ha

end Casper.Blocks
