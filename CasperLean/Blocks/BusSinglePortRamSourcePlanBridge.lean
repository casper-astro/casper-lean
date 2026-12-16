/- The actual source architecture loop selects the same first accepted bank
width as the existing finite source planner. Payload and numeric errors remain
unrestricted; this theorem applies only to a genuinely successful loop. -/
import CasperLean.Blocks.BusSinglePortRamSourceGenerate

namespace Casper.Blocks

private def search (bits word : ℕ) : Option ℕ :=
  ([1,2,4,9,18,36].filter (fun w => word≤w)).find? fun w => busSpramBankCount bits w*40≤8192

private theorem search_good (bits word : ℕ) (hw : word∈[1,2,4,9,18,36])
    (hc : busSpramBankCount bits word*40≤8192) : search bits word=some word := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [search,hc]

private theorem search_bad (bits word : ℕ) (hw : word∈[1,2,4,9,18,36])
    (hc : ¬busSpramBankCount bits word*40≤8192) :
    search bits word=search bits (busSpramNextWord word) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [search,busSpramNextWord,hc]

private theorem trace_plan {translate : BusSpramTranslator} (bits : ℕ)
    (hshape : BusSpramTranslatorShape translate bits)
    {s final : BusSpramSourceLoopState} (trace : BusSpramSourceLoopTrace translate s (.ok final))
    (hw : s.word∈[1,2,4,9,18,36])
    (hs : ∀ out, s.output=some out → out.columns=busSpramBankCount bits s.word) :
    search bits s.word=some final.word := by
  generalize he : Except.ok final=result at trace
  induction trace with
  | done s hc =>
    have hsf := Except.ok.inj he
    subst final
    have hcols : busSpramSourceColumns s=busSpramBankCount bits s.word := by
      cases ho : s.output with
      | none => simp [busSpramSourceContinue,busSpramSourceColumns,ho] at hc
      | some out => simpa [busSpramSourceColumns,ho] using hs out ho
    apply search_good bits s.word hw
    unfold busSpramSourceContinue at hc
    rw [hcols] at hc
    omega
  | callbackError s hc e herr => cases he
  | statusError s hc reply hr hstatus => cases he
  | next s hc reply hr hstatus result tail ih =>
    have hm : busSpramSourceAttempt s∈[1,2,4,9,18,36] := by
      unfold busSpramSourceAttempt
      split
      · unfold busSpramNextWord; split_ifs <;> simp
      · exact hw
    have hnext := ih hm (by
      intro out hout
      cases Option.some.inj hout
      exact hshape _ hm reply hr hstatus) he
    have heq : search bits s.word=search bits (busSpramSourceAttempt s) := by
      unfold busSpramSourceAttempt
      split
      · rename_i htall
        apply search_bad bits s.word hw
        cases ho : s.output with
        | none => simp [busSpramSourceColumns,ho] at htall
        | some out =>
          have hs' := hs out ho
          simp only [busSpramSourceColumns,ho,Option.map_some,Option.getD_some,hs'] at htall
          omega
      · rfl
    exact heq.trans hnext

/-- Exact successful source-loop/finite-planner correspondence. No callback
success or value is invented, and no failed attempt is skipped. -/
theorem busSpramSourceLayout_selected (depth bits : ℕ) (optimization : String)
    (translate : BusSpramTranslator) (hb : 0<bits) (hcap : bits≤7344)
    (hshape : BusSpramTranslatorShape translate bits) (final : BusSpramSourceLoopState)
    (h : busSpramSourceLayout depth optimization translate=.ok final) :
    busSpramWordSize? depth bits optimization=some final.word := by
  obtain ⟨result,trace⟩ := busSpramSourceLoop_terminates translate bits hb hcap hshape
    ⟨busSpramInitialWordSize depth optimization,none⟩ (busSpramInitialWordSize_mem depth optimization)
  have he : result=.ok final := trace.actual.symm.trans h
  subst result
  exact trace_plan bits hshape trace (busSpramInitialWordSize_mem depth optimization) (by simp)

end Casper.Blocks
