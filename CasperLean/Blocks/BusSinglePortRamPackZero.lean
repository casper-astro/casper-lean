/- Zero preservation of the actual resolved-integer source packing loop.
The original Float-to-uint64 zero conversion is not asserted. The final
bank-aware numerical resolver must explicitly preserve zero. -/
import CasperLean.Blocks.BusSinglePortRamPackLayoutSuccess

namespace Casper.Blocks

private structure ZeroState {rows : ℕ} (s : BusSpramPackState rows) : Prop where
  word : s.word=(fun _=>0)
  raw : s.raw=(fun _=>0)
  columns : s.columns=Array.replicate s.columns.size (fun _=>0)

private theorem left_zero (n : ℕ) : busSpramPackLeft 0 n=0 := by simp [busSpramPackLeft]
private theorem right_zero (n : ℕ) : busSpramPackRight 0 n=0 := by simp [busSpramPackRight]
private theorem add_zero : busSpramPackAdd 0 0=0 := by norm_num [busSpramPackAdd]

private theorem store_zero {α : Type} (a : Array α) (z : α)
    (h : a=Array.replicate a.size z) (i : ℕ) :
    a.set! i z=Array.replicate a.size z := by
  calc
    a.set! i z=(Array.replicate a.size z).set! i z := congrArg (fun a => a.set! i z) h
    _=Array.replicate a.size z := by simp [Array.set!]

private theorem full_zero {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (s out : BusSpramPackState rows) (hz : ZeroState s)
    (h : busSpramPackFull width mask s=.ok out) : ZeroState out := by
  unfold busSpramPackFull at h
  cases hm : mask (width-s.bits) with
  | error e => simp [hm,bind,Except.bind] at h
  | ok m =>
    simp only [hm,bind,Except.bind] at h
    split at h
    · cases hm' : mask (s.rawBits-(width-s.bits)) with
      | error e => simp [hm'] at h
      | ok m' =>
        simp only [hm',pure,Except.pure,Except.ok.injEq] at h
        subst out
        refine ⟨rfl,?_,?_⟩
        · simp [hz.raw,right_zero]
        · simp only [hz.word,hz.raw,UInt64.zero_and,left_zero,add_zero,Array.size_set!]
          exact store_zero _ _ hz.columns _
    · simp only [pure,Except.pure,Except.ok.injEq] at h
      subst out
      refine ⟨rfl,hz.raw,?_⟩
      simp only [hz.word,hz.raw,UInt64.zero_and,left_zero,add_zero,Array.size_set!]
      exact store_zero _ _ hz.columns _

private theorem partial_zero {rows : ℕ} (width : ℕ)
    (s : BusSpramPackState rows) (hz : ZeroState s) : ZeroState (busSpramPackPartial width s) := by
  unfold busSpramPackPartial
  split
  · refine ⟨?_,hz.raw,hz.columns⟩
    simp [hz.word,hz.raw,left_zero,add_zero]
  · exact hz

private theorem advance_zero {rows : ℕ} (width : ℕ) (mask : BusSpramPackMask)
    (s out : BusSpramPackState rows) (hz : ZeroState s)
    (h : busSpramPackAdvance width mask s=.ok out) : ZeroState out := by
  unfold busSpramPackAdvance at h
  split at h
  · cases he : busSpramPackFull width mask s with
    | error e => simp [he,bind,Except.bind] at h
    | ok u =>
      simp only [he,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
      subst out
      exact partial_zero width u (full_zero width mask s u hz he)
  · simp only [bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
    subst out
    exact partial_zero width s hz

private theorem while_zero {rows : ℕ} (width count total : ℕ) (mask : BusSpramPackMask)
    (s out : BusSpramPackState rows) (hs : BusSpramPackInvariant width count s)
    (hb : busSpramPackUsed width s ≤ total) (hc : total ≤ count*width)
    (hz : ZeroState s) (h : busSpramPackWhile width mask s=.ok out) : ZeroState out := by
  by_cases hr : s.rawBits=0
  · rw [busSpramPackWhile_unfold] at h
    simp [busSpramPackBody,hr] at h
    cases h
    exact hz
  · rw [busSpramPackWhile_unfold] at h
    cases he : busSpramPackAdvance width mask s with
    | error e => simp [busSpramPackBody,hr,he,bind,Except.bind] at h
    | ok u =>
      simp only [busSpramPackBody,hr,↓reduceIte,he,bind,Except.bind,pure,Except.pure] at h
      obtain ⟨hi,hu,hlt⟩ := busSpramPackAdvance_spec width count total mask s u hs hb hc (by omega) he
      exact while_zero width count total mask u out hi (by rw [hu]; exact hb) hc
        (advance_zero width mask s u hz he) h
termination_by s.rawBits

private theorem columns_zero {rows : ℕ} (width count total : ℕ) (mask : BusSpramPackMask)
    (inputs : List (ℕ × BusSpramPackColumn rows)) (hzinputs : ∀ input∈inputs, input.2=(fun _=>0))
    (s out : BusSpramPackState rows) (hs : BusSpramPackInvariant width count s)
    (hr : s.rawBits=0) (hb : busSpramPackUsed width s+(inputs.map Prod.fst).sum ≤ total)
    (hc : total ≤ count*width) (hz : ZeroState s)
    (h : busSpramPackColumns width mask inputs s=.ok out) : ZeroState out := by
  induction inputs generalizing s with
  | nil => simp [busSpramPackColumns] at h; cases h; exact hz
  | cons input inputs ih =>
    let u : BusSpramPackState rows := {s with raw:=input.2,rawBits:=input.1}
    have hu : BusSpramPackInvariant width count u := ⟨hs.bits_lt,hs.columns_size,hs.writes_lt⟩
    have hzu : ZeroState u := ⟨hz.word,hzinputs input (by simp),hz.columns⟩
    have hused : busSpramPackUsed width u=busSpramPackUsed width s+input.1 := by
      simp [busSpramPackUsed,u,hr]
    have hb' : busSpramPackUsed width u+(inputs.map Prod.fst).sum ≤ total := by
      simpa [List.map_cons,List.sum_cons,hused,Nat.add_assoc] using hb
    change (do let v ← busSpramPackWhile width mask u
               busSpramPackColumns width mask inputs v)=.ok out at h
    cases he : busSpramPackWhile width mask u with
    | error e => simp [he,bind,Except.bind] at h
    | ok v =>
      simp only [he,bind,Except.bind] at h
      obtain ⟨hi,hv,hrv⟩ := busSpramPackWhile_spec width count total mask u v hu (by omega) hc he
      exact ih (by intro input hm; exact hzinputs input (by simp [hm])) v hi hrv
        (by rw [hv]; exact hb') (while_zero width count total mask u v hu (by omega) hc hzu he) h

private theorem flush_zero {rows : ℕ} (s : BusSpramPackState rows) (hz : ZeroState s) :
    ZeroState (busSpramPackFlush s) := by
  unfold busSpramPackFlush
  split
  · refine ⟨hz.word,hz.raw,?_⟩
    simp only [hz.word,Array.size_set!]
    exact store_zero _ _ hz.columns _
  · exact hz

/-- Every stored bank word is exactly uint64 zero when every resolved source
column is zero. Mask contents are unrestricted; their failures are preserved. -/
theorem busSpramPack_zero {rows : ℕ} (width : ℕ) (hw : 0<width)
    (mask : BusSpramPackMask) (inputs : List (ℕ × BusSpramPackColumn rows))
    (hz : ∀ input∈inputs, input.2=(fun _=>0))
    (out : BusSpramPackState rows) (h : busSpramPack width mask inputs=.ok out) :
    out.columns=Array.replicate out.columns.size (fun _=>0) := by
  let total := (inputs.map Prod.fst).sum
  let count := busSpramBankCount total width
  let s : BusSpramPackState rows := ⟨0,0,fun _=>0,fun _=>0,0,Array.replicate count (fun _=>0),[]⟩
  have hs : BusSpramPackInvariant width count s := ⟨hw,by simp [s],by simp [s]⟩
  have hzs : ZeroState s := ⟨rfl,rfl,by simp [s]⟩
  change (do let v ← busSpramPackColumns width mask inputs.reverse s
             pure (busSpramPackFlush v))=.ok out at h
  cases he : busSpramPackColumns width mask inputs.reverse s with
  | error e => simp [he,bind,Except.bind] at h
  | ok v =>
    simp only [he,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
    subst out
    exact (flush_zero v (columns_zero width count total mask inputs.reverse
      (by simpa using hz) s v hs rfl (by simp [busSpramPackUsed,s,total])
      (busSpramPack_capacity total width hw) hzs he)).columns

/-- Successful source translation of resolved zero columns has a zero payload,
provided the final uint64→double/Xilinx interpretation preserves zero. -/
theorem busSpramPackTranslator_zero (rows : ℕ) (widths : List ℕ) (binPoints : List ℤ)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (hv : toUnsigned ()=.ok (fun _ _=>0))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve)
    (hzresolve : ∀ w r b, resolve w r b 0=0) (width : ℕ) (hw : 0<width)
    (reply : BusSpramTranslationReply)
    (h : busSpramPackTranslator rows widths binPoints toUnsigned mask resolve width=.ok reply) :
    ∀ r b, reply.output.words r b=0 := by
  unfold busSpramPackTranslator at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [hv,bind,Except.bind] at h
      cases hp : busSpramPack width mask (busSpramPackInputs rows widths (fun _ _=>0)) with
      | error e => simp [hp] at h
      | ok s =>
        simp only [hp,pure,Except.pure,Except.ok.injEq] at h
        subst reply
        have hzinputs : ∀ input∈busSpramPackInputs rows widths (fun _ _=>0), input.2=(fun _=>0) := by
          simp [busSpramPackInputs,List.mem_ofFn]
        have hs := busSpramPack_zero width hw mask _ hzinputs s hp
        intro r b
        change resolve width r.val b.val (s.columns[b] r)=0
        have hcol : s.columns[b]=(fun _=>0) := by
          have he := congrArg (fun a => a[b.val]!) hs
          simpa [show b.val<s.columns.size from b.isLt] using he
        rw [hcol]
        exact hzresolve _ _ _

private theorem trace_zero {translate : BusSpramTranslator}
    (hz : ∀ w∈[1,2,4,9,18,36], ∀ reply, translate w=.ok reply → ∀ r b, reply.output.words r b=0)
    {s final : BusSpramSourceLoopState} (trace : BusSpramSourceLoopTrace translate s (.ok final))
    (hw : s.word∈[1,2,4,9,18,36])
    (hs : ∀ out, s.output=some out → ∀ r b, out.words r b=0) :
    ∀ out, final.output=some out → ∀ r b, out.words r b=0 := by
  generalize he : Except.ok final=result at trace
  induction trace with
  | done s hc => cases Except.ok.inj he; exact hs
  | callbackError s hc e herr => cases he
  | statusError s hc reply hr hstatus => cases he
  | next s hc reply hr hstatus result tail ih =>
    have hm : busSpramSourceAttempt s∈[1,2,4,9,18,36] := by
      unfold busSpramSourceAttempt
      split
      · unfold busSpramNextWord; split_ifs <;> simp
      · exact hw
    apply ih hm _ he
    intro out hout
    cases Option.some.inj hout
    exact hz _ hm reply hr

/-- Every attempted translation preserves the resolved zero payload, so the
accepted source matrix is zero regardless of how many bank widths were tried. -/
theorem busSpramPackLayout_zero (depth rows : ℕ) (optimization : String)
    (widths : List ℕ) (binPoints : List ℤ) (hb : 0<widths.sum) (hcap : widths.sum ≤ 7344)
    (toUnsigned : Unit → Except String (BusSpramResolvedColumns rows widths.length))
    (hv : toUnsigned ()=.ok (fun _ _=>0))
    (mask : BusSpramPackMask) (resolve : BusSpramPackResolve)
    (hzresolve : ∀ w r b, resolve w r b 0=0)
    (final : BusSpramSourceLoopState)
    (h : busSpramSourceLayout depth optimization
      (busSpramPackTranslator rows widths binPoints toUnsigned mask resolve)=.ok final) :
    ∀ r b, (busSpramSourceFinalOutput final).words r b=0 := by
  let translate := busSpramPackTranslator rows widths binPoints toUnsigned mask resolve
  have hshape := busSpramPackTranslator_shape rows widths binPoints toUnsigned mask resolve
  obtain ⟨result,trace⟩ := busSpramSourceLoop_terminates translate widths.sum hb hcap hshape
    ⟨busSpramInitialWordSize depth optimization,none⟩ (busSpramInitialWordSize_mem depth optimization)
  have he : result=.ok final := trace.actual.symm.trans h
  subst result
  exact trace_zero (by
    intro w hw reply hr
    have hp : 0<w := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hw; omega
    exact busSpramPackTranslator_zero rows widths binPoints toUnsigned hv mask resolve hzresolve w hp reply hr)
    trace (busSpramInitialWordSize_mem depth optimization) (by simp) _
    (busSpramSourceFinalOutput_spec depth widths.sum optimization translate hb hcap hshape final h).1

end Casper.Blocks
