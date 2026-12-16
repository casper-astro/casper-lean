import Std

/-!
Text primitives for the pinned info block.  Strings are resolved Lean character
sequences.  MATLAB character arrays, regular expression execution, DOM encoding,
and file formatting are separate correspondence boundaries.
-/
namespace Casper.InfoBlock

def metadataSlash : Char := '/'
def metadataLF : Char := '\n'
def metadataSpace : Char := ' '
def metadataBackslash : Char := '\\'
def metadataUnderscore : Char := '_'

@[simp] theorem metadataLF_ne_space : metadataLF ≠ metadataSpace := by decide
@[simp] theorem metadataSpace_ne_lf : metadataSpace ≠ metadataLF := by decide

/-- Search for the first slash, retaining its entire following suffix. -/
def firstSlashTail : List Char → Option (List Char)
  | [] => none
  | c :: cs => if c = metadataSlash then some cs else firstSlashTail cs

theorem firstSlashTail_none_iff (xs : List Char) :
    firstSlashTail xs = none ↔ metadataSlash ∉ xs := by
  induction xs with
  | nil => simp [firstSlashTail]
  | cons c cs ih =>
      by_cases hc : c = metadataSlash
      · subst c
        simp [firstSlashTail]
      · simp [firstSlashTail, hc, Ne.symm hc, ih]

theorem firstSlashTail_some_decomposition (xs ys : List Char) :
    firstSlashTail xs = some ys →
      ∃ beforePart, xs = beforePart ++ metadataSlash :: ys ∧ metadataSlash ∉ beforePart := by
  induction xs with
  | nil => simp [firstSlashTail]
  | cons c cs ih =>
      intro h
      by_cases hc : c = metadataSlash
      · subst c
        have hcs : cs = ys := by simpa [firstSlashTail] using h
        subst ys
        exact ⟨[], by simp, by simp⟩
      · have hs : firstSlashTail cs = some ys := by
          simpa [firstSlashTail, hc] using h
        obtain ⟨beforePart, hp, hn⟩ := ih hs
        refine ⟨c :: beforePart, ?_, ?_⟩
        · simp [hp]
        · simp [hc, Ne.symm hc, hn]

/-- Remove the system component only when a slash is present. -/
def stripSystemChars (xs : List Char) : List Char :=
  match firstSlashTail xs with
  | none => xs
  | some rest => rest

/-- A public decomposition contract, independent of the executable search. -/
def FirstComponentSpec (source result : List Char) : Prop :=
  (metadataSlash ∉ source ∧ result = source) ∨
  ∃ beforePart suffix,
    source = beforePart ++ metadataSlash :: suffix ∧
    metadataSlash ∉ beforePart ∧ result = suffix

theorem stripSystemChars_contract (xs : List Char) :
    FirstComponentSpec xs (stripSystemChars xs) := by
  cases h : firstSlashTail xs with
  | none =>
      exact Or.inl ⟨(firstSlashTail_none_iff xs).mp h,
        by simp [stripSystemChars, h]⟩
  | some ys =>
      obtain ⟨beforePart, hp, hn⟩ := firstSlashTail_some_decomposition xs ys h
      exact Or.inr ⟨beforePart, ys, hp, hn, by simp [stripSystemChars, h]⟩

/-- Retain the suffix following the final slash. -/
def leafChars : List Char → List Char
  | [] => []
  | c :: cs =>
      if metadataSlash ∈ cs then leafChars cs
      else if c = metadataSlash then cs else c :: cs

theorem leafChars_no_slash (xs : List Char) : metadataSlash ∉ leafChars xs := by
  induction xs with
  | nil => simp [leafChars]
  | cons c cs ih =>
      by_cases hcs : metadataSlash ∈ cs
      · simpa [leafChars, hcs] using ih
      · by_cases hc : c = metadataSlash
        · simpa [leafChars, hcs, hc] using hcs
        · simp [leafChars, hcs, hc, Ne.symm hc]

theorem leafChars_decomposition (xs : List Char) :
    leafChars xs = xs ∨ ∃ beforePart, xs = beforePart ++ metadataSlash :: leafChars xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
      by_cases hcs : metadataSlash ∈ cs
      · rcases ih with heq | ⟨beforePart, hp⟩
        · have hn : metadataSlash ∉ cs := by
            simpa [heq] using leafChars_no_slash cs
          exact False.elim (hn hcs)
        · refine Or.inr ⟨c :: beforePart, ?_⟩
          simpa only [leafChars, if_pos hcs, List.cons_append] using
            congrArg (List.cons c) hp
      · by_cases hc : c = metadataSlash
        · subst c
          exact Or.inr ⟨[], by simp [leafChars, hcs]⟩
        · exact Or.inl (by simp [leafChars, hcs, hc])

/-- The final component is a slash-free suffix, or the whole slash-free name. -/
def LeafComponentSpec (source result : List Char) : Prop :=
  metadataSlash ∉ result ∧
    (result = source ∨ ∃ beforePart, source = beforePart ++ metadataSlash :: result)

theorem leafChars_contract (xs : List Char) :
    LeafComponentSpec xs (leafChars xs) :=
  ⟨leafChars_no_slash xs, leafChars_decomposition xs⟩

def stripSystem (source : String) : String :=
  String.ofList (stripSystemChars source.toList)

def leafName (source : String) : String :=
  String.ofList (leafChars source.toList)

theorem stripSystem_contract (source : String) :
    FirstComponentSpec source.toList (stripSystem source).toList := by
  simpa [stripSystem] using stripSystemChars_contract source.toList

theorem leafName_contract (source : String) :
    LeafComponentSpec source.toList (leafName source).toList := by
  simpa [leafName] using leafChars_contract source.toList

def metadataCR : Char := Char.ofNat 13

def metadataTab : Char := Char.ofNat 9

def metadataNUL : Char := Char.ofNat 0

def metadataQuote : Char := Char.ofNat 34

/-- Single-character arm of the repaired record-delimiter regular expression. -/
def tableSourceMap (c : Char) : Char :=
  if c = metadataLF ∨ c = metadataCR ∨ c = metadataTab ∨ c = metadataNUL
  then metadataSpace else c

/-- The CRLF alternative is first: a pair contributes exactly one space. -/
def normalizeTableChars : List Char → List Char
  | [] => []
  | [c] => [tableSourceMap c]
  | c :: next :: rest =>
      if c = metadataCR ∧ next = metadataLF then metadataSpace :: normalizeTableChars rest
      else tableSourceMap c :: normalizeTableChars (next :: rest)

def TableRecordCharSpec (source result : Char) : Prop :=
  (result = metadataSpace ∧
    (source = metadataLF ∨ source = metadataCR ∨ source = metadataTab ∨ source = metadataNUL)) ∨
  (result = source ∧ source ≠ metadataLF ∧ source ≠ metadataCR ∧
    source ≠ metadataTab ∧ source ≠ metadataNUL)

/-- Independent left-to-right relation with a prioritized two-character rule. -/
inductive TableRecordNormalized : List Char → List Char → Prop where
  | nil : TableRecordNormalized [] []
  | crlf {source result} : TableRecordNormalized source result →
      TableRecordNormalized (metadataCR :: metadataLF :: source) (metadataSpace :: result)
  | single {c normalized source result} :
      ¬ (c = metadataCR ∧ source.head? = some metadataLF) →
      TableRecordCharSpec c normalized → TableRecordNormalized source result →
      TableRecordNormalized (c :: source) (normalized :: result)

theorem table_source_map_contract (c : Char) : TableRecordCharSpec c (tableSourceMap c) := by
  by_cases h : c = metadataLF ∨ c = metadataCR ∨ c = metadataTab ∨ c = metadataNUL
  · exact Or.inl ⟨by simp [tableSourceMap, h], h⟩
  · simp only [not_or] at h
    exact Or.inr ⟨by simp [tableSourceMap, h], h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem normalize_table_contract : (source : List Char) →
    TableRecordNormalized source (normalizeTableChars source) := by
  intro source
  have aux : ∀ n (s : List Char), s.length ≤ n →
      TableRecordNormalized s (normalizeTableChars s) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      cases s with
      | nil => exact .nil
      | cons _ _ => simp at hs
    | succ n ih =>
      intro s hs
      match s with
      | [] => exact .nil
      | [c] => exact .single (by simp) (table_source_map_contract c) .nil
      | c :: next :: rest =>
        by_cases hp : c = metadataCR ∧ next = metadataLF
        · rcases hp with ⟨rfl, rfl⟩
          simpa [normalizeTableChars] using
            TableRecordNormalized.crlf (ih rest (by simp at hs; omega))
        · simpa [normalizeTableChars, hp] using
            TableRecordNormalized.single (by simpa using hp) (table_source_map_contract c)
              (ih (next :: rest) (by simp at hs; omega))
  exact aux source.length source (Nat.le_refl _)

def RecordSafeChar (c : Char) : Prop :=
  c ≠ metadataLF ∧ c ≠ metadataCR ∧ c ≠ metadataTab ∧ c ≠ metadataNUL

def RecordSafe (text : List Char) : Prop := ∀ c ∈ text, RecordSafeChar c

theorem record_safe_cons (c : Char) (text : List Char) :
    RecordSafe (c :: text) ↔ RecordSafeChar c ∧ RecordSafe text := by
  simp [RecordSafe]

theorem table_record_char_safe (source result : Char)
    (h : TableRecordCharSpec source result) : RecordSafeChar result := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, h⟩
  · unfold RecordSafeChar
    decide
  · exact h

theorem normalized_record_safe {source result : List Char}
    (h : TableRecordNormalized source result) : RecordSafe result := by
  induction h with
  | nil => simp [RecordSafe]
  | crlf _ ih => exact (record_safe_cons _ _).mpr ⟨by unfold RecordSafeChar; decide, ih⟩
  | single _ step _ ih => exact (record_safe_cons _ _).mpr ⟨table_record_char_safe _ _ step, ih⟩

/-- The repaired space escape has one backslash followed by one underscore. -/
def tableSpaceEscape (c : Char) : List Char :=
  if c = metadataSpace then [metadataBackslash, metadataUnderscore] else [c]

/-- Pointwise normalization and escaping, used only after the CRLF pass. -/
def tableCharSpec (c : Char) : List Char :=
  if c = metadataLF ∨ c = metadataCR ∨ c = metadataTab ∨ c = metadataNUL ∨ c = metadataSpace
  then [metadataBackslash, metadataUnderscore] else [c]

theorem table_char_contract (c : Char) :
    tableSpaceEscape (tableSourceMap c) = tableCharSpec c := by
  by_cases hd : c = metadataLF ∨ c = metadataCR ∨ c = metadataTab ∨ c = metadataNUL
  · rcases hd with rfl | rfl | rfl | rfl <;> rfl
  · have hd' := hd
    simp only [not_or] at hd'
    by_cases hs : c = metadataSpace <;>
      simp [tableSourceMap, tableSpaceEscape, tableCharSpec, hd, hd'.1,
        hd'.2.1, hd'.2.2.1, hd'.2.2.2, hs]

theorem table_char_no_lf (c : Char) : metadataLF ∉ tableCharSpec c := by
  by_cases h : c = metadataLF ∨ c = metadataCR ∨ c = metadataTab ∨ c = metadataNUL ∨ c = metadataSpace
  · simp only [tableCharSpec, if_pos h]
    decide
  · simp only [tableCharSpec, if_neg h, List.mem_singleton]
    exact fun heq => h (Or.inl heq.symm)

inductive TableSpaceEscaped : List Char → List Char → Prop where
  | nil : TableSpaceEscaped [] []
  | space {source result} : TableSpaceEscaped source result →
      TableSpaceEscaped (metadataSpace :: source) (metadataBackslash :: metadataUnderscore :: result)
  | other {c source result} : c ≠ metadataSpace → TableSpaceEscaped source result →
      TableSpaceEscaped (c :: source) (c :: result)

theorem table_escape_contract (source : List Char) :
    TableSpaceEscaped source (source.flatMap tableSpaceEscape) := by
  induction source with
  | nil => exact .nil
  | cons c rest ih =>
      by_cases h : c = metadataSpace
      · subst c
        simpa [tableSpaceEscape] using TableSpaceEscaped.space ih
      · simpa [tableSpaceEscape, h] using TableSpaceEscaped.other h ih

theorem table_escape_safe {source result : List Char}
    (escaped : TableSpaceEscaped source result) (safe : RecordSafe source) : RecordSafe result := by
  induction escaped with
  | nil => simp [RecordSafe]
  | space _ ih =>
      have tail := (record_safe_cons _ _).mp safe
      apply (record_safe_cons _ _).mpr
      exact ⟨by unfold RecordSafeChar; decide,
        (record_safe_cons _ _).mpr ⟨by unfold RecordSafeChar; decide, ih tail.2⟩⟩
  | other _ _ ih =>
      have fields := (record_safe_cons _ _).mp safe
      exact (record_safe_cons _ _).mpr ⟨fields.1, ih fields.2⟩

/-- MATLAB's external strtrim-empty observation, applied after normalization. -/
abbrev TrimObservation := List Char → Bool

/-- Six-ASCII-whitespace adapter; full Unicode trimming uses TrimObservation. -/
def tableBlankChar (c : Char) : Bool :=
  c == metadataSpace || c.toNat == 9 || c.toNat == 10 ||
    c.toNat == 11 || c.toNat == 12 || c.toNat == 13

def tableTrimEmpty (text : List Char) : Bool := text.all tableBlankChar

def tableBlank (trim : TrimObservation) (text : List Char) : Bool :=
  text.isEmpty || trim text

def tableBlankPlaceholder : List Char := [metadataQuote, metadataQuote]

def encodeTableCharsWithTrim (trim : TrimObservation) (source : List Char) : List Char :=
  let normalized := normalizeTableChars source
  if tableBlank trim normalized then tableBlankPlaceholder
  else normalized.flatMap tableSpaceEscape

def encodeTableChars (source : List Char) : List Char :=
  encodeTableCharsWithTrim tableTrimEmpty source

def TableFieldSpecWithTrim (trim : TrimObservation) (source result : List Char) : Prop :=
  ∃ normalized,
    TableRecordNormalized source normalized ∧
    (((normalized = [] ∨ trim normalized = true) ∧ result = [metadataQuote, metadataQuote]) ∨
     (normalized ≠ [] ∧ trim normalized = false ∧ TableSpaceEscaped normalized result))

def TableFieldSpec (source result : List Char) : Prop :=
  TableFieldSpecWithTrim tableTrimEmpty source result

theorem table_blank_contract (trim : TrimObservation) (text : List Char) :
    tableBlank trim text = true ↔ text = [] ∨ trim text = true := by
  simp [tableBlank]

theorem table_encoding_with_trim_contract (trim : TrimObservation) (source : List Char) :
    TableFieldSpecWithTrim trim source (encodeTableCharsWithTrim trim source) := by
  refine ⟨normalizeTableChars source, normalize_table_contract source, ?_⟩
  by_cases hb : tableBlank trim (normalizeTableChars source) = true
  · exact Or.inl ⟨(table_blank_contract _ _).mp hb,
      by simp [encodeTableCharsWithTrim, hb, tableBlankPlaceholder]⟩
  · have neg : ¬ (normalizeTableChars source = [] ∨ trim (normalizeTableChars source) = true) := by
      simpa only [← table_blank_contract] using hb
    simp only [not_or, Bool.not_eq_true] at neg
    exact Or.inr ⟨neg.1, neg.2,
      by simpa [encodeTableCharsWithTrim, hb] using table_escape_contract (normalizeTableChars source)⟩

theorem table_encoding_contract (source : List Char) :
    TableFieldSpec source (encodeTableChars source) :=
  table_encoding_with_trim_contract tableTrimEmpty source

theorem table_encoding_with_trim_safe (trim : TrimObservation) (source : List Char) :
    RecordSafe (encodeTableCharsWithTrim trim source) := by
  rcases table_encoding_with_trim_contract trim source with ⟨normalized, hnorm, h⟩
  rcases h with ⟨_, hblank⟩ | ⟨_, _, hescape⟩
  · rw [hblank]
    simp [RecordSafe, RecordSafeChar, metadataQuote, metadataLF, metadataCR, metadataTab, metadataNUL]
  · exact table_escape_safe hescape (normalized_record_safe hnorm)

theorem table_encoding_no_lf (source : List Char) : metadataLF ∉ encodeTableChars source := by
  intro h
  exact (table_encoding_with_trim_safe tableTrimEmpty source metadataLF h).1 rfl

theorem table_encoding_no_record_delimiters (trim : TrimObservation) (source : List Char) :
    metadataLF ∉ encodeTableCharsWithTrim trim source ∧
    metadataCR ∉ encodeTableCharsWithTrim trim source ∧
    metadataTab ∉ encodeTableCharsWithTrim trim source ∧
    metadataNUL ∉ encodeTableCharsWithTrim trim source := by
  have hs := table_encoding_with_trim_safe trim source
  exact ⟨fun h => (hs _ h).1 rfl, fun h => (hs _ h).2.1 rfl,
    fun h => (hs _ h).2.2.1 rfl, fun h => (hs _ h).2.2.2 rfl⟩

theorem table_escape_length (source : List Char) :
    source.length ≤ (source.flatMap tableSpaceEscape).length := by
  induction source with
  | nil => simp
  | cons c rest ih =>
      simp only [List.flatMap_cons, List.length_cons, List.length_append]
      have hc : 0 < (tableSpaceEscape c).length := by
        by_cases h : c = metadataSpace <;> simp [tableSpaceEscape, h]
      omega

theorem table_encoding_nonempty (trim : TrimObservation) (source : List Char) :
    0 < (encodeTableCharsWithTrim trim source).length := by
  unfold encodeTableCharsWithTrim
  dsimp only
  split
  · decide
  · rename_i hn
    have hne : normalizeTableChars source ≠ [] := by
      intro hz
      simp [tableBlank, hz] at hn
    have positive := (List.length_pos_iff).mpr hne
    have longer := table_escape_length (normalizeTableChars source)
    omega

/-- Retained text helper; the repaired table terminator is now unconditional. -/
def lastIsLF : List Char → Bool
  | [] => false
  | c :: cs => if cs = [] then c == metadataLF else lastIsLF cs

theorem lastIsLF_eq_false (source : List Char) :
    metadataLF ∉ source → lastIsLF source = false := by
  induction source with
  | nil => intro _; rfl
  | cons c cs ih =>
      intro h
      have hc : c ≠ metadataLF := by
        intro heq
        exact h (by simp [heq])
      have hcs : metadataLF ∉ cs := by
        intro hm
        exact h (List.mem_cons_of_mem c hm)
      by_cases hz : cs = []
      · simp [lastIsLF, hz, hc]
      · simp [lastIsLF, hz, ih hcs]

def tableSuffix (_encoded : List Char) : List Char := [metadataLF]

theorem table_suffix_contract (source : List Char) :
    tableSuffix (encodeTableChars source) = [metadataLF] := rfl

def tableValue (source : String) : String := String.ofList (encodeTableChars source.toList)

theorem tableValue_contract (source : String) :
    TableFieldSpec source.toList (tableValue source).toList := by
  simpa [tableValue] using table_encoding_contract source.toList

theorem crlf_one_space_witness :
    normalizeTableChars ['a', metadataCR, metadataLF, 'b'] = ['a', metadataSpace, 'b'] := by decide

theorem blank_table_field_witness :
    encodeTableChars [] = tableBlankPlaceholder ∧
    encodeTableChars [metadataNUL, metadataTab, metadataCR, metadataLF] = tableBlankPlaceholder := by
  decide

theorem embedded_vertical_whitespace_witness :
    encodeTableChars ['a', Char.ofNat 11, Char.ofNat 12, 'b'] = ['a', Char.ofNat 11, Char.ofNat 12, 'b'] := by
  decide

theorem path_boundary_witness :
    stripSystem "" = "" ∧ stripSystem "system" = "system" ∧
    stripSystem "/leaf" = "leaf" ∧ stripSystem "system/" = "" ∧
    stripSystem "system//leaf" = "/leaf" ∧
    leafName "system/sub/leaf" = "leaf" ∧ leafName "system/sub/" = "" := by
  decide

theorem table_space_linefeed_collision :
    tableValue "a b" = tableValue "a\nb" := by
  decide

end Casper.InfoBlock
