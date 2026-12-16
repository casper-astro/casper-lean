import CasperLean.Blocks.InfoBlockModel
import CasperLean.Core.Ports

namespace Casper.InfoBlock

/- Independent interface and observation contracts. No specification below
   calls execute, executeTick, generate, move, display, or genericExport;
   `maskValueString` is only the projection view of the stored `info`. -/
def EmptyInterface (g : SourceGraph) : Prop :=
  g.inputPorts = [] ∧ g.outputPorts = [] ∧ g.children = [] ∧ g.wires = []

def ObservationContract (n : Nat) (result : Except RuntimeError (List (List Unit))) : Prop :=
  result = .ok (List.replicate n [])

/-- Move/display contract. Without '|' in `info`, the move preserves position,
    `info` and its MaskValueString view; with '|', the outcome is the explicit
    Simulink MaskValueString delimiter boundary. Display always shows `info`. -/
def EditorContract (before : EditorState) (outcome : MoveOutcome) (shown : TextDisplay) : Prop :=
  ('|' ∉ before.info.toList →
    ∃ after : EditorState, outcome = .preserved after ∧
      after.position = before.position ∧ after.info = before.info ∧
      maskValueString after = before.info) ∧
  ('|' ∈ before.info.toList → outcome = .delimiterBoundary) ∧
  shown.x = 10 ∧
  shown.y = (before.position.bottom - before.position.top) / 2 ∧ shown.text = before.info

theorem source_interface (info : String) : EmptyInterface (generate info) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Guarded preservation: without the '|' delimiter, MoveFcn leaves the state,
    and hence `info` and its MaskValueString view, unchanged. -/
theorem move_preserves_without_delimiter (s : EditorState) (h : '|' ∉ s.info.toList) :
    move s = .preserved s ∧ maskValueString s = s.info := by
  refine ⟨?_, rfl⟩
  unfold move
  exact if_neg h

/-- An `info` containing '|' is classified as the MaskValueString delimiter boundary. -/
theorem move_delimiter_boundary (s : EditorState) (h : '|' ∈ s.info.toList) :
    move s = .delimiterBoundary := by
  unfold move
  exact if_pos h

theorem editor_complete (s : EditorState) : EditorContract s (move s) (display s) :=
  ⟨fun h => ⟨s, (move_preserves_without_delimiter s h).1, rfl, rfl, rfl⟩,
   move_delimiter_boundary s, rfl, rfl, rfl⟩

theorem configurations_exhaustive (info : String) (position : Position) :
    EmptyInterface (generate info) ∧
    EditorContract ⟨position, info⟩ (move ⟨position, info⟩) (display ⟨position, info⟩) :=
  ⟨source_interface info, editor_complete ⟨position, info⟩⟩

/-- Explicit pipe-containing witness: `"a|b"` reaches the delimiter boundary. -/
theorem move_delimiter_boundary_witness :
    move ⟨defaultPosition, "a|b"⟩ = .delimiterBoundary :=
  move_delimiter_boundary ⟨defaultPosition, "a|b"⟩ (by decide)

/-- The source default text has no '|', so its move is a preservation. -/
theorem default_move_preserved :
    move ⟨defaultPosition, defaultInfo⟩ = .preserved ⟨defaultPosition, defaultInfo⟩ :=
  (move_preserves_without_delimiter ⟨defaultPosition, defaultInfo⟩ (by decide +kernel)).1

theorem empty_tick (g : SourceGraph) (h : EmptyInterface g) : executeTick g = .ok [] := by
  rcases h with ⟨hi, ho, hc, hw⟩
  simp [executeTick, hi, ho, hc, hw]

theorem execute_contract (g : SourceGraph) (h : EmptyInterface g) (n : Nat) :
    ObservationContract n (execute g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ObservationContract] at ih ⊢
    simp only [execute, empty_tick g h, ih, List.replicate_succ]
    rfl

theorem empty_system_complete (info : String) (n : Nat) :
    EmptyInterface (generate info) ∧ ObservationContract n (execute (generate info) n) :=
  ⟨source_interface info, execute_contract _ (source_interface info) n⟩

theorem unbounded_prefix (info : String) (m n : Nat) :
    execute (generate info) (m + n) =
      .ok (List.replicate m [] ++ List.replicate n []) := by
  have h := (empty_system_complete info (m + n)).2
  simp only [ObservationContract] at h
  rw [h]
  congr 1
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, List.replicate_succ, ih]

theorem no_phantom_signal (info : String) (n : Nat) (observations : List (List Unit))
    (h : execute (generate info) n = .ok observations) :
    observations.length = n ∧ ∀ observation ∈ observations, observation = [] := by
  have eq := (empty_system_complete info n).2
  simp only [ObservationContract] at eq
  rw [eq] at h
  cases h
  simp

/-- Repeating a preserving move preserves again. -/
theorem move_idempotent (s t : EditorState) (h : move s = .preserved t) :
    move t = .preserved t := by
  unfold move at h
  by_cases hp : '|' ∈ s.info.toList
  · rw [if_pos hp] at h
    cases h
  · rw [if_neg hp] at h
    cases h
    exact (move_preserves_without_delimiter _ hp).1

theorem default_display_height :
    (display ⟨defaultPosition, defaultInfo⟩).y = (47 : Rat) / 2 := by
  decide +kernel

theorem negative_height_allowed (info : String) :
    (display ⟨⟨0, 3, 0, 1⟩, info⟩).y = (-1 : Rat) := by
  change (1 - 3 : Rat) / 2 = (-1 : Rat)
  decide +kernel

/- Relational run-compression specification: each maximal run of ASCII spaces
   contributes one space; all other characters remain in order. -/
inductive SpaceCollapsed : Bool → List Char → List Char → Prop where
  | nil (previous : Bool) : SpaceCollapsed previous [] []
  | skip {xs ys} : SpaceCollapsed true xs ys → SpaceCollapsed true (' ' :: xs) ys
  | first {xs ys} : SpaceCollapsed true xs ys → SpaceCollapsed false (' ' :: xs) (' ' :: ys)
  | other {previous c xs ys} : c ≠ ' ' → SpaceCollapsed false xs ys →
      SpaceCollapsed previous (c :: xs) (c :: ys)

theorem collapse_correct (previous : Bool) (xs : List Char) :
    SpaceCollapsed previous xs (collapseChars previous xs) := by
  induction xs generalizing previous with
  | nil => exact .nil previous
  | cons c cs ih =>
    by_cases h : c = ' '
    · subst c
      cases previous with
      | false => simpa [collapseChars] using SpaceCollapsed.first (ih true)
      | true => simpa [collapseChars] using SpaceCollapsed.skip (ih true)
    · simpa [collapseChars, h] using SpaceCollapsed.other h (ih false)


/-- Deleting spaces leaves exactly the original ordered sequence of other characters. -/
theorem collapse_preserves_nonspaces (previous : Bool) (xs : List Char) :
    (collapseChars previous xs).filter (fun c => decide (c ≠ ' ')) =
      xs.filter (fun c => decide (c ≠ ' ')) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons c cs ih =>
      by_cases hc : c = ' '
      · subst c
        cases previous <;> simpa [collapseChars] using ih true
      · simpa [collapseChars, hc] using congrArg (List.cons c) (ih false)

/-- Local adjacency invariant, independent of the compression procedure. -/
def SpaceRunNormalized (previous : Bool) : List Char → Prop
  | [] => True
  | c :: cs =>
      (previous = true → c ≠ ' ') ∧
      SpaceRunNormalized (if c = ' ' then true else false) cs

theorem collapse_space_normalized (previous : Bool) (xs : List Char) :
    SpaceRunNormalized previous (collapseChars previous xs) := by
  induction xs generalizing previous with
  | nil => trivial
  | cons c cs ih =>
      by_cases hc : c = ' '
      · subst c
        cases previous with
        | false =>
            change (false = true → (' ' : Char) ≠ ' ') ∧
              SpaceRunNormalized true (collapseChars true cs)
            exact ⟨by simp, ih true⟩
        | true => simpa [collapseChars] using ih true
      · simp only [collapseChars, ite_eq_right hc, SpaceRunNormalized]
        exact ⟨fun _ => hc, by simpa only [ite_eq_right hc] using ih false⟩

theorem normalized_excludes_space_pair (beforePart afterPart : List Char) :
    ∀ previous, ¬ SpaceRunNormalized previous (beforePart ++ ' ' :: ' ' :: afterPart) := by
  induction beforePart with
  | nil =>
      intro previous h
      have hnext : SpaceRunNormalized true (' ' :: afterPart) := h.2
      exact (hnext.1 rfl) rfl
  | cons c cs ih =>
      intro previous h
      exact ih (if c = ' ' then true else false) h.2

/-- No two adjacent spaces remain anywhere in the result. -/
theorem collapse_no_adjacent_spaces (previous : Bool) (xs : List Char) :
    ∀ beforePart afterPart,
      collapseChars previous xs ≠ beforePart ++ ' ' :: ' ' :: afterPart := by
  intro beforePart afterPart heq
  have hnorm := collapse_space_normalized previous xs
  rw [heq] at hnorm
  exact normalized_excludes_space_pair beforePart afterPart previous hnorm

def SelectionContract (original : String) (outcome : EvalOutcome) (selected : String) : Prop :=
  match outcome with
  | .failed => selected = original
  | .formatted count text =>
      ∃ candidate : List Char,
        SpaceCollapsed false (if count > 1 then ("[" ++ text ++ "]").toList else text.toList) candidate ∧
        ((candidate = [] ∨ utf16Chars candidate ≥ 100) → selected = original) ∧
        ((candidate ≠ [] ∧ utf16Chars candidate < 100) → selected = String.ofList candidate)

theorem select_complete (original : String) (outcome : EvalOutcome) :
    SelectionContract original outcome (selectText original outcome) := by
  cases outcome with
  | failed => rfl
  | formatted count text =>
    refine ⟨formattedChars count text, ?_, ?_, ?_⟩
    · by_cases hc : count > 1 <;>
        simpa [formattedChars, bracketText, hc] using
          collapse_correct false (bracketText count text).toList
    · intro h
      simp [selectText, h]
    · rintro ⟨nonempty, short⟩
      simp [selectText, nonempty, Nat.not_le.mpr short]

/-- The resolved source whitespace alphabet, stated without the Boolean adapter. -/
def SourceWhitespace (c : Char) : Prop :=
  c = ' ' ∨ c.toNat = 9 ∨ c.toNat = 10 ∨ c.toNat = 11 ∨
    c.toNat = 12 ∨ c.toNat = 13

def AllWhitespace (text : String) : Prop :=
  ∀ c ∈ text.toList, SourceWhitespace c

/-- Independent preparation partition. Only `.chars` is reachable for
    `casper:info` (`get_param` on an `edit` parameter returns a char array and
    `strtrim` precedes `isnumeric`); the `.numeric` and `.unsupported` cases are
    unreachable for this block and cover only the generic helper's other branches. -/
def PreparationSpec (value : RawValue) (result : Option String) : Prop :=
  match value with
  | .unsupported => result = none
  | .numeric text => result = some text
  | .chars text =>
      (AllWhitespace text ∧ result = some "\"\"") ∨
      (¬ AllWhitespace text ∧ result = some text)

theorem blankChar_contract (c : Char) :
    blankChar c = true ↔ SourceWhitespace c := by
  simp [blankChar, SourceWhitespace, or_assoc]

theorem isBlank_contract (text : String) :
    isBlank text = true ↔ AllWhitespace text := by
  simp [isBlank, AllWhitespace, blankChar_contract]

/-- Every resolved input has the preparation result prescribed over the
    6-character resolved whitespace alphabet (HT, LF, VT, FF, CR, space). -/
theorem preparation_complete (value : RawValue) :
    PreparationSpec value (preparedValue value) := by
  cases value with
  | unsupported => rfl
  | numeric text => rfl
  | chars text =>
      cases hb : isBlank text with
      | false =>
          refine Or.inr ⟨?_, ?_⟩
          · intro hall
            have ht := (isBlank_contract text).mpr hall
            rw [hb] at ht
            cases ht
          · simp [preparedValue, prepareText, hb]
      | true =>
          exact Or.inl ⟨(isBlank_contract text).mp hb,
            by simp [preparedValue, prepareText, hb, blankSentinel]⟩

/-- Independent generic-helper contract, used only outside the literal path. -/
def FallbackContract (r : GenericRequest) (resolve : Resolver)
    (result : Except GenericError (List Metadata)) : Prop :=
  (r.value = .unsupported ∧ result = .error .nonCharValue) ∨
  ∃ prepared selected : String,
    PreparationSpec r.value (some prepared) ∧
    SelectionContract prepared (resolve prepared) selected ∧
    result = .ok [{ block := "info", parentBlock := r.block,
                    parentTag := r.tag, info := selected }]

def GenericContract (r : GenericRequest) (resolve : Resolver)
    (result : Except GenericError (List Metadata)) : Prop :=
  if r.tag = "" then result = .error .emptyTag
  else match r.value with
    | .chars text =>
        if r.tag = sourceTag then
          result = .ok [{ block := "info", parentBlock := r.block,
                          parentTag := sourceTag, info := text }]
        else FallbackContract r resolve result
    | _ => FallbackContract r resolve result

theorem generic_fallback_complete (r : GenericRequest) (resolve : Resolver) :
    FallbackContract r resolve (genericFallback r resolve) := by
  cases hraw : r.value with
  | unsupported => simp [FallbackContract, genericFallback, hraw, preparedValue]
  | chars text =>
      refine Or.inr ⟨prepareText text,
        selectText (prepareText text) (resolve (prepareText text)),
        ?_, select_complete _ _, ?_⟩
      · simpa only [hraw, preparedValue] using preparation_complete (.chars text)
      · simp [genericFallback, hraw, preparedValue, genericMetadata, parameterName]
  | numeric text =>
      refine Or.inr ⟨text, selectText text (resolve text),
        ?_, select_complete _ _, ?_⟩
      · simpa only [hraw, preparedValue] using preparation_complete (.numeric text)
      · simp [genericFallback, hraw, preparedValue, genericMetadata, parameterName]

theorem generic_export_complete (r : GenericRequest) (resolve : Resolver) :
    GenericContract r resolve (genericExport r resolve) := by
  by_cases htag : r.tag = ""
  · simp [GenericContract, genericExport, htag]
  · cases hraw : r.value with
    | unsupported =>
        simpa [GenericContract, genericExport, htag, hraw] using generic_fallback_complete r resolve
    | numeric text =>
        simpa [GenericContract, genericExport, htag, hraw] using generic_fallback_complete r resolve
    | chars text =>
        by_cases info : r.tag = sourceTag
        · simp [GenericContract, genericExport, htag, hraw, info, genericMetadata, parameterName]
        · simpa [GenericContract, genericExport, htag, hraw, info] using generic_fallback_complete r resolve

theorem empty_tag_priority (r : GenericRequest) (resolve : Resolver) (h : r.tag = "") :
    genericExport r resolve = .error .emptyTag := by
  simp [genericExport, h]

theorem unsupported_rejected (block tag : String) (resolve : Resolver) (h : tag ≠ "") :
    genericExport ⟨block, tag, .unsupported⟩ resolve = .error .nonCharValue := by
  simp [genericExport, genericFallback, preparedValue, h]

theorem exporter_configuration_partition (r : GenericRequest) (resolve : Resolver) :
    genericExport r resolve = .error .emptyTag ∨
    genericExport r resolve = .error .nonCharValue ∨
    ∃ m : Metadata, genericExport r resolve = .ok [m] := by
  by_cases htag : r.tag = ""
  · exact Or.inl (by simp [genericExport, htag])
  · cases hraw : r.value with
    | unsupported => exact Or.inr (Or.inl (by simp [genericExport, genericFallback, htag, hraw, preparedValue]))
    | numeric text =>
        exact Or.inr (Or.inr ⟨genericMetadata r (selectText text (resolve text)),
          by simp [genericExport, genericFallback, htag, hraw, preparedValue]⟩)
    | chars text =>
        by_cases info : r.tag = sourceTag
        · exact Or.inr (Or.inr ⟨genericMetadata r text,
            by simp [genericExport, hraw, info, sourceTag]⟩)
        · exact Or.inr (Or.inr ⟨genericMetadata r (selectText (prepareText text) (resolve (prepareText text))),
            by simp [genericExport, genericFallback, htag, hraw, info, preparedValue]⟩)

/-- CASPER-148: every reachable info comment survives, for any evaluator. -/
theorem literal_comment_preserved (block text : String) (resolve : Resolver) :
    genericExport ⟨block, sourceTag, .chars text⟩ resolve =
      .ok [{ block := "info", parentBlock := block, parentTag := sourceTag, info := text }] := by
  simp [genericExport, sourceTag, genericMetadata, parameterName]

theorem resolver_independence (block text : String) (left right : Resolver) :
    genericExport ⟨block, sourceTag, .chars text⟩ left =
      genericExport ⟨block, sourceTag, .chars text⟩ right := by
  rw [literal_comment_preserved, literal_comment_preserved]

theorem productive_metadata (block text : String) (resolve : Resolver) :
    ∃ m : Metadata,
      genericExport ⟨block, sourceTag, .chars text⟩ resolve = .ok [m] ∧
      m.block = "info" ∧ m.parentBlock = block ∧ m.parentTag = sourceTag ∧ m.info = text := by
  exact ⟨⟨"info", block, sourceTag, text⟩, literal_comment_preserved block text resolve,
    rfl, rfl, rfl, rfl⟩

theorem failed_evaluation_preserves (block text : String) :
    genericExport ⟨block, sourceTag, .chars text⟩ (fun _ => .failed) =
      .ok [{ block := "info", parentBlock := block, parentTag := sourceTag, info := text }] :=
  literal_comment_preserved block text _

theorem expression_literal_witness :
    genericExport ⟨"design/note", sourceTag, .chars "1+1"⟩
      (fun _ => .formatted 1 "2") =
    .ok [{ block := "info", parentBlock := "design/note", parentTag := sourceTag, info := "1+1" }] := by
  rfl

theorem blank_comment_preserved (block text : String) (resolve : Resolver)
    (_blank : AllWhitespace text) :
    genericExport ⟨block, sourceTag, .chars text⟩ resolve =
      .ok [{ block := "info", parentBlock := block, parentTag := sourceTag, info := text }] :=
  literal_comment_preserved block text resolve

theorem empty_format_retains (text : String) : selectText text (.formatted 1 "") = text := by
  simp [selectText, formattedChars, bracketText, collapseChars]

theorem vector_format_witness : selectText "source" (.formatted 2 "1  2") = "[1 2]" := by decide

theorem cutoff_99_replaced :
    selectText "source" (.formatted 1 (String.ofList (List.replicate 99 'x'))) =
      String.ofList (List.replicate 99 'x') := by decide

theorem cutoff_100_retained :
    selectText "source" (.formatted 1 (String.ofList (List.replicate 100 'x'))) = "source" := by decide

theorem utf16_supplementary_witness : utf16Chars ['😀'] = 2 := by decide

theorem utf16_count_contract (cs : List Char) :
    utf16Chars cs = (cs.map (fun c => if c.toNat < 65536 then 1 else 2)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [utf16Chars, ih]

theorem select_short_result (original : String) (count : Nat) (text : String)
    (hne : formattedChars count text ≠ []) (hlen : utf16Chars (formattedChars count text) < 100) :
    selectText original (.formatted count text) = String.ofList (formattedChars count text) := by
  simp [selectText, hne, Nat.not_le.mpr hlen]

theorem select_long_result (original : String) (count : Nat) (text : String)
    (hlen : 100 ≤ utf16Chars (formattedChars count text)) :
    selectText original (.formatted count text) = original := by
  simp [selectText, hlen]

theorem direct_and_generic_route_witness :
    loadMetadata ⟨"design/note", sourceTag, "design", "parent", "1+1"⟩ =
      .ok ⟨"design/note", "design", "parent", "1+1"⟩ ∧
    genericExport ⟨"design/note", sourceTag, .chars "1+1"⟩ (fun _ => .formatted 1 "2") =
      .ok [{ block := "info", parentBlock := "design/note", parentTag := sourceTag, info := "1+1" }] := by
  constructor <;> rfl

/-- Generic-helper branch only: `.numeric` is unreachable for `casper:info`,
    so this is not a source-witnessed behavior of the info block. -/
theorem numeric_conversion_is_not_retrimmed :
    genericExport ⟨"design/note", sourceTag, .numeric ""⟩ (fun _ => .failed) =
      .ok [{ block := "info", parentBlock := "design/note", parentTag := sourceTag, info := "" }] := by
  rfl

def commentMetadata (block text : String) : Metadata :=
  ⟨"info", block, sourceTag, text⟩

/-- Complete repaired comment path for arbitrary literal text, geometry, horizon,
evaluator and resolved library trim observation. The table stage may still be
lossy; its exact normalization contract is separate from raw preservation. -/
theorem complete_comment_contract (block text : String) (position : Position)
    (resolve : Resolver) (trim : TrimObservation) (n : Nat) :
    EmptyInterface (generate text) ∧
    EditorContract ⟨position, text⟩ (move ⟨position, text⟩) (display ⟨position, text⟩) ∧
    ObservationContract n (execute (generate text) n) ∧
    genericExport ⟨block, sourceTag, .chars text⟩ resolve = .ok [commentMetadata block text] ∧
    XmlNodeSpec (commentMetadata block text) (xmlNode (commentMetadata block text)) ∧
    TableRowSpecWithTrim trim (commentMetadata block text)
      (tableRowWithTrim trim (commentMetadata block text)) ∧
    writeTableRowWithTrim trim (commentMetadata block text) =
      some (tableRowWithTrim trim (commentMetadata block text)) := by
  exact ⟨source_interface text, editor_complete _,
    (empty_system_complete text n).2, literal_comment_preserved block text resolve,
    xmlNode_contract _, tableRow_with_trim_contract trim _,
    (table_writer_with_trim_contract trim _).1⟩

end Casper.InfoBlock

namespace Casper.InfoBlock.Simulink

def platform : Casper.Simulink.PlatformBlock :=
  ⟨"info_block", "annotation", "Editor placement and display of block information."⟩

theorem contract (s : EditorState) : EditorContract s (move s) (display s) :=
  editor_complete s

end Casper.InfoBlock.Simulink
