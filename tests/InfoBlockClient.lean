import CasperLean.Candidates

namespace Casper.InfoBlock.PublicClient

example (info : String) (position : Position) :=
  configurations_exhaustive info position

example (info : String) (n : Nat) :
    EmptyInterface (generate info) ∧ ObservationContract n (execute (generate info) n) :=
  empty_system_complete info n

example (s : EditorState) : EditorContract s (move s) (display s) := editor_complete s

example (s : EditorState) (h : '|' ∉ s.info.toList) :
    move s = .preserved s ∧ maskValueString s = s.info :=
  move_preserves_without_delimiter s h

example : move ⟨defaultPosition, "a|b"⟩ = .delimiterBoundary := move_delimiter_boundary_witness

example (input : MetadataConstructorInput) :
    MetadataConstructorSpec input (constructMetadata input) := constructMetadata_contract input

example (s : MetadataLoadInput) (tag : s.tag = "casper:info") := direct_metadata_complete s tag

example (m : Metadata) : XmlNodeSpec m (xmlNode m) := xmlNode_contract m

example (m : Metadata) : TableRowSpec m (tableRow m) := tableRow_contract m

example (value : RawValue) : PreparationSpec value (preparedValue value) :=
  preparation_complete value

example (r : GenericRequest) (resolve : Resolver) :
    GenericContract r resolve (genericExport r resolve) := generic_export_complete r resolve

example (block text : String) (resolve : Resolver) := productive_metadata block text resolve

example : ∃ left right : Metadata,
    left.info ≠ right.info ∧ tableRow left = tableRow right ∧ xmlNode left ≠ xmlNode right :=
  metadata_transport_counterexample

example : selectText "source" (.formatted 1 (String.ofList (List.replicate 100 'x'))) = "source" :=
  cutoff_100_retained

example (block text : String) (resolve : Resolver) :
    genericExport ⟨block, sourceTag, .chars text⟩ resolve =
      .ok [{ block := "info", parentBlock := block, parentTag := sourceTag, info := text }] :=
  literal_comment_preserved block text resolve

example (trim : TrimObservation) (m : Metadata) :
    TableRowSpecWithTrim trim m (tableRowWithTrim trim m) := tableRow_with_trim_contract trim m

example (block text : String) (position : Position) (resolve : Resolver)
    (trim : TrimObservation) (n : Nat) :=
  complete_comment_contract block text position resolve trim n

end Casper.InfoBlock.PublicClient
