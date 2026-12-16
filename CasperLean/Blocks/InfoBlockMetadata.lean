import CasperLean.Blocks.InfoBlockText

/-!
Direct metadata behavior of pinned design_info.InfoBlock, on resolved text
properties.  The zero-argument object is kept distinct from a four-field object
whose fields happen to be empty.  The modeled table has actual separators and a fixed literal writer. MATLAB
DOM serialization, file IO and bitstream storage remain external boundaries.
-/
namespace Casper.InfoBlock

structure Metadata where
  block : String
  parentBlock : String
  parentTag : String
  info : String
  deriving Repr, DecidableEq

structure MetadataLoadInput where
  block : String
  tag : String
  parentBlock : String
  parentTag : String
  info : String
  deriving Repr, DecidableEq

inductive MetadataError where
  | wrongTag
  | wrongArity (arity : Nat)
  deriving Repr, DecidableEq

def metadataFromLoad (source : MetadataLoadInput) : Metadata :=
  ⟨source.block, source.parentBlock, source.parentTag, source.info⟩

def loadMetadata (source : MetadataLoadInput) : Except MetadataError Metadata :=
  if source.tag = "casper:info" then .ok (metadataFromLoad source)
  else .error .wrongTag

/-- All four public metadata fields, with no output-behavior hypothesis. -/
def MetadataLoadFields (source : MetadataLoadInput) (result : Metadata) : Prop :=
  result.block = source.block ∧ result.parentBlock = source.parentBlock ∧
  result.parentTag = source.parentTag ∧ result.info = source.info

def MetadataLoadSpec (source : MetadataLoadInput)
    (result : Except MetadataError Metadata) : Prop :=
  match result with
  | .ok metadata => source.tag = "casper:info" ∧ MetadataLoadFields source metadata
  | .error .wrongTag => source.tag ≠ "casper:info"
  | .error (.wrongArity _) => False

theorem loadMetadata_contract (source : MetadataLoadInput) :
    MetadataLoadSpec source (loadMetadata source) := by
  by_cases ht : source.tag = "casper:info"
  · simp [loadMetadata, MetadataLoadSpec, MetadataLoadFields, metadataFromLoad, ht]
  · simp [loadMetadata, MetadataLoadSpec, ht]

theorem loadMetadata_correct_tag (source : MetadataLoadInput)
    (ht : source.tag = "casper:info") :
    loadMetadata source = .ok (metadataFromLoad source) := by
  simp [loadMetadata, ht]

theorem loadMetadata_wrong_tag (source : MetadataLoadInput)
    (ht : source.tag ≠ "casper:info") :
    loadMetadata source = .error .wrongTag := by
  simp [loadMetadata, ht]

inductive MetadataObject where
  | uninitialized
  | initialized (value : Metadata)
  deriving Repr, DecidableEq

structure MetadataFourArgs where
  blockArgument : String
  infoArgument : String
  parentArgument : String
  tagArgument : String
  deriving Repr, DecidableEq

/-- Slots contain the resolved reads for their corresponding arity only. -/
structure MetadataConstructorInput where
  arity : Nat
  singleArgument : MetadataLoadInput
  fourArguments : MetadataFourArgs
  deriving Repr, DecidableEq

def metadataFromFourArgs (args : MetadataFourArgs) : Metadata :=
  ⟨args.blockArgument, args.parentArgument, args.tagArgument, args.infoArgument⟩

def constructMetadata (input : MetadataConstructorInput) :
    Except MetadataError MetadataObject :=
  if input.arity = 0 then .ok .uninitialized
  else if input.arity = 1 then
    match loadMetadata input.singleArgument with
    | .ok metadata => .ok (.initialized metadata)
    | .error error => .error error
  else if input.arity = 4 then
    .ok (.initialized (metadataFromFourArgs input.fourArguments))
  else .error (.wrongArity input.arity)

def MetadataFourFields (args : MetadataFourArgs) (result : Metadata) : Prop :=
  result.block = args.blockArgument ∧ result.info = args.infoArgument ∧
  result.parentBlock = args.parentArgument ∧ result.parentTag = args.tagArgument

/-- Exhaustive constructor partition: default, source load, four fields, error. -/
def MetadataConstructorSpec (input : MetadataConstructorInput)
    (result : Except MetadataError MetadataObject) : Prop :=
  (input.arity = 0 ∧ result = .ok .uninitialized) ∨
  (input.arity = 1 ∧
    ((input.singleArgument.tag = "casper:info" ∧
      ∃ metadata, result = .ok (.initialized metadata) ∧
        MetadataLoadFields input.singleArgument metadata) ∨
     (input.singleArgument.tag ≠ "casper:info" ∧ result = .error .wrongTag))) ∨
  (input.arity = 4 ∧
    ∃ metadata, result = .ok (.initialized metadata) ∧
      MetadataFourFields input.fourArguments metadata) ∨
  (input.arity ≠ 0 ∧ input.arity ≠ 1 ∧ input.arity ≠ 4 ∧
    result = .error (.wrongArity input.arity))

theorem constructMetadata_contract (input : MetadataConstructorInput) :
    MetadataConstructorSpec input (constructMetadata input) := by
  by_cases h0 : input.arity = 0
  · exact Or.inl ⟨h0, by simp [constructMetadata, h0]⟩
  · apply Or.inr
    by_cases h1 : input.arity = 1
    · apply Or.inl
      refine ⟨h1, ?_⟩
      by_cases ht : input.singleArgument.tag = "casper:info"
      · refine Or.inl ⟨ht, metadataFromLoad input.singleArgument, ?_, ?_⟩
        · simp [constructMetadata, h1, loadMetadata, ht]
        · simp [MetadataLoadFields, metadataFromLoad]
      · exact Or.inr ⟨ht, by simp [constructMetadata, h1, loadMetadata, ht]⟩
    · apply Or.inr
      by_cases h4 : input.arity = 4
      · refine Or.inl ⟨h4, metadataFromFourArgs input.fourArguments, ?_, ?_⟩
        · simp [constructMetadata, h4]
        · simp [MetadataFourFields, metadataFromFourArgs]
      · exact Or.inr ⟨h0, h1, h4, by simp [constructMetadata, h0, h1, h4]⟩

structure InfoXmlNode where
  name : String
  attributes : List (String × String)
  deriving Repr, DecidableEq

def xmlNode (metadata : Metadata) : InfoXmlNode :=
  { name := "info"
    attributes :=
      [("param", leafName metadata.block), ("value", metadata.info),
       ("owner", stripSystem metadata.parentBlock), ("owner_tag", metadata.parentTag)] }

/-- Ordered attributes with independently specified first/final path components. -/
def XmlNodeSpec (metadata : Metadata) (node : InfoXmlNode) : Prop :=
  node.name = "info" ∧
  ∃ param owner : String,
    LeafComponentSpec metadata.block.toList param.toList ∧
    FirstComponentSpec metadata.parentBlock.toList owner.toList ∧
    node.attributes =
      [("param", param), ("value", metadata.info),
       ("owner", owner), ("owner_tag", metadata.parentTag)]

theorem xmlNode_contract (metadata : Metadata) : XmlNodeSpec metadata (xmlNode metadata) := by
  exact ⟨rfl, leafName metadata.block, stripSystem metadata.parentBlock,
    leafName_contract metadata.block, stripSystem_contract metadata.parentBlock, rfl⟩

theorem xmlNode_preserves_value (metadata : Metadata) :
    ("value", metadata.info) ∈ (xmlNode metadata).attributes := by
  simp [xmlNode]

def tableTab : List Char := [metadataTab]

def tableRowCharsWithTrim (trim : TrimObservation) (metadata : Metadata) : List Char :=
  encodeTableCharsWithTrim trim (stripSystem metadata.parentBlock).toList ++ tableTab ++
  encodeTableCharsWithTrim trim metadata.parentTag.toList ++ tableTab ++
  encodeTableCharsWithTrim trim (leafName metadata.block).toList ++ tableTab ++
  encodeTableCharsWithTrim trim metadata.info.toList ++ [metadataLF]

def tableRowChars (metadata : Metadata) : List Char := tableRowCharsWithTrim tableTrimEmpty metadata

def tableRowWithTrim (trim : TrimObservation) (metadata : Metadata) : String :=
  String.ofList (tableRowCharsWithTrim trim metadata)

def tableRow (metadata : Metadata) : String := tableRowWithTrim tableTrimEmpty metadata

/-- Every field is normalized and escaped before actual record separators are inserted. -/
def TableRowSpecWithTrim (trim : TrimObservation) (metadata : Metadata) (row : String) : Prop :=
  ∃ owner param : String,
    FirstComponentSpec metadata.parentBlock.toList owner.toList ∧
    LeafComponentSpec metadata.block.toList param.toList ∧
    ∃ ownerField tagField paramField infoField : List Char,
      TableFieldSpecWithTrim trim owner.toList ownerField ∧
      TableFieldSpecWithTrim trim metadata.parentTag.toList tagField ∧
      TableFieldSpecWithTrim trim param.toList paramField ∧
      TableFieldSpecWithTrim trim metadata.info.toList infoField ∧
      row.toList = ownerField ++ [metadataTab] ++ tagField ++ [metadataTab] ++
        paramField ++ [metadataTab] ++ infoField ++ [metadataLF]

def TableRowSpec (metadata : Metadata) (row : String) : Prop :=
  TableRowSpecWithTrim tableTrimEmpty metadata row

theorem tableRow_with_trim_contract (trim : TrimObservation) (metadata : Metadata) :
    TableRowSpecWithTrim trim metadata (tableRowWithTrim trim metadata) := by
  refine ⟨stripSystem metadata.parentBlock, leafName metadata.block,
    stripSystem_contract metadata.parentBlock, leafName_contract metadata.block,
    encodeTableCharsWithTrim trim (stripSystem metadata.parentBlock).toList,
    encodeTableCharsWithTrim trim metadata.parentTag.toList,
    encodeTableCharsWithTrim trim (leafName metadata.block).toList,
    encodeTableCharsWithTrim trim metadata.info.toList,
    table_encoding_with_trim_contract _ _, table_encoding_with_trim_contract _ _,
    table_encoding_with_trim_contract _ _, table_encoding_with_trim_contract _ _, ?_⟩
  simp [tableRowWithTrim, tableRowCharsWithTrim, tableTab]

theorem tableRow_contract (metadata : Metadata) : TableRowSpec metadata (tableRow metadata) :=
  tableRow_with_trim_contract tableTrimEmpty metadata

theorem tableRow_with_trim_minimum_length (trim : TrimObservation) (metadata : Metadata) :
    8 ≤ (tableRowWithTrim trim metadata).toList.length := by
  have owner := table_encoding_nonempty trim (stripSystem metadata.parentBlock).toList
  have tag := table_encoding_nonempty trim metadata.parentTag.toList
  have param := table_encoding_nonempty trim (leafName metadata.block).toList
  have info := table_encoding_nonempty trim metadata.info.toList
  simp [tableRowWithTrim, tableRowCharsWithTrim, tableTab, List.length_append]
  omega

/-- Four nonempty fields, three actual tabs, and one actual linefeed. -/
theorem tableRow_minimum_length (metadata : Metadata) :
    8 ≤ (tableRow metadata).toList.length := tableRow_with_trim_minimum_length tableTrimEmpty metadata

theorem tableRow_contains_tab (trim : TrimObservation) (metadata : Metadata) :
    metadataTab ∈ (tableRowWithTrim trim metadata).toList := by
  simp [tableRowWithTrim, tableRowCharsWithTrim, tableTab]

theorem tableRow_contains_linefeed (trim : TrimObservation) (metadata : Metadata) :
    metadataLF ∈ (tableRowWithTrim trim metadata).toList := by
  simp [tableRowWithTrim, tableRowCharsWithTrim]

/-- The retained backslash lemma concerns the escape marker, not the separators. -/
theorem table_separator_not_whitespace :
    metadataBackslash ≠ metadataSpace ∧ metadataBackslash ≠ metadataLF ∧
    metadataBackslash ≠ Char.ofNat 9 ∧ metadataBackslash ≠ Char.ofNat 11 ∧
    metadataBackslash ≠ Char.ofNat 12 ∧ metadataBackslash ≠ Char.ofNat 13 := by
  decide

structure LiteralTableWrite where
  format : String
  payload : String
  deriving DecidableEq

def tableWriteRequest (row : String) : LiteralTableWrite := ⟨"%s", row⟩

/-- Pure text emitted by the fixed %s call; no filesystem effect is modeled. -/
def executeLiteralTableWrite (request : LiteralTableWrite) : Option String :=
  if request.format = "%s" then some request.payload else none

def writeTableRowWithTrim (trim : TrimObservation) (metadata : Metadata) : Option String :=
  executeLiteralTableWrite (tableWriteRequest (tableRowWithTrim trim metadata))

theorem table_writer_preserves_literal (row : String) :
    executeLiteralTableWrite (tableWriteRequest row) = some row := by
  simp [executeLiteralTableWrite, tableWriteRequest]

theorem table_writer_with_trim_contract (trim : TrimObservation) (metadata : Metadata) :
    writeTableRowWithTrim trim metadata = some (tableRowWithTrim trim metadata) ∧
    TableRowSpecWithTrim trim metadata (tableRowWithTrim trim metadata) :=
  ⟨table_writer_preserves_literal _, tableRow_with_trim_contract _ _⟩

/-- Every tagged text instance yields useful direct XML and table metadata. -/
theorem direct_metadata_complete (source : MetadataLoadInput)
    (ht : source.tag = "casper:info") :
    ∃ metadata,
      loadMetadata source = .ok metadata ∧ MetadataLoadFields source metadata ∧
      XmlNodeSpec metadata (xmlNode metadata) ∧ TableRowSpec metadata (tableRow metadata) ∧
      8 ≤ (tableRow metadata).toList.length := by
  refine ⟨metadataFromLoad source, loadMetadata_correct_tag source ht, ?_,
    xmlNode_contract _, tableRow_contract _, tableRow_minimum_length _⟩
  simp [MetadataLoadFields, metadataFromLoad]

theorem constructor_zero_distinct (metadata : Metadata) :
    MetadataObject.uninitialized ≠ .initialized metadata := by
  simp

theorem constructor_arity_witness (source : MetadataLoadInput) (args : MetadataFourArgs) :
    constructMetadata ⟨0, source, args⟩ = .ok .uninitialized ∧
    constructMetadata ⟨4, source, args⟩ = .ok (.initialized (metadataFromFourArgs args)) ∧
    constructMetadata ⟨2, source, args⟩ = .error (.wrongArity 2) := by
  simp [constructMetadata]

theorem direct_empty_text_witness :
    loadMetadata ⟨"system/sub/info_block", "casper:info", "system/sub", "", ""⟩ =
      .ok ⟨"system/sub/info_block", "system/sub", "", ""⟩ := by
  simp [loadMetadata, metadataFromLoad]

/-- The known table collision is preserved; XML can still distinguish the values. -/
theorem metadata_transport_counterexample :
    ∃ left right : Metadata,
      left.info ≠ right.info ∧ tableRow left = tableRow right ∧
      xmlNode left ≠ xmlNode right := by
  refine ⟨⟨"system/sub/note", "system/sub", "tag", "a b"⟩,
    ⟨"system/sub/note", "system/sub", "tag", "a\nb"⟩, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

end Casper.InfoBlock
