import CasperLean.Candidates

namespace IpPublicClient

open Casper.Blocks.Ip

example (cfg : Config α) (resolve : OpaqueAppend α) (old : State α β) :
    InitializationContract cfg resolve old (initializeIp cfg resolve old) :=
  initialize_refines cfg resolve old

example (resolve : OpaqueAppend α) (calls : List (Config α)) (old : State α β) :
    (executeCalls resolve calls old).ips = historySpecification resolve calls old.ips ∧
    (executeCalls resolve calls old).otherState = old.otherState :=
  calls_refine resolve calls old

example (resolve : OpaqueAppend α) (old : State α β) :
    initializeIp (resolvedConfig (.text "") "") resolve old =
      ⟨none, ⟨[descriptorSpecification (.text "") (.text "") (.text "_ip")], old.otherState⟩⟩ :=
  empty_string_witness resolve old

example : libraryInterface.inputPorts = [] ∧ libraryInterface.outputPorts = [] ∧
    libraryInterface.childBlocks = [] ∧ libraryInterface.wires = [] := empty_public_interface


example (input : SanitizeInput) :
    constructAtom (sanitizeScalar input) = scalarSpecification input :=
  typed_scalar_transport input

example (path name : String) (resolve : OpaqueAppend YamlNode) (old : State YamlNode β) :
    initializeExportedIp path name resolve old =
      ⟨none, ⟨[descriptorSpecification (.text path) (.text name) (.text (name ++ "_ip"))],
        old.otherState⟩⟩ := typed_ip_transport path name resolve old

example (version : Scalar) (blocks : List BlockFields) :
    (preparePeripheral (some version) blocks).error = none ↔ version = .integer 1 :=
  exact_version_guard version blocks

example (fields : BlockFields) : LegacyIpContract fields (restoreLegacyIp fields) :=
  restore_legacy_ip_refines fields

example (path : Text) (old : RepositoryState β) :
    addLibrary path old =
      ⟨old.projectPaths ++ [path], old.projectPaths ++ [path],
        old.catalogUpdates + 1, old.unrelated⟩ := literal_repository_path_appended path old

example (paths : List Text) (old : RepositoryState β) :
    (addLibraries paths old).projectPaths = old.projectPaths ++ paths :=
  repository_paths_in_order paths old

end IpPublicClient
