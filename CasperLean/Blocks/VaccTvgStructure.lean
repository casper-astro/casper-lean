import Std

/-!
# The pinned `vacc_tvg` structural plan

These typed literal inventories are extracted from the four reachable subsystem
XML members. The family checker compares them with pinned source snapshots.
Lean proves closure, precise routing/latency properties and resolved edge-gate
truth tables. This is not a MATLAB or System Generator interpreter.
-/

namespace Casper.VaccTvg

inductive SourceKind where
  | input | output | fromTag | gotoTag | constant | subsystem | scope | terminator
  | delay | mux | slice | softwareRegister | edgeDetector | counter | logic
  | comparison | gatewayOut
  deriving DecidableEq, Repr

inductive SourceCountMode where
  | freeRunning | countLimited
  deriving DecidableEq, Repr

inductive SourceEdgeMode where
  | rising | both
  deriving DecidableEq, Repr

inductive SourceRelation where
  | equal | greaterEqual | greater
  deriving DecidableEq, Repr

inductive SourceLogic where
  | conj | disj
  deriving DecidableEq, Repr

structure SourceNode where
  system : Nat
  sid : Nat
  name : String
  kind : SourceKind
  deriving DecidableEq, Repr

structure SourceWire where
  system : Nat
  source : Nat
  sourcePort : Nat
  target : Nat
  targetPort : Nat
  deriving DecidableEq, Repr

structure SourceDelay where
  sid : Nat
  latency : Nat
  reset : Bool
  enable : Bool
  deriving DecidableEq, Repr

structure SourceCounter where
  sid : Nat
  mode : SourceCountMode
  limitExpr : String
  start : Nat
  increment : Nat
  width : Nat
  binaryPoint : Int
  reset : Bool
  enable : Bool
  explicitPeriod : Bool
  period : Nat
  deriving DecidableEq, Repr

structure SourceMux where
  sid : Nat
  inputs : Nat
  latency : Nat
  fullPrecision : Bool
  enable : Bool
  deriving DecidableEq, Repr

structure SourceSlice where
  sid : Nat
  lowBit : Nat
  width : Nat
  boolean : Bool
  lsbBase : Bool
  lowerLocationMode : Bool
  deriving DecidableEq, Repr

structure SourceEdge where
  sid : Nat
  mode : SourceEdgeMode
  activeHigh : Bool
  deriving DecidableEq, Repr

structure SourceCompare where
  sid : Nat
  relation : SourceRelation
  latency : Nat
  enable : Bool
  deriving DecidableEq, Repr

structure SourceLogical where
  sid : Nat
  operation : SourceLogic
  inputs : Nat
  latency : Nat
  enable : Bool
  deriving DecidableEq, Repr

structure SourceRegister where
  sid : Nat
  width : Nat
  binaryPoint : Int
  arithmeticType : Nat
  delay : Nat
  initialValue : Nat
  period : Nat
  simulationPort : Bool
  fromProcessor : Bool
  deriving DecidableEq, Repr

def sourceNodes : List (SourceNode) := [
  ⟨1020, 1021, "tvg_sel", .input⟩,
  ⟨1020, 1022, "sync_in", .input⟩,
  ⟨1020, 1023, "data_in", .input⟩,
  ⟨1020, 1024, "valid_in", .input⟩,
  ⟨1020, 1025, "Delay", .delay⟩,
  ⟨1020, 1026, "Delay1", .delay⟩,
  ⟨1020, 1027, "Delay10", .delay⟩,
  ⟨1020, 1028, "Delay2", .delay⟩,
  ⟨1020, 1029, "Delay3", .delay⟩,
  ⟨1020, 1030, "Delay4", .delay⟩,
  ⟨1020, 1031, "Delay5", .delay⟩,
  ⟨1020, 1032, "Delay6", .delay⟩,
  ⟨1020, 1033, "Delay7", .delay⟩,
  ⟨1020, 1034, "Delay8", .delay⟩,
  ⟨1020, 1035, "Delay9", .delay⟩,
  ⟨1020, 1036, "From", .fromTag⟩,
  ⟨1020, 1037, "From1", .fromTag⟩,
  ⟨1020, 1038, "From2", .fromTag⟩,
  ⟨1020, 1039, "From3", .fromTag⟩,
  ⟨1020, 1040, "From4", .fromTag⟩,
  ⟨1020, 1041, "From5", .fromTag⟩,
  ⟨1020, 1042, "From6", .fromTag⟩,
  ⟨1020, 1043, "Goto", .gotoTag⟩,
  ⟨1020, 1044, "Goto1", .gotoTag⟩,
  ⟨1020, 1045, "Goto2", .gotoTag⟩,
  ⟨1020, 1046, "Goto3", .gotoTag⟩,
  ⟨1020, 1047, "Goto4", .gotoTag⟩,
  ⟨1020, 1048, "Goto5", .gotoTag⟩,
  ⟨1020, 1049, "Mux1", .mux⟩,
  ⟨1020, 1050, "Mux2", .mux⟩,
  ⟨1020, 1051, "Mux3", .mux⟩,
  ⟨1020, 1052, "Slice1", .slice⟩,
  ⟨1020, 1053, "Slice3", .slice⟩,
  ⟨1020, 1054, "Slice4", .slice⟩,
  ⟨1020, 1055, "Slice5", .slice⟩,
  ⟨1020, 1056, "Slice6", .slice⟩,
  ⟨1020, 1057, "Slice7", .slice⟩,
  ⟨1020, 1058, "Terminator5", .terminator⟩,
  ⟨1020, 1059, "generate_pulses", .subsystem⟩,
  ⟨1020, 1205, "group_period", .softwareRegister⟩,
  ⟨1020, 1090, "ins_counter", .subsystem⟩,
  ⟨1020, 1206, "ins_vect_loc", .softwareRegister⟩,
  ⟨1020, 1207, "ins_vect_val", .softwareRegister⟩,
  ⟨1020, 1106, "ins_vector", .subsystem⟩,
  ⟨1020, 1136, "master_reset_sim1", .constant⟩,
  ⟨1020, 1137, "master_reset_sim10", .constant⟩,
  ⟨1020, 1138, "master_reset_sim11", .constant⟩,
  ⟨1020, 1139, "master_reset_sim7", .constant⟩,
  ⟨1020, 1140, "master_reset_sim8", .constant⟩,
  ⟨1020, 1141, "master_reset_sim9", .constant⟩,
  ⟨1020, 1208, "n_per_group", .softwareRegister⟩,
  ⟨1020, 1209, "n_pulses", .softwareRegister⟩,
  ⟨1020, 1210, "posedge", .edgeDetector⟩,
  ⟨1020, 1211, "write1", .softwareRegister⟩,
  ⟨1020, 1146, "sync_out", .output⟩,
  ⟨1020, 1147, "data_out", .output⟩,
  ⟨1020, 1148, "valid_out", .output⟩,
  ⟨1059, 1060, "run", .input⟩,
  ⟨1059, 1061, "num_pulses", .input⟩,
  ⟨1059, 1062, "num_per_group", .input⟩,
  ⟨1059, 1063, "group period", .input⟩,
  ⟨1059, 1064, "Gateway Out1", .gatewayOut⟩,
  ⟨1059, 1065, "Gateway Out2", .gatewayOut⟩,
  ⟨1059, 1066, "Gateway Out3", .gatewayOut⟩,
  ⟨1059, 1067, "Gateway Out4", .gatewayOut⟩,
  ⟨1059, 1068, "Gateway Out5", .gatewayOut⟩,
  ⟨1059, 1069, "Gateway Out6", .gatewayOut⟩,
  ⟨1059, 1070, "Gateway Out7", .gatewayOut⟩,
  ⟨1059, 1071, "Gateway Out8", .gatewayOut⟩,
  ⟨1059, 1072, "Logical1", .logic⟩,
  ⟨1059, 1073, "Logical2", .logic⟩,
  ⟨1059, 1074, "Logical3", .logic⟩,
  ⟨1059, 1075, "Logical4", .logic⟩,
  ⟨1059, 1076, "Relational", .comparison⟩,
  ⟨1059, 1077, "Relational1", .comparison⟩,
  ⟨1059, 1078, "Relational2", .comparison⟩,
  ⟨1059, 1079, "Scope1", .scope⟩,
  ⟨1059, 1080, "Scope2", .scope⟩,
  ⟨1059, 1081, "Slice6", .slice⟩,
  ⟨1059, 1203, "edge1", .edgeDetector⟩,
  ⟨1059, 1083, "group_cntr", .counter⟩,
  ⟨1059, 1204, "posedge", .edgeDetector⟩,
  ⟨1059, 1085, "pulse_cntr", .counter⟩,
  ⟨1059, 1086, "tot_cntr", .counter⟩,
  ⟨1059, 1087, "valid", .output⟩,
  ⟨1059, 1088, "running", .output⟩,
  ⟨1090, 1091, "new_acc_in", .input⟩,
  ⟨1090, 1092, "din", .input⟩,
  ⟨1090, 1093, "valid_in", .input⟩,
  ⟨1090, 1094, "enable", .input⟩,
  ⟨1090, 1095, "Counter", .counter⟩,
  ⟨1090, 1096, "Gateway Out4", .gatewayOut⟩,
  ⟨1090, 1097, "Gateway Out5", .gatewayOut⟩,
  ⟨1090, 1098, "Gateway Out6", .gatewayOut⟩,
  ⟨1090, 1099, "Mux", .mux⟩,
  ⟨1090, 1100, "Scope2", .scope⟩,
  ⟨1090, 1101, "new_acc_out", .output⟩,
  ⟨1090, 1102, "dout", .output⟩,
  ⟨1090, 1103, "valid_out", .output⟩,
  ⟨1106, 1107, "new_acc_in", .input⟩,
  ⟨1106, 1108, "data_in", .input⟩,
  ⟨1106, 1109, "valid_in", .input⟩,
  ⟨1106, 1110, "vector", .input⟩,
  ⟨1106, 1111, "value", .input⟩,
  ⟨1106, 1112, "enable", .input⟩,
  ⟨1106, 1113, "Delay1", .delay⟩,
  ⟨1106, 1114, "Delay2", .delay⟩,
  ⟨1106, 1115, "Delay4", .delay⟩,
  ⟨1106, 1116, "Delay5", .delay⟩,
  ⟨1106, 1117, "Delay6", .delay⟩,
  ⟨1106, 1118, "Delay7", .delay⟩,
  ⟨1106, 1119, "Delay8", .delay⟩,
  ⟨1106, 1120, "Delay9", .delay⟩,
  ⟨1106, 1121, "Gateway Out1", .gatewayOut⟩,
  ⟨1106, 1122, "Gateway Out2", .gatewayOut⟩,
  ⟨1106, 1123, "Gateway Out3", .gatewayOut⟩,
  ⟨1106, 1124, "Gateway Out4", .gatewayOut⟩,
  ⟨1106, 1125, "Gateway Out5", .gatewayOut⟩,
  ⟨1106, 1126, "Gateway Out6", .gatewayOut⟩,
  ⟨1106, 1127, "Gateway Out7", .gatewayOut⟩,
  ⟨1106, 1128, "Logical", .logic⟩,
  ⟨1106, 1129, "Mux", .mux⟩,
  ⟨1106, 1130, "Relational", .comparison⟩,
  ⟨1106, 1131, "Scope2", .scope⟩,
  ⟨1106, 1132, "tot_cntr", .counter⟩,
  ⟨1106, 1133, "new_acc_out", .output⟩,
  ⟨1106, 1134, "data", .output⟩,
  ⟨1106, 1135, "valid_out", .output⟩
]

def sourceWires : List (SourceWire) := [
  ⟨1020, 1027, 1, 1090, 4⟩,
  ⟨1020, 1035, 1, 1106, 3⟩,
  ⟨1020, 1034, 1, 1106, 2⟩,
  ⟨1020, 1033, 1, 1106, 1⟩,
  ⟨1020, 1032, 1, 1090, 3⟩,
  ⟨1020, 1031, 1, 1090, 2⟩,
  ⟨1020, 1030, 1, 1090, 1⟩,
  ⟨1020, 1029, 1, 1059, 4⟩,
  ⟨1020, 1028, 1, 1059, 3⟩,
  ⟨1020, 1026, 1, 1059, 2⟩,
  ⟨1020, 1211, 1, 1050, 3⟩,
  ⟨1020, 1136, 1, 1211, 1⟩,
  ⟨1020, 1042, 1, 1210, 1⟩,
  ⟨1020, 1209, 1, 1026, 1⟩,
  ⟨1020, 1139, 1, 1209, 1⟩,
  ⟨1020, 1208, 1, 1028, 1⟩,
  ⟨1020, 1140, 1, 1208, 1⟩,
  ⟨1020, 1205, 1, 1029, 1⟩,
  ⟨1020, 1141, 1, 1205, 1⟩,
  ⟨1020, 1049, 1, 1032, 1⟩,
  ⟨1020, 1024, 1, 1049, 2⟩,
  ⟨1020, 1106, 1, 1146, 1⟩,
  ⟨1020, 1106, 2, 1147, 1⟩,
  ⟨1020, 1106, 3, 1148, 1⟩,
  ⟨1020, 1090, 1, 1033, 1⟩,
  ⟨1020, 1050, 1, 1031, 1⟩,
  ⟨1020, 1023, 1, 1050, 2⟩,
  ⟨1020, 1022, 1, 1051, 2⟩,
  ⟨1020, 1051, 1, 1030, 1⟩,
  ⟨1020, 1055, 1, 1043, 1⟩,
  ⟨1020, 1021, 1, 1055, 1⟩,
  ⟨1020, 1021, 1, 1053, 1⟩,
  ⟨1020, 1021, 1, 1052, 1⟩,
  ⟨1020, 1021, 1, 1057, 1⟩,
  ⟨1020, 1021, 1, 1054, 1⟩,
  ⟨1020, 1021, 1, 1056, 1⟩,
  ⟨1020, 1054, 1, 1044, 1⟩,
  ⟨1020, 1036, 1, 1051, 1⟩,
  ⟨1020, 1037, 1, 1050, 1⟩,
  ⟨1020, 1038, 1, 1049, 1⟩,
  ⟨1020, 1053, 1, 1045, 1⟩,
  ⟨1020, 1052, 1, 1046, 1⟩,
  ⟨1020, 1041, 1, 1025, 1⟩,
  ⟨1020, 1090, 2, 1034, 1⟩,
  ⟨1020, 1090, 3, 1035, 1⟩,
  ⟨1020, 1059, 1, 1049, 3⟩,
  ⟨1020, 1210, 1, 1051, 3⟩,
  ⟨1020, 1039, 1, 1106, 6⟩,
  ⟨1020, 1138, 1, 1206, 1⟩,
  ⟨1020, 1206, 1, 1106, 4⟩,
  ⟨1020, 1137, 1, 1207, 1⟩,
  ⟨1020, 1207, 1, 1106, 5⟩,
  ⟨1020, 1040, 1, 1027, 1⟩,
  ⟨1020, 1056, 1, 1047, 1⟩,
  ⟨1020, 1057, 1, 1048, 1⟩,
  ⟨1020, 1025, 1, 1059, 1⟩,
  ⟨1020, 1059, 2, 1058, 1⟩,
  ⟨1059, 1086, 1, 1076, 2⟩,
  ⟨1059, 1086, 1, 1064, 1⟩,
  ⟨1059, 1081, 1, 1203, 1⟩,
  ⟨1059, 1060, 1, 1204, 1⟩,
  ⟨1059, 1060, 1, 1073, 1⟩,
  ⟨1059, 1060, 1, 1071, 1⟩,
  ⟨1059, 1076, 1, 1088, 1⟩,
  ⟨1059, 1076, 1, 1072, 2⟩,
  ⟨1059, 1076, 1, 1065, 1⟩,
  ⟨1059, 1076, 1, 1073, 3⟩,
  ⟨1059, 1076, 1, 1074, 1⟩,
  ⟨1059, 1061, 1, 1076, 1⟩,
  ⟨1059, 1204, 1, 1086, 1⟩,
  ⟨1059, 1204, 1, 1075, 1⟩,
  ⟨1059, 1204, 1, 1066, 1⟩,
  ⟨1059, 1083, 1, 1077, 2⟩,
  ⟨1059, 1083, 1, 1068, 1⟩,
  ⟨1059, 1077, 1, 1075, 2⟩,
  ⟨1059, 1085, 1, 1078, 2⟩,
  ⟨1059, 1085, 1, 1081, 1⟩,
  ⟨1059, 1085, 1, 1067, 1⟩,
  ⟨1059, 1078, 1, 1073, 2⟩,
  ⟨1059, 1062, 1, 1078, 1⟩,
  ⟨1059, 1073, 1, 1085, 2⟩,
  ⟨1059, 1073, 1, 1070, 1⟩,
  ⟨1059, 1075, 1, 1083, 1⟩,
  ⟨1059, 1075, 1, 1085, 1⟩,
  ⟨1059, 1063, 1, 1077, 1⟩,
  ⟨1059, 1068, 1, 1080, 3⟩,
  ⟨1059, 1067, 1, 1080, 2⟩,
  ⟨1059, 1069, 1, 1080, 1⟩,
  ⟨1059, 1064, 1, 1080, 4⟩,
  ⟨1059, 1070, 1, 1079, 3⟩,
  ⟨1059, 1066, 1, 1079, 2⟩,
  ⟨1059, 1071, 1, 1079, 1⟩,
  ⟨1059, 1065, 1, 1079, 4⟩,
  ⟨1059, 1203, 1, 1072, 1⟩,
  ⟨1059, 1203, 1, 1074, 2⟩,
  ⟨1059, 1072, 1, 1087, 1⟩,
  ⟨1059, 1072, 1, 1069, 1⟩,
  ⟨1059, 1074, 1, 1086, 2⟩,
  ⟨1090, 1091, 1, 1101, 1⟩,
  ⟨1090, 1091, 1, 1095, 1⟩,
  ⟨1090, 1091, 1, 1098, 1⟩,
  ⟨1090, 1093, 1, 1095, 2⟩,
  ⟨1090, 1093, 1, 1097, 1⟩,
  ⟨1090, 1093, 1, 1103, 1⟩,
  ⟨1090, 1094, 1, 1099, 1⟩,
  ⟨1090, 1092, 1, 1099, 2⟩,
  ⟨1090, 1095, 1, 1099, 3⟩,
  ⟨1090, 1095, 1, 1096, 1⟩,
  ⟨1090, 1099, 1, 1102, 1⟩,
  ⟨1090, 1097, 1, 1100, 3⟩,
  ⟨1090, 1096, 1, 1100, 2⟩,
  ⟨1090, 1098, 1, 1100, 1⟩,
  ⟨1106, 1120, 1, 1127, 1⟩,
  ⟨1106, 1120, 1, 1133, 1⟩,
  ⟨1106, 1119, 1, 1120, 1⟩,
  ⟨1106, 1117, 1, 1118, 1⟩,
  ⟨1106, 1115, 1, 1116, 1⟩,
  ⟨1106, 1114, 1, 1135, 1⟩,
  ⟨1106, 1114, 1, 1124, 1⟩,
  ⟨1106, 1113, 1, 1114, 1⟩,
  ⟨1106, 1127, 1, 1131, 7⟩,
  ⟨1106, 1112, 1, 1128, 1⟩,
  ⟨1106, 1125, 1, 1131, 3⟩,
  ⟨1106, 1124, 1, 1131, 2⟩,
  ⟨1106, 1126, 1, 1131, 1⟩,
  ⟨1106, 1121, 1, 1131, 4⟩,
  ⟨1106, 1109, 1, 1132, 2⟩,
  ⟨1106, 1109, 1, 1125, 1⟩,
  ⟨1106, 1109, 1, 1113, 1⟩,
  ⟨1106, 1129, 1, 1134, 1⟩,
  ⟨1106, 1129, 1, 1126, 1⟩,
  ⟨1106, 1132, 1, 1122, 1⟩,
  ⟨1106, 1132, 1, 1130, 1⟩,
  ⟨1106, 1110, 1, 1130, 2⟩,
  ⟨1106, 1108, 1, 1115, 1⟩,
  ⟨1106, 1111, 1, 1117, 1⟩,
  ⟨1106, 1128, 1, 1129, 1⟩,
  ⟨1106, 1128, 1, 1123, 1⟩,
  ⟨1106, 1130, 1, 1128, 2⟩,
  ⟨1106, 1122, 1, 1131, 5⟩,
  ⟨1106, 1116, 1, 1129, 2⟩,
  ⟨1106, 1107, 1, 1119, 1⟩,
  ⟨1106, 1107, 1, 1132, 1⟩,
  ⟨1106, 1107, 1, 1121, 1⟩,
  ⟨1106, 1118, 1, 1129, 3⟩,
  ⟨1106, 1123, 1, 1131, 6⟩
]

def sourceDelays : List (SourceDelay) := [
  ⟨1025, 1, false, false⟩,
  ⟨1026, 2, false, false⟩,
  ⟨1027, 2, false, false⟩,
  ⟨1028, 2, false, false⟩,
  ⟨1029, 2, false, false⟩,
  ⟨1030, 2, false, false⟩,
  ⟨1031, 2, false, false⟩,
  ⟨1032, 2, false, false⟩,
  ⟨1033, 2, false, false⟩,
  ⟨1034, 2, false, false⟩,
  ⟨1035, 2, false, false⟩,
  ⟨1113, 1, false, false⟩,
  ⟨1114, 1, false, false⟩,
  ⟨1115, 1, false, false⟩,
  ⟨1116, 1, false, false⟩,
  ⟨1117, 1, false, false⟩,
  ⟨1118, 1, false, false⟩,
  ⟨1119, 1, false, false⟩,
  ⟨1120, 1, false, false⟩
]

def sourceCounters : List (SourceCounter) := [
  ⟨1083, .freeRunning, "1", 1, 1, 32, 0, true, false, true, 1⟩,
  ⟨1085, .freeRunning, "1", 0, 1, 32, 0, true, true, true, 1⟩,
  ⟨1086, .freeRunning, "1", 1, 1, 32, 0, true, true, true, 1⟩,
  ⟨1095, .countLimited, "vec_len-1", 0, 1, 32, 0, true, true, false, 1⟩,
  ⟨1132, .countLimited, "num_vectors-1", 0, 1, 32, 0, true, true, true, 1⟩
]

def sourceMuxes : List (SourceMux) := [
  ⟨1049, 2, 0, true, false⟩,
  ⟨1050, 2, 0, true, false⟩,
  ⟨1051, 2, 0, true, false⟩,
  ⟨1099, 2, 0, true, false⟩,
  ⟨1129, 2, 0, true, false⟩
]

def sourceSlices : List (SourceSlice) := [
  ⟨1052, 4, 1, true, true, true⟩,
  ⟨1053, 3, 1, true, true, true⟩,
  ⟨1054, 2, 1, true, true, true⟩,
  ⟨1055, 1, 1, true, true, true⟩,
  ⟨1056, 0, 1, true, true, true⟩,
  ⟨1057, 5, 1, true, true, true⟩,
  ⟨1081, 0, 1, true, true, true⟩
]

def sourceEdges : List (SourceEdge) := [
  ⟨1210, .rising, true⟩,
  ⟨1203, .both, true⟩,
  ⟨1204, .rising, true⟩
]

def sourceRelations : List (SourceCompare) := [
  ⟨1076, .greaterEqual, 0, false⟩,
  ⟨1077, .equal, 0, false⟩,
  ⟨1078, .greater, 0, false⟩,
  ⟨1130, .equal, 1, false⟩
]

def sourceLogicals : List (SourceLogical) := [
  ⟨1072, .conj, 2, 0, false⟩,
  ⟨1073, .conj, 3, 0, false⟩,
  ⟨1074, .conj, 2, 0, false⟩,
  ⟨1075, .disj, 2, 0, false⟩,
  ⟨1128, .conj, 2, 0, false⟩
]

def sourceTags : List (Nat × String) := [
  (1036, "valid_sel"),
  (1037, "data_sel"),
  (1038, "valid_sel"),
  (1039, "inj_vector"),
  (1040, "inj_counter"),
  (1041, "enable"),
  (1042, "rst"),
  (1043, "data_sel"),
  (1044, "valid_sel"),
  (1045, "inj_vector"),
  (1046, "inj_counter"),
  (1047, "enable"),
  (1048, "rst")
]

def sourcePorts : List (Nat × Nat) := [
  (1021, 1),
  (1022, 2),
  (1023, 3),
  (1024, 4),
  (1146, 1),
  (1147, 2),
  (1148, 3),
  (1060, 1),
  (1061, 2),
  (1062, 3),
  (1063, 4),
  (1087, 1),
  (1088, 2),
  (1091, 1),
  (1092, 2),
  (1093, 3),
  (1094, 4),
  (1101, 1),
  (1102, 2),
  (1103, 3),
  (1107, 1),
  (1108, 2),
  (1109, 3),
  (1110, 4),
  (1111, 5),
  (1112, 6),
  (1133, 1),
  (1134, 2),
  (1135, 3)
]

def sourceRegisters : List (SourceRegister) := [
  ⟨1205, 32, 0, 0, 0, 0, 1, true, true⟩,
  ⟨1206, 32, 0, 0, 0, 0, 1, true, true⟩,
  ⟨1207, 32, 0, 0, 0, 0, 1, true, true⟩,
  ⟨1208, 32, 0, 0, 0, 0, 1, true, true⟩,
  ⟨1209, 32, 0, 0, 0, 0, 1, true, true⟩,
  ⟨1211, 32, 0, 0, 0, 0, 1, true, true⟩
]

def sourceConstants : List (Nat × Int) := [
  (1136, 0),
  (1137, 10000),
  (1138, 2),
  (1139, 512000),
  (1140, 16),
  (1141, 128)
]

def sourceBindings : List (Nat × String × String) := [
  (1090, "vec_len", "len"),
  (1106, "num_vectors", "len")
]

def sourceMaskDefault : Int := 139264

def sourcePublicPorts (kind : SourceKind) : List (String × Nat) :=
  (sourceNodes.filter fun n => n.system == 1020 && n.kind == kind).map fun n =>
    (n.name, ((sourcePorts.find? fun p => p.1 == n.sid).map Prod.snd).getD 0)

structure SourceSelector where
  bit : Nat
  slice : Nat
  tagSink : Nat
  tag : String
  deriving DecidableEq, Repr

def sourceSelectors : List SourceSelector := [
  ⟨0, 1056, 1047, "enable"⟩,
  ⟨1, 1055, 1043, "data_sel"⟩,
  ⟨2, 1054, 1044, "valid_sel"⟩,
  ⟨3, 1053, 1045, "inj_vector"⟩,
  ⟨4, 1052, 1046, "inj_counter"⟩,
  ⟨5, 1057, 1048, "rst"⟩
]

def sourceControlBits : List (String × Nat) :=
  sourceSelectors.map fun s => (s.tag, s.bit)

def sourceTagLinks : List (Nat × Nat) := [
  (1036, 1044), (1037, 1043), (1038, 1044), (1039, 1045),
  (1040, 1046), (1041, 1047), (1042, 1048)
]

def sourceTagName (sid : Nat) : Option String :=
  (sourceTags.find? fun p => p.1 == sid).map Prod.snd

def sourceTagLinksAgree : Bool :=
  sourceTagLinks.all fun p =>
    (sourceTagName p.1).isSome && sourceTagName p.1 == sourceTagName p.2

def sourceSelectorBound (s : SourceSelector) : Bool :=
  (sourceSlices.any fun p => p.sid == s.slice && p.lowBit == s.bit &&
    p.width == 1 && p.boolean && p.lsbBase && p.lowerLocationMode) &&
  sourceWires.contains ⟨1020, 1021, 1, s.slice, 1⟩ &&
  sourceWires.contains ⟨1020, s.slice, 1, s.tagSink, 1⟩ &&
  sourceTags.contains (s.tagSink, s.tag)

def sourceWireClosed (w : SourceWire) : Bool :=
  (sourceNodes.any fun n => n.system == w.system && n.sid == w.source) &&
  (sourceNodes.any fun n => n.system == w.system && n.sid == w.target) &&
  0 < w.sourcePort && 0 < w.targetPort

def sourceWiringClosed : Bool := sourceWires.all sourceWireClosed

def sourceDelayAt (sid : Nat) : Nat :=
  ((sourceDelays.find? fun d => d.sid == sid).map SourceDelay.latency).getD 0

def sourceCompareLatencyAt (sid : Nat) : Nat :=
  ((sourceRelations.find? fun r => r.sid == sid).map SourceCompare.latency).getD 0

def sourceSyncLatency : Nat :=
  sourceDelayAt 1030 + sourceDelayAt 1033 + sourceDelayAt 1119 + sourceDelayAt 1120

def sourceDataLatency : Nat :=
  sourceDelayAt 1031 + sourceDelayAt 1034 + sourceDelayAt 1115 + sourceDelayAt 1116

def sourceValidLatency : Nat :=
  sourceDelayAt 1032 + sourceDelayAt 1035 + sourceDelayAt 1113 + sourceDelayAt 1114

def sourceVectorValueLatency : Nat := sourceDelayAt 1117 + sourceDelayAt 1118

/-- The actual two-input logical gates after inversion of the current input and
    a one-clock delay of the original input. -/
def sourceEdgeEval (mode : SourceEdgeMode) (current previous : Bool) : Bool :=
  match mode with
  | .rising => !(!current || previous)
  | .both => !(Bool.xor (!current) previous)

theorem source_edge_contract (mode : SourceEdgeMode) (current previous : Bool) :
    sourceEdgeEval mode current previous =
      match mode with
      | .rising => current && !previous
      | .both => Bool.xor current previous := by
  cases mode <;> cases current <;> cases previous <;> rfl

theorem source_nodes_unique : (sourceNodes.map SourceNode.sid).Nodup := by
  let a := (sourceNodes.take 57).map SourceNode.sid
  let b := ((sourceNodes.drop 57).take 29).map SourceNode.sid
  let c := ((sourceNodes.drop 86).take 13).map SourceNode.sid
  let d := (sourceNodes.drop 99).map SourceNode.sid
  have hs : sourceNodes.map SourceNode.sid = a ++ b ++ c ++ d := by rfl
  rw [hs]
  apply List.nodup_append.mpr
  refine ⟨?_, by decide, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨?_, by decide, ?_⟩
    · exact List.nodup_append.mpr ⟨by decide, by decide, by decide⟩
    · simp only [List.mem_append, or_imp, forall_and]
      exact ⟨by decide, by decide⟩
  · simp only [List.mem_append, or_imp, forall_and]
    exact ⟨⟨by decide, by decide⟩, by decide⟩

theorem source_wiring_closed_top : (sourceWires.take 57).all sourceWireClosed = true := by
  decide

theorem source_wiring_closed_pulses :
    ((sourceWires.drop 57).take 41).all sourceWireClosed = true := by decide

theorem source_wiring_closed_counter :
    ((sourceWires.drop 98).take 14).all sourceWireClosed = true := by decide

theorem source_wiring_closed_vector :
    (sourceWires.drop 112).all sourceWireClosed = true := by decide

theorem source_wiring_closed : sourceWiringClosed = true := by
  have hs : sourceWires = sourceWires.take 57 ++ (sourceWires.drop 57).take 41 ++
      (sourceWires.drop 98).take 14 ++ sourceWires.drop 112 := by rfl
  change sourceWires.all sourceWireClosed = true
  rw [hs, List.all_append, List.all_append, List.all_append]
  rw [source_wiring_closed_top, source_wiring_closed_pulses,
    source_wiring_closed_counter, source_wiring_closed_vector]
  rfl

theorem source_selector_binding : sourceSelectors.all sourceSelectorBound = true := by decide

theorem source_tag_links_agree : sourceTagLinksAgree = true := by decide

theorem source_sync_and_valid_share_selection :
    sourceTagName 1036 = some "valid_sel" ∧
    sourceTagName 1038 = some "valid_sel" ∧
    (⟨1020, 1036, 1, 1051, 1⟩ : SourceWire) ∈ sourceWires ∧
    (⟨1020, 1038, 1, 1049, 1⟩ : SourceWire) ∈ sourceWires := by decide

theorem source_pulse_valid_ignores_run_directly :
    (⟨1059, 1203, 1, 1072, 1⟩ : SourceWire) ∈ sourceWires ∧
    (⟨1059, 1076, 1, 1072, 2⟩ : SourceWire) ∈ sourceWires ∧
    (⟨1059, 1072, 1, 1087, 1⟩ : SourceWire) ∈ sourceWires ∧
    (sourceWires.filter fun w => w.system == 1059 && w.target == 1072).length = 2 := by
  decide

theorem source_pipeline_latencies :
    sourceSyncLatency = 6 ∧ sourceDataLatency = 6 ∧ sourceValidLatency = 6 ∧
    sourceVectorValueLatency = 2 ∧ sourceCompareLatencyAt 1130 = 1 ∧
    sourceDelayAt 1025 = 1 ∧ sourceDelayAt 1026 = 2 ∧
    sourceDelayAt 1028 = 2 ∧ sourceDelayAt 1029 = 2 ∧
    sourceDelayAt 1027 = 2 := by decide

theorem source_muxes_are_full_precision :
    sourceMuxes.all (fun m => m.fullPrecision && m.latency == 0 && !m.enable) = true := by
  decide

theorem source_delays_do_not_stall :
    sourceDelays.all (fun d => !d.reset && !d.enable) = true := by decide

theorem source_register_configuration :
    sourceRegisters.all (fun r => r.width == 32 && r.binaryPoint == 0 &&
      r.arithmeticType == 0 && r.delay == 0 && r.initialValue == 0 &&
      r.period == 1 && r.simulationPort && r.fromProcessor) = true := by decide

theorem source_counter_configuration :
    sourceCounters = [
      ⟨1083, .freeRunning, "1", 1, 1, 32, 0, true, false, true, 1⟩,
      ⟨1085, .freeRunning, "1", 0, 1, 32, 0, true, true, true, 1⟩,
      ⟨1086, .freeRunning, "1", 1, 1, 32, 0, true, true, true, 1⟩,
      ⟨1095, .countLimited, "vec_len-1", 0, 1, 32, 0, true, true, false, 1⟩,
      ⟨1132, .countLimited, "num_vectors-1", 0, 1, 32, 0, true, true, true, 1⟩
    ] := by decide

/-- Complete static structural scope plus the key externally visible source
    choices. The checker independently binds these literal tables to the XML. -/
theorem structure_contract :
    sourcePublicPorts .input =
      [("tvg_sel", 1), ("sync_in", 2), ("data_in", 3), ("valid_in", 4)] ∧
    sourcePublicPorts .output = [("sync_out", 1), ("data_out", 2), ("valid_out", 3)] ∧
    sourceControlBits = [("enable", 0), ("data_sel", 1), ("valid_sel", 2),
      ("inj_vector", 3), ("inj_counter", 4), ("rst", 5)] ∧
    sourceNodes.length = 128 ∧ sourceWires.length = 146 ∧
    sourceWiringClosed = true ∧ sourceTagLinksAgree = true ∧
    sourceSelectors.all sourceSelectorBound = true ∧
    sourceSyncLatency = 6 ∧ sourceDataLatency = 6 ∧ sourceValidLatency = 6 ∧
    sourceCompareLatencyAt 1130 = 1 ∧ sourceVectorValueLatency = 2 ∧
    sourceMuxes.all (fun m => m.fullPrecision && m.latency == 0 && !m.enable) = true ∧
    sourceRegisters.all (fun r => r.width == 32 && r.binaryPoint == 0 &&
      r.arithmeticType == 0 && r.delay == 0 && r.initialValue == 0 &&
      r.period == 1 && r.simulationPort && r.fromProcessor) = true ∧
    sourceBindings = [(1090, "vec_len", "len"), (1106, "num_vectors", "len")] ∧
    sourceMaskDefault = 139264 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl,
    source_wiring_closed, source_tag_links_agree, source_selector_binding,
    by decide, by decide, by decide, by decide, by decide,
    source_muxes_are_full_precision, source_register_configuration,
    by decide, by decide⟩

end Casper.VaccTvg

