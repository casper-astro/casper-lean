import CasperLean.Blocks.XengDescramble4AntModel

/-! Normalized, byte-anchored source inventory and explicit model mapping.

The companion Python checker parses the pinned XML snapshots and checks every
literal node, endpoint and edge below against that extraction. The kernel checks
the structural facts and the links to the resolved Lean transition. Neither that
checker nor these structural theorems prove MATLAB evaluation, vendor primitive
execution, or a semantic equivalence from raw XML to the Lean circuit.

Raw edges retain observation branches and local Goto/From nodes. Their routing
labels remain in source nodes; this inventory is not an executable Netlist.
Composite SIDs such as "1080:1" are retained verbatim.
-/
namespace Casper.Blocks.XengDescramble4Ant

structure SourceNode where
  sid : String
  name : String
  kind : String
  primitive : String
  port : Nat
  routingTag : String
  childSystem : Nat
  deriving DecidableEq, Repr

structure SourceWire where
  fromSid : String
  fromPort : Nat
  toSid : String
  toPort : Nat
  deriving DecidableEq, Repr

structure SourceSystem where
  sid : Nat
  nodes : List SourceNode
  wires : List SourceWire
  deriving DecidableEq, Repr

def sourceSystem928 : SourceSystem :=
  { sid := 928
    nodes := [
      ⟨"929", "acc", "Inport", "", 1, "", 0⟩,
      ⟨"930", "valid", "Inport", "", 2, "", 0⟩,
      ⟨"931", "sync", "Inport", "", 3, "", 0⟩,
      ⟨"932", "win_valid", "Inport", "", 4, "", 0⟩,
      ⟨"933", "Constant2", "Reference", "xbsIndex_r4/Constant", 0, "", 0⟩,
      ⟨"934", "Constant3", "Reference", "xbsIndex_r4/Constant", 0, "", 0⟩,
      ⟨"935", "Delay1", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"936", "Delay2", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"937", "Delay3", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"938", "Delay4", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"939", "Delay5", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"940", "Delay6", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"941", "Dual Port RAM", "Reference", "xbsIndex_r4/Dual Port RAM", 0, "", 0⟩,
      ⟨"942", "From1", "From", "", 0, "start_read", 0⟩,
      ⟨"943", "From10", "From", "", 0, "start_read", 0⟩,
      ⟨"944", "From2", "From", "", 0, "start_read", 0⟩,
      ⟨"945", "From3", "From", "", 0, "start_read", 0⟩,
      ⟨"946", "From4", "From", "", 0, "valid_out", 0⟩,
      ⟨"947", "From5", "From", "", 0, "valid_out", 0⟩,
      ⟨"948", "From6", "From", "", 0, "sync_in", 0⟩,
      ⟨"949", "From7", "From", "", 0, "sync_in", 0⟩,
      ⟨"950", "From8", "From", "", 0, "sync_in", 0⟩,
      ⟨"951", "Gateway Out1", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"952", "Gateway Out10", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"953", "Gateway Out11", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"954", "Gateway Out17", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"955", "Gateway Out19", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"956", "Gateway Out2", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"957", "Gateway Out20", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"958", "Gateway Out3", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"959", "Gateway Out4", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"960", "Gateway Out5", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"961", "Gateway Out6", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"962", "Gateway Out7", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"963", "Gateway Out8", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"964", "Gateway Out9", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"965", "Goto1", "Goto", "", 0, "valid_out", 0⟩,
      ⟨"966", "Goto10", "Goto", "", 0, "start_read", 0⟩,
      ⟨"967", "Goto2", "Goto", "", 0, "sync_in", 0⟩,
      ⟨"968", "Logical", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"969", "Register", "Reference", "xbsIndex_r4/Register", 0, "", 0⟩,
      ⟨"970", "Scope1", "Scope", "", 0, "", 0⟩,
      ⟨"971", "Scope6", "Scope", "", 0, "", 0⟩,
      ⟨"972", "Terminator1", "Terminator", "", 0, "", 0⟩,
      ⟨"973", "read_ctrl", "SubSystem", "", 0, "", 973⟩,
      ⟨"995", "write_ctrl", "SubSystem", "", 0, "", 995⟩,
      ⟨"1107", "x_cast", "SubSystem", "", 0, "", 1107⟩,
      ⟨"1150", "ReadArmed", "Reference", "xbsIndex_r4/Register", 0, "", 0⟩,
      ⟨"1151", "ValidGate", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1143", "acc_out", "Outport", "", 1, "", 0⟩,
      ⟨"1144", "valid_out", "Outport", "", 2, "", 0⟩,
      ⟨"1145", "sync_out", "Outport", "", 3, "", 0⟩]
    wires := [
      ⟨"953", 1, "970", 8⟩,
      ⟨"930", 1, "995", 3⟩,
      ⟨"930", 1, "940", 1⟩,
      ⟨"931", 1, "995", 1⟩,
      ⟨"931", 1, "967", 1⟩,
      ⟨"995", 2, "953", 1⟩,
      ⟨"995", 2, "941", 4⟩,
      ⟨"973", 1, "941", 1⟩,
      ⟨"973", 1, "936", 1⟩,
      ⟨"973", 1, "964", 1⟩,
      ⟨"941", 1, "951", 1⟩,
      ⟨"941", 1, "1143", 1⟩,
      ⟨"935", 1, "1151", 1⟩,
      ⟨"1150", 1, "1151", 2⟩,
      ⟨"1151", 1, "956", 1⟩,
      ⟨"1151", 1, "1144", 1⟩,
      ⟨"933", 1, "941", 3⟩,
      ⟨"995", 4, "952", 1⟩,
      ⟨"995", 4, "941", 6⟩,
      ⟨"995", 4, "937", 1⟩,
      ⟨"934", 1, "941", 2⟩,
      ⟨"995", 3, "1107", 1⟩,
      ⟨"929", 1, "995", 2⟩,
      ⟨"941", 2, "972", 1⟩,
      ⟨"957", 1, "971", 3⟩,
      ⟨"955", 1, "971", 2⟩,
      ⟨"954", 1, "971", 1⟩,
      ⟨"951", 1, "971", 4⟩,
      ⟨"956", 1, "971", 5⟩,
      ⟨"958", 1, "971", 6⟩,
      ⟨"963", 1, "970", 3⟩,
      ⟨"961", 1, "970", 2⟩,
      ⟨"960", 1, "970", 1⟩,
      ⟨"959", 1, "970", 4⟩,
      ⟨"962", 1, "970", 5⟩,
      ⟨"964", 1, "970", 6⟩,
      ⟨"952", 1, "970", 7⟩,
      ⟨"936", 1, "957", 1⟩,
      ⟨"937", 1, "955", 1⟩,
      ⟨"938", 1, "954", 1⟩,
      ⟨"968", 1, "958", 1⟩,
      ⟨"968", 1, "1145", 1⟩,
      ⟨"968", 1, "1150", 1⟩,
      ⟨"968", 1, "1150", 2⟩,
      ⟨"969", 1, "968", 2⟩,
      ⟨"932", 1, "995", 4⟩,
      ⟨"932", 1, "939", 1⟩,
      ⟨"995", 1, "966", 1⟩,
      ⟨"943", 1, "973", 1⟩,
      ⟨"942", 1, "968", 1⟩,
      ⟨"944", 1, "969", 2⟩,
      ⟨"945", 1, "959", 1⟩,
      ⟨"973", 2, "965", 1⟩,
      ⟨"946", 1, "935", 1⟩,
      ⟨"947", 1, "962", 1⟩,
      ⟨"948", 1, "960", 1⟩,
      ⟨"949", 1, "969", 1⟩,
      ⟨"950", 1, "969", 3⟩,
      ⟨"939", 1, "963", 1⟩,
      ⟨"940", 1, "961", 1⟩,
      ⟨"1107", 1, "941", 5⟩,
      ⟨"1107", 1, "938", 1⟩] }

def sourceSystem973 : SourceSystem :=
  { sid := 973
    nodes := [
      ⟨"974", "start", "Inport", "", 1, "", 0⟩,
      ⟨"975", "Constant1", "Reference", "xbsIndex_r4/Constant", 0, "", 0⟩,
      ⟨"976", "Constant2", "Reference", "xbsIndex_r4/Constant", 0, "", 0⟩,
      ⟨"977", "Gateway Out1", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"978", "Gateway Out2", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"979", "Gateway Out4", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"980", "Gateway Out5", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"981", "Gateway Out6", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"982", "Gateway Out7", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"983", "Gateway Out8", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"984", "Inverter3", "Reference", "xbsIndex_r4/Inverter", 0, "", 0⟩,
      ⟨"985", "Logical1", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"986", "Logical7", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"987", "Register", "Reference", "xbsIndex_r4/Register", 0, "", 0⟩,
      ⟨"988", "Relational1", "Reference", "xbsIndex_r4/Relational", 0, "", 0⟩,
      ⟨"989", "Relational3", "Reference", "xbsIndex_r4/Relational", 0, "", 0⟩,
      ⟨"990", "Scope1", "Scope", "", 0, "", 0⟩,
      ⟨"991", "element", "Reference", "xbsIndex_r4/Counter", 0, "", 0⟩,
      ⟨"992", "ship_element_delay", "Reference", "xbsIndex_r4/Counter", 0, "", 0⟩,
      ⟨"993", "read_addr", "Outport", "", 1, "", 0⟩,
      ⟨"994", "enable", "Outport", "", 2, "", 0⟩]
    wires := [
      ⟨"974", 1, "986", 1⟩,
      ⟨"974", 1, "980", 1⟩,
      ⟨"974", 1, "991", 1⟩,
      ⟨"974", 1, "987", 2⟩,
      ⟨"991", 1, "982", 1⟩,
      ⟨"991", 1, "989", 2⟩,
      ⟨"991", 1, "993", 1⟩,
      ⟨"991", 1, "978", 1⟩,
      ⟨"975", 1, "989", 1⟩,
      ⟨"976", 1, "988", 1⟩,
      ⟨"992", 1, "988", 2⟩,
      ⟨"992", 1, "981", 1⟩,
      ⟨"986", 1, "992", 1⟩,
      ⟨"988", 1, "983", 1⟩,
      ⟨"988", 1, "986", 2⟩,
      ⟨"988", 1, "985", 1⟩,
      ⟨"982", 1, "990", 5⟩,
      ⟨"979", 1, "990", 4⟩,
      ⟨"980", 1, "990", 1⟩,
      ⟨"981", 1, "990", 2⟩,
      ⟨"983", 1, "990", 3⟩,
      ⟨"977", 1, "990", 6⟩,
      ⟨"978", 1, "990", 7⟩,
      ⟨"985", 1, "979", 1⟩,
      ⟨"985", 1, "994", 1⟩,
      ⟨"985", 1, "977", 1⟩,
      ⟨"985", 1, "991", 2⟩,
      ⟨"987", 1, "984", 1⟩,
      ⟨"984", 1, "985", 2⟩,
      ⟨"989", 1, "987", 1⟩,
      ⟨"989", 1, "987", 3⟩] }

def sourceSystem995 : SourceSystem :=
  { sid := 995
    nodes := [
      ⟨"996", "sync", "Inport", "", 1, "", 0⟩,
      ⟨"997", "data_in", "Inport", "", 2, "", 0⟩,
      ⟨"998", "xeng_valid", "Inport", "", 3, "", 0⟩,
      ⟨"999", "window_valid", "Inport", "", 4, "", 0⟩,
      ⟨"1000", "AddSub", "Reference", "xbsIndex_r4/AddSub", 0, "", 0⟩,
      ⟨"1001", "Constant", "Reference", "xbsIndex_r4/Constant", 0, "", 0⟩,
      ⟨"1002", "Constant1", "Reference", "xbsIndex_r4/Constant", 0, "", 0⟩,
      ⟨"1003", "Constant3", "Reference", "xbsIndex_r4/Constant", 0, "", 0⟩,
      ⟨"1004", "Constant5", "Reference", "xbsIndex_r4/Constant", 0, "", 0⟩,
      ⟨"1005", "Constant7", "Reference", "xbsIndex_r4/Constant", 0, "", 0⟩,
      ⟨"1006", "Convert", "Reference", "xbsIndex_r4/Convert", 0, "", 0⟩,
      ⟨"1007", "Counter3", "Reference", "xbsIndex_r4/Counter", 0, "", 0⟩,
      ⟨"1008", "Delay", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1009", "Delay1", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1010", "Delay2", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1011", "Delay3", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1012", "Delay4", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1013", "Delay5", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1014", "Delay6", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1015", "From1", "From", "", 0, "rst_in", 0⟩,
      ⟨"1016", "From10", "From", "", 0, "last_triangle", 0⟩,
      ⟨"1017", "From11", "From", "", 0, "rst", 0⟩,
      ⟨"1018", "From13", "From", "", 0, "valid", 0⟩,
      ⟨"1019", "From14", "From", "", 0, "valid", 0⟩,
      ⟨"1020", "From15", "From", "", 0, "blank_it", 0⟩,
      ⟨"1021", "From16", "From", "", 0, "valid", 0⟩,
      ⟨"1022", "From17", "From", "", 0, "blank_it", 0⟩,
      ⟨"1023", "From18", "From", "", 0, "rst_in", 0⟩,
      ⟨"1024", "From19", "From", "", 0, "valid_in", 0⟩,
      ⟨"1025", "From2", "From", "", 0, "rst_in", 0⟩,
      ⟨"1026", "From20", "From", "", 0, "rst_in", 0⟩,
      ⟨"1027", "From21", "From", "", 0, "valid_in", 0⟩,
      ⟨"1028", "From22", "From", "", 0, "valid_in", 0⟩,
      ⟨"1029", "From23", "From", "", 0, "valid_in", 0⟩,
      ⟨"1030", "From24", "From", "", 0, "last_triangle", 0⟩,
      ⟨"1031", "From25", "From", "", 0, "data_in", 0⟩,
      ⟨"1032", "From3", "From", "", 0, "rst", 0⟩,
      ⟨"1033", "From4", "From", "", 0, "last_triangle", 0⟩,
      ⟨"1034", "From6", "From", "", 0, "pos_cnt", 0⟩,
      ⟨"1035", "From8", "From", "", 0, "last_triangle", 0⟩,
      ⟨"1036", "Gateway Out1", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"1037", "Gateway Out2", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"1038", "Gateway Out3", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"1039", "Gateway Out4", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"1040", "Gateway Out5", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"1041", "Gateway Out6", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"1042", "Gateway Out7", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"1043", "Gateway Out8", "Reference", "xbsIndex_r4/Gateway Out", 0, "", 0⟩,
      ⟨"1044", "Goto1", "Goto", "", 0, "blank_it", 0⟩,
      ⟨"1045", "Goto2", "Goto", "", 0, "rst_in", 0⟩,
      ⟨"1046", "Goto3", "Goto", "", 0, "pos_cnt", 0⟩,
      ⟨"1047", "Goto4", "Goto", "", 0, "last_triangle", 0⟩,
      ⟨"1048", "Goto5", "Goto", "", 0, "valid_in", 0⟩,
      ⟨"1049", "Goto6", "Goto", "", 0, "data_in", 0⟩,
      ⟨"1050", "Goto7", "Goto", "", 0, "valid", 0⟩,
      ⟨"1051", "Goto8", "Goto", "", 0, "rst", 0⟩,
      ⟨"1052", "Inverter", "Reference", "xbsIndex_r4/Inverter", 0, "", 0⟩,
      ⟨"1053", "Inverter2", "Reference", "xbsIndex_r4/Inverter", 0, "", 0⟩,
      ⟨"1054", "Inverter3", "Reference", "xbsIndex_r4/Inverter", 0, "", 0⟩,
      ⟨"1055", "Logical", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1056", "Logical1", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1057", "Logical2", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1058", "Logical3", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1059", "Logical5", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1060", "Logical6", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1061", "Logical7", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1062", "Mux", "Reference", "xbsIndex_r4/Mux", 0, "", 0⟩,
      ⟨"1063", "Relational", "Reference", "xbsIndex_r4/Relational", 0, "", 0⟩,
      ⟨"1064", "Relational1", "Reference", "xbsIndex_r4/Relational", 0, "", 0⟩,
      ⟨"1065", "Relational3", "Reference", "xbsIndex_r4/Relational", 0, "", 0⟩,
      ⟨"1066", "Relational4", "Reference", "xbsIndex_r4/Relational", 0, "", 0⟩,
      ⟨"1067", "element_number", "Reference", "xbsIndex_r4/Counter", 0, "", 0⟩,
      ⟨"1068", "line_number", "Reference", "xbsIndex_r4/Counter", 0, "", 0⟩,
      ⟨"1069", "negate1", "Reference", "xbsIndex_r4/Negate", 0, "", 0⟩,
      ⟨"1070", "negate2", "Reference", "xbsIndex_r4/Negate", 0, "", 0⟩,
      ⟨"1071", "negate3", "Reference", "xbsIndex_r4/Negate", 0, "", 0⟩,
      ⟨"1072", "negate4", "Reference", "xbsIndex_r4/Negate", 0, "", 0⟩,
      ⟨"1073", "negedge_delay", "SubSystem", "", 0, "", 1073⟩,
      ⟨"1082", "posedge", "SubSystem", "", 0, "", 1082⟩,
      ⟨"1083", "posedge1", "SubSystem", "", 0, "", 1083⟩,
      ⟨"1084", "remux", "Reference", "xbsIndex_r4/Concat", 0, "", 0⟩,
      ⟨"1085", "repack1", "SubSystem", "", 0, "", 1085⟩,
      ⟨"1086", "repack2", "SubSystem", "", 0, "", 1086⟩,
      ⟨"1087", "repack3", "SubSystem", "", 0, "", 1087⟩,
      ⟨"1088", "repack4", "SubSystem", "", 0, "", 1088⟩,
      ⟨"1089", "sel_conj", "Reference", "xbsIndex_r4/Mux", 0, "", 0⟩,
      ⟨"1090", "slice1", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1091", "slice2", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1092", "slice3", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1093", "slice4", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1094", "tap_number", "Reference", "xbsIndex_r4/Counter", 0, "", 0⟩,
      ⟨"1095", "unpack1", "SubSystem", "", 0, "", 1095⟩,
      ⟨"1096", "unpack2", "SubSystem", "", 0, "", 1096⟩,
      ⟨"1097", "unpack3", "SubSystem", "", 0, "", 1097⟩,
      ⟨"1098", "unpack4", "SubSystem", "", 0, "", 1098⟩,
      ⟨"1099", "wr_ctl_debug", "Scope", "", 0, "", 0⟩,
      ⟨"1100", "start_readout", "Outport", "", 1, "", 0⟩,
      ⟨"1101", "write_addr", "Outport", "", 2, "", 0⟩,
      ⟨"1102", "data_out", "Outport", "", 3, "", 0⟩,
      ⟨"1103", "enable", "Outport", "", 4, "", 0⟩]
    wires := [
      ⟨"1022", 1, "1041", 1⟩,
      ⟨"1021", 1, "1043", 1⟩,
      ⟨"1065", 1, "1083", 1⟩,
      ⟨"1061", 1, "1038", 1⟩,
      ⟨"1061", 1, "1103", 1⟩,
      ⟨"1038", 1, "1099", 8⟩,
      ⟨"1019", 1, "1061", 2⟩,
      ⟨"1054", 1, "1061", 1⟩,
      ⟨"1020", 1, "1054", 1⟩,
      ⟨"1053", 1, "1059", 2⟩,
      ⟨"1018", 1, "1059", 1⟩,
      ⟨"1059", 1, "1007", 2⟩,
      ⟨"1017", 1, "1007", 1⟩,
      ⟨"1035", 1, "1053", 1⟩,
      ⟨"1062", 1, "1037", 1⟩,
      ⟨"1062", 1, "1101", 1⟩,
      ⟨"1016", 1, "1062", 1⟩,
      ⟨"1007", 1, "1062", 2⟩,
      ⟨"1002", 1, "1042", 1⟩,
      ⟨"1002", 1, "1062", 3⟩,
      ⟨"1058", 1, "1044", 1⟩,
      ⟨"1066", 1, "1058", 1⟩,
      ⟨"1034", 1, "1036", 1⟩,
      ⟨"1004", 1, "1066", 1⟩,
      ⟨"1033", 1, "1039", 1⟩,
      ⟨"1032", 1, "1040", 1⟩,
      ⟨"1025", 1, "1067", 1⟩,
      ⟨"1015", 1, "1068", 1⟩,
      ⟨"1026", 1, "1094", 1⟩,
      ⟨"1037", 1, "1099", 7⟩,
      ⟨"1036", 1, "1099", 6⟩,
      ⟨"1043", 1, "1099", 3⟩,
      ⟨"1041", 1, "1099", 2⟩,
      ⟨"1040", 1, "1099", 1⟩,
      ⟨"1039", 1, "1099", 4⟩,
      ⟨"1042", 1, "1099", 5⟩,
      ⟨"1094", 1, "1006", 1⟩,
      ⟨"1094", 1, "1066", 2⟩,
      ⟨"1094", 1, "1063", 2⟩,
      ⟨"1000", 1, "1064", 2⟩,
      ⟨"1001", 1, "1063", 1⟩,
      ⟨"1064", 1, "1052", 1⟩,
      ⟨"1006", 1, "1064", 1⟩,
      ⟨"1052", 1, "1047", 1⟩,
      ⟨"1052", 1, "1058", 2⟩,
      ⟨"1068", 1, "1000", 2⟩,
      ⟨"1055", 1, "1068", 2⟩,
      ⟨"1067", 1, "1065", 1⟩,
      ⟨"1067", 1, "1010", 1⟩,
      ⟨"1003", 1, "1065", 2⟩,
      ⟨"1060", 1, "1094", 2⟩,
      ⟨"1005", 1, "1000", 1⟩,
      ⟨"1012", 1, "1050", 1⟩,
      ⟨"1023", 1, "1013", 1⟩,
      ⟨"1024", 1, "1012", 1⟩,
      ⟨"1013", 1, "1051", 1⟩,
      ⟨"1027", 1, "1067", 2⟩,
      ⟨"1028", 1, "1055", 2⟩,
      ⟨"1029", 1, "1060", 2⟩,
      ⟨"1063", 1, "1060", 1⟩,
      ⟨"1063", 1, "1055", 1⟩,
      ⟨"1083", 1, "1100", 1⟩,
      ⟨"1010", 1, "1046", 1⟩,
      ⟨"1072", 1, "1088", 2⟩,
      ⟨"1098", 2, "1072", 1⟩,
      ⟨"1098", 1, "1088", 1⟩,
      ⟨"1093", 1, "1098", 1⟩,
      ⟨"1071", 1, "1087", 2⟩,
      ⟨"1097", 2, "1071", 1⟩,
      ⟨"1097", 1, "1087", 1⟩,
      ⟨"1092", 1, "1097", 1⟩,
      ⟨"1086", 1, "1084", 2⟩,
      ⟨"1070", 1, "1086", 2⟩,
      ⟨"1096", 2, "1070", 1⟩,
      ⟨"1096", 1, "1086", 1⟩,
      ⟨"1091", 1, "1096", 1⟩,
      ⟨"1085", 1, "1084", 1⟩,
      ⟨"1069", 1, "1085", 2⟩,
      ⟨"1095", 2, "1069", 1⟩,
      ⟨"1095", 1, "1085", 1⟩,
      ⟨"1090", 1, "1095", 1⟩,
      ⟨"1084", 1, "1089", 3⟩,
      ⟨"1089", 1, "1102", 1⟩,
      ⟨"1014", 1, "1093", 1⟩,
      ⟨"1014", 1, "1092", 1⟩,
      ⟨"1014", 1, "1091", 1⟩,
      ⟨"1014", 1, "1090", 1⟩,
      ⟨"1014", 1, "1089", 2⟩,
      ⟨"1087", 1, "1084", 4⟩,
      ⟨"1088", 1, "1084", 3⟩,
      ⟨"1030", 1, "1089", 1⟩,
      ⟨"1031", 1, "1014", 1⟩,
      ⟨"1073", 1, "1057", 1⟩,
      ⟨"1057", 1, "1009", 1⟩,
      ⟨"999", 1, "1082", 1⟩,
      ⟨"999", 1, "1073", 1⟩,
      ⟨"1008", 1, "1056", 1⟩,
      ⟨"1082", 1, "1056", 2⟩,
      ⟨"998", 1, "1057", 2⟩,
      ⟨"1056", 1, "1045", 1⟩,
      ⟨"996", 1, "1008", 1⟩,
      ⟨"1009", 1, "1048", 1⟩,
      ⟨"997", 1, "1011", 1⟩,
      ⟨"1011", 1, "1049", 1⟩] }

def sourceSystem1073 : SourceSystem :=
  { sid := 1073
    nodes := [
      ⟨"1074", "in", "Inport", "", 1, "", 0⟩,
      ⟨"1075", "Constant5", "Reference", "xbsIndex_r4/Constant", 0, "", 0⟩,
      ⟨"1076", "Counter3", "Reference", "xbsIndex_r4/Counter", 0, "", 0⟩,
      ⟨"1077", "Delay", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1078", "Logical", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1079", "Relational5", "Reference", "xbsIndex_r4/Relational", 0, "", 0⟩,
      ⟨"1080", "negedge", "SubSystem", "", 0, "", 1080⟩,
      ⟨"1081", "out", "Outport", "", 1, "", 0⟩]
    wires := [
      ⟨"1077", 1, "1078", 2⟩,
      ⟨"1078", 1, "1081", 1⟩,
      ⟨"1076", 1, "1079", 1⟩,
      ⟨"1075", 1, "1079", 2⟩,
      ⟨"1079", 1, "1078", 3⟩,
      ⟨"1079", 1, "1076", 2⟩,
      ⟨"1074", 1, "1080", 1⟩,
      ⟨"1074", 1, "1078", 1⟩,
      ⟨"1074", 1, "1077", 1⟩,
      ⟨"1080", 1, "1076", 1⟩] }

def sourceSystem1080 : SourceSystem :=
  { sid := 1080
    nodes := [
      ⟨"1080:1", "in", "Inport", "", 1, "", 0⟩,
      ⟨"1080:2", "Delay", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1080:3", "Inverter", "Reference", "xbsIndex_r4/Inverter", 0, "", 0⟩,
      ⟨"1080:4", "edge_op", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1080:5", "out", "Outport", "", 1, "", 0⟩]
    wires := [
      ⟨"1080:3", 1, "1080:4", 1⟩,
      ⟨"1080:4", 1, "1080:5", 1⟩,
      ⟨"1080:1", 1, "1080:3", 1⟩,
      ⟨"1080:1", 1, "1080:2", 1⟩,
      ⟨"1080:2", 1, "1080:4", 2⟩] }

def sourceSystem1082 : SourceSystem :=
  { sid := 1082
    nodes := [
      ⟨"1082:1", "in", "Inport", "", 1, "", 0⟩,
      ⟨"1082:2", "Delay", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1082:3", "Inverter", "Reference", "xbsIndex_r4/Inverter", 0, "", 0⟩,
      ⟨"1082:4", "edge_op", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1082:5", "out", "Outport", "", 1, "", 0⟩]
    wires := [
      ⟨"1082:3", 1, "1082:4", 1⟩,
      ⟨"1082:4", 1, "1082:5", 1⟩,
      ⟨"1082:1", 1, "1082:3", 1⟩,
      ⟨"1082:1", 1, "1082:2", 1⟩,
      ⟨"1082:2", 1, "1082:4", 2⟩] }

def sourceSystem1083 : SourceSystem :=
  { sid := 1083
    nodes := [
      ⟨"1083:1", "in", "Inport", "", 1, "", 0⟩,
      ⟨"1083:2", "Delay", "Reference", "xbsIndex_r4/Delay", 0, "", 0⟩,
      ⟨"1083:3", "Inverter", "Reference", "xbsIndex_r4/Inverter", 0, "", 0⟩,
      ⟨"1083:4", "edge_op", "Reference", "xbsIndex_r4/Logical", 0, "", 0⟩,
      ⟨"1083:5", "out", "Outport", "", 1, "", 0⟩]
    wires := [
      ⟨"1083:3", 1, "1083:4", 1⟩,
      ⟨"1083:4", 1, "1083:5", 1⟩,
      ⟨"1083:1", 1, "1083:3", 1⟩,
      ⟨"1083:1", 1, "1083:2", 1⟩,
      ⟨"1083:2", 1, "1083:4", 2⟩] }

def sourceSystem1085 : SourceSystem :=
  { sid := 1085
    nodes := [
      ⟨"1085:1", "re", "Inport", "", 1, "", 0⟩,
      ⟨"1085:2", "im", "Inport", "", 2, "", 0⟩,
      ⟨"1085:3", "concat", "Reference", "xbsIndex_r4/Concat", 0, "", 0⟩,
      ⟨"1085:4", "force_im", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1085:5", "force_re", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1085:6", "c", "Outport", "", 1, "", 0⟩]
    wires := [
      ⟨"1085:5", 1, "1085:3", 1⟩,
      ⟨"1085:4", 1, "1085:3", 2⟩,
      ⟨"1085:1", 1, "1085:5", 1⟩,
      ⟨"1085:3", 1, "1085:6", 1⟩,
      ⟨"1085:2", 1, "1085:4", 1⟩] }

def sourceSystem1086 : SourceSystem :=
  { sid := 1086
    nodes := [
      ⟨"1086:1", "re", "Inport", "", 1, "", 0⟩,
      ⟨"1086:2", "im", "Inport", "", 2, "", 0⟩,
      ⟨"1086:3", "concat", "Reference", "xbsIndex_r4/Concat", 0, "", 0⟩,
      ⟨"1086:4", "force_im", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1086:5", "force_re", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1086:6", "c", "Outport", "", 1, "", 0⟩]
    wires := [
      ⟨"1086:5", 1, "1086:3", 1⟩,
      ⟨"1086:4", 1, "1086:3", 2⟩,
      ⟨"1086:1", 1, "1086:5", 1⟩,
      ⟨"1086:3", 1, "1086:6", 1⟩,
      ⟨"1086:2", 1, "1086:4", 1⟩] }

def sourceSystem1087 : SourceSystem :=
  { sid := 1087
    nodes := [
      ⟨"1087:1", "re", "Inport", "", 1, "", 0⟩,
      ⟨"1087:2", "im", "Inport", "", 2, "", 0⟩,
      ⟨"1087:3", "concat", "Reference", "xbsIndex_r4/Concat", 0, "", 0⟩,
      ⟨"1087:4", "force_im", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1087:5", "force_re", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1087:6", "c", "Outport", "", 1, "", 0⟩]
    wires := [
      ⟨"1087:5", 1, "1087:3", 1⟩,
      ⟨"1087:4", 1, "1087:3", 2⟩,
      ⟨"1087:1", 1, "1087:5", 1⟩,
      ⟨"1087:3", 1, "1087:6", 1⟩,
      ⟨"1087:2", 1, "1087:4", 1⟩] }

def sourceSystem1088 : SourceSystem :=
  { sid := 1088
    nodes := [
      ⟨"1088:1", "re", "Inport", "", 1, "", 0⟩,
      ⟨"1088:2", "im", "Inport", "", 2, "", 0⟩,
      ⟨"1088:3", "concat", "Reference", "xbsIndex_r4/Concat", 0, "", 0⟩,
      ⟨"1088:4", "force_im", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1088:5", "force_re", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1088:6", "c", "Outport", "", 1, "", 0⟩]
    wires := [
      ⟨"1088:5", 1, "1088:3", 1⟩,
      ⟨"1088:4", 1, "1088:3", 2⟩,
      ⟨"1088:1", 1, "1088:5", 1⟩,
      ⟨"1088:3", 1, "1088:6", 1⟩,
      ⟨"1088:2", 1, "1088:4", 1⟩] }

def sourceSystem1095 : SourceSystem :=
  { sid := 1095
    nodes := [
      ⟨"1095:1", "c", "Inport", "", 1, "", 0⟩,
      ⟨"1095:2", "force_im", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1095:3", "force_re", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1095:4", "slice_im", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1095:5", "slice_re", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1095:6", "re", "Outport", "", 1, "", 0⟩,
      ⟨"1095:7", "im", "Outport", "", 2, "", 0⟩]
    wires := [
      ⟨"1095:5", 1, "1095:3", 1⟩,
      ⟨"1095:4", 1, "1095:2", 1⟩,
      ⟨"1095:3", 1, "1095:6", 1⟩,
      ⟨"1095:2", 1, "1095:7", 1⟩,
      ⟨"1095:1", 1, "1095:5", 1⟩,
      ⟨"1095:1", 1, "1095:4", 1⟩] }

def sourceSystem1096 : SourceSystem :=
  { sid := 1096
    nodes := [
      ⟨"1096:1", "c", "Inport", "", 1, "", 0⟩,
      ⟨"1096:2", "force_im", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1096:3", "force_re", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1096:4", "slice_im", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1096:5", "slice_re", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1096:6", "re", "Outport", "", 1, "", 0⟩,
      ⟨"1096:7", "im", "Outport", "", 2, "", 0⟩]
    wires := [
      ⟨"1096:5", 1, "1096:3", 1⟩,
      ⟨"1096:4", 1, "1096:2", 1⟩,
      ⟨"1096:3", 1, "1096:6", 1⟩,
      ⟨"1096:2", 1, "1096:7", 1⟩,
      ⟨"1096:1", 1, "1096:5", 1⟩,
      ⟨"1096:1", 1, "1096:4", 1⟩] }

def sourceSystem1097 : SourceSystem :=
  { sid := 1097
    nodes := [
      ⟨"1097:1", "c", "Inport", "", 1, "", 0⟩,
      ⟨"1097:2", "force_im", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1097:3", "force_re", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1097:4", "slice_im", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1097:5", "slice_re", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1097:6", "re", "Outport", "", 1, "", 0⟩,
      ⟨"1097:7", "im", "Outport", "", 2, "", 0⟩]
    wires := [
      ⟨"1097:5", 1, "1097:3", 1⟩,
      ⟨"1097:4", 1, "1097:2", 1⟩,
      ⟨"1097:3", 1, "1097:6", 1⟩,
      ⟨"1097:2", 1, "1097:7", 1⟩,
      ⟨"1097:1", 1, "1097:5", 1⟩,
      ⟨"1097:1", 1, "1097:4", 1⟩] }

def sourceSystem1098 : SourceSystem :=
  { sid := 1098
    nodes := [
      ⟨"1098:1", "c", "Inport", "", 1, "", 0⟩,
      ⟨"1098:2", "force_im", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1098:3", "force_re", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1098:4", "slice_im", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1098:5", "slice_re", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1098:6", "re", "Outport", "", 1, "", 0⟩,
      ⟨"1098:7", "im", "Outport", "", 2, "", 0⟩]
    wires := [
      ⟨"1098:5", 1, "1098:3", 1⟩,
      ⟨"1098:4", 1, "1098:2", 1⟩,
      ⟨"1098:3", 1, "1098:6", 1⟩,
      ⟨"1098:2", 1, "1098:7", 1⟩,
      ⟨"1098:1", 1, "1098:5", 1⟩,
      ⟨"1098:1", 1, "1098:4", 1⟩] }

def sourceSystem1107 : SourceSystem :=
  { sid := 1107
    nodes := [
      ⟨"1108", "in", "Inport", "", 1, "", 0⟩,
      ⟨"1109", "Concat", "Reference", "xbsIndex_r4/Concat", 0, "", 0⟩,
      ⟨"1110", "Convert", "Reference", "xbsIndex_r4/Convert", 0, "", 0⟩,
      ⟨"1111", "Convert1", "Reference", "xbsIndex_r4/Convert", 0, "", 0⟩,
      ⟨"1112", "Convert2", "Reference", "xbsIndex_r4/Convert", 0, "", 0⟩,
      ⟨"1113", "Convert3", "Reference", "xbsIndex_r4/Convert", 0, "", 0⟩,
      ⟨"1114", "Convert4", "Reference", "xbsIndex_r4/Convert", 0, "", 0⟩,
      ⟨"1115", "Convert5", "Reference", "xbsIndex_r4/Convert", 0, "", 0⟩,
      ⟨"1116", "Convert6", "Reference", "xbsIndex_r4/Convert", 0, "", 0⟩,
      ⟨"1117", "Convert7", "Reference", "xbsIndex_r4/Convert", 0, "", 0⟩,
      ⟨"1118", "Slice", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1119", "Slice1", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1120", "Slice2", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1121", "Slice3", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1122", "Slice4", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1123", "Slice5", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1124", "Slice6", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1125", "Slice7", "Reference", "xbsIndex_r4/Slice", 0, "", 0⟩,
      ⟨"1126", "force_re", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1127", "force_re1", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1128", "force_re10", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1129", "force_re11", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1130", "force_re12", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1131", "force_re13", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1132", "force_re14", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1133", "force_re15", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1134", "force_re2", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1135", "force_re3", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1136", "force_re4", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1137", "force_re5", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1138", "force_re6", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1139", "force_re7", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1140", "force_re8", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1141", "force_re9", "Reference", "xbsIndex_r4/Reinterpret", 0, "", 0⟩,
      ⟨"1142", "out", "Outport", "", 1, "", 0⟩]
    wires := [
      ⟨"1134", 1, "1109", 1⟩,
      ⟨"1110", 1, "1134", 1⟩,
      ⟨"1111", 1, "1135", 1⟩,
      ⟨"1126", 1, "1110", 1⟩,
      ⟨"1127", 1, "1111", 1⟩,
      ⟨"1118", 1, "1126", 1⟩,
      ⟨"1108", 1, "1118", 1⟩,
      ⟨"1108", 1, "1124", 1⟩,
      ⟨"1108", 1, "1125", 1⟩,
      ⟨"1108", 1, "1123", 1⟩,
      ⟨"1108", 1, "1122", 1⟩,
      ⟨"1108", 1, "1121", 1⟩,
      ⟨"1108", 1, "1120", 1⟩,
      ⟨"1108", 1, "1119", 1⟩,
      ⟨"1109", 1, "1142", 1⟩,
      ⟨"1119", 1, "1127", 1⟩,
      ⟨"1135", 1, "1109", 2⟩,
      ⟨"1112", 1, "1137", 1⟩,
      ⟨"1136", 1, "1112", 1⟩,
      ⟨"1120", 1, "1136", 1⟩,
      ⟨"1113", 1, "1139", 1⟩,
      ⟨"1138", 1, "1113", 1⟩,
      ⟨"1121", 1, "1138", 1⟩,
      ⟨"1114", 1, "1141", 1⟩,
      ⟨"1140", 1, "1114", 1⟩,
      ⟨"1122", 1, "1140", 1⟩,
      ⟨"1115", 1, "1129", 1⟩,
      ⟨"1128", 1, "1115", 1⟩,
      ⟨"1123", 1, "1128", 1⟩,
      ⟨"1116", 1, "1131", 1⟩,
      ⟨"1130", 1, "1116", 1⟩,
      ⟨"1124", 1, "1130", 1⟩,
      ⟨"1117", 1, "1133", 1⟩,
      ⟨"1132", 1, "1117", 1⟩,
      ⟨"1125", 1, "1132", 1⟩,
      ⟨"1137", 1, "1109", 3⟩,
      ⟨"1139", 1, "1109", 4⟩,
      ⟨"1141", 1, "1109", 5⟩,
      ⟨"1129", 1, "1109", 6⟩,
      ⟨"1131", 1, "1109", 7⟩,
      ⟨"1133", 1, "1109", 8⟩] }

def sourceSystems : List SourceSystem :=
  [sourceSystem928, sourceSystem973, sourceSystem995, sourceSystem1073, sourceSystem1080, sourceSystem1082, sourceSystem1083, sourceSystem1085, sourceSystem1086, sourceSystem1087, sourceSystem1088, sourceSystem1095, sourceSystem1096, sourceSystem1097, sourceSystem1098, sourceSystem1107]

def sourceNodeCount : Nat := (sourceSystems.map (fun s => s.nodes.length)).sum
def sourceWireCount : Nat := (sourceSystems.map (fun s => s.wires.length)).sum

def sourceInputs : List (Nat × String) :=
  sourceSystem928.nodes.filterMap fun n =>
    if n.kind = "Inport" then some (n.port, n.name) else none

def sourceOutputs : List (Nat × String) :=
  sourceSystem928.nodes.filterMap fun n =>
    if n.kind = "Outport" then some (n.port, n.name) else none

def sourceFunctionalChildren : List (String × Nat) :=
  sourceSystem928.nodes.filterMap fun n =>
    if n.childSystem = 0 then none else some (n.sid, n.childSystem)

def sourceMaskDefaults : List (String × String) :=
  [("n_bits", "8"), ("acc_len", "256"), ("demux_factor", "1")]

def sourceRamSettings : List (String × String) :=
  [("depth", "(num_elements+1)*demux_factor"), ("distributed_mem", "Block RAM"), ("en_a", "off"), ("en_b", "off"), ("initVector", "[1:36*8]"), ("init_a", "0"), ("init_b", "0"), ("latency", "2"), ("rst_a", "off"), ("rst_b", "off"), ("write_mode_A", "No Read On Write"), ("write_mode_B", "No Read On Write")]

def sourceValidityDelaySettings : List (String × String) :=
  [("en", "off"), ("latency", "2"), ("rst", "off")]

def sourceSyncDelaySettings : List (String × String) :=
  [("arith_type", "Unsigned"), ("bin_pt", "0"), ("en", "off"), ("inputs", "2"), ("latency", "2"), ("logical_function", "AND"), ("n_bits", "16"), ("precision", "Full")]

def sourceSyncRegisterSettings : List (String × String) :=
  [("en", "on"), ("init", "0"), ("rst", "on")]

def sourceReadArmedSettings : List (String × String) :=
  [("en", "on"), ("init", "0"), ("rst", "off")]

def sourceValidGateSettings : List (String × String) :=
  [("arith_type", "Unsigned"), ("bin_pt", "0"), ("en", "off"), ("inputs", "2"),
   ("latency", "0"), ("logical_function", "AND"), ("n_bits", "16"), ("precision", "Full")]

/-- Public functional routes; the complete raw graph is retained above. -/
def sourceTopConnections : List SourceWire :=
  [⟨"929", 1, "995", 2⟩, ⟨"930", 1, "995", 3⟩,
   ⟨"931", 1, "995", 1⟩, ⟨"932", 1, "995", 4⟩,
   ⟨"995", 2, "941", 4⟩, ⟨"995", 4, "941", 6⟩,
   ⟨"995", 3, "1107", 1⟩, ⟨"973", 1, "941", 1⟩,
   ⟨"1107", 1, "941", 5⟩, ⟨"941", 1, "1143", 1⟩,
   ⟨"935", 1, "1151", 1⟩, ⟨"1150", 1, "1151", 2⟩,
   ⟨"968", 1, "1150", 1⟩, ⟨"968", 1, "1150", 2⟩,
   ⟨"1151", 1, "1144", 1⟩, ⟨"968", 1, "1145", 1⟩]

structure SourceProvenance where
  catalogEntry : String
  maskSID : Nat
  sourceRevision : String
  sourceRef : String
  sourceRefKind : String
  deriving DecidableEq, Repr

def sourceProvenance : SourceProvenance :=
  ⟨"casper_library_correlator/xeng_descramble_4ant", 928,
   "e34036bdf1b0abb6ae836053ebd91ffd550894d4", "refs/heads/fix/nonb4-xeng", "branch"⟩

inductive ExternalBoundary where
  | rawMatlabExpressions
  | xmlToResolvedSemantics
  | primitiveStartupAndPriority
  | unequalWidthRamAddressing
  | initializationVectorInterpretation
  | mixedPortCollisionInterpretation
  | vendorAndPhysicalExecution
  deriving DecidableEq, Repr

/-- These are disclosed external obligations, not assumptions of the behavior
proofs. Their presence does not assert that any external implementation meets
those obligations. In particular the source leaves Delay initialization unset. -/
def externalSourceBoundaries : List ExternalBoundary :=
  [.rawMatlabExpressions, .xmlToResolvedSemantics, .primitiveStartupAndPriority,
   .unequalWidthRamAddressing, .initializationVectorInterpretation,
   .mixedPortCollisionInterpretation, .vendorAndPhysicalExecution]

/-- The exact represented layout. The source checker independently compares all
node/wire literals to the pinned XML; this theorem checks only their Lean data. -/
theorem generated_layout :
    sourceSystems.map SourceSystem.sid =
      [928, 973, 995, 1073, 1080, 1082, 1083, 1085,
       1086, 1087, 1088, 1095, 1096, 1097, 1098, 1107] ∧
    sourceSystems.length = 16 ∧ sourceNodeCount = 283 ∧ sourceWireCount = 307 := by
  decide

theorem public_interface :
    sourceInputs = [(1, "acc"), (2, "valid"), (3, "sync"), (4, "win_valid")] ∧
    sourceOutputs = [(1, "acc_out"), (2, "valid_out"), (3, "sync_out")] := by
  decide

theorem source_functional_children :
    sourceFunctionalChildren = [("973", 973), ("995", 995), ("1107", 1107)] := by
  decide

theorem source_top_connections :
    sourceTopConnections.all (fun w => decide (w ∈ sourceSystem928.wires)) = true := by
  decide

/-- Direct compilation-failure contract pinning the extracted mask defaults
and top-level RAM/delay/register parameters. -/
theorem source_settings_contract :
    sourceMaskDefaults = [("n_bits", "8"), ("acc_len", "256"), ("demux_factor", "1")] ∧
    sourceRamSettings =
      [("depth", "(num_elements+1)*demux_factor"), ("distributed_mem", "Block RAM"),
       ("en_a", "off"), ("en_b", "off"), ("initVector", "[1:36*8]"),
       ("init_a", "0"), ("init_b", "0"), ("latency", "2"),
       ("rst_a", "off"), ("rst_b", "off"),
       ("write_mode_A", "No Read On Write"), ("write_mode_B", "No Read On Write")] ∧
    sourceValidityDelaySettings = [("en", "off"), ("latency", "2"), ("rst", "off")] ∧
    sourceSyncDelaySettings =
      [("arith_type", "Unsigned"), ("bin_pt", "0"), ("en", "off"), ("inputs", "2"),
       ("latency", "2"), ("logical_function", "AND"), ("n_bits", "16"), ("precision", "Full")] ∧
    sourceSyncRegisterSettings = [("en", "on"), ("init", "0"), ("rst", "on")] ∧
    sourceReadArmedSettings = [("en", "on"), ("init", "0"), ("rst", "off")] ∧
    sourceValidGateSettings =
      [("arith_type", "Unsigned"), ("bin_pt", "0"), ("en", "off"), ("inputs", "2"),
       ("latency", "0"), ("logical_function", "AND"), ("n_bits", "16"), ("precision", "Full")] := by
  decide

/-- Direct compilation-failure contract pinning per-subsystem node/wire counts
and boundary routing across the read, write, window-extension, and cast
subsystems. -/
theorem source_subsystem_topology_contract :
    sourceSystems.map (fun s => (s.sid, s.nodes.length, s.wires.length)) =
      [(928, 52, 62), (973, 21, 31), (995, 100, 104), (1073, 8, 10),
       (1080, 5, 5), (1082, 5, 5), (1083, 5, 5),
       (1085, 6, 5), (1086, 6, 5), (1087, 6, 5), (1088, 6, 5),
       (1095, 7, 6), (1096, 7, 6), (1097, 7, 6), (1098, 7, 6),
       (1107, 35, 41)] ∧
    ([⟨"974", 1, "986", 1⟩, ⟨"974", 1, "980", 1⟩, ⟨"974", 1, "991", 1⟩,
      ⟨"974", 1, "987", 2⟩, ⟨"991", 1, "993", 1⟩, ⟨"985", 1, "994", 1⟩] : List SourceWire).all
      (fun w => decide (w ∈ sourceSystem973.wires)) = true ∧
    ([⟨"996", 1, "1008", 1⟩, ⟨"997", 1, "1011", 1⟩, ⟨"998", 1, "1057", 2⟩,
      ⟨"999", 1, "1073", 1⟩, ⟨"999", 1, "1082", 1⟩,
      ⟨"1083", 1, "1100", 1⟩, ⟨"1062", 1, "1101", 1⟩,
      ⟨"1089", 1, "1102", 1⟩, ⟨"1061", 1, "1103", 1⟩] : List SourceWire).all
      (fun w => decide (w ∈ sourceSystem995.wires)) = true ∧
    ([⟨"1074", 1, "1080", 1⟩, ⟨"1074", 1, "1078", 1⟩, ⟨"1074", 1, "1077", 1⟩,
      ⟨"1080", 1, "1076", 1⟩, ⟨"1078", 1, "1081", 1⟩] : List SourceWire).all
      (fun w => decide (w ∈ sourceSystem1073.wires)) = true ∧
    ([⟨"1108", 1, "1118", 1⟩, ⟨"1108", 1, "1125", 1⟩,
      ⟨"1134", 1, "1109", 1⟩, ⟨"1133", 1, "1109", 8⟩,
      ⟨"1109", 1, "1142", 1⟩] : List SourceWire).all
      (fun w => decide (w ∈ sourceSystem1107.wires)) = true := by
  decide

/-- A provenance/boundary declaration, not a proof about remote file contents
or the behavior of MATLAB, an HDL implementation, or a vendor simulator. -/
theorem provenance_boundary :
    sourceProvenance.catalogEntry = "casper_library_correlator/xeng_descramble_4ant" ∧
    sourceProvenance.maskSID = 928 ∧
    sourceProvenance.sourceRevision = "e34036bdf1b0abb6ae836053ebd91ffd550894d4" ∧
    sourceProvenance.sourceRef = "refs/heads/fix/nonb4-xeng" ∧
    sourceProvenance.sourceRefKind = "branch" ∧
    externalSourceBoundaries =
      [.rawMatlabExpressions, .xmlToResolvedSemantics, .primitiveStartupAndPriority,
       .unequalWidthRamAddressing, .initializationVectorInterpretation,
       .mixedPortCollisionInterpretation, .vendorAndPhysicalExecution] := by
  decide

/-- Resolved parameter mapping used by the executable model. Equality to these
formulas is proved inside Lean; evaluation of the original mask is external. -/
theorem resolved_parameter_mapping (c : Config) :
    c.laneBits = (2 * c.nBits + ((if c.accLen ≤ 1 then 0 else (c.accLen - 1).log2 + 1 : Nat) : Int) + 1).toNat ∧
    c.paddedBits = 2 ^ ceilLog2 c.laneBits ∧
    c.binaryPoint = 2 * (c.nBits - 1) ∧
    c.shipDelay = c.accLen / (3 * c.demux.factor) - 1 ∧
    c.shipCount = (if c.shipDelay = 0 then 10 * c.demux.factor - 1 else 10 * c.demux.factor) ∧
    c.pulseLength = 2 * c.accLen ∧
    (familyReadConfig c).delay = c.shipDelay ∧
    (familyReadConfig c).cutoff = c.shipCount ∧
    (familyWriteConfig c).pulseLength = c.pulseLength := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Port-A has 11*d narrow words and port-B has 11 wide words in the resolved
unequal-width RAM convention. This is an explicit primitive boundary. -/
theorem resolved_ram_geometry (c : Config) :
    c.readBits * c.demux.factor = c.writeBits ∧
    (11 * c.demux.factor) / c.demux.factor = 11 := by
  constructor
  · exact demux_preserves_width c
  · cases hd : c.demux <;> simp [Demux.factor]

/-- Every physical port-A address uses a member of the literal [1:288] vector.
The total image constructor's behavior outside this domain is unobserved. -/
theorem initial_address_within_literal_vector (c : Config) (a : Nat)
    (ha : a < 11 * c.demux.factor) : a < 288 := by
  cases hd : c.demux <;> simp only [hd, Demux.factor] at ha <;> omega

theorem resolved_initialization_rule (c : Config) (a : Nat) :
    sourceInitialNarrow c a = min (a + 1) (2 ^ c.readBits - 1) := rfl

/-- Source port roles are linked to actual typed model fields. The Option in
accOut marks unresolved data, independently of the physical valid signal. -/
theorem resolved_interface_mapping (c : Config) (i : Input c) (s : MachineState c) :
    i.controls.valid = i.valid ∧ i.controls.sync = i.sync ∧
    i.controls.window = i.winValid ∧
    (observe c s).accOut = s.sample2 ∧
    (observe c s).validOut = (s.valid2 && s.readArmed) ∧
    (observe c s).syncOut = s.sync2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The represented child composition uses pre-clock values for all controls,
RAM addresses and data, then advances each clocked component simultaneously. -/
theorem resolved_child_composition (c : Config) (t : Nat) (i : Input c)
    (s : MachineState c) :
    (transition c t i s).write = writeStep (familyWriteConfig c) i.controls s.write ∧
    (transition c t i s).read = readStep (familyReadConfig c) (startRead s.write) s.read ∧
    (transition c t i s).syncLatch = syncStep i.sync (startRead s.write) s.syncLatch ∧
    (transition c t i s).memory = nextMemory c s ∧
    (transition c t i s).sample1 = ramSample c s ∧
    (transition c t i s).sample2 = s.sample1 ∧
    (transition c t i s).valid1 = readFire (familyReadConfig c) s.read ∧
    (transition c t i s).valid2 = s.valid1 ∧
    (transition c t i s).sync1 = (startRead s.write && s.syncLatch) ∧
    (transition c t i s).readArmed = (s.readArmed || s.sync2) ∧
    (transition c t i s).sync2 = s.sync1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Casper.Blocks.XengDescramble4Ant
