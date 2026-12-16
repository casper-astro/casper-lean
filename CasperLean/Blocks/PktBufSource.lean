import Std

/-! Static facts transcribed from the pinned pkt_buf SLX graph.
The Python source checker binds these declarations and snapshots to original bytes.
This module proves properties of represented source structure, not MATLAB or vendor execution.
-/

namespace Casper.PktBuf.Source

def catalogEntry : String := "casper_library_communications/pkt_buf"

def sourceRevision : String := "a56efef5066d816749dc5829c07173ad4dae4bdf"

def catalogSID : Nat := 87

def libraryDefaults : Nat × Nat := (10, 5)

def inputPorts : List (Nat × String × Nat) :=
  [(1, "d_in", 88),
   (2, "valid_in", 89),
   (3, "dest_ip_0", 90),
   (4, "eof_in", 91),
   (5, "discard_in", 92),
   (6, "ack_out", 93)]

def outputPorts : List (Nat × String × Nat) :=
  [(1, "data", 369),
   (2, "valid", 370),
   (3, "ip_addr", 371),
   (4, "eof", 372),
   (5, "discard", 373),
   (6, "buffer_overflow", 374),
   (7, "buffer_empty", 375),
   (8, "ack_in", 376),
   (9, "status_out", 377)]

def topWires : List (Nat × Nat × Nat × Nat) :=
  [(123, 1, 139, 1),
   (139, 1, 319, 10),
   (104, 1, 160, 1),
   (103, 1, 177, 4),
   (102, 1, 367, 2),
   (100, 1, 177, 2),
   (100, 1, 169, 1),
   (100, 1, 367, 1),
   (172, 1, 166, 1),
   (172, 1, 94, 2),
   (122, 1, 323, 5),
   (174, 1, 156, 1),
   (121, 1, 138, 1),
   (138, 1, 319, 9),
   (124, 1, 177, 5),
   (115, 1, 143, 1),
   (108, 1, 171, 1),
   (120, 1, 142, 1),
   (118, 1, 146, 1),
   (93, 1, 104, 1),
   (117, 1, 145, 1),
   (116, 1, 144, 1),
   (114, 1, 140, 1),
   (119, 1, 147, 1),
   (131, 1, 136, 1),
   (127, 1, 148, 1),
   (113, 1, 149, 1),
   (110, 1, 150, 1),
   (111, 1, 151, 1),
   (109, 1, 155, 1),
   (112, 1, 137, 1),
   (137, 1, 319, 8),
   (107, 1, 96, 4),
   (106, 1, 96, 3),
   (105, 1, 96, 2),
   (101, 1, 96, 1),
   (141, 1, 366, 4),
   (152, 1, 366, 3),
   (154, 1, 366, 2),
   (153, 1, 366, 1),
   (125, 1, 176, 1),
   (175, 1, 158, 1),
   (175, 1, 372, 1),
   (173, 1, 170, 1),
   (173, 1, 369, 1),
   (177, 5, 163, 1),
   (146, 1, 322, 6),
   (155, 1, 319, 7),
   (151, 1, 319, 6),
   (150, 1, 319, 5),
   (145, 1, 322, 5),
   (144, 1, 322, 4),
   (143, 1, 322, 3),
   (142, 1, 322, 2),
   (140, 1, 322, 1),
   (149, 1, 319, 4),
   (147, 1, 319, 3),
   (136, 1, 319, 2),
   (148, 1, 319, 1),
   (364, 1, 3355, 1),
   (99, 1, 323, 4),
   (323, 1, 159, 1),
   (323, 1, 371, 1),
   (177, 2, 157, 1),
   (177, 2, 370, 1),
   (177, 1, 173, 1),
   (177, 1, 175, 1),
   (177, 1, 174, 1),
   (367, 1, 177, 3),
   (367, 1, 165, 1),
   (367, 1, 94, 1),
   (171, 1, 176, 2),
   (323, 4, 168, 1),
   (177, 3, 376, 1),
   (91, 1, 102, 1),
   (90, 1, 161, 1),
   (90, 1, 323, 1),
   (89, 1, 100, 1),
   (88, 1, 172, 1),
   (176, 1, 162, 1),
   (176, 1, 323, 2),
   (176, 1, 323, 3),
   (323, 3, 164, 1),
   (177, 4, 167, 1),
   (94, 1, 177, 1),
   (92, 1, 103, 1),
   (98, 1, 95, 1),
   (95, 1, 3356, 1),
   (96, 1, 377, 1),
   (96, 1, 95, 2),
   (130, 1, 141, 1),
   (130, 1, 107, 1),
   (128, 1, 152, 1),
   (128, 1, 106, 1),
   (126, 1, 105, 1),
   (126, 1, 154, 1),
   (129, 1, 153, 1),
   (129, 1, 101, 1),
   (132, 1, 321, 2),
   (134, 1, 321, 1),
   (135, 1, 320, 2),
   (133, 1, 320, 1),
   (320, 1, 375, 1),
   (321, 1, 364, 1),
   (321, 1, 374, 1),
   (97, 1, 373, 1)]

def dataWidth : Nat := 64

def eofBit : Nat := 64

def annotatedMinimumPacketWords : Nat := 3

def diagnosticZeroPrefixWidth : Nat := 23

def statusWidth : Nat := 4

theorem public_interface_shape : inputPorts.length = 6 ∧ outputPorts.length = 9 := by decide

theorem mask_defaults : libraryDefaults = (10, 5) := rfl

theorem public_wiring :
    (173, 1, 369, 1) ∈ topWires ∧
    (177, 2, 370, 1) ∈ topWires ∧
    (323, 1, 371, 1) ∈ topWires ∧
    (175, 1, 372, 1) ∈ topWires ∧
    (177, 3, 376, 1) ∈ topWires ∧
    (96, 1, 377, 1) ∈ topWires := by decide

theorem header_fetch_source :
    (177, 1, 174, 1) ∈ topWires ∧
    (174, 1, 156, 1) ∈ topWires ∧
    (122, 1, 323, 5) ∈ topWires ∧ eofBit = 64 := by decide

theorem discard_output_constant : (97, 1, 373, 1) ∈ topWires := by decide

theorem status_padding_width : diagnosticZeroPrefixWidth + statusWidth = 27 := by decide


end Casper.PktBuf.Source
