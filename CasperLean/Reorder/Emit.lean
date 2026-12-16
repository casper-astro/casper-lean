/-
  Lean -> Verilog emitter for the cycle model (`ReorderProof.HW.*`).

  Each emitted line is a transcription of one Lean definition (named in the comment next to
  it); every latency is computed by the `Lat.*` functions below, which are proved equal (rfl)
  to the latencies the theorems use.  `rdly #(W,L)` is `HW.dly L 0`; `mem`/`spram` are
  `reg` arrays written with non-blocking assignment and read combinationally before the edge
  (read-before-write, old data on a cross-port collision, i.e. `cr t old = old`).

  Usage (from `ReorderProof/`):
    lake env lean --run ReorderProof/Emit.lean <outdir> <name> <variant stock|patched>
        <db 0|1> <n_bits> <ml> <bl> <fl> <n_inputs> <map: comma-separated>
-/
import CasperLean.Reorder.HW.Top

set_option linter.unusedSectionVars false

namespace Reorder
namespace Emit

/-! ### Latencies, shared with the cycle model -/
namespace Lat
def ipP (ml rep : ℕ) : ℕ := 2 + ml + rep
def o2P (ml rep : ℕ) : ℕ := ml + 1 + rep
def dbP (ml rep : ℕ) : ℕ := ml + rep
def o1P (ml rep : ℕ) : ℕ := 2 + ml + rep
def post (bl fl : ℕ) (db : Bool) : ℕ := bl + (if db then 2 else 0) + fl
end Lat

section
variable {N ni : ℕ} {β : Type} [NeZero N] (c : HW.Cfg N ni β)
theorem lat_ip : c.P = Lat.ipP c.ml c.rep := rfl
theorem lat_o2 : c.o2P = Lat.o2P c.ml c.rep := rfl
theorem lat_db : c.dbP = Lat.dbP c.ml c.rep := rfl
theorem lat_o1 : c.o1P = Lat.o1P c.ml c.rep := rfl
theorem lat_ipD : c.ipD = Lat.ipP c.ml c.rep + Lat.post c.bl c.fl false := by
  simp [HW.Cfg.ipD, Lat.post, lat_ip]
theorem lat_dbD : c.dbD = Lat.dbP c.ml c.rep + Lat.post c.bl c.fl true := by
  simp [HW.Cfg.dbD, HW.Cfg.csp, Lat.post, lat_db]; omega
theorem lat_K : c.K = 2 * c.ml + 3 := rfl
end

/-- `compute_order(map)`: the least `r ≥ 1` with `map^r = id` (0 if none within `N!`
  steps, i.e. not a permutation). -/
def order (m : List ℕ) : ℕ := Id.run do
  let n := m.length
  let ap (f : List ℕ) : List ℕ := f.map (fun i => m.getD i 0)
  let id0 := List.range n
  let mut f := m
  for r in [1:(Nat.factorial n + 1)] do
    if f == id0 then return r
    f := ap f
  return 0

def log2 (n : ℕ) : ℕ := Nat.log 2 n

/-- Saturation point of the generator's `current_map` power-up contents (`HW.genCm0`). -/
def cm0Sat (N : ℕ) : ℕ := N / 2 - 1

theorem cm0Sat_eq {N : ℕ} [NeZero N] (i : Fin N) :
    (HW.genCm0 N i).val = min i.val (cm0Sat N) := rfl

structure ECfg where
  name    : String
  patched : Bool
  db      : Bool
  nbits   : ℕ
  ml      : ℕ
  bl      : ℕ
  fl      : ℕ
  ni      : ℕ
  map     : List ℕ
  /-- data RAM power-up contents (`HW.Cfg.ram0`); missing entries are 0 -/
  ram0    : List ℕ := []

def s (n : ℕ) : String := toString n

def emit (e : ECfg) : String := Id.run do
  let N := e.map.length
  let k := log2 N
  let rep := log2 e.ni
  let ord := order e.map
  let drawing : HW.Drawing := HW.drawingOf e.db ord
  let W := e.nbits
  let L := e.bl + e.fl
  let P := match drawing with
    | .inPlace => Lat.ipP e.ml rep | .order2 => Lat.o2P e.ml rep
    | .dbl => Lat.dbP e.ml rep | .order1 => Lat.o1P e.ml rep
  let post := Lat.post e.bl e.fl (drawing == .dbl)
  let sbw := max 2 (Nat.clog 2 (N + 1))   -- sync_delay_en BitWidth
  let rd := e.name ++ "_rdly"
  let mut o := ""
  o := o ++ s!"// Emitted by ReorderProof/Emit.lean from the Lean cycle model.\n"
  o := o ++ s!"// drawing={repr drawing} order={ord} N={N} map_bits={k} variant={if e.patched then "patched" else "stock"}\n"
  o := o ++ s!"// P={P} post={post} D={P + post}\n"
  o := o ++ s!"module {rd} #(parameter W = 1, parameter L = 1) (input clk, input [W-1:0] d, output [W-1:0] q);\n"
  o := o ++ "  generate if (L == 0) begin : g0\n    assign q = d;\n  end else begin : g1\n"
  o := o ++ "    reg [W-1:0] r [0:L-1];\n    integer i;\n    initial for (i = 0; i < L; i = i + 1) r[i] = 0;\n"
  o := o ++ "    always @(posedge clk) begin\n      r[0] <= d;\n      for (i = 1; i < L; i = i + 1) r[i] <= r[i-1];\n    end\n"
  o := o ++ "    assign q = r[L-1];\n  end endgenerate\nendmodule\n\n"
  -- ports
  let mut ports := "input clk, input sync, input en"
  for l in List.range e.ni do ports := ports ++ s!", input [{W-1}:0] din{l}"
  ports := ports ++ ", output sync_out, output valid"
  for l in List.range e.ni do ports := ports ++ s!", output [{W-1}:0] dout{l}"
  o := o ++ s!"module {e.name}({ports});\n"
  -- map ROM function (map_mod / map1 init vector)
  let kk := max k 1
  o := o ++ s!"  function [{kk-1}:0] maprom(input [{kk-1}:0] a);\n    case (a)\n"
  for i in List.range N do o := o ++ s!"      {i}: maprom = {e.map.getD i 0};\n"
  o := o ++ "      default: maprom = 0;\n    endcase\n  endfunction\n"
  let dl (w L : ℕ) (inp out : String) : String :=
    s!"  wire [{w-1}:0] {out};\n  {rd} #({w},{L}) u_{out}(.clk(clk), .d({inp}), .q({out}));\n"
  -- sync_out path (HW.Cfg.psd / we0 / sdeCnt / syncOut)
  o := o ++ "  // sync_out path: Cfg.psd, Cfg.we0, Cfg.sdeCnt, Cfg.syncOut\n"
  o := o ++ dl 1 P "sync" "psd" ++ dl 1 P "en" "we0"
  o := o ++ s!"  reg [{sbw-1}:0] sde = 0;\n"
  o := o ++ s!"  always @(posedge clk) if (psd) sde <= {N}; else if (sde != 0 && (psd || we0)) sde <= sde - 1;\n"
  o := o ++ "  wire sdo = (sde == 1);\n" ++ dl 1 post "sdo" "so_q" ++ "  assign sync_out = so_q;\n"
  -- valid (delay_we1, delay_valid)
  o := o ++ "  // valid: delay_valid(post) . delay_we1(P)\n" ++ dl 1 P "en" "we1" ++ dl 1 post "we1" "vq"
  o := o ++ "  assign valid = vq;\n"
  if drawing != .order1 then
    -- control: Counter, sync_seen, address_sync (HW.ctl, addrSync, patchedFilter)
    let cw := if drawing == .inPlace then k else k + 1
    o := o ++ s!"  // control: HW.ctl / Cfg.ctr2 (Counter {cw} bits), sync_seen, address_sync\n"
    o := o ++ s!"  reg [{cw-1}:0] ctr = 0;\n  reg seen = 0;\n"
    o := o ++ s!"  wire [{kk-1}:0] cnt = ctr[{kk-1}:0];\n"
    if e.patched then
      o := o ++ s!"  wire asy = sync & (~seen | (en ? (cnt != {N-1}) : ((cnt != 0) & (cnt != {N-1}))));\n"
    else
      o := o ++ "  wire asy = sync;\n"
    o := o ++ "  always @(posedge clk) begin\n    seen <= seen | sync;\n"
    o := o ++ "    if (asy) ctr <= 0; else if (en) ctr <= ctr + 1;\n  end\n"
    if drawing == .inPlace then
      o := o ++ "  // in-place: Cfg.msb, edge, dsync, mapSrc, daddr0, daddr1, dmapSrc, den, wea, addra\n"
      o := o ++ s!"  wire msb = cnt[{kk-1}];\n" ++ dl 1 1 "msb" "msb_d" ++ "  wire edge_ = ~msb & msb_d;\n"
      o := o ++ dl 1 1 "asy" "dsync"
      o := o ++ "  reg map_src = 0;\n  always @(posedge clk) if (dsync) map_src <= 0; else if (edge_) map_src <= edge_;\n"
      o := o ++ dl kk 1 "cnt" "daddr0" ++ dl kk e.ml "daddr0" "daddr1" ++ dl 1 e.ml "map_src" "dmap_src"
      o := o ++ dl 1 (1 + e.ml) "en" "den" ++ dl 1 (e.ml + 2) "den" "wea" ++ dl kk (e.ml + 2) "daddr1" "addra"
      o := o ++ "  // current_map (Cfg.cmem, power-up HW.genCm0 = min(i, N/2-1)); port B read-first (Cfg.rawB, old data)\n"
      o := o ++ s!"  reg [{kk-1}:0] cm [0:{N-1}];\n  integer ci;\n  initial for (ci = 0; ci < {N}; ci = ci + 1) cm[ci] = (ci < {cm0Sat N}) ? ci : {cm0Sat N};\n"
      o := o ++ s!"  wire [{kk-1}:0] rawB = cm[daddr0];\n"
      o := o ++ dl kk e.ml "rawB" "doutb"
      o := o ++ dl kk 1 "(dmap_src ? doutb : daddr1)" "map_mux"
      o := o ++ dl kk e.ml "maprom(map_mux)" "map_mod" ++ dl kk 1 "map_mod" "dnew_map"
      o := o ++ "  always @(posedge clk) if (wea) cm[addra] <= dnew_map;\n"
      o := o ++ "  // data path: Cfg.ipAddr, ipWe, ipDin, ipDout\n"
      o := o ++ dl kk rep "map_mux" "baddr" ++ dl 1 (2 + e.ml) "en" "we2" ++ dl 1 rep "we2" "bwe"
    else if drawing == .order2 then
      o := o ++ "  // order 2: Cfg.sel, o2Mux, o2Addr, o2We\n"
      o := o ++ s!"  wire sel = ctr[{k}];\n"
      o := o ++ dl 1 e.ml "sel" "dsel" ++ dl kk e.ml "cnt" "dd0" ++ dl kk e.ml "maprom(cnt)" "dmap1"
      o := o ++ dl kk 1 "(dsel ? dmap1 : dd0)" "mux"
      o := o ++ dl kk rep "mux" "baddr" ++ dl 1 (e.ml + 1) "en" "we2" ++ dl 1 rep "we2" "bwe"
    else
      o := o ++ "  // double buffer: Cfg.sel, dbRw, dbWr, dbRd, dbWe, m1..m4, bram0/1, Mux5\n"
      o := o ++ s!"  wire sel = ctr[{k}];\n"
      o := o ++ dl 1 (e.ml + rep) "sel" "rw" ++ dl kk (e.ml + rep) "cnt" "wr"
      o := o ++ dl kk e.ml "maprom(cnt)" "map1" ++ dl kk rep "map1" "rd"
      o := o ++ dl 1 e.ml "en" "we2" ++ dl 1 rep "we2" "bwe"
      o := o ++ dl 1 1 "(rw ? bwe : 1'b0)" "m1" ++ dl 1 1 "(rw ? 1'b0 : bwe)" "m3"
      o := o ++ dl kk 1 "(rw ? wr : rd)" "m2" ++ dl kk 1 "(rw ? rd : wr)" "m4"
      o := o ++ dl 1 (L + 1) "rw" "d2"
  else
    o := o ++ "  // order 1: Cfg.o1We, o1Ctr (delay_bram_en_plus Counter)\n"
    o := o ++ dl 1 (2 + e.ml) "en" "we2" ++ dl 1 rep "we2" "bwe"
    o := o ++ s!"  reg [{kk-1}:0] baddr = 0;\n"
    o := o ++ s!"  always @(posedge clk) if (bwe) baddr <= (baddr == {N-1}) ? 0 : baddr + 1;\n"
  -- per lane data RAM(s)
  for l in List.range e.ni do
    o := o ++ dl W P s!"din{l}" s!"ddin{l}"
    if drawing == .dbl then
      o := o ++ dl W 1 s!"ddin{l}" s!"d1din{l}"
      for b in [0, 1] do
        let we := if b == 0 then "m3" else "m1"
        let ad := if b == 0 then "m4" else "m2"
        o := o ++ s!"  reg [{W-1}:0] bram{b}_{l} [0:{N-1}];\n  integer bi{b}_{l};\n"
        o := o ++ s!"  initial begin\n"
        for i in List.range N do o := o ++ s!"    bram{b}_{l}[{i}] = {e.ram0.getD i 0};\n"
        o := o ++ "  end\n"
        o := o ++ s!"  wire [{W-1}:0] rb{b}_{l} = bram{b}_{l}[{ad}];\n"
        o := o ++ s!"  always @(posedge clk) if ({we}) bram{b}_{l}[{ad}] <= d1din{l};\n"
        o := o ++ dl W L s!"rb{b}_{l}" s!"q{b}_{l}"
      o := o ++ dl W 1 s!"(d2 ? q0_{l} : q1_{l})" s!"mux5_{l}" ++ s!"  assign dout{l} = mux5_{l};\n"
    else
      o := o ++ s!"  reg [{W-1}:0] buf{l} [0:{N-1}];\n  integer bi{l};\n"
      o := o ++ s!"  initial begin\n"
      for i in List.range N do o := o ++ s!"    buf{l}[{i}] = {e.ram0.getD i 0};\n"
      o := o ++ "  end\n"
      o := o ++ s!"  wire [{W-1}:0] rb{l} = buf{l}[baddr];\n"
      o := o ++ s!"  always @(posedge clk) if (bwe) buf{l}[baddr] <= ddin{l};\n"
      o := o ++ dl W L s!"rb{l}" s!"q{l}" ++ s!"  assign dout{l} = q{l};\n"
  o := o ++ "endmodule\n"
  return o

end Emit
end Reorder

open Reorder.Emit in
def parseCfg (args : List String) : Option ECfg :=
  match args with
  | [name, v, db, nb, ml, bl, fl, ni, mp] =>
    some ⟨name, (v == "patched"), (db == "1"), nb.toNat!, ml.toNat!, bl.toNat!,
      fl.toNat!, ni.toNat!, (mp.splitOn ",").map String.toNat!, []⟩
  | [name, v, db, nb, ml, bl, fl, ni, mp, r0] =>
    some ⟨name, (v == "patched"), (db == "1"), nb.toNat!, ml.toNat!, bl.toNat!,
      fl.toNat!, ni.toNat!, (mp.splitOn ",").map String.toNat!, (r0.splitOn ",").map String.toNat!⟩
  | _ => none

open Reorder.Emit in
def emitOne (outdir : String) (e : ECfg) : IO Unit := do
  IO.FS.writeFile s!"{outdir}/{e.name}.v" (emit e)
  IO.println s!"wrote {outdir}/{e.name}.v order={order e.map}"

/-- `outdir name variant db nbits ml bl fl ni map`, or `outdir --batch file` with one
  whitespace-separated `name variant db nbits ml bl fl ni map` per line. -/
def main (args : List String) : IO Unit := do
  match args with
  | [outdir, "--batch", file] =>
    for line in (← IO.FS.lines file) do
      let ws := (line.splitOn " ").filter (· ≠ "")
      if ws.isEmpty || ws.head! == "#" then continue
      match parseCfg ws with
      | some e => emitOne outdir e
      | none => IO.eprintln s!"bad line: {line}"
  | outdir :: rest =>
    match parseCfg rest with
    | some e => emitOne outdir e
    | none => IO.eprintln "usage: outdir name stock|patched db nbits ml bl fl ni map"
  | _ => IO.eprintln "usage: outdir name stock|patched db nbits ml bl fl ni map | outdir --batch file"
