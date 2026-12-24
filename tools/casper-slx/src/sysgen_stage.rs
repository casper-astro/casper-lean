//! Single-primitive netlists. Lean owns the data semantics and one-based wiring.
//! Only fixed paths shift the sideband sync. Stateful controls can hold data.
use crate::{
    expr::Scope,
    params::Fields,
    slx::{Block, Kind},
    stages::{Flow, Output, StageSpec, StreamStage},
    sysgen,
};
use anyhow::{Context, Result, bail, ensure};

pub const HELPERS: &str = r#"
def primNet (op : Casper.HW.Prim) : Casper.HW.Netlist Nat where
  name := toString
  blocks := ((List.range op.arity).map fun j => (j + 2, .inport (j + 1))) ++
    [(0, op), (1, .outport 1)]
  wires := ((List.range op.arity).map fun j => ⟨j + 2, 1, 0, j + 1⟩) ++ [⟨0, 1, 1, 1⟩]

def pins {n : Nat} (tys : Fin n → Casper.HW.Ty) : Ports := ⟨Fin n, tys, true⟩

def pinBank {n : Nat} (tys : Fin n → Casper.HW.Ty) (x : Stream (pins tys)) (t : Nat) :
    Bridge.Bank :=
  (List.ofFn fun i : Fin n => Bridge.history (fun k => (x k).tv i) t).toArray

def noData (_ : Stream syncOnly) (_ : Nat) : Bridge.Bank := #[]

-- A source takes only a timing pulse. An enabled or stateful path without
-- a fixed latency exposes no delivery guarantee and emits a low pulse.
def inlineBlock {p : Ports} (op : Casper.HW.Prim) (enc : Stream p → Nat → Bridge.Bank)
    (ty : Casper.HW.Ty) (delay : Option Nat) : SimulinkBlock p (single ty) :=
  match delay with
  | some d => Bridge.dataBlock (.ok (primNet op)) enc (fun _ => 0) d
  | none => Bridge.lift (.ok (primNet op)) enc fun _ _ y =>
      ⟨fun _ => Bridge.unpack ty (y 0), false⟩

theorem inlineSpec {p : Ports} (op : Casper.HW.Prim) (enc : Stream p → Nat → Bridge.Bank)
    (ty : Casper.HW.Ty) (delay : Option Nat) :
    Spec (inlineBlock op enc ty delay) (fun x t =>
      ⟨fun _ => Bridge.unpack ty (Bridge.read ((primNet op).run (enc x t) t) 0 t),
       match delay with | some d => shift d false (pulses x) t | none => false⟩) := by
  cases delay <;> intro x <;> rfl

theorem inlineSync {p : Ports} (op : Casper.HW.Prim) (enc : Stream p → Nat → Bridge.Bank)
    (ty : Casper.HW.Ty) (d : Nat) (hp : p.hasSync = true) :
    SyncContract (inlineBlock op enc ty (some d)) d :=
  Bridge.data_sync (.ok (primNet op)) enc (fun _ => 0) d hp rfl

"#;

fn fixed(p: &Fields) -> Result<(Output, String)> {
    let out = if p.get("arith_type")? == "Boolean" {
        Output::Flag
    } else if sysgen::arith(p)? == ".unsigned" && p.int("bin_pt")? == 0 {
        Output::Packed(p.nat("n_bits")?.into())
    } else {
        Output::Fixed(
            p.nat("n_bits")?,
            p.int("bin_pt")?,
            sysgen::arith(p)? == ".signed",
        )
    };
    Ok((out, sysgen::ty(p)?))
}

pub fn resolve(i: usize, b: &Block, scope: &Scope) -> Result<StageSpec> {
    let p = Fields(&b.params, scope);
    let op = if b.kind == Kind::Constant {
        "Simulink Constant"
    } else {
        b.sysgen_op()
    };
    if matches!(op, "FIFO" | "LFSR" | "BitBasher")
        || (op == "Counter" && matches!(p.get("cnt_type")?, "Count Limited" | "Count limited"))
    {
        return crate::sysgen_ext::resolve(i, b, scope);
    }
    // Reinterpreting only signedness preserves the inherited binary point.
    // HW.Prim.reinterpret takes a literal bp, so use the bit-preserving
    // diagram adapter directly for this mask.
    if op == "Reinterpret" && !p.flag("force_bin_pt")? && p.flag("force_arith_type")? {
        let to = format!(
            "{{ ty with arith := {}, bool := false }}",
            sysgen::arith(&p)?
        );
        let block = format!("Diagram.reinterpretTy ty {to} rfl");
        return Ok(StageSpec::Streaming(StreamStage {
            imports: vec!["CasperLean.Core.NetlistPorts", "CasperLean.Core.Diagram"],
            flow: Flow::Primitive(1, Output::Derived),
            config: String::new(),
            spec: format!("@Diagram.reinterpretTy_bits ty {to} rfl"),
            sync: Some((0, format!("Diagram.reinterpretTy_sync ty {to} rfl"))),
            block,
        }));
    }
    let literal = if b.kind == Kind::Constant {
        Some(sysgen::literal(&p)?)
    } else {
        None
    };
    let term = if let Some((term, _, _)) = &literal {
        term.clone()
    } else {
        sysgen::inline_primitive(b, scope)?
    };
    let enabled = b.params.contains_key("en") && p.flag("en")?;
    let mut n = match op {
        "Constant" | "Simulink Constant" => 0,
        "Logical" => p.nat("inputs")?,
        "Concat" => p.nat("num_inputs")?,
        "Mux" => p
            .nat("inputs")?
            .checked_add(1)
            .ok_or_else(|| anyhow::anyhow!("Mux arity overflow"))?,
        "Mult" | "AddSub" | "Relational" => 2,
        "Counter" => {
            u32::from(p.flag("rst")?) + 2 * u32::from(p.flag("load_pin")?) + u32::from(enabled)
        }
        "Register" => 1 + u32::from(p.flag("rst")?) + u32::from(enabled),
        "Dual Port RAM" => bail!("Dual Port RAM requires two output lanes"),
        _ => 1,
    };
    ensure!(
        n <= 65536 && (!matches!(op, "Mux" | "Concat" | "Logical") || n >= 2),
        "invalid {op} arity {n}"
    );
    if enabled && !matches!(op, "Register" | "Counter") {
        n += 1;
    }
    let latency = match op {
        "Register" if n > 1 => None,
        "Counter" if n > 0 => None,
        _ if enabled => None,
        "Register" => Some(1),
        "Constant" | "Simulink Constant" | "Slice" | "Concat" | "Reinterpret" | "Counter"
        | "Scale" | "Assert" => Some(0),
        _ => Some(p.nat("latency")?),
    };
    let first = if n == 1 { "ty" } else { "(tys 0)" };
    let packed = |width: u32| (Output::Packed(width.into()), format!("(packed {width})"));
    let derived = |ty: String| (Output::Derived, ty);
    let (out, ty) = match op {
        "Simulink Constant" => {
            let (_, ty, out) = literal.context("missing Constant literal")?;
            (out, ty)
        }
        "Constant" | "Convert" | "Negate" | "ROM" | "Assert" => fixed(&p)?,
        "Counter" => packed(p.nat("n_bits")?),
        "Slice" if p.get("mode")? == "Two Bit Locations" => {
            let (hi, lo) = (p.int("bit1")?, p.int("bit0")?);
            derived(format!("(packed ((ty.w : Int) + ({hi}) - ({lo})).toNat)"))
        }
        "Slice" => {
            let (width, bo) = sysgen::slice_width(&p)?;
            if bo {
                (Output::Flag, "flagTy".into())
            } else {
                packed(width)
            }
        }
        "Relational" => (Output::Flag, "flagTy".into()),
        "Scale" => derived(format!(
            "{{ ty with bp := ty.bp - ({}) }}",
            p.int("scale_factor")?
        )),
        "Reinterpret" if p.flag("force_arith_type")? => derived(format!(
            "{{ ty with arith := {}, bp := {}, bool := false }}",
            sysgen::arith(&p)?,
            p.int("bin_pt")?
        )),
        "Reinterpret" => derived(format!("{{ ty with bp := {} }}", p.int("bin_pt")?)),
        "Concat" => derived("(packed ((List.ofFn tys).map Casper.HW.Ty.w).sum)".into()),
        "Mult" | "AddSub" | "Mux" if p.get("precision")? == "User Defined" => fixed(&p)?,
        "AddSub" => {
            let sub = p.get("mode")? == "Subtraction";
            derived(format!(
                "(Casper.HW.Prim.addFullEval {sub} ⟨tys 0, 0⟩ ⟨tys 1, 0⟩).ty"
            ))
        }
        "Mult" => derived(
            "{ w := (tys 0).w + (tys 1).w, bp := (tys 0).bp + (tys 1).bp, \
            arith := if (tys 0).arith = .signed ∨ (tys 1).arith = .signed \
            then .signed else .unsigned }"
                .into(),
        ),
        // A zero selector is in range. Prim.evalComb computes the common
        // precision of all data pins independently of the selected value.
        "Mux" => {
            let count = p.nat("inputs")?;
            derived(format!(
                "(((Casper.HW.Prim.mux {count} 0).evalComb (⟨packed 1, 0⟩ :: \
                (((List.ofFn tys).drop 1).take {count}).map (fun t => ⟨t, 0⟩))).map \
                Casper.HW.TV.ty |>.getD (tys 1))"
            ))
        }
        "Logical" | "Delay" | "Register" | "Inverter" | "Shift" => derived(first.into()),
        _ => bail!("no port signature for {op}"),
    };
    let flow = if n == 1 && matches!(op, "Delay" | "Inverter" | "Register" | "Shift") {
        Flow::Pass
    } else {
        Flow::Primitive(n, out)
    };
    let enc = match n {
        0 => "noData",
        1 => "(Bridge.unary (ty := ty))",
        _ => "(pinBank tys)",
    };
    let args = format!("op{i} {enc} {ty}");
    let delay = latency.map_or_else(|| "none".into(), |d| format!("(some {d})"));
    Ok(StageSpec::Streaming(StreamStage {
        imports: vec!["CasperLean.Core.NetlistPorts"],
        flow,
        config: format!("def op{i} : Casper.HW.Prim := {term}\n"),
        block: format!("inlineBlock {args} {delay}"),
        spec: format!("inlineSpec {args} {delay}"),
        sync: latency.map(|d| (d.into(), format!("inlineSync {args} {d} rfl"))),
    }))
}

pub const GATHER: &str = r#"
-- Each branch keeps its own input lanes. The order is the destination pin
-- order, independent of the order in which lines appear in the archive.
def inputPin (ty : Casper.HW.Ty) : SimulinkBlock (single ty) (single ty) := ⟨id⟩
theorem inputPin_sync (ty : Casper.HW.Ty) : SyncContract (inputPin ty) 0 :=
  ⟨rfl, rfl, fun _ => rfl⟩

structure Branch (d : Option Nat) where
  input : Ports
  ty : Casper.HW.Ty
  run : SimulinkBlock input (single ty)
  aligned : match d with | some l => SyncContract run l | none => True

def branch {p : Ports} {ty : Casper.HW.Ty} (f : SimulinkBlock p (single ty)) :
    Branch none := ⟨p, ty, f, trivial⟩

def timed {p : Ports} {ty : Casper.HW.Ty} {l : Nat} (f : SimulinkBlock p (single ty))
    (h : SyncContract f l) : Branch (some l) := ⟨p, ty, f, h⟩

def branchInputs {n : Nat} {d : Option Nat} (bs : Fin n → Branch d) : Ports :=
  ⟨(i : Fin n) × (bs i).input.Lane, fun j => (bs j.1).input.ty j.2, true⟩

def gather {n : Nat} {d : Option Nat} (bs : Fin n → Branch d) :
    SimulinkBlock (branchInputs bs) (pins (fun i => (bs i).ty)) :=
  ⟨fun x t =>
    ⟨fun i => (((bs i).run.run (fun k => ⟨fun j => (x k).data ⟨i, j⟩, (x k).sync⟩)) t).data (),
     match d with | some l => shift l false (pulses x) t | none => false⟩⟩

theorem gather_sync {n l : Nat} (bs : Fin n → Branch (some l)) :
    SyncContract (gather bs) l := ⟨rfl, rfl, fun _ => rfl⟩

"#;
