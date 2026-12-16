/-
  Cycle-accurate model of the in-place drawing (order > 2, double_buffer = 0),
  `reorder_init.m` lines 405-503, block for block.  Latencies:
    daddr0 1, daddr1 ml, dsync 1, dmap_src ml, map_mux 1, map_mod ml, dnew_map 1,
    den 1+ml, current_map: bram_latency ml, fan_latency ml+2 on addra/wea (dina, addrb
    unregistered), pre_delay = 1+mux+ml = 2+ml, rep_latency = rep.
-/
import CasperLean.Reorder.HW.Cfg

namespace Reorder
namespace HW
namespace Cfg

variable {N ni : ℕ} {β : Type} [NeZero N] (c : Cfg N ni β)

/-- `msb` = Slice upper bit of the `map_bits`-bit Counter (`N = 2^map_bits`, see `msb_testBit`). -/
def msb (t : ℕ) : Bool := decide (N / 2 ≤ (c.cnt t).val)
/-- `edge_detect` (Falling, Active High): `~msb & msb z^-1` (xldelay latency 1, init 0). -/
def edge (t : ℕ) : Bool := !c.msb t && dly 1 false c.msb t
/-- `dsync`: Delay 1 of `address_sync`. -/
def dsync : ℕ → Bool := dly 1 false c.asy
/-- `map_src`: Register, en = edge, rst = dsync (rst wins), d = edge, init 0. -/
def mapSrc : ℕ → Bool
  | 0 => false
  | t + 1 => if c.dsync t then false else if c.edge t then c.edge t else mapSrc t

def daddr0 : ℕ → Fin N := dly 1 0 c.cnt
def daddr1 : ℕ → Fin N := dly c.ml 0 c.daddr0
def dmapSrc : ℕ → Bool := dly c.ml false c.mapSrc
def den : ℕ → Bool := dly (1 + c.ml) false c.en
/-- `current_map` port A after its `fan_latency = ml+2` registers (addra_register,
  wea_register on). -/
def wea : ℕ → Bool := dly (c.ml + 2) false c.den
def addra : ℕ → Fin N := dly (c.ml + 2) 0 c.daddr1

/-! The `current_map` feedback loop, given the RAM contents history `M`. -/
section loop
variable (M : ℕ → Fin N → Fin N)

/-- Port B read in cycle `t` (addrb = daddr0, unregistered, web = 0), read-first, with the
  cross-port collision outcome `cr`. -/
def rawB (t : ℕ) : Fin N :=
  if c.wea t && decide (c.addra t = c.daddr0 t) then c.cr t (M t (c.daddr0 t))
  else M t (c.daddr0 t)
/-- Port B data out: read latency `ml`, output init 0. -/
def doutb : ℕ → Fin N := dly c.ml 0 (c.rawB M)
/-- `map_mux` (latency 1): sel = dmap_src, d0 = daddr1, d1 = current_map/2. -/
def mapMux : ℕ → Fin N := dly 1 0 (fun s => if c.dmapSrc s then c.doutb M s else c.daddr1 s)
/-- `map_mod` ROM (init `map`, latency ml). -/
def mapMod : ℕ → Fin N := dly c.ml 0 (fun s => c.map (c.mapMux M s))
/-- `dnew_map`: Delay 1 -> current_map dina. -/
def dnewMap : ℕ → Fin N := dly 1 0 (c.mapMod M)

end loop

/-- `current_map` contents at the start of cycle `t`; power-up contents `cm0`. -/
def cmem : ℕ → Fin N → Fin N
  | 0 => c.cm0
  | t + 1 =>
    if c.wea t then
      Function.update (cmem t) (c.addra t)
        (c.dnewMap (fun s => if _h : s ≤ t then cmem s else id) t)
    else cmem t
termination_by t => t

/-- The loop only looks at the past. -/
theorem dnewMap_congr (M M' : ℕ → Fin N → Fin N) (t : ℕ) (h : ∀ s ≤ t, M s = M' s) :
    c.dnewMap M t = c.dnewMap M' t := by
  have hr : ∀ s ≤ t, c.rawB M s = c.rawB M' s := by
    intro s hs; unfold rawB; rw [h s hs]
  have hd : ∀ s ≤ t, c.doutb M s = c.doutb M' s := fun s hs =>
    dly_congr _ (fun u hu => hr u (by omega))
  have hm : ∀ s ≤ t, c.mapMux M s = c.mapMux M' s := fun s hs =>
    dly_congr _ (fun u hu => by rw [hd u (by omega)])
  have hmm : ∀ s ≤ t, c.mapMod M s = c.mapMod M' s := fun s hs =>
    dly_congr _ (fun u hu => by rw [hm u (by omega)])
  exact dly_congr _ (fun u hu => hmm u hu)

theorem cmem_succ (t : ℕ) :
    c.cmem (t + 1) =
      if c.wea t then Function.update (c.cmem t) (c.addra t) (c.dnewMap c.cmem t)
      else c.cmem t := by
  rw [cmem]
  split_ifs with hw
  · congr 1
    exact c.dnewMap_congr _ _ t (fun s hs => by simp [hs])
  · rfl

/-! ### Data path and outputs -/

/-- Pre-delay `P = pre_delay + rep_latency` with `pre_delay = 1 + mux_latency + ml`. -/
def P : ℕ := 2 + c.ml + c.rep
/-- `addr_replicate` (latency rep) of `map_mux`. -/
def ipAddr : ℕ → Fin N := dly c.rep 0 (c.mapMux c.cmem)
/-- `delay_we2` (pre_delay) then `we_replicate` (rep). -/
def ipWe : ℕ → Bool := dly c.rep false (dly (2 + c.ml) false c.en)
/-- `delay_din<l>` (P). -/
def ipDin (l : Fin ni) : ℕ → β := dly c.P c.z (c.din l)
/-- `dout<l>` = `buf<l>`. -/
def ipDout (l : Fin ni) : ℕ → β := c.bufRam c.ipWe c.ipAddr (c.ipDin l)
/-- `valid` = `delay_valid` (bl + 2·0 + fl) ∘ `delay_we1` (P). -/
def ipValid : ℕ → Bool := dly (c.bl + c.fl) false (dly c.P false c.en)

/-- End-to-end latency `D`. -/
def ipD : ℕ := c.P + (c.bl + c.fl)

end Cfg
end HW
end Reorder
