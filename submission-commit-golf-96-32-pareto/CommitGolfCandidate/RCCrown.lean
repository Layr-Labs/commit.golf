import CommitGolfCandidate.S5PlainEffect
import CommitGolfCandidate.S5StageLaw
import CommitGolfCandidate.S5Exit
import CommitGolfCandidate.R5Prologue

/-! The last eight levels have 174 compression calls. At level 16 two
    groups of 43 inputs fit signed 12-bit displacements around two centers
    4096 bytes apart. All 86 outputs share one base. Later levels take
    the previous output base as their input base, through level 18.
    The last five levels share two fixed pointers, with x22 at the root. -/
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
namespace CommitGolfCandidate.RungC.High.Crown
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 S5Machine Chained
open RungD.Stream (Run linear)
attribute [local irreducible] execute readBuffer plainResultG

private def off (a b : Nat) := BitVec.ofNat 12 (a+4096-b)
private def srcBase (h : Height) (x y : Nat) := if h.val=18 then y else x
private def srcReg (h : Height) := if h.val=18 then Reg.x22 else Reg.x21
private def SiteOK (h : Height) (j n x y : Nat) : Prop :=
  let f:=off (srcAddr h j) (srcBase h x y)
  let t:=off (dstAddr h j) y
  BitVec.ofNat 64 (srcBase h x y)+signExtend12 f=BitVec.ofNat 64 (srcAddr h j) ∧
  BitVec.ofNat 64 y+signExtend12 t=BitVec.ofNat 64 (dstAddr h j) ∧
  n+5<262119 ∧ decoded n=some (.base (.ADDI .x10 (srcReg h) f)) ∧
  decoded (n+1)=some (.base (.ADDI .x12 .x22 t)) ∧
  decoded (n+2)=some (.base .ECALL) ∧ Mask238Sites h (n+3)
private instance (h j n x y) : Decidable (SiteOK h j n x y) := by unfold SiteOK; infer_instance

private def Sites (h : Height) (i k p x y : Nat) : Prop :=
  16≤h.val ∧ i+k≤count h ∧ mask240 h=false ∧ (wireWidth h=238 → heldMask h=16383) ∧
  ∀ j : Fin k, SiteOK h (i+j.val) (p+laneWords h*j.val) x y
private instance (h i k p x y) : Decidable (Sites h i k p x y) := by unfold Sites; infer_instance

private structure Ready (x y : Nat) (s : MachineState) : Prop extends R5.CrownFrame s where
  mask : s.getReg .x30=16383
  input : s.getReg .x21=BitVec.ofNat 64 x
  output : s.getReg .x22=BitVec.ofNat 64 y

/-- Execute any contiguous part of a level and extend the already proved prefix. -/
private theorem part (o : Oracle) (base : Nat→Output) (salt : MachineState)
    (h : Height) (i k p x y : Nat) (sites : Sites h i k p x y)
    (s : MachineState) (ip : s.pc=pcAt p) (reg : Ready x y s)
    (old : TreeState o.compression base salt h.val s) (prev : doneRows o.compression base h.val i s) :
    ∃ u, u.pc=pcAt (p+laneWords h*k) ∧ Ready x y u ∧ TreeState o.compression base salt h.val u ∧
      doneRows o.compression base h.val (i+k) u ∧ Run o s u (laneWords h*k) ((laneWords h+7)*k) k := by
  obtain ⟨high,bound,wide,mask,code⟩:=sites
  have simple : ¬chained h := by unfold chained; omega
  have prefixRows (j : Nat) (bj : j≤k) :
      ∃ t, t.pc=pcAt (p+laneWords h*j) ∧ Ready x y t ∧ TreeState o.compression base salt h.val t ∧
        doneRows o.compression base h.val (i+j) t ∧ Run o s t (laneWords h*j) ((laneWords h+7)*j) j := by
    induction j with
    | zero => exact ⟨s,by simpa using ip,reg,old,prev,runs_id .commit true o s⟩
    | succ j ih =>
      obtain ⟨t,pc,rt,st,rows,run⟩:=ih (by omega)
      have inside : i+j<count h := by omega
      obtain ⟨a,b,fit,c1,c2,c3,m⟩:=code ⟨j,bj⟩
      change p+laneWords h*j+5<262119 at fit
      let f:=off (srcAddr h (i+j)) (srcBase h x y)
      let d:=off (dstAddr h (i+j)) y
      have srcOK : t.getReg (srcReg h)+signExtend12 f=BitVec.ofNat 64 (srcAddr h (i+j)) := by
        by_cases e18 : h.val=18
        · simpa only [srcReg,srcBase,e18,ite_true,f,rt.output] using a
        · simpa only [srcReg,srcBase,e18,ite_false,f,rt.input] using a
      have addr : AddrG (srcReg h) t h (i+j) f d :=
        ⟨srcOK, by rw [rt.output];exact b⟩
      let u:=plainResultG (srcReg h) o.compression h (i+j) t f d
      have step:=plain_observed_modeG (srcReg h) o addr rt.mode rt.len rt.kind inside simple _ pc
        (decoded_site (by omega) c1) (decoded_site (by omega) c2) (decoded_site (by omega) c3)
        (by rw [wide];simp) fit m
      have eff:=plain_effectG (srcReg h) o.compression addr st.pads inside simple (fun e=>rt.mask.trans (mask e).symm)
      have next : u.pc=pcAt (p+laneWords h*(j+1)) := by
        rw [show u.pc=_ from plain_pcG (srcReg h) o.compression h (i+j) t f d simple,pc]
        unfold pcAt
        rw [←BitVec.ofNat_add,Nat.mul_succ];apply congrArg (BitVec.ofNat 64);omega
      have keep : Ready x y u := by
        obtain ⟨⟨a1,a2,a3,a4,a5,a6⟩,a10,a11,a12⟩:=rt
        refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
          apply (plain_keepsG (srcReg h) o.compression h (i+j) t f d _ (by decide) (by decide) (by decide)).trans <;> assumption
      refine ⟨u,next,keep,node_frame st eff inside,grow_row st rows eff inside,?_⟩
      simpa only [Nat.mul_succ] using runs_comp run step
  exact prefixRows k le_rfl

private theorem row (o : Oracle) (base : Nat→Output) (salt : MachineState)
    (h : Height) (p x y : Nat) (sites : Sites h 0 (count h) p x y)
    (s : MachineState) (ip : s.pc=pcAt p) (reg : Ready x y s)
    (old : TreeState o.compression base salt h.val s) :
    ∃ u, u.pc=pcAt (p+laneWords h*count h) ∧ Ready x y u ∧ TreeState o.compression base salt (h.val+1) u ∧
      Run o s u (laneWords h*count h) ((laneWords h+7)*count h) (count h) := by
  obtain ⟨u,ep,ru,st,done_,path⟩:=part o base salt h 0 (count h) p x y sites s ip reg old (fun _ b=>by omega)
  rw [Nat.zero_add] at done_
  exact ⟨u,ep,ru,close_level (h:=h) st done_,path⟩

-- Add 288 and 2240 to the final stream pointers. The 4096-byte
-- window shift doubles as the low part of the public root address.
private def beginOps : List Instr :=
  [.LUI .x30 4, .ADDI .x30 .x30 4095,
   .ADDI .x21 .x21 288, .ADD .x22 .x22 .x27, .ADDI .x22 .x22 2304]

private def shiftOps : List Instr := [.ADD .x21 .x21 .x6]

private def seed : KnownRegs
  | .x5 | .x13 => some 0
  | .x11 => some 96
  | .x6 => some 4096
  | .x9 => some 4294971392
  | .x21 => some 5368699392
  | .x22 => some 5368705696
  | .x27 => some 4032
  | _ => none

private theorem first (o : Oracle) (base : Nat→Output) (salt s : MachineState)
    (ip : s.pc=pcAt 209022) (cm : R5.CrownFrame s)
    (src : s.getReg .x21=5368699392) (dst : s.getReg .x22=5368705696) (tree : TreeState o.compression base salt 16 s) :
    ∃ u, u.pc=pcAt 209544 ∧ Ready 5368703776 5368707936 u ∧
      TreeState o.compression base salt 17 u ∧ Run o s u 522 1124 86 := by
  obtain ⟨prep,pa,ma⟩:=linear o s 209022 beginOps ip (by decide) (by decide +kernel)
  let a:=beginOps.foldl execInstrBr s
  have ra : Ready 5368699680 5368707936 a := by
    have agree : Agrees seed s := by
      intro r v eq
      cases r <;> simp only [seed,Option.some.injEq,reduceCtorEq] at eq <;> subst v
      all_goals first | exact cm.mode | exact cm.len | exact cm.kind | exact cm.shift |
        exact cm.root | exact src | exact dst | exact cm.stride
    have vals:=known_header beginOps seed s (List.all_eq_true.mp (by decide)) agree
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> exact vals _ _ (by decide +kernel)
  obtain ⟨b,pb,rb,tb,rows,front⟩:=part o base salt 16 0 43 209027 5368699680 5368707936
    (by decide +kernel) a pa ra (transfer_tree tree ma) (fun _ bad=>by omega)
  obtain ⟨shift,pc,mc⟩:=linear o b 209285 shiftOps pb (by decide) (by decide +kernel)
  let c:=shiftOps.foldl execInstrBr b
  have rc : Ready 5368703776 5368707936 c := by
    refine ⟨⟨rb.mode,rb.len,rb.kind,rb.root,rb.shift,rb.stride⟩,
      rb.mask,?_,rb.output⟩
    change b.getReg .x21+b.getReg .x6=_
    rw [rb.input,rb.shift];rfl
  obtain ⟨u,pu,ru,tu,done_,back⟩:=part o base salt 16 43 43 209286 5368703776 5368707936
    (by decide +kernel) c pc rc (transfer_tree tb mc) (transfer_rows rows mc)
  exact ⟨u,pu,ru,close_level (h:=16) tu done_,runs_comp prep (runs_comp front (runs_comp shift back))⟩

private def nextOps : List Instr := [.ADDI .x21 .x22 0, .ADD .x22 .x22 .x27]
private def shareOps : List Instr := [.ADDI .x21 .x22 0]
private def finalOps : List Instr := [.ADDI .x21 .x22 1248, .ADDI .x22 .x21 1120]

/-- The space between the bulk latch and its exit holds levels 16 through 18.
    One jump reaches the remaining levels and the root copy. -/
theorem finish (o : Oracle) (base : Nat→Output) (salt s : MachineState)
    (ip : s.pc=pcAt 209022) (cm : R5.CrownFrame s)
    (src : s.getReg .x21=5368699392) (dst : s.getReg .x22=5368705696) (tree : TreeState o.compression base salt 16 s) :
    ∃ z, z.pc=pcAt 228277 ∧ z.getReg .x9=4294971392 ∧ z.getReg .x22=BitVec.ofNat 64 rootSource ∧
      TreeState o.compression base salt 24 z ∧ Run o s z 1052 2270 174 := by
  obtain ⟨a,pa,ra,ta,b16⟩:=first o base salt s ip cm src dst tree
  obtain ⟨ab,pb,mb⟩:=linear o a 209544 nextOps pa (by decide) (by decide +kernel)
  let b:=nextOps.foldl execInstrBr a
  have rb : Ready 5368707936 5368711968 b := by
    refine ⟨⟨ra.mode,ra.len,ra.kind,ra.root,ra.shift,ra.stride⟩,ra.mask,?_,?_⟩
    · change a.getReg .x22+signExtend12 0=_
      rw [ra.output];rfl
    · change a.getReg .x22+a.getReg .x27=_
      rw [ra.output,ra.stride];rfl
  obtain ⟨c,pc,rc,tc,b17⟩:=row o base salt 17 209546 5368707936 5368711968 (by decide +kernel)
    b pb rb (transfer_tree ta mb)
  let d:=c
  have rd : Ready 5368707936 5368711968 d := rc
  obtain ⟨e,pe,re,te,b18⟩:=row o base salt 18 209804 5368707936 5368711968 (by decide +kernel)
    d pc rd (transfer_tree tc rfl)
  let f:=e.setPC (pcAt 228140)
  have jump : Run o e f 1 1 0 := by
    have op : decoded 209936=some (.base (.JAL .x0 (disp21 209936 228140))) := by decide +kernel
    apply runs_step (decoded_site (by decide) op e pe)
    change some (e.setPC (e.pc+signExtend21 (disp21 209936 228140)))=_
    rw [pe];rfl
  obtain ⟨fg,pg,mg⟩:=linear o f 228140 finalOps rfl (by decide) (by decide +kernel)
  let g:=finalOps.foldl execInstrBr f
  have rg : Ready 5368713216 rootSource g := by
    refine ⟨⟨re.mode,re.len,re.kind,re.root,re.shift,re.stride⟩,re.mask,?_,?_⟩
    · change e.getReg .x22+signExtend12 1248=_
      rw [re.output];rfl
    · change e.getReg .x22+signExtend12 1248+signExtend12 1120=_
      rw [re.output];rfl
  obtain ⟨v,pv,rv,tv,b19⟩:=row o base salt 19 228142 5368713216 rootSource (by decide +kernel)
    g pg rg (transfer_tree te mg)
  obtain ⟨w,pw,rw',tw,b20⟩:=row o base salt 20 228208 5368713216 rootSource (by decide +kernel) v pv rv tv
  obtain ⟨x,px,rx,tx,b21⟩:=row o base salt 21 228244 5368713216 rootSource (by decide +kernel) w pw rw' tw
  obtain ⟨y,py,ry,ty,b22⟩:=row o base salt 22 228262 5368713216 rootSource (by decide +kernel) x px rx tx
  obtain ⟨z,pz,rz,tz,b23⟩:=row o base salt 23 228274 5368713216 rootSource (by decide +kernel) y py ry ty
  have upper:=runs_comp jump (runs_comp fg (runs_comp b19 (runs_comp b20 (runs_comp b21 (runs_comp b22 b23)))))
  exact ⟨z,pz,rz.root,rz.output,tz,
    runs_comp b16 (runs_comp ab (runs_comp b17 (runs_comp b18 upper)))⟩
end CommitGolfCandidate.RungC.High.Crown
