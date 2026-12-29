import CommitGolfCandidate.S5PlainPass
import CommitGolfCandidate.S5Exit

/-! Straight-line finish for the six smallest levels. The original dense loops for
    levels 16 and 17 leave both addressing registers live. Use those pointers for
    the first 22 calls, one common center for the next 22, and the root as the
    final output base. No loop counters or parity flags are required. -/
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace CommitGolfCandidate.RungC.High.Crown
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 S5Machine Chained
attribute [local irreducible] execute readBuffer plainResult

private def start (h : Height) :=
  match h.val with
  | 18 => 209100 | 19 => 209234 | 20 => 209300
  | 21 => 209336 | 22 => 209354 | _ => 209367
private def src (h : Height) := if h.val=18 then 5368710016 else 5368713088
private def dst (h : Height) := if h.val=18 then 5368712064 else if h.val=23 then rootSource else 5368713088
private def fromOff (h : Height) (j : Nat) := BitVec.ofNat 12 (srcAddr h j+4096-src h)
private def toOff (h : Height) (j : Nat) := BitVec.ofNat 12 (dstAddr h j+4096-dst h)
private def pos (h : Height) (j : Nat) := start h + laneWords h*j
private def SiteOK (h : Height) (j : Nat) : Prop :=
  let n:=pos h j
  BitVec.ofNat 64 (src h)+signExtend12 (fromOff h j)=BitVec.ofNat 64 (srcAddr h j) ∧
  BitVec.ofNat 64 (dst h)+signExtend12 (toOff h j)=BitVec.ofNat 64 (dstAddr h j) ∧
  n+5<261754 ∧ decoded n=some (.base (.ADDI .x10 .x21 (fromOff h j))) ∧
  decoded (n+1)=some (.base (.ADDI .x12 .x22 (toOff h j))) ∧
  decoded (n+2)=some (.base .ECALL) ∧ Mask238Sites h (n+3)
private instance (h j) : Decidable (SiteOK h j) := by unfold SiteOK; infer_instance
private theorem table : ∀ h : Height, 18≤h.val → count h≤22 ∧ mask240 h=false ∧
    (wireWidth h=238 → heldMask h=16383) ∧ ∀ j : Fin 22, j.val<count h → SiteOK h j.val := by
  decide +kernel

private structure Ready (h : Height) (s : MachineState) : Prop extends Common s where
  mask : s.getReg .x30=16383
  input : s.getReg .x21=BitVec.ofNat 64 (src h)
  output : s.getReg .x22=BitVec.ofNat 64 (dst h)

private theorem row (o : Oracle) (base : Nat→Output) (salt : MachineState) (h : Height) (high : 18≤h.val)
    (s : MachineState) (ip : s.pc=pcAt (start h)) (reg : Ready h s)
    (old : TreeState o.compression base salt h.val s) :
    ∃ u, u.pc=pcAt (pos h (count h)) ∧ Ready h u ∧ TreeState o.compression base salt (h.val+1) u ∧
      Runs .commit true o s u (laneWords h*count h) ((laneWords h+7)*count h) (count h) := by
  have simple : ¬chained h := by unfold chained; omega
  obtain ⟨bound,wide,mask,sites⟩:=table h high
  have prefixRows (j : Nat) (bj : j≤count h) :
      ∃ t, t.pc=pcAt (pos h j) ∧ Ready h t ∧ TreeState o.compression base salt h.val t ∧
        doneRows o.compression base h.val j t ∧ Runs .commit true o s t (laneWords h*j) ((laneWords h+7)*j) j := by
    induction j with
    | zero => exact ⟨s,by simpa [pos] using ip,reg,old,fun _ b=>by omega,runs_id .commit true o s⟩
    | succ j ih =>
      obtain ⟨t,pc,rt,st,rows,run⟩:=ih (by omega)
      have inside : j<count h := bj
      obtain ⟨a,b,fit,c1,c2,c3,m⟩:=sites ⟨j,by omega⟩ inside
      change pos h j+5<261754 at fit
      have addr : Addr t h j (fromOff h j) (toOff h j) :=
        ⟨by rw [rt.input];exact a,by rw [rt.output];exact b⟩
      let u:=plainResult o.compression h j t (fromOff h j) (toOff h j)
      have step:=plain_observed o addr rt.toCommon inside simple _ pc
        (decoded_site (by omega) c1) (decoded_site (by omega) c2) (decoded_site (by omega) c3)
        (by rw [wide];simp) fit m
      have eff:=plain_effect o.compression addr st.pads inside simple (fun e=>rt.mask.trans (mask e).symm)
      have next : u.pc=pcAt (pos h (j+1)) := by
        rw [show u.pc=_ from plain_pc o.compression h j t (fromOff h j) (toOff h j) simple,pc]
        unfold pcAt pos
        rw [←BitVec.ofNat_add,Nat.mul_succ];apply congrArg (BitVec.ofNat 64);omega
      have keep : Ready h u := by
        obtain ⟨⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩,a10,a11,a12⟩:=rt
        refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
          apply (plain_keeps o.compression h j t (fromOff h j) (toOff h j) _ (by decide) (by decide) (by decide)).trans <;> assumption
      refine ⟨u,next,keep,node_frame st eff inside,grow_row st rows eff inside,?_⟩
      simpa only [Nat.mul_succ] using runs_comp run step
  obtain ⟨u,endPC,ready,kept,done_,path⟩:=prefixRows (count h) le_rfl
  exact ⟨u,endPC,ready,close_level (h:=h) kept done_,path⟩

/-- The 18th pass is entered by a single unconditional jump. Register 22
    starts 2,048 bytes above register 21. The next 22 inputs and outputs
    fit simultaneously around the common center 1,024 bytes above that. -/
theorem finish (o : Oracle) (base : Nat→Output) (salt s : MachineState)
    (ip : s.pc=pcAt 261604) (cm : Common s) (gc : PassCarry 18 s)
    (tree : TreeState o.compression base salt 18 s) :
    ∃ z, z.pc=pcAt 209370 ∧ Common z ∧ z.getReg .x22=BitVec.ofNat 64 rootSource ∧
      TreeState o.compression base salt 24 z ∧ Runs .commit true o s z 271 586 45 := by
  let a:=s.setPC (pcAt 209100)
  have jump : Runs .commit true o s a 1 1 0 := by
    have op : decoded 261604=some (.base (.JAL .x0 (disp21 261604 209100))) := by decide +kernel
    apply runs_step (decoded_site (by decide) op s ip)
    change some (s.setPC (s.pc+signExtend21 (disp21 261604 209100)))=_
    rw [ip];rfl
  obtain ⟨mask,x,y,_⟩:=gc (by decide)
  have reg : Ready 18 a := ⟨⟨cm.mode,cm.len,cm.kind,cm.base,cm.root,cm.scratch,cm.stride₁,cm.stride₂,cm.stride₃⟩,mask,x,y⟩
  obtain ⟨b,pb,rb,tb,b18⟩:=row o base salt 18 (by decide) a rfl reg (transfer_tree tree rfl)
  let c:=execInstrBr b (.ADDI .x21 .x22 1024)
  let d:=execInstrBr c (.ADDI .x22 .x22 1024)
  have bc : Runs .commit true o b c 1 1 0 :=
    runs_step (decoded_site (by decide : 209232<261754)
      (by decide +kernel : decoded 209232=some (.base (.ADDI .x21 .x22 1024))) b pb) rfl
  have pc : c.pc=pcAt 209233 := (congrArg (·+4) pb).trans (pc_succ 209232)
  have cd : Runs .commit true o c d 1 1 0 :=
    runs_step (decoded_site (by decide : 209233<261754)
      (by decide +kernel : decoded 209233=some (.base (.ADDI .x22 .x22 1024))) c pc) rfl
  have pd : d.pc=pcAt 209234 := (congrArg (·+4) pc).trans (pc_succ 209233)
  have center : b.getReg .x22+signExtend12 1024=BitVec.ofNat 64 5368713088 := by rw [rb.output];rfl
  have rd : Ready 19 d := by
    obtain ⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩,m,_,_⟩:=rb
    exact ⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩,m,center,center⟩
  obtain ⟨e,pe,re,te,b19⟩:=row o base salt 19 (by decide) d pd rd (transfer_tree tb rfl)
  obtain ⟨f,pf,rf,tf,b20⟩:=row o base salt 20 (by decide) e pe ⟨re.toCommon,re.mask,re.input,re.output⟩ te
  obtain ⟨g,pg,rg,tg,b21⟩:=row o base salt 21 (by decide) f pf ⟨rf.toCommon,rf.mask,rf.input,rf.output⟩ tf
  obtain ⟨u,pu,ru,tu,b22⟩:=row o base salt 22 (by decide) g pg ⟨rg.toCommon,rg.mask,rg.input,rg.output⟩ tg
  let v:=execInstrBr u (.ADDI .x22 .x22 1248)
  have uv : Runs .commit true o u v 1 1 0 :=
    runs_step (decoded_site (by decide : 209366<261754)
      (by decide +kernel : decoded 209366=some (.base (.ADDI .x22 .x22 1248))) u pu) rfl
  have pv : v.pc=pcAt 209367 := (congrArg (·+4) pu).trans (pc_succ 209366)
  have rv : Ready 23 v := by
    obtain ⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩,m,srcU,dstU⟩:=ru
    refine ⟨⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩,m,srcU,?_⟩
    change u.getReg .x22+signExtend12 1248=_
    rw [dstU];rfl
  obtain ⟨z,pz,rz,tz,b23⟩:=row o base salt 23 (by decide) v pv rv (transfer_tree tu rfl)
  exact ⟨z,pz,rz.toCommon,rz.output,tz,runs_comp jump (runs_comp b18 (runs_comp bc
    (runs_comp cd (runs_comp b19 (runs_comp b20 (runs_comp b21 (runs_comp b22 (runs_comp uv b23))))))))⟩
end CommitGolfCandidate.RungC.High.Crown
