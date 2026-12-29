import CommitGolfCandidate.Leaf31
import CommitGolfCandidate.RDPorts
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
namespace CommitGolfCandidate.RungD.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 Late
open RungA.Kernel (Assigned)
structure Narrowed (o : Oracle) (s t : MachineState) (a site e : Nat) (w target : Digest) : Prop where
  run : MRun o (writeBits s (Z a) w) e t e 0
  mem : t.mem=(writeBits s (Z a) target).mem
  pc : t.pc=pcAt (site+e)
  keep : ∀ r : Reg,r≠.x31 → t.getReg r=s.getReg r

attribute [local irreducible] writeBits
set_option maxHeartbeats 1200000
theorem maskRoot (o : Oracle) (s : MachineState) (n a : Nat) (w : Digest)
    (pc : (writeBits s (Z a) w).pc=pcAt n) (ptr : s.getReg .x12=Z a)
    (mask : s.getReg .x28=16383) (al : a%8=0) (bound : a+32≤MEMORY_BYTES)
    (load : Site n (.LHU .x31 .x12 28)) (cut : Site (n+1) (.AND .x31 .x31 .x28))
    (store : Site (n+2) (.SW .x12 .x31 28)) :
    ∃ t, Narrowed o s t a n 3 w (Trunc.pad238 w) := by
  let raw:=writeBits s (Z a) w
  let u:=execInstrBr raw (.LHU .x31 .x12 28)
  let v:=execInstrBr u (.AND .x31 .x31 .x28)
  let t:=execInstrBr v (.SW .x12 .x31 28)
  have rptr : raw.getReg .x12=Z a:=(writeBits_register ..).trans ptr
  have rmask : raw.getReg .x28=16383:=(writeBits_register ..).trans mask
  have pa : raw.getReg .x12+signExtend12 28=Z (a+28):=by rw [rptr];exact (BitVec.ofNat_add ..).symm
  have vptr : v.getReg .x12=raw.getReg .x12:=rfl
  have fits : a+32≤2^64:=bound.trans (by decide)
  have acc (k : Nat) (hk : k=2 ∨ k=4) : accessValid (Z (a+28)) k=true:=by
    rcases hk with rfl|rfl <;> simp only [accessValid,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show a+28<2^64 by omega)] <;> simp [show a+28+2≤MEMORY_BYTES by omega,show a+28+4≤MEMORY_BYTES by omega,show (a+28)%2=0 by omega,show (a+28)%4=0 by omega]
  have lrun : MRun o raw 1 u 1 0:=by
    have safe : memoryArgumentsValid raw (.LHU .x31 .x12 28)=true:=by change accessValid _ 2=true;rw [pa,acc _ (Or.inl rfl)]
    exact DetRun.step1 (load _ pc) (by simp only [ordinaryStep,safe,ite_true];rfl)
  have pc1 : u.pc=pcAt (n+1):=(congrArg (·+4) pc).trans (pc_succ n).symm
  have pc2 : v.pc=pcAt (n+2):=(congrArg (·+4) pc1).trans (pc_succ _).symm
  have crun : MRun o u 1 v 1 0:=DetRun.step1 (cut _ pc1) rfl
  have srun : MRun o v 1 t 1 0:=by
    have safe : memoryArgumentsValid v (.SW .x12 .x31 28)=true:=by change accessValid _ 4=true;rw [vptr,pa,acc _ (Or.inr rfl)]
    exact DetRun.step1 (store _ pc2) (by simp only [ordinaryStep,safe,ite_true];rfl)
  have value : v.getReg .x31=Trunc.maskValue w:=by
    change (raw.getHalfword (raw.getReg .x12+signExtend12 28)).zeroExtend 64 &&& raw.getReg .x28=_
    rw [pa,show raw.getHalfword (Z (a+28))=_ from Trunc.loaded238 s a w al fits,rmask];rfl
  refine ⟨t,⟨(lrun.trans crun).trans srun,?_,(congrArg (·+4) pc2).trans (pc_succ _).symm,?_⟩⟩
  · change (v.setWord32 (v.getReg .x12+signExtend12 28) ((v.getReg .x31).truncate 32)).mem=_
    rw [vptr,pa,value]
    have reduced:=congrArg MachineState.mem (Trunc.cleared238 s a w al fits)
    exact reduced
  · intro r hr
    have sreg : t.getReg r=v.getReg r:=MachineState.getReg_setPC.trans (getReg_setMem ..)
    have vreg : v.getReg r=u.getReg r:=MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ hr.symm)
    have ureg : u.getReg r=raw.getReg r:=MachineState.getReg_setPC.trans (MachineState.getReg_setReg_ne _ _ _ _ hr.symm)
    exact sreg.trans (vreg.trans (ureg.trans (writeBits_register ..)))


def hashOps (q : Query) : List Instr := [.ECALL]++(if q.narrow then [.LHU .x31 .x12 28,.AND .x31 .x31 .x28,.SW .x12 .x31 28]
  else if q.isLeaf then [.SB .x12 .x0 31] else if q.short then [.SH .x12 .x0 30] else [])
theorem runHash (o : Oracle) (s : MachineState) (t p a b : Nat) (q : Query) (f:Fixed t s) (ip:s.pc=pcAt p)
    (src:s.getReg .x10=Z a) (dst:s.getReg .x12=Z b) (af:a+96≤MEMORY_BYTES) (aa:a%8=0) (bf:b+32≤MEMORY_BYTES) (ba:b%8=0)
    (code:listed p (hashOps q)) :
    let v:=q.project (o.compression (readBuffer s a 96))
    let n:=(hashOps q).length
    ∃ u,MRun o s n u (n+7) 1 ∧ u.pc=pcAt (p+n) ∧ Fixed t u ∧ u.getReg .x12=Z b ∧ readBuffer u b 32=v ∧ MemPreservedOutside s u b (b+32) ∧
      u.getReg .x10=s.getReg .x10 := by
  intro v n
  let w:=o.compression (readBuffer s a 96)
  have fetch:Site p .ECALL:=by have z:=listHere code 0 (by simp [hashOps]);simpa [hashOps,Site,Here] using z
  by_cases high:q.narrow=true
  · have load:Site (p+1) (.LHU .x31 .x12 28):=by have z:=listHere code 1 (by simp [hashOps,high]);simpa [hashOps,high,Site,Here] using z
    have cut:Site (p+2) (.AND .x31 .x31 .x28):=by have z:=listHere code 2 (by simp [hashOps,high]);simpa [hashOps,high,Site,Here] using z
    have store:Site (p+3) (.SW .x12 .x31 28):=by have z:=listHere code 3 (by simp [hashOps,high]);simpa [hashOps,high,Site,Here] using z
    have raw:=RungA.Kernel.rawInstruction o (R4.submission.image .commit) s b a (fetch s ip) f.env.mode f.env.kind f.env.width src dst aa ba af bf
    have pc:(writeBits s (Z b) w).pc=pcAt (p+1):=(pc_writeBits s (Z b) w).trans (pc_step_idx _ _ ip)
    obtain ⟨u,m⟩:=maskRoot o s (p+1) b w pc dst f.mask ba bf load cut store
    have len:n=4:=by simp [n,hashOps,high]
    have val:v=Trunc.pad238 w:=if_pos high
    rw [len,val]
    refine ⟨u,raw.trans m.run,m.pc,f.masked m.keep,(m.keep _ (by decide)).trans dst,
      (readBuffer_of_mem_eq m.mem _ _).trans (store_read ..),?_,?_⟩
    · intro x fit away;exact (getByte_of_mem_eq m.mem _).trans (memPreserved_writeBits s b _ (bf.trans (by decide)) x fit away)
    · exact m.keep _ (by decide)
  · by_cases leaf:q.isLeaf=true
    · have store:Site (p+1) (.SB .x12 .x0 31):=by
        have z:=listHere code 1 (by simp [hashOps,high,leaf]);simpa [hashOps,high,leaf,Site,Here] using z
      have first:=RungA.Kernel.rawInstruction o (R4.submission.image .commit) s b a (fetch s ip) f.env.mode f.env.kind f.env.width src dst aa ba af bf
      let raw:=writeBits s (Z b) w
      have pc:raw.pc=pcAt (p+1):=(pc_writeBits s (Z b) w).trans (pc_step_idx _ _ ip)
      let u:=execInstrBr raw (.SB .x12 .x0 31)
      have addr:raw.getReg .x12+signExtend12 31=Z (b+31):=by
        rw [show raw.getReg .x12=Z b from (writeBits_register ..).trans dst];exact (BitVec.ofNat_add ..).symm
      have safe : memoryArgumentsValid raw (.SB .x12 .x0 31)=true:=by
        change accessValid _ 1=true;rw [addr]
        simp only [accessValid,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show b+31<2^64 from by have:=bf.trans (by decide : MEMORY_BYTES≤2^64);omega)]
        simp [show b+31+1≤MEMORY_BYTES from bf, Nat.mod_one]
      have step:MRun o raw 1 u 1 0:=DetRun.step1 (store _ pc) (by simp only [ordinaryStep,safe,ite_true];rfl)
      have mem:u.mem=(writeBits s (Z b) (Chained.pad31 w)).mem:=by
        change (raw.setByte (raw.getReg .x12+signExtend12 31) 0).mem=_
        rw [addr];exact Leaf31.masked_reply_memory s b w ba (bf.trans (by decide))
      have regs (r : Reg) : u.getReg r=s.getReg r:=MachineState.getReg_setPC.trans ((getReg_setMem ..).trans (writeBits_register ..))
      have len:n=2:=by simp [n,hashOps,high,leaf]
      have val:v=Chained.pad31 w:=(if_neg high).trans (if_pos leaf)
      rw [len,val]
      refine ⟨u,first.trans step,(congrArg (·+4) pc).trans (pc_succ _).symm,f.masked (fun r _=>regs r),(regs _).trans dst,
        (readBuffer_of_mem_eq mem _ _).trans (store_read ..),?_,regs _⟩
      intro x fit away;exact (getByte_of_mem_eq mem _).trans (memPreserved_writeBits s b _ (bf.trans (by decide)) x fit away)
    have pre : Assigned o s s p 0 b a:=⟨R4.DetRun.refl o _ s,ip,rfl,src,dst,fun _ _ _=>rfl⟩
    obtain ⟨u,m,k10⟩:=RungA.Kernel.hash o s s p 0 a b f.env pre w rfl q.short aa ba af bf fetch
      (by intro sh;have z:=listHere code 1 (by simp [hashOps,high,leaf,sh]);simpa [hashOps,high,leaf,sh,Site,Here] using z)
    have len:n=1+(if q.short then 1 else 0):=by cases e:q.short <;> simp [n,hashOps,high,leaf,e]
    rw [len,show v=RungA.Kernel.mask q.short w from (if_neg high).trans (if_neg leaf)]
    exact ⟨u,m.run,m.pc,f.stable m.stable,m.ptr,m.result,m.away,k10⟩
end CommitGolfCandidate.RungD.Tile
