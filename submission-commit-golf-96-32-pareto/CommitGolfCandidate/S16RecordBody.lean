import CommitGolfCandidate.S16Record
import CommitGolfCandidate.S16SaltLookup
namespace CommitGolfCandidate.S16.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open S4.Machine (W wordAt proofBase indexBase valueBase Moved)
open R4b (alu aluGet aluKeep)
open Late (pcAt)
set_option Elab.async false
set_option maxHeartbeats 500000
attribute [local irreducible] readBuffer RungA.DetRun
structure StreamRegs (b : Bool) (r n length : Nat) (s : MachineState) : Prop where
  table : s.getReg .x3=W 2048
  indices : s.getReg .x9=W (indexBase+8*r)
  start : s.getReg .x18=W proofBase
  cursor : s.getReg .x19=W (proofBase+length)
  salts : s.getReg .x20=W (Late.rowBase+72)
  count : s.getReg .x22=W n
  three : s.getReg .x25=3
  batch : b=true → s.getReg .x21=W 1024 ∧ s.getReg .x26=1 ∧ s.getReg .x23=0 ∧ s.getReg .x24=0 ∧ s.getReg .x27=64

private theorem saltCopy (o : Oracle) (b : Bool) (u : MachineState) (a d : Nat)
    (pc : u.pc=pcAt (Machine.Open.recordPC b+9)) (src : u.getReg .x6=W a) (dest : u.getReg .x19=W d)
    (buf : b=true → u.getReg .x23=0 ∧ u.getReg .x24=0 ∧ u.getReg .x27=64)
    (al : a%8=0 ∧ d%8=0) (sa:a+24≤d) (sd:d+24≤MEMORY_BYTES) :
    ∃ t,RungA.DetRun o RungA.image u (if b then 53 else 7) t (if b then 53 else 7) 0 ∧
      t.pc=pcAt (tablePC b 0) ∧ t.getReg .x19=W (d+24) ∧
      (b=true → t.getReg .x23=0 ∧ t.getReg .x24=0) ∧ Moved u t a d 24 ∧
      ∀ q,saved q → t.getReg q=u.getReg q := by
  cases b with
  | false=>
    obtain ⟨t,copy,out⟩:=emit o false 1074 3 a d u pc (by decide +kernel) (by decide) src dest buf al (sa.trans (by omega)) sd sa
    exact ⟨t,copy,out.pc,out.dst,by simp,out.moved,out.stable⟩
  | true=>
    let v:=alu u .x10 (W a)
    obtain ⟨move,vp⟩:=addI o u 707 .x10 .x6 0 (W a) (by decide) pc (by decide +kernel) ((BitVec.add_zero _).trans src)
    have keep (q : Reg) (ne:q≠.x10):v.getReg q=u.getReg q:=aluKeep _ _ _ _ ne.symm
    obtain ⟨t,copy,out⟩:=emit o true 708 3 a d v vp (by decide +kernel) (by decide) (aluGet _ _ _ (by decide))
      ((keep _ (by decide)).trans dest) (fun _=>⟨(keep _ (by decide)).trans (buf rfl).1,(keep _ (by decide)).trans (buf rfl).2.1,
        (keep _ (by decide)).trans (buf rfl).2.2⟩) al (sa.trans (by omega)) sd sa
    exact ⟨t,move.trans copy,out.pc,out.dst,fun _=>⟨out.held rfl,out.count rfl⟩,out.moved.congr rfl rfl,
      fun q good=>(out.stable _ good).trans (keep q (by intro e;subst q;exact good.1 (by decide)))⟩

theorem body (o : Oracle) (td : Late.Trapdoor) (ps : Positions) (b : Bool) (start s : MachineState)
    (v : View o td ps (seen ps) start) (r n : Nat) (p : Proof) (xs : List Index)
    (br:r<ps.card) (regs:StreamRegs b r n p.length s) (content:Output start s p xs 22)
    (pc:s.pc=pcAt (Machine.Open.recordPC b)) (aligned:p.length%8=0)
    (room : proofBase+p.length+(if b then 600 else 888)≤MEMORY_BYTES) :
    let i:=S4.recordIndex ps r
    let out:=p++recordFrom start i b
    ∃ t,RungA.DetRun o RungA.image s (if b then 1460 else 499) t (if b then 1535 else 574) 0 ∧
      t.pc=pcAt (tablePC b (stop b)) ∧ StreamRegs b (r+1) n out.length t ∧ Output start t out xs 22 ∧
      t.getReg .x14=W (atLevel i.val (stop b)) := by
  let i:=S4.recordIndex ps r
  let slot:=indexBase+8*r
  let a:=Late.sharedSaltAddr i.val
  let d:=proofBase+p.length
  let salt:=Late.bytes (n:=24) (readBuffer start a 24)
  have len : ps.card≤16777216:=by change ps.card≤LENGTH;simpa using Finset.card_le_univ ps
  have low : 4294971424≤slot ∧ slot+8≤valueBase := by dsimp [slot,indexBase,valueBase];omega
  have al : slot%8=0:=by dsimp [slot,indexBase];omega
  have atIndex : wordAt s slot=W i.val:=(wordExact s slot al).trans ((content.reads.read slot 8 low.1 low.2).trans
    ((wordExact start slot al).symm.trans (v.index r br)))
  let u:=Machine.Open.evaluated Machine.Open.saltOps s
  obtain ⟨calcRun,up,um,idx,val,from_,keep⟩:=Machine.Open.salt_lookup s b slot i pc regs.indices
    (S4.Machine.Safe.valid ⟨low.2.trans (by decide),al⟩) atIndex regs.salts
  have before (q : Reg) (safe:q≠.x6 ∧ q≠.x7 ∧ q≠.x9 ∧ q≠.x14):=keep q safe.1 safe.2.1 safe.2.2.1 safe.2.2.2
  have ib : i.val<16777216:=i.isLt
  have space : 5905584160≤a ∧ a+24≤7650414624 ∧ a%8=0:=by dsimp [a,Late.sharedSaltAddr,Late.rowBase];omega
  have avail:d+24≤MEMORY_BYTES:=by
    have lower : 24≤(if b then 600 else 888):=by cases b <;> decide
    change proofBase+p.length+24≤MEMORY_BYTES;omega
  obtain ⟨w,copy,wp,wd,blank,moved,same⟩:=saltCopy o b u a d up from_ ((before _ (by decide)).trans regs.cursor)
    (fun y=>⟨(before _ (by decide)).trans (regs.batch y).2.2.1,(before _ (by decide)).trans (regs.batch y).2.2.2.1,
      (before _ (by decide)).trans (regs.batch y).2.2.2.2⟩) ⟨space.2.2,by dsimp [d,proofBase];omega⟩ (by dsimp [d,proofBase];omega) avail
  have saved' (q : Reg) (hq:persist q) (ne:q≠.x9) : w.getReg q=s.getReg q := by
    apply (same q (by cases q <;> simp [persist,saved,Machine.Writer.stable] at hq ⊢)).trans
    apply before;cases q <;> simp [persist] at hq ne ⊢
  have out := (content.mem um).copy (by decide) a 24 (by omega) (by unfold valueBase;omega) (avail.trans (by decide)) moved
  have clen : (p++salt).length=p.length+24:=by rw [List.length_append];rfl
  have seed : LayerState b start w i 0 (p++salt) xs := by
    refine ⟨out,wp,?_,?_,(saved' _ (by unfold persist;decide) (by decide)).trans regs.table,
      (saved' _ (by unfold persist;decide) (by decide)).trans regs.three,fun y=>⟨(blank y).1,(blank y).2,
      (saved' _ (by unfold persist;decide) (by decide)).trans (regs.batch y).2.2.2.2⟩⟩
    · rw [clen];exact wd.trans (congrArg W (by dsimp [d];omega))
    · exact (same _ (by unfold saved Machine.Writer.stable;decide)).trans (val.trans (congrArg W (by simp [atLevel,span])))
  have room' : proofBase+(p++salt).length+bytesThrough (stop b)≤MEMORY_BYTES:=by rw [clen];cases b <;> exact room
  obtain ⟨t,path,st,stay⟩:=recordLayers o b start w i _ xs seed (by rw [clen];omega) room' (stop b) le_rfl
  have changed : (p++salt)++siblingPrefix start i (stop b)=p++recordFrom start i b := by rw [allFields,List.append_assoc]
  rw [changed] at st
  have preserved (q : Reg) (hq:persist q) (ne:q≠.x9):t.getReg q=s.getReg q:=(stay q hq).trans (saved' q hq ne)
  have runs:=((liftCalc o calcRun).trans copy).trans path
  refine ⟨t,?_,st.control,⟨st.table,?_,(preserved _ (by unfold persist;decide) (by decide)).trans regs.start,st.dest,
    (preserved _ (by unfold persist;decide) (by decide)).trans regs.salts,(preserved _ (by unfold persist;decide) (by decide)).trans regs.count,st.radixThree,
    fun y=>⟨(preserved _ (by unfold persist;decide) (by decide)).trans (regs.batch y).1,(preserved _ (by unfold persist;decide) (by decide)).trans (regs.batch y).2.1,st.held y⟩⟩,st.source,st.path⟩
  · cases b <;> exact runs
  · apply ((stay _ (by unfold persist;decide)).trans ((same _ (by unfold saved Machine.Writer.stable;decide)).trans idx)).trans
    apply congrArg W;dsimp [slot];omega
end CommitGolfCandidate.S16.Open
