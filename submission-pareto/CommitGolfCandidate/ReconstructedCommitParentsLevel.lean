import CommitGolfCandidate.ReconstructedCommitParentsOuter
import CommitGolfCandidate.ReconstructedCommitParentsSetup

namespace CommitGolfCandidate.Reconstruction.CommitParents
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Binding CommitExact
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] readBuffer

def bodyLen (d : Nat) := Outer.tailPC d-Image.levelStart d
def visitSteps (d : Nat) (n : Nat) := n*(bodyLen d+5)-1
def groups (d : Nat) := 2^d / Image.unroll d
/-- Levels with identical parent bodies run one shared unrolled block; after it, a short
dispatch on the counter tag continues with the next level's setup. -/
def shared (d : Nat) : Bool := [8,9,10,11,12,13,14,16,17,21,22,23].contains d
def dispatchLen (d : Nat) := [0,0,0,0,0,0,0,0,9,8,6,5,2,5,2,0,3,2,0,0,0,6,5,2][d]?.getD 0
def loopEnd (d : Nat) := Outer.tailPC d+(if 8≤d then 5 else 0)
def depthSteps (d : Nat) := if 8≤d then visitSteps d (groups d)+dispatchLen d else bodyLen d
def depthEnd (d : Nat) := if shared d then Setup.begin (d-1) else loopEnd d

structure Done (o : Oracle) (leaves : Nat→Binding.Digest) (d : Fin 24) (e : Nat) (s t : MachineState) : Prop where
  pc : t.pc=CommitBlocks.addr e
  heap : Snapshot (cell t) (node (rawC o) leaves) d (2^(d.val+1))
  outside : Outside s t
  tags : t.getReg .x5=0 ∧ t.getReg .x11=64 ∧ t.getReg .x13=0
  output : t.getReg .x12=BitVec.ofNat 64 (addr d (2^(d.val+1)-1))

theorem snapshot_mem {s t : MachineState} {tree d k} (mem : t.mem=s.mem) (past : Snapshot (cell s) tree d k) :
    Snapshot (cell t) tree d k :=
  ⟨fun e j b=>(cell_congr mem _).trans (past.1 e j b),fun e b=>(cell_congr mem _).trans (past.2 e b)⟩

private theorem reps : ∀ d : Fin 24, (8≤d.val → Image.unroll d%128=0 ∧ 0<Image.unroll d ∧ groups d*Image.unroll d=2^d.val ∧ 0<groups d) ∧
    (d.val<8 → Image.unroll d=2^d.val ∧ 0<Image.unroll d) := by decide

private theorem moved {d : Fin 24} {s t : MachineState} {base U : Nat} (hU : U%128=0 ∧ 0<U) (c : Cursor d base U s)
    (v : Outer.EndRegs s t) (pc : t.pc=CommitBlocks.addr (Image.start d 0)) : Cursor d (base+U) 0 t := by
  have hU1 := hU.1
  have hU2 := hU.2
  have keep (r : Reg) (a : r≠.x18) (b : r≠.x19) (e : r≠.x20) := v.keep r a b e
  have mask : aux d t := ⟨fun x => (keep _ (by decide) (by decide) (by decide)).trans (c.regs.masks.1 x),
    fun x => (keep _ (by decide) (by decide) (by decide)).trans (c.regs.masks.2.1 x),
    fun x y => (keep _ (by decide) (by decide) (by decide)).trans (c.regs.masks.2.2 x y)⟩
  refine ⟨pc,⟨⟨(keep _ (by decide) (by decide) (by decide)).trans c.regs.hash.1,
    (keep _ (by decide) (by decide) (by decide)).trans c.regs.hash.2.1,
    (keep _ (by decide) (by decide) (by decide)).trans c.regs.hash.2.2⟩,mask,
    fun x => (keep _ (by decide) (by decide) (by decide)).trans (c.regs.label x)⟩,
    (keep _ (by decide) (by decide) (by decide)).trans c.step,?_,?_⟩
  · rw [v.src,c.src,c.step,←show BitVec.ofNat 64 4096=4096 by rfl,←BitVec.ofNat_add]
    congr 1;unfold srcCentre addr;omega
  · rw [v.dst,c.dst,c.step,←show BitVec.ofNat 64 4096=4096 by rfl,←BitVec.ofNat_add]
    congr 1;unfold dstCentre addr;omega

theorem counted_level (o : Oracle) (d : Fin 24) (large : 8≤d.val)
    (leaves : Nat→Binding.Digest) (can : ∀ k, Canonical 24 (leaves k))
    (n base : Nat) (s : MachineState) (cursor : Cursor d base 0 s) (lo : 2^d.val≤base)
    (full : base+(n+1)*Image.unroll d=2^(d.val+1))
    (counter : s.getReg .x20 = BitVec.ofNat 64 (4*n+Image.tag d))
    (heap : Snapshot (cell s) (node (rawC o) leaves) d base) :
    ∃ t, Segment o CommitSetup.im (visitSteps d (n+1)) s t ∧ Done o leaves d (loopEnd d) s t ∧
      t.getReg .x20 = BitVec.ofNat 64 (Image.tag d) + 0xfffffffffffffffc#64 := by
  have htag : ∀ e : Fin 24, Image.tag e < 4 := by decide
  induction n generalizing base s
  all_goals
    have hU := (reps d).1 large
    have hU1 := hU.1
    have hU2 := hU.2.1
    have inT : base+Image.unroll d ≤ 2^(d.val+1) := by rw [Nat.succ_mul] at full;omega
    have bound : 2^(d.val+1) ≤ 2^24 := Nat.pow_le_pow_right (by decide) (by have := d.isLt;omega)
    obtain ⟨v,g,cur,arr,ext,cnt,last⟩ := group_prefix o d base lo leaves can s cursor heap (Image.unroll d) le_rfl (by omega)
    have endPC : v.pc=CommitBlocks.addr (Outer.tailPC d) := by rw [Outer.tailPC];exact cur.pc
  case zero =>
      obtain ⟨u,tail,pc,mem,reg,cnt'⟩ := Outer.suffix o d large v endPC 0 (Image.tag d) (htag d)
        (by have := htag d;omega) (cnt.trans counter)
      refine ⟨u,?_,⟨?_,?_,ext.trans (Outside.of_mem mem),?_,?_⟩,by simpa using cnt'⟩
      · have eq : visitSteps d 1=(Image.start d (Image.unroll d)-Image.levelStart d)+4 := by
          simp [visitSteps,bodyLen,Outer.tailPC]
        rw [eq];exact compose g tail
      · simpa [loopEnd,large] using pc
      · apply snapshot_mem mem
        convert arr using 1 <;> omega
      · exact ⟨(reg.keep _ (by decide) (by decide) (by decide)).trans cur.regs.hash.1,
          (reg.keep _ (by decide) (by decide) (by decide)).trans cur.regs.hash.2.1,
          (reg.keep _ (by decide) (by decide) (by decide)).trans cur.regs.hash.2.2⟩
      · rw [reg.keep _ (by decide) (by decide) (by decide),last hU2]
        congr 2;omega
  case succ n ih =>
      have nb : (n+1+1)*1 ≤ (n+1+1)*Image.unroll d := Nat.mul_le_mul (Nat.le_refl _) hU2
      obtain ⟨u,tail,pc,mem,reg,cnt'⟩ := Outer.suffix o d large v endPC (n+1) (Image.tag d) (htag d)
        (by have := htag d;omega) (cnt.trans counter)
      have cp : u.pc=CommitBlocks.addr (Image.start d 0) := by simpa using pc
      have cu : u.getReg .x20 = BitVec.ofNat 64 (4*n+Image.tag d) := by simpa using cnt'
      obtain ⟨t,rem,done,fin⟩ := ih (base+Image.unroll d) u (moved ⟨hU1,hU2⟩ cur reg cp) (by omega) (by rw [Nat.succ_mul] at full; omega) cu (snapshot_mem mem arr)
      refine ⟨t,?_,{ done with outside := (ext.trans (Outside.of_mem mem)).trans done.outside },fin⟩
      have eq : visitSteps d (n+1+1)=(Image.start d (Image.unroll d)-Image.levelStart d)+5+visitSteps d (n+1) := by
        unfold visitSteps;rw [Nat.succ_mul];unfold bodyLen Outer.tailPC
        have pos : 0<(n+1)*(Image.start d (Image.unroll d)-Image.levelStart d+5) := Nat.mul_pos (by omega) (by omega)
        omega
      rw [eq]
      exact compose (compose g tail) rem

/-! Dispatch after the shared block. The counter holds `tag-4`; adding four recovers the tag. -/

private def baseOp : Option Instruction → Option Instr
  | some (.base i) => some i
  | _ => none

private theorem fetch_dispatch (s : MachineState) (i : Nat) (op : Instr) (hi : i < 259650)
    (dec : baseOp (decodeInstruction (Image.readAt i)) = some op) (pc : s.pc = CommitBlocks.addr i) :
    fetch CommitSetup.im s = some (.base op) := by
  apply CommitSetup.fetch_at ⟨i,hi⟩ _ _ s pc
  rw [Image.readAt,dif_pos hi] at dec
  generalize h : decodeInstruction (Artifact.commitCode.get 32 ⟨i,hi⟩) = x at dec ⊢
  cases x <;> simp_all [baseOp]
  rename_i instr
  cases instr <;> simp_all [baseOp]

/-- The dispatch only moves the program counter and the counter register. -/
structure Moved (s t : MachineState) : Prop where
  mem : t.mem = s.mem
  keep : ∀ r, r ≠ .x20 → t.getReg r = s.getReg r

theorem Moved.trans {s t u : MachineState} (f : Moved s t) (g : Moved t u) : Moved s u :=
  ⟨g.mem.trans f.mem, fun r h => (g.keep r h).trans (f.keep r h)⟩

private theorem addi20 (s : MachineState) (imm : BitVec 12) :
    (execInstrBr s (.ADDI .x20 .x20 imm)).pc = s.pc+4 ∧ Moved s (execInstrBr s (.ADDI .x20 .x20 imm)) ∧
    (execInstrBr s (.ADDI .x20 .x20 imm)).getReg .x20 = s.getReg .x20 + signExtend12 imm := by
  refine ⟨rfl,⟨rfl,?_⟩,rfl⟩
  intro r hr
  simp [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]

private theorem beq20 (s : MachineState) :
    (execInstrBr s (.BEQ .x20 .x0 8)).pc = (if s.getReg .x20 = 0 then s.pc+8 else s.pc+4) ∧
    Moved s (execInstrBr s (.BEQ .x20 .x0 8)) ∧
    (execInstrBr s (.BEQ .x20 .x0 8)).getReg .x20 = s.getReg .x20 := by
  have zero : s.getReg .x0 = 0#64 := rfl
  have e : execInstrBr s (.BEQ .x20 .x0 8) =
      if s.getReg .x20 == s.getReg .x0 then s.setPC (s.pc+signExtend13 8) else s.setPC (s.pc+4) := rfl
  rw [e, zero]
  by_cases h : s.getReg .x20 = 0
  · have t : (s.getReg .x20 == 0#64) = true := by rw [h]; rfl
    rw [if_pos t, if_pos h]
    exact ⟨rfl, ⟨rfl, fun _ _ => rfl⟩, rfl⟩
  · have t : (s.getReg .x20 == 0#64) = false := beq_eq_false_iff_ne.mpr h
    rw [if_neg (by rw [t]; decide), if_neg h]
    exact ⟨rfl, ⟨rfl, fun _ _ => rfl⟩, rfl⟩

private theorem skip2 (i : Nat) : CommitBlocks.addr (i+1) + 8 = CommitBlocks.addr (i+3) := by
  rw [show i+3 = i+1+1+1 by omega, CommitBlocks.addr_next (i+1+1), CommitBlocks.addr_next (i+1), BitVec.add_assoc]
  rfl

private theorem jal0 (s : MachineState) (off : BitVec 21) :
    (execInstrBr s (.JAL .x0 off)).pc = s.pc+signExtend21 off ∧ Moved s (execInstrBr s (.JAL .x0 off)) ∧
    (execInstrBr s (.JAL .x0 off)).getReg .x20 = s.getReg .x20 :=
  ⟨rfl,⟨rfl,fun _ _ => rfl⟩,rfl⟩

private theorem addi_step (o : Oracle) (s : MachineState) (i : Nat) (imm : BitVec 12) (hi : i < 259650)
    (dec : baseOp (decodeInstruction (Image.readAt i)) = some (.ADDI .x20 .x20 imm))
    (pc : s.pc = CommitBlocks.addr i) :
    ∃ t, Segment o CommitSetup.im 1 s t ∧ t.pc = CommitBlocks.addr (i+1) ∧ Moved s t ∧
      t.getReg .x20 = s.getReg .x20 + signExtend12 imm := by
  obtain ⟨p,m,x⟩ := addi20 s imm
  refine ⟨_,plain o _ s _ _ (fetch_dispatch s i _ hi dec pc) rfl,?_,m,x⟩
  rw [p,pc];exact (CommitBlocks.addr_next i).symm

private theorem beq_step (o : Oracle) (s : MachineState) (i : Nat) (hi : i < 259650)
    (dec : baseOp (decodeInstruction (Image.readAt i)) = some (.BEQ .x20 .x0 8))
    (pc : s.pc = CommitBlocks.addr i) :
    ∃ t, Segment o CommitSetup.im 1 s t ∧
      t.pc = (if s.getReg .x20 = 0 then CommitBlocks.addr (i+2) else CommitBlocks.addr (i+1)) ∧ Moved s t ∧
      t.getReg .x20 = s.getReg .x20 := by
  obtain ⟨p,m,x⟩ := beq20 s
  refine ⟨_,plain o _ s _ _ (fetch_dispatch s i _ hi dec pc) rfl,?_,m,x⟩
  rw [p,pc]
  have a2 : CommitBlocks.addr (i+2) = CommitBlocks.addr i + 8 := by
    rw [CommitBlocks.addr_next (i+1),CommitBlocks.addr_next i,BitVec.add_assoc]; rfl
  rw [a2,CommitBlocks.addr_next i]

private theorem jal_step (o : Oracle) (s : MachineState) (i j : Nat) (off : BitVec 21) (hi : i < 259650)
    (dec : baseOp (decodeInstruction (Image.readAt i)) = some (.JAL .x0 off))
    (pc : s.pc = CommitBlocks.addr i) (target : CommitBlocks.addr i+signExtend21 off = CommitBlocks.addr j) :
    ∃ t, Segment o CommitSetup.im 1 s t ∧ t.pc = CommitBlocks.addr j ∧ Moved s t ∧
      t.getReg .x20 = s.getReg .x20 := by
  obtain ⟨p,m,x⟩ := jal0 s off
  refine ⟨_,plain o _ s _ _ (fetch_dispatch s i _ hi dec pc) rfl,?_,m,x⟩
  rw [p,pc,target]

-- BEGIN GENERATED DISPATCH
private theorem disp23 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 151718)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 23) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 2 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 22) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 151718 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 0 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 151719 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 151719 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr (Setup.begin 22) := by rw [ps2,vs1,if_pos (by decide)] <;> decide
  exact ⟨s2,(compose gs1 gs2),qs2,(ms1.trans ms2)⟩

private theorem disp22 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 151718)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 22) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 5 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 21) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 151718 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 151719 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 151719 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr 151720 := by rw [ps2,vs1,if_neg (by decide)]
  have vs2 : s2.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs2,vs1]
  obtain ⟨s3,gs3,ps3,ms3,xs3⟩ := jal_step o s2 151720 151731 44#21 (by decide) (by decide) qs2 (by decide)
  have vs3 : s3.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs3,vs2]
  have qs3 : s3.pc = CommitBlocks.addr 151731 := ps3
  obtain ⟨s4,gs4,ps4,ms4,xs4⟩ := addi_step o s3 151731 4095 (by decide) (by decide) qs3
  have vs4 : s4.getReg .x20 = BitVec.ofNat 64 0 := by rw [xs4,vs3]; decide
  have qs4 : s4.pc = CommitBlocks.addr 151732 := ps4
  obtain ⟨s5,gs5,ps5,ms5,xs5⟩ := beq_step o s4 151732 (by decide) (by decide) qs4
  have qs5 : s5.pc = CommitBlocks.addr (Setup.begin 21) := by rw [ps5,vs4,if_pos (by decide)] <;> decide
  exact ⟨s5,(compose (compose (compose (compose gs1 gs2) gs3) gs4) gs5),qs5,((((ms1.trans ms2).trans ms3).trans ms4).trans ms5)⟩

private theorem disp21 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 151718)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 21) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 6 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 20) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 151718 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 151719 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 151719 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr 151720 := by rw [ps2,vs1,if_neg (by decide)]
  have vs2 : s2.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs2,vs1]
  obtain ⟨s3,gs3,ps3,ms3,xs3⟩ := jal_step o s2 151720 151731 44#21 (by decide) (by decide) qs2 (by decide)
  have vs3 : s3.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs3,vs2]
  have qs3 : s3.pc = CommitBlocks.addr 151731 := ps3
  obtain ⟨s4,gs4,ps4,ms4,xs4⟩ := addi_step o s3 151731 4095 (by decide) (by decide) qs3
  have vs4 : s4.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs4,vs3]; decide
  have qs4 : s4.pc = CommitBlocks.addr 151732 := ps4
  obtain ⟨s5,gs5,ps5,ms5,xs5⟩ := beq_step o s4 151732 (by decide) (by decide) qs4
  have qs5 : s5.pc = CommitBlocks.addr 151733 := by rw [ps5,vs4,if_neg (by decide)]
  have vs5 : s5.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs5,vs4]
  obtain ⟨s6,gs6,ps6,ms6,xs6⟩ := jal_step o s5 151733 151744 44#21 (by decide) (by decide) qs5 (by decide)
  have vs6 : s6.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs6,vs5]
  have qs6 : s6.pc = CommitBlocks.addr (Setup.begin 20) := ps6
  exact ⟨s6,(compose (compose (compose (compose (compose gs1 gs2) gs3) gs4) gs5) gs6),qs6,(((((ms1.trans ms2).trans ms3).trans ms4).trans ms5).trans ms6)⟩

private theorem disp17 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 239053)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 17) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 2 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 16) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 239053 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 0 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 239054 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 239054 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr (Setup.begin 16) := by rw [ps2,vs1,if_pos (by decide)] <;> decide
  exact ⟨s2,(compose gs1 gs2),qs2,(ms1.trans ms2)⟩

private theorem disp16 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 239053)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 16) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 3 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 15) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 239053 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 239054 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 239054 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr 239055 := by rw [ps2,vs1,if_neg (by decide)]
  have vs2 : s2.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs2,vs1]
  obtain ⟨s3,gs3,ps3,ms3,xs3⟩ := jal_step o s2 239055 239068 52#21 (by decide) (by decide) qs2 (by decide)
  have vs3 : s3.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs3,vs2]
  have qs3 : s3.pc = CommitBlocks.addr (Setup.begin 15) := ps3
  exact ⟨s3,(compose (compose gs1 gs2) gs3),qs3,((ms1.trans ms2).trans ms3)⟩

private theorem disp14 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 250122)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 14) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 2 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 13) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 250122 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 0 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 250123 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 250123 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr (Setup.begin 13) := by rw [ps2,vs1,if_pos (by decide)] <;> decide
  exact ⟨s2,(compose gs1 gs2),qs2,(ms1.trans ms2)⟩

private theorem disp13 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 250122)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 13) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 5 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 12) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 250122 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 250123 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 250123 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr 250124 := by rw [ps2,vs1,if_neg (by decide)]
  have vs2 : s2.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs2,vs1]
  obtain ⟨s3,gs3,ps3,ms3,xs3⟩ := jal_step o s2 250124 250137 52#21 (by decide) (by decide) qs2 (by decide)
  have vs3 : s3.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs3,vs2]
  have qs3 : s3.pc = CommitBlocks.addr 250137 := ps3
  obtain ⟨s4,gs4,ps4,ms4,xs4⟩ := addi_step o s3 250137 4095 (by decide) (by decide) qs3
  have vs4 : s4.getReg .x20 = BitVec.ofNat 64 0 := by rw [xs4,vs3]; decide
  have qs4 : s4.pc = CommitBlocks.addr 250138 := ps4
  obtain ⟨s5,gs5,ps5,ms5,xs5⟩ := beq_step o s4 250138 (by decide) (by decide) qs4
  have qs5 : s5.pc = CommitBlocks.addr (Setup.begin 12) := by rw [ps5,vs4,if_pos (by decide)] <;> decide
  exact ⟨s5,(compose (compose (compose (compose gs1 gs2) gs3) gs4) gs5),qs5,((((ms1.trans ms2).trans ms3).trans ms4).trans ms5)⟩

private theorem disp12 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 258374)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 12) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 2 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 11) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 258374 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 0 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 258375 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 258375 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr (Setup.begin 11) := by rw [ps2,vs1,if_pos (by decide)] <;> decide
  exact ⟨s2,(compose gs1 gs2),qs2,(ms1.trans ms2)⟩

private theorem disp11 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 258374)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 11) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 5 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 10) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 258374 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 258375 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 258375 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr 258376 := by rw [ps2,vs1,if_neg (by decide)]
  have vs2 : s2.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs2,vs1]
  obtain ⟨s3,gs3,ps3,ms3,xs3⟩ := jal_step o s2 258376 258389 52#21 (by decide) (by decide) qs2 (by decide)
  have vs3 : s3.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs3,vs2]
  have qs3 : s3.pc = CommitBlocks.addr 258389 := ps3
  obtain ⟨s4,gs4,ps4,ms4,xs4⟩ := addi_step o s3 258389 4095 (by decide) (by decide) qs3
  have vs4 : s4.getReg .x20 = BitVec.ofNat 64 0 := by rw [xs4,vs3]; decide
  have qs4 : s4.pc = CommitBlocks.addr 258390 := ps4
  obtain ⟨s5,gs5,ps5,ms5,xs5⟩ := beq_step o s4 258390 (by decide) (by decide) qs4
  have qs5 : s5.pc = CommitBlocks.addr (Setup.begin 10) := by rw [ps5,vs4,if_pos (by decide)] <;> decide
  exact ⟨s5,(compose (compose (compose (compose gs1 gs2) gs3) gs4) gs5),qs5,((((ms1.trans ms2).trans ms3).trans ms4).trans ms5)⟩

private theorem disp10 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 258374)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 10) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 6 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 9) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 258374 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 258375 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 258375 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr 258376 := by rw [ps2,vs1,if_neg (by decide)]
  have vs2 : s2.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs2,vs1]
  obtain ⟨s3,gs3,ps3,ms3,xs3⟩ := jal_step o s2 258376 258389 52#21 (by decide) (by decide) qs2 (by decide)
  have vs3 : s3.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs3,vs2]
  have qs3 : s3.pc = CommitBlocks.addr 258389 := ps3
  obtain ⟨s4,gs4,ps4,ms4,xs4⟩ := addi_step o s3 258389 4095 (by decide) (by decide) qs3
  have vs4 : s4.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs4,vs3]; decide
  have qs4 : s4.pc = CommitBlocks.addr 258390 := ps4
  obtain ⟨s5,gs5,ps5,ms5,xs5⟩ := beq_step o s4 258390 (by decide) (by decide) qs4
  have qs5 : s5.pc = CommitBlocks.addr 258391 := by rw [ps5,vs4,if_neg (by decide)]
  have vs5 : s5.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs5,vs4]
  obtain ⟨s6,gs6,ps6,ms6,xs6⟩ := jal_step o s5 258391 258404 52#21 (by decide) (by decide) qs5 (by decide)
  have vs6 : s6.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs6,vs5]
  have qs6 : s6.pc = CommitBlocks.addr (Setup.begin 9) := ps6
  exact ⟨s6,(compose (compose (compose (compose (compose gs1 gs2) gs3) gs4) gs5) gs6),qs6,(((((ms1.trans ms2).trans ms3).trans ms4).trans ms5).trans ms6)⟩

private theorem disp9 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 250122)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 9) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 8 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 8) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 250122 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 250123 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 250123 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr 250124 := by rw [ps2,vs1,if_neg (by decide)]
  have vs2 : s2.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs2,vs1]
  obtain ⟨s3,gs3,ps3,ms3,xs3⟩ := jal_step o s2 250124 250137 52#21 (by decide) (by decide) qs2 (by decide)
  have vs3 : s3.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs3,vs2]
  have qs3 : s3.pc = CommitBlocks.addr 250137 := ps3
  obtain ⟨s4,gs4,ps4,ms4,xs4⟩ := addi_step o s3 250137 4095 (by decide) (by decide) qs3
  have vs4 : s4.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs4,vs3]; decide
  have qs4 : s4.pc = CommitBlocks.addr 250138 := ps4
  obtain ⟨s5,gs5,ps5,ms5,xs5⟩ := beq_step o s4 250138 (by decide) (by decide) qs4
  have qs5 : s5.pc = CommitBlocks.addr 250139 := by rw [ps5,vs4,if_neg (by decide)]
  have vs5 : s5.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs5,vs4]
  obtain ⟨s6,gs6,ps6,ms6,xs6⟩ := jal_step o s5 250139 250152 52#21 (by decide) (by decide) qs5 (by decide)
  have vs6 : s6.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs6,vs5]
  have qs6 : s6.pc = CommitBlocks.addr 250152 := ps6
  obtain ⟨s7,gs7,ps7,ms7,xs7⟩ := addi_step o s6 250152 4095 (by decide) (by decide) qs6
  have vs7 : s7.getReg .x20 = BitVec.ofNat 64 0 := by rw [xs7,vs6]; decide
  have qs7 : s7.pc = CommitBlocks.addr 250153 := ps7
  obtain ⟨s8,gs8,ps8,ms8,xs8⟩ := beq_step o s7 250153 (by decide) (by decide) qs7
  have qs8 : s8.pc = CommitBlocks.addr (Setup.begin 8) := by rw [ps8,vs7,if_pos (by decide)] <;> decide
  exact ⟨s8,(compose (compose (compose (compose (compose (compose (compose gs1 gs2) gs3) gs4) gs5) gs6) gs7) gs8),qs8,(((((((ms1.trans ms2).trans ms3).trans ms4).trans ms5).trans ms6).trans ms7).trans ms8)⟩

private theorem disp8 (o : Oracle) (s : MachineState) (pc : s.pc = CommitBlocks.addr 250122)
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag 8) + 0xfffffffffffffffc#64) :
    ∃ u, Segment o CommitSetup.im 9 s u ∧ u.pc = CommitBlocks.addr (Setup.begin 7) ∧ Moved s u := by
  obtain ⟨s1,gs1,ps1,ms1,xs1⟩ := addi_step o s 250122 4 (by decide) (by decide) pc
  have vs1 : s1.getReg .x20 = BitVec.ofNat 64 3 := by rw [xs1,cnt]; decide
  have qs1 : s1.pc = CommitBlocks.addr 250123 := ps1
  obtain ⟨s2,gs2,ps2,ms2,xs2⟩ := beq_step o s1 250123 (by decide) (by decide) qs1
  have qs2 : s2.pc = CommitBlocks.addr 250124 := by rw [ps2,vs1,if_neg (by decide)]
  have vs2 : s2.getReg .x20 = BitVec.ofNat 64 3 := by rw [xs2,vs1]
  obtain ⟨s3,gs3,ps3,ms3,xs3⟩ := jal_step o s2 250124 250137 52#21 (by decide) (by decide) qs2 (by decide)
  have vs3 : s3.getReg .x20 = BitVec.ofNat 64 3 := by rw [xs3,vs2]
  have qs3 : s3.pc = CommitBlocks.addr 250137 := ps3
  obtain ⟨s4,gs4,ps4,ms4,xs4⟩ := addi_step o s3 250137 4095 (by decide) (by decide) qs3
  have vs4 : s4.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs4,vs3]; decide
  have qs4 : s4.pc = CommitBlocks.addr 250138 := ps4
  obtain ⟨s5,gs5,ps5,ms5,xs5⟩ := beq_step o s4 250138 (by decide) (by decide) qs4
  have qs5 : s5.pc = CommitBlocks.addr 250139 := by rw [ps5,vs4,if_neg (by decide)]
  have vs5 : s5.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs5,vs4]
  obtain ⟨s6,gs6,ps6,ms6,xs6⟩ := jal_step o s5 250139 250152 52#21 (by decide) (by decide) qs5 (by decide)
  have vs6 : s6.getReg .x20 = BitVec.ofNat 64 2 := by rw [xs6,vs5]
  have qs6 : s6.pc = CommitBlocks.addr 250152 := ps6
  obtain ⟨s7,gs7,ps7,ms7,xs7⟩ := addi_step o s6 250152 4095 (by decide) (by decide) qs6
  have vs7 : s7.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs7,vs6]; decide
  have qs7 : s7.pc = CommitBlocks.addr 250153 := ps7
  obtain ⟨s8,gs8,ps8,ms8,xs8⟩ := beq_step o s7 250153 (by decide) (by decide) qs7
  have qs8 : s8.pc = CommitBlocks.addr 250154 := by rw [ps8,vs7,if_neg (by decide)]
  have vs8 : s8.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs8,vs7]
  obtain ⟨s9,gs9,ps9,ms9,xs9⟩ := jal_step o s8 250154 258416 33048#21 (by decide) (by decide) qs8 (by decide)
  have vs9 : s9.getReg .x20 = BitVec.ofNat 64 1 := by rw [xs9,vs8]
  have qs9 : s9.pc = CommitBlocks.addr (Setup.begin 7) := ps9
  exact ⟨s9,(compose (compose (compose (compose (compose (compose (compose (compose gs1 gs2) gs3) gs4) gs5) gs6) gs7) gs8) gs9),qs9,((((((((ms1.trans ms2).trans ms3).trans ms4).trans ms5).trans ms6).trans ms7).trans ms8).trans ms9)⟩

theorem dispatch (o : Oracle) (d : Fin 24) (sh : shared d = true) (s : MachineState)
    (pc : s.pc = CommitBlocks.addr (loopEnd d))
    (cnt : s.getReg .x20 = BitVec.ofNat 64 (Image.tag d) + 0xfffffffffffffffc#64) :
    ∃ t, Segment o CommitSetup.im (dispatchLen d) s t ∧ t.pc = CommitBlocks.addr (Setup.begin (d.val-1)) ∧ Moved s t := by
  have which : ∀ e : Fin 24, shared e = true → e.val = 23 ∨ e.val = 22 ∨ e.val = 21 ∨ e.val = 17 ∨ e.val = 16 ∨ e.val = 14 ∨ e.val = 13 ∨ e.val = 12 ∨ e.val = 11 ∨ e.val = 10 ∨ e.val = 9 ∨ e.val = 8 := by decide
  obtain ⟨dv,hd⟩ := d
  rcases which ⟨dv,hd⟩ sh with h|h|h|h|h|h|h|h|h|h|h|h

  · simp only at h; subst h; exact disp23 o s (pc.trans (show CommitBlocks.addr (loopEnd 23) = CommitBlocks.addr 151718 by decide)) cnt
  · simp only at h; subst h; exact disp22 o s (pc.trans (show CommitBlocks.addr (loopEnd 22) = CommitBlocks.addr 151718 by decide)) cnt
  · simp only at h; subst h; exact disp21 o s (pc.trans (show CommitBlocks.addr (loopEnd 21) = CommitBlocks.addr 151718 by decide)) cnt
  · simp only at h; subst h; exact disp17 o s (pc.trans (show CommitBlocks.addr (loopEnd 17) = CommitBlocks.addr 239053 by decide)) cnt
  · simp only at h; subst h; exact disp16 o s (pc.trans (show CommitBlocks.addr (loopEnd 16) = CommitBlocks.addr 239053 by decide)) cnt
  · simp only at h; subst h; exact disp14 o s (pc.trans (show CommitBlocks.addr (loopEnd 14) = CommitBlocks.addr 250122 by decide)) cnt
  · simp only at h; subst h; exact disp13 o s (pc.trans (show CommitBlocks.addr (loopEnd 13) = CommitBlocks.addr 250122 by decide)) cnt
  · simp only at h; subst h; exact disp12 o s (pc.trans (show CommitBlocks.addr (loopEnd 12) = CommitBlocks.addr 258374 by decide)) cnt
  · simp only at h; subst h; exact disp11 o s (pc.trans (show CommitBlocks.addr (loopEnd 11) = CommitBlocks.addr 258374 by decide)) cnt
  · simp only at h; subst h; exact disp10 o s (pc.trans (show CommitBlocks.addr (loopEnd 10) = CommitBlocks.addr 258374 by decide)) cnt
  · simp only at h; subst h; exact disp9 o s (pc.trans (show CommitBlocks.addr (loopEnd 9) = CommitBlocks.addr 250122 by decide)) cnt
  · simp only at h; subst h; exact disp8 o s (pc.trans (show CommitBlocks.addr (loopEnd 8) = CommitBlocks.addr 250122 by decide)) cnt
-- END GENERATED DISPATCH

theorem depth (o : Oracle) (d : Fin 24) (leaves : Nat→Binding.Digest)
    (can : ∀ k, Canonical 24 (leaves k)) (s : MachineState) (pc : s.pc=CommitBlocks.addr (Setup.begin d))
    (kind : s.getReg .x5=0) (regular : d.val<23 → s.getReg .x11=64 ∧ s.getReg .x13=0)
    (initial : Snapshot (cell s) (node (rawC o) leaves) d (2^d.val)) :
    ∃ t, Segment o CommitSetup.im (Setup.len d+depthSteps d) s t ∧ Done o leaves d (depthEnd d) s t := by
  obtain ⟨v,setup,mem',cur,cnt⟩ := Setup.start_level o s d pc kind regular
  have init := snapshot_mem mem' initial
  by_cases big : 8≤d.val
  · obtain ⟨_,_,div,pos⟩ := (reps d).1 big
    let n := groups d-1
    have eq : groups d=n+1 := by dsimp [n];omega
    have num : v.getReg .x20=BitVec.ofNat 64 (4*n+Image.tag d) := by
      rw [cnt,Setup.count,if_pos big];rfl
    obtain ⟨t,sg,done,fin⟩ := counted_level o d big leaves can n (2^d.val) v cur le_rfl
      (by rw [←eq,div,Nat.pow_succ];omega) num init
    by_cases sh : shared d = true
    · obtain ⟨u,du,upc,um⟩ := dispatch o d sh t done.pc fin
      have k (r : Reg) (h : r ≠ .x20) := um.keep r h
      refine ⟨u,?_,⟨?_,snapshot_mem um.mem done.heap,
        ((Outside.of_mem mem').trans done.outside).trans (Outside.of_mem um.mem),
        ⟨(k _ (by decide)).trans done.tags.1,(k _ (by decide)).trans done.tags.2.1,(k _ (by decide)).trans done.tags.2.2⟩,
        (k _ (by decide)).trans done.output⟩⟩
      · rw [depthSteps,ite_eq_left big,eq,←Nat.add_assoc];exact compose (compose setup sg) du
      · rw [depthEnd,if_pos sh];exact upc
    · have z : dispatchLen d = 0 := by
        have zero : ∀ e : Fin 24, shared e = false → dispatchLen e = 0 := by decide
        exact zero d (by simpa using sh)
      refine ⟨t,?_,{done with outside := (Outside.of_mem mem').trans done.outside, pc := ?_}⟩
      · rw [depthSteps,ite_eq_left big,eq,z,Nat.add_zero];exact compose setup sg
      · rw [depthEnd,if_neg sh];exact done.pc
  · obtain ⟨len,pos⟩ := (reps d).2 (by omega)
    have sz : 2^d.val+Image.unroll d=2^(d.val+1) := by rw [len,Nat.pow_succ];omega
    obtain ⟨t,sg,c,ready,ext,_,last⟩ := group_prefix o d (2^d.val) le_rfl leaves can v cur init (Image.unroll d) le_rfl sz.le
    have nsh : shared d = false := by
      have low : ∀ e : Fin 24, e.val < 8 → shared e = false := by decide
      exact low d (by omega)
    refine ⟨t,?_,⟨?_,sz ▸ ready,(Outside.of_mem mem').trans ext,c.regs.hash,?_⟩⟩
    · rw [depthSteps,ite_eq_right big];exact compose setup sg
    · simpa [depthEnd,nsh,loopEnd,big,Outer.tailPC] using c.pc
    · rw [←sz];exact last pos

end CommitGolfCandidate.Reconstruction.CommitParents
