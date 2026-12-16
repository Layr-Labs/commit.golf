import CommitGolfCandidate.ReconstructedCommitParentsGroup

namespace CommitGolfCandidate.Reconstruction.CommitParents.Outer
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 Binding CommitExact
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

def tailPC (d : Nat) := Image.start d (Image.unroll d)
def back (d : Nat) := BitVec.ofNat 21 (2^21-4*(tailPC d+4-Image.levelStart d))

/-- The group counter holds `4*remaining + tag`; the tag (below four) survives the
final decrement, so a block shared by several levels can dispatch on it. -/
def ops (d : Nat) : List Instr := [.ADD .x18 .x18 .x22, .ADD .x19 .x19 .x22,
  .ADDI .x20 .x20 4092,.BLT .x20 .x0 8,.JAL .x0 (back d)]

private def baseOp : Option Instruction → Option Instr
  | some (.base i) => some i
  | _ => none

private theorem code : ∀ d : Fin 24, 8 ≤ d.val → ((ops d).zipIdx).all (fun row =>
    baseOp (decodeInstruction (Image.readAt (tailPC d+row.2))) == some row.1) = true := by decide

theorem fetch_control (d : Fin 24) (hd : 8≤d.val) (i : Fin 5) (s : MachineState)
    (pc : s.pc=CommitBlocks.addr (tailPC d+i.val)) :
    fetch CommitSetup.im s=some (.base ((ops d)[i.val]'i.isLt)) := by
  have member : ((ops d)[i.val]'i.isLt,i.val) ∈ (ops d).zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem i.isLt)
  have word := beq_iff_eq.1 (List.all_eq_true.1 (code d hd) _ member)
  have lim : ∀ e : Fin 24, tailPC e+5≤259650 := by decide
  have small : tailPC d+i.val <259650 := by have := lim d;have := i.isLt;omega
  change baseOp (decodeInstruction (Image.readAt (tailPC d+i.val)))=some (ops d)[i.val] at word
  rw [Image.readAt,dif_pos small] at word
  apply CommitSetup.fetch_at ⟨_,small⟩ _ _ s pc
  generalize h : decodeInstruction (Artifact.commitCode.get 32 ⟨_,small⟩) = x at word ⊢
  cases x <;> simp_all [baseOp]
  rename_i instr
  cases instr <;> simp_all [baseOp] <;> rfl

private theorem pcadd (i n : Nat) :
    CommitBlocks.addr i+BitVec.ofNat 64 (4*n)=CommitBlocks.addr (i+n) := by
  unfold CommitBlocks.addr;rw [←BitVec.ofNat_add];congr 1;omega

structure EndRegs (s t : MachineState) : Prop where
  src : t.getReg .x18=s.getReg .x18+s.getReg .x22
  dst : t.getReg .x19=s.getReg .x19+s.getReg .x22
  keep : ∀ r, r≠.x18 → r≠.x19 → r≠.x20 → t.getReg r=s.getReg r

private theorem jump_mem (s : MachineState) (off : BitVec 21) : (execInstrBr s (.JAL .x0 off)).mem=s.mem := rfl
private theorem jump_reg (s : MachineState) (off : BitVec 21) (r : Reg) : (execInstrBr s (.JAL .x0 off)).getReg r=s.getReg r := rfl

theorem slt_small (m : Nat) (h : m < 2^63) : BitVec.slt (BitVec.ofNat 64 m) 0#64 = false := by
  have msb : (BitVec.ofNat 64 m).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  rw [BitVec.slt_eq_decide]
  simp only [decide_eq_false_iff_not, Int.not_lt]
  rw [BitVec.toInt_eq_toNat_of_msb msb]
  simp; omega

theorem slt_tag (t : Nat) (h : t < 4) : BitVec.slt (BitVec.ofNat 64 t + 0xfffffffffffffffc#64) 0#64 = true := by
  rcases t with _|_|_|_|t
  all_goals first | decide | omega

theorem dec4 (n t : Nat) : BitVec.ofNat 64 (4*(n+1)+t) + 0xfffffffffffffffc#64 = BitVec.ofNat 64 (4*n+t) := by
  rw [show 4*(n+1)+t = (4*n+t)+4 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  rw [show BitVec.ofNat 64 4 + 0xfffffffffffffffc#64 = 0 from rfl]
  exact BitVec.add_zero _

theorem suffix (o : Oracle) (d : Fin 24) (hd : 8≤d.val) (s : MachineState)
    (start : s.pc=CommitBlocks.addr (tailPC d)) (n tag : Nat) (htag : tag < 4) (small : 4*n+tag < 2^63)
    (count : s.getReg .x20=BitVec.ofNat 64 (4*n+tag)) :
    ∃ t, Segment o CommitSetup.im (if n=0 then 4 else 5) s t ∧
      t.pc=CommitBlocks.addr (if n=0 then tailPC d+5 else Image.start d 0) ∧ t.mem=s.mem ∧ EndRegs s t ∧
      t.getReg .x20 = (if n=0 then BitVec.ofNat 64 tag + 0xfffffffffffffffc#64 else BitVec.ofNat 64 (4*(n-1)+tag)) := by
  let a := execInstrBr s (.ADD .x18 .x18 .x22)
  let b := execInstrBr a (.ADD .x19 .x19 .x22)
  let c := execInstrBr b (.ADDI .x20 .x20 4092)
  let e := execInstrBr c (.BLT .x20 .x0 8)
  have sa : Segment o CommitSetup.im 1 s a :=
    plain o _ s a _ (fetch_control d hd 0 s (by simpa using start)) rfl
  have ap : a.pc=CommitBlocks.addr (tailPC d+1) := by rw [CommitBlocks.addr_next,←start];rfl
  have sb : Segment o CommitSetup.im 1 a b := plain o _ a b _ (fetch_control d hd 1 a ap) rfl
  have bp : b.pc=CommitBlocks.addr (tailPC d+2) := by rw [CommitBlocks.addr_next (tailPC d+1),←ap];rfl
  have sc : Segment o CommitSetup.im 1 b c := plain o _ b c _ (fetch_control d hd 2 b bp) rfl
  have cp : c.pc=CommitBlocks.addr (tailPC d+3) := by rw [CommitBlocks.addr_next (tailPC d+2),←bp];rfl
  have se : Segment o CommitSetup.im 1 c e := plain o _ c e _ (fetch_control d hd 3 c cp) rfl
  have s4 := compose (compose (compose sa sb) sc) se
  have word : c.getReg .x20=BitVec.ofNat 64 (4*n+tag)+0xfffffffffffffffc#64 := by
    change s.getReg .x20+0xfffffffffffffffc#64=_
    rw [count]
  have old : EndRegs s c := by
    refine ⟨rfl,rfl,?_⟩
    intro r x y z
    simp [c,b,a,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ x.symm,
      MachineState.getReg_setReg_ne _ _ _ _ y.symm,MachineState.getReg_setReg_ne _ _ _ _ z.symm]
  have proj (t : MachineState) (keep : ∀ r, t.getReg r=c.getReg r) : EndRegs s t :=
    ⟨(keep _).trans old.src,(keep _).trans old.dst,fun r x y z => (keep _).trans (old.keep r x y z)⟩
  have eDecl : e = if BitVec.slt (c.getReg .x20) (c.getReg .x0) then c.setPC (c.pc+8) else c.setPC (c.pc+4) := rfl
  have zero : c.getReg .x0 = 0#64 := rfl
  by_cases z : n=0
  · subst n
    have neg := slt_tag tag htag
    have eq : e=c.setPC (c.pc+8) := by rw [eDecl,word,zero];simp only [Nat.mul_zero,Nat.zero_add] at neg ⊢;rw [neg];rfl
    refine ⟨e,by simpa using s4,?_,by rw [eq];rfl,proj e (fun _=>by rw [eq];rfl),?_⟩
    · rw [eq];change c.pc+8=CommitBlocks.addr (tailPC d+5)
      rw [cp];exact pcadd (tailPC d+3) 2
    · rw [eq];change c.getReg .x20 = _;rw [word];simp
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    have w' : c.getReg .x20=BitVec.ofNat 64 (4*m+tag) := word.trans (dec4 m tag)
    have pos := slt_small (4*m+tag) (by omega)
    have eq : e=c.setPC (c.pc+4) := by rw [eDecl,w',zero,pos];rfl
    have ep : e.pc=CommitBlocks.addr (tailPC d+4) := by
      rw [eq];change c.pc+4=_;rw [cp];exact pcadd (tailPC d+3) 1
    let u := execInstrBr e (.JAL .x0 (back d))
    have su : Segment o CommitSetup.im 1 e u := plain o _ e u _ (fetch_control d hd 4 e ep) rfl
    have backPC : ∀ f : Fin 24, 8≤f.val →
        CommitBlocks.addr (tailPC f+4)+signExtend21 (back f)=CommitBlocks.addr (Image.start f 0) := by decide
    refine ⟨u,by simpa [z] using compose s4 su,?_,?_,?_,?_⟩
    · change e.pc+signExtend21 (back d)=_
      exact (congrArg (·+signExtend21 (back d)) ep).trans ((backPC d hd).trans (by simp))
    · apply (jump_mem e (back d)).trans
      rw [eq];rfl
    · apply proj
      intro r;apply (jump_reg e (back d) r).trans
      rw [eq];rfl
    · apply (jump_reg e (back d) .x20).trans
      rw [eq];change c.getReg .x20 = _;rw [w'];simp

end CommitGolfCandidate.Reconstruction.CommitParents.Outer
