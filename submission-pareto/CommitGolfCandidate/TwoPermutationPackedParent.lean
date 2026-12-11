import CommitGolfCandidate.TwoPermutationPackedImage
import CommitGolfCandidate.ProjectedMask

namespace TwoPermutationPrototype.Packed.Checker
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 OracleComp OracleSpec ShortTree
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
attribute [local irreducible] execute readBuffer writeBits capCompressionAnswer

/-- The scratch value the masking stub leaves in x31. -/
def stubTop (answer : BitVec 256) : Word := (padLow answer).extractLsb' 192 64

private theorem state_ext {a b : MachineState} (h1 : a.regs = b.regs) (h2 : a.mem = b.mem)
    (h3 : a.code = b.code) (h4 : a.pc = b.pc) (h5 : a.committed = b.committed)
    (h6 : a.publicValues = b.publicValues) (h7 : a.privateInput = b.privateInput)
    (h8 : a.inputBufBase = b.inputBufBase) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; rfl

private theorem set_reg_set_pc (t : MachineState) (r : Reg) (v a : Word) :
    (t.setPC a).setReg r v=(t.setReg r v).setPC a := by cases r <;> rfl

private theorem set_pc_twice (t : MachineState) (a b : Word) : (t.setPC a).setPC b=t.setPC b := rfl

private theorem set_mem_set_pc (t : MachineState) (q v a : Word) :
    (t.setPC a).setMem q v=(t.setMem q v).setPC a := rfl

private theorem set_mem_set_reg (t : MachineState) (r : Reg) (q v w : Word) :
    (t.setReg r v).setMem q w=(t.setMem q w).setReg r v := by cases r <;> rfl

private theorem set_reg_twice (t : MachineState) (v w : Word) :
    (t.setReg .x31 v).setReg .x31 w=t.setReg .x31 w := by
  simp only [MachineState.setReg]
  congr 1
  funext r
  split <;> rfl

private theorem stub_chain_reg (t : MachineState) (d : Reg) (dNe : d ≠ .x31) (enter leave : BitVec 21)
    (base : Nat) (x : Word) (dest : t.getReg d=BitVec.ofNat 64 base)
    (top : t.getMem (BitVec.ofNat 64 base+signExtend12 24)=x) :
    execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr t
      (.JAL .x0 enter)) (.LD .x31 d 24)) (.SLLI .x31 .x31 18)) (.SRLI .x31 .x31 18)) (.SD d .x31 24))
      (.JAL .x0 leave) =
    ((t.setMem (BitVec.ofNat 64 base+signExtend12 24) ((x <<< 18) >>> 18)).setReg .x31
      ((x <<< 18) >>> 18)).setPC (t.pc+signExtend21 enter+4+4+4+4+signExtend21 leave) := by
  let p1 := t.pc+signExtend21 enter
  let t1 := t.setPC p1
  have e1 : execInstrBr t (.JAL .x0 enter)=t1 := rfl
  have e2 : execInstrBr t1 (.LD .x31 d 24)=(t1.setReg .x31 x).setPC (p1+4) := by
    change (t1.setReg .x31 (t1.getMem (t1.getReg d+signExtend12 24))).setPC (t1.pc+4) = _
    have g : t1.getReg d=t.getReg d := MachineState.getReg_setPC
    have m : t1.getMem (BitVec.ofNat 64 base+signExtend12 24)=x := top
    rw [g,dest,m]
    rfl
  let t2 := (t1.setReg .x31 x).setPC (p1+4)
  have g2 : t2.getReg .x31=x := by
    simp only [t2,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x31≠Reg.x0 by decide)]
  have e3 : execInstrBr t2 (.SLLI .x31 .x31 18)=(t2.setReg .x31 (x <<< 18)).setPC (p1+4+4) := by
    change (t2.setReg .x31 (t2.getReg .x31 <<< (18 : BitVec 6).toNat)).setPC (t2.pc+4) = _
    rw [g2]
    rfl
  let t3 := (t2.setReg .x31 (x <<< 18)).setPC (p1+4+4)
  have g3 : t3.getReg .x31=x <<< 18 := by
    simp only [t3,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x31≠Reg.x0 by decide)]
  have e4 : execInstrBr t3 (.SRLI .x31 .x31 18)=(t3.setReg .x31 ((x <<< 18) >>> 18)).setPC (p1+4+4+4) := by
    change (t3.setReg .x31 (t3.getReg .x31 >>> (18 : BitVec 6).toNat)).setPC (t3.pc+4) = _
    rw [g3]
    rfl
  let t4 := (t3.setReg .x31 ((x <<< 18) >>> 18)).setPC (p1+4+4+4)
  have g4 : t4.getReg .x31=(x <<< 18) >>> 18 := by
    simp only [t4,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x31≠Reg.x0 by decide)]
  have g4d : t4.getReg d=BitVec.ofNat 64 base := by
    simp only [t4,t3,t2,t1,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm dNe)]
    exact dest
  have e5 : execInstrBr t4 (.SD d .x31 24)=
      (t4.setMem (BitVec.ofNat 64 base+signExtend12 24) ((x <<< 18) >>> 18)).setPC (p1+4+4+4+4) := by
    change (t4.setMem (t4.getReg d+signExtend12 24) (t4.getReg .x31)).setPC (t4.pc+4) = _
    rw [g4d,g4]
    rfl
  rw [e1,e2,e3,e4,e5]
  change ((t4.setMem _ _).setPC (p1+4+4+4+4)).setPC (p1+4+4+4+4+signExtend21 leave) = _
  simp only [t4,t3,t2,t1,set_reg_set_pc,set_pc_twice,set_mem_set_pc,set_reg_twice,set_mem_set_reg]
  rfl

private theorem stub_chain (site : ProjectSite) (t : MachineState) (base : Nat) (x : Word)
    (dest : t.getReg site.dest=BitVec.ofNat 64 base)
    (top : t.getMem (BitVec.ofNat 64 base+signExtend12 24)=x) :
    execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr t
      (.JAL .x0 site.enter)) (site.op 0)) (site.op 1)) (site.op 2)) (site.op 3)) (site.op 4) =
    ((t.setMem (BitVec.ofNat 64 base+signExtend12 24) ((x <<< 18) >>> 18)).setReg .x31
      ((x <<< 18) >>> 18)).setPC (t.pc+signExtend21 site.enter+4+4+4+4+signExtend21 site.leave) := by
  cases site
  · exact stub_chain_reg t .x23 (by decide) _ _ base x dest top
  · exact stub_chain_reg t .x12 (by decide) _ _ base x dest top

/-- The compression call followed by the out-of-line mask: the stored digest
is the padded reply, and x31 holds its top word. -/
theorem parent_hash_step (site : ProjectSite) (cap : site = .cap) (s : MachineState) (source target : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*site.start))
    (src : s.getReg .x10=BitVec.ofNat 64 source) (dst : s.getReg .x12=BitVec.ofNat 64 target)
    (mask : s.getReg site.dest=s.getReg .x12)
    (selector : s.getReg .x5=0 ∧ s.getReg .x11=64 ∧ s.getReg .x13=0)
    (srcRoom : source+64≤MEMORY_BYTES) (dstRoom : target+32≤MEMORY_BYTES)
    (srcAlign : source%8=0) (dstAlign : target%8=0) (fuel : Nat) :
    execute packedImage (7+fuel) s false = do
      let answer ← World.query (.inr (.inl (readBuffer s (source+32) 32 ++ readBuffer s source 32)))
      let result ← execute packedImage fuel
        (((capCompressionAnswer s (padLow answer)).setReg .x31 (stubTop answer)).setPC (s.pc+8)) false
      return result.charge 14 1 := by
  have lim : MEMORY_BYTES<2^64 := by decide
  have srcV : rangeValid (s.getReg .x10) 64=true := by
    simp only [src,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : source<2^64),decide_eq_true_eq];exact srcRoom
  have dstV : rangeValid (s.getReg .x12) 32=true := by
    simp only [dst,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : target<2^64),decide_eq_true_eq];exact dstRoom
  have asrc : (s.getReg .x10).toNat%8=0 := by simpa [src,Nat.mod_eq_of_lt (by omega : source<2^64)] using srcAlign
  have adst : (s.getReg .x12).toNat%8=0 := by simpa [dst,Nat.mod_eq_of_lt (by omega : target<2^64)] using dstAlign
  have hash := cap_compression_execute packedImage s (project_fetch _ _ pc) selector srcV dstV asrc adst (fuel+6) false
  change execute packedImage (1+(fuel+6)) s false = (do
    let answer ← World.query (.inr (.inl (readBuffer s (s.getReg .x10).toNat 64)))
    let result ← execute packedImage (fuel+6) (capCompressionAnswer s answer) false
    return result.charge 8 1) at hash
  rw [src,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : source<2^64),read_compression_halves s source srcAlign] at hash
  rw [show 7+fuel=1+(fuel+6) by omega,hash]
  congr 1
  funext answer
  change BitVec 256 at answer
  let raw := capCompressionAnswer s answer
  let j1 := execInstrBr raw (.JAL .x0 site.enter)
  let l := execInstrBr j1 (site.op 0)
  let sl := execInstrBr l (site.op 1)
  let sr := execInstrBr sl (site.op 2)
  let st := execInstrBr sr (site.op 3)
  let j2 := execInstrBr st (site.op 4)
  have rawPC : raw.pc=BitVec.ofNat 64 (4096+4*(site.start+1)) := by
    have moved : raw.pc=s.pc+4 := by unfold raw capCompressionAnswer writeBits;rfl
    rw [moved,pc]
    subst cap; rfl
  have j1PC : j1.pc=BitVec.ofNat 64 (4096+4*(site.stub+0)) := by
    change raw.pc+signExtend21 site.enter=_
    rw [rawPC]; subst cap; rfl
  have lPC : l.pc=BitVec.ofNat 64 (4096+4*(site.stub+1)) := by
    change j1.pc+4=_; rw [j1PC]; subst cap; rfl
  have slPC : sl.pc=BitVec.ofNat 64 (4096+4*(site.stub+2)) := by
    change l.pc+4=_; rw [lPC]; subst cap; rfl
  have srPC : sr.pc=BitVec.ofNat 64 (4096+4*(site.stub+3)) := by
    change sl.pc+4=_; rw [slPC]; subst cap; rfl
  have stPC : st.pc=BitVec.ofNat 64 (4096+4*(site.stub+4)) := by
    change sr.pc+4=_; rw [srPC]; subst cap; rfl
  have destNe : site.dest ≠ .x31 := by subst cap; decide
  have rawDest : raw.getReg site.dest=BitVec.ofNat 64 target := by
    unfold raw; rw [cap_compression_register,mask,dst]
  have srDest : sr.getReg site.dest=BitVec.ofNat 64 target := by
    subst cap; exact rawDest
  have addr : BitVec.ofNat 64 target+signExtend12 24=BitVec.ofNat 64 (target+24) := by
    change BitVec.ofNat 64 target+BitVec.ofNat 64 24=_
    rw [←BitVec.ofNat_add]
  have valid : accessValid (BitVec.ofNat 64 (target+24)) 8=true := by
    simp only [accessValid,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : target+24<2^64),
      Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega,by omega⟩
  have rawMem : raw = writeBits s (BitVec.ofNat 64 target) answer := by
    unfold raw capCompressionAnswer; rw [dst]
  have top : raw.getMem (BitVec.ofNat 64 (target+24)) = answer.extractLsb' 192 64 := by
    rw [rawMem]; exact reply_top_word s target answer dstAlign
  have j1Reg : ∀ r, j1.getReg r=raw.getReg r := by
    intro r; simp only [j1,execInstrBr,MachineState.getReg_setPC]; rfl
  have a1 : j1.getReg site.dest+signExtend12 24=BitVec.ofNat 64 (target+24) := by
    rw [j1Reg,rawDest,addr]
  have lStep : ordinaryStep j1 (.base (site.op 0))=some l := by
    subst cap; simp only [ProjectSite.op,ProjectSite.dest] at a1 ⊢ <;>
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,a1,valid,↓reduceIte] <;> rfl
  have stStep : ordinaryStep sr (.base (site.op 3))=some st := by
    have a3 : sr.getReg site.dest+signExtend12 24=BitVec.ofNat 64 (target+24) := by rw [srDest,addr]
    subst cap; simp only [ProjectSite.op,ProjectSite.dest] at a3 ⊢ <;>
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,a3,valid,↓reduceIte] <;> rfl
  have srTop : sr.getReg .x31=stubTop answer := by
    have lv : l.getReg .x31=answer.extractLsb' 192 64 := by
      have : l.getReg .x31=j1.getMem (j1.getReg site.dest+signExtend12 24) := by
        subst cap; simp only [l,ProjectSite.op,execInstrBr,MachineState.getReg_setPC,
          MachineState.getReg_setReg_eq (show Reg.x31≠Reg.x0 by decide)]
      rw [this,a1]
      exact top
    have : sr.getReg .x31=(l.getReg .x31 <<< (18 : BitVec 6).toNat) >>> (18 : BitVec 6).toNat := by
      simp only [sr,sl,ProjectSite.op,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_eq (show Reg.x31≠Reg.x0 by decide)]
    rw [this,lv]
    exact top_word_shift answer
  have final : j2=((capCompressionAnswer s (padLow answer)).setReg .x31 (stubTop answer)).setPC (s.pc+8) := by
    have chain := stub_chain site raw target (answer.extractLsb' 192 64) rawDest (by rw [addr]; exact top)
    rw [top_word_shift] at chain
    change execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr raw
      (.JAL .x0 site.enter)) (site.op 0)) (site.op 1)) (site.op 2)) (site.op 3)) (site.op 4) = _
    rw [chain,addr]
    have endPC : raw.pc+signExtend21 site.enter+4+4+4+4+signExtend21 site.leave=s.pc+8 := by
      rw [rawPC,pc]; subst cap; rfl
    rw [endPC]
    have whole := masked_reply_memory s target answer dstAlign (by omega)
    have rawFrame := write_frame s (BitVec.ofNat 64 target) answer
    have padFrame := write_frame s (BitVec.ofNat 64 target) (padLow answer)
    have target' : capCompressionAnswer s (padLow answer) = writeBits s (BitVec.ofNat 64 target) (padLow answer) := by
      unfold capCompressionAnswer; rw [dst]
    congr 2
    rw [rawMem,target']
    rw [rawFrame] at whole ⊢
    conv => rhs; rw [padFrame]
    rw [padFrame] at whole
    simp only [MachineState.setMem] at whole ⊢
    rw [whole]
  rw [CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (project_fetch_jump site raw rawPC)
      (show ordinaryStep raw _=some j1 from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (project_fetch_stub site cap 0 (by decide) j1 j1PC) lStep,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (project_fetch_stub site cap 1 (by decide) l lPC)
      (show ordinaryStep l _=some sl by subst cap; rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (project_fetch_stub site cap 2 (by decide) sl slPC)
      (show ordinaryStep sl _=some sr by subst cap; rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (project_fetch_stub site cap 3 (by decide) sr srPC) stStep,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (project_fetch_stub site cap 4 (by decide) st stPC)
      (show ordinaryStep st _=some j2 by subst cap; rfl),
    final]
  have cyc : ∀ k, instructionCycles (.base (site.op k))=1 := by
    intro k; subst cap; rcases k with _|_|_|_|_|k <;> rfl
  have cycJ : instructionCycles (.base (.JAL .x0 site.enter))=1 := by subst cap; rfl
  simp only [bind_assoc,pure_bind,Execution.charge,cyc,cycJ,Nat.zero_add]
  congr 1
  funext x
  congr 2
  omega

/-- Shift used by the lower stub: 18 (238-bit digest) below level one, 16 (240-bit) at it. -/
def shiftOf (left : Nat) : Word := if left < 9 then 18#64 else if left < 16 then 16#64 else 0#64
def shiftMask (left : Nat) (x : Word) : Word :=
  (x <<< ((shiftOf left).toNat % 64)) >>> ((shiftOf left).toNat % 64)

private theorem set_reg_twice' (t : MachineState) (r : Reg) (v w : Word) :
    (t.setReg r v).setReg r w=t.setReg r w := by
  cases r <;> simp only [MachineState.setReg] <;> congr 1 <;> funext r' <;> split <;> rfl

private theorem swap_31_7 (t : MachineState) (u v : Word) :
    (t.setReg .x31 u).setReg .x7 v=(t.setReg .x7 v).setReg .x31 u := by
  simp only [MachineState.setReg]
  congr 1
  funext r'
  cases r' <;> rfl

private theorem shift_value (left : Nat) (lb : left ≤ 16) :
    (if BitVec.ult (BitVec.ofNat 64 left) (signExtend12 9) then (1 : Word) else 0) +
      (if BitVec.ult (BitVec.ofNat 64 left) (signExtend12 9) then (1 : Word) else 0) +
      (if BitVec.ult (BitVec.ofNat 64 left) (signExtend12 16) then (1 : Word) else 0) <<< (4 : Nat) =
    shiftOf left := by
  have e : BitVec.ult (BitVec.ofNat 64 left) (signExtend12 9) = decide (left < 9) := by
    rw [show signExtend12 (9 : BitVec 12) = BitVec.ofNat 64 9 by decide, BitVec.ult]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : left < 2^64)]
  have e' : BitVec.ult (BitVec.ofNat 64 left) (signExtend12 16) = decide (left < 16) := by
    rw [show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, BitVec.ult]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : left < 2^64)]
  rw [e, e']
  unfold shiftOf
  by_cases h : left < 9
  · simp [h, show left < 16 by omega] <;> decide
  · by_cases h' : left < 16 <;> simp [h, h'] <;> decide

private theorem lower_chain (t : MachineState) (base left : Nat) (x : Word)
    (dest : t.getReg .x23=BitVec.ofNat 64 base) (cnt : t.getReg .x29=BitVec.ofNat 64 left) (lb : left ≤ 16)
    (top : t.getMem (BitVec.ofNat 64 base+signExtend12 24)=x) :
    execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr
      (execInstrBr (execInstrBr (execInstrBr t
      (.JAL .x0 ProjectSite.lower.enter)) (lowerOp 0)) (lowerOp 1)) (lowerOp 2)) (lowerOp 3)) (lowerOp 4)) (lowerOp 5))
      (lowerOp 6)) (lowerOp 7)) (lowerOp 8)) (lowerOp 9) =
    (((t.setMem (BitVec.ofNat 64 base+signExtend12 24) (shiftMask left x)).setReg .x7 (shiftOf left)).setReg .x31
      (shiftMask left x)).setPC (t.pc+signExtend21 ProjectSite.lower.enter+4+4+4+4+4+4+4+4+4+signExtend21 2096036) := by
  let p1 := t.pc+signExtend21 ProjectSite.lower.enter
  let t1 := t.setPC p1
  have e1 : execInstrBr t (.JAL .x0 ProjectSite.lower.enter)=t1 := rfl
  let b : Word := if BitVec.ult (BitVec.ofNat 64 left) (signExtend12 9) then 1 else 0
  have e2 : execInstrBr t1 (lowerOp 0)=(t1.setReg .x7 b).setPC (p1+4) := by
    change (t1.setReg .x7 (if BitVec.ult (t1.getReg .x29) (signExtend12 9) then 1 else 0)).setPC (t1.pc+4) = _
    have g : t1.getReg .x29=t.getReg .x29 := MachineState.getReg_setPC
    rw [g,cnt]
    rfl
  let t2 := (t1.setReg .x7 b).setPC (p1+4)
  have g2 : t2.getReg .x7=b := by
    simp only [t2,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x7≠Reg.x0 by decide)]
  have e3 : execInstrBr t2 (lowerOp 1)=(t2.setReg .x7 (b+b)).setPC (p1+4+4) := by
    change (t2.setReg .x7 (t2.getReg .x7+t2.getReg .x7)).setPC (t2.pc+4) = _
    rw [g2]
    rfl
  let t3a := (t2.setReg .x7 (b+b)).setPC (p1+4+4)
  let c : Word := if BitVec.ult (BitVec.ofNat 64 left) (signExtend12 16) then 1 else 0
  have g3a : t3a.getReg .x7=b+b := by
    simp only [t3a,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x7≠Reg.x0 by decide)]
  have e3b : execInstrBr t3a (lowerOp 2)=(t3a.setReg .x31 c).setPC (p1+4+4+4) := by
    change (t3a.setReg .x31 (if BitVec.ult (t3a.getReg .x29) (signExtend12 16) then 1 else 0)).setPC (t3a.pc+4) = _
    have g : t3a.getReg .x29=t.getReg .x29 := by
      simp only [t3a,t2,t1,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x7≠Reg.x29 by decide)]
    rw [g,cnt]
    rfl
  let t3b := (t3a.setReg .x31 c).setPC (p1+4+4+4)
  have e3c : execInstrBr t3b (lowerOp 3)=(t3b.setReg .x31 (c <<< (4 : Nat))).setPC (p1+4+4+4+4) := by
    change (t3b.setReg .x31 (t3b.getReg .x31 <<< (4#6 : BitVec 6).toNat)).setPC (t3b.pc+4) = _
    have g : t3b.getReg .x31=c := by
      simp only [t3b,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x31≠Reg.x0 by decide)]
    rw [g]
    rfl
  let t3 := (t3b.setReg .x31 (c <<< (4 : Nat))).setPC (p1+4+4+4+4)
  have g3 : t3.getReg .x7=b+b := by
    simp only [t3,t3b,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x31≠Reg.x7 by decide)]
    exact g3a
  have g3c : t3.getReg .x31=c <<< (4 : Nat) := by
    simp only [t3,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x31≠Reg.x0 by decide)]
  have e4 : execInstrBr t3 (lowerOp 4)=(t3.setReg .x7 (shiftOf left)).setPC (p1+4+4+4+4+4) := by
    change (t3.setReg .x7 (t3.getReg .x7+t3.getReg .x31)).setPC (t3.pc+4) = _
    rw [g3, g3c, shift_value left lb]
    rfl
  let t4 := (t3.setReg .x7 (shiftOf left)).setPC (p1+4+4+4+4+4)
  have g4d : t4.getReg .x23=BitVec.ofNat 64 base := by
    simp only [t4,t3,t3b,t3a,t2,t1,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x7≠Reg.x23 by decide),
      MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x31≠Reg.x23 by decide)]
    exact dest
  have g4m : t4.getMem (BitVec.ofNat 64 base+signExtend12 24)=x := by
    have : t4.mem=t.mem := by
      simp only [t4,t3,t3b,t3a,t2,t1,MachineState.setPC,MachineState.setReg]
    simp only [MachineState.getMem,this]
    exact top
  have g4s : t4.getReg .x7=shiftOf left := by
    simp only [t4,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x7≠Reg.x0 by decide)]
  have e5 : execInstrBr t4 (lowerOp 5)=(t4.setReg .x31 x).setPC (p1+4+4+4+4+4+4) := by
    change (t4.setReg .x31 (t4.getMem (t4.getReg .x23+signExtend12 24))).setPC (t4.pc+4) = _
    rw [g4d,g4m]
    rfl
  let t5 := (t4.setReg .x31 x).setPC (p1+4+4+4+4+4+4)
  have g5 : t5.getReg .x31=x := by
    simp only [t5,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x31≠Reg.x0 by decide)]
  have g5s : t5.getReg .x7=shiftOf left := by
    simp only [t5,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x31≠Reg.x7 by decide)]
    exact g4s
  have e6 : execInstrBr t5 (lowerOp 6)=(t5.setReg .x31 (x <<< ((shiftOf left).toNat % 64))).setPC (p1+4+4+4+4+4+4+4) := by
    change (t5.setReg .x31 (t5.getReg .x31 <<< ((t5.getReg .x7).toNat % 64))).setPC (t5.pc+4) = _
    rw [g5,g5s]
    rfl
  let t6 := (t5.setReg .x31 (x <<< ((shiftOf left).toNat % 64))).setPC (p1+4+4+4+4+4+4+4)
  have g6 : t6.getReg .x31=x <<< ((shiftOf left).toNat % 64) := by
    simp only [t6,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x31≠Reg.x0 by decide)]
  have g6s : t6.getReg .x7=shiftOf left := by
    simp only [t6,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x31≠Reg.x7 by decide)]
    exact g5s
  have e7 : execInstrBr t6 (lowerOp 7)=(t6.setReg .x31 (shiftMask left x)).setPC (p1+4+4+4+4+4+4+4+4) := by
    change (t6.setReg .x31 (t6.getReg .x31 >>> ((t6.getReg .x7).toNat % 64))).setPC (t6.pc+4) = _
    rw [g6,g6s]
    rfl
  let t7 := (t6.setReg .x31 (shiftMask left x)).setPC (p1+4+4+4+4+4+4+4+4)
  have g7 : t7.getReg .x31=shiftMask left x := by
    simp only [t7,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (show Reg.x31≠Reg.x0 by decide)]
  have g7d : t7.getReg .x23=BitVec.ofNat 64 base := by
    simp only [t7,t6,t5,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x31≠Reg.x23 by decide)]
    exact g4d
  have e8 : execInstrBr t7 (lowerOp 8)=
      (t7.setMem (BitVec.ofNat 64 base+signExtend12 24) (shiftMask left x)).setPC (p1+4+4+4+4+4+4+4+4+4) := by
    change (t7.setMem (t7.getReg .x23+signExtend12 24) (t7.getReg .x31)).setPC (t7.pc+4) = _
    rw [g7d,g7]
    rfl
  rw [e1,e2,e3,e3b,e3c,e4,e5,e6,e7,e8]
  change ((t7.setMem _ _).setPC (p1+4+4+4+4+4+4+4+4+4)).setPC (p1+4+4+4+4+4+4+4+4+4+signExtend21 2096036) = _
  simp only [t7,t6,t5,t4,t3,t3b,t3a,t2,t1,set_reg_set_pc,set_pc_twice,set_mem_set_pc,set_reg_twice',set_mem_set_reg]
  rw [swap_31_7, set_reg_twice', set_reg_twice']

/-- The compression call followed by the lower stub: the stored digest is the
level's projection of the reply. -/
theorem lower_hash_step (s : MachineState) (source target left : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*ProjectSite.lower.start))
    (src : s.getReg .x10=BitVec.ofNat 64 source) (dst : s.getReg .x12=BitVec.ofNat 64 target)
    (mask : s.getReg .x23=s.getReg .x12) (cnt : s.getReg .x29=BitVec.ofNat 64 left) (lb : left ≤ 16)
    (selector : s.getReg .x5=0 ∧ s.getReg .x11=64 ∧ s.getReg .x13=0)
    (srcRoom : source+64≤MEMORY_BYTES) (dstRoom : target+32≤MEMORY_BYTES)
    (srcAlign : source%8=0) (dstAlign : target%8=0) (fuel : Nat) :
    execute packedImage (12+fuel) s false = do
      let answer ← World.query (.inr (.inl (readBuffer s (source+32) 32 ++ readBuffer s source 32)))
      let result ← execute packedImage fuel
        ((((capCompressionAnswer s (lowerPad left answer)).setReg .x7 (shiftOf left)).setReg .x31
          ((lowerPad left answer).extractLsb' 192 64)).setPC (s.pc+8)) false
      return result.charge 19 1 := by
  have lim : MEMORY_BYTES<2^64 := by decide
  have srcV : rangeValid (s.getReg .x10) 64=true := by
    simp only [src,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : source<2^64),decide_eq_true_eq];exact srcRoom
  have dstV : rangeValid (s.getReg .x12) 32=true := by
    simp only [dst,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : target<2^64),decide_eq_true_eq];exact dstRoom
  have asrc : (s.getReg .x10).toNat%8=0 := by simpa [src,Nat.mod_eq_of_lt (by omega : source<2^64)] using srcAlign
  have adst : (s.getReg .x12).toNat%8=0 := by simpa [dst,Nat.mod_eq_of_lt (by omega : target<2^64)] using dstAlign
  have hash := cap_compression_execute packedImage s (project_fetch .lower _ pc) selector srcV dstV asrc adst (fuel+11) false
  change execute packedImage (1+(fuel+11)) s false = (do
    let answer ← World.query (.inr (.inl (readBuffer s (s.getReg .x10).toNat 64)))
    let result ← execute packedImage (fuel+11) (capCompressionAnswer s answer) false
    return result.charge 8 1) at hash
  rw [src,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : source<2^64),read_compression_halves s source srcAlign] at hash
  rw [show 12+fuel=1+(fuel+11) by omega,hash]
  congr 1
  funext answer
  change BitVec 256 at answer
  let raw := capCompressionAnswer s answer
  let j1 := execInstrBr raw (.JAL .x0 ProjectSite.lower.enter)
  let q0 := execInstrBr j1 (lowerOp 0)
  let q1 := execInstrBr q0 (lowerOp 1)
  let q2 := execInstrBr q1 (lowerOp 2)
  let q3 := execInstrBr q2 (lowerOp 3)
  let q4 := execInstrBr q3 (lowerOp 4)
  let q5 := execInstrBr q4 (lowerOp 5)
  let q6 := execInstrBr q5 (lowerOp 6)
  let q7 := execInstrBr q6 (lowerOp 7)
  let q8 := execInstrBr q7 (lowerOp 8)
  let q9 := execInstrBr q8 (lowerOp 9)
  have rawPC : raw.pc=BitVec.ofNat 64 (4096+4*(ProjectSite.lower.start+1)) := by
    have moved : raw.pc=s.pc+4 := by unfold raw capCompressionAnswer writeBits;rfl
    rw [moved,pc]
    rfl
  have j1PC : j1.pc=BitVec.ofNat 64 (4096+4*(506+0)) := by
    change raw.pc+signExtend21 ProjectSite.lower.enter=_
    rw [rawPC]; rfl
  have q0PC : q0.pc=BitVec.ofNat 64 (4096+4*(506+1)) := by
    change j1.pc+4=_
    rw [j1PC]; rfl
  have q1PC : q1.pc=BitVec.ofNat 64 (4096+4*(506+2)) := by
    change q0.pc+4=_
    rw [q0PC]; rfl
  have q2PC : q2.pc=BitVec.ofNat 64 (4096+4*(506+3)) := by
    change q1.pc+4=_
    rw [q1PC]; rfl
  have q3PC : q3.pc=BitVec.ofNat 64 (4096+4*(506+4)) := by
    change q2.pc+4=_
    rw [q2PC]; rfl
  have q4PC : q4.pc=BitVec.ofNat 64 (4096+4*(506+5)) := by
    change q3.pc+4=_
    rw [q3PC]; rfl
  have q5PC : q5.pc=BitVec.ofNat 64 (4096+4*(506+6)) := by
    change q4.pc+4=_
    rw [q4PC]; rfl
  have q6PC : q6.pc=BitVec.ofNat 64 (4096+4*(506+7)) := by
    change q5.pc+4=_
    rw [q5PC]; rfl
  have q7PC : q7.pc=BitVec.ofNat 64 (4096+4*(506+8)) := by
    change q6.pc+4=_
    rw [q6PC]; rfl
  have q8PC : q8.pc=BitVec.ofNat 64 (4096+4*(506+9)) := by
    change q7.pc+4=_
    rw [q7PC]; rfl
  have rawDest : raw.getReg .x23=BitVec.ofNat 64 target := by
    unfold raw; rw [cap_compression_register,mask,dst]
  have rawCnt : raw.getReg .x29=BitVec.ofNat 64 left := by
    unfold raw; rw [cap_compression_register,cnt]
  have addr : BitVec.ofNat 64 target+signExtend12 24=BitVec.ofNat 64 (target+24) := by
    change BitVec.ofNat 64 target+BitVec.ofNat 64 24=_
    rw [←BitVec.ofNat_add]
  have valid : accessValid (BitVec.ofNat 64 (target+24)) 8=true := by
    simp only [accessValid,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : target+24<2^64),
      Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega,by omega⟩
  have rawMem : raw = writeBits s (BitVec.ofNat 64 target) answer := by
    unfold raw capCompressionAnswer; rw [dst]
  have top : raw.getMem (BitVec.ofNat 64 (target+24)) = answer.extractLsb' 192 64 := by
    rw [rawMem]; exact reply_top_word s target answer dstAlign
  have q4Dest : q4.getReg .x23=BitVec.ofNat 64 target := by
    simp only [q4,q3,q2,q1,q0,j1,execInstrBr,lowerOp,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x7≠Reg.x23 by decide),
      MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x31≠Reg.x23 by decide)]
    exact rawDest
  have q7Dest : q7.getReg .x23=BitVec.ofNat 64 target := by
    simp only [q7,q6,q5,execInstrBr,lowerOp,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (show Reg.x31≠Reg.x23 by decide)]
    exact q4Dest
  have a3 : q4.getReg .x23+signExtend12 24=BitVec.ofNat 64 (target+24) := by rw [q4Dest,addr]
  have a6 : q7.getReg .x23+signExtend12 24=BitVec.ofNat 64 (target+24) := by rw [q7Dest,addr]
  have ldStep : ordinaryStep q4 (.base (lowerOp 5))=some q5 := by
    simp only [lowerOp,ordinaryStep,memoryArgumentsValid,memAccess,a3,valid,↓reduceIte]; rfl
  have sdStep : ordinaryStep q7 (.base (lowerOp 8))=some q8 := by
    simp only [lowerOp,ordinaryStep,memoryArgumentsValid,memAccess,a6,valid,↓reduceIte]; rfl
  have shiftTop : shiftMask left (answer.extractLsb' 192 64) = (lowerPad left answer).extractLsb' 192 64 := by
    unfold shiftMask shiftOf lowerPad
    by_cases h : left < 9
    · simp only [h, if_true]; exact top_word_shift answer
    · by_cases h' : left < 16
      · simp only [h, h', if_true, if_false]; exact top_word_shift16 answer
      · simp only [h, h', if_false]; simp
  have final : q9=((((capCompressionAnswer s (lowerPad left answer)).setReg .x7 (shiftOf left)).setReg .x31
      ((lowerPad left answer).extractLsb' 192 64)).setPC (s.pc+8)) := by
    have chain := lower_chain raw target left (answer.extractLsb' 192 64) rawDest rawCnt lb (by rw [addr]; exact top)
    rw [shiftTop] at chain
    change execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr (execInstrBr
      (execInstrBr (execInstrBr (execInstrBr raw (.JAL .x0 ProjectSite.lower.enter)) (lowerOp 0)) (lowerOp 1)) (lowerOp 2)) (lowerOp 3))
      (lowerOp 4)) (lowerOp 5)) (lowerOp 6)) (lowerOp 7)) (lowerOp 8)) (lowerOp 9) = _
    rw [chain,addr]
    have endPC : raw.pc+signExtend21 ProjectSite.lower.enter+4+4+4+4+4+4+4+4+4+signExtend21 2096036=s.pc+8 := by
      rw [rawPC,pc]; rfl
    rw [endPC]
    have whole : ((writeBits s (BitVec.ofNat 64 target) answer).setMem
        (BitVec.ofNat 64 (target+24)) ((lowerPad left answer).extractLsb' 192 64)).mem =
        (writeBits s (BitVec.ofNat 64 target) (lowerPad left answer)).mem := by
      unfold lowerPad
      by_cases h : left < 9
      · simp only [h, if_true]; exact masked_reply_memory s target answer dstAlign (by omega)
      · by_cases h' : left < 16
        · simp only [h, h', if_true, if_false]; exact masked_reply_memory240 s target answer dstAlign (by omega)
        · simp only [h, h', if_false]; exact masked_reply_memory256 s target answer dstAlign (by omega)
    have rawFrame := write_frame s (BitVec.ofNat 64 target) answer
    have padFrame := write_frame s (BitVec.ofNat 64 target) (lowerPad left answer)
    have target' : capCompressionAnswer s (lowerPad left answer) =
        writeBits s (BitVec.ofNat 64 target) (lowerPad left answer) := by
      unfold capCompressionAnswer; rw [dst]
    congr 3
    rw [rawMem,target']
    rw [rawFrame] at whole ⊢
    conv => rhs; rw [padFrame]
    rw [padFrame] at whole
    simp only [MachineState.setMem] at whole ⊢
    rw [whole]
  have fetchAt (k : Nat) (hk : k < 10) (t : MachineState) (h : t.pc=BitVec.ofNat 64 (4096+4*(506+k))) :=
    lower_fetch_stub k hk t h
  rw [CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (project_fetch_jump .lower raw rawPC)
      (show ordinaryStep raw _=some j1 from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetchAt 0 (by decide) j1 j1PC)
      (show ordinaryStep j1 _=some q0 from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetchAt 1 (by decide) q0 q0PC)
      (show ordinaryStep q0 _=some q1 from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetchAt 2 (by decide) q1 q1PC)
      (show ordinaryStep q1 _=some q2 from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetchAt 3 (by decide) q2 q2PC)
      (show ordinaryStep q2 _=some q3 from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetchAt 4 (by decide) q3 q3PC)
      (show ordinaryStep q3 _=some q4 from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetchAt 5 (by decide) q4 q4PC)
      ldStep,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetchAt 6 (by decide) q5 q5PC)
      (show ordinaryStep q5 _=some q6 from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetchAt 7 (by decide) q6 q6PC)
      (show ordinaryStep q6 _=some q7 from rfl),
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetchAt 8 (by decide) q7 q7PC)
      sdStep,
    CommitGolfCandidate.execute_ordinary_step _ _ _ _ _ _ (fetchAt 9 (by decide) q8 q8PC)
      (show ordinaryStep q8 _=some q9 from rfl),
    final]
  have cyc : ∀ k, instructionCycles (.base (lowerOp k))=1 := by
    intro k; rcases k with _|_|_|_|_|_|_|_|_|k <;> rfl
  have cycJ : instructionCycles (.base (.JAL .x0 ProjectSite.lower.enter))=1 := rfl
  simp only [bind_assoc,pure_bind,Execution.charge,cyc,cycJ,Nat.zero_add]
  congr 1
  funext x
  congr 2
  omega

end TwoPermutationPrototype.Packed.Checker
