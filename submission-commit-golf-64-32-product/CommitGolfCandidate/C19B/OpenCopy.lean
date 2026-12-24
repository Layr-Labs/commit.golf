import CommitGolfCandidate.C19B.OpenPiece

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Fixed-width 128-bit parity-selected salt copy and two full sibling copies, with a memory
frame for each store. All widths and offsets are checked against the Win #2 opening image. -/
theorem apart {p r : Word} {i : BitVec 12} {a d : Nat}
    (h : r = bv a) (imm : signExtend12 i = bv d)
    (aw : Space a 392) (sm : d ≤ 392) (u : p.toNat < 34359738368) :
    p ≠ r + signExtend12 i := by
  intro eq;rw [h,imm] at eq;unfold bv at eq;rw [BitVec.ofNat_add_ofNat] at eq
  rw [eq,BitVec.toNat_ofNat,two_pow_64] at u
  obtain ⟨lo,hi,_⟩ := aw;omega

def saltHead : List Instr := [.ANDI .x1 .x19 1]
def saltEven : List Instr := [.ADDI .x1 .x0 312]
def saltOdd : List Instr := [.ADDI .x1 .x0 128]
def saltCopy : List Instr :=
  [.LD .x2 .x1 0, .SD .x15 .x2 0, .LD .x2 .x1 8, .SD .x15 .x2 8]
theorem saltHead_code : covers 2956 saltHead = true := by decide +kernel
theorem saltEven_code : covers 2958 saltEven = true := by decide +kernel
theorem saltOdd_code : covers 2960 saltOdd = true := by decide +kernel
theorem saltCopy_code : covers 2961 saltCopy = true := by decide +kernel

private theorem setPC_stable (s : MachineState) (z : Word) : Stable s (s.setPC z) :=
  ⟨Protect.refl _, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   by simp only [Hi,MachineState.getReg_setPC]⟩

private theorem saltCopy_run {s : MachineState} {a b u y : Nat} (pc : At 2961 s) (c : Cursor a b u s)
    (src : s.getReg .x1 = bv y) (lim : y+16 ≤ 68719476736) (al : y%8=0) (aw : Space a 392) :
    Seg s 5 0 (fun v => At 2969 v ∧ Stable s v ∧ Cursor a b u v ∧ v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 0) (x := 0) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 8) (x := 8) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s saltCopy := by
    simp (disch := decide) only [saltCopy,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,↓reduceIte]
    simp
  have frame : Protect s (seq s saltCopy) := by
    intro p _ hi
    have ne0 := apart (i := 0) (d := 0) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 8) (d := 8) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,saltCopy,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8]
  refine (straight pc saltCopy_code ok).bind (a := 1) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  let t := seq s saltCopy
  have st : Stable s t := ⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ct : Cursor a b u t := ⟨c.fast,c.slow,c.used⟩
  apply (ord (i := .JAL .x0 16) pt (by decide +kernel) (by simp)
    (t := execInstrBr t (.JAL .x0 16)) rfl rfl (by decide) rfl).imp
  rintro _ rfl
  exact ⟨pc_branch pt (signExtend21 16) rfl (by decide +kernel),
    st.trans (setPC_stable t _),
    ⟨MachineState.getReg_setPC.trans ct.fast, MachineState.getReg_setPC.trans ct.slow,
     MachineState.getReg_setPC.trans ct.used⟩,
    MachineState.getReg_setPC⟩

def saltCost (s : MachineState) : Nat := if (s.getReg .x19).toNat % 2 = 0 then 9 else 8

theorem saltWords_run {s : MachineState} {a b u : Nat} (pc : At 2956 s) (c : Cursor a b u s)
    (aw : Space a 392) :
    Seg s (saltCost s) 0 (fun v => At 2969 v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x27 = s.getReg .x27) := by
  have ok0 : linearOK s saltHead := by
    simp only [saltHead,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  by_cases he : (s.getReg .x19).toNat % 2 = 0
  · rw [show saltCost s = 1+(1+(1+(1+5))) by simp [saltCost,he]]
    refine (straight pc saltHead_code ok0).bind (a := 8) (b := 0) ?_
    rintro _ ⟨pt,rfl⟩
    let t := seq s saltHead
    have hx1 : t.getReg .x1 = 0#64 := by
      change s.getReg .x19 &&& signExtend12 1 = 0#64
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and,show (signExtend12 1).toNat = 1 by decide,Nat.and_one_is_mod,he]; rfl
    have st0 : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have br : Seg t 1 0 (fun v => v = t.setPC (t.pc + 4)) :=
      ord (i := .BNE .x1 .x0 12) pt (by decide +kernel) (by simp)
        (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hx1,show t.getReg .x0 = 0#64 from rfl]) rfl (by decide) rfl
    refine br.bind (a := 7) (b := 0) ?_
    rintro _ rfl
    let n := t.setPC (t.pc + 4)
    have pn : At 2958 n := pc_next pt (by decide)
    have okE : linearOK n saltEven := by
      simp only [saltEven,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet]; simp
    refine (straight pn saltEven_code okE).bind (a := 6) (b := 0) ?_
    rintro _ ⟨pe,rfl⟩
    let v := seq n saltEven
    have hv1 : v.getReg .x1 = bv 312 := by
      change n.getReg .x0 + signExtend12 312 = bv 312
      rw [show n.getReg .x0 = 0#64 from rfl]; decide
    have st1 : Stable s v := (st0.trans (setPC_stable t (t.pc + 4))).trans
      ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    refine (ord (i := .JAL .x0 8) pe (by decide +kernel) (by simp)
      (t := execInstrBr v (.JAL .x0 8)) rfl rfl (by decide) rfl).bind (a := 5) (b := 0) ?_
    rintro _ rfl
    let w := execInstrBr v (.JAL .x0 8)
    have pw : At 2961 w := pc_branch pe (signExtend21 8) rfl (by decide +kernel)
    have sw : Stable s w := st1.trans ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have cw : Cursor a b u w := ⟨MachineState.getReg_setPC.trans c.fast,
      MachineState.getReg_setPC.trans c.slow, MachineState.getReg_setPC.trans c.used⟩
    apply (saltCopy_run pw cw (MachineState.getReg_setPC.trans hv1) (by decide) (by decide) aw).imp
    rintro q ⟨pq,sq,cq,kq⟩
    exact ⟨pq,sw.trans sq,cq,kq.trans (MachineState.getReg_setPC)⟩
  · rw [show saltCost s = 1+(1+(1+5)) by simp [saltCost,he]]
    refine (straight pc saltHead_code ok0).bind (a := 7) (b := 0) ?_
    rintro _ ⟨pt,rfl⟩
    let t := seq s saltHead
    have hx1 : t.getReg .x1 ≠ 0#64 := by
      change s.getReg .x19 &&& signExtend12 1 ≠ 0#64
      intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_and,show (signExtend12 1).toNat = 1 by decide,Nat.and_one_is_mod] at this
      change _ = 0 at this; omega
    have st0 : Stable s t := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have br : Seg t 1 0 (fun v => v = t.setPC (t.pc + signExtend13 12)) :=
      ord (i := .BNE .x1 .x0 12) pt (by decide +kernel) (by simp)
        (by
          simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
            show t.getReg .x0 = 0#64 from rfl,bne_iff_ne,ne_eq,hx1,not_false_eq_true,↓reduceIte]) rfl (by decide) rfl
    refine br.bind (a := 6) (b := 0) ?_
    rintro _ rfl
    let n := t.setPC (t.pc + signExtend13 12)
    have pn : At 2960 n := pc_branch pt (signExtend13 12) rfl (by decide +kernel)
    have okO : linearOK n saltOdd := by
      simp only [saltOdd,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet]; simp
    refine (straight pn saltOdd_code okO).bind (a := 5) (b := 0) ?_
    rintro _ ⟨po,rfl⟩
    let v := seq n saltOdd
    have hv1 : v.getReg .x1 = bv 128 := by
      change n.getReg .x0 + signExtend12 128 = bv 128
      rw [show n.getReg .x0 = 0#64 from rfl]; decide
    have st1 : Stable s v := (st0.trans (setPC_stable t (t.pc + signExtend13 12))).trans
      ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have cv : Cursor a b u v := ⟨c.fast,c.slow,c.used⟩
    apply (saltCopy_run po cv hv1 (by decide) (by decide) aw).imp
    rintro q ⟨pq,sq,cq,kq⟩
    exact ⟨pq,st1.trans sq,cq,kq⟩

def pairWords : List Instr := [
  .LD .x1 .x27 208, .SD .x15 .x1 16, .LD .x1 .x27 216,
  .SD .x15 .x1 24, .LD .x1 .x27 224, .SD .x15 .x1 32,
  .LD .x1 .x27 232, .SD .x15 .x1 40]
theorem pairWords_code : covers 2969 pairWords = true := by decide +kernel

theorem pairWords_run {s : MachineState} {a b u y : Nat} (pc : At 2969 s) (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+240 ≤ 68719476736) (al : y%8=0) (aw : Space a 392) :
    Seg s 8 0 (fun v => At 2977 v ∧ Stable s v ∧ Cursor a b u v) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 208) (x := 208) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 216) (x := 216) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 224) (x := 224) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 32) (x := 32) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 232) (x := 232) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 40) (x := 40) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s pairWords := by
    simp (disch := decide) only [pairWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have frame : Protect s (seq s pairWords) := by
    intro p _ hi
    have ne0 := apart (i := 16) (d := 16) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 24) (d := 24) c.fast rfl aw (by decide) hi
    have ne16 := apart (i := 32) (d := 32) c.fast rfl aw (by decide) hi
    have ne24 := apart (i := 40) (d := 40) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8,memFar _ _ ne16,memFar _ _ ne24]
  apply (straight pc pairWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,c.slow,c.used⟩

def nodeWords : List Instr := [
  .LD .x1 .x27 0, .SD .x15 .x1 48, .LD .x1 .x27 8,
  .SD .x15 .x1 56, .LD .x1 .x27 16, .SD .x15 .x1 64,
  .LD .x1 .x27 24, .SD .x15 .x1 72]
theorem nodeWords_code : covers 3083 nodeWords = true := by decide +kernel

theorem nodeWords_run {s : MachineState} {a b u y p : Nat} (pc : At p s) (cov : covers p nodeWords = true)
    (c : Cursor a b u s)
    (src : s.getReg .x27 = bv y) (lim : y+32 ≤ 68719476736) (al : y%8=0) (aw : Space a 392) :
    Seg s 8 0 (fun v => At (p+8) v ∧ Stable s v ∧ Cursor a b u v ∧
      v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 0) (x := 0) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 48) (x := 48) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 8) (x := 8) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 56) (x := 56) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd16 := offset8 (i := 16) (x := 16) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 64) (x := 64) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd24 := offset8 (i := 24) (x := 24) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 72) (x := 72) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s nodeWords := by
    simp (disch := decide) only [nodeWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have frame : Protect s (seq s nodeWords) := by
    intro p _ hi
    have ne0 := apart (i := 48) (d := 48) c.fast rfl aw (by decide) hi
    have ne8 := apart (i := 56) (d := 56) c.fast rfl aw (by decide) hi
    have ne16 := apart (i := 64) (d := 64) c.fast rfl aw (by decide) hi
    have ne24 := apart (i := 72) (d := 72) c.fast rfl aw (by decide) hi
    simp (disch := decide) only [seq,nodeWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8,memFar _ _ ne16,memFar _ _ ne24]
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨c.fast,c.slow,c.used⟩,rfl⟩

end C19B.Op
