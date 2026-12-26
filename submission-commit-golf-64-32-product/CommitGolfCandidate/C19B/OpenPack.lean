import CommitGolfCandidate.C19B.OpenRoot

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

/-! Four trimmed sibling roots contribute exactly three words to the packed stream.
Save their 48-bit parts in registers while compacting full words in place. -/
def collect (r : Reg) : List Instr :=
  [.LD r .x12 16, .LD .x3 .x12 24, .SD .x12 .x3 16]

def Collector (r : Reg) := r = .x1 ∨ r = .x2 ∨ r = .x6 ∨ r = .x27

theorem collect_ok {s : MachineState} {y : Nat} {r : Reg} (hr : Collector r)
    (dst : s.getReg .x12 = bv y) (yw : Window y) : linearOK s (collect r) := by
  obtain ⟨_,hi,al⟩ := yw
  have r16 := offset8 (i := 16) (x := 16) dst rfl (by omega) al (by decide)
  have r24 := offset8 (i := 24) (x := 24) dst rfl (by omega) al (by decide)
  rcases hr with rfl|rfl|rfl|rfl <;>
    simp (disch := decide) only [collect,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,r16,r24,↓reduceIte] <;> simp

theorem collect_stable {s : MachineState} {a b u y : Nat} {r : Reg} (hr : Collector r)
    (dst : s.getReg .x12 = bv y) (yw : Window y) (cur : Cursor a b u s) :
    Stable s (seq s (collect r)) ∧ Cursor a b u (seq s (collect r)) := by
  have p := topA_frame 48 dst yw
  rcases hr with rfl|rfl|rfl|rfl <;>
    exact ⟨⟨p,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      cur.fast,cur.slow,cur.used⟩

theorem collectPiece {p d : Nat} {r : Reg} (hr : Collector r)
    (c1 : covers p (slotA d) = true) (op : atWord (p+1) = some .ECALL)
    (tr : atWord (p+2) = some (.SH .x12 .x0 22)) (c2 : covers (p+3) (collect r) = true)
    (dd : d+24 ≤ 392) (dal : d%8=0) :
    Piece (fun s => Low s ∧ ∃ x, RootIn x s) Low p (p+6) 0 13 1 := by
  intro s a b u pc pre cur hu aw _
  obtain ⟨low,x,inp⟩ := pre
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero]
  have ok1 : linearOK s (slotA d) := by
    simp only [slotA,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  refine (straight pc c1 ok1).bind (a := 12) (b := 1) ?_
  rintro _ ⟨pt,rfl⟩
  have y12 : (seq s (slotA d)).getReg .x12 = bv (a+d) := slot_value cur.fast (by omega)
  have win := aw.field dd dal
  obtain ⟨wlo,whi,wal⟩ := win
  refine (compressP (y := a+d) pt op inp.tag inp.src inp.bytes y12 inp.kind inp.xa wal
    (by have := inp.xb; omega) wlo (by omega)).bind (a := 4) (b := 0) ?_
  rintro t' ⟨pt',g1⟩
  have y12' : t'.getReg .x12 = bv (a+d) := (g1.reg _).trans y12
  refine (trimP pt' tr y12' wal wlo (by omega)).bind (a := 3) (b := 0) ?_
  rintro t'' ⟨pt'',g2⟩
  have g := g1.trans g2
  have y12'' : t''.getReg .x12 = bv (a+d) := (g.reg _).trans y12
  have c' : Cursor a b u t'' := ⟨(g.reg _).trans cur.fast,(g.reg _).trans cur.slow,(g.reg _).trans cur.used⟩
  apply (straight pt'' c2 (collect_ok hr y12'' ⟨wlo,whi,wal⟩)).imp
  rintro _ ⟨pw,rfl⟩
  obtain ⟨st,cc⟩ := collect_stable hr y12'' ⟨wlo,whi,wal⟩ c'
  have k1 : Keep s (seq s (slotA d)) :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  have k := k1.trans (g.keepR.trans st.keepR)
  exact ⟨pw,low.keep k,k.save.rest,cc⟩

def assemble : List Instr := [
  .SLLI .x3 .x2 48, .OR .x1 .x1 .x3, .SRLI .x2 .x2 16, .SLLI .x3 .x6 32,
  .OR .x2 .x2 .x3, .SRLI .x6 .x6 32, .SLLI .x3 .x27 16, .OR .x6 .x6 .x3]

def flush3 : List Instr := [
  .SD .x22 .x1 0, .SD .x22 .x2 8, .SD .x22 .x6 16, .ADDI .x24 .x0 0] ++
  List.replicate 8 (.ADDI .x0 .x0 0)

def joinWord (r : Reg) (off : BitVec 12) : List Instr := [
  .SLL .x27 r .x23, .OR .x24 .x24 .x27, .SD .x22 .x24 off, .SRL .x24 r .x3]
def merge3 : List Instr := [.SUB .x3 .x11 .x23] ++ joinWord .x1 0 ++ joinWord .x2 8 ++ joinWord .x6 16
def advance3 : List Instr := [.ADDI .x22 .x22 24]

theorem assemble_code : covers 3210 assemble = true := by decide +kernel
theorem flush3_code : covers 3219 flush3 = true := by decide +kernel
theorem merge3_code : covers 3232 merge3 = true := by decide +kernel
theorem advance3_code : covers 3245 advance3 = true := by decide +kernel

theorem assemble_ok (s : MachineState) : linearOK s assemble := by
  simp only [assemble,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

theorem advance3_ok (s : MachineState) : linearOK s advance3 := by
  simp only [advance3,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcSet]; simp

theorem out3_ok {s : MachineState} {b : Nat} (slow : s.getReg .x22 = bv b) (bw : Window b) :
    linearOK s flush3 ∧ linearOK s merge3 := by
  obtain ⟨_,hi,al⟩ := bw
  have r0 := offset8 (i := 0) (x := 0) slow rfl (by omega) al (by decide)
  have r8 := offset8 (i := 8) (x := 8) slow rfl (by omega) al (by decide)
  have r16 := offset8 (i := 16) (x := 16) slow rfl (by omega) al (by decide)
  simp (disch := decide) only [merge3,joinWord,flush3,List.replicate_succ,List.replicate_zero,
    List.cons_append,List.nil_append,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,r0,r8,r16,↓reduceIte]
  simp

theorem out3_saved {s : MachineState} {b : Nat} (slow : s.getReg .x22 = bv b) (bw : Window b)
    (code : List Instr) (h : code = flush3 ∨ code = merge3) : Stable s (seq s code) := by
  have mem : Protect s (seq s code) := by
    intro p l u
    have ne (x : Nat) (hx : x ≤ 16) : p ≠ s.getReg .x22 + signExtend12 (BitVec.ofNat 12 x) := by
      have lo := bw.1; have hi := bw.2.1
      intro e; rw [e,slow,smallOff (by omega),bv,BitVec.ofNat_add_ofNat,BitVec.toNat_ofNat,two_pow_64] at u; omega
    have n0 := ne 0 (by decide); have n8 := ne 8 (by decide); have n16 := ne 16 (by decide)
    change p ≠ s.getReg .x22 + signExtend12 0 at n0
    change p ≠ s.getReg .x22 + signExtend12 8 at n8
    change p ≠ s.getReg .x22 + signExtend12 16 at n16
    rcases h with rfl|rfl <;> simp (disch := decide) only [seq,merge3,joinWord,flush3,List.replicate_succ,
      List.replicate_zero,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,execInstrBr,
      memPC,memReg,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem] <;>
      simp only [MachineState.setMem,MachineState.setReg,MachineState.setPC,beq_iff_eq,ite_eq_right n0,ite_eq_right n8,ite_eq_right n16]
  rcases h with rfl|rfl <;> exact ⟨mem,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def Output3 (s t : MachineState) (a b u : Nat) :=
  At 3245 t ∧ Stable s t ∧ Cursor a b u t

theorem out3_run {s : MachineState} {a b u : Nat} (pc : At 3218 s) (cur : Cursor a b u s)
    (bw : Window b) : Seg s 14 0 (fun t => Output3 s t a b u) := by
  by_cases eq : s.getReg .x23 = s.getReg .x0
  · let n := s.setPC (s.pc+4)
    have br : Seg s 1 0 (fun v => v=n) := ord (i := .BNE .x23 .x0 56) pc rfl (by simp) (t := n)
      (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq,n]) rfl (by decide) rfl
    refine br.bind (a := 13) (b := 0) ?_
    rintro _ rfl
    have pn : At 3219 n := pc_next pc (by decide)
    refine (straight pn flush3_code (out3_ok (s := n) cur.slow bw).1).bind (a := 1) (b := 0) ?_
    rintro _ ⟨pt,rfl⟩
    apply (jump0 (p := 3231) (off := 56) (q := 3245) pt rfl (by decide)).imp
    rintro _ ⟨pv,rfl⟩
    have st := out3_saved (s := n) cur.slow bw flush3 (Or.inl rfl)
    exact ⟨pv,⟨st.frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,cur.fast,cur.slow,cur.used⟩
  · let n := s.setPC (s.pc+signExtend13 56)
    have nb : (s.getReg .x23 != s.getReg .x0) = true := by simpa using eq
    have br : Seg s 1 0 (fun v => v=n) := ord (i := .BNE .x23 .x0 56) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,↓reduceIte,n]) rfl (by decide) rfl
    refine br.bind (a := 13) (b := 0) ?_
    rintro _ rfl
    have pn : At 3232 n := pc_branch pc (signExtend13 56) rfl (by decide)
    apply (straight pn merge3_code (out3_ok (s := n) cur.slow bw).2).imp
    rintro _ ⟨pt,rfl⟩
    have st := out3_saved (s := n) cur.slow bw merge3 (Or.inr rfl)
    exact ⟨pt,⟨st.frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,cur.fast,cur.slow,cur.used⟩

theorem send3 : Piece Low Low 3210 3246 192 8 0 := by
  intro s a b u pc low cur hu _ bw
  rw [show (u+192)/64=3 by omega,show (u+192)%64=u by omega]
  refine (straight pc assemble_code (assemble_ok s)).bind (a := 15) (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  have c : Cursor a b u (seq s assemble) := ⟨cur.fast,cur.slow,cur.used⟩
  refine (out3_run pt c bw.front).bind (a := 1) (b := 0) ?_
  rintro t ⟨pv,st,ct⟩
  apply (straight pv advance3_code (advance3_ok t)).imp
  rintro _ ⟨pw,rfl⟩
  have k : Keep s (seq t advance3) := ⟨⟨⟨st.frame,st.x5,st.x9,st.x16,st.x18,st.x20,st.x21,st.x25,st.x28,
    st.x14,st.x17,st.hi⟩,st.x11,st.x13,st.x19,st.x26⟩,st.x5⟩
  refine ⟨pw,low.keep k,k.save.rest,ct.fast,?_,ct.used⟩
  exact (congrArg (· + signExtend12 24) ct.slow).trans (BitVec.ofNat_add_ofNat b 24)

theorem fourPack : Piece (fun s => Low s ∧ ∃ x, RootIn x s) Low 3183 3246 192 63 4 := by
  have a := @collectPiece (p := 3183) (d := 80) (r := .x1) (Or.inl rfl)
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide)
  have b := @collectPiece (p := 3190) (d := 104) (r := .x2) (Or.inr (Or.inl rfl))
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide)
  have c := @collectPiece (p := 3197) (d := 128) (r := .x6) (Or.inr (Or.inr (Or.inl rfl)))
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide)
  have d := @collectPiece (p := 3204) (d := 152) (r := .x27) (Or.inr (Or.inr (Or.inr rfl)))
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide)
  have x := @setRootP (p := 3189) (c := 1024) (by decide +kernel) (by decide) (by decide) (by decide)
  have y := @setRootP (p := 3196) (c := 1216) (by decide +kernel) (by decide) (by decide) (by decide)
  have z := @setRootP (p := 3203) (c := 1664) (by decide +kernel) (by decide) (by decide) (by decide)
  intro s aa bb u
  exact a.join (x.join (b.join (y.join (c.join (z.join (d.join send3))))))

end C19B.Op
