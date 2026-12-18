import CommitGolfCandidate.C19B.OpenUndo
import CommitGolfCandidate.C19B.OpenPath

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! One complete record. The exact per-record cost includes five extra
instructions per carry and the full latency of every public call. -/
def buddy : List Instr := [
  .ANDI .x1 .x19 1, .XORI .x1 .x1 1, .SLLI .x1 .x1 5,
  .ADD .x27 .x26 .x1]
theorem buddy_code : covers 4423 buddy = true := by decide +kernel

theorem buddy_run {s : MachineState} {a b u y : Nat} (pc : At 4423 s)
    (cur : Cursor a b u s) (g : Pair y s) :
    Seg s 4 0 (fun v => At 4427 v ∧ Stable s v ∧ Cursor a b u v ∧
      ∃ z, v.getReg .x27 = bv z ∧ z+200 ≤ 68719476736 ∧ z%8=0) := by
  have ok : linearOK s buddy := by
    simp only [buddy,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet];simp
  let x := (s.getReg .x19 &&& signExtend12 1) ^^^ signExtend12 1
  have bound : x.toNat < 2 := by
    unfold x;rw [BitVec.toNat_xor,BitVec.toNat_and]
    exact Nat.xor_lt_two_pow (n := 1) (Nat.and_le_right.trans_lt (by decide)) (by decide)
  have ep : s.getReg .x26 + (x <<< (5 : Nat)) = bv (y+32*x.toNat) := by
    rw [g.base,shift5];exact BitVec.ofNat_add_ofNat _ _
  apply (straight pc buddy_code ok).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨cur.fast,cur.slow,cur.used⟩,y+32*x.toNat,
    ep,by have := g.lim;omega,by have := g.al;omega⟩

theorem first_bytes : Piece Start WithIndex 4396 4436 48 0 75 1 := by
  intro s a b u pc g cur hu aw _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  refine (findPair_run pc g cur).bind (a := 64) (b := 1) ?_
  rintro t ⟨pt,rt,ct,y,n,gt,lt,sel,extra⟩
  refine (read_words pt ct gt lt sel extra).bind (a := 59) (b := 1) ?_
  rintro v ⟨pv,rv,cv,gv,bit,ptr⟩
  refine (recover pv cv gv lt bit ptr).bind (a := 18) (b := 0) ?_
  rintro z ⟨pz,rz,cz,gz⟩
  refine (saltWords_run (y := 0) pz cz rfl (by decide) (by decide) aw.front).bind (a := 13) (b := 0) ?_
  rintro j ⟨pj,sj,cj⟩
  refine (buddy_run pj cj (gz.move sj)).bind (a := 9) (b := 0) ?_
  rintro m ⟨pm,sm,cm,r,src,lim,al⟩
  apply (pairWords_run pm cm src lim al (aw.next 16 32 le_rfl (by decide)).front).imp
  rintro w ⟨pw,sw,cw⟩
  have keep := sj.trans (sm.trans sw)
  rw [show a+16+32=a+48 by omega] at cw
  exact ⟨pw,gz.idx.stable keep,rt.trans (rv.trans (rz.trans keep.rest)),cw⟩

theorem whole_record : Piece Start Tall 4396 4859 416 610 1023 63 :=
  first_bytes.join (first_level.join path (by decide)) (by decide)

theorem record_body : RecordBody := by
  intro s a b u i pc cur tag trap pairs src idx small hu aw bw
  have pre : Start s := ⟨tag,trap,pairs,⟨i,src,idx⟩,small⟩
  have space : Space b (8*((u+610)/64)) :=
    ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  apply (whole_record pc pre cur hu aw space).imp
  rintro t ⟨pt,_,rt,ct⟩
  exact ⟨pt,rt,ct⟩

end C19B.Op
