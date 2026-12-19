import CommitGolfCandidate.C19B.OpenUndo
import CommitGolfCandidate.C19B.OpenPath

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! One complete record. The exact per-record cost includes five extra
instructions per carry and the full latency of every public call. The buddy's
pointer (`x27`) is computed while the selected pair is read. -/
theorem first_bytes : Piece Start WithIndex 4396 4433 40 56 78 1 := by
  intro s a b u pc g cur hu aw bw
  rw [show 78+5*((u+56)/64) = 11+(67+5*((u+56)/64)) by omega]
  refine (findPair_run pc g cur).bind (a := 67+5*((u+56)/64)) (b := 1) ?_
  rintro t ⟨pt,rt,ct,y,n,gt,lt,sel,extra,big⟩
  rw [show 67+5*((u+56)/64) = 6+(61+5*((u+56)/64)) by omega]
  refine (read_words pt ct gt lt sel extra big).bind (a := 61+5*((u+56)/64)) (b := 1) ?_
  rintro v ⟨pv,rv,cv,gv,bit,ptr,bud⟩
  rw [show 61+5*((u+56)/64) = 38+(23+5*((u+56)/64)) by omega]
  refine (recover pv cv gv lt bit ptr).bind (a := 23+5*((u+56)/64)) (b := 0) ?_
  rintro z ⟨pz,rz,cz,gz,kz⟩
  rw [show 23+5*((u+56)/64) = (14+5*((u+56)/64))+9 by omega]
  refine (saltWords_run (y := 0) pz cz hu rfl (by decide) (by decide) aw.front bw.front).bind (a := 9) (b := 0) ?_
  rintro j ⟨pj,sj,cj,kj⟩
  have lim := gz.lim; have al := gz.al
  apply (pairWords_run pj cj (kj.trans (kz.trans bud)) (by omega) (by omega)
    (aw.next 8 32 le_rfl (by decide)).front).imp
  rintro w ⟨pw,sw,cw⟩
  have keep := sj.trans sw
  rw [show a+8+32=a+40 by omega] at cw
  exact ⟨pw,gz.idx.stable keep,rt.trans (rv.trans (rz.trans keep.rest)),cw⟩

theorem whole_record : Piece Start TallK 4396 3480 384 626 909 59 :=
  first_bytes.join (first_level.join path (by decide)) (by decide)

theorem record_body : RecordBody := by
  intro s a b u i pc cur tag trap pairs src idx small hu aw bw
  have pre : Start s := ⟨tag,trap,pairs,⟨i,src,idx⟩,small⟩
  have space : Space b (8*((u+626)/64)) :=
    ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  apply (whole_record pc pre cur hu aw space).imp
  rintro t ⟨pt,_,rt,ct⟩
  exact ⟨pt,rt,ct⟩

end C19B.Op
