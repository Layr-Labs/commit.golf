import CommitGolfCandidate.C19B.OpenUndo
import CommitGolfCandidate.C19B.OpenPath

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

theorem first_bytes : Piece Start WithIndex 4329 4365 48 0 68 1 := by
  intro s a b u pc g cur hu aw _
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]
  refine (findPair_run pc g cur).bind (a := 57) (b := 1) ?_
  rintro t ⟨pt,rt,ct,y,n,gt,lt,sel,extra,big⟩
  refine (read_words pt ct gt lt sel extra big).bind (a := 51) (b := 1) ?_
  rintro v ⟨pv,rv,cv,gv,bit,ptr,bud⟩
  refine (recover pv cv gv lt bit ptr).bind (a := 13) (b := 0) ?_
  rintro z ⟨pz,rz,cz,gz,kz⟩
  refine (saltWords_run (y := 0) pz cz rfl (by decide) (by decide) aw).bind (a := 9) (b := 0) ?_
  rintro j ⟨pj,sj,cj,kj⟩
  have lim := gz.lim; have al := gz.al
  apply (pairWords_run pj cj (kj.trans (kz.trans bud)) (by omega) (by omega) aw).imp
  rintro w ⟨pw,sw,cw⟩
  have keep := sj.trans sw
  exact ⟨pw,gz.idx.stable keep,rt.trans (rv.trans (rz.trans keep.rest)),cw⟩

theorem whole_record : Piece Start TallK 4329 4860 416 609 899 59 :=
  first_bytes.join (first_level.join path (by decide)) (by decide)

theorem record_body : RecordBody := by
  intro s a b u i pc cur tag trap pairs src idx small hu aw bw
  have pre : Start s := ⟨tag,trap,pairs,⟨i,src,idx⟩,small⟩
  have space : Space b (8*((u+609)/64)) :=
    ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  apply (whole_record pc pre cur hu aw space).imp
  rintro t ⟨pt,_,rt,ct⟩
  exact ⟨pt,rt,ct⟩

end C19B.Op
