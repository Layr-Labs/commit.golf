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
theorem first_bytes : Piece (fun s => Start s ∧ Consts s) (fun s => WithIndex s ∧ Consts s)
    2943 2977 56 59 1 := by
  intro s a b u pc ⟨g,k⟩ cur hu aw bw
  rw [show 59+5*((u+56)/64) = 7+(52+5*((u+56)/64)) by omega]
  refine (headPre_run pc g k cur).bind (a := 52+5*((u+56)/64)) (b := 1) ?_
  rintro t ⟨pt,rt,ct,y,n,gt,lt,sel,ptr,big⟩
  rw [show 52+5*((u+56)/64) = 36+(16+5*((u+56)/64)) by omega,show (1:Nat) = 1+0 from rfl]
  refine (recover pt ct gt lt sel ptr big).bind (a := 16+5*((u+56)/64)) (b := 0) ?_
  rintro z ⟨pz,rz,cz,gz,kz⟩
  rw [show 16+5*((u+56)/64) = (8+5*((u+56)/64))+8 by omega]
  refine (saltWords_run (y := 0) pz cz hu rfl (by decide) (by decide) aw bw.front (k.move (rt.trans rz)).x8).bind (a := 8) (b := 0) ?_
  rintro j ⟨pj,sj,cj,kj⟩
  have lim := gz.lim; have al := gz.al
  apply (pairWords_run pj cj (kj.trans kz) (by omega) (by omega) aw).imp
  rintro w ⟨pw,sw,cw⟩
  have keep := sj.trans sw
  have r := rt.trans (rz.trans keep.rest)
  exact ⟨pw,⟨gz.idx.stable keep,k.move r⟩,r,cw⟩

theorem whole_record : Piece (fun s => Start s ∧ Consts s) TallK 2943 3418 626 844 59 :=
  Piece.join (first_bytes.join (first_level.join (Piece.keep lowerPath))) upperPath

theorem record_body : RecordBody := by
  intro s a b u i pc cur tag trap pairs src idx small consts hu aw bw
  have pre : Start s ∧ Consts s := ⟨⟨tag,trap,pairs,⟨i,src,idx⟩,small⟩,consts⟩
  have space : Space b (8*((u+626)/64)) :=
    ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  apply (whole_record pc pre cur hu aw space).imp
  rintro t ⟨pt,_,rt,ct⟩
  exact ⟨pt,rt,ct⟩

end C19B.Op
