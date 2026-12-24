import CommitGolfCandidate.C19B.OpenUndo
import CommitGolfCandidate.C19B.OpenPath

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! One complete record (Win #2 parity-split 128-bit salt, 578 tail bits per leaf). -/
theorem first_bytes {s : MachineState} {a b u : Nat} (pc : At 2943 s)
    (g : Start s ∧ Consts s) (cur : Cursor a b u s) (aw : Space a 392) :
    let sc := if (s.getMem (s.getReg .x18)).toNat % 2 = 0 then 9 else 8
    Seg s (51 + sc) 1 (fun v => At 2977 v ∧ (WithIndex v ∧ Consts v) ∧ Rest s v ∧
      Cursor a b u v) := by
  intro sc
  obtain ⟨gs,k⟩ := g
  rw [show 51 + sc = 7 + (36 + (sc + 8)) by omega, show (1:Nat) = 0 + (1 + (0 + 0)) from rfl]
  refine (headPre_run pc gs k cur).bind ?_
  rintro t ⟨pt,rt,ct,y,n,gt,lt,sel,ptr,big,x19t⟩
  refine (recover pt ct gt lt sel ptr big).bind ?_
  rintro z ⟨pz,rz,cz,gz,kz,x19z⟩
  have hsc : saltCost z = sc := by
    simp only [saltCost, sc, x19z, x19t]
  rw [← hsc]
  refine (saltWords_run pz cz aw).bind ?_
  rintro j ⟨pj,sj,cj,kj⟩
  have lim := gz.lim; have al := gz.al
  apply (pairWords_run pj cj (kj.trans kz) (by omega) (by omega) aw).imp
  rintro w ⟨pw,sw,cw⟩
  have keep := sj.trans sw
  have r := rt.trans (rz.trans keep.rest)
  exact ⟨pw,⟨gz.idx.stable keep,k.move r⟩,r,cw⟩

theorem record_body : RecordBody := by
  intro s a b u i pc cur tag trap pairs src idx small consts hu aw bw
  have pre : Start s ∧ Consts s := ⟨⟨tag,trap,pairs,⟨i,src,idx⟩,small⟩,consts⟩
  have space : Space b (8*((u+578)/64)) :=
    ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  have tail : Piece (fun s => WithIndex s ∧ Consts s) TallK 2977 3417 578 784 58 :=
    Piece.join (Piece.join first_level (Piece.keep lowerPath)) upperPath
  let sc := if (s.getMem (s.getReg .x18)).toNat % 2 = 0 then 9 else 8
  refine ⟨784 + (51 + sc) + 5*((u+578)/64), by dsimp only [sc]; split <;> omega, ?_⟩
  rw [show 784 + (51 + sc) + 5*((u+578)/64) = (51 + sc) + (784 + 5*((u+578)/64)) by omega,
    show (59:Nat) = 1 + 58 from rfl]
  refine (first_bytes pc pre cur aw).bind ?_
  rintro t ⟨pt,gt,rt,ct⟩
  apply (tail pt gt ct hu aw space).imp
  rintro v ⟨pv,_,rv,cv⟩
  exact ⟨pv,rt.trans rv,cv⟩

end C19B.Op
