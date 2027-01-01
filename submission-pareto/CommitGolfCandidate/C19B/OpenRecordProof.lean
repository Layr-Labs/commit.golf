import CommitGolfCandidate.C19B.OpenUndo
import CommitGolfCandidate.C19B.OpenPath

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! One complete graft record: counter permutation and salt copy (39 or 40 cycles with the mate
copy), then the f2349aa1 path writer with the height-one source moved to the row (stride 64). -/
theorem first_bytes {s : MachineState} {a b u : Nat} (pc : At 2947 s)
    (g : Start s ∧ Consts s) (cur : Cursor a b u s) (aw : Space a 392) :
    ∃ c, c ≤ 40 ∧ Seg s c 1 (fun v => At 2977 v ∧ (WithIndex v ∧ Consts v) ∧ Rest s v ∧
      Cursor a b u v) := by
  obtain ⟨gs,k⟩ := g
  let R := rv64_remu (s.getMem (s.getReg .x18) &&& 4095#64) 11#64
  refine ⟨14 + ((17 + if R.toNat = 0 then 1 else 0) + 8), by split <;> omega, ?_⟩
  rw [show (1:Nat) = 0 + (1 + 0) from rfl]
  refine (headPre_run pc gs k cur).bind ?_
  rintro t ⟨pt,rt,ct,gt,x10,x11,x12,x13,x1,x19⟩
  have r11 : (t.getReg .x1).toNat < 11 := by rw [x1]; exact remu11 _
  have run := permAndSalt pt ct gt x10 x11 x12 x13 r11 aw
  rw [x1] at run
  refine run.bind ?_
  rintro j ⟨pj,rj,cj,gj,kj⟩
  have lim := gj.idx
  have xl := xor1_lt (z := t.getReg .x19) gt.idx
  apply (pairWords_run pj cj kj (by omega) (by omega) aw).imp
  rintro w ⟨pw,sw,cw⟩
  have r := rt.trans (rj.trans sw.rest)
  exact ⟨pw,⟨gj.move sw.rest sw.x19,k.move r⟩,r,cw⟩

theorem record_body : RecordBody := by
  intro s a b u i pc cur tag trap pairs src idx small consts hu aw bw
  have pre : Start s ∧ Consts s := ⟨⟨tag,trap,pairs,⟨i,src,idx⟩,small⟩,consts⟩
  have space : Space b (8*((u+575)/64)) :=
    ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  have tail : Piece (fun s => WithIndex s ∧ Consts s) TallK 2977 3425 575 789 58 :=
    Piece.join (Piece.join first_level (Piece.keep lowerPath)) upperPath
  obtain ⟨c,hc,head⟩ := first_bytes pc pre cur aw
  refine ⟨c + (789 + 5*((u+575)/64)), by omega, ?_⟩
  rw [show (59:Nat) = 1 + 58 from rfl]
  refine head.bind ?_
  rintro t ⟨pt,gt,rt,ct⟩
  apply (tail pt gt ct hu aw space).imp
  rintro v ⟨pv,_,rv,cv⟩
  exact ⟨pv,rt.trans rv,cv⟩

end C19B.Op
