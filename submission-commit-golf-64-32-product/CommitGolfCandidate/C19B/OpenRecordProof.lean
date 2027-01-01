import CommitGolfCandidate.C19B.OpenUndo
import CommitGolfCandidate.C19B.OpenPath

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! One complete record (specialized parity-split inverse + salt copy, 58 cycles for both parities). -/
theorem first_bytes {s : MachineState} {a b u : Nat} (pc : At 3014 s)
    (g : Start s ∧ Consts s) (cur : Cursor a b u s) (aw : Space a 392) :
    Seg s 58 1 (fun v => At 3055 v ∧ (WithIndex v ∧
      v.getReg .x27 = bv (4848615424 + (v.getReg .x19).toNat / 2 * 416 +
        65536*(((v.getReg .x19).toNat+64)/128) + 176 - 32*((v.getReg .x19).toNat%2)) ∧
      v.getReg .x12 = bv 1024 ∧ Consts v) ∧ Rest s v ∧
      Cursor a b u v) := by
  obtain ⟨gs,k⟩ := g
  rw [show (58 : Nat) = 10 + (40 + 8) by decide, show (1:Nat) = 0 + (1 + 0) from rfl]
  refine (headPre_run pc gs k cur).bind ?_
  rintro t ⟨pt,rt,ct,y,n,gt,lt,sel,ptr,big,_,hy,hn⟩
  refine (recoverAndSalt pt ct gt lt sel ptr big aw).bind ?_
  rintro j ⟨pj,rj,cj,gj,kj,invDst,x19j⟩
  have lim := gj.lim; have al := gj.al
  apply (pairWords_run pj cj kj (by omega) (by omega) aw).imp
  rintro w ⟨pw,sw,cw,_,k27w⟩
  have r := rt.trans (rj.trans sw.rest)
  have x19eq : w.getReg .x19 = t.getReg .x19 := sw.x19.trans x19j
  exact ⟨pw,⟨gj.idx.stable sw,by rw [k27w,kj,hy,hn,x19eq],sw.x12.trans invDst,k.move r⟩,r,cw⟩

theorem record_body : RecordBody := by
  intro s a b u i pc cur tag trap pairs src idx small consts hu aw bw
  have pre : Start s ∧ Consts s := ⟨⟨tag,trap,pairs,⟨i,src,idx⟩,small⟩,consts⟩
  have sp1 : Space b (8*((u+0)/64)) := ⟨bw.1,by have := bw.2.1;omega,bw.2.2⟩
  have sp2 : Space (b+8*((u+0)/64)) (8*(((u+0)%64+575)/64)) :=
    ⟨by have := bw.1;omega,by have := bw.2.1;omega,by have := bw.2.2;omega⟩
  refine ⟨58 + ((245 + 5*((u+0)/64)) + (200 + 3*(((u+0)%64+575)/64))), by omega, ?_⟩
  refine ((first_bytes pc pre cur aw).bind ?_).cast rfl (show 1 + (23 + 5) = 29 from rfl)
  rintro t ⟨pt,gt,rt,ct⟩
  have hr : (t.getReg .x19).toNat%32 < 32 := Nat.mod_lt _ (by decide)
  have low : Piece (fun s => (WithIndex s ∧
      s.getReg .x27 = bv (4848615424 + (s.getReg .x19).toNat / 2 * 416 +
        65536*(((s.getReg .x19).toNat+64)/128) + 176 - 32*((s.getReg .x19).toNat%2)) ∧
      s.getReg .x12 = bv 1024 ∧ Consts s) ∧
      (s.getReg .x19).toNat%32 = (t.getReg .x19).toNat%32)
      (fun s => (Low s ∧ ∃ x, RootIn x s) ∧ Consts s) 3055 (postAt ((t.getReg .x19).toNat%32)) 0 245 23 :=
    Piece.join (first_level _) (Piece.keep (variantPath _ hr))
  refine (low pt ⟨gt,rfl⟩ ct hu aw sp1).bind ?_
  rintro v ⟨pv,gv,rv,cv⟩
  apply (upperPathW hr pv gv cv (Nat.mod_lt _ (by decide)) aw sp2).imp
  rintro z ⟨pz,_,rz,cz⟩
  refine ⟨pz,rt.trans (rv.trans rz),?_⟩
  rw [show b+8*((u+575)/64) = b+8*((u+0)/64)+8*(((u+0)%64+575)/64) by omega,
    show (u+575)%64 = ((u+0)%64+575)%64 by omega]
  exact cz

end C19B.Op
