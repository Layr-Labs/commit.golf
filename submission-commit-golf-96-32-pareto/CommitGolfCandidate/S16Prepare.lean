import CommitGolfCandidate.S16Setup
namespace CommitGolfCandidate.S16.Fusion
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 R4 RungA.Setup
open Late (pcAt)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

def localSize (j : Nat) (last : Bool) := if last && j==54 then 10 else 27

theorem prepShape (j : Fin 132) (last : Bool) (q : Reg) :
    (prep j (localSize j last)).foldl applyForm (before j) q=before (j.val+1) q := by
  revert j last;cases q <;> decide +kernel

theorem prep_safe (j : Fin 132) (last : Bool) :
    (prep j (localSize j last)).all addOnly=true ∧ (prep j (localSize j last)).all setupOp=true := by
  revert j last;decide +kernel

theorem localWheels (j : Fin 132) (k : Fin 27) :
    before (j.val+1) (wheelReg ((27*j.val+k.val)/44))=some (wheelForm ((27*j.val+k.val)/44)) := by
  revert j k;decide +kernel

theorem cursorReady {s t} (j : Fin 132) (last : Bool) (cursor : agrees t (before (j.val+1)) s) :
    Prepared t j (localSize j last) s := by
  constructor
  · intro k hk
    have size : localSize j last≤27:=by unfold localSize;split <;> decide
    let v : Fin 27:=⟨k,by omega⟩
    have reg:=cursor _ _ (show interp t (before (j.val+1)) (wheelReg ((27*j.val+k)/44))=
        some (evalF t (wheelForm ((27*j.val+k)/44))) by
      unfold interp;rw [localWheels j v];rfl)
    apply reg.trans;apply congrArg Z;dsimp [evalF,wheelForm];omega
  · have reg:=cursor .x22 _ (show interp t (before (j.val+1)) .x22=some (evalF t (dstForm (j.val/60))) by rfl)
    apply reg.trans;apply congrArg Z;dsimp [evalF,dstForm];omega

theorem prepare (o : Oracle) (s : MachineState) (pc tile : Nat) (j : Fin 132) (last : Bool)
    (entry : s.pc=pcAt pc) (cursor : agrees tile (before j) s)
    (sites : listed pc (prep j (localSize j last))) :
    let ops:=prep j (localSize j last)
    ∃ t, MRun o s ops.length t ops.length 0 ∧ t.pc=pcAt (pc+ops.length) ∧ t.mem=s.mem ∧
      agrees tile (before (j.val+1)) t ∧ Prepared tile j (localSize j last) t := by
  let ops:=prep j (localSize j last)
  obtain ⟨only,valid⟩:=prep_safe j last
  obtain ⟨run,mem,ip⟩:=runSetup pc ops o s entry valid sites
  have good:=known_header ops _ s (List.all_eq_true.mp valid) cursor
  have changeBook : ops.foldl applyForm (before j)=before (j.val+1):=funext (prepShape j last)
  rw [form_run ops tile (before j) only,changeBook] at good
  exact ⟨_,run,ip,mem,good,cursorReady j last good⟩

theorem envOf {t j s} (p : agrees t (before j) s) : Env s :=
  ⟨p .x5 _ (by simp [interp,before,evalF,R4.Z]),p .x13 _ (by simp [interp,before,evalF,R4.Z]),
   p .x11 _ (by simp [interp,before,evalF,R4.Z]),p .x26 _ (by simp [interp,before,evalF,R4.Z])⟩

end CommitGolfCandidate.S16.Fusion
