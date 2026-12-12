import CommitGolfCandidate.F64GroupMachine

namespace CommitGolfCandidate.F64.Fused
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 850000
attribute [local irreducible] execute DetRun readBuffer writeBits

def lastKeys (ins : List Act) (s d : Option Ptr) : Option Ptr × Option Ptr :=
  ins.foldl (fun _ a=>(some (inAddr a.row),some (outAddr a.row))) (s,d)

private theorem runActions {s arena rep lane leaf bank lastSrc lastDst} (im : Image) (o : Oracle)
    (xs : List Act) (ip : Nat) (ok : legal lane lastSrc lastDst xs=true)
    (inv : GroupState s arena rep lane leaf bank lastSrc lastDst)
    (here : s.pc=W (4096+4*ip)) (code : Listed im ip (xs.flatMap (body lane))) :
    let n := (xs.flatMap (body lane)).length
    let keys:=lastKeys xs lastSrc lastDst
    ∃ t, DetRun o im s n t (n+7*xs.length) xs.length ∧ t.pc=W (4096+4*(ip+n)) ∧ Frame arena s t ∧
      (∀ r : Reg, r≠.x7 → r≠.x10 → r≠.x12 → t.getReg r=s.getReg r) ∧
      GroupState t arena rep lane leaf
        ((xs.map Act.row).foldl (runRow (parent .B o.compression) leaf) bank) keys.1 keys.2 := by
  induction xs generalizing s bank lastSrc lastDst ip with
  | nil =>
    exact ⟨s,DetRun.refl o im s,here,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,inv⟩
  | cons a xs ih =>
    obtain ⟨legalRow,tailOK⟩:=Bool.and_eq_true_iff.mp ok
    have rowOK:=of_decide_eq_true legalRow
    have allSites : Listed im ip (body lane a++xs.flatMap (body lane)) := code
    obtain ⟨rc,tc⟩:=listedAppend allSites
    obtain ⟨u,r,pc1,frame1,keep1,mid⟩:=step im o ip a rowOK inv here rc
    obtain ⟨t,rest,pc2,frame2,keep2,after_⟩:=ih _ tailOK mid pc1 tc
    refine ⟨t,?_,?_,fun x n bound off=>(frame2 x n bound off).trans (frame1 x n bound off),
      fun q h7 h10 h12=>(keep2 q h7 h10 h12).trans (keep1 q h7 h10 h12),after_⟩
    · have join:=r.trans rest
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ] at *
      convert join using 1 <;> omega
    · simpa only [List.flatMap_cons,List.length_append,Nat.add_assoc] using pc2

/-- Executes all 196 instructions for a full group with exact time and call count. -/
theorem executeGroup {s arena rep leaf bank} (lane : Fin 32) (im : Image) (o : Oracle) (ip : Nat)
    (data : GroupState s arena rep lane.val leaf bank none none)
    (here : s.pc=W (4096+4*ip)) (code : Listed im ip (groupOps lane.val)) :
    ∃ t, DetRun o im s 196 t 637 63 ∧ t.pc=W (4096+4*(ip+196)) ∧ Frame arena s t ∧
      (∀ r : Reg, r≠.x7 → r≠.x10 → r≠.x12 → t.getReg r=s.getReg r) ∧
      readBuffer t arena 32=node (parent .B o.compression) leaf 6 0 := by
  obtain ⟨t,run,pc',fr,keep,state⟩:=runActions im o actions ip (addresses lane) data here code
  have words : (actions.flatMap (body lane.val)).length=196 := groupLength lane
  have calls : actions.length=63 := by decide
  rw [words,calls] at run
  refine ⟨t,run,by simpa only [words] using pc',fr,keep,?_⟩
  have root:=state.cells.live 0 (by decide)
  rw [planned,groupRoot] at root
  simpa [cellAddr] using root

end CommitGolfCandidate.F64.Fused
