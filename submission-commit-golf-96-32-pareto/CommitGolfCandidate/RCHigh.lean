import CommitGolfCandidate.RCHighStages
import CommitGolfCandidate.D2Stream
set_option Elab.async false
set_option maxHeartbeats 500000
namespace CommitGolfCandidate.RungC.High
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp S5Machine
open Chained (Output)
attribute [local irreducible] execute readBuffer treeNode
theorem computed (o : Oracle) (base : Nat→Output) (s : MachineState) (pc:s.pc=pcAt 230529)
    (st:TreeState o.compression base s 6 s) (blank:∀ a n,5360324992≤a → a+n≤5905584160 → readBuffer s a n=0) :
    ∃ z,Common z ∧ TreeState o.compression base s 24 z ∧
      (∀ fuel, o.run (execute commitImage (3159988+fuel) s true)=
        pure (⟨.success,exited z,10502715,1048961⟩,1048961)) ∧
      readBuffer (exited z) rootDestination 32=treeNode o.compression base 24 0 := by
  obtain ⟨w,high,atPlain,mode,hs⟩:=RungD.Stream.high o base s pc st blank
  obtain ⟨cm,mem,ip⟩:=R5.prologue_common w atPlain mode
  obtain ⟨z,atEnd,ctx,full,path⟩:=passes o base s (R5.prologueState w) ip cm (transfer_tree hs mem) 8 le_rfl
  rw [sums.1,sums.2.1,sums.2.2] at path
  have joined:=runs_comp (runs_pure (pg:=.commit) (coins:=true) (o:=o) (R5.prologue_run w atPlain)) path
  have total:=runs_comp high joined
  have halt:=root_exit z (show z.pc=pcAt 242659 from atEnd) ctx
  refine ⟨z,ctx,full,?_,?_⟩
  · intro fuel
    have run:=total (fuel+14)
    rw [show fuel+14+(3158509+(11+1454))=3159988+fuel by omega,halt fuel,oracle_run_pure,pure_bind] at run
    exact run
  · have node:=full.nodes 24 le_rfl 0 (by decide)
    have copy:=exited_root z ctx
    rw [show rootSource=nodeAddress 24 0 by decide] at copy
    exact copy.trans node
end CommitGolfCandidate.RungC.High
