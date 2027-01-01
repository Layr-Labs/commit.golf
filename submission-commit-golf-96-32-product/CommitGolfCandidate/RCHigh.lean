import CommitGolfCandidate.R5Prologue
import CommitGolfCandidate.RCCrown
import CommitGolfCandidate.D2Stream
set_option Elab.async false
set_option maxHeartbeats 500000
namespace CommitGolfCandidate.RungC.High
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp S5Machine
open Chained (Output)
attribute [local irreducible] execute readBuffer treeNode
theorem computed (o : Oracle) (base : Nat→Output) (s : MachineState) (pc:s.pc=pcAt 228095) (md:RungD.Stream.Mode s)
    (cursors:s.getReg .x10=5364519328 ∧ s.getReg .x12=5366616480)
    (st:TreeState o.compression base s 8 s) (blank:∀ a n,5366616544≤a → a+n≤5905584160 → readBuffer s a n=0)
    (pristine:∀ a n,7650410528≤a → a+n≤7650410624 → readBuffer s a n=0) :
    ∃ z,z.getReg .x9=4294971392 ∧ z.getReg .x22 = BitVec.ofNat 64 rootSource ∧
      TreeState o.compression base s 24 z ∧
      (∀ fuel, o.run (execute commitImage (702809+fuel) s true)=
        pure (⟨.success,exited z,2201222,214059⟩,214059)) ∧
      readBuffer (exited z) rootDestination 32=treeNode o.compression base 24 0 := by
  obtain ⟨w,high,atPlain,mode,x27w,car,hs⟩:=RungD.Stream.high o base s pc md cursors st blank pristine
  obtain ⟨cm,src,dst,mem,ip⟩:=R5.prologue_common w mode x27w car
  obtain ⟨z,atEnd,ctx,src22,full,last⟩:=Crown.finish o base s (R5.prologueState w) ip cm src dst (transfer_tree hs mem)
  have joined:=runs_comp (R5.prologue_runs o w atPlain) last
  have total:=runs_comp high joined
  have halt:=root_exit z (show z.pc=pcAt 228277 from atEnd) ctx src22
  refine ⟨z,ctx,src22,full,?_,?_⟩
  · intro fuel
    have run:=total (fuel+11)
    rw [show fuel+11+(701742+(4+1052))=702809+fuel by omega,halt fuel,oracle_run_pure,pure_bind] at run
    exact run
  · have node:=full.nodes 24 le_rfl 0 (by decide)
    have copy:=exited_root z ctx src22
    rw [show rootSource=nodeAddress 24 0 by decide] at copy
    exact copy.trans node
end CommitGolfCandidate.RungC.High
