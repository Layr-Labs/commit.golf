import CommitGolfCandidate.RungAComplete
import CommitGolfCandidate.RungARotLoop
namespace CommitGolfCandidate.RungA
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp R4 Late
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
attribute [local irreducible] execute readBuffer DetRun

theorem rotatingPhase : FusedPhase .rotating := by
  intro o m r s e pc row data
  obtain ⟨u,go,ip,mem,eu,regs⟩:=Rot.header o s pc e row
  have same (a n : Nat):=readBuffer_of_mem_eq mem a n
  have begin_ : Rot.State o m r 0 u := by
    refine ⟨eu,(beginGround data).kept (fun a n _ _ _=>same a n)
      (fun h p k z=>(same _ _).trans ((beginGround data).gaps h p k z)),?_,fun i bad=>by omega⟩
    intro j small _
    apply (same _ _).trans;apply readBuffer_zero_of_bytes;intro a hi
    exact data.fresh _ (by dsimp [MEMORY_BYTES];omega) (Or.inl (by dsimp [C_MSG];omega))
  obtain ⟨v,bulk,edge,sv,rv⟩:=Rot.bulk o m r u ip begin_ regs 10591 le_rfl
  obtain ⟨w,_,tail,wp,sw,rw'⟩:=Rot.walkFull o m r v 10591 44 Rot.lastAt (by decide) (by decide)
    Rot.lastSites edge sv rv 44 le_rfl
  obtain ⟨z,last,zp,sz,_⟩:=Rot.group o m r w (Rot.lastAt 44) 10591 44 false (by decide) (by decide) (by decide)
    sw rw' wp Rot.ragged.1 Rot.ragged.2.2
  change z.pc=pcAt (Rot.lastAt 44+(Rot.codeAt 44 Kernel.tailGroup).length) at zp
  rw [Rot.ragged.2.1] at zp
  obtain ⟨t,stop,ip',tm,env,mask⟩:=Rot.finish o z zp sz.env
  have keep (a n : Nat):=readBuffer_of_mem_eq tm a n
  have size : (Rot.codeAt 44 Kernel.tailGroup).length=143738-Rot.lastAt 44:=by have:=Rot.ragged.2.1;omega
  change MRun o w (Rot.codeAt 44 Kernel.tailGroup).length z ((Rot.codeAt 44 Kernel.tailGroup).length+7*28) 28 at last
  rw [size] at last
  refine ⟨t,(((go.trans bulk).trans tail).trans last).trans stop,ip',env,mask,
    sz.ground.kept (fun a n _ _ _=>keep a n) (fun h j k q=>(keep _ _).trans (sz.ground.gaps h j k q)),?_⟩
  intro h lo hi i bi
  have eq : h=4:=by omega
  subst h
  change i<699051 at bi;exact (keep _ _).trans (sz.roots i (by change i<699051;exact bi))

theorem rotatingSuffix : RotatingSuffix (R4.submission.image .commit) := suffix_of_phase .rotating rotatingPhase
theorem rotatingCommitLaw : CommitLaw .twentyFour (R4.submission.image .commit) (Late.submission.image .opening) 840681239 :=
  commitLaw_of_suffix 840681239 (by decide) rotatingSuffix
end CommitGolfCandidate.RungA
