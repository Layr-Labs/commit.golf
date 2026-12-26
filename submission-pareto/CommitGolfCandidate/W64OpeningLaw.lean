import CommitGolfCandidate.W64OpeningExecution

set_option pp.maxSteps 180

-- W64OpeningLaw
namespace CommitGolfCandidate.W64.OpenRun
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening (virtualTd keyOf)
open TwoPermutationPrototype.GroupedOpening.Layout2 (exitCost read_l2b_proof)
open TwoPermutationPrototype.GroupedOpening.Layout2F (Ready loopTrace loopSteps loopCycles loopCalls)
open TwoPermutationPrototype.GroupedOpening
open CommitGolfCandidate.Layout2CapStage
open ReplayStep
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false
set_option Elab.async false
set_option pp.maxSteps 180
set_option maxHeartbeats 450000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode virtualTd writer rebuilding

private theorem same_capacity : W64.actual.sizes.proof=K1Artifact.submission.sizes.proof :=
  Eq.trans (b:=8959041024) rfl rfl
private theorem same_output : W64.actual.layout.proof=K1Artifact.submission.layout.proof :=
  Eq.trans (b:=13824430176) rfl rfl
private theorem agrees (z : Execution) : W64.actual.openingSucceeded z=K1Artifact.submission.openingSucceeded z := by
  simp only [Submission.openingSucceeded,same_capacity]
private theorem read (z : Execution) (cycles calls : Nat) :
    W64.actual.readProof (z.charge cycles calls)=K1Artifact.submission.readProof z := by
  simp only [Submission.readProof,Submission.openingSucceeded,Execution.charge,same_capacity,same_output] <;> rfl

noncomputable def packedProof (o : Oracle) (td : TD) (p : Positions) := Wire.pack p.card (proofOf o td p)

private theorem pass_success {k s t} (h : Wire.Sent k s t) (c : Nat)
    (ok : K1Artifact.submission.openingSucceeded ⟨.success,s,c,0⟩=true) :
    K1Artifact.submission.openingSucceeded ⟨.success,t,c,0⟩=true := by
  simp [Submission.openingSucceeded] at ok ⊢
  exact h.le.trans ok

private theorem packed_read {k s t} (h : Wire.Sent k s t) (c : Nat)
    (ok : K1Artifact.submission.openingSucceeded ⟨.success,s,c,0⟩=true) :
    K1Artifact.submission.readProof ⟨.success,t,c,0⟩=Wire.pack k (K1Artifact.submission.readProof ⟨.success,s,c,0⟩) := by
  rw [Submission.readProof,ite_eq_left (pass_success h c ok),Submission.readProof,ite_eq_left ok]
  exact h.bytes

theorem nonempty_resources (td : TD) (p : Positions) (nz : 0< p.card) (z : Execution)
    (hit : z∈support (W64.actual.run .opening (td,p))) :
    z.exit=.success ∧ W64.actual.openingSucceeded z=true ∧
    (p.card=BATCH → z.cycles≤149547 ∧ (W64.actual.readProof z).length≤71903) ∧ z.oracleCalls≤97*p.card := by
  rw [exposed td p nz] at hit
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨t,h,u,pass,x,ran,rfl⟩:=hit
  let v:=virtualTd t
  unfold writer at pass
  have ready:=(exit td p nz t h).2
  have rd:=Layout2F.loop_post v p (keyOf v) _ u p.card 0 ready (by omega)
    (show u∈support (loopTrace p p.card 0 (WriterFrame.writerStart (t.setPC (wordPC 732)))) from pass)
  obtain ⟨s,post,cycles,body,cb,sent,phys⟩:=Layout2V2.w64_body_result CapB.capRaw w64_cap_stage v p (rest p) (room p)
    nz u u (by simpa using rd) (fun _ _ _ _ _ => rfl)
  rw [body,support_pure,Set.mem_singleton_iff] at ran
  subst x
  let ref : Execution:=⟨.success,s,exitCost ((p.card+3)%4)+cycles,0⟩
  have ok:=Layout2V2.l2_opening_success K1Artifact.submission Layout2V2.l2abi CapB.capRaw v p u ref phys
  have counts:=Layout2F.loop_calls_bound p p.card 0
  let final : Execution:=⟨.success,post,exitCost ((p.card+3)%4)+cycles,0⟩
  have ok2:=pass_success sent _ ok
  refine ⟨rfl,(agrees _).trans ok2,?_,?_⟩
  · intro batch;change p.card=128 at batch
    have cyc:=Layout2F.loop_cycles_bound p p.card 0
    rw [batch,Layout2F.cost_128] at cyc
    have cost : exitCost ((p.card+3)%4)=1 := by rw [batch] <;> rfl
    have limit:=cb batch
    constructor
    · change 56+OpeningCode.dispSteps (p.card%128)+posSteps p.card+399*p.card+loopCycles p p.card 0+
        (exitCost ((p.card+3)%4)+cycles)≤149547
      rw [cost,batch,pos_steps_batch,show OpeningCode.dispSteps (128%128)=1 from rfl];omega
    · rw [read final]
      have len : (K1Artifact.submission.readProof final).length=(post.getReg .x11).toNat := by
        simp only [Submission.readProof,final,ok2,ite_true,List.length_map,List.length_range]
      have physical : (s.getReg .x11).toNat=Wire.size p.card (Opening.openingNodes p).length := by
        have e := phys.length; rw [Layout2.proof_length_split] at e;exact e
      rw [len,sent.length,physical,batch];exact Wire.small _ (Opening.opening_nodes_bound p)
  · change 57*p.card+loopCalls p p.card 0+0≤97*p.card;omega

theorem nonempty_fixed (o : Oracle) (td : TD) (p : Positions) (nz : 0< p.card) :
    fixedOracleRun o (W64.actual.scheme.opening td p)=Pure.pure (packedProof o td p) := by
  let t:=rebuilt o td p
  let v:=virtualTd t
  have eq : v=virtual o td p := (EpilogueRows.virtual_setPC _ (wordPC 732)).symm.trans (Handoff.snapshot o td p nz)
  have observed:=counted o td p
  have hit : t∈support (rebuilding td p) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (t,(57*p.card:Nat))
    change (_,_)∈support (o.run (rebuilding td p));rw [observed];simp [t]
  have r:=(exit td p nz t hit).2
  let a:=WriterFrame.writerStart (t.setPC (wordPC 732))
  let u:=Layout2F.fixedLoop o p (keyOf v) p.card 0 a
  have fixed:=Layout2F.loop_fixed o v p (keyOf v) a 0 p.card (by omega) r
  have rd:=Layout2F.fixed_post o v p (keyOf v) a 0 p.card (by omega) r
  have seen:=Layout2F.seen_loop o v p (keyOf v) a 0 p.card (by omega) r (Layout2F.rseen_zero o _ v p _)
  rw [Nat.zero_add] at rd seen
  obtain ⟨f,post,cycles,body,_,sent,phys⟩:=Layout2V2.w64_body_result CapB.capRaw w64_cap_stage v p (rest p) (room p) nz u
    (Layout2V2.passEnd o v p) rd (Layout2F.fused_retained o v p u seen)
  have aRun : fixedOracleRun o (rebuilding td p)=Pure.pure t := by unfold fixedOracleRun;rw [observed] <;> rfl
  have bRun : fixedOracleRun o (writer t p)=Pure.pure u := by unfold fixedOracleRun writer;rw [fixed] <;> rfl
  change fixedOracleRun o (W64.actual.readProof <$> W64.actual.run .opening (td,p))=_
  rw [fixed_oracle_run_map,exposed td p nz,fixed_oracle_run_bind,aRun,pure_bind,fixed_oracle_run_bind,bRun,
    pure_bind,fixed_oracle_run_bind,body,fixed_oracle_run_pure,pure_bind,fixed_oracle_run_pure,map_pure,read]
  apply congrArg Pure.pure
  have exactBytes:=read_l2b_proof K1Artifact.submission Layout2V2.l2abi CapB.capRaw v p (Layout2V2.passEnd o v p)
    ⟨.success,f,exitCost ((p.card+3)%4)+cycles,0⟩ phys
  have ok:=Layout2V2.l2_opening_success K1Artifact.submission Layout2V2.l2abi CapB.capRaw v p (Layout2V2.passEnd o v p) _ phys
  rw [packed_read sent _ ok,exactBytes]
  unfold packedProof proofOf;rw [←eq];rfl

theorem law : OpeningLaw packedProof := by
  refine ⟨?_,fun o m k td p v => congrArg (Wire.pack p.card) (proofOf_honest o m k td p v),?_⟩
  · intro o td p
    by_cases empty : p.card=0
    · unfold packedProof
      rw [Wire.pack,ite_eq_right (by intro h;have:=h.1;omega)]
      exact OpeningZero.fixed o td p empty
    · exact nonempty_fixed o td p (by omega)
  · intro td p z hit
    by_cases empty : p.card=0
    · obtain ⟨x,run,ex,ok,_,noCalls,_⟩:=OpeningZero.result td p empty
      rw [run,support_pure,Set.mem_singleton_iff] at hit;subst z
      exact ⟨ex,ok,fun b => False.elim (by change p.card=128 at b;omega),by rw [noCalls];omega⟩
    · exact nonempty_resources td p (by omega) z hit

end CommitGolfCandidate.W64.OpenRun
