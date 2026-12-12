import CommitGolfCandidate.C3POpenRun
import CommitGolfCandidate.F64BRebuilt

namespace CommitGolfCandidate.F64
open CommitGolf CommitGolf.Riscv OracleComp RiscvZkvm.Rv64
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening
open TwoPermutationPrototype.PackedOpening.Prepass
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
attribute [local irreducible] execute readBuffer

def refund (e : Execution) : Execution := {e with cycles:=e.cycles-1}

theorem refund_one (e : Execution) : refund (e.charge 1 0)=e := by
  cases e;simp [refund,Execution.charge]

def ghost (post : MachineState) := post.setPC (opPC 12)

theorem enterInverse (post : MachineState) (atInverse : post.pc=opPC 12626) (fuel : Nat) (coins : Bool) :
    execute openingImage fuel post coins = refund <$> execute openingImage (1+fuel) (ghost post) coins := by
  let Q:=ghost post
  have jump : execute openingImage (1+fuel) Q coins =
      (do let e ← execute openingImage fuel (runOps Q [.JAL .x0 50456]) coins; return e.charge 1 0) :=
    alu_run Q 12 [.JAL .x0 50456] fuel coins rfl (by decide)
      (by intro j h; change j<1 at h; interval_cases j; rfl)
      (by intro j h t; change j+1<1 at h; omega)
      (by intro j h t; change j<1 at h; interval_cases j; rfl)
      (by intro j h; change j<1 at h; interval_cases j; rfl)
  have restore : runOps Q [.JAL .x0 50456] = post := by
    rw [run_ops_singleton]
    have target : opPC 12+signExtend21 50456=opPC 12626 := by decide
    change post.setPC (opPC 12+signExtend21 50456)=post
    rw [target,←atInverse]
    rfl
  change _=refund <$> execute openingImage (1+fuel) Q coins
  rw [jump,restore,map_bind]
  simp only [map_pure,refund_one,bind_pure]

theorem runInverse (post : MachineState) (atInverse : post.pc=opPC 12626)
    (card : Nat) (idx : Nat → Nat) (ready : PreReady (ghost post) card idx) (fuel : Nat) (coins : Bool) :
    execute openingImage (prepassSteps card-1+fuel) post coins =
      (do let P ← prePass card idx (ghost post)
          let e ← execute openingImage fuel P coins
          return e.charge (prepassCycles card-1) card) := by
  rw [enterInverse post atInverse]
  have enough : 1≤prepassSteps card := by unfold prepassSteps;omega
  rw [show 1+(prepassSteps card-1+fuel)=prepassSteps card+fuel by omega,
    prepass_run _ _ _ ready,map_bind]
  apply bind_congr;intro P
  rw [map_bind];apply bind_congr;intro e
  rw [map_pure]
  apply congrArg Pure.pure
  cases e
  simp only [refund,Execution.charge,Execution.mk.injEq,true_and,and_true]
  unfold prepassCycles;omega

private theorem ghostFrom (q post : MachineState) (ps : Positions)
    (par : Nat → BitVec 256 → BitVec 256 → BitVec 256)
    (ready : PreReady q ps.card (preIdx ps))
    (fix : Rebuilt .B par ps (q.setPC (pc 12697)) post) :
    PreReady (ghost post) ps.card (preIdx ps) := by
  have k (r : Reg) (allow : r ∉ [Reg.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x17,.x28,.x29,.x30,.x31]) :
      (ghost post).getReg r=q.getReg r :=
    (MachineState.getReg_setPC ..).trans ((fix.kept r allow).trans (MachineState.getReg_setPC ..))
  refine ⟨rfl,(k .x8 (by decide)).trans ready.x8,
    (k .x9 (by decide)).trans ready.x9,(k .x16 (by decide)).trans ready.x16,
    (k .x18 (by decide)).trans ready.x18,(k .x22 (by decide)).trans ready.x22,
    ?_,ready.idxSmall,ready.idxInj,ready.positive,ready.cardBound⟩
  intro j hj
  have card:=ready.cardBound
  have eq : readBuffer post (8*(IW+j)) 8=readBuffer q (8*(IW+j)) 8 := by
    unfold readBuffer
    apply congrArg (BitVec.ofNat _)
    apply Finset.sum_congr rfl;intro k hk
    have hk':=Finset.mem_range.mp hk
    have b:=fix.frame (8*(IW+j)+k) (by change ps.card≤16777216 at card;unfold IW;omega)
      (by intro h x sel;right
          have small:=selectedBound ps sel
          obtain ⟨lo,hi,_⟩:=sel
          interval_cases h <;> norm_num [tdBase,LENGTH,LOG_LENGTH,IW] at small ⊢ <;> omega)
    change post.getByte _ = q.getByte _ at b
    rw [b]
  exact (read_one_word post (IW+j)).symm.trans (eq.trans
    ((read_one_word q (IW+j)).trans (ready.idxMem j hj)))

theorem ghostReady (s : Submission) (lay : Opening.OpeningLayout s)
    (td : BitVec (8*s.sizes.trapdoor)) (ps : Positions) (pos : 0<ps.card)
    (par : Nat → BitVec 256 → BitVec 256 → BitVec 256) (post : MachineState)
    (fix : Rebuilt .B par ps ((setupPrefix (s.initialState .opening (td,ps)) 12).setPC (pc 12697)) post) :
    PreReady (ghost post) ps.card (preIdx ps) :=
  ghostFrom _ post ps par (pre_ready s lay td ps pos) fix

end CommitGolfCandidate.F64
