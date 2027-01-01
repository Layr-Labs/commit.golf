import CommitGolfCandidate.GroupedScan
import CommitGolfCandidate.W64CommonCode

namespace CommitGolfCandidate.W64.Leaf
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable (im : Image)
private theorem ordinary_charge (s t : MachineState) (op : Instr) (fuel : Nat) (coins : Bool)
    (cell : fetch im s=some (.base op)) (step : ordinaryStep s (.base op)=some t)
    (price : instructionCycles (.base op)=1) :
    execute im (1+fuel) s coins = (do let r ← execute im fuel t coins;return r.charge 1 0) := by
  rw [Nat.add_comm 1 fuel,execute_ordinary_step im (.base op) s t fuel coins cell step,price]

theorem action_run (a : Action) (s : MachineState) (fuel : Nat) (coins : Bool)
    (cell : fetch im s=some (.base a.op)) (ok : a.valid s) :
    execute im (1+fuel) s coins = (do
      let t ← a.run s
      let r ← execute im fuel t coins
      return r.charge (1+7*a.calls) a.calls) := by
  cases a with
  | offset rd base imm addr =>
    simp only [Action.run,pure_bind,Action.calls,Nat.mul_zero,Nat.add_zero]
    apply ordinary_charge im s _ _ _ _ cell _ rfl
    change some ((s.setReg rd (s.getReg base+signExtend12 imm)).setPC (s.pc+4))=_
    rw [show s.getReg base+signExtend12 imm=wordAddress addr from ok];rfl
  | add rd left right addr =>
    simp only [Action.run,pure_bind,Action.calls,Nat.mul_zero,Nat.add_zero]
    apply ordinary_charge im s _ _ _ _ cell _ rfl
    change some ((s.setReg rd (s.getReg left+s.getReg right)).setPC (s.pc+4))=_
    rw [show s.getReg left+s.getReg right=wordAddress addr from ok];rfl
  | load rd base imm addr =>
    obtain ⟨atAddr,room⟩ := ok
    have access : accessValid (wordAddress addr) 8=true := by simpa using leaf_word_access addr 0 (by omega)
    simp only [Action.run,pure_bind,Action.calls,Nat.mul_zero,Nat.add_zero]
    apply ordinary_charge im s _ _ _ _ cell _ rfl
    simp only [ordinaryStep,Action.op,memoryArgumentsValid,memAccess,atAddr,access,ite_true,execInstrBr,
      putReg,memoryView]
  | store base value imm addr =>
    obtain ⟨atAddr,room⟩ := ok
    have access : accessValid (wordAddress addr) 8=true := by simpa using leaf_word_access addr 0 (by omega)
    simp only [Action.run,pure_bind,Action.calls,Nat.mul_zero,Nat.add_zero]
    apply ordinary_charge im s _ _ _ _ cell _ rfl
    simp only [ordinaryStep,Action.op,memoryArgumentsValid,memAccess,atAddr,access,ite_true,execInstrBr,putWord]
  | perm src dst =>
    obtain ⟨input,output,sel,size,pr,rs,rd⟩ := ok
    rw [Nat.add_comm 1 fuel,execute_permutation_call im fuel s coins src dst rs rd input output sel size pr cell]
    simp only [Action.run,bind_assoc,pure_bind,Action.calls]

def fetchOps (index : Nat) (ops : List Action) :=
  ∀ (i : Fin ops.length) (s : MachineState), s.pc=wordPC (index+i.val) →
    fetch im s=some (.base ops[i].op)

theorem run_ops (ops : List Action) (index fuel : Nat) (s : MachineState) (coins : Bool)
    (pc : s.pc=wordPC index) (cells : fetchOps im index ops) (ok : validOps ops s) :
    execute im (ops.length+fuel) s coins = (do
      let t ← runOps ops s
      let r ← execute im fuel t coins
      return r.charge (ops.length+7*opCalls ops) (opCalls ops)) := by
  induction ops generalizing index s with
  | nil => simp [runOps,opCalls,Execution.charge]
  | cons a rest ih =>
    have cell := cells ⟨0,by simp⟩ s (by simpa using pc)
    rw [show (a::rest).length+fuel=1+(rest.length+fuel) by simp;omega,
      action_run im a s _ coins cell ok.1]
    simp only [runOps,bind_assoc]
    apply bind_congr_of_forall_mem_support; intro t hit
    have tpc : t.pc=wordPC (index+1) := by rw [action_pc a s t hit,pc,wordPC,wordPC,BitVec.ofNat_add];simp [Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
    have tail : fetchOps im (index+1) rest := by
      intro i st hp
      exact cells ⟨i.val+1,by simp⟩ st (by simpa only [Nat.add_assoc,Nat.add_comm 1 i.val] using hp)
    rw [ih (index+1) t tpc tail (ok.2 t hit)]
    simp only [bind_assoc,pure_bind]
    apply bind_congr;intro last
    apply bind_congr;intro r
    apply congrArg pure
    cases r
    simp [opCalls,Execution.charge,Nat.mul_add] <;> omega


theorem packet_body (s : MachineState) (i fuel : Nat) (hi : i<N) (live : Live s i) :
    let w := Artifact.submission.image .commit
    execute w ((plan i).length+fuel) s true =
      (do let t ← runOps (plan i) s
          let z ← execute w fuel t true
          return z.charge ((plan i).length+7*opCalls (plan i)) (opCalls (plan i))) := by
  intro w
  apply run_ops w _ (firstWord4 (i%16384)) fuel s true
    (by simpa [startPC,Nat.ne_of_lt hi] using live.pc) _
    (walk_post _ _ _ (packet_walk s i hi live.toPacketRegs)).1
  intro j t pc
  have len := congrArg List.length (plan_words i)
  simp only [List.length_map] at len
  have jlt := j.isLt
  have step := packet_next (i%4096) (by omega)
  have top := first_word_mono 4096 (i%4096+1) (by omega) (le_refl _)
  have val : firstWord 4096 = 45288 := by decide
  have addr : firstWord4 (i%16384)+j.val < 181038 := by
    unfold firstWord4
    rw [show i%16384%4096=i%4096 by omega]
    omega
  have lo38 : 38 ≤ firstWord4 (i%16384)+j.val := by
    have g := first_word_ge (i%4096)
    unfold firstWord4
    rw [show i%16384%4096=i%4096 by omega]
    omega
  change fetch (Artifact.submission.image .commit) t=_
  rw [commitFetch_eq t _ lo38 addr pc]
  exact plan_fetch i j t pc



private theorem next_pc (i : Nat) (more : i%16384 ≠ 16383) (hi : i<N) :
    wordPC (firstWord4 (i%16384)+(plan i).length) = startPC (i+1) := by
  have len : (plan i).length=(packet (i%4096)).length := by
    have eq := congrArg List.length (plan_words i);simpa using eq
  have last : i+1≠N := by dsimp [N] at *;omega
  rw [startPC,if_neg last]
  unfold firstWord4
  rw [show i%16384%4096=i%4096 by omega,len,Nat.add_assoc,←packet_next _ (by omega)]
  congr 1
  by_cases edge : i%4096=4095
  · rw [edge,show firstWord (4095+1)=45288 by decide,
      show (i+1)%16384%4096=0 by omega,show firstWord 0=38 by decide,
      show (i+1)%16384/4096=i%16384/4096+1 by omega]
    omega
  · rw [show (i+1)%16384/4096=i%16384/4096 by omega,
      show (i+1)%16384%4096=i%4096+1 by omega]

private theorem inside_packet (s : MachineState) (i fuel : Nat) (hi : i<N)
    (more : i%16384 ≠ 16383) (r : Live s i) :
    let w := Artifact.submission.image .commit
    execute w ((plan i).length+fuel) s true =
      (do let t ← stepTrace s i; let z ← execute w fuel t true
          return z.charge ((plan i).length+7*opCalls (plan i)) (opCalls (plan i))) := by
  intro w
  rw [packet_body s i fuel hi r]
  simp only [stepTrace,bind_assoc,pure_bind]
  apply bind_congr_of_forall_mem_support
  intro t hit
  have pc : s.pc=wordPC (firstWord4 (i%16384)) := by simpa [startPC,Nat.ne_of_lt hi] using r.pc
  have pt : t.pc=startPC (i+1) := by
    rw [← next_pc i more hi,ops_pc _ s t hit,pc]
    unfold wordPC
    rw [←BitVec.ofNat_add]
    congr 1
    omega
  have same : (latchReg t i).setPC (startPC (i+1))=t := by
    rw [←pt]; cases t; rfl
  rw [same]

attribute [local irreducible] stepTrace S Q C edgeCost opCalls plan

/-- Execute an interval ending before the latch. The final packet of a block is
handled by packet_body so that its actual PC is the W64 kernel entry. -/
theorem inside_scan (n i : Nat) (s : MachineState) (bound : i+n≤N)
    (inside : i%16384+n < 16384) (r : Live s i) (fuel : Nat) :
    let w := Artifact.submission.image .commit
    execute w (S (i+n)-S i+fuel) s true = (do
      let t ← scan n i s; let z ← execute w fuel t true
      return z.charge (C (i+n)-C i) (Q (i+n)-Q i)) := by
  intro w
  induction n generalizing i s with
  | zero => simp [scan,Execution.charge]
  | succ n ih =>
    have more : i%16384≠16383 := by omega
    have ec : edgeCost i=0 := by unfold edgeCost;rw [if_neg more]
    have h := cumul i (by omega)
    rw [ec,Nat.add_zero] at h
    have m := monotone_counts (i+1) n (by omega)
    have next : i+(n+1)=(i+1)+n := by omega
    have price : C (i+1)=C i+((plan i).length+7*opCalls (plan i)) := by
      unfold C;rw [h.1,h.2];omega
    rw [next,show S ((i+1)+n)-S i+fuel=(plan i).length+(S ((i+1)+n)-S (i+1)+fuel) by omega,
      inside_packet s i _ (by omega) more r]
    simp only [scan,bind_assoc]
    apply bind_congr_of_forall_mem_support
    intro u reach
    rw [ih (i+1) u (by omega) (by omega) (step_live s i (by omega) r u reach)]
    simp only [bind_assoc,pure_bind]
    apply bind_congr;intro last;apply bind_congr;intro out;apply congrArg pure
    cases out;simp only [Execution.charge,Execution.mk.injEq,true_and];constructor <;> omega

end CommitGolfCandidate.W64.Leaf
