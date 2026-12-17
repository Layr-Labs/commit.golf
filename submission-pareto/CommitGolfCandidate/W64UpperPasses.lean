import CommitGolfCandidate.W64UpperEdge

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap

structure PassEntry (d n k : Nat) (s : MachineState) : Prop where
  base : BaseRegs s
  pc : s.pc=wordPC (if k=0 then exitWord d else head d)
  live : 0<k → RowRegs s (flag d) n (2*count d)

def turn (d n left : Nat) (s : MachineState) : Trace := do
  let t ← rows (width d) n s
  return passEndState d left t

def fixedTurn (o : Oracle) (d n left : Nat) (s : MachineState) :=
  passEndState d left (fixedRows o (width d) n s)

theorem counted_turn (o : Oracle) (d n left : Nat) (s : MachineState) :
    o.run (turn d n left s)=pure (fixedTurn o d n left s,width d) := by
  rw [turn,oracle_run_bind,counted_rows,pure_bind];simp only [oracle_run_pure,pure_bind,fixedTurn,Nat.add_zero]

theorem turn_run (d : Fin 16) (n k : Nat) (s : MachineState) (hi : n+width d.val≤2^24) (lim : k+1≤groups d.val)
    (inv : n+(k+1)*width d.val=2*count d.val)
    (ent : PassEntry d.val n (k+1) s) :
    Runs Group.img s (turn d.val n (k+1) s) (6*width d.val+edgeSteps d.val (k+1)) (width d.val) := by
  have pc : s.pc=wordPC (head d.val) := by simpa only [Nat.succ_ne_zero,ite_false] using ent.pc
  have regs := ent.live (by omega)
  have a : Runs Group.img s (rows (width d.val) n s) (6*width d.val) (width d.val) := by
    intro fuel
    rw [run_rows d 0 n (width d.val) fuel s (by omega) hi regs.toParentRegs regs.mask (by simpa using pc)]
    rw [show 13*width d.val=6*width d.val+7*width d.val by omega]
  change Runs _ _ _ _ (width d.val+0)
  apply compose a
  intro t ht
  obtain ⟨r,p⟩ := rows_post (flag d.val) _ n _ _ s t regs pc ht
  have inv' : (n+width d.val)+((k+1)-1)*width d.val=2*count d.val := by
    rw [Nat.add_sub_cancel]; rw [Nat.succ_mul] at inv; omega
  exact edge_run d t (n+width d.val) (k+1) (by omega) lim inv' p r

theorem turn_post (d : Fin 16) (n k : Nat) (s t : MachineState) (lim : k+1≤groups d.val)
    (ent : PassEntry d.val n (k+1) s) (h : t∈support (turn d.val n (k+1) s)) :
    PassEntry d.val (n+width d.val) k t := by
  simp only [turn,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨v,ran,rfl⟩:=h
  have sp : s.pc=wordPC (head d.val) := by simpa only [Nat.succ_ne_zero,ite_false] using ent.pc
  obtain ⟨endRegs,endPc⟩ := rows_post (flag d.val) _ n _ _ s v (ent.live (by omega)) sp ran
  obtain ⟨pc,_,base,next⟩ := edge_post d _ _ v (by omega) lim endRegs endPc
  exact ⟨base,by simpa [edgePC] using pc,fun pos => next (by omega)⟩

def passes (d n : Nat) : Nat → MachineState → Trace
  | 0,s => pure s
  | k+1,s => turn d n (k+1) s >>= passes d (n+width d) k

def fixedPasses (o : Oracle) (d n : Nat) : Nat → MachineState → MachineState
  | 0,s => s
  | k+1,s => fixedPasses o d (n+width d) k (fixedTurn o d n (k+1) s)

def passSteps (d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (6*width d+edgeSteps d (k+1))+passSteps d k

theorem passes_run (d : Fin 16) (n k : Nat) (s : MachineState) (lim : k≤groups d.val)
    (hi : n+k*width d.val≤2^24) (inv : k=0 ∨ n+k*width d.val=2*count d.val) (ent : PassEntry d.val n k s) :
    Runs Group.img s (passes d.val n k s) (passSteps d.val k) (k*width d.val) := by
  induction k generalizing n s with
  | zero => simp [Runs,passes,passSteps,Execution.charge]
  | succ k ih =>
    have inv1 : n+(k+1)*width d.val=2*count d.val := inv.resolve_left (Nat.succ_ne_zero k)
    rw [Nat.succ_mul] at hi inv1 ⊢
    rw [Nat.add_comm (k*width d.val) _,passSteps,passes]
    apply compose (turn_run d n k s (by omega) lim (by rw [Nat.succ_mul];omega) ent)
    intro t hit
    exact ih (n+width d.val) t (by omega) (by omega) (Or.inr (by omega)) (turn_post d _ _ _ _ lim ent hit)

theorem passes_post (d : Fin 16) (n k : Nat) (s t : MachineState) (lim : k≤groups d.val)
    (ent : PassEntry d.val n k s) (reach : t∈support (passes d.val n k s)) :
    BaseRegs t ∧ t.pc=wordPC (exitWord d.val) := by
  induction k generalizing s n with
  | zero =>
    simp only [passes,support_pure,Set.mem_singleton_iff] at reach;subst t
    exact ⟨ent.base,ent.pc⟩
  | succ k ih =>
    rw [passes,mem_support_bind_iff] at reach
    obtain ⟨u,h,next⟩ := reach
    exact ih (n+width d.val) u (by omega) (turn_post d _ _ _ _ lim ent h) next

theorem counted_passes (o : Oracle) (d n k : Nat) (s : MachineState) :
    o.run (passes d n k s)=pure (fixedPasses o d n k s,k*width d) := by
  induction k generalizing n s with
  | zero => simpa only [passes,fixedPasses,Nat.zero_mul] using oracle_run_pure o s
  | succ k ih =>
    rw [passes,oracle_run_bind,counted_turn,pure_bind];dsimp only;rw [ih,pure_bind]
    rw [Nat.succ_mul,Nat.add_comm (k*width d)];rfl

theorem passes_content (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (d : Fin 16) (n k : Nat) (s : MachineState) (ent : PassEntry d.val n k s)
    (lim : k≤groups d.val) (lo : count d.val≤n) (hi : n+k*width d.val≤2*count d.val)
    (m : LevelMem (QuartetCommit.physicalHeap o msg salts) before (count d.val) n s) :
    LevelMem (QuartetCommit.physicalHeap o msg salts) before (count d.val) (n+k*width d.val)
      (fixedPasses o d.val n k s) := by
  induction k generalizing n s with
  | zero => simpa [fixedPasses] using m
  | succ k ih =>
    rw [Nat.succ_mul] at hi ⊢
    let w:=width d.val
    let rowsEnd:=fixedRows o w n s
    let u:=fixedTurn o d.val n (k+1) s
    have rowsHit : rowsEnd∈support (rows w n s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (rowsEnd,w)
      change (_,_)∈support (o.run (rows w n s));rw [counted_rows];simp [rowsEnd]
    have hit : u∈support (turn d.val n (k+1) s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (u,w)
      change (_,_)∈support (o.run (turn d.val n (k+1) s));rw [counted_turn];simp [u,w]
    have pc : s.pc=wordPC (head d.val) := by simpa only [Nat.succ_ne_zero,ite_false] using ent.pc
    have regs:=ent.live (by omega)
    obtain ⟨r',p'⟩:= rows_post (flag d.val) w n _ _ s rowsEnd regs pc rowsHit
    have gm := geometry d
    have rowM := rows_content o msg salts before (flag d.val) (count d.val) n w _ gm.1 gm.2.1 lo (by dsimp [w];omega) s regs m
    have endM : u.mem=rowsEnd.mem := (edge_post d _ _ rowsEnd (by omega) lim r' p').2.1
    have result := ih (n+w) u (turn_post d _ _ _ _ lim ent hit) (by omega) (by omega)
      (by dsimp [w];omega) (level_mem_congr endM rowM)
    simpa only [fixedPasses,show n+(k*width d.val+width d.val)=n+w+k*width d.val by dsimp [w];omega] using result

end CommitGolfCandidate.W64.Upper
