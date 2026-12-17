import CommitGolfCandidate.W64UpperPasses

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Seg Straight
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 750000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap

def levelTrace (d : Nat) (s : MachineState) := passes d (count d) (groups d) (seq s (cmds d))
def fixedLevel (o : Oracle) (d : Nat) (s : MachineState) := fixedPasses o d (count d) (groups d) (seq s (cmds d))
def levelSteps (d : Nat) := (cmds d).length+passSteps d (groups d)
def pcBefore (k : Nat) := wordPC (if k=0 then 261312 else start (k-1))

private theorem exit_ref (d : Fin 16) : wordPC (exitWord d.val)=pcBefore d.val :=
  congrArg wordPC (geometry d).2.2.2.2.2.2.2.2.2

private theorem prepared (d : Fin 16) (s : MachineState) (r : BaseRegs s) (pc : s.pc=wordPC (start d.val)) :
    PassEntry d.val (count d.val) (groups d.val) (seq s (cmds d.val)) := by
  have reg:=setup_post d s r
  have pos := (geometry d).2.2.2.2.1
  refine ⟨reg.toBaseRegs,?_,fun _ => reg⟩
  rw [seq_pc,pc,ite_eq_right (by omega),setup_len,head,wordPC,wordPC,←BitVec.ofNat_add]
  apply congrArg;omega

theorem level_run (d : Fin 16) (s : MachineState) (r : BaseRegs s) (pc : s.pc=wordPC (start d.val)) :
    Runs Group.img s (levelTrace d.val s) (levelSteps d.val) (count d.val) := by
  have gm:=geometry d
  have ec := gm.2.2.2.2.2.2.1
  let t:=seq s (cmds d.val)
  have a:=Straight.run Group.img s (cmds d.val) (pc ▸ setup_listed d)
  have b:=passes_run d (count d.val) (groups d.val) t (by omega) (by rw [←ec];omega) (Or.inr (by rw [←ec];omega)) (prepared d s r pc)
  have combined := compose (next:=passes d.val (count d.val) (groups d.val)) a (by
    intro t' hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t';exact b)
  simpa only [levelTrace,levelSteps,pure_bind,Nat.zero_add,←ec] using combined

theorem level_post (d : Fin 16) (s t : MachineState) (r : BaseRegs s) (pc : s.pc=wordPC (start d.val))
    (hit : t∈support (levelTrace d.val s)) : BaseRegs t ∧ t.pc=pcBefore d.val := by
  have ⟨c,p⟩:=passes_post d _ _ _ t (le_refl _) (prepared d s r pc) hit
  exact ⟨c,p.trans (exit_ref d)⟩

structure Retains (heap : Nat → BitVec 256) (before : Memory) (k : Nat) (s : MachineState) : Prop where
  nodes : ∀ j, 2^k≤j → j<131072 → nodeDigest s j=heap j
  high : ∀ w, unitFloor≤w → w<2^33 → memoryView s w=before w

theorem level_content (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (d : Fin 16) (s : MachineState) (r : BaseRegs s) (pc : s.pc=wordPC (start d.val))
    (data_ : Retains (QuartetCommit.physicalHeap o msg salts) before (d.val+1) s) :
    Retains (QuartetCommit.physicalHeap o msg salts) before d.val (fixedLevel o d.val s) := by
  let t := seq s (cmds d.val)
  have ec := (geometry d).2.2.2.2.2.2.1
  have next : 2^(d.val+1)=2*count d.val := by rw [Nat.pow_succ,Nat.mul_comm];rfl
  have m : LevelMem (QuartetCommit.physicalHeap o msg salts) before (count d.val) (count d.val) s := by
    refine ⟨?_,data_.high⟩
    intro j lo hi inside;exact data_.nodes j (by rw [next];omega) hi
  have res:=passes_content o msg salts before d (count d.val) (groups d.val) t (prepared d s r pc)
    (le_refl _) (le_refl _) (by rw [←ec];omega) (level_mem_congr (setup_readonly d s) m)
  rw [←ec,show count d.val+count d.val=2*count d.val by omega] at res
  exact ⟨fun j lo hi => res.nodes j lo hi (by omega),res.high⟩

def levels : Nat → MachineState → Trace
  | 0,s => pure s
  | k+1,s => levelTrace k s >>= levels k
def finalState (o : Oracle) : Nat → MachineState → MachineState
  | 0,s => s
  | k+1,s => finalState o k (fixedLevel o k s)
def stepTotal : Nat → Nat | 0 => 0 | k+1 => levelSteps k+stepTotal k
def callTotal : Nat → Nat | 0 => 0 | k+1 => count k+callTotal k

theorem totals : stepTotal 16=393322 ∧ callTotal 16=65535 := by decide +kernel

theorem run_all (k : Nat) (s : MachineState) (small : k≤16) (r : BaseRegs s) (pc : s.pc=pcBefore k) :
    Runs Group.img s (levels k s) (stepTotal k) (callTotal k) := by
  induction k generalizing s with
  | zero => simp [Runs,levels,stepTotal,callTotal,Execution.charge]
  | succ k ih =>
    have hp : s.pc=wordPC (start k) := by simpa [pcBefore] using pc
    apply compose (level_run ⟨k,by omega⟩ s r hp)
    intro t hit
    obtain ⟨rc,pt⟩ := level_post ⟨k,by omega⟩ s t r hp hit
    exact ih t (by omega) rc pt

theorem post_all (k : Nat) (s t : MachineState) (small : k≤16) (r : BaseRegs s) (pc : s.pc=pcBefore k)
    (hit : t∈support (levels k s)) : BaseRegs t ∧ t.pc=wordPC 261312 := by
  induction k generalizing s with
  | zero => simp only [levels,support_pure,Set.mem_singleton_iff] at hit;subst t;exact ⟨r,pc⟩
  | succ k ih =>
    rw [levels,mem_support_bind_iff] at hit
    obtain ⟨u,one,tail⟩:=hit
    have ⟨rc,pt⟩ := level_post ⟨k,by omega⟩ s u r (by simpa [pcBefore] using pc) one
    exact ih _ (by omega) rc pt tail

theorem counted_level (o : Oracle) (d : Fin 16) (s : MachineState) :
    o.run (levelTrace d.val s)=pure (fixedLevel o d.val s,count d.val) := by
  rw [levelTrace,counted_passes,←(geometry d).2.2.2.2.2.2.1];rfl

theorem counted_all (o : Oracle) (k : Nat) (s : MachineState) (hi : k≤16) :
    o.run (levels k s)=pure (finalState o k s,callTotal k) := by
  induction k generalizing s with
  | zero => exact oracle_run_pure ..
  | succ k ih =>
    rw [levels,oracle_run_bind,counted_level o ⟨k,by omega⟩ s,pure_bind]
    dsimp only;rw [ih _ (by omega),pure_bind];rfl

theorem content_all (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (k : Nat) (s : MachineState) (small : k≤16) (r : BaseRegs s) (pc : s.pc=pcBefore k)
    (content : Retains (QuartetCommit.physicalHeap o msg salts) before k s) :
    Retains (QuartetCommit.physicalHeap o msg salts) before 0 (finalState o k s) := by
  induction k generalizing s with
  | zero => exact content
  | succ k ih =>
    let d : Fin 16:=⟨k,by omega⟩
    have hp : s.pc=wordPC (start k) := by simpa [pcBefore] using pc
    have h : fixedLevel o k s∈support (levelTrace k s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (fixedLevel o k s,count k)
      change (_,_)∈support (o.run (levelTrace k s));rw [counted_level o d];simp [d]
    obtain ⟨regs,pt⟩:=level_post d s _ r hp h
    exact ih _ (by omega) regs pt (level_content o msg salts before d s r hp content)

end CommitGolfCandidate.W64.Upper
