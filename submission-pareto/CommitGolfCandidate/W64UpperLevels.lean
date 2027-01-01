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

def levelTrace (d : Nat) (s : MachineState) := passes d (2*count d-1) (groups d) (seq s (cmds d))
def fixedLevel (o : Oracle) (d : Nat) (s : MachineState) := fixedPasses o d (2*count d-1) (groups d) (seq s (cmds d))
def levelSteps (d : Nat) := (cmds d).length+passSteps d (groups d)
def pcBefore (k : Nat) := wordPC (if k=0 then 261252 else start (k-1))

private theorem exit_ref (d : Fin 16) : wordPC (exitWord d.val)=pcBefore d.val :=
  congrArg wordPC (geometry d).2.2.2.2.2.2.2.2.2

private theorem prepared (d : Fin 16) (s : MachineState) (r : BaseRegs s) (cur : Cursor s (2*count d.val-1))
    (pc : s.pc=wordPC (start d.val)) :
    PassEntry d.val (2*count d.val-1) (groups d.val) (seq s (cmds d.val)) := by
  have reg:=setup_post d s r cur
  have pos := (geometry d).2.2.2.2.1
  refine ⟨reg.toBaseRegs,?_,reg.cursor,fun _ => reg⟩
  rw [seq_pc,pc,ite_eq_right (by omega),setup_len,head,wordPC,wordPC,←BitVec.ofNat_add]
  apply congrArg;omega

private theorem level_inv (d : Fin 16) : 2*count d.val-1+1=count d.val+groups d.val*width d.val := by
  have gm := geometry d
  have ec := gm.2.2.2.2.2.2.1
  have hc := gm.1
  omega

theorem level_run (d : Fin 16) (hu : d.val = 15 ∨ d.val ≤ 7) (s : MachineState) (r : BaseRegs s) (cur : Cursor s (2*count d.val-1))
    (pc : s.pc=wordPC (start d.val)) :
    Runs Group.img s (levelTrace d.val s) (levelSteps d.val) (count d.val) := by
  have gm:=geometry d
  have ec := gm.2.2.2.2.2.2.1
  let t:=seq s (cmds d.val)
  have a:=Straight.run Group.img s (cmds d.val) (pc ▸ setup_listed d hu)
  have b:=passes_run d hu (2*count d.val-1) (groups d.val) t (le_refl _) (level_inv d) (prepared d s r cur pc)
  have combined := compose (next:=passes d.val (2*count d.val-1) (groups d.val)) a (by
    intro t' hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t';exact b)
  simpa only [levelTrace,levelSteps,pure_bind,Nat.zero_add,←ec] using combined

theorem level_post (d : Fin 16) (s t : MachineState) (r : BaseRegs s) (cur : Cursor s (2*count d.val-1))
    (pc : s.pc=wordPC (start d.val))
    (hit : t∈support (levelTrace d.val s)) : BaseRegs t ∧ Cursor t (count d.val-1) ∧ t.pc=pcBefore d.val := by
  have ⟨c,cu,p⟩:=passes_post d _ _ _ t (le_refl _) (level_inv d) (prepared d s r cur pc) hit
  exact ⟨c,cu,p.trans (exit_ref d)⟩

structure Retains (heap : Nat → BitVec 256) (before : Memory) (k : Nat) (s : MachineState) : Prop where
  nodes : ∀ j, 2^k≤j → j<131072 → nodeDigest s j=heap j
  high : ∀ w, 537133572≤w → w<2^33 → memoryView s w=before w

theorem level_content (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory)
    (d : Fin 16) (s : MachineState) (r : BaseRegs s) (cur : Cursor s (2*count d.val-1))
    (pc : s.pc=wordPC (start d.val))
    (data_ : Retains (QuartetCommit.physicalHeap o msg salts) before (d.val+1) s) :
    Retains (QuartetCommit.physicalHeap o msg salts) before d.val (fixedLevel o d.val s) := by
  let t := seq s (cmds d.val)
  have gm := geometry d
  have hc := gm.1
  have next : 2^(d.val+1)=2*count d.val := by rw [Nat.pow_succ,Nat.mul_comm];rfl
  have m : LevelMem (QuartetCommit.physicalHeap o msg salts) before (2*count d.val-1) s := by
    refine ⟨?_,data_.high⟩
    intro j lo hi;exact data_.nodes j (by rw [next];omega) hi
  have res:=passes_content o msg salts before d (2*count d.val-1) (groups d.val) t (prepared d s r cur pc)
    (le_refl _) (level_inv d) (level_mem_congr (setup_readonly d s) m)
  exact ⟨fun j lo hi => res.nodes j (by change 2^d.val≤j at lo;change count d.val-1<j;unfold count;omega) hi,res.high⟩

def levels : Nat → MachineState → Trace
  | 0,s => pure s
  | k+1,s => levelTrace k s >>= levels k
def finalState (o : Oracle) : Nat → MachineState → MachineState
  | 0,s => s
  | k+1,s => finalState o k (fixedLevel o k s)
def stepTotal : Nat → Nat | 0 => 0 | k+1 => levelSteps k+stepTotal k
def callTotal : Nat → Nat | 0 => 0 | k+1 => count k+callTotal k

theorem totals : stepTotal 16=393270 ∧ callTotal 16=65535 := by decide +kernel

private theorem cur_shift (k : Nat) (t : MachineState) (small : k+1≤16) (c : Cursor t (count k-1)) :
    0<k → Cursor t (2^k-1) := fun _ => c

private theorem cur_entry (k : Nat) (s : MachineState) (cur : 0<k+1 → Cursor s (2^(k+1)-1)) :
    Cursor s (2*count k-1) := by
  have e : 2^(k+1)=2*count k := by rw [Nat.pow_succ,Nat.mul_comm];rfl
  rw [←e];exact cur (by omega)

theorem run_all (k : Nat) (s : MachineState) (small : k≤8) (r : BaseRegs s) (cur : 0<k → Cursor s (2^k-1))
    (pc : s.pc=pcBefore k) :
    Runs Group.img s (levels k s) (stepTotal k) (callTotal k) := by
  induction k generalizing s with
  | zero => simp [Runs,levels,stepTotal,callTotal,Execution.charge]
  | succ k ih =>
    have hp : s.pc=wordPC (start k) := by simpa [pcBefore] using pc
    have ce := cur_entry k s cur
    apply compose (level_run ⟨k,by omega⟩ (Or.inr (by change k≤7; omega)) s r ce hp)
    intro t hit
    obtain ⟨rc,cu,pt⟩ := level_post ⟨k,by omega⟩ s t r ce hp hit
    exact ih t (by omega) rc (cur_shift k t (by omega) cu) pt

theorem post_all (k : Nat) (s t : MachineState) (small : k≤16) (r : BaseRegs s) (cur : 0<k → Cursor s (2^k-1))
    (pc : s.pc=pcBefore k)
    (hit : t∈support (levels k s)) : BaseRegs t ∧ t.pc=wordPC 261252 := by
  induction k generalizing s with
  | zero => simp only [levels,support_pure,Set.mem_singleton_iff] at hit;subst t;exact ⟨r,pc⟩
  | succ k ih =>
    rw [levels,mem_support_bind_iff] at hit
    obtain ⟨u,one,tail⟩:=hit
    have ce := cur_entry k s cur
    have ⟨rc,cu,pt⟩ := level_post ⟨k,by omega⟩ s u r ce (by simpa [pcBefore] using pc) one
    exact ih _ (by omega) rc (cur_shift k u small cu) pt tail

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
    (k : Nat) (s : MachineState) (small : k≤16) (r : BaseRegs s) (cur : 0<k → Cursor s (2^k-1))
    (pc : s.pc=pcBefore k)
    (content : Retains (QuartetCommit.physicalHeap o msg salts) before k s) :
    Retains (QuartetCommit.physicalHeap o msg salts) before 0 (finalState o k s) := by
  induction k generalizing s with
  | zero => exact content
  | succ k ih =>
    let d : Fin 16:=⟨k,by omega⟩
    have hp : s.pc=wordPC (start k) := by simpa [pcBefore] using pc
    have ce := cur_entry k s cur
    have h : fixedLevel o k s∈support (levelTrace k s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (fixedLevel o k s,count k)
      change (_,_)∈support (o.run (levelTrace k s));rw [counted_level o d];simp [d]
    obtain ⟨regs,cu,pt⟩:=level_post d s _ r ce hp h
    exact ih _ (by omega) regs (cur_shift k _ small cu) pt (level_content o msg salts before d s r ce hp content)

end CommitGolfCandidate.W64.Upper
