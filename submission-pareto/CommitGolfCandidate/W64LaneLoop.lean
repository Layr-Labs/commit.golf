import CommitGolfCandidate.W64GroupProgram

namespace CommitGolfCandidate.W64.Group
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Slots Pointers Seg Node
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 750000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

abbrev W64word (n : Nat) : Word := BitVec.ofNat 64 n

private theorem lead_rebase (g : Nat) :
    wordAddress (treeWord (g+1))+lead=wordAddress (treeWord g) := by
  unfold wordAddress lead
  rw [show 8*treeWord (g+1)=8*treeWord g+32 by unfold treeWord;omega,BitVec.ofNat_add,BitVec.add_assoc]
  rw [show BitVec.ofNat 64 32+BitVec.ofNat 64 (2^64-32)=0#64 by decide,BitVec.add_zero]

private theorem reply_move (g l : Nat) (lo : 65536≤g) :
    wordAddress (replyStart g)+W64word (replyBias l)+(if GroupCode.bump l=0 then 0 else 262144) =
      wordAddress (replyStart (g+1))+W64word (replyBias (l+1)) := by
  have addr : 8*replyStart (g+1)=8*replyStart g+65536 := by
    unfold replyStart unitBase unitFirst cellFirst unitStride;omega
  unfold wordAddress
  rw [addr,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]
  apply congrArg (BitVec.ofNat 64 (8*replyStart g) + ·)
  unfold replyBias GroupCode.bump
  rcases (show l%4=0 ∨ l%4=1 ∨ l%4=2 ∨ l%4=3 by omega) with h|h|h|h
  · rw [h,show (l+1)%4=1 by omega];decide
  · rw [h,show (l+1)%4=2 by omega];decide
  · rw [h,show (l+1)%4=3 by omega];decide
  · rw [h,show (l+1)%4=0 by omega];decide

theorem next_entry (g l : Nat) (s t : MachineState) (lo : 65536≤g) (r : Entry s g l none)
    (stride : s.getReg .x16=262144) (p : Post g l s t) (_valid : l<64) : Entry t (g+1) (l+1) none := by
  have keep (q : Reg) (x : Reg.x10≠q := by decide) (y : Reg.x12≠q := by decide) (z : Reg.x14≠q := by decide) :=
    p.regs q x y z
  constructor
  · intro q v hv
    by_cases ptr : q=.x12
    · subst q
      simp only [table,Option.some.injEq] at hv
      subst v
      change t.getReg .x12=wordAddress (treeWord (g+1))+lead
      rw [p.root,lead_rebase]
    by_cases rep : q=.x14
    · subst q
      simp only [table,Option.some.injEq] at hv
      subst v
      change t.getReg .x14=wordAddress (replyStart (g+1))+W64word (replyBias (l+1))
      have old : s.getReg .x14=wordAddress (replyStart g)+W64word (replyBias l) :=
        r.pointers .x14 ⟨.reply,W64word (replyBias l)⟩ rfl
      rw [p.reply,stride,old,reply_move g l lo]
    have num : v.base=.num := by
      cases q <;> first | contradiction | (simp only [table,Option.bind_none,Option.map_none,Option.some.injEq,reduceCtorEq] at hv;subst v;rfl)
    have prev : table l none q=some v := by cases q <;> first | contradiction | exact hv
    have a : Reg.x10≠q := by intro e;subst q;simp [table] at hv
    exact (p.regs q a (Ne.symm ptr) (Ne.symm rep)).trans ((r.pointers q v prev).trans (by simp [Ptr.value,num]))
  · exact (keep .x5).trans r.sel
  · exact (keep .x11).trans r.width
  · exact (keep .x13).trans r.kind
  · exact (keep .x1).trans r.mask
  · have low := r.low
    rw [p.reply,stride]
    split
    · rw [BitVec.toNat_add,show (0 : Word).toNat=0 by decide]; omega
    · rw [BitVec.toNat_add,show (262144 : Word).toNat=262144 by decide]; omega

def laneTrace (g l : Nat) (k : Nat) (s : MachineState) : Trace := match k with
  | 0 => pure s
  | n+1 => groupTrace g l s >>= laneTrace (g+1) (l+1) n

def laneEnd (o : Oracle) (g l : Nat) (k : Nat) (s : MachineState) : MachineState := match k with
  | 0 => s
  | n+1 => laneEnd o (g+1) (l+1) n (endState o g l s)

theorem counted (o : Oracle) (g l k : Nat) (s : MachineState) :
    o.run (laneTrace g l k s)=pure (laneEnd o g l k s,63*k) := by
  induction k generalizing g l s with
  | zero => exact oracle_run_pure ..
  | succ k ih =>
    rw [laneTrace,oracle_run_bind,fixed_group,pure_bind]
    dsimp only;rw [ih,pure_bind]
    apply congrArg Pure.pure
    change (_,63+63*k)=(laneEnd o (g+1) (l+1) k (endState o g l s),63*(k+1))
    rw [show 63*(k+1)=63+63*k by omega]

/-- Count shifted four-lane boundaries in the half-open range of lanes. -/
def laneSteps (l k : Nat) := 196*k+(l+k+1)/4-(l+1)/4

private theorem laneSteps_succ (l k : Nat) :
    laneSteps l (k+1)=GroupCode.width l+laneSteps (l+1) k := by
  unfold laneSteps GroupCode.width GroupCode.bump
  split_ifs <;> omega

structure ManyPost (g l k : Nat) (s t : MachineState) : Prop where
  pc : t.pc=s.pc+W64word (4*laneSteps l k)
  regs : ∀ r : Reg, Reg.x10≠r → Reg.x12≠r → Reg.x14≠r → t.getReg r=s.getReg r
  outside : ∀ a n, a+n≤2^64 → (∀ j<k, Apart (g+j) (l+j) a n) → readBuffer t a n=readBuffer s a n
  entry : Entry t (g+k) (l+k) none

theorem lane_post (g l k : Nat) (s t : MachineState) (lo : 65536≤g) (hi : g+k≤131072)
    (bound : l+k≤64) (r : Entry s g l none) (stride : s.getReg .x16=262144)
    (hit : t∈support (laneTrace g l k s)) : ManyPost g l k s t := by
  induction k generalizing g l s with
  | zero =>
    simp only [laneTrace,support_pure,Set.mem_singleton_iff] at hit
    subst t;exact ⟨by simp [W64word,laneSteps],fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,r⟩
  | succ k ih =>
    rw [laneTrace,mem_support_bind_iff] at hit
    obtain ⟨u,one,more⟩:=hit
    have p := group_post g ⟨l,by omega⟩ s u (by omega) r one
    have q := ih (g+1) (l+1) u (by omega) (by omega) (by omega) (next_entry _ _ _ _ lo r stride p (by omega))
      ((p.regs .x16 (by decide) (by decide) (by decide)).trans stride) more
    constructor
    · rw [q.pc,p.pc,laneSteps_succ,Nat.mul_add]
      unfold W64word
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    · intro rr a b c;exact (q.regs rr a b c).trans (p.regs rr a b c)
    · intro a n fit apart
      exact (q.outside _ _ fit (by
        intro j hj;rw [show g+1+j=g+(j+1) by omega,show l+1+j=l+(j+1) by omega]
        exact apart _ (by omega))).trans (p.outside _ _ fit (apart 0 (by omega)))
    · simpa only [show g+1+k=g+(k+1) by omega,show l+1+k=l+(k+1) by omega] using q.entry

theorem lane_run_copy (c : Fin 4) (g l k : Nat) (s : MachineState) (lo : 65536≤g) (hi : g+k≤131072)
    (bound : l+k≤64) (r : Entry s g l none) (stride : s.getReg .x16=262144)
    (pc : s.pc=wordPC (GroupCode.startWordCopy c.val l)) :
    Runs img s (laneTrace g l k s) (laneSteps l k) (63*k) := by
  induction k generalizing g l s with
  | zero => simp [Runs,laneTrace,laneSteps,Execution.charge]
  | succ k ih =>
    rw [laneSteps_succ,show 63*(k+1)=63+63*k by omega,laneTrace]
    apply compose (execute_group_copy c g ⟨l,by omega⟩ s (by omega) r pc)
    intro u hit
    have post := group_post g ⟨l,by omega⟩ s u (by omega) r hit
    apply ih _ _ _ (by omega) (by omega) (by omega) (next_entry _ _ _ _ lo r stride post (by omega))
      ((post.regs .x16 (by decide) (by decide) (by decide)).trans stride)
    rw [post.pc,pc]
    change BitVec.ofNat 64 _ + BitVec.ofNat 64 (4*GroupCode.width l) = BitVec.ofNat 64 _
    rw [←BitVec.ofNat_add];apply congrArg;unfold GroupCode.startWordCopy GroupCode.width GroupCode.bump; split_ifs <;> omega

theorem lane_run (g l k : Nat) (s : MachineState) (lo : 65536≤g) (hi : g+k≤131072)
    (bound : l+k≤64) (r : Entry s g l none) (stride : s.getReg .x16=262144) (pc : s.pc=wordPC (GroupCode.startWord l)) :
    Runs img s (laneTrace g l k s) (laneSteps l k) (63*k) :=
  lane_run_copy ⟨0,by decide⟩ g l k s lo hi bound r stride pc

end CommitGolfCandidate.W64.Group
