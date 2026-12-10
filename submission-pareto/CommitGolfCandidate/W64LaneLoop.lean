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

private theorem arena_rebase (g l : Nat) :
    wordAddress (treeWord (g+1))+(1024- W64word (32*(l+1))) =
      wordAddress (treeWord g)+(1024-W64word (32*l)) := by
  unfold W64word wordAddress
  rw [show 8*treeWord (g+1)=8*treeWord g+32 by unfold treeWord;omega,
    show 32*(l+1)=32*l+32 by omega]
  simp only [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8*treeWord g)=a
  generalize BitVec.ofNat 64 (32*l)=b
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    _ = (a + (1024 + -b)) + (32#64 + -(32#64)) := by ac_rfl
    _ = _ := by rw [BitVec.add_right_neg, BitVec.add_zero]

private theorem reply_move (g : Nat) (lo : 65536≤g) :
    wordAddress (replyStart g)+30720+65536=wordAddress (replyStart (g+1))+30720 := by
  change W64word (8*replyStart g)+W64word 30720+W64word 65536 =
    W64word (8*replyStart (g+1))+W64word 30720
  unfold W64word
  rw [←BitVec.ofNat_add,←BitVec.ofNat_add,←BitVec.ofNat_add]
  apply congrArg;unfold replyStart unitBase unitFirst cellFirst unitStride;omega

theorem next_entry (g l : Nat) (s t : MachineState) (lo : 65536≤g) (r : Entry s g l none)
    (stride : s.getReg .x16=65536) (p : Post g s t) : Entry t (g+1) (l+1) none := by
  have keep (q : Reg) (x : Reg.x10≠q := by decide) (y : Reg.x12≠q := by decide) (z : Reg.x14≠q := by decide) :=
    p.regs q x y z
  constructor
  · intro q v hv
    by_cases ptr : q=.x17
    · subst q
      simp only [table,Option.some.injEq] at hv
      subst v
      change t.getReg .x17=wordAddress (treeWord (g+1))+(1024-W64word (32*(l+1)))
      rw [keep .x17,arena_rebase]
      exact r.pointers .x17 ⟨.arena,1024-W64word (32*l)⟩ rfl
    by_cases rep : q=.x14
    · subst q
      simp only [table,Option.some.injEq] at hv
      subst v
      change t.getReg .x14=wordAddress (replyStart (g+1))+30720
      have old : s.getReg .x14=wordAddress (replyStart g)+30720 := r.pointers .x14 ⟨.reply,30720⟩ rfl
      rw [p.reply,stride,old,reply_move _ lo]
    have num : v.base=.num := by
      cases q <;> first | contradiction | (simp only [table,Option.bind_none,Option.map_none,Option.some.injEq,reduceCtorEq] at hv;subst v;rfl)
    have prev : table l none q=some v := by cases q <;> first | contradiction | exact hv
    have a : Reg.x10≠q := by intro e;subst q;simp [table] at hv
    have b : Reg.x12≠q := by intro e;subst q;simp [table] at hv
    exact (p.regs q a b (Ne.symm rep)).trans ((r.pointers q v prev).trans (by simp [Ptr.value,num]))
  · exact (keep .x5).trans r.sel
  · exact (keep .x11).trans r.width
  · exact (keep .x13).trans r.kind
  · exact (keep .x1).trans r.mask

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

structure ManyPost (g k : Nat) (s t : MachineState) : Prop where
  pc : t.pc=s.pc+W64word (788*k)
  regs : ∀ r : Reg, Reg.x10≠r → Reg.x12≠r → Reg.x14≠r → t.getReg r=s.getReg r
  outside : ∀ a n, a+n≤2^64 → (a+n≤8*treeWord g ∨ 8*treeWord (g+k+17)≤a) → readBuffer t a n=readBuffer s a n

theorem lane_post (g l k : Nat) (s t : MachineState) (lo : 65536≤g) (hi : g+k≤131072)
    (bound : l+k≤64) (r : Entry s g l none) (stride : s.getReg .x16=65536)
    (hit : t∈support (laneTrace g l k s)) : ManyPost g k s t := by
  induction k generalizing g l s with
  | zero =>
    simp only [laneTrace,support_pure,Set.mem_singleton_iff] at hit
    subst t;exact ⟨by simp [W64word],fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  | succ k ih =>
    rw [laneTrace,mem_support_bind_iff] at hit
    obtain ⟨u,one,more⟩:=hit
    have p := group_post g ⟨l,by omega⟩ s u (by omega) r one
    have q := ih (g+1) (l+1) u (by omega) (by omega) (by omega) (next_entry _ _ _ _ lo r stride p)
      ((p.regs .x16 (by decide) (by decide) (by decide)).trans stride) more
    constructor
    · rw [q.pc,p.pc,show 788*(k+1)=788+788*k by omega]
      unfold W64word;rw [BitVec.ofNat_add,BitVec.add_assoc];rfl
    · intro rr a b c;exact (q.regs rr a b c).trans (p.regs rr a b c)
    · intro a n fit apart
      exact (q.outside _ _ fit (by unfold treeWord at *;omega)).trans
        (p.outside _ _ fit (by unfold treeWord at *;omega))

theorem lane_run (g l k : Nat) (s : MachineState) (lo : 65536≤g) (hi : g+k≤131072)
    (bound : l+k≤64) (r : Entry s g l none) (stride : s.getReg .x16=65536) (pc : s.pc=wordPC (GroupCode.startWord l)) :
    Runs img s (laneTrace g l k s) (197*k) (63*k) := by
  induction k generalizing g l s with
  | zero => simp [Runs,laneTrace,Execution.charge]
  | succ k ih =>
    rw [show 197*(k+1)=197+197*k by omega,show 63*(k+1)=63+63*k by omega,laneTrace]
    apply compose (execute_group g ⟨l,by omega⟩ s (by omega) r pc)
    intro u hit
    have post := group_post g ⟨l,by omega⟩ s u (by omega) r hit
    apply ih _ _ _ (by omega) (by omega) (by omega) (next_entry _ _ _ _ lo r stride post)
      ((post.regs .x16 (by decide) (by decide) (by decide)).trans stride)
    rw [post.pc,pc]
    change BitVec.ofNat 64 _ + BitVec.ofNat 64 788 = BitVec.ofNat 64 _
    rw [←BitVec.ofNat_add];apply congrArg;unfold GroupCode.startWord;omega

end CommitGolfCandidate.W64.Group
