import CommitGolfCandidate.C20E.CapNode
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open C19B.Op (Marks lvl lvl_lt)
set_option maxHeartbeats 2500000

theorem node_height {n : Nat} (pos : 0 < n) (hi : n < 256) : ∃ d < 8, lvl (d+1) n := by
  by_cases h : 128 ≤ n
  · exact ⟨0,by decide,by norm_num [lvl];omega⟩
  by_cases h : 64 ≤ n
  · exact ⟨1,by decide,by norm_num [lvl];omega⟩
  by_cases h : 32 ≤ n
  · exact ⟨2,by decide,by norm_num [lvl];omega⟩
  by_cases h : 16 ≤ n
  · exact ⟨3,by decide,by norm_num [lvl];omega⟩
  by_cases h : 8 ≤ n
  · exact ⟨4,by decide,by norm_num [lvl];omega⟩
  by_cases h : 4 ≤ n
  · exact ⟨5,by decide,by norm_num [lvl];omega⟩
  by_cases h : 2 ≤ n
  · exact ⟨6,by decide,by norm_num [lvl];omega⟩
  exact ⟨7,by decide,by norm_num [lvl];omega⟩

theorem capBranch (o : Oracle) {s : MachineState} {n : Nat} (pc : At 5277 s)
    (h : CapRegs s n) (hi : n < 256) :
    ∃ t, Reach o s t [] ∧ At (if C19B.Op.flag s n=0 then 5287 else 5279) t ∧
      CapRegs t n ∧ t.mem=s.mem := by
  let l := [Instr.LBU .x1 .x26 1024]
  have ok : linearOK s l := by sym [l,h.x26]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5277 l = true by decide +kernel) ok
  let u := seq s l
  have x1 : u.getReg .x1 = (C19B.Op.flag s n).zeroExtend 64 := by
    unfold u C19B.Op.flag C19B.mb;sym [l,h.x26,Nat.add_comm n 1024]
  have op : instr 5278 = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4*9))) := by decide +kernel
  obtain ⟨t,rt,at',G,M,_⟩ := beq_to (o := o) 9 (show At 5278 u from a) op
    (by decide) (by decide) (by decide)
  refine ⟨t,r.trans rt,?_,⟨(G .x5).trans h.x5,(G .x8).trans h.x8,(G .x9).trans h.x9,
    (G .x11).trans h.x11,(G .x13).trans h.x13,(G .x26).trans h.x26⟩,show t.mem=u.mem from funext M⟩
  by_cases z : C19B.Op.flag s n=0
  · rw [ite_eq_left z]
    rw [ite_eq_left (show u.getReg .x1 = u.getReg .x0 by rw [x1,z];rfl)] at at'
    exact at'
  · rw [ite_eq_right z]
    rw [ite_eq_right (show u.getReg .x1 ≠ u.getReg .x0 by rw [x1];exact zext_ne z)] at at'
    exact at'

structure CapState (o : Oracle) (d : DigestTape) (p : Positions) (s : MachineState) (n : Nat) : Prop where
  regs : CapRegs s n
  lock : Locked (gradedHeap o.compression d) p s
  ready : Ready (gradedHeap o.compression d) (sortedGroups p) s n

theorem cap_body (o : Oracle) {s : MachineState} {n : Nat} {d : DigestTape} {p : Positions}
    (pc : At 5277 s) (h : CapState o d p s n) (pos : 0 < n) (hi : n < 256) :
    ∃ t L, Reach o s t L ∧ At 5287 t ∧ CapRegs t n ∧
      Locked (gradedHeap o.compression d) p t ∧
      Ready (gradedHeap o.compression d) (sortedGroups p) t (n-1) := by
  obtain ⟨u,r,a,g,m⟩ := capBranch o pc h.regs hi
  let f := gradedHeap o.compression d
  by_cases zero : C19B.Op.flag s n = 0
  · rw [ite_eq_left zero] at a
    refine ⟨u,[],r,a,g,h.lock.move (fun _ _ _ => ?_) (fun _ _ _ => ?_),⟨?_,?_⟩⟩
    · unfold MachineState.getByte MachineState.getMem;rw [m]
    · unfold MachineState.getByte MachineState.getMem;rw [m]
    · exact fun k hk => (nw_of_mem m _ _).trans (h.ready.supplied k hk)
    · intro e k he b lt hit
      by_cases eq : n=k
      · subst k
        rw [h.lock.marks _ _ he b,hit] at zero;contradiction
      exact (nw_of_mem m _ _).trans (h.ready.computed e k he b (by omega) hit)
  · rw [ite_eq_right zero] at a
    obtain ⟨e,he,b⟩ := node_height pos hi
    have marked : capIsMarked (sortedGroups p) n (e+1) = true := by
      rw [h.lock.marks _ _ he b] at zero
      cases eq : capIsMarked (sortedGroups p) n (e+1)
      · rw [eq] at zero;contradiction
      · rfl
    obtain ⟨l,r'⟩ := h.ready.children he b marked
    obtain ⟨t,L,run,at',regs,val,M⟩ := capWrite o a g hi
    have here : Stored f t n := by
      unfold Stored;rw [val,cin_of_mem m];exact cap_parent pos hi l r'
    have update (k : Nat) (lim : k < 512) (old : Stored f s k) : Stored f t k := by
      by_cases eq : k=n
      · rw [eq];exact here
      apply Eq.trans _ old
      apply nw_congr
      intro j hj
      rw [M,show u.getMem (bv (addr k+8*j))=s.getMem (bv (addr k+8*j)) from congrFun m _] <;>
        unfold addr <;> omega
    have far (x : Nat) (hx : x < 1536 ∨ 4294971392 ≤ x) (lt : x < 4294971424) :
        t.getByte (bv x) = s.getByte (bv x) := by
      apply byte_move (by omega)
      exact (M _ (by omega) (by omega) (by unfold addr;omega)).trans (congrFun m _)
    refine ⟨t,_,r.trans run,at',regs,h.lock.move (fun x _ hx => far x (.inl hx) (by omega))
        (fun x lo hi => far x (.inr lo) hi),⟨?_,?_⟩⟩
    · intro k hk
      exact update k (frontier_range _ 8 1 le_rfl (by decide) _ hk).2 (h.ready.supplied k hk)
    · intro j k hj b' lt hit
      by_cases eq : k=n
      · rw [eq];exact here
      exact update k (lvl_lt b') (h.ready.computed j k hj b' (by omega) hit)

end C20E
