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

theorem node_height {n : Nat} (pos : 0 < n) (hi : n < 256) : ∃ d < 9, lvl (d+1) n := by
  by_cases h : 128 ≤ n
  · exact ⟨1,by decide,by norm_num [lvl];omega⟩
  by_cases h : 64 ≤ n
  · exact ⟨2,by decide,by norm_num [lvl];omega⟩
  by_cases h : 32 ≤ n
  · exact ⟨3,by decide,by norm_num [lvl];omega⟩
  by_cases h : 16 ≤ n
  · exact ⟨4,by decide,by norm_num [lvl];omega⟩
  by_cases h : 8 ≤ n
  · exact ⟨5,by decide,by norm_num [lvl];omega⟩
  by_cases h : 4 ≤ n
  · exact ⟨6,by decide,by norm_num [lvl];omega⟩
  by_cases h : 2 ≤ n
  · exact ⟨7,by decide,by norm_num [lvl];omega⟩
  exact ⟨8,by decide,by norm_num [lvl];omega⟩

theorem capBranch (o : Oracle) {s : MachineState} {n : Nat} (pc : At 5281 s)
    (h : CapRegs s n) (hi : n < 256) :
    ∃ t, Reach o s t [] ∧ At (if C19B.Op.flag s n=0 then 5291 else 5283) t ∧
      CapRegs t n ∧ t.mem=s.mem := by
  let l := [Instr.LBU .x1 .x26 1024]
  have ok : linearOK s l := by sym [l,h.x26]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5281 l = true by decide +kernel) ok
  let u := seq s l
  have x1 : u.getReg .x1 = (C19B.Op.flag s n).zeroExtend 64 := by
    unfold u C19B.Op.flag C19B.mb;sym [l,h.x26,Nat.add_comm n 1024]
  have op : instr 5282 = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4*9))) := by decide +kernel
  obtain ⟨t,rt,at',G,M,_⟩ := beq_to (o := o) 9 (show At 5282 u from a) op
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
    (pc : At 5281 s) (h : CapState o d p s n) (pos : 0 < n) (hi : n < 256) :
    ∃ t L, Reach o s t L ∧ At 5291 t ∧ CapRegs t n ∧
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
    have update (k : Nat) (lim : k < 1024) (old : Stored f s k) : Stored f t k := by
      by_cases eq : k=n
      · rw [eq];exact here
      apply Eq.trans _ old
      apply nw_congr
      intro j hj
      rw [M,show u.getMem (bv (addr k+8*j))=s.getMem (bv (addr k+8*j)) from congrFun m _] <;>
        unfold addr <;> omega
    have far (x : Nat) (hx : x < 2048 ∨ 4294971392 ≤ x) (lt : x < 4294971424) :
        t.getByte (bv x) = s.getByte (bv x) := by
      apply byte_move (by omega)
      exact (M _ (by omega) (by omega) (by unfold addr;omega)).trans (congrFun m _)
    refine ⟨t,_,r.trans run,at',regs,h.lock.move (fun x _ hx => far x (.inl hx) (by omega))
        (fun x lo hi => far x (.inr lo) hi),⟨?_,?_⟩⟩
    · intro k hk
      exact update k (frontier_range _ 9 1 le_rfl (by decide) _ hk).2 (h.ready.supplied k hk)
    · intro j k hj b' lt hit
      by_cases eq : k=n
      · rw [eq];exact here
      exact update k (lvl_lt b') (h.ready.computed j k hj b' (by omega) hit)

theorem capBranchA (o : Oracle) {s : MachineState} {n : Nat} (pc : At 14287 s)
    (h : CapRegs s n) (hi : n < 512) :
    ∃ t, Reach o s t [] ∧ At (if C19B.Op.flag s n=0 then 14345 else 14289) t ∧
      CapRegs t n ∧ t.mem=s.mem := by
  let l := [Instr.LBU .x1 .x26 1024]
  have ok : linearOK s l := by sym [l,h.x26]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 14287 l = true by decide +kernel) ok
  let u := seq s l
  have x1 : u.getReg .x1 = (C19B.Op.flag s n).zeroExtend 64 := by
    unfold u C19B.Op.flag C19B.mb;sym [l,h.x26,Nat.add_comm n 1024]
  have op : instr 14288 = some (.BEQ .x1 .x0 (BitVec.ofNat 13 (4*57))) := by decide +kernel
  obtain ⟨t,rt,at',G,M,_⟩ := beq_to (o := o) 57 (show At 14288 u from a) op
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

theorem cap_bodyA (o : Oracle) {s : MachineState} {n : Nat} {d : DigestTape} {p : Positions}
    (pc : At 14287 s) (h : CapState o d p s n) (pad : PadOK s) (lo : 256 ≤ n) (hi : n < 512) :
    ∃ t L, Reach o s t L ∧ At 14345 t ∧ CapRegs t n ∧ PadOK t ∧
      Locked (gradedHeap o.compression d) p t ∧
      Ready (gradedHeap o.compression d) (sortedGroups p) t (n-1) := by
  obtain ⟨u,r,a,g,m⟩ := capBranchA o pc h.regs hi
  let f := gradedHeap o.compression d
  have upad : PadOK u :=
    ⟨by rw [show u.getMem (bv 160) = s.getMem (bv 160) from congrFun m _]; exact pad.1,
     by rw [show u.getMem (bv 168) = s.getMem (bv 168) from congrFun m _]; exact pad.2.1,
     by rw [show u.getMem (bv 176) = s.getMem (bv 176) from congrFun m _]; exact pad.2.2.1,
     by rw [show u.getMem (bv 184) = s.getMem (bv 184) from congrFun m _]; exact pad.2.2.2⟩
  by_cases zero : C19B.Op.flag s n = 0
  · rw [ite_eq_left zero] at a
    refine ⟨u,[],r,a,g,upad,h.lock.move (fun _ _ _ => ?_) (fun _ _ _ => ?_),⟨?_,?_⟩⟩
    · unfold MachineState.getByte MachineState.getMem;rw [m]
    · unfold MachineState.getByte MachineState.getMem;rw [m]
    · exact fun k hk => (nw_of_mem m _ _).trans (h.ready.supplied k hk)
    · intro e k he b lt hit
      by_cases eq : n=k
      · subst k
        have he1 : e = 1 := by
          unfold lvl at b
          interval_cases e <;> norm_num at b ⊢ <;> omega
        subst he1
        rw [h.lock.marks 1 n (by decide) b,hit] at zero;contradiction
      exact (nw_of_mem m _ _).trans (h.ready.computed e k he b (by omega) hit)
  · rw [ite_eq_right zero] at a
    have b : lvl 1 n := by norm_num [lvl]; omega
    have marked : capIsMarked (sortedGroups p) n 1 = true := by
      rw [h.lock.marks 1 n (by decide) b] at zero
      cases eq : capIsMarked (sortedGroups p) n 1
      · rw [eq] at zero;contradiction
      · rfl
    obtain ⟨l,r'⟩ := h.ready.children (d := 0) (by decide) b marked
    have hY : w2Bound (nw u (addr (2*n+1)) 4) 46 := by
      rw [nw_of_mem m, r']
      have hb := cap_stored o.compression d (2*n+1) (by omega) (by omega)
      have hw : capWidth (2*n+1) = 230 := by unfold capWidth; rw [ite_eq_left (by omega)]
      rw [hw] at hb
      exact w2Bound_mono hb (by decide)
    obtain ⟨K,t,L,hK,run,_,at',regs,tpad,val,M⟩ := capWriteA o a g lo hi upad hY
    have here : Stored f t n := by
      unfold Stored
      rw [val]
      have hidx : hardIndex ((2*n)/2) = ⟨7, by decide⟩ := by
        rw [Nat.mul_div_right _ (by decide)]
        unfold hardIndex
        rw [ite_eq_left hi]; rfl
      have hkey : K.toNat = oriented (2*n) (f (2*n)).toNat (f ((2*n) ^^^ 1)).toNat + 2^432 * (7 + 10) := by
        have hxor : (2*n) ^^^ 1 = 2*n + 1 := by
          rw [Nat.xor_one_of_even ⟨n, by omega⟩]
        rw [hK, nw_of_mem m, nw_of_mem m, l, r', hxor, oriented, ite_eq_left (by omega)]
        ring
      have hp := hard_parent o.compression d (2*n) ⟨7, by decide⟩ (by omega) hidx K hkey
      rw [Nat.mul_div_right _ (by decide)] at hp
      exact hp.symm
    have update (k : Nat) (lim : k < 1024) (old : Stored f s k) : Stored f t k := by
      by_cases eq : k=n
      · rw [eq];exact here
      apply Eq.trans _ old
      apply nw_congr
      intro j hj
      rw [M,show u.getMem (bv (addr k+8*j))=s.getMem (bv (addr k+8*j)) from congrFun m _] <;>
        unfold addr <;> omega
    have far (x : Nat) (hx : (1024 ≤ x ∧ x < 2048) ∨ 4294971392 ≤ x) (lt : x < 4294971424) :
        t.getByte (bv x) = s.getByte (bv x) := by
      apply byte_move (by omega)
      exact (M _ (by omega) (by omega) (by omega) (by unfold addr;omega)).trans (congrFun m _)
    refine ⟨t,_,r.trans run,at',regs,tpad,h.lock.move (fun x lo' hx => far x (.inl ⟨lo', hx⟩) (by omega))
        (fun x lo' hi' => far x (.inr lo') hi'),⟨?_,?_⟩⟩
    · intro k hk
      exact update k (frontier_range _ 9 1 le_rfl (by decide) _ hk).2 (h.ready.supplied k hk)
    · intro j k hj b' lt hit
      by_cases eq : k=n
      · rw [eq];exact here
      exact update k (lvl_lt b') (h.ready.computed j k hj b' (by omega) hit)

end C20E
