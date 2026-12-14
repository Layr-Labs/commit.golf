import CommitGolfCandidate.C20B.Queue

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


def capField (td : TD) (o : Oracle) (n : Nat) :=
  (capWidth n, nodes (sparse td) o.compression n)

theorem front_field (o : Oracle) {td : TD} {b len a n p r : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At p s) (h : Front td b len a fs (n::ns) s)
    (lo : 8192 ≤ a) (lim : a+2*(ns.length+1) ≤ 8448) (hn : n < 512)
    (src : s.getReg .x27 = bv (8589934592+32*n))
    (room : Room b (fs++[capField td o n])) (size : capWidth n = 192+r)
    (cov : covers p (field r) = true) (bd : p+21 ≤ 4919) :
    Reaches o s (fun t => At (p+21) t ∧ Front td b len a (fs++[capField td o n]) (n::ns) t) := by
  have hr : 0 < r ∧ r < 64 := by unfold capWidth at size; split at size <;> omega
  unfold capField at room ⊢
  rw [size] at room ⊢
  apply (emit o pc cov bd hr.1 hr.2 h.stream room src (by omega) (by unfold proofBase;omega)
    (h.stored.heap o.compression n (by omega))).imp
  rintro v ⟨pv,st,sv,keep⟩
  exact ⟨pv,h.stored.frame (fun z _ hi => keep z (by unfold proofBase;omega)),sv,
    st.x9.trans h.trap,st.x20.trans h.start,st.x21.trans h.last,st.x25.trans h.reported,
    h.data.move lo lim (fun z _ hi => keep z hi)⟩

theorem front_route (o : Oracle) {td : TD} {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4868 s) (h : Front td b len a fs (n::ns) s)
    (lo : 8192 ≤ a) (lim : a+2*(ns.length+1) ≤ 8448) (hn : n < 512)
    (key : (s.getReg .x26).toNat = n) (threshold : s.getReg .x1 = 256)
    (src : s.getReg .x27 = bv (8589934592+32*n))
    (room : Room b (fs++[capField td o n])) :
    Reaches o s (fun t => At 4912 t ∧ Front td b len a (fs++[capField td o n]) (n::ns) t) := by
  have cond : (s.getReg .x26).ult (s.getReg .x1) = true ↔ n < 256 := by
    rw [BitVec.ult_iff_toNat_lt,key,threshold];rfl
  by_cases lt : n < 256
  · let u := s.setPC (s.pc+signExtend13 92)
    have branch : FixedCut o s 1 1 0 (· = u) := fixedOrd (i := .BLTU .x26 .x1 92) pc rfl
      (by simp) (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,cond,lt,↓reduceIte,u])
    have pu : At 4891 u := pc_branch pc (signExtend13 92) rfl rfl
    refine branch.reaches.bind ?_
    rintro _ rfl
    exact front_field o pu (h.pc _) lo lim hn src room
      (by rw [capWidth,ite_eq_right (by omega : ¬256 ≤ n)]) internal (by decide)
  · let u := s.setPC (s.pc+4)
    have branch : FixedCut o s 1 1 0 (· = u) := fixedOrd (i := .BLTU .x26 .x1 92) pc rfl
      (by simp) (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,cond,lt,↓reduceIte,u])
    have pu : At 4869 u := pc_next pc (by decide)
    refine branch.reaches.bind ?_
    rintro _ rfl
    refine (front_field o pu (h.pc _) lo lim hn src room
      (by rw [capWidth,ite_eq_left (by omega : 256 ≤ n)]) bottom (by decide)).bind ?_
    rintro v ⟨pv,hv⟩
    apply (fixedOrd (i := .JAL .x0 88) pv rfl (by simp)
      (t := execInstrBr v (.JAL .x0 88)) rfl).reaches.imp
    rintro _ rfl
    exact ⟨pc_branch pv (signExtend21 88) rfl rfl,hv.pc _⟩

theorem front_next (o : Oracle) {td : TD} {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4912 s) (h : Front td b len a fs (n::ns) s)
    (lo : 8192 ≤ a) (lim : a+2*(ns.length+1) ≤ 8448) :
    Reaches o s (fun t => At 4863 t ∧ Front td b len (a+2) fs ns t) := by
  let v := execInstrBr s (.ADDI .x20 .x20 2)
  have pv : At 4913 v := pc_next pc (by decide)
  have add : s.getReg .x20 + signExtend12 2 = bv (a+2) := by
    rw [h.start];exact BitVec.ofNat_add_ofNat _ _
  have tail := h.data
  rw [Queue] at tail
  have c := h.stream.cursor
  have hx : Front td b len (a+2) fs ns v :=
    ⟨h.stored,⟨h.stream.fast,h.stream.slow,h.stream.carry,c.fast,c.slow,c.used⟩,
      h.trap,add,by rw [show a+2+2*ns.length=a+2*(n::ns).length by simp;omega];exact h.last,
      h.reported,tail.2.move (by omega) (by omega) (fun _ _ _ => rfl)⟩
  refine (fixedOrd (i := .ADDI .x20 .x20 2) pc rfl (by simp) (t := v) rfl).reaches.bind ?_
  rintro _ rfl
  apply (fixedOrd (i := .JAL .x0 2096952) pv rfl (by simp)
    (t := execInstrBr v (.JAL .x0 2096952)) rfl).reaches.imp
  rintro _ rfl
  exact ⟨pc_branch pv (signExtend21 2096952) rfl rfl,hx.pc _⟩

end C20B
