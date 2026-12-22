import CommitGolfCandidate.C20B.Queue
import CommitGolfCandidate.C20B.EmitK
import CommitGolfCandidate.C20B.HeapTop

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


def capField (td : TD) (o : Oracle) (n : Nat) :=
  (capWidth n, nodes (sparse td) o.compression n)

/-- Inside the loop the two constants are live. -/
structure FrontK (td : TD) (b len a : Nat) (fs : Fields) (ns : List Nat) (s : MachineState) : Prop where
  front : Front td b len a fs ns s
  k64 : s.getReg .x11 = 64
  k256 : s.getReg .x12 = 256

theorem FrontK.pc {td : TD} {b len a : Nat} {fs : Fields} {ns : List Nat} {s : MachineState}
    (h : FrontK td b len a fs ns s) (w : Word) : FrontK td b len a fs ns (s.setPC w) :=
  ⟨h.front.pc w,by rw [MachineState.getReg_setPC]; exact h.k64,
    by rw [MachineState.getReg_setPC]; exact h.k256⟩

theorem front_enter (o : Oracle) {td : TD} {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4863 s) (h : Front td b len a fs (n::ns) s)
    (lo : 8192 ≤ a) (lim : a+2*(ns.length+1) ≤ 8704) :
    Reaches o s (fun t => At 4866 t ∧ FrontK td b len a fs (n::ns) t) := by
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [h.start,h.last,List.length_cons]
    exact address_ne (by omega) (by omega) (by omega)
  let t := s.setPC (s.pc+4)
  have branch : FixedCut o s 1 1 0 (fun v => v=t) := fixedOrd (i := .BEQ .x20 .x21 204)
    pc rfl (by simp) (t := t) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,beq_iff_eq,ne,↓reduceIte,t])
  have pt : At 4864 t := pc_next pc (by decide)
  have ht := h.pc (s.pc+4)
  have valid : linearOK t frConst := by
    simp only [frConst,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      pcSet,instructionCycles,↓reduceIte]; simp
  refine branch.reaches.bind ?_
  rintro _ rfl
  apply (fixedStraight pt frConst_code valid).reaches.imp
  rintro _ ⟨p,rfl⟩
  have c := ht.stream.cursor
  exact ⟨p,⟨⟨ht.stored,⟨ht.stream.fast,ht.stream.slow,ht.stream.carry,c.fast,c.slow,c.used⟩,
    ht.trap,ht.start,ht.last,ht.reported,ht.data.move lo lim (fun _ _ _ => rfl)⟩,rfl,rfl⟩⟩

/-- Load the next node number, locate its heap word and advance the cursor. -/
theorem front_loadK (o : Oracle) {td : TD} {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4866 s) (h : FrontK td b len a fs (n::ns) s)
    (lo : 8192 ≤ a) (even : a%2=0) (lim : a+2*(ns.length+1) ≤ 8704) :
    Reaches o s (fun t => At 4870 t ∧ FrontK td b len (a+2) fs ns t ∧
      (t.getReg .x26).toNat = n ∧ t.getReg .x27 = bv (8589934592+32*n)) := by
  have hf := h.front
  have ptr : s.getReg .x20 + signExtend12 0 = bv a := by
    rw [show s.getReg .x20 = bv a from hf.start,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  have ok : accessValid (s.getReg .x20 + signExtend12 0) 2 = true := by
    rw [ptr]
    simp [accessValid,rangeValid,bv,MEMORY_BYTES,BitVec.toNat_ofNat];omega
  have valid : linearOK s frLoadK := by
    simp only [frLoadK,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ok,
      pcSet,instructionCycles,↓reduceIte]; simp
  apply (fixedStraight pc frLoadK_code valid).reaches.imp
  rintro _ ⟨p,rfl⟩
  let x := (s.getHalfword (s.getReg .x20+signExtend12 0)).zeroExtend 64
  have z := hf.data
  rw [Queue] at z
  have val : x.toNat = n := by
    unfold x;rw [BitVec.toNat_setWidth_of_le (by decide),ptr]
    exact z.1
  have c := hf.stream.cursor
  refine ⟨p,⟨⟨hf.stored,⟨hf.stream.fast,hf.stream.slow,hf.stream.carry,c.fast,c.slow,c.used⟩,
    hf.trap,?_,?_,hf.reported,z.2.move (by omega) (by omega) (fun _ _ _ => rfl)⟩,h.k64,h.k256⟩,val,?_⟩
  · change s.getReg .x20 + signExtend12 2 = _
    rw [hf.start]; exact BitVec.ofNat_add_ofNat _ _
  · change s.getReg .x21 = _
    rw [hf.last,List.length_cons,show a+2+2*ns.length = a+2*(ns.length+1) by omega]
  · change s.getReg .x9 + (x <<< (5 : Nat)) = _
    rw [show s.getReg .x9 = bv 8589934592 from hf.trap,shift5,val]
    exact BitVec.ofNat_add_ofNat _ _

theorem front_fieldK {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {R : Published}
    (ok : Matches o m salts R) {b len a n p r : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At p s) (h : FrontK R.2 b len a fs ns s)
    (lo : 8192 ≤ a) (lim : a+2*ns.length ≤ 8704) (pos : 0 < n) (hn : n < 256)
    (src : s.getReg .x27 = bv (8589934592+32*n))
    (room : Room b (fs++[capField R.2 o n])) (size : capWidth n = 192+r)
    (cov : covers p (fieldN r) = true) (bd : p+18 ≤ 4937) :
    Reaches o s (fun t => At (p+18) t ∧ FrontK R.2 b len a (fs++[capField R.2 o n]) ns t) := by
  have hr : 0 < r ∧ r < 64 := by unfold capWidth at size; split at size <;> omega
  have hf := h.front
  have top := cap_top ok pos hn
  unfold capField at room ⊢
  rw [size] at room ⊢ top
  apply (emitN o pc cov bd hr.1 hr.2 h.k64 hf.stream room src (by omega) (by unfold proofBase;omega)
    (hf.stored.heap o.compression n (by omega)) top).imp
  rintro v ⟨pv,st,sv,keep⟩
  exact ⟨pv,⟨hf.stored.frame (fun z _ hi => keep z (by unfold proofBase;omega)),sv,
    st.x9.trans hf.trap,st.x20.trans hf.start,st.x21.trans hf.last,st.x25.trans hf.reported,
    hf.data.move lo lim (fun z _ hi => keep z hi)⟩,st.x11.trans h.k64,st.x12.trans h.k256⟩

/-- Masked frontier writer: the stored node may carry a commitment tag in its top bits. -/
theorem front_fieldM (o : Oracle) {td : TD} {b len a n p r : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At p s) (h : FrontK td b len a fs ns s)
    (lo : 8192 ≤ a) (lim : a+2*ns.length ≤ 8704) (hn : n < 1024)
    (src : s.getReg .x27 = bv (8589934592+32*n))
    (room : Room b (fs++[capField td o n])) (size : capWidth n = 192+r)
    (cov : covers p (fieldK r) = true) (bd : p+20 ≤ 4937) :
    Reaches o s (fun t => At (p+20) t ∧ FrontK td b len a (fs++[capField td o n]) ns t) := by
  have hr : 0 < r ∧ r < 64 := by unfold capWidth at size; split at size <;> omega
  have hf := h.front
  unfold capField at room ⊢
  rw [size] at room ⊢
  apply (emitK o pc cov bd hr.1 hr.2 h.k64 hf.stream room src (by omega) (by unfold proofBase;omega)
    (hf.stored.heap o.compression n (by omega))).imp
  rintro v ⟨pv,st,sv,keep⟩
  exact ⟨pv,⟨hf.stored.frame (fun z _ hi => keep z (by unfold proofBase;omega)),sv,
    st.x9.trans hf.trap,st.x20.trans hf.start,st.x21.trans hf.last,st.x25.trans hf.reported,
    hf.data.move lo lim (fun z _ hi => keep z hi)⟩,st.x11.trans h.k64,st.x12.trans h.k256⟩

theorem front_routeK {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {R : Published}
    (ok : Matches o m salts R) {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4870 s) (h : FrontK R.2 b len a fs ns s)
    (lo : 8192 ≤ a) (lim : a+2*ns.length ≤ 8704) (pos : 0 < n) (hn : n < 1024)
    (key : (s.getReg .x26).toNat = n)
    (src : s.getReg .x27 = bv (8589934592+32*n))
    (room : Room b (fs++[capField R.2 o n])) :
    Reaches o s (fun t => (At 4891 t ∨ At 4913 t) ∧
      FrontK R.2 b len a (fs++[capField R.2 o n]) ns t) := by
  have cond : (s.getReg .x26).ult (s.getReg .x12) = true ↔ n < 256 := by
    rw [BitVec.ult_iff_toNat_lt,key,h.k256];rfl
  by_cases lt : n < 256
  · let u := s.setPC (s.pc+signExtend13 100)
    have branch : FixedCut o s 1 1 0 (· = u) := fixedOrd (i := .BLTU .x26 .x12 100) pc rfl
      (by simp) (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,cond,lt,↓reduceIte,u])
    have pu : At 4895 u := pc_branch pc (signExtend13 100) rfl rfl
    refine branch.reaches.bind ?_
    rintro _ rfl
    apply (front_fieldK ok pu (h.pc _) lo lim pos lt src room
      (by rw [capWidth,ite_eq_right (by omega : ¬256 ≤ n)]) internalN (by decide)).imp
    rintro v ⟨pv,hv⟩
    exact ⟨Or.inr pv,hv⟩
  · let u := s.setPC (s.pc+4)
    have branch : FixedCut o s 1 1 0 (· = u) := fixedOrd (i := .BLTU .x26 .x12 100) pc rfl
      (by simp) (t := u) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,cond,lt,↓reduceIte,u])
    have pu : At 4871 u := pc_next pc (by decide)
    refine branch.reaches.bind ?_
    rintro _ rfl
    apply (front_fieldM o pu (h.pc _) lo lim hn src room
      (by rw [capWidth,ite_eq_left (by omega : 256 ≤ n)]) leafK (by decide)).imp
    rintro v ⟨pv,hv⟩
    exact ⟨Or.inl pv,hv⟩

/-- More elements: the BNE returns to the load. -/
theorem front_again (o : Oracle) {td : TD} {b len a n : Nat} {fs : Fields} {ns : List Nat}
    {s : MachineState} (pc : At 4891 s ∨ At 4913 s) (h : FrontK td b len a fs (n::ns) s)
    (lim : a+2*(ns.length+1) ≤ 8704) :
    Reaches o s (fun t => At 4866 t ∧ FrontK td b len a fs (n::ns) t) := by
  have hf := h.front
  have ne : s.getReg .x20 ≠ s.getReg .x21 := by
    rw [hf.start,hf.last,List.length_cons]
    exact address_ne (by omega) (by omega) (by omega)
  have nb : (s.getReg .x20 != s.getReg .x21) = true := by simpa using ne
  rcases pc with pc | pc
  · let u := s.setPC (s.pc+signExtend13 8092)
    apply (fixedOrd (o := o) (i := .BNE .x20 .x21 8092) pc rfl (by simp) (t := u)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,↓reduceIte,u])).reaches.imp
    rintro _ rfl
    exact ⟨pc_branch pc (signExtend13 8092) rfl (by decide +kernel),h.pc _⟩
  · let u := s.setPC (s.pc+signExtend13 8004)
    apply (fixedOrd (o := o) (i := .BNE .x20 .x21 8004) pc rfl (by simp) (t := u)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,↓reduceIte,u])).reaches.imp
    rintro _ rfl
    exact ⟨pc_branch pc (signExtend13 8004) rfl (by decide +kernel),h.pc _⟩

/-- The last element: fall through (internal) or jump (leaf) to the flush. -/
theorem front_done (o : Oracle) {td : TD} {b len a : Nat} {fs : Fields}
    {s : MachineState} (pc : At 4891 s ∨ At 4913 s) (h : FrontK td b len a fs [] s) :
    Reaches o s (fun t => At 4914 t ∧ Streams t b fs ∧ t.getReg .x25 = bv len) := by
  have hf := h.front
  have eq : s.getReg .x20 = s.getReg .x21 := hf.start.trans (by rw [hf.last]; rfl)
  have nb : (s.getReg .x20 != s.getReg .x21) = false := by simp [eq]
  let u := s.setPC (s.pc+4)
  rcases pc with pc | pc
  · have pu : At 4892 u := pc_next pc (by decide)
    refine (fixedOrd (o := o) (i := .BNE .x20 .x21 8092) pc rfl (by simp) (t := u)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,
        Bool.false_eq_true,↓reduceIte,u])).reaches.bind ?_
    rintro _ rfl
    apply (fixedOrd (i := .JAL .x0 88) pu rfl (by simp)
      (t := execInstrBr u (.JAL .x0 88)) rfl).reaches.imp
    rintro _ rfl
    exact ⟨pc_branch pu (signExtend21 88) rfl rfl,((hf.pc _).pc _).stream,hf.reported⟩
  · apply (fixedOrd (o := o) (i := .BNE .x20 .x21 8004) pc rfl (by simp) (t := u)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,
        Bool.false_eq_true,↓reduceIte,u])).reaches.imp
    rintro _ rfl
    exact ⟨pc_next pc (by decide),(hf.pc _).stream,hf.reported⟩

end C20B
