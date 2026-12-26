import CommitGolfCandidate.C20B.PackBits
import CommitGolfCandidate.C20B.Fixed
import CommitGolfCandidate.C19B.OpenPack

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768

/-! Semantics of the fixed three-spill suffix. Shift by 64 is a *logical* zero,
not the masked shift of the ISA; the aligned branch implements it directly. -/
def threeMem (s : MachineState) (b u : Nat) (v w z : Word) : MachineState :=
  ((s.setMem (bv b) (s.getReg .x24 ||| (v <<< u))).setMem (bv (b+8))
    ((v >>> (64-u)) ||| (w <<< u))).setMem (bv (b+16)) ((w >>> (64-u)) ||| (z <<< u))

theorem merge_values {s : MachineState} {b u : Nat} (slow : s.getReg .x22 = bv b)
    (used : s.getReg .x23 = bv u) (size : s.getReg .x11 = bv 64) (hu : u < 64) (pos : 0 < u) :
    let t := seq s merge3
    t.mem = (threeMem s b u (s.getReg .x1) (s.getReg .x2) (s.getReg .x6)).mem ∧
    t.getReg .x24 = (s.getReg .x6 >>> (64-u)) := by
  have sh : (s.getReg .x11 - s.getReg .x23).toNat % 64 = 64-u := by
    rw [used, size, bv, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have su : (s.getReg .x23).toNat % 64 = u := by rw [used,bv,BitVec.toNat_ofNat]; omega
  have a8 : bv b + signExtend12 8 = bv (b+8) := BitVec.ofNat_add_ofNat b 8
  have a16 : bv b + signExtend12 16 = bv (b+16) := BitVec.ofNat_add_ofNat b 16
  simp (disch := decide) only [seq,merge3,joinWord,List.cons_append,List.nil_append,List.foldl_cons,
    List.foldl_nil,execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,getReg_setMem,memPC,memReg,slow,show signExtend12 0 = 0#64 by rfl,
    BitVec.add_zero,sh,su,a8,a16,threeMem,and_true]
  rfl

theorem flush_values3 {s : MachineState} {b : Nat} (slow : s.getReg .x22 = bv b)
    (zero : s.getReg .x24 = 0) :
    let t := seq s flush3
    t.mem = (threeMem s b 0 (s.getReg .x1) (s.getReg .x2) (s.getReg .x6)).mem ∧
    t.getReg .x24 = (s.getReg .x6 >>> (64 : Nat)) := by
  have a8 : bv b + signExtend12 8 = bv (b+8) := BitVec.ofNat_add_ofNat b 8
  have a16 : bv b + signExtend12 16 = bv (b+16) := BitVec.ofNat_add_ofNat b 16
  have hi (v : Word) : v >>> (64 : Nat) = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge _ _ (by omega)];simp
  simp (disch := decide) only [seq,flush3,List.replicate_succ,List.replicate_zero,List.cons_append,
    List.nil_append,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem,memPC,memReg,slow,
    show signExtend12 0 = 0#64 by rfl,BitVec.add_zero,a8,a16,threeMem,zero,Nat.sub_zero,hi,
    BitVec.shiftLeft_zero,show ∀ x : Word, (0 : Word) ||| x = x from fun _ => BitVec.zero_or, show s.getReg .x0 = 0 by rfl,and_true]
  rfl

private theorem pack_jump {s : MachineState} (o : Oracle) (pc : At 3231 s) :
    FixedCut o s 1 1 0 (fun v => At 3245 v ∧ v = s.setPC (s.pc+signExtend21 56)) := by
  apply (fixedOrd (o := o) (i := .JAL .x0 56) pc rfl (by simp) (t := execInstrBr s (.JAL .x0 56)) rfl).imp
  rintro _ rfl
  exact ⟨pc_branch pc (signExtend21 56) rfl rfl,rfl⟩

private theorem flat_store (o : Oracle) {s : MachineState} {a b : Nat} (pc : At 3219 s)
    (c : Cursor a b 0 s) (bw : Window b) (empty : s.getReg .x24 = 0) :
    FixedCut o s 12 12 0 (fun t => At 3231 t ∧ Stable s t ∧ Cursor a b 0 t ∧
      t.mem = (threeMem s b 0 (s.getReg .x1) (s.getReg .x2) (s.getReg .x6)).mem ∧
      t.getReg .x24 = (s.getReg .x6 >>> (64 : Nat))) := by
  apply (fixedStraight pc flush3_code (out3_ok c.slow bw).1).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,out3_saved c.slow bw flush3 (Or.inl rfl),⟨c.fast,c.slow,c.used⟩,flush_values3 c.slow empty⟩

private theorem flat_cut (o : Oracle) {s : MachineState} {a b : Nat} (pc : At 3219 s)
    (c : Cursor a b 0 s) (bw : Window b) (empty : s.getReg .x24 = 0) :
    FixedCut o s 13 13 0 (fun t => At 3245 t ∧ Stable s t ∧ Cursor a b 0 t ∧
      t.mem = (threeMem s b 0 (s.getReg .x1) (s.getReg .x2) (s.getReg .x6)).mem ∧
      t.getReg .x24 = (s.getReg .x6 >>> (64 : Nat))) := by
  refine (flat_store o pc c bw empty).bind (m := 1) (d := 1) (r := 0) ?_
  rintro t ⟨pt,st,ct,mem,val⟩
  apply (pack_jump o pt).imp
  rintro _ ⟨pv,rfl⟩
  have k : SameRegs t (t.setPC (t.pc+signExtend21 56)) := ⟨Protect.refl _,fun _ => rfl⟩
  exact ⟨pv,st.trans k.stable,⟨ct.fast,ct.slow,ct.used⟩,mem,val⟩

private theorem tilted_cut (o : Oracle) {s : MachineState} {a b u : Nat} (pc : At 3232 s)
    (c : Cursor a b u s) (size : s.getReg .x11 = bv 64) (bw : Window b) (hu : u < 64) (pos : 0 < u) :
    FixedCut o s 13 13 0 (fun t => At 3245 t ∧ Stable s t ∧ Cursor a b u t ∧
      t.mem = (threeMem s b u (s.getReg .x1) (s.getReg .x2) (s.getReg .x6)).mem ∧
      t.getReg .x24 = (s.getReg .x6 >>> (64-u))) := by
  apply (fixedStraight pc merge3_code (out3_ok c.slow bw).2).imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,out3_saved c.slow bw merge3 (Or.inr rfl),⟨c.fast,c.slow,c.used⟩,
    merge_values c.slow c.used size hu pos⟩

theorem packed_cut (o : Oracle) {s : MachineState} {a b u : Nat} (pc : At 3218 s)
    (c : Cursor a b u s) (size : s.getReg .x11 = bv 64) (bw : Window b) (hu : u < 64)
    (empty : u = 0 → s.getReg .x24 = 0) :
    FixedCut o s 14 14 0 (fun t => At 3245 t ∧ Stable s t ∧ Cursor a b u t ∧
      t.mem = (threeMem s b u (s.getReg .x1) (s.getReg .x2) (s.getReg .x6)).mem ∧
      t.getReg .x24 = (s.getReg .x6 >>> (64-u))) := by
  by_cases h : u = 0
  · subst u
    let n := s.setPC (s.pc+4)
    have eq : s.getReg .x23 = s.getReg .x0 := c.used
    refine (fixedOrd (o := o) (i := .BNE .x23 .x0 56) pc rfl (by simp) (t := n)
      (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq,n])).bind (m := 13) (d := 13) (r := 0) ?_
    rintro _ rfl
    have pn : At 3219 n := pc_next pc (by decide)
    apply (flat_cut (a := a) (b := b) o pn ⟨c.fast,c.slow,c.used⟩ bw (empty rfl)).imp
    rintro t ⟨pt,st,ct,mem,val⟩
    have k : SameRegs s n := ⟨Protect.refl _,fun _ => rfl⟩
    exact ⟨pt,k.stable.trans st,ct,mem,val⟩
  · let n := s.setPC (s.pc+signExtend13 56)
    have ne : s.getReg .x23 ≠ s.getReg .x0 := by
      rw [c.used]; exact address_ne (b := 0) (by omega) (by decide) h
    have nb : (s.getReg .x23 != s.getReg .x0) = true := by simpa using ne
    refine (fixedOrd (o := o) (i := .BNE .x23 .x0 56) pc rfl (by simp) (t := n)
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,nb,↓reduceIte,n])).bind (m := 13) (d := 13) (r := 0) ?_
    rintro _ rfl
    have pn : At 3232 n := pc_branch pc (signExtend13 56) rfl (by decide)
    apply (tilted_cut (a := a) (b := b) (u := u) o pn ⟨c.fast,c.slow,c.used⟩ size bw hu (by omega)).imp
    rintro t ⟨pt,st,ct,mem,val⟩
    have k : SameRegs s n := ⟨Protect.refl _,fun _ => rfl⟩
    exact ⟨pt,k.stable.trans st,ct,mem,val⟩

theorem three_values {s t : MachineState} {b : Nat} {xs : List Bool} {v w z : Word}
    (bw : Window (cursorAt b xs)) (prev : Written s b xs) (carry : WordBits (s.getReg .x24) (remainder xs))
    (mem : t.mem = (threeMem s (cursorAt b xs) (xs.length%64) v w z).mem)
    (last : t.getReg .x24 = z >>> (64-xs.length%64)) :
    let all := xs ++ wholeBits v ++ wholeBits w ++ wholeBits z
    Written t b all ∧ WordBits (t.getReg .x24) (remainder all) ∧
      ∀ x : Word, x.toNat < cursorAt b xs → t.mem x = s.mem x := by
  let y := cursorAt b xs
  have lim : y+40 ≤ 68719476736 := bw.2.1
  have y0 : y < 2^64 := by omega
  have y8 : y+8 < 2^64 := by omega
  have y16 : y+16 < 2^64 := by omega
  have keep (x : Word) (lt : x.toNat < y) : t.mem x = s.mem x := by
    have ne (n : Nat) (l : y ≤ n) (u : n < 2^64) : x ≠ bv n := by
      intro e;rw [e,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt u] at lt;omega
    rw [mem,threeMem]
    exact (MachineState.getMem_setMem_ne (ne _ (by omega) y16)).trans
      ((MachineState.getMem_setMem_ne (ne _ (by omega) y8)).trans (MachineState.getMem_setMem_ne (ne _ le_rfl y0)))
  have prior : Written t b xs := by
    apply prev.move
    intro x _ hi
    apply keep (bv x);rw [bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by change x < y at hi;omega)];exact hi
  have wm (x : Nat) : wordAt t x = wordAt (threeMem s y (xs.length%64) v w z) x := congrFun mem (bv x)
  obtain ⟨wt,ct⟩ := put_three (v := v) (w := w) (z := z) prior carry
    (by rw [wm,threeMem,wordAt,MachineState.getMem_setMem_ne (address_ne y0 y16 (by omega)),
        MachineState.getMem_setMem_ne (address_ne y0 y8 (by omega)),MachineState.getMem_setMem_eq])
    (by rw [wm,threeMem,wordAt,MachineState.getMem_setMem_ne (address_ne y8 y16 (by omega)),MachineState.getMem_setMem_eq])
    (by rw [wm,threeMem,wordAt,MachineState.getMem_setMem_eq])
  exact ⟨wt,last.symm ▸ ct,keep⟩

end C20B
