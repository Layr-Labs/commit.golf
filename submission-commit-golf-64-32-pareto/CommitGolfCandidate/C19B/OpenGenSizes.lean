import CommitGolfCandidate.C19B.OpenGenAll

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
variable {M : MachineState}
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open GradedTwoPermutation.Sampling P93.Open

theorem add_w (a b : Nat) : w a + w b = w (a+b) := BitVec.ofNat_add_ofNat a b
theorem mul_w (a b : Nat) : w a * w b = w (a*b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_mul,BitVec.toNat_ofNat]
  rw [← Nat.mul_mod]
theorem shl_w (a n : Nat) : w a <<< n = w (a * 2^n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod]
theorem shr_w (a n : Nat) (h : a < 18446744073709551616) : w a >>> n = w (a / 2^n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  rw [two_pow_64,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) h)]
theorem sub_w (a b : Nat) (h : b ≤ a) (ha : a < 18446744073709551616) : w a - w b = w (a-b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_sub,BitVec.toNat_ofNat]
  rw [two_pow_64,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt (show b < 18446744073709551616 by omega)]
  omega

section steps
variable (t : MachineState) (rd a b r : Reg)
theorem rADD (h : rd ≠ .x0) : (execInstrBr t (.ADD rd a b)).getReg rd = t.getReg a + t.getReg b := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq h]
theorem nADD (h : r ≠ rd) : (execInstrBr t (.ADD rd a b)).getReg r = t.getReg r := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
theorem rSUB (h : rd ≠ .x0) : (execInstrBr t (.SUB rd a b)).getReg rd = t.getReg a - t.getReg b := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq h]
theorem nSUB (h : r ≠ rd) : (execInstrBr t (.SUB rd a b)).getReg r = t.getReg r := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
theorem rMUL (h : rd ≠ .x0) : (execInstrBr t (.MUL rd a b)).getReg rd = t.getReg a * t.getReg b := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq h]
theorem nMUL (h : r ≠ rd) : (execInstrBr t (.MUL rd a b)).getReg r = t.getReg r := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
theorem rSLLI (sh : BitVec 6) (h : rd ≠ .x0) : (execInstrBr t (.SLLI rd a sh)).getReg rd = t.getReg a <<< sh.toNat := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq h]
theorem nSLLI (sh : BitVec 6) (h : r ≠ rd) : (execInstrBr t (.SLLI rd a sh)).getReg r = t.getReg r := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
theorem rSRLI (sh : BitVec 6) (h : rd ≠ .x0) : (execInstrBr t (.SRLI rd a sh)).getReg rd = t.getReg a >>> sh.toNat := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq h]
theorem nSRLI (sh : BitVec 6) (h : r ≠ rd) : (execInstrBr t (.SRLI rd a sh)).getReg r = t.getReg r := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
theorem rADDI (imm : BitVec 12) (h : rd ≠ .x0) : (execInstrBr t (.ADDI rd a imm)).getReg rd = t.getReg a + signExtend12 imm := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq h]
theorem nADDI (imm : BitVec 12) (h : r ≠ rd) : (execInstrBr t (.ADDI rd a imm)).getReg r = t.getReg r := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
theorem rLUI (imm : BitVec 20) (h : rd ≠ .x0) : (execInstrBr t (.LUI rd imm)).getReg rd =
    ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_eq h]
theorem nLUI (imm : BitVec 20) (h : r ≠ rd) : (execInstrBr t (.LUI rd imm)).getReg r = t.getReg r := by
  simp only [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
end steps

theorem t6_1 : (1 : BitVec 6).toNat = 1 := rfl
theorem t6_3 : (3 : BitVec 6).toNat = 3 := rfl
theorem t6_4 : (4 : BitVec 6).toNat = 4 := rfl
theorem sizes_run {k : Nat} {gs : List Nat} {f a l P : Nat} {L : List Nat} {s : MachineState} (lim : k ≤ 16777216)
    (pc : At 8810 s) (h : GQ M k gs f a l P L s) (hf : f ≤ 1000) (ha : a ≤ f) (hl : 8*l ≤ 46*(f-a)) :
    SegR s 24 0 (fun v => At 8828 v ∧ v.mem = s.mem ∧
      v.getReg .x1 = w (8*(49*k+3*f+a)) ∧ v.getReg .x22 = w (34359738368 + 8*(49*k+3*f+a)) ∧
      v.getReg .x2 = w (572*k + 46*(f-a) - 8*l) ∧ v.getReg .x26 = w f ∧
      ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x22 → r ≠ .x26 → v.getReg r = s.getReg r) := by
  have cov := gen_code
  unfold genCode at cov
  simp only [covers_append,List.append_assoc] at cov
  obtain ⟨_,_,_,_,cS⟩ := cov
  rw [tMarks_len22,uMarks_len5,show genInit.length = 4 from rfl,uBlocks_len5] at cS
  have ok : linearOK s sizes := by
    simp only [sizes,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (straightR pc cS ok).imp
  rintro _ ⟨pv,rfl⟩
  have x16 := h.size
  have x15 : s.getReg .x15 = w 34359738368 := h.out
  have x20 : s.getReg .x20 = w 8192 := h.begin
  have x21 := h.endPtr
  have x6 := h.wide
  have x27 := h.lower
  have x0 : s.getReg .x0 = w 0 := rfl
  have c26 : s.getReg .x21 - s.getReg .x20 = w (2*f) := by
    rw [x21,x20]; exact (sub_w _ _ (by omega) (by omega)).trans (congrArg w (by omega))
  have f26 : w (2*f) >>> (1 : BitVec 6).toNat = w f := by
    exact (shr_w _ _ (by omega)).trans (congrArg w (by norm_num))
  have i572 : signExtend12 (572 : BitVec 12) = w 572 := offset_of_small (by decide)
  have i46 : signExtend12 (46 : BitVec 12) = w 46 := offset_of_small (by decide)
  have e1 : (seq s sizes).getReg .x1 = w (8*(49*k+3*f+a)) := by
    simp (disch := decide) only [sizes,seq,List.foldl_cons,List.foldl_nil,rADD,nADD,rSUB,nSUB,rMUL,nMUL,
      rSLLI,nSLLI,rSRLI,nSRLI,rADDI,nADDI]
    rw [c26,f26,x16,x6]
    simp only [shl_w,add_w,t6_1,t6_3,t6_4]
    exact congrArg w (by norm_num; omega)
  refine ⟨pv,?_,e1,?_,?_,?_,?_⟩
  · simp only [sizes,seq,List.foldl_cons,List.foldl_nil,execInstrBr,mem_setPC',mem_setReg']
  · simp (disch := decide) only [sizes,seq,List.foldl_cons,List.foldl_nil,rADD,nADD,rSUB,nSUB,rMUL,nMUL,
      rSLLI,nSLLI,rSRLI,nSRLI,rADDI,nADDI] at e1 ⊢
    rw [e1,x15,add_w]
  · simp (disch := decide) only [sizes,seq,List.foldl_cons,List.foldl_nil,rADD,nADD,rSUB,nSUB,rMUL,nMUL,
      rSLLI,nSLLI,rSRLI,nSRLI,rADDI,nADDI]
    rw [c26,f26,x16,x6,x27,x0,i572,i46]
    simp only [add_w,mul_w,shl_w,t6_3]
    rw [sub_w _ _ ha (by omega)]
    simp only [mul_w,add_w]
    exact (sub_w _ _ (by omega) (by omega)).trans (congrArg w (by omega))
  · simp (disch := decide) only [sizes,seq,List.foldl_cons,List.foldl_nil,rADD,nADD,rSUB,nSUB,rMUL,nMUL,
      rSLLI,nSLLI,rSRLI,nSRLI,rADDI,nADDI]
    rw [c26,f26]
  · intro r a1 a2 a3 a4 a22 a26
    simp only [sizes,seq,List.foldl_cons,List.foldl_nil,nADD _ _ _ _ r,nSUB _ _ _ _ r,nMUL _ _ _ _ r,
      nSLLI _ _ _ r,nSRLI _ _ _ r,nADDI _ _ _ r,a1,a2,a3,a4,a22,a26,ne_eq,not_false_eq_true]
end C19B.Op
