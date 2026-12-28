import CommitGolfCandidate.C19B.OpenStream

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Split-field writer. Both BLTU successors are proved. The five extra
instructions are charged exactly once for each completed 64-bit word. -/

theorem smallOff {n : Nat} (lt : n < 2048) : signExtend12 (BitVec.ofNat 12 n) = bv n := by
  apply BitVec.eq_of_toNat_eq
  rw [signExtend12,BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth_of_le (by decide)]
  simp only [bv,BitVec.toNat_ofNat,two_pow_64]
  rw [decide_eq_false (by omega)]; simp; omega

/-- Bytes `k ≤ 24` of a field stored at the fixed offset `d` from the fast cursor. -/
theorem fastOk {s : MachineState} {a d k : Nat} (h : s.getReg .x15 = bv a) (aw : Window (a+d))
    (dal : d%8=0) (ds : d+24 < 2048) (hk : k ≤ 24) (kal : k%8=0) :
    accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 (d+k))) 8 = true := by
  obtain ⟨_,hi,al⟩ := aw
  exact offset8 (x := d+k) h (smallOff (by omega)) (by omega) (by omega) (by omega)

theorem fastNe {s : MachineState} {a d k : Nat} {p : Word} (h : s.getReg .x15 = bv a)
    (aw : Window (a+d)) (ds : d+24 < 2048) (hk : k ≤ 24) (u : p.toNat < 34359738368) :
    p ≠ s.getReg .x15 + signExtend12 (BitVec.ofNat 12 (d+k)) := by
  obtain ⟨lo,hi,_⟩ := aw
  intro eq
  rw [h,smallOff (by omega)] at eq; unfold bv at eq; rw [BitVec.ofNat_add_ofNat] at eq
  rw [eq,BitVec.toNat_ofNat,two_pow_64] at u; omega

theorem first {s : MachineState} {a b u y r p : Nat}
    (pc : At p s) (cov : covers p (writeFirst r) = true) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (yw : Readable y) :
    Seg s 14 0 (fun v => At (p+14) v ∧ Stable s v ∧ Cursor (a+24) b u v ∧
      v.getReg .x2 = bv (u+r) ∧ v.getReg .x3 = bv 64) := by
  apply (straight pc cov (first_ok r c.fast hy aw yw)).imp
  rintro _ ⟨pt,rfl⟩
  have unused : s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have fx : s.getReg .x15 + signExtend12 24 = bv (a+24) := by
    rw [c.fast]; exact BitVec.ofNat_add_ofNat a 24
  exact ⟨pt,⟨first_frame r c.fast aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fx,c.slow,c.used⟩,unused,rfl⟩

theorem finish {s : MachineState} {p a b x : Nat}
    (pc : At p s) (op : atWord p = some (.ADDI .x23 .x2 0))
    (fa : s.getReg .x15 = bv a) (sl : s.getReg .x22 = bv b)
    (num : s.getReg .x2 = bv x) :
    Seg s 1 0 (fun v => At (p+1) v ∧ Stable s v ∧ Cursor a b x v ∧ v.getReg .x27 = s.getReg .x27) := by
  have lt : p < 10819 := by by_contra h; simp [atWord,h] at op
  apply ord pc op (by simp) (t := execInstrBr s (.ADDI .x23 .x2 0)) rfl rfl (by decide)
  have ex : s.getReg .x2 + signExtend12 0 = bv x := by
    rw [num,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  exact ⟨pc_next pc (by omega),⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨fa,sl,ex⟩,rfl⟩

theorem store_next {s : MachineState} {p a b x : Nat} (pc : At p s)
    (code : covers p spill = true)
    (fa : s.getReg .x15 = bv a) (sl : s.getReg .x22 = bv b)
    (num : s.getReg .x2 = bv x) (ge : 64 ≤ x) (bw : Window b) :
    Seg s 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x2 = bv (x-64)) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) sl rfl (by omega) al (by decide)
  have valid : linearOK s spill := by
    simp (disch := decide) only [spill,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
    simp
  apply (straight pc code valid).imp
  rintro _ ⟨hp,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) sl rfl (by omega) (by omega) _
  have sub : s.getReg .x2 + signExtend12 4032 = bv (x-64) := by
    rw [num]
    conv_lhs => rw [show x=x-64+64 by omega]
    unfold bv
    rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 64 + signExtend12 4032 = 0#64 by rfl,BitVec.add_zero]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [sl]; exact BitVec.ofNat_add_ofNat b 8
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fa,add,sub⟩

theorem field_step {p a b u y r : Nat} {s : MachineState}
    (pc : At p s) (cov : covers p (field r) = true) (bd : p+21 ≤ 4937)
    (hu : u < 64) (small : r < 64)
    (c : Cursor a b u s) (hy : s.getReg .x27 = bv y) (aw : Window a) (bw : Window b)
    (yw : Readable y) :
    Seg s (16+5*((u+r)/64)) 0 (fun v => At (p+21) v ∧ Stable s v ∧
      Cursor (a+24) (b+8*((u+r)/64)) ((u+r)%64) v) := by
  rw [field,covers_append] at cov
  obtain ⟨op,code⟩ := covers_at cov.2
  rw [covers_append] at code
  have br : atWord (p+14) = some (.BLTU .x2 .x3 24) := op
  have last : atWord (p+20) = some (.ADDI .x23 .x2 0) := (covers_at code.2).1
  rw [show 16+5*((u+r)/64) = 14+(2+5*((u+r)/64)) by omega]
  refine (first pc cov.1 small c hy aw yw).bind (a := 2+5*((u+r)/64)) (b := 0) ?_
  rintro t ⟨ht,keep,cur,x,z⟩
  have iff' : (t.getReg .x2).ult (t.getReg .x3) = true ↔ u+r < 64 := by
    rw [BitVec.ult_iff_toNat_lt,x,z]
    change (u+r)%18446744073709551616 < 64 ↔ _
    omega
  by_cases lt : u+r < 64
  · rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
    let n := t.setPC (t.pc+signExtend13 24)
    have step : Seg t 1 0 (fun v => v=n) :=
      ord ht br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+20) n := by
      change (t.pc+signExtend13 24).toNat = _
      rw [BitVec.toNat_add,ht,show (signExtend13 24).toNat=24 by decide,two_pow_64]; omega
    refine step.bind (a := 1) (b := 0) ?_
    rintro _ rfl
    apply (finish hp last (a := a+24) (b := b) (x := u+r) cur.fast cur.slow x).imp
    rintro v ⟨pv,hv,cv,-⟩
    have mid : Stable t n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨pv,(keep.trans mid).trans hv,cv⟩
  · rw [show (u+r)/64=1 by omega,show (u+r)%64=u+r-64 by omega]
    let n := t.setPC (t.pc+4)
    have step : Seg t 1 0 (fun v => v=n) :=
      ord ht br (by simp) (t := n) (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,
        execInstrBr,iff',lt,↓reduceIte,n]) rfl (by decide) rfl
    have hp : At (p+15) n := pc_next ht (by omega)
    refine step.bind (a := 6) (b := 0) ?_
    rintro _ rfl
    refine (store_next hp code.1 (a := a+24) (b := b) (x := u+r) cur.fast cur.slow x
      (by omega) bw).bind (a := 1) (b := 0) ?_
    rintro v ⟨pv,hv,fv,sv,xv⟩
    apply (finish pv last fv sv xv).imp
    rintro m ⟨pm,hm,cm,-⟩
    have mid : Stable t n := ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨pm,((keep.trans mid).trans hv).trans hm,cm⟩

end C19B.Op
