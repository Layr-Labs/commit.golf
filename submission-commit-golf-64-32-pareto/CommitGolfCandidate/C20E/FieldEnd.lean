import CommitGolfCandidate.C20E.FieldStart
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 4000000
structure FieldEnd (s t : MachineState) (B D u r : Nat) : Prop where
  x22 : t.getReg .x22 = bv (B+8*((u+r)/64))
  x23 : t.getReg .x23 = bv ((u+r)%64)
  top : (t.getMem (bv (D+24))).toNat = window2 (s.getMem (bv B)) (s.getMem (bv (B+8))) u r
  regs : ∀ q, FPKept q → t.getReg q = s.getReg q
  x15 : t.getReg .x15 = s.getReg .x15
  mem : ∀ a, a%8=0 → a+8 ≤ W64 → a ≠ D+24 → t.getMem (bv a) = s.getMem (bv a)

theorem field_end (o : Oracle) {p B D u r : Nat} {s : MachineState} (pc : At p s)
    (code : covers p ([.BLTU .x2 .x3 28] ++ (fp2 ++ fp3 .x27 r)) = true)
    (y1 : s.getReg .x1 = s.getMem (bv B) >>> u)
    (y2 : s.getReg .x2 = bv (u+r)) (y3 : s.getReg .x3 = bv 64)
    (y22 : s.getReg .x22 = bv B) (y23 : s.getReg .x23 = bv u) (y27 : s.getReg .x27 = bv D)
    (hu : u < 64) (hr : r < 64) (hr1 : 1 ≤ r)
    (ad : D%8=0) (hd : D+32 ≤ 32768) (ab : B%8=0) (hb : B+16 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p+11) t ∧ FieldEnd s t B D u r := by
  obtain ⟨op,c⟩ := covers_at code
  change covers (p+1) (fp2 ++ fp3 .x27 r) = true at c
  have f := (covers_append _ _ _).mp c
  have c3 : covers (p+7) (fp3 .x27 r) = true := f.2
  have lt := instr_lt (covers_at c3).1
  have st := one_step (o := o) pc op (by simp) (branch_ok _ _ _ _)
  have es : (BitVec.ofNat 6 (64-r)).toNat = 64-r := by rw [BitVec.toNat_ofNat];omega
  by_cases small : u+r < 64
  · have cond : BitVec.ult (s.getReg .x2) (s.getReg .x3) = true := by
      rw [y2,y3,ult_bv (by omega) (by omega)];simp [small]
    have j : execInstrBr s (.BLTU .x2 .x3 28) = s.setPC (s.pc+bv (4*7)) := by
      simp only [execInstrBr,cond];rfl
    rw [j] at st
    let v := s.setPC (s.pc+bv (4*7))
    have a : At (p+7) v := at_jump pc (by omega) _ rfl
    have ok : linearOK v (fp3 .x27 r) := by sym [v,fp3,y27,es]
    obtain ⟨R,A⟩ := straight (o := o) a c3 ok
    refine ⟨_,st.trans R,A,?_,?_,?_,?_,?_,?_⟩
    · rw [Nat.div_eq_of_lt small];exact y22
    · rw [Nat.mod_eq_of_lt small];sym [v,fp3,y2]
    · sym [v,fp3,es,y1,y2,y27];exact window_small _ _ u r small hr1
    · rintro q ⟨h1,_,_,_,_,_,h23⟩
      have a1 := Ne.symm h1
      have a23 := Ne.symm h23
      sym [v,fp3,h1,h23,a1,a23]
    · sym [v,fp3]
    · intro b bl bh ne;sym [v,fp3,es,y1,y2,y27]
  · have cond : BitVec.ult (s.getReg .x2) (s.getReg .x3) = false := by
      rw [y2,y3,ult_bv (by omega) (by omega)];simp [small]
    have j : execInstrBr s (.BLTU .x2 .x3 28) = s.setPC (s.pc+4) := by
      simp only [execInstrBr,cond];rfl
    rw [j] at st
    let v := s.setPC (s.pc+4)
    have a : At (p+1) v := at_step pc (by omega)
    have ev : (bv (64-u)).toNat % 64 = 64-u := by rw [bv_toNat (by omega)];omega
    have em : bv 64 - bv u = bv (64-u) := bv_sub' (by omega) (by omega)
    have ex : bv (u+r) + bv 18446744073709551552 = bv (u+r-64) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,bv_toNat (by omega),bv_toNat (by omega),bv_toNat (by omega)];omega
    have ok : linearOK v (fp2 ++ fp3 .x27 r) := by
      symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]
    obtain ⟨R,A⟩ := straight (o := o) a c ok
    refine ⟨_,st.trans R,A,?_,?_,?_,?_,?_,?_⟩
    · rw [show (u+r)/64=1 by omega]
      symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]
    · rw [show (u+r)%64=u+r-64 by omega]
      symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]
    · symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]
      exact window_cross _ _ u r hu hr (by omega) hr1
    · rintro q ⟨h1,h2,h3,h4,_,h22,h23⟩
      have a1 := Ne.symm h1
      have a2 := Ne.symm h2
      have a3 := Ne.symm h3
      have a4 := Ne.symm h4
      have a22 := Ne.symm h22
      have a23 := Ne.symm h23
      symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex,h1,h2,h3,h4,h22,h23,a1,a2,a3,a4,a22,a23]
    · symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]
    · intro b bl bh ne;symx [v,fp2,fp3,se_m64,se12,y1,y2,y3,y22,y23,y27,es,em,ev,ex]

end C20E
