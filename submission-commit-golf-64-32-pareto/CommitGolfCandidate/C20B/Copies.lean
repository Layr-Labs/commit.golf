import CommitGolfCandidate.C20B.Full

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent.C8
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


def storeSalt (s : MachineState) (a y : Nat) : MachineState :=
  s.setMem (bv a) (s.getMem (bv (y+312)))

structure SaltEmitted (s v : MachineState) (a b u y : Nat) : Prop where
  cursor : Cursor a (b+8*((u+56)/64)) ((u+56)%64) v
  stable : Stable s v
  small : u+56 < 64 →
    v.mem = (storeSalt s a y).mem ∧
    v.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+320))) 56 <<< u)
  full : 64 ≤ u+56 →
    v.mem = ((storeSalt s a y).setMem (bv b)
      (s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+320))) 56 <<< u))).mem ∧
    v.getReg .x24 = maskRemainder (s.getMem (bv (y+320))) 56 >>> (64-u)

private theorem setPC_stable_c (s : MachineState) (z : Word) : Stable s (s.setPC z) :=
  ⟨Protect.refl _, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setPC,
   by simp only [Hi,MachineState.getReg_setPC]⟩

/-- The salt's high word is cut to 56 bits by one AND with the constant in `x4`. -/
theorem and56 (w : Word) : w &&& 72057594037927935#64 = maskRemainder w 56 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [mask_remainder_bits w 56 j (by decide) (by decide),BitVec.getLsbD_and,BitVec.getLsbD_ofNat]
  have t : Nat.testBit 72057594037927935 j = decide (j < 56) := by
    rw [show (72057594037927935 : Nat) = 2^56-1 by norm_num,Nat.testBit_two_pow_sub_one]
  simp [t,hj,Bool.and_comm]

private theorem fixedJump0 (o : Oracle) {s : MachineState} {p q : Nat} {off : BitVec 21}
    (pc : At p s) (op : atWord p = some (.JAL .x0 off))
    (dest : (bv (4096 + 4*p) + signExtend21 off).toNat = 4096 + 4*q) :
    FixedCut o s 1 1 0 (fun t => At q t ∧ t = s.setPC (s.pc + signExtend21 off)) := by
  apply (fixedOrd (o := o) pc op (by simp) (t := s.setPC (s.pc + signExtend21 off)) (by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg])).imp
  rintro _ rfl
  refine ⟨?_, rfl⟩
  unfold At at pc ⊢
  have hpc : s.pc = bv (4096 + 4*p) := by
    apply BitVec.eq_of_toNat_eq
    rw [pc, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change (s.pc + signExtend21 off).toNat = 4096 + 4*q
  rw [hpc, dest]

private theorem salt_first_values {s : MachineState} {a b u y : Nat}
    (c : Cursor a b u s) (src : s.getReg .x0 = bv y) (hi : a+8 < 2^64)
    (sep : y+328 ≤ a) (used : u < 64) (x4 : s.getReg .x4 = 72057594037927935#64) :
    let t := seq s writeSaltFirst
    t.mem = (storeSalt s a y).mem ∧
    t.getReg .x1 = maskRemainder (s.getMem (bv (y+320))) 56 ∧
    t.getReg .x24 = (s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+320))) 56 <<< u)) := by
  have d320 : bv (y+320) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have shift : u % 18446744073709551616 % 64 = u := by omega
  have add0 (base : Nat) : bv base + signExtend12 0 = bv base := by
    simpa using add_small base 0 (by decide)
  have add312 (base : Nat) : bv base + signExtend12 312 = bv (base+312) := add_small base 312 (by decide)
  have add320 (base : Nat) : bv base + signExtend12 320 = bv (base+320) := add_small base 320 (by decide)
  simp (disch := decide) only [seq, writeSaltFirst, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    c.fast, c.used, src, add0, add312, add320, shift, BitVec.toNat_ofNat,
    MachineState.getMem_setMem_ne d320, storeSalt, x4, and56, Nat.reducePow, and_true]
  first | exact ⟨by funext x; rfl, rfl, rfl⟩ | (funext x; rfl) | rfl

private theorem fixed_salt_first (o : Oracle) {s : MachineState} {a b u y : Nat}
    (pc : At 2955 s) (hu : u < 64) (c : Cursor a b u s)
    (src : s.getReg .x0 = bv y) (lim : y+328 ≤ 68719476736) (al : y%8=0)
    (aw : Window a) (sep : y+328 ≤ a) (x4 : s.getReg .x4 = 72057594037927935#64) :
    FixedCut o s 8 8 0 (fun t => At 2963 t ∧ Stable s t ∧ Cursor a b u t ∧
      t.getReg .x2 = bv (u+56) ∧ t.getReg .x3 = bv 64 ∧
      t.getReg .x27 = s.getReg .x27 ∧
      t.mem = (storeSalt s a y).mem ∧
      t.getReg .x1 = maskRemainder (s.getMem (bv (y+320))) 56 ∧
      t.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+320))) 56 <<< u)) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 312) (x := 312) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 320) (x := 320) src rfl (by omega) al (by decide)
  have ok : linearOK s writeSaltFirst := by
    simp (disch := decide) only [writeSaltFirst,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,↓reduceIte]
    simp
  have frame : Protect s (seq s writeSaltFirst) := by
    intro p _ hi
    have ne0 : p ≠ s.getReg .x15 + signExtend12 0 :=
      fastNe (d := 0) (k := 0) c.fast aw (by decide) (by decide) hi
    simp (disch := decide) only [seq,writeSaltFirst,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0]
  have unused : s.getReg .x23 + signExtend12 56 = bv (u+56) := by
    rw [c.used, show signExtend12 56 = bv 56 by decide]; exact BitVec.ofNat_add_ofNat _ _
  have vals := salt_first_values c src (by omega) sep hu x4
  apply (fixedStraight pc writeSaltFirst_code ok).imp
  rintro _ ⟨ht, rfl⟩
  exact ⟨ht, ⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨c.fast, c.slow, c.used⟩, unused, rfl, rfl, vals⟩

private theorem salt_field_end {s : MachineState} {p : Nat} (o : Oracle)
    (pc : At p s) (op : atWord p = some (.ADDI .x23 .x2 0)) :
    FixedCut o s 1 1 0 (fun v => At (p+1) v ∧ Stable s v ∧ v.mem = s.mem ∧
      v.getReg .x24 = s.getReg .x24 ∧ v.getReg .x15 = s.getReg .x15 ∧
      v.getReg .x22 = s.getReg .x22 ∧ v.getReg .x23 = s.getReg .x2 ∧
      v.getReg .x27 = s.getReg .x27) := by
  have lt : p < 10819 := by by_contra h; simp [atWord,h] at op
  apply (fixedOrd (o := o) pc op (by simp)
    (t := execInstrBr s (.ADDI .x23 .x2 0)) rfl).imp
  rintro _ rfl
  refine ⟨pc_next pc (by omega),⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,?_,rfl⟩
  change s.getReg .x2 + 0#64 = _
  rw [BitVec.add_zero]

private theorem salt_spill_cut {s : MachineState} {p a b u r : Nat} (o : Oracle)
    (pc : At p s) (code : covers p spill = true) (c : Cursor a b u s)
    (num : s.getReg .x2 = bv (u+r)) (size : s.getReg .x3 = bv 64)
    (hu : u < 64) (hr : r < 64) (ge : 64 ≤ u+r) (bw : Window b) :
    FixedCut o s 5 5 0 (fun v => At (p+5) v ∧ Stable s v ∧ v.getReg .x15 = bv a ∧
      v.getReg .x22 = bv (b+8) ∧ v.getReg .x2 = bv (u+r-64) ∧
      v.mem = (s.setMem (bv b) (s.getReg .x24)).mem ∧
      v.getReg .x24 = s.getReg .x1 >>> (64-u) ∧
      v.getReg .x27 = s.getReg .x27) := by
  obtain ⟨lo,hi,al⟩ := bw
  have ok := offset8 (i := 0) (x := 0) c.slow rfl (by omega) al (by decide)
  have valid : linearOK s spill := by
    simp (disch := decide) only [spill,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,ok,↓reduceIte]
    simp
  apply (fixedStraight pc code valid).imp
  rintro _ ⟨hp,rfl⟩
  have st : Protect s (s.setMem (s.getReg .x22 + signExtend12 0) (s.getReg .x24)) :=
    store8 (x := 0) c.slow rfl (by omega) (by omega) _
  have sub : s.getReg .x2 + signExtend12 4032 = bv (u+r-64) := by
    rw [num]
    conv_lhs => rw [show u+r=u+r-64+64 by omega]
    unfold bv
    rw [← BitVec.ofNat_add_ofNat,BitVec.add_assoc,
      show BitVec.ofNat 64 64 + signExtend12 4032 = 0#64 by rfl,BitVec.add_zero]
  have add : s.getReg .x22 + signExtend12 8 = bv (b+8) := by
    rw [c.slow]; exact BitVec.ofNat_add_ofNat b 8
  have sv := spill_values c.slow c.used size hu hr ge
  exact ⟨hp,⟨st,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.fast,add,sub,sv.1,sv.2,rfl⟩

theorem saltWords_cut (o : Oracle) {s : MachineState} {a b u y : Nat} (pc : At 2955 s) (c : Cursor a b u s)
    (hu : u < 64) (src : s.getReg .x0 = bv y) (lim : y+328 ≤ 68719476736) (al : y%8=0)
    (aw : Window a) (bw : Window b) (sep : y+328 ≤ a) (x4 : s.getReg .x4 = 72057594037927935#64) :
    FixedCut o s (10+5*((u+56)/64)) (10+5*((u+56)/64)) 0
      (fun v => At 2970 v ∧ SaltEmitted s v a b u y ∧ v.getReg .x27 = s.getReg .x27) := by
  rw [show 10+5*((u+56)/64) = 8+(2+5*((u+56)/64)) by omega]
  refine (fixed_salt_first o pc hu c src lim al aw sep x4).bind
    (m := 2+5*((u+56)/64)) (d := 2+5*((u+56)/64)) (r := 0) ?_
  rintro t ⟨pt, stable, cur, num, size, x27_1, vals⟩
  have lt : (t.getReg .x2).ult (t.getReg .x3) = true ↔ u+56 < 64 := by
    rw [BitVec.ult_iff_toNat_lt, num, size]
    change (u+56)%18446744073709551616 < 64 ↔ _
    omega
  by_cases h : u+56 < 64
  · rw [Nat.div_eq_of_lt h]
    let n := t.setPC (t.pc + signExtend13 24)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt (i := .BLTU .x2 .x3 24) (by decide +kernel) (by simp) (t := n) (by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, lt, h, ↓reduceIte, n])
    have hp : At 2969 n := by
      change (t.pc + signExtend13 24).toNat = _
      rw [BitVec.toNat_add, pt, show (signExtend13 24).toNat = 24 by decide, two_pow_64]
    rw [show 2+5*0 = 1+1 by omega]
    refine step.bind (m := 1) (d := 1) (r := 0) ?_
    rintro _ rfl
    apply (salt_field_end o hp (by decide +kernel)).imp
    rintro v ⟨pv, hv, mem, carry, fa, sl, used, x27_v⟩
    refine ⟨pv, ⟨?_, (stable.trans (setPC_stable_c t _)).trans hv,
      fun _ => ⟨mem.trans vals.1, carry.trans vals.2.2⟩, fun ge => False.elim (by omega)⟩,
      x27_v.trans x27_1⟩
    rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    exact ⟨fa.trans cur.fast, sl.trans cur.slow, used.trans num⟩
  · rw [show (u+56)/64 = 1 by omega]
    let n := t.setPC (t.pc + 4)
    have step : FixedCut o t 1 1 0 (· = n) := fixedOrd pt (i := .BLTU .x2 .x3 24) (by decide +kernel) (by simp) (t := n) (by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, lt, h, ↓reduceIte, n])
    have hp : At 2964 n := pc_next pt (by decide)
    rw [show 2+5*1 = 1+(5+1) by omega]
    refine step.bind (m := 5+1) (d := 5+1) (r := 0) ?_
    rintro _ rfl
    refine (salt_spill_cut o hp saltSpill_code (a := a) (b := b) (u := u) (r := 56)
      ⟨cur.fast, cur.slow, cur.used⟩ num size hu (by decide) (by omega) bw).bind
      (m := 1) (d := 1) (r := 0) ?_
    rintro v ⟨pv, hv, fv, sv, xv, mv, cv, x27_v⟩
    apply (salt_field_end o pv (by decide +kernel)).imp
    rintro z ⟨pz, hz, mz, cz, fz, sz, uz, x27_z⟩
    refine ⟨pz, ⟨?_, ((stable.trans (setPC_stable_c t _)).trans hv).trans hz,
      fun lt' => False.elim (by omega), ?_⟩,
      (x27_z.trans x27_v).trans x27_1⟩
    · rw [show (u+56)/64 = 1 by omega, show (u+56)%64 = u+56-64 by omega]
      exact ⟨fz.trans fv, sz.trans sv, uz.trans xv⟩
    · intro _
      constructor
      · rw [mz, mv]
        have mem : n.mem = (storeSalt s a y).mem := vals.1
        have carry : n.getReg .x24 = s.getReg .x24 ||| (maskRemainder (s.getMem (bv (y+320))) 56 <<< u) := vals.2.2
        simp only [MachineState.setMem, mem, carry]
      · rw [cz, cv]
        exact congrArg (fun x : Word => x >>> (64-u)) vals.2.1

theorem SaltEmitted.below {s t : MachineState} {a b u y : Nat}
    (e : SaltEmitted s t a b u y) {x : Nat} (small : x < b) (bound : b < 2^64) :
    wordAt t x = wordAt (storeSalt s a y) x := by
  unfold wordAt MachineState.getMem
  by_cases h : u+56 < 64
  · rw [(e.small h).1]
  · rw [(e.full (by omega)).1]
    exact memFar _ _ (address_ne (small.trans bound) bound small.ne)

theorem pairWords_cut (o : Oracle) {s : MachineState} {e a b u y : Nat} (pc : At 2970 s) (c : Cursor e b u s)
    (src : s.getReg .x27 = bv y) (lim : y+240 ≤ 68719476736) (al : y%8=0) (aw : Window a)
    (ha : e+8 = a) (sep : y+240 ≤ a) :
    FixedCut o s 8 8 0 (fun v => At 2978 v ∧ Copied e s v a b u (y+208) 32) := by
  have big := aw.2.1
  have ea : e%8=0 := by have := aw.2.2; omega
  have rd0 := offset8 (i := 208) (x := 208) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) ea (by decide)
  have rd8 := offset8 (i := 216) (x := 216) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 16) (x := 16) c.fast rfl (by omega) ea (by decide)
  have rd16 := offset8 (i := 224) (x := 224) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 24) (x := 24) c.fast rfl (by omega) ea (by decide)
  have rd24 := offset8 (i := 232) (x := 232) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 32) (x := 32) c.fast rfl (by omega) ea (by decide)
  have ok : linearOK s pairWords := by
    simp (disch := decide) only [pairWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have bound : a+32 < 2^64 := by omega
  have to0 : bv e + signExtend12 8 = bv (a+0) := by
    exact (add_small e 8 (by decide)).trans (congrArg bv (by omega))
  have to8 : bv e + signExtend12 16 = bv (a+8) := by
    exact (add_small e 16 (by decide)).trans (congrArg bv (by omega))
  have to16 : bv e + signExtend12 24 = bv (a+16) := by
    exact (add_small e 24 (by decide)).trans (congrArg bv (by omega))
  have to24 : bv e + signExtend12 32 = bv (a+24) := by
    exact (add_small e 32 (by decide)).trans (congrArg bv (by omega))
  have off208 (w : Nat) : bv w + signExtend12 208 = bv (w+208) := add_small _ 208 (by decide)
  have off216 (w : Nat) : bv w + signExtend12 216 = bv (w+216) := add_small _ 216 (by decide)
  have off224 (w : Nat) : bv w + signExtend12 224 = bv (w+224) := add_small _ 224 (by decide)
  have off232 (w : Nat) : bv w + signExtend12 232 = bv (w+232) := add_small _ 232 (by decide)
  have d0 : bv (y+216) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d1 : bv (y+224) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d2 : bv (y+224) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d3 : bv (y+232) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d4 : bv (y+232) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d5 : bv (y+232) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d6 : bv (a+0) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d7 : bv (a+0) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d8 : bv (a+8) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d9 : bv (a+0) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have d10 : bv (a+8) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have d11 : bv (a+16) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have frame : Away s (seq s pairWords) a 32 := by
    intro q hq
    simp (disch := decide) only [seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,c.fast,src,
      to0,to8,to16,to24,off208,off216,off224,off232,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide)),
      memFar _ _ (neq_out (k := 16) hq bound (by decide)),
      memFar _ _ (neq_out (k := 24) hq bound (by decide))]
  apply (fixedStraight pc pairWords_code ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,⟨c.fast,c.slow,c.used⟩,frame,?_⟩
  intro k hk
  have lt : k < 4 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,seq,pairWords,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,src,
      to0,to8,to16,to24,off208,off216,off224,off232,
      Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne d0,
      MachineState.getMem_setMem_ne d1,
      MachineState.getMem_setMem_ne d2,
      MachineState.getMem_setMem_ne d3,
      MachineState.getMem_setMem_ne d4,
      MachineState.getMem_setMem_ne d5,
      MachineState.getMem_setMem_ne d6,
      MachineState.getMem_setMem_ne d7,
      MachineState.getMem_setMem_ne d8,
      MachineState.getMem_setMem_ne d9,
      MachineState.getMem_setMem_ne d10,
      MachineState.getMem_setMem_ne d11]

theorem nodeWords_cut (o : Oracle) {s : MachineState} {e a b u y p : Nat} (pc : At p s)
    (cov : covers p nodeWords = true) (c : Cursor e b u s)
    (src : s.getReg .x27 = bv y) (lim : y+32 ≤ 68719476736) (al : y%8=0) (aw : Window a)
    (ha : e+40 = a) (sep : y+32 ≤ a) :
    FixedCut o s 8 8 0 (fun v => At (p+8) v ∧ Copied e s v a b u (y+0) 32 ∧
      v.getReg .x27 = s.getReg .x27) := by
  have big := aw.2.1
  have ea : e%8=0 := by have := aw.2.2; omega
  have rd0 := offset8 (i := 0) (x := 0) src rfl (by omega) al (by decide)
  have wr0 := offset8 (i := 40) (x := 40) c.fast rfl (by omega) ea (by decide)
  have rd8 := offset8 (i := 8) (x := 8) src rfl (by omega) al (by decide)
  have wr8 := offset8 (i := 48) (x := 48) c.fast rfl (by omega) ea (by decide)
  have rd16 := offset8 (i := 16) (x := 16) src rfl (by omega) al (by decide)
  have wr16 := offset8 (i := 56) (x := 56) c.fast rfl (by omega) ea (by decide)
  have rd24 := offset8 (i := 24) (x := 24) src rfl (by omega) al (by decide)
  have wr24 := offset8 (i := 64) (x := 64) c.fast rfl (by omega) ea (by decide)
  have ok : linearOK s nodeWords := by
    simp (disch := decide) only [nodeWords,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,rd16,wr16,rd24,wr24,↓reduceIte]
    simp
  have bound : a+32 < 2^64 := by omega
  have to0 : bv e + signExtend12 40 = bv (a+0) := by
    exact (add_small e 40 (by decide)).trans (congrArg bv (by omega))
  have to8 : bv e + signExtend12 48 = bv (a+8) := by
    exact (add_small e 48 (by decide)).trans (congrArg bv (by omega))
  have to16 : bv e + signExtend12 56 = bv (a+16) := by
    exact (add_small e 56 (by decide)).trans (congrArg bv (by omega))
  have to24 : bv e + signExtend12 64 = bv (a+24) := by
    exact (add_small e 64 (by decide)).trans (congrArg bv (by omega))
  have off0 (w : Nat) : bv w + signExtend12 0 = bv (w+0) := add_small _ 0 (by decide)
  have off8 (w : Nat) : bv w + signExtend12 8 = bv (w+8) := add_small _ 8 (by decide)
  have off16 (w : Nat) : bv w + signExtend12 16 = bv (w+16) := add_small _ 16 (by decide)
  have off24 (w : Nat) : bv w + signExtend12 24 = bv (w+24) := add_small _ 24 (by decide)
  have d0 : bv (y+8) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d1 : bv (y+16) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d2 : bv (y+16) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d3 : bv (y+24) ≠ bv (a+0) := address_ne (by omega) (by omega) (by omega)
  have d4 : bv (y+24) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d5 : bv (y+24) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d6 : bv (a+0) ≠ bv (a+8) := address_ne (by omega) (by omega) (by omega)
  have d7 : bv (a+0) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d8 : bv (a+8) ≠ bv (a+16) := address_ne (by omega) (by omega) (by omega)
  have d9 : bv (a+0) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have d10 : bv (a+8) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have d11 : bv (a+16) ≠ bv (a+24) := address_ne (by omega) (by omega) (by omega)
  have frame : Away s (seq s nodeWords) a 32 := by
    intro q hq
    simp (disch := decide) only [seq,nodeWords,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,c.fast,src,
      to0,to8,to16,to24,off0,off8,off16,off24,
      memFar _ _ (neq_out (k := 0) hq bound (by decide)),
      memFar _ _ (neq_out (k := 8) hq bound (by decide)),
      memFar _ _ (neq_out (k := 16) hq bound (by decide)),
      memFar _ _ (neq_out (k := 24) hq bound (by decide))]
  apply (fixedStraight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,⟨⟨(fun q _ hi => frame q (Or.inl (hi.trans_le aw.1))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,⟨c.fast,c.slow,c.used⟩,frame,?_⟩,rfl⟩
  intro k hk
  have lt : k < 4 := by omega
  interval_cases k <;>
    simp (disch := decide) only [wordAt,seq,nodeWords,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,c.fast,src,
      to0,to8,to16,to24,off0,off8,off16,off24,
      Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd, MachineState.getMem_setMem_eq,
      MachineState.getMem_setMem_ne d0,
      MachineState.getMem_setMem_ne d1,
      MachineState.getMem_setMem_ne d2,
      MachineState.getMem_setMem_ne d3,
      MachineState.getMem_setMem_ne d4,
      MachineState.getMem_setMem_ne d5,
      MachineState.getMem_setMem_ne d6,
      MachineState.getMem_setMem_ne d7,
      MachineState.getMem_setMem_ne d8,
      MachineState.getMem_setMem_ne d9,
      MachineState.getMem_setMem_ne d10,
      MachineState.getMem_setMem_ne d11]

end C20B
