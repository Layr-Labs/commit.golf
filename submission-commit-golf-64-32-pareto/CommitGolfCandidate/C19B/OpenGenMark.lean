import CommitGolfCandidate.C19B.OpenGenSum

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open GradedTwoPermutation.Sampling P93.Open

/-! Mark phase of G: the T marks (22 blocks) and U marks (5 blocks). -/

theorem mb_mem (s : MachineState) {a i : Nat} (al : a % 8 = 0) (hi : i < 8) (ha : a + 8 < 2^40) :
    (mb s (a+i)).toNat = (s.getMem (w a)).toNat / 2^(8*i) % 256 := by
  have h1 : a + i < 18446744073709551616 := by omega
  unfold mb MachineState.getByte
  rw [align_ofNat h1,byteOffset_ofNat h1,show a + i - (a+i)%8 = a by omega,show (a+i)%8 = i by omega]
  simp only [extractByte,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rw [Nat.mul_comm i 8]

theorem mb_word (s : MachineState) {b i : Nat} (al : b % 4 = 0) (hi : i < 4) (hb : b + 8 < 2^40) :
    (mb s (b+i)).toNat = ((s.getWord32 (w b)).zeroExtend 64).toNat / 2^(8*i) % 256 := by
  have h1 : b + i < 18446744073709551616 := by omega
  have h2 : b < 18446744073709551616 := by omega
  unfold mb MachineState.getByte MachineState.getWord32
  rw [align_ofNat h1,byteOffset_ofNat h1,align_ofNat h2,byteOffset_ofNat h2,
    show b + i - (b+i)%8 = b - b%8 by omega]
  generalize s.getMem (BitVec.ofNat 64 (b - b%8)) = v
  have hv := v.isLt
  have hp : b % 8 / 4 < 2 := by omega
  have e1 : (b+i)%8 = 4*(b%8/4) + i := by omega
  rw [e1]
  generalize b%8/4 = p at hp ⊢
  simp only [extractByte,extractWord32,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  interval_cases p <;> interval_cases i <;> simp <;> omega

theorem digits8 {x : Nat} (hx : x < 2^64) : x = 0 ↔ ∀ i, i < 8 → x / 2^(8*i) % 256 = 0 := by
  constructor
  · rintro rfl i _; simp
  · intro h
    have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
    have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
    have h6 := h 6 (by decide); have h7 := h 7 (by decide)
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 hx
    omega

theorem digits4 {x : Nat} (hx : x < 2^32) : x = 0 ↔ ∀ i, i < 4 → x / 2^(8*i) % 256 = 0 := by
  constructor
  · rintro rfl i _; simp
  · intro h
    have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    norm_num at h0 h1 h2 h3 hx
    omega

theorem bv8_zero {b : BitVec 8} : b = 0 ↔ b.toNat = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)

theorem mem_zero (s : MachineState) {a : Nat} (al : a % 8 = 0) (ha : a + 8 < 2^40) :
    s.getMem (w a) = 0 ↔ ∀ i, i < 8 → mb s (a+i) = 0 := by
  have hx := (s.getMem (w a)).isLt
  have e : s.getMem (w a) = 0 ↔ (s.getMem (w a)).toNat = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  rw [e,digits8 hx]
  constructor
  · intro h i hi; rw [bv8_zero,mb_mem s al hi ha]; exact h i hi
  · intro h i hi; rw [← mb_mem s al hi ha,← bv8_zero]; exact h i hi

theorem word_zero (s : MachineState) {b : Nat} (al : b % 4 = 0) (hb : b + 8 < 2^40) :
    (s.getWord32 (w b)).zeroExtend 64 = 0 ↔ ∀ i, i < 4 → mb s (b+i) = 0 := by
  have hx : ((s.getWord32 (w b)).zeroExtend 64).toNat < 2^32 := by
    simp only [BitVec.toNat_setWidth]; have := (s.getWord32 (w b)).isLt; omega
  have e : (s.getWord32 (w b)).zeroExtend 64 = 0 ↔ ((s.getWord32 (w b)).zeroExtend 64).toNat = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  rw [e,digits4 hx]
  constructor
  · intro h i hi; rw [bv8_zero,mb_word s al hi hb]; exact h i hi
  · intro h i hi; rw [← mb_word s al hi hb,← bv8_zero]; exact h i hi

theorem addr0 (s : MachineState) {x : Nat} (hx : x < 2048) :
    s.getReg .x0 + signExtend12 (BitVec.ofNat 12 x) = w x := by
  rw [offset_of_small hx,show s.getReg .x0 = 0#64 by rfl,BitVec.zero_add]

@[simp] theorem getWord32_setReg' (t : MachineState) (r : Reg) (v a : Word) :
    (t.setReg r v).getWord32 a = t.getWord32 a := by cases r <;> rfl
@[simp] theorem getWord32_setPC' (t : MachineState) (v a : Word) : (t.setPC v).getWord32 a = t.getWord32 a := rfl
@[simp] theorem getMem_setReg' (t : MachineState) (r : Reg) (v a : Word) : (t.setReg r v).getMem a = t.getMem a := by cases r <;> rfl
@[simp] theorem mem_setReg' (t : MachineState) (r : Reg) (v : Word) : (t.setReg r v).mem = t.mem := by cases r <;> rfl
@[simp] theorem getMem_setPC' (t : MachineState) (v a : Word) : (t.setPC v).getMem a = t.getMem a := rfl
@[simp] theorem mem_setPC' (t : MachineState) (v : Word) : (t.setPC v).mem = t.mem := rfl

theorem setByte_mem {s t : MachineState} (h : t.mem = s.mem) (a : Word) (b : BitVec 8) :
    (t.setByte a b).mem = (s.setByte a b).mem := by
  unfold MachineState.setByte MachineState.setMem MachineState.getMem
  rw [h]

theorem sltu_lit (X : Word) :
    ((if BitVec.ult (0#64) X then (1 : Word) else 0).truncate 8) = lit (decide (X ≠ 0)) := by
  by_cases h : X = 0
  · subst h; rfl
  · have u : BitVec.ult (0#64) X = true := by
      unfold BitVec.ult
      apply decide_eq_true
      have : X.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      show 0 < X.toNat; omega
    rw [u]; simp [lit]; exact h

theorem valid_at {x n : Nat} (hx : x + n ≤ 2048) (al : x % n = 0) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    accessValid (w x) n = true := by
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat] <;> all_goals (try omega)

def anyB (s : MachineState) (A n : Nat) : Bool := decide (∃ i, i < n ∧ mb s (A+i) ≠ 0)

theorem anyB_false {s : MachineState} {A n : Nat} : anyB s A n = false ↔ ∀ i, i < n → mb s (A+i) = 0 := by
  unfold anyB
  rw [decide_eq_false_iff_not]
  constructor
  · intro h i hi; by_contra c; exact h ⟨i,hi,c⟩
  · rintro h ⟨i,hi,c⟩; exact c (h i hi)

/-- T-mark shape A: `ld; lwu; or; sltu; sb` over the 12 bytes from `A` (`A ≡ 0 mod 8`). -/
theorem markA (s : MachineState) {A T : Nat} (al : A % 8 = 0) (hA : A + 16 ≤ 2048) (hT : T < 2048) :
    let L := [Instr.LD .x1 .x0 (BitVec.ofNat 12 A), .LWU .x2 .x0 (BitVec.ofNat 12 (A+8)), .OR .x1 .x1 .x2,
      .SLTU .x1 .x0 .x1, .SB .x0 .x1 (BitVec.ofNat 12 T)]
    linearOK s L ∧ (seq s L).mem = (s.setByte (w T) (lit (anyB s A 12))).mem ∧
    ∀ r, r ≠ .x1 → r ≠ .x2 → (seq s L).getReg r = s.getReg r := by
  intro L
  have a1 := addr0 s (x := A) (by omega)
  have a2 := addr0 s (x := A+8) (by omega)
  have v1 : accessValid (w A) 8 = true := valid_at (by omega) (by omega) (by decide)
  have v2 : accessValid (w (A+8)) 4 = true := valid_at (by omega) (by omega) (by decide)
  have v3 : accessValid (w T) 1 = true := valid_at (by omega) (by omega) (by decide)
  have x0 : ∀ t : MachineState, t.getReg .x0 = 0#64 := fun _ => rfl
  have aT : ∀ t : MachineState, t.getReg .x0 + signExtend12 (BitVec.ofNat 12 T) = w T := fun t => addr0 t hT
  have aA : ∀ t : MachineState, t.getReg .x0 + signExtend12 (BitVec.ofNat 12 A) = w A := fun t => addr0 t (by omega)
  have aA8 : ∀ t : MachineState, t.getReg .x0 + signExtend12 (BitVec.ofNat 12 (A+8)) = w (A+8) := fun t => addr0 t (by omega)
  refine ⟨?_,?_,?_⟩
  · simp (disch := decide) only [L,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,pcPut,aT,aA,aA8,v1,v2,v3,↓reduceIte] <;> simp
  · simp (disch := decide) only [L,seq,List.foldl_cons,List.foldl_nil,execInstrBr,aT,aA,aA8,
      MachineState.getReg_setPC,MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne,
      getWord32_setReg',getWord32_setPC',getMem_setReg',getMem_setPC',mem_setPC']
    rw [setByte_mem (s := s) (by simp only [mem_setPC',mem_setReg'])]
    congr 2
    rw [show s.getReg .x0 = 0#64 from rfl,sltu_lit]
    congr 1
    have z1 := mem_zero s al (by omega)
    have z2 := word_zero s (b := A+8) (by omega) (by omega)
    apply Bool.eq_iff_iff.mpr
    have orz : ∀ x y : Word, (x ||| y = 0) ↔ (x = 0 ∧ y = 0) := fun x y => BitVec.or_eq_zero_iff
    rw [decide_eq_true_iff,ne_eq,orz,z1,z2]
    unfold anyB
    rw [decide_eq_true_iff]
    constructor
    · intro h
      by_contra c
      apply h
      refine ⟨fun i hi => ?_,fun i hi => ?_⟩
      · by_contra d; exact c ⟨i,by omega,d⟩
      · by_contra d; exact c ⟨8+i,by omega,by rw [← Nat.add_assoc]; exact d⟩
    · rintro ⟨i,hi,c⟩ ⟨h1,h2⟩
      by_cases q : i < 8
      · exact c (h1 i q)
      · have := h2 (i-8) (by omega); rw [show A+8+(i-8) = A+i by omega] at this; exact c this
  · intro r h1 h2
    simp only [L,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,getReg_setByte,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2)]

/-- T-mark shape B: `lwu; ld; or; sltu; sb` over the 12 bytes from `A` (`A ≡ 4 mod 8`). -/
theorem markB (s : MachineState) {A T : Nat} (al : A % 8 = 4) (hA : A + 16 ≤ 2048) (hT : T < 2048) :
    let L := [Instr.LWU .x1 .x0 (BitVec.ofNat 12 A), .LD .x2 .x0 (BitVec.ofNat 12 (A+4)), .OR .x1 .x1 .x2,
      .SLTU .x1 .x0 .x1, .SB .x0 .x1 (BitVec.ofNat 12 T)]
    linearOK s L ∧ (seq s L).mem = (s.setByte (w T) (lit (anyB s A 12))).mem ∧
    ∀ r, r ≠ .x1 → r ≠ .x2 → (seq s L).getReg r = s.getReg r := by
  intro L
  have a1 := addr0 s (x := A) (by omega)
  have v1 : accessValid (w A) 4 = true := valid_at (by omega) (by omega) (by decide)
  have v2 : accessValid (w (A+4)) 8 = true := valid_at (by omega) (by omega) (by decide)
  have v3 : accessValid (w T) 1 = true := valid_at (by omega) (by omega) (by decide)
  have x0 : ∀ t : MachineState, t.getReg .x0 = 0#64 := fun _ => rfl
  have aT : ∀ t : MachineState, t.getReg .x0 + signExtend12 (BitVec.ofNat 12 T) = w T := fun t => addr0 t hT
  have aA : ∀ t : MachineState, t.getReg .x0 + signExtend12 (BitVec.ofNat 12 A) = w A := fun t => addr0 t (by omega)
  have aA8 : ∀ t : MachineState, t.getReg .x0 + signExtend12 (BitVec.ofNat 12 (A+4)) = w (A+4) := fun t => addr0 t (by omega)
  refine ⟨?_,?_,?_⟩
  · simp (disch := decide) only [L,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,pcPut,aT,aA,aA8,v1,v2,v3,↓reduceIte] <;> simp
  · simp (disch := decide) only [L,seq,List.foldl_cons,List.foldl_nil,execInstrBr,aT,aA,aA8,
      MachineState.getReg_setPC,MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne,
      getWord32_setReg',getWord32_setPC',getMem_setReg',getMem_setPC',mem_setPC']
    rw [setByte_mem (s := s) (by simp only [mem_setPC',mem_setReg'])]
    congr 2
    rw [show s.getReg .x0 = 0#64 from rfl,sltu_lit]
    congr 1
    have z1 := word_zero s (b := A) (by omega) (by omega)
    have z2 := mem_zero s (a := A+4) (by omega) (by omega)
    apply Bool.eq_iff_iff.mpr
    have orz : ∀ x y : Word, (x ||| y = 0) ↔ (x = 0 ∧ y = 0) := fun x y => BitVec.or_eq_zero_iff
    rw [decide_eq_true_iff,ne_eq,orz,z1,z2]
    unfold anyB
    rw [decide_eq_true_iff]
    constructor
    · intro h
      by_contra c
      apply h
      refine ⟨fun i hi => ?_,fun i hi => ?_⟩
      · by_contra d; exact c ⟨i,by omega,d⟩
      · by_contra d; exact c ⟨4+i,by omega,by rw [← Nat.add_assoc]; exact d⟩
    · rintro ⟨i,hi,c⟩ ⟨h1,h2⟩
      by_cases q : i < 4
      · exact c (h1 i q)
      · have := h2 (i-4) (by omega); rw [show A+4+(i-4) = A+i by omega] at this; exact c this
  · intro r h1 h2
    simp only [L,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,getReg_setByte,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2)]

/-- T-mark shape C (`T_21`): `lwu; sltu; sb` over the 4 bytes from `A`. -/
theorem markC (s : MachineState) {A T : Nat} (al : A % 4 = 0) (hA : A + 16 ≤ 2048) (hT : T < 2048) :
    let L := [Instr.LWU .x1 .x0 (BitVec.ofNat 12 A), .SLTU .x1 .x0 .x1, .SB .x0 .x1 (BitVec.ofNat 12 T)]
    linearOK s L ∧ (seq s L).mem = (s.setByte (w T) (lit (anyB s A 4))).mem ∧
    ∀ r, r ≠ .x1 → r ≠ .x2 → (seq s L).getReg r = s.getReg r := by
  intro L
  have v1 : accessValid (w A) 4 = true := valid_at (by omega) (by omega) (by decide)
  have v3 : accessValid (w T) 1 = true := valid_at (by omega) (by omega) (by decide)
  have aT : ∀ t : MachineState, t.getReg .x0 + signExtend12 (BitVec.ofNat 12 T) = w T := fun t => addr0 t hT
  have aA : ∀ t : MachineState, t.getReg .x0 + signExtend12 (BitVec.ofNat 12 A) = w A := fun t => addr0 t (by omega)
  refine ⟨?_,?_,?_⟩
  · simp (disch := decide) only [L,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,pcPut,aT,aA,v1,v3,↓reduceIte] <;> simp
  · simp (disch := decide) only [L,seq,List.foldl_cons,List.foldl_nil,execInstrBr,aT,aA,
      MachineState.getReg_setPC,MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne,
      getWord32_setReg',getWord32_setPC',getMem_setReg',getMem_setPC',mem_setPC']
    rw [setByte_mem (s := s) (by simp only [mem_setPC',mem_setReg'])]
    congr 2
    rw [show s.getReg .x0 = 0#64 from rfl,sltu_lit]
    congr 1
    have z1 := word_zero s (b := A) al (by omega)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,ne_eq,z1]
    unfold anyB
    rw [decide_eq_true_iff]
    constructor
    · intro h; by_contra c; apply h; intro i hi; by_contra d; exact c ⟨i,hi,d⟩
    · rintro ⟨i,hi,c⟩ h1; exact c (h1 i hi)
  · intro r h1 h2
    simp only [L,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,getReg_setByte,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]

/-- U-mark: `ld; sltu; sb` over the 8 bytes from `A`. -/
theorem markU (s : MachineState) {A T : Nat} (al : A % 8 = 0) (hA : A + 16 ≤ 2048) (hT : T < 2048) :
    let L := [Instr.LD .x1 .x0 (BitVec.ofNat 12 A), .SLTU .x1 .x0 .x1, .SB .x0 .x1 (BitVec.ofNat 12 T)]
    linearOK s L ∧ (seq s L).mem = (s.setByte (w T) (lit (anyB s A 8))).mem ∧
    ∀ r, r ≠ .x1 → (seq s L).getReg r = s.getReg r := by
  intro L
  have v1 : accessValid (w A) 8 = true := valid_at (by omega) (by omega) (by decide)
  have v3 : accessValid (w T) 1 = true := valid_at (by omega) (by omega) (by decide)
  have aT : ∀ t : MachineState, t.getReg .x0 + signExtend12 (BitVec.ofNat 12 T) = w T := fun t => addr0 t hT
  have aA : ∀ t : MachineState, t.getReg .x0 + signExtend12 (BitVec.ofNat 12 A) = w A := fun t => addr0 t (by omega)
  refine ⟨?_,?_,?_⟩
  · simp (disch := decide) only [L,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,pcPut,aT,aA,v1,v3,↓reduceIte] <;> simp
  · simp (disch := decide) only [L,seq,List.foldl_cons,List.foldl_nil,execInstrBr,aT,aA,
      MachineState.getReg_setPC,MachineState.getReg_setReg_eq,MachineState.getReg_setReg_ne,
      getWord32_setReg',getWord32_setPC',getMem_setReg',getMem_setPC',mem_setPC']
    rw [setByte_mem (s := s) (by simp only [mem_setPC',mem_setReg'])]
    congr 2
    rw [show s.getReg .x0 = 0#64 from rfl,sltu_lit]
    congr 1
    have z1 := mem_zero s (a := A) al (by omega)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,ne_eq,z1]
    unfold anyB
    rw [decide_eq_true_iff]
    constructor
    · intro h; by_contra c; apply h; intro i hi; by_contra d; exact c ⟨i,hi,d⟩
    · rintro ⟨i,hi,c⟩ h1; exact c (h1 i hi)
  · intro r h1
    simp only [L,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,getReg_setByte,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]

theorem mb_congr {s t : MachineState} (h : t.mem = s.mem) (a : Nat) : mb t a = mb s a := by
  unfold mb MachineState.getByte MachineState.getMem; rw [h]

theorem mb_set (s : MachineState) {T a : Nat} (hT : T < 2048) (ha : a < 2048) (b : BitVec 8) :
    mb (s.setByte (w T) b) a = if T = a then b else mb s a := by
  unfold mb; exact getByte_setByte s (by omega) (by omega) b

theorem high_set (s : MachineState) {T : Nat} (hT : T < 2048) (b : BitVec 8) : high s (s.setByte (w T) b) := by
  intro a ha
  have ne : a ≠ alignToDword (w T) := by
    intro eq; rw [eq,align_toNat,w,BitVec.toNat_ofNat,two_pow_64] at ha; omega
  simp [MachineState.setByte,MachineState.setMem,ne]

theorem lit_ne_zero (b : Bool) : lit b ≠ 0 ↔ b = true := by cases b <;> decide

/-- The T mark read from the 12 (or 4) height-16 flags is `tMk`. -/
theorem anyB_tMk {s : MachineState} {gs : List Nat} {j : Nat} (hj : j < 22)
    (low : ∀ n, 256 ≤ n → n < 512 → mb s (1024+n) = lit (capIsMarked gs n 1)) :
    anyB s (1280+12*j) (2*P93.Open.nC j) = tMk gs j := by
  apply Bool.eq_iff_iff.mpr
  unfold anyB tMk
  rw [decide_eq_true_iff,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,c⟩
    rw [show 1280+12*j+i = 1024+(256+12*j+i) by omega,low _ (by omega) (by unfold P93.Open.nC at hi; omega),
      lit_ne_zero] at c
    refine ⟨i/2,List.mem_range.mpr (by omega),?_⟩
    unfold cMk
    rw [cap_marked_children,Bool.or_eq_true]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · left; rw [show 2*(128+(6*j+i/2)) = 256+12*j+i by omega]; exact c
    · right; rw [show 2*(128+(6*j+i/2))+1 = 256+12*j+i by omega]; exact c
  · rintro ⟨c,hc,m⟩
    rw [List.mem_range] at hc
    unfold cMk at m
    rw [cap_marked_children,Bool.or_eq_true] at m
    rcases m with m | m
    · refine ⟨2*c,by omega,?_⟩
      rw [show 1280+12*j+2*c = 1024+(256+12*j+2*c) by omega,low _ (by omega) (by unfold P93.Open.nC at hc; omega),
        lit_ne_zero]
      rw [show 256+12*j+2*c = 2*(128+(6*j+c)) by omega]; exact m
    · refine ⟨2*c+1,by omega,?_⟩
      rw [show 1280+12*j+(2*c+1) = 1024+(256+12*j+(2*c+1)) by omega,low _ (by omega) (by unfold P93.Open.nC at hc; omega),
        lit_ne_zero]
      rw [show 256+12*j+(2*c+1) = 2*(128+(6*j+c))+1 by omega]; exact m

/-- The U mark read from the dword of its five T marks is `uMk`. -/
theorem anyB_uMk {s : MachineState} {gs : List Nat} {u : Nat} (hu : u < 5)
    (tm : ∀ j, j < 22 → mb s (TA j) = lit (tMk gs j))
    (zero : ∀ i, P93.Open.nT u ≤ i → i < 8 → mb s (1056+8*u+i) = 0) :
    anyB s (1056+8*u) 8 = uMk gs u := by
  have ta : ∀ i, i < P93.Open.nT u → TA (5*u+i) = 1056+8*u+i := by
    intro i hi; unfold TA; unfold P93.Open.nT at hi; omega
  apply Bool.eq_iff_iff.mpr
  unfold anyB uMk
  rw [decide_eq_true_iff,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,c⟩
    by_cases q : i < P93.Open.nT u
    · rw [← ta i q,tm _ (by unfold P93.Open.nT at q; omega),lit_ne_zero] at c
      exact ⟨i,List.mem_range.mpr q,c⟩
    · exact absurd (zero i (by omega) hi) c
  · rintro ⟨i,hi,m⟩
    rw [List.mem_range] at hi
    refine ⟨i,by unfold P93.Open.nT at hi; omega,?_⟩
    rw [← ta i hi,tm _ (by unfold P93.Open.nT at hi; omega),lit_ne_zero]; exact m

theorem TA_inj {i j : Nat} (hi : i < 22) (hj : j < 22) (e : TA i = TA j) : i = j := by
  unfold TA at e; omega

theorem TA_lt (j : Nat) (hj : j < 22) : 1056 ≤ TA j ∧ TA j < 1096 := by unfold TA; omega

/-- State of the T-mark phase after `j` blocks, against the entry state `s0`. -/
def TInv (k : Nat) (gs : List Nat) (s0 : MachineState) (j : Nat) (s : MachineState) : Prop :=
  Base k s ∧ (∀ i, i < j → mb s (TA i) = lit (tMk gs i)) ∧
  (∀ a, a < 2048 → (∀ i, i < j → a ≠ TA i) → mb s a = mb s0 a) ∧ high s0 s

theorem tInv_step {k : Nat} {gs : List Nat} {s0 s : MachineState} {j q : Nat} (lim : k ≤ 16777216) (hj : j < 22)
    (low0 : ∀ n, 256 ≤ n → n < 512 → mb s0 (1024+n) = lit (capIsMarked gs n 1))
    (pc : At q s) (cov : covers q (tMark j) = true) (h : TInv k gs s0 j s) :
    SegR s (tMark j).length 0 (fun v => At (q + (tMark j).length) v ∧ TInv k gs s0 (j+1) v) := by
  obtain ⟨base,tm,fr,hh⟩ := h
  have low : ∀ n, 256 ≤ n → n < 512 → mb s (1024+n) = lit (capIsMarked gs n 1) := by
    intro n h1 h2
    rw [fr _ (by omega) (fun i hi => by have := TA_lt i (by omega); omega)]; exact low0 n h1 h2
  have tA := anyB_tMk hj low
  have hT : TA j < 2048 := by unfold TA; omega
  -- one shape lemma gives the effect
  have eff : ∃ L : List Instr, tMark j = L ∧ linearOK s L ∧ price L = L.length ∧
      (seq s L).mem = (s.setByte (w (TA j)) (lit (tMk gs j))).mem ∧
      ∀ r, r ≠ .x1 → r ≠ .x2 → (seq s L).getReg r = s.getReg r := by
    by_cases h21 : j < 21
    · rcases Nat.mod_two_eq_zero_or_one j with par | par
      · obtain ⟨ok,mem,keep⟩ := markA s (A := 1280+12*j) (T := TA j) (by omega) (by omega) hT
        refine ⟨_,?_,ok,rfl,?_,keep⟩
        · unfold tMark; rw [if_pos h21,if_pos par]; rfl
        · rw [mem,show 2*P93.Open.nC j = 12 by unfold P93.Open.nC; omega] at *; rw [tA]
      · obtain ⟨ok,mem,keep⟩ := markB s (A := 1280+12*j) (T := TA j) (by omega) (by omega) hT
        refine ⟨_,?_,ok,rfl,?_,keep⟩
        · unfold tMark; rw [if_pos h21,if_neg (by omega)]; rfl
        · rw [mem,show 2*P93.Open.nC j = 12 by unfold P93.Open.nC; omega] at *; rw [tA]
    · have e : j = 21 := by omega
      subst e
      obtain ⟨ok,mem,keep⟩ := markC s (A := 1280+12*21) (T := TA 21) (by decide) (by decide) hT
      refine ⟨_,?_,ok,rfl,?_,keep⟩
      · unfold tMark; rw [if_neg (by decide)]; rfl
      · rw [mem,show (4:Nat) = 2*P93.Open.nC 21 by decide,tA]
  obtain ⟨L,hL,ok,pr,mem,keep⟩ := eff
  rw [hL] at cov ⊢
  have run := straightR pc cov ok
  rw [pr] at run
  apply run.imp
  rintro _ ⟨pv,rfl⟩
  refine ⟨pv,⟨⟨(keep _ (by decide) (by decide)).trans base.trap,(keep _ (by decide) (by decide)).trans base.out,
    (keep _ (by decide) (by decide)).trans base.size,(keep _ (by decide) (by decide)).trans base.start,?_⟩,?_,?_,
    high_trans0 hh (fun a ha => by rw [mem]; exact high_set s hT _ a ha)⟩⟩
  · apply base.loaded.move lim
    intro a ha
    rw [mem]; exact high_set s hT _ a ha
  · intro i hi
    rw [mb_congr mem,mb_set s hT (by have := TA_lt i (by omega); omega)]
    by_cases e : i = j
    · subst e; rw [if_pos rfl]
    · rw [if_neg (fun x => e (TA_inj hj (show i < 22 by omega) x).symm),tm i (by omega)]
  · intro a ha ne
    rw [mb_congr mem,mb_set s hT ha,if_neg (fun x => ne j (by omega) x.symm),fr a ha (fun i hi => ne i (by omega))]

theorem tMark_len (j : Nat) : (tMark j).length = if j < 21 then 5 else 3 := by
  unfold tMark; split
  · split <;> rfl
  · rfl

theorem tMarks_len (m : Nat) : (tMarks m).length = sumR (fun j => if j < 21 then 5 else 3) 0 m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [tMarks,List.length_append,ih,tMark_len,sumR,Nat.zero_add]

theorem tmarks_run (m : Nat) {k : Nat} {gs : List Nat} {s0 s : MachineState} {p : Nat} (lim : k ≤ 16777216)
    (hm : m ≤ 22) (low0 : ∀ n, 256 ≤ n → n < 512 → mb s0 (1024+n) = lit (capIsMarked gs n 1))
    (pc : At p s) (cov : covers p (tMarks m) = true) (h : TInv k gs s0 0 s) :
    SegR s (tMarks m).length 0 (fun v => At (p + (tMarks m).length) v ∧ TInv k gs s0 m v) := by
  induction m with
  | zero => exact .refl ⟨pc,h⟩
  | succ m ih =>
    rw [tMarks,covers_append] at cov
    obtain ⟨c1,c2⟩ := cov
    rw [show (tMarks (m+1)).length = (tMarks m).length + (tMark m).length by simp [tMarks]]
    refine (ih (by omega) c1).bind (b := 0) ?_
    rintro v ⟨pv,hv⟩
    apply (tInv_step lim (by omega) low0 pv c2 hv).imp
    rintro u ⟨pu,hu⟩
    exact ⟨by rw [← Nat.add_assoc]; exact pu,hu⟩

def UInv (k : Nat) (gs : List Nat) (s0 : MachineState) (u : Nat) (s : MachineState) : Prop :=
  Base k s ∧ (∀ j, j < 22 → mb s (TA j) = lit (tMk gs j)) ∧ (∀ v, v < u → mb s (1040+v) = lit (uMk gs v)) ∧
  (∀ a, a < 2048 → (∀ j, j < 22 → a ≠ TA j) → (∀ v, v < u → a ≠ 1040+v) → mb s a = mb s0 a) ∧ high s0 s

theorem uInv_step {k : Nat} {gs : List Nat} {s0 s : MachineState} {u q : Nat} (lim : k ≤ 16777216) (hu : u < 5)
    (zero0 : ∀ n, 2 ≤ n → n < 256 → mb s0 (1024+n) = 0)
    (pc : At q s) (cov : covers q (uMark u) = true) (h : UInv k gs s0 u s) :
    SegR s 3 0 (fun v => At (q + 3) v ∧ UInv k gs s0 (u+1) v) := by
  obtain ⟨base,tm,um,fr,hh⟩ := h
  have zero : ∀ i, P93.Open.nT u ≤ i → i < 8 → mb s (1056+8*u+i) = 0 := by
    intro i h1 h2
    rw [fr _ (by omega) (fun j hj e => by unfold TA at e; unfold P93.Open.nT at h1; omega)
      (fun v hv => by omega),show 1056+8*u+i = 1024+(32+8*u+i) by omega]
    exact zero0 _ (by omega) (by omega)
  have uA := anyB_uMk hu tm zero
  obtain ⟨ok,mem,keep⟩ := markU s (A := 1056+8*u) (T := 1040+u) (by omega) (by omega) (by omega)
  have cov' : covers q [.LD .x1 .x0 (BitVec.ofNat 12 (1056+8*u)), .SLTU .x1 .x0 .x1,
      .SB .x0 .x1 (BitVec.ofNat 12 (1040+u))] = true := cov
  have run := straightR pc cov' ok
  apply run.imp
  rintro _ ⟨pv,rfl⟩
  rw [uA] at mem
  refine ⟨pv,⟨⟨(keep _ (by decide)).trans base.trap,(keep _ (by decide)).trans base.out,
    (keep _ (by decide)).trans base.size,(keep _ (by decide)).trans base.start,?_⟩,?_,?_,?_,
    high_trans0 hh (fun a ha => by rw [mem]; exact high_set s (by omega) _ a ha)⟩⟩
  · apply base.loaded.move lim
    intro a ha
    rw [mem]; exact high_set s (by omega) _ a ha
  · intro j hj
    have := TA_lt j hj
    rw [mb_congr mem,mb_set s (by omega) (by omega),if_neg (by omega),tm j hj]
  · intro v hv
    rw [mb_congr mem,mb_set s (by omega) (by omega)]
    by_cases e : v = u
    · subst e; rw [if_pos rfl]
    · rw [if_neg (by omega),um v (by omega)]
  · intro a ha n1 n2
    rw [mb_congr mem,mb_set s (by omega) ha,if_neg (fun x => n2 u (by omega) x.symm),
      fr a ha n1 (fun v hv => n2 v (by omega))]

theorem umarks_run (m : Nat) {k : Nat} {gs : List Nat} {s0 s : MachineState} {p : Nat} (lim : k ≤ 16777216)
    (hm : m ≤ 5) (zero0 : ∀ n, 2 ≤ n → n < 256 → mb s0 (1024+n) = 0)
    (pc : At p s) (cov : covers p (uMarks m) = true) (h : UInv k gs s0 0 s) :
    SegR s (3*m) 0 (fun v => At (p + 3*m) v ∧ UInv k gs s0 m v) := by
  induction m with
  | zero => exact .refl ⟨pc,h⟩
  | succ m ih =>
    rw [uMarks,covers_append] at cov
    obtain ⟨c1,c2⟩ := cov
    have len : (uMarks m).length = 3*m := by
      clear ih c1 c2; induction m with
      | zero => rfl
      | succ m ih2 => simp only [uMarks,List.length_append,ih2 (by omega)]; rfl
    rw [len] at c2
    rw [show 3*(m+1) = 3*m + 3 by ring]
    refine (ih (by omega) c1).bind (b := 0) ?_
    rintro v ⟨pv,hv⟩
    apply (uInv_step lim (by omega) zero0 pv c2 hv).imp
    rintro u ⟨pu,hu⟩
    exact ⟨by rw [← Nat.add_assoc]; exact pu,hu⟩

end C19B.Op
