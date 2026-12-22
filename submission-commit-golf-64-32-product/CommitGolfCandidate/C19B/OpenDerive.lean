import CommitGolfCandidate.C19B.OpenMark

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! The straight-line block after the mark loop. The loop stores the flags of the two lowest
levels. The flags of the nodes 32..255 are never stored: such a node covers 8, 4 or 2 consecutive
height-1 flag bytes, which are read as one dword, word or halfword. The flag of each node 31
down to 16 is derived from two dwords, and the flag of each node 15 down to 2 is the
disjunction of its two child flags, read as one halfword. -/
open GradedTwoPermutation.Sampling

theorem byte_w (s : MachineState) {x : Nat} (hx : x < 18446744073709551616) :
    s.getByte (BitVec.ofNat 64 x) = extractByte (s.getMem (BitVec.ofNat 64 (x - x % 8))) (x % 8) := by
  unfold MachineState.getByte
  rw [align_ofNat hx, byteOffset_ofNat hx]

theorem half_bytes (s : MachineState) {a : Nat} (al : a % 2 = 0) (ha : a + 2 ≤ 18446744073709551616) :
    (s.getHalfword (BitVec.ofNat 64 a)).toNat = (mb s a).toNat + 256 * (mb s (a+1)).toNat := by
  have ha' : a < 18446744073709551616 := by omega
  unfold mb MachineState.getHalfword
  rw [align_ofNat ha', byteOffset_ofNat ha', byte_w _ ha', byte_w _ (show a + 1 < 18446744073709551616 by omega),
    show a + 1 - (a + 1) % 8 = a - a % 8 by omega, show (a + 1) % 8 = a % 8 + 1 by omega]
  generalize s.getMem (BitVec.ofNat 64 (a - a % 8)) = v
  have hp : a % 8 / 2 < 4 := by omega
  have e : a % 8 = 2 * (a % 8 / 2) := by omega
  rw [e]
  generalize a % 8 / 2 = p at hp ⊢
  simp only [extractHalfword, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  interval_cases p <;> simp <;> omega

theorem lit_toNat (b : Bool) : (lit b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem lvl_unique {d e n : Nat} (hd : d ≤ 9) (he : e ≤ 9) (a : lvl d n) (b : lvl e n) : d = e := by
  unfold lvl at a b
  interval_cases d <;> interval_cases e <;> norm_num at a b ⊢ <;> omega

theorem lvl_upper {m : Nat} (lo : 2 ≤ m) (hi : m ≤ 15) : ∃ e, 5 ≤ e ∧ e ≤ 7 ∧ lvl (e+1) m := by
  have h : (m < 4) ∨ (4 ≤ m ∧ m < 8) ∨ (8 ≤ m) := by omega
  rcases h with h | h | h
  · exact ⟨7,by decide,by decide,by unfold lvl; norm_num; omega⟩
  · exact ⟨6,by decide,by decide,by unfold lvl; norm_num; omega⟩
  · exact ⟨5,by decide,by decide,by unfold lvl; norm_num; omega⟩

theorem child_lvl {e m : Nat} (he : e ≤ 7) (b : lvl (e+1) m) : lvl e (2*m) ∧ lvl e (2*m+1) := by
  have p : 2^(9-e) = 2*2^(9-(e+1)) := by
    rw [show 9-e=9-(e+1)+1 by omega,pow_succ,Nat.mul_comm]
  unfold lvl at *; omega

def keep1 (s t : MachineState) : Prop := ∀ r, r ≠ .x1 → t.getReg r = s.getReg r

/-- One derived flag. -/
theorem derive_once {s : MachineState} {m : Nat} {a b : Bool} (lo : 2 ≤ m) (hi : m ≤ 127)
    (fa : flag s (2*m) = lit a) (fb : flag s (2*m+1) = lit b) :
    linearOK s (derive m) ∧ keep1 s (seq s (derive m)) ∧ high s (seq s (derive m)) ∧
    ∀ n, n < 1024 → flag (seq s (derive m)) n = if n = m then lit (a || b) else flag s n := by
  have x0 (u : MachineState) : u.getReg .x0 = 0#64 := rfl
  have addr : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+2*m)) =
      BitVec.ofNat 64 (1024+2*m) := by
    rw [biasOff (by omega),x0,BitVec.zero_add]
  have valid : accessValid (BitVec.ofNat 64 (1024+2*m)) 2 = true := by
    simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  have hv : (s.getHalfword (BitVec.ofNat 64 (1024+2*m))).zeroExtend 64 =
      w ((if a then 1 else 0) + 256 * (if b then 1 else 0)) := by
    have hb := half_bytes s (a := 1024+2*m) (by omega) (by omega)
    unfold flag at fa fb
    rw [show 1024+2*m+1 = 1024+(2*m+1) by omega,fa,fb,lit_toNat,lit_toNat] at hb
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,hb]
    simp only [w,BitVec.toNat_ofNat,two_pow_64]
    all_goals (split <;> split <;> omega)
  let x : Word := w ((if a then 1 else 0) + 256 * (if b then 1 else 0))
  let y : Word := if BitVec.ult (0#64) x then 1 else 0
  have hy : y.truncate 8 = lit (a || b) := by
    cases a <;> cases b <;> rfl
  have addr2 (u : MachineState) : u.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+m)) =
      BitVec.ofNat 64 (1024+m) := by
    rw [biasOff (by omega),x0,BitVec.zero_add]
  have valid2 : accessValid (BitVec.ofNat 64 (1024+m)) 1 = true := by
    simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  let s1 := (s.setReg .x1 x).setPC (s.pc+4)
  let s2 := (s1.setReg .x1 y).setPC (s1.pc+4)
  let s3 := (s2.setByte (BitVec.ofNat 64 (1024+m)) (lit (a || b))).setPC (s2.pc+4)
  have e1 : execInstrBr s (.LHU .x1 .x0 (BitVec.ofNat 12 (1024+2*m))) = s1 := by
    simp only [execInstrBr,addr,hv,s1,x]
  have e2 : execInstrBr s1 (.SLTU .x1 .x0 .x1) = s2 := by
    simp only [execInstrBr,s2,y,x0]
    rfl
  have e3 : execInstrBr s2 (.SB .x0 .x1 (BitVec.ofNat 12 (1024+m))) = s3 := by
    simp only [execInstrBr,addr2,s3]
    rw [show s2.getReg .x1 = y from rfl,hy]
  have run : seq s (derive m) = s3 := by
    simp only [seq,derive,List.foldl_cons,List.foldl_nil,e1,e2,e3]
  have mem2 : s2.mem = s.mem := rfl
  rw [run]
  refine ⟨?_,?_,?_,?_⟩
  · rw [derive,linearOK,e1,linearOK,e2,linearOK,e3,linearOK]
    refine ⟨by simp,?_,rfl,Nat.le_refl 1,by simp,?_,rfl,by decide,by simp,?_,rfl,Nat.le_refl 1,trivial⟩
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,addr,valid,↓reduceIte,e1]
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,e2]
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,addr2,valid2,↓reduceIte,e3]
  · intro r hr
    simp only [s3,s2,s1,MachineState.getReg_setPC,getReg_setByte,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · intro c hc
    have ne : c ≠ alignToDword (BitVec.ofNat 64 (1024+m)) := by
      intro eq; rw [eq,align_toNat,BitVec.toNat_ofNat,two_pow_64] at hc; omega
    change (s2.setByte (BitVec.ofNat 64 (1024+m)) (lit (a || b))).mem c = s.mem c
    simp only [MachineState.setByte,MachineState.setMem,beq_iff_eq,ne,↓reduceIte]
    rfl
  · intro n hn
    change (s2.setByte (BitVec.ofNat 64 (1024+m)) (lit (a || b))).getByte (BitVec.ofNat 64 (1024+n)) = _
    rw [getByte_setByte _ (by omega) (by omega)]
    by_cases h : n = m
    · subst h; rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right (by omega),ite_eq_right h]; rfl

theorem down_len (c : Nat) : (down c).length = 3*c ∧ price (down c) = 3*c := by
  induction c with
  | zero => exact ⟨rfl,rfl⟩
  | succ c ih =>
    simp only [down,derive,List.cons_append,List.nil_append,price,instructionCycles,
      List.length_cons,ih.1,ih.2]
    constructor <;> omega

theorem linear_append {s : MachineState} {l r : List Instr} (a : linearOK s l)
    (b : linearOK (seq s l) r) : linearOK s (l++r) := by
  induction l generalizing s with
  | nil => exact b
  | cons i l ih =>
    rw [List.cons_append,linearOK]
    rw [linearOK] at a
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,ih a.2.2.2.2 b⟩

/-- Stored flags of all nodes from `c+2` upward follow the groups. -/
def Upper (c : Nat) (s : MachineState) (gs : List Nat) : Prop :=
  ∀ d n, d ≤ 8 → (d ≤ 1 ∨ 5 ≤ d) → lvl d n → c+2 ≤ n → flag s n = lit (capIsMarked gs n d)

theorem down_effect (c : Nat) (s : MachineState) (gs : List Nat) (hc : c ≤ 14)
    (u : Upper c s gs) :
    linearOK s (down c) ∧ Upper 0 (seq s (down c)) gs ∧ keep1 s (seq s (down c)) ∧
    high s (seq s (down c)) ∧ flag (seq s (down c)) 1 = flag s 1 := by
  induction c generalizing s with
  | zero => exact ⟨trivial,u,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  | succ c ih =>
    obtain ⟨e,e5,he,lv⟩ := lvl_upper (m := c+2) (by omega) (by omega)
    obtain ⟨l0,l1⟩ := child_lvl he lv
    obtain ⟨ok,keep,hmem,hflag⟩ := derive_once (s := s) (m := c+2) (by omega) (by omega)
      (u e _ (by omega) (Or.inr e5) l0 (by omega)) (u e _ (by omega) (Or.inr e5) l1 (by omega))
    have next : Upper c (seq s (derive (c+2))) gs := by
      intro d n hd dk b hn
      rw [hflag n (lvl_lt b)]
      by_cases h : n = c+2
      · subst h
        have de : d = e+1 := lvl_unique (by omega) (by omega) b lv
        subst de
        rw [ite_eq_left rfl,cap_marked_children]
      · rw [ite_eq_right h]; exact u d n hd dk b (by omega)
    obtain ⟨ok',up,keep',hmem',root⟩ := ih (seq s (derive (c+2))) (by omega) next
    have sq : seq s (down (c+1)) = seq (seq s (derive (c+2))) (down c) := by
      simp only [down,seq,List.foldl_append]
    rw [sq]
    refine ⟨linear_append ok ok',up,fun r hr => (keep' r hr).trans (keep r hr),
      fun a ha => (hmem' a ha).trans (hmem a ha),?_⟩
    rw [root,hflag 1 (by decide),ite_eq_right (by omega)]

/-! ### Wide reads of the height-1 flags -/

theorem word_halves (s : MachineState) {a : Nat} (al : a % 4 = 0)
    (ha : a + 4 ≤ 18446744073709551616) :
    (s.getWord32 (BitVec.ofNat 64 a)).toNat = (s.getHalfword (BitVec.ofNat 64 a)).toNat +
      65536 * (s.getHalfword (BitVec.ofNat 64 (a+2))).toNat := by
  have ha' : a < 18446744073709551616 := by omega
  have hb' : a + 2 < 18446744073709551616 := by omega
  unfold MachineState.getWord32 MachineState.getHalfword
  rw [align_ofNat ha', byteOffset_ofNat ha', align_ofNat hb', byteOffset_ofNat hb',
    show a + 2 - (a + 2) % 8 = a - a % 8 by omega, show (a + 2) % 8 = a % 8 + 2 by omega]
  generalize s.getMem (BitVec.ofNat 64 (a - a % 8)) = v
  have hp : a % 8 / 4 < 2 := by omega
  have e : a % 8 = 4 * (a % 8 / 4) := by omega
  rw [e]
  generalize a % 8 / 4 = p at hp ⊢
  simp only [extractWord32, extractHalfword, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  interval_cases p <;> simp <;> omega

theorem dword_words (s : MachineState) {a : Nat} (al : a % 8 = 0)
    (ha : a + 8 ≤ 18446744073709551616) :
    (s.getMem (BitVec.ofNat 64 a)).toNat = (s.getWord32 (BitVec.ofNat 64 a)).toNat +
      4294967296 * (s.getWord32 (BitVec.ofNat 64 (a+4))).toNat := by
  have ha' : a < 18446744073709551616 := by omega
  have hb' : a + 4 < 18446744073709551616 := by omega
  unfold MachineState.getWord32
  rw [align_ofNat ha', byteOffset_ofNat ha', align_ofNat hb', byteOffset_ofNat hb',
    show a + 4 - (a + 4) % 8 = a by omega, show (a + 4) % 8 = 4 by omega, al, Nat.sub_zero]
  generalize s.getMem (BitVec.ofNat 64 a) = v
  have lt := v.isLt
  simp only [extractWord32, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  norm_num
  omega

/-- The value of the `2^j` height-1 flag bytes below the node `c`, which is `j` levels above. -/
def lowSum (s : MachineState) : Nat → Nat → Nat
  | c, 0 => (flag s c).toNat
  | c, j+1 => lowSum s (2*c) j + 2^(8*2^j) * lowSum s (2*c+1) j

def lowAny (gs : List Nat) : Nat → Nat → Bool
  | c, 0 => capIsMarked gs c 1
  | c, j+1 => lowAny gs (2*c) j || lowAny gs (2*c+1) j

theorem lowAny_eq (gs : List Nat) (c j : Nat) : lowAny gs c j = capIsMarked gs c (j+1) := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => rw [lowAny,ih,ih,← cap_marked_children]

theorem lowSum_congr {s t : MachineState} (h : t.mem = s.mem) (c j : Nat) :
    lowSum t c j = lowSum s c j := by
  induction j generalizing c with
  | zero =>
    unfold lowSum flag mb MachineState.getByte MachineState.getMem
    rw [h]
  | succ j ih => rw [lowSum,lowSum,ih,ih]

/-- A wide read is positive precisely when the node is marked. -/
theorem lowSum_spec {s : MachineState} {gs : List Nat}
    (low : ∀ n, lvl 1 n → flag s n = lit (capIsMarked gs n 1)) (j : Nat) {c : Nat}
    (hj : j ≤ 7) (lv : lvl (j+1) c) :
    255 * lowSum s c j < 2^(8*2^j) ∧ (0 < lowSum s c j ↔ capIsMarked gs c (j+1) = true) := by
  induction j generalizing c with
  | zero =>
    rw [lowSum,low c lv,lit_toNat]
    cases capIsMarked gs c 1 <;> simp
  | succ j ih =>
    obtain ⟨l0,l1⟩ := child_lvl (e := j+1) (by omega) lv
    obtain ⟨a,pa⟩ := ih (by omega) l0
    obtain ⟨b,pb⟩ := ih (by omega) l1
    have hP : 0 < 2^(8*2^j) := Nat.two_pow_pos _
    have sq : 2^(8*2^(j+1)) = 2^(8*2^j) * 2^(8*2^j) := by
      rw [show 8*2^(j+1) = 8*2^j + 8*2^j by rw [pow_succ]; omega,pow_add]
    have top : 2^(8*2^j) * (255 * lowSum s (2*c+1) j) + 2^(8*2^j) ≤ 2^(8*2^j) * 2^(8*2^j) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ b
    have e : 255 * (lowSum s (2*c) j + 2^(8*2^j) * lowSum s (2*c+1) j) =
        255 * lowSum s (2*c) j + 2^(8*2^j) * (255 * lowSum s (2*c+1) j) := by
      rw [Nat.mul_add,Nat.mul_left_comm]
    have pos : 0 < 2^(8*2^j) * lowSum s (2*c+1) j ↔ 0 < lowSum s (2*c+1) j := by
      constructor
      · intro h; by_contra z
        rw [show lowSum s (2*c+1) j = 0 by omega,Nat.mul_zero] at h
        exact absurd h (lt_irrefl 0)
      · intro h; exact Nat.mul_pos hP h
    rw [lowSum,sq,cap_marked_children,Bool.or_eq_true,← pa,← pb]
    constructor
    · rw [e]; omega
    · rw [← pos]; omega

theorem read1 (s : MachineState) {c : Nat} (hc : c ≤ 255) :
    (s.getHalfword (BitVec.ofNat 64 (1024+2*c))).toNat = lowSum s c 1 := by
  have hb := half_bytes s (a := 1024+2*c) (by omega) (by omega)
  rw [hb,lowSum,lowSum,lowSum]
  unfold flag
  rw [show 1024+2*c+1 = 1024+(2*c+1) by omega]
  norm_num

theorem read2 (s : MachineState) {c : Nat} (hc : c ≤ 127) :
    (s.getWord32 (BitVec.ofNat 64 (1024+4*c))).toNat = lowSum s c 2 := by
  have hb := word_halves s (a := 1024+4*c) (by omega) (by omega)
  have x := read1 s (c := 2*c) (by omega)
  have y := read1 s (c := 2*c+1) (by omega)
  rw [show 1024+2*(2*c) = 1024+4*c by omega] at x
  rw [show 1024+2*(2*c+1) = 1024+4*c+2 by omega] at y
  rw [hb,x,y]
  conv_rhs => rw [lowSum]
  norm_num

theorem read3 (s : MachineState) {c : Nat} (hc : c ≤ 63) :
    (s.getMem (BitVec.ofNat 64 (1024+8*c))).toNat = lowSum s c 3 := by
  have hb := dword_words s (a := 1024+8*c) (by omega) (by omega)
  have x := read2 s (c := 2*c) (by omega)
  have y := read2 s (c := 2*c+1) (by omega)
  rw [show 1024+4*(2*c) = 1024+8*c by omega] at x
  rw [show 1024+4*(2*c+1) = 1024+8*c+4 by omega] at y
  rw [hb,x,y]
  conv_rhs => rw [lowSum]
  norm_num

theorem sltu_w {n : Nat} (h : n < 18446744073709551616) :
    (if BitVec.ult (0#64) (w n) then (1 : Word) else 0) = w (if 0 < n then 1 else 0) := by
  by_cases z : n = 0
  · subst z; rfl
  · have lt : (0#64).toNat < (w n).toNat := by
      rw [show (0#64).toNat = 0 from rfl]
      simp only [w,BitVec.toNat_ofNat,two_pow_64]
      omega
    have u : BitVec.ult (0#64) (w n) = true := by
      unfold BitVec.ult; exact decide_eq_true lt
    rw [u,ite_eq_left rfl,ite_eq_left (by omega)]
    rfl

theorem ld_cost (j : Nat) (rd : Reg) (off : BitVec 12) :
    instructionCycles (.base (ldI j rd off)) = 1 ∧ ldI j rd off ≠ .ECALL := by
  unfold ldI
  split
  · exact ⟨rfl,by simp⟩
  · split
    · exact ⟨rfl,by simp⟩
    · exact ⟨rfl,by simp⟩

theorem ld_cycles (j : Nat) (rd : Reg) (off : BitVec 12) :
    instructionCycles (.base (ldI j rd off)) = 1 := (ld_cost j rd off).1

/-- One wide load: the register receives the value of the flag bytes below the node `c`. -/
theorem ld_step (s : MachineState) {j c : Nat} (rd : Reg) (h1 : 1 ≤ j) (h3 : j ≤ 3)
    (lv : lvl (j+1) c) :
    execInstrBr s (ldI j rd (BitVec.ofNat 12 (1024+span j*c))) =
      (s.setReg rd (w (lowSum s c j))).setPC (s.pc+4) ∧
    ordinaryStep s (.base (ldI j rd (BitVec.ofNat 12 (1024+span j*c)))) =
      some (execInstrBr s (ldI j rd (BitVec.ofNat 12 (1024+span j*c)))) := by
  have x0 : s.getReg .x0 = 0#64 := rfl
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · have hc : c ≤ 255 := by unfold lvl at lv; norm_num at lv; omega
    have addr : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+2*c)) =
        BitVec.ofNat 64 (1024+2*c) := by rw [biasOff (by omega),x0,BitVec.zero_add]
    have valid : accessValid (BitVec.ofNat 64 (1024+2*c)) 2 = true := by
      simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
    have hv : (s.getHalfword (BitVec.ofNat 64 (1024+2*c))).zeroExtend 64 = w (lowSum s c 1) := by
      rw [← read1 s hc]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
    constructor
    · show execInstrBr s (.LHU rd .x0 (BitVec.ofNat 12 (1024+2*c))) = _
      simp only [execInstrBr,addr,hv]
    · show ordinaryStep s (.base (.LHU rd .x0 (BitVec.ofNat 12 (1024+2*c)))) = _
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,addr,valid,↓reduceIte]
      rfl
  · have hc : c ≤ 127 := by unfold lvl at lv; norm_num at lv; omega
    have addr : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+4*c)) =
        BitVec.ofNat 64 (1024+4*c) := by rw [biasOff (by omega),x0,BitVec.zero_add]
    have valid : accessValid (BitVec.ofNat 64 (1024+4*c)) 4 = true := by
      simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
    have hv : (s.getWord32 (BitVec.ofNat 64 (1024+4*c))).zeroExtend 64 = w (lowSum s c 2) := by
      rw [← read2 s hc]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,w,BitVec.toNat_ofNat]
    constructor
    · show execInstrBr s (.LWU rd .x0 (BitVec.ofNat 12 (1024+4*c))) = _
      simp only [execInstrBr,addr,hv]
    · show ordinaryStep s (.base (.LWU rd .x0 (BitVec.ofNat 12 (1024+4*c)))) = _
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,addr,valid,↓reduceIte]
      rfl
  · have hc : c ≤ 63 := by unfold lvl at lv; norm_num at lv; omega
    have addr : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+8*c)) =
        BitVec.ofNat 64 (1024+8*c) := by rw [biasOff (by omega),x0,BitVec.zero_add]
    have valid : accessValid (BitVec.ofNat 64 (1024+8*c)) 8 = true := by
      simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
    have hv : s.getMem (BitVec.ofNat 64 (1024+8*c)) = w (lowSum s c 3) := by
      rw [← read3 s hc]
      apply BitVec.eq_of_toNat_eq
      simp only [w,BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
    constructor
    · show execInstrBr s (.LD rd .x0 (BitVec.ofNat 12 (1024+8*c))) = _
      simp only [execInstrBr,addr,hv]
    · show ordinaryStep s (.base (.LD rd .x0 (BitVec.ofNat 12 (1024+8*c)))) = _
      simp only [ordinaryStep,memoryArgumentsValid,memAccess,addr,valid,↓reduceIte]
      rfl

def keep12 (s t : MachineState) : Prop := ∀ r, r ≠ .x1 → r ≠ .x2 → t.getReg r = s.getReg r

/-- One flag of the nodes 31..16, derived from its sixteen height-1 flag bytes. -/
theorem wide_once {s : MachineState} {gs : List Nat} {n : Nat} (lo : 16 ≤ n) (hi : n ≤ 31)
    (low : ∀ c, lvl 1 c → flag s c = lit (capIsMarked gs c 1)) :
    linearOK s (wide n) ∧ keep12 s (seq s (wide n)) ∧ high s (seq s (wide n)) ∧
    ∀ c, c < 1024 → flag (seq s (wide n)) c =
      if c = n then lit (capIsMarked gs n 5) else flag s c := by
  have lv : lvl 5 n := by unfold lvl; norm_num; omega
  obtain ⟨l0,l1⟩ := child_lvl (e := 4) (by decide) lv
  obtain ⟨ba,pa⟩ := lowSum_spec low 3 (by decide) l0
  obtain ⟨bb,pb⟩ := lowSum_spec low 3 (by decide) l1
  let a := lowSum s (2*n) 3
  let b := lowSum s (2*n+1) 3
  have ba' : 255 * a < 18446744073709551616 := ba
  have bb' : 255 * b < 18446744073709551616 := bb
  obtain ⟨e1,o1⟩ := ld_step s .x1 (by decide) (by decide) l0
  let s1 := (s.setReg .x1 (w a)).setPC (s.pc+4)
  obtain ⟨e2,o2⟩ := ld_step s1 .x2 (by decide) (by decide) l1
  rw [lowSum_congr (show s1.mem = s.mem from rfl)] at e2
  let s2 := (s1.setReg .x2 (w b)).setPC (s1.pc+4)
  let s3 := (s2.setReg .x1 (w (a+b))).setPC (s2.pc+4)
  let s4 := (s3.setReg .x1 (w (if 0 < a+b then 1 else 0))).setPC (s3.pc+4)
  let f : BitVec 8 := lit (capIsMarked gs n 5)
  let s5 := (s4.setByte (BitVec.ofNat 64 (1024+n)) f).setPC (s4.pc+4)
  have e3 : execInstrBr s2 (.ADD .x1 .x1 .x2) = s3 := by
    simp only [execInstrBr,s3]
    rw [show s2.getReg .x1 = w a from rfl,show s2.getReg .x2 = w b from rfl,
      BitVec.ofNat_add_ofNat]
  have e4 : execInstrBr s3 (.SLTU .x1 .x0 .x1) = s4 := by
    simp only [execInstrBr,s4]
    rw [show s3.getReg .x0 = 0#64 from rfl,show s3.getReg .x1 = w (a+b) from rfl,
      sltu_w (by omega)]
  have hy : (w (if 0 < a+b then 1 else 0) : Word).truncate 8 = f := by
    have ia : (0 < a ↔ capIsMarked gs (2*n) 4 = true) := pa
    have ib : (0 < b ↔ capIsMarked gs (2*n+1) 4 = true) := pb
    show _ = lit (capIsMarked gs n (4+1))
    rw [cap_marked_children]
    cases x : capIsMarked gs (2*n) 4 <;> cases y : capIsMarked gs (2*n+1) 4 <;>
      simp only [x,y,Bool.false_eq_true,iff_false,iff_true,not_lt,Nat.le_zero_eq] at ia ib
    · rw [ite_eq_right (by omega)]; rfl
    · rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_left (by omega)]; rfl
  have addr2 (u : MachineState) : u.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+n)) =
      BitVec.ofNat 64 (1024+n) := by
    rw [biasOff (by omega),show u.getReg .x0 = 0#64 from rfl,BitVec.zero_add]
  have valid2 : accessValid (BitVec.ofNat 64 (1024+n)) 1 = true := by
    simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  have e5 : execInstrBr s4 (.SB .x0 .x1 (BitVec.ofNat 12 (1024+n))) = s5 := by
    simp only [execInstrBr,addr2,s5]
    rw [show s4.getReg .x1 = w (if 0 < a+b then 1 else 0) from rfl,hy]
  have run : seq s (wide n) = s5 := by
    simp only [seq,wide,List.foldl_cons,List.foldl_nil,e1,e2,e3,e4,e5,a,b,s1,s2]
  rw [run]
  refine ⟨?_,?_,?_,?_⟩
  · rw [wide,linearOK,e1,linearOK,e2,linearOK,e3,linearOK,e4,linearOK,e5,linearOK]
    refine ⟨(ld_cost ..).2,o1.trans (congrArg some e1),rfl,Nat.le_of_eq (ld_cost ..).1.symm,
      (ld_cost ..).2,o2.trans (congrArg some e2),rfl,Nat.le_of_eq (ld_cost ..).1.symm,
      by simp,?_,rfl,by decide,by simp,?_,rfl,by decide,by simp,?_,rfl,Nat.le_refl 1,trivial⟩
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte]
      exact congrArg some e3
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte,e4]
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,addr2,valid2,↓reduceIte,e5]
  · intro r h1 h2
    simp only [s5,s4,s3,s2,s1,MachineState.getReg_setPC,getReg_setByte,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2)]
  · intro c hc
    have ne : c ≠ alignToDword (BitVec.ofNat 64 (1024+n)) := by
      intro eq; rw [eq,align_toNat,BitVec.toNat_ofNat,two_pow_64] at hc; omega
    change (s4.setByte (BitVec.ofNat 64 (1024+n)) f).mem c = s.mem c
    simp only [MachineState.setByte,MachineState.setMem,beq_iff_eq,ne,↓reduceIte]
    rfl
  · intro c hc
    change (s4.setByte (BitVec.ofNat 64 (1024+n)) f).getByte (BitVec.ofNat 64 (1024+c)) = _
    rw [getByte_setByte _ (by omega) (by omega)]
    by_cases h : c = n
    · subst h; rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right (by omega),ite_eq_right h]; rfl

/-- The two lowest levels are stored, and so are the nodes from `c+16` to 31. -/
def Mid (c : Nat) (s : MachineState) (gs : List Nat) : Prop :=
  (∀ d n, d ≤ 1 → lvl d n → flag s n = lit (capIsMarked gs n d)) ∧
  ∀ n, c+16 ≤ n → n ≤ 31 → flag s n = lit (capIsMarked gs n 5)

theorem wides_effect (c : Nat) (s : MachineState) (gs : List Nat) (hc : c ≤ 16)
    (u : Mid c s gs) :
    linearOK s (wides c) ∧ Mid 0 (seq s (wides c)) gs ∧ keep12 s (seq s (wides c)) ∧
    high s (seq s (wides c)) ∧ flag (seq s (wides c)) 1 = flag s 1 := by
  induction c generalizing s with
  | zero => exact ⟨trivial,u,fun _ _ _ => rfl,fun _ _ => rfl,rfl⟩
  | succ c ih =>
    obtain ⟨ok,keep,hmem,hflag⟩ := wide_once (s := s) (gs := gs) (n := c+16) (by omega) (by omega)
      (fun x lx => u.1 1 x (Nat.le_refl 1) lx)
    have next : Mid c (seq s (wide (c+16))) gs := by
      refine ⟨fun d n hd b => ?_,fun n lo hi => ?_⟩
      · rw [hflag n (lvl_lt b),ite_eq_right ?_]
        · exact u.1 d n hd b
        · have big : 256 ≤ n := by
            unfold lvl at b
            interval_cases d <;> norm_num at b <;> omega
          omega
      · rw [hflag n (by omega)]
        by_cases h : n = c+16
        · subst h; rw [ite_eq_left rfl]
        · rw [ite_eq_right h]; exact u.2 n (by omega) hi
    obtain ⟨ok',up,keep',hmem',root⟩ := ih (seq s (wide (c+16))) (by omega) next
    have sq : seq s (wides (c+1)) = seq (seq s (wide (c+16))) (wides c) := by
      simp only [wides,seq,List.foldl_append]
    rw [sq]
    refine ⟨linear_append ok ok',up,fun r h1 h2 => (keep' r h1 h2).trans (keep r h1 h2),
      fun a ha => (hmem' a ha).trans (hmem a ha),?_⟩
    rw [root,hflag 1 (by decide),ite_eq_right (by omega)]

theorem wides_len (c : Nat) : (wides c).length = 5*c ∧ price (wides c) = 5*c := by
  induction c with
  | zero => exact ⟨rfl,rfl⟩
  | succ c ih =>
    simp only [wides,wide,List.cons_append,List.nil_append,price,ld_cycles,
      List.length_cons,ih.1,ih.2]
    simp only [instructionCycles]
    constructor <;> omega

theorem price_append (l r : List Instr) : price (l++r) = price l + price r := by
  induction l with
  | nil => simp [price]
  | cons i l ih => simp only [List.cons_append,price,ih]; omega

theorem fill_len : fill.length = 122 ∧ price fill = 122 := by
  unfold fill
  rw [List.length_append,price_append,(wides_len 16).1,(wides_len 16).2,(down_len 14).1,
    (down_len 14).2]
  exact ⟨rfl,rfl⟩

/-- The block after the loop turns the loop's flags into the marking the scan reads. -/
theorem derived {s : MachineState} {k : Nat} {gs : List Nat} (b : Base k s) (m : LowMarks s gs)
    (lim : k ≤ 16777216) :
    linearOK s fill ∧ Base k (seq s fill) ∧ WideMarks (seq s fill) gs ∧ high s (seq s fill) := by
  have start : Mid 16 s gs := ⟨m.1,fun n lo hi => by omega⟩
  obtain ⟨ok,mid,keep,hmem,root⟩ := wides_effect 16 s gs le_rfl start
  have up0 : Upper 14 (seq s (wides 16)) gs := by
    intro d n hd dk lv hn
    rcases dk with d1 | d5
    · exact mid.1 d n d1 lv
    · have five : d = 5 ∧ n ≤ 31 := by
        unfold lvl at lv
        interval_cases d <;> norm_num at lv ⊢ <;> omega
      rw [five.1]
      exact mid.2 n (by omega) five.2
  obtain ⟨ok',up,keep',hmem',root'⟩ := down_effect 14 (seq s (wides 16)) gs le_rfl up0
  have sq : seq s fill = seq (seq s (wides 16)) (down 14) := by
    simp only [fill,seq,List.foldl_append]
  rw [sq]
  have reg : ∀ r, r ≠ .x1 → r ≠ .x2 →
      (seq (seq s (wides 16)) (down 14)).getReg r = s.getReg r :=
    fun r h1 h2 => (keep' r h1).trans (keep r h1 h2)
  have mem : high s (seq (seq s (wides 16)) (down 14)) :=
    fun a ha => (hmem' a ha).trans (hmem a ha)
  refine ⟨linear_append ok ok',⟨(reg _ (by decide) (by decide)).trans b.trap,
    (reg _ (by decide) (by decide)).trans b.out,(reg _ (by decide) (by decide)).trans b.size,
    (reg _ (by decide) (by decide)).trans b.start,b.loaded.move lim mem⟩,
    ⟨fun d n hd dk lv => up d n hd dk lv ?_,(root'.trans root).trans m.2.1,m.2.2⟩,mem⟩
  have two : 2 ≤ 2^(9-d) := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 9-d by omega)
    simpa using h
  unfold lvl at lv; omega

end C19B.Op
