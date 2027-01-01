import CommitGolfCandidate.C19B.OpenGenStore
import CommitGolfCandidate.C19B.OpenSegR
import CommitGolfCandidate.C19B.OpenSlot
import CommitGolfCandidate.P93.OpenCount

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
variable {M : MachineState}
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open GradedTwoPermutation.Sampling

/-! Machine lemmas of the generator G: queue invariant `GQ`, one append, branches, one height-17 block. -/

theorem qprice_mem {s t : MachineState} (mem : t.mem = s.mem) (r : Nat) :
    ∀ i, qprice t i r = qprice s i r := by
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro i
    simp only [qprice]
    rw [ih (i+2)]
    congr 2
    unfold hw MachineState.getHalfword MachineState.getMem
    rw [mem]

theorem qlist_mem {s t : MachineState} (mem : t.mem = s.mem) (r : Nat) :
    ∀ i, qlist t i r = qlist s i r := by
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro i
    simp only [qlist]
    rw [ih (i+2)]
    congr 1
    unfold hw MachineState.getHalfword MachineState.getMem
    rw [mem]

/-- The T and U mark bytes written by the mark phase of G. -/
def TUMarks (s : MachineState) (gs : List Nat) : Prop :=
  (∀ j, j < 22 → mb s (TA j) = lit (P93.Open.tMk gs j)) ∧ (∀ u, u < 5 → mb s (1040+u) = lit (P93.Open.uMk gs u))

theorem high_trans0 {s t v : MachineState} (h : high s t) (k : high t v) : high s v :=
  fun a ha => (k a ha).trans (h a ha)

theorem high_setHalfword (s : MachineState) {x : Word} (hx : x.toNat < 16384) (b : BitVec 16) :
    high s (s.setHalfword x b) := by
  intro a ha
  have ne : a ≠ alignToDword x := by
    intro eq; rw [eq,align_toNat] at ha; omega
  simp [MachineState.setHalfword,MachineState.setMem,ne]

/-- Queue invariant of G: `f` ids queued, `a` of 256 bits (`x6`), `l` of 230 bits (`x27`), price `P`. -/
structure GQ (M : MachineState) (k : Nat) (gs : List Nat) (f a l P : Nat) (L : List Nat) (s : MachineState) : Prop extends Base k s where
  low : ∀ d n, d ≤ 1 → lvl d n → flag s n = lit (capIsMarked gs n d)
  tu : TUMarks s gs
  begin : s.getReg .x20 = 8192
  endPtr : s.getReg .x21 = w (8192+2*f)
  wide : s.getReg .x6 = w a
  lower : s.getReg .x27 = w l
  price : qprice s 8192 f = P
  ids : qlist s 8192 f = L
  frame : high M s

theorem GQ.move {k f a l P : Nat} {L : List Nat} {gs : List Nat} {s t : MachineState} (h : GQ M k gs f a l P L s)
    (mem : t.mem = s.mem)
    (reg : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → t.getReg r = s.getReg r) :
    GQ M k gs f a l P L t :=
  ⟨⟨(reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.trap,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.out,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.size,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.start,
    fun j hj => by simpa [MachineState.getMem, mem] using h.loaded j hj⟩,
    fun d n hd b => by
      simpa [flag, mb, MachineState.getByte, MachineState.getMem, mem] using h.low d n hd b,
    ⟨fun j hj => by simpa [mb, MachineState.getByte, MachineState.getMem, mem] using h.tu.1 j hj,
     fun u hu => by simpa [mb, MachineState.getByte, MachineState.getMem, mem] using h.tu.2 u hu⟩,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.begin,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.endPtr,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.wide,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.lower,
    by rw [← h.price]; exact qprice_mem mem f 8192,
    by rw [← h.ids]; exact qlist_mem mem f 8192,
    fun x hx => (congrFun mem x).trans (h.frame x hx)⟩


/-- The three words of an append: `x3 = r + m`, store at `x21`, `x21 += 2`. -/
def push (r : Reg) (m : Nat) : List Instr :=
  [.ADDI .x3 r (BitVec.ofNat 12 m), .SH .x21 .x3 0, .ADDI .x21 .x21 2]

theorem push_ok {s : MachineState} {r : Reg} {m f : Nat} (size : f ≤ 1000)
    (endPtr : s.getReg .x21 = w (8192+2*f)) : linearOK s (push r m) := by
  have ok : accessValid (s.getReg .x21 + signExtend12 0) 2 = true := by
    rw [endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  simp (disch := decide) only [push,linearOK,
      ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,instructionCycles,pcPut,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      ok,↓reduceIte] <;> simp

theorem push_mem {s : MachineState} {r : Reg} {m f b : Nat} (hm : m < 2048) (hb : b ≤ 1)
    (endPtr : s.getReg .x21 = w (8192+2*f)) (x : s.getReg r = w b) (ne : r ≠ .x21) (ne3 : r ≠ .x3) :
    (seq s (push r m)).mem = (s.setHalfword (w (8192+2*f)) (BitVec.ofNat 16 (m+b))).mem := by
  have addr : s.getReg .x21 + signExtend12 0 = w (8192+2*f) := by
    rw [endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  have val : (s.getReg r + signExtend12 (BitVec.ofNat 12 m)).truncate 16 = BitVec.ofNat 16 (m+b) := by
    rw [offset_of_small hm,x]
    unfold w
    rw [BitVec.ofNat_add_ofNat,Nat.add_comm]
    simp [BitVec.truncate]
  rw [← addr,← val]
  rfl

theorem push_reg {s : MachineState} {r : Reg} {m : Nat} (q : Reg) (h3 : q ≠ .x3) (h21 : q ≠ .x21) :
    (seq s (push r m)).getReg q = s.getReg q := by
  simp only [seq,push,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
    getReg_setHalfword,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h3),
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h21)]

theorem push_end {s : MachineState} {r : Reg} {m f : Nat} (endPtr : s.getReg .x21 = w (8192+2*f)) :
    (seq s (push r m)).getReg .x21 = w (8192+2*(f+1)) := by
  simp (disch := decide) only [seq,push,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
    getReg_setHalfword,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
  rw [endPtr]
  change w (8192+2*f) + w 2 = _
  unfold w
  rw [BitVec.ofNat_add_ofNat,show 8192+2*f+2 = 8192+2*(f+1) by omega]

/-- One append keeps the invariant and adds the price of the id. -/
theorem push_state {s : MachineState} {r : Reg} {gs : List Nat} {k f a l P m b : Nat} {L : List Nat}
    (h : GQ M k gs f a l P L s) (lim : k ≤ 16777216) (size : f ≤ 1000) (hm : m < 2048) (hb : b ≤ 1)
    (x : s.getReg r = w b) (ne : r ≠ .x21) (ne3 : r ≠ .x3) :
    GQ M k gs (f+1) a l (P + nodePrice (m+b)) (L ++ [m+b]) (seq s (push r m)) := by
  have mem := push_mem (f := f) hm hb h.endPtr x ne ne3
  have lo : 8192 ≤ (w (8192+2*f)).toNat := by rw [w,BitVec.toNat_ofNat,two_pow_64]; omega
  have keep : ∀ x : Word, x.toNat < 8192 → (seq s (push r m)).mem x = s.mem x := by
    intro x hx
    rw [mem]
    exact setHalfword_low (by decide : 8192%8 = 0) lo x hx
  have byteK : ∀ n, n < 8192 → mb (seq s (push r m)) n = mb s n := by
    intro n hn
    simp only [mb,MachineState.getByte,MachineState.getMem]
    rw [keep _ (by rw [align_toNat,BitVec.toNat_ofNat,two_pow_64]; omega)]
  have ld := low_store h.loaded lim size _ rfl (BitVec.ofNat 16 (m+b))
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,⟨?_,?_⟩,?_,push_end h.endPtr,?_,?_,?_,?_,?_⟩
  · rw [push_reg _ (by decide) (by decide)]; exact h.trap
  · rw [push_reg _ (by decide) (by decide)]; exact h.out
  · rw [push_reg _ (by decide) (by decide)]; exact h.size
  · rw [push_reg _ (by decide) (by decide)]; exact h.start
  · intro j hj
    have := ld j hj
    simp only [MachineState.getMem] at this ⊢
    rw [mem]; exact this
  · intro d n hd lv
    have := lvl_lt lv
    unfold flag; rw [byteK _ (by omega)]; exact h.low d n hd lv
  · intro j hj
    rw [byteK _ (by unfold TA; omega)]; exact h.tu.1 j hj
  · intro u hu
    rw [byteK _ (by omega)]; exact h.tu.2 u hu
  · rw [push_reg _ (by decide) (by decide)]; exact h.begin
  · rw [push_reg _ (by decide) (by decide)]; exact h.wide
  · rw [push_reg _ (by decide) (by decide)]; exact h.lower
  · rw [qprice_mem mem,← h.price]
    have e := qprice_push (s := s) (i := 8192) (r := f) (y := m+b) (by decide) (by omega) (by omega)
    rw [show (8192+2*f) = 8192+2*f from rfl] at e
    exact e
  · rw [qlist_mem mem,← h.ids]
    exact qlist_push (s := s) (i := 8192) (r := f) (y := m+b) (by decide) (by omega) (by omega)
  · exact high_trans0 h.frame (fun x hx => by
      rw [mem]; exact high_setHalfword s (by rw [w,BitVec.toNat_ofNat,two_pow_64]; omega) _ x hx)

/-! ### Branches and counters -/

theorem tgt_fwd {q d : Nat} (hq : q + d < 20000) : tgt q (4*d) = some (q+d) := by
  unfold tgt
  rw [ite_eq_left (by omega)]; congr 1; omega

theorem beq_run {t : MachineState} {q d : Nat} {a b : Reg} {off : BitVec 13}
    (pt : At q t) (op : atWord q = some (.BEQ a b off)) (ho : (signExtend13 off).toNat = 4*d)
    (hq : q + d < 20000) :
    SegR t 1 0 (fun v => At (if t.getReg a = t.getReg b then q+d else q+1) v ∧ v.mem = t.mem ∧
      ∀ r, v.getReg r = t.getReg r) := by
  have fst : SegR t 1 0 (fun v => v = execInstrBr t (.BEQ a b off)) :=
    ordR (i := .BEQ a b off) pt op (by simp) rfl rfl (Nat.le_refl 1) rfl
  apply fst.imp
  rintro _ rfl
  simp only [execInstrBr]
  by_cases e : t.getReg a = t.getReg b
  · simp only [e,beq_self_eq_true,↓reduceIte]
    exact ⟨pc_branch pt _ ho (tgt_fwd hq),rfl,fun r => MachineState.getReg_setPC ..⟩
  · simp only [e,beq_iff_eq,↓reduceIte]
    exact ⟨pc_next pt (by omega),rfl,fun r => MachineState.getReg_setPC ..⟩

theorem bne_run {t : MachineState} {q d : Nat} {a b : Reg} {off : BitVec 13}
    (pt : At q t) (op : atWord q = some (.BNE a b off)) (ho : (signExtend13 off).toNat = 4*d)
    (hq : q + d < 20000) :
    SegR t 1 0 (fun v => At (if t.getReg a = t.getReg b then q+1 else q+d) v ∧ v.mem = t.mem ∧
      ∀ r, v.getReg r = t.getReg r) := by
  have fst : SegR t 1 0 (fun v => v = execInstrBr t (.BNE a b off)) :=
    ordR (i := .BNE a b off) pt op (by simp) rfl rfl (Nat.le_refl 1) rfl
  apply fst.imp
  rintro _ rfl
  simp only [execInstrBr]
  by_cases e : t.getReg a = t.getReg b
  · simp only [e,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
    exact ⟨pc_next pt (by omega),rfl,fun r => MachineState.getReg_setPC ..⟩
  · have : (t.getReg a != t.getReg b) = true := by simp [e]
    simp only [this,↓reduceIte]
    rw [if_neg e]
    exact ⟨pc_branch pt _ ho (tgt_fwd hq),rfl,fun r => MachineState.getReg_setPC ..⟩

theorem w_eq_iff {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : w x = w y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [w,BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at this
  · intro h; rw [h]

theorem lowOne (l : Nat) : w l + signExtend12 1 = w (l+1) := by
  change w l + w 1 = _
  unfold w
  rw [BitVec.ofNat_add_ofNat]

theorem inc_state {s : MachineState} {gs : List Nat} {k f a l P : Nat} {L : List Nat} (h : GQ M k gs f a l P L s) :
    GQ M k gs f a (l+1) P L (seq s [.ADDI .x27 .x27 1]) ∧
    ∀ r, r ≠ .x27 → (seq s [.ADDI .x27 .x27 1]).getReg r = s.getReg r := by
  have reg : ∀ r, r ≠ .x27 → (seq s [.ADDI .x27 .x27 1]).getReg r = s.getReg r := by
    intro r hr
    simp only [seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  refine ⟨⟨⟨(reg _ (by decide)).trans h.trap,(reg _ (by decide)).trans h.out,(reg _ (by decide)).trans h.size,
    (reg _ (by decide)).trans h.start,h.loaded⟩,h.low,h.tu,(reg _ (by decide)).trans h.begin,
    (reg _ (by decide)).trans h.endPtr,(reg _ (by decide)).trans h.wide,?_,(qprice_mem (t := seq s [.ADDI .x27 .x27 1]) (s := s) rfl f 8192).trans h.price,
    (qlist_mem (t := seq s [.ADDI .x27 .x27 1]) (s := s) rfl f 8192).trans h.ids,h.frame⟩,reg⟩
  simp (disch := decide) only [seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_eq]
  rw [h.lower]; exact lowOne l

theorem inc6_state {s : MachineState} {gs : List Nat} {k f a l P : Nat} {L : List Nat} (h : GQ M k gs f a l P L s) :
    GQ M k gs f (a+1) l P L (seq s [.ADDI .x6 .x6 1]) ∧
    ∀ r, r ≠ .x6 → (seq s [.ADDI .x6 .x6 1]).getReg r = s.getReg r := by
  have reg : ∀ r, r ≠ .x6 → (seq s [.ADDI .x6 .x6 1]).getReg r = s.getReg r := by
    intro r hr
    simp only [seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  refine ⟨⟨⟨(reg _ (by decide)).trans h.trap,(reg _ (by decide)).trans h.out,(reg _ (by decide)).trans h.size,
    (reg _ (by decide)).trans h.start,h.loaded⟩,h.low,h.tu,(reg _ (by decide)).trans h.begin,
    (reg _ (by decide)).trans h.endPtr,?_,(reg _ (by decide)).trans h.lower,(qprice_mem (t := seq s [.ADDI .x6 .x6 1]) (s := s) rfl f 8192).trans h.price,
    (qlist_mem (t := seq s [.ADDI .x6 .x6 1]) (s := s) rfl f 8192).trans h.ids,h.frame⟩,reg⟩
  simp (disch := decide) only [seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
    MachineState.getReg_setReg_eq]
  rw [h.wide]; exact lowOne a

theorem inc_ok (s : MachineState) (r : Reg) : linearOK s [.ADDI r r 1] := by
  simp [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,instructionCycles,pcPut]

/-- A low flag byte loaded by `lbu`. -/
theorem low_byte {s : MachineState} {gs : List Nat} {d n : Nat}
    (low : ∀ d n, d ≤ 1 → lvl d n → flag s n = lit (capIsMarked gs n d)) (hd : d ≤ 1) (lv : lvl d n) :
    (s.getByte (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+n)))).zeroExtend 64 =
      w (P93.Open.bt (capIsMarked gs n d)) := by
  rw [byte_addr s n (lvl_lt lv)]
  have h := low d n hd lv
  unfold flag mb at h
  change (s.getByte (BitVec.ofNat 64 (1024+n))).zeroExtend 64 = _
  rw [h]
  unfold P93.Open.bt
  cases capIsMarked gs n d <;> rfl

def head12 (n : Nat) : List Instr :=
  [.LBU .x1 .x0 (BitVec.ofNat 12 (1024+2*n)), .LBU .x2 .x0 (BitVec.ofNat 12 (1024+(2*n+1)))]

theorem head12_run {s : MachineState} {gs : List Nat} {d n : Nat}
    (low : ∀ d n, d ≤ 1 → lvl d n → flag s n = lit (capIsMarked gs n d)) (hd : d ≤ 1) (lv : lvl (d+1) n) :
    linearOK s (head12 n) ∧ price (head12 n) = 2 ∧ (head12 n).length = 2 ∧
    (seq s (head12 n)).getReg .x1 = w (P93.Open.bt (capIsMarked gs (2*n) d)) ∧
    (seq s (head12 n)).getReg .x2 = w (P93.Open.bt (capIsMarked gs (2*n+1) d)) ∧
    (seq s (head12 n)).mem = s.mem ∧
    ∀ r, r ≠ .x1 → r ≠ .x2 → (seq s (head12 n)).getReg r = s.getReg r := by
  have l0 : lvl d (2*n) := by
    have p : 2^(9-d) = 2*2^(9-(d+1)) := by
      rw [show 9-d=9-(d+1)+1 by omega,pow_succ,Nat.mul_comm]
    unfold lvl at *; omega
  have l1 : lvl d (2*n+1) := by
    have p : 2^(9-d) = 2*2^(9-(d+1)) := by
      rw [show 9-d=9-(d+1)+1 by omega,pow_succ,Nat.mul_comm]
    unfold lvl at *; omega
  have v := byte_valid s (2*n) (lvl_lt l0)
  have u := byte_valid s (2*n+1) (lvl_lt l1)
  have a := low_byte low hd l0
  have b := low_byte low hd l1
  refine ⟨?_,rfl,rfl,?_,?_,rfl,?_⟩
  · simp (disch := decide) only [head12,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,instructionCycles,pcPut,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      v,u,↓reduceIte] <;> simp
  · simp (disch := decide) only [seq,head12,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
    exact a
  · simp (disch := decide) only [seq,head12,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
    exact b
  · intro r h1 h2
    simp only [seq,head12,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2)]

def head45 (n : Nat) : List Instr :=
  [.LBU .x4 .x0 (BitVec.ofNat 12 (1024+2*n)), .LBU .x5 .x0 (BitVec.ofNat 12 (1024+(2*n+1)))]

theorem head45_run {s : MachineState} {gs : List Nat} {d n : Nat}
    (low : ∀ d n, d ≤ 1 → lvl d n → flag s n = lit (capIsMarked gs n d)) (hd : d ≤ 1) (lv : lvl (d+1) n) :
    linearOK s (head45 n) ∧ price (head45 n) = 2 ∧ (head45 n).length = 2 ∧
    (seq s (head45 n)).getReg .x4 = w (P93.Open.bt (capIsMarked gs (2*n) d)) ∧
    (seq s (head45 n)).getReg .x5 = w (P93.Open.bt (capIsMarked gs (2*n+1) d)) ∧
    (seq s (head45 n)).mem = s.mem ∧
    ∀ r, r ≠ .x4 → r ≠ .x5 → (seq s (head45 n)).getReg r = s.getReg r := by
  have l0 : lvl d (2*n) := by
    have p : 2^(9-d) = 2*2^(9-(d+1)) := by
      rw [show 9-d=9-(d+1)+1 by omega,pow_succ,Nat.mul_comm]
    unfold lvl at *; omega
  have l1 : lvl d (2*n+1) := by
    have p : 2^(9-d) = 2*2^(9-(d+1)) := by
      rw [show 9-d=9-(d+1)+1 by omega,pow_succ,Nat.mul_comm]
    unfold lvl at *; omega
  have v := byte_valid s (2*n) (lvl_lt l0)
  have u := byte_valid s (2*n+1) (lvl_lt l1)
  have a := low_byte low hd l0
  have b := low_byte low hd l1
  refine ⟨?_,rfl,rfl,?_,?_,rfl,?_⟩
  · simp (disch := decide) only [head45,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,instructionCycles,pcPut,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      v,u,↓reduceIte] <;> simp
  · simp (disch := decide) only [seq,head45,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
    exact a
  · simp (disch := decide) only [seq,head45,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
    exact b
  · intro r h1 h2
    simp only [seq,head45,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2)]

theorem leaf_eq (c i : Nat) : leafPair c i = head12 (256+2*c+i) ++
    (.BEQ .x1 .x2 20 :: (push .x1 (2*(256+2*c+i)) ++ [.ADDI .x27 .x27 1])) := by
  unfold leafPair head12 push
  simp only [List.cons_append,List.nil_append]
  rw [show 1024+2*(256+2*c+i) = 1536+4*c+2*i by omega,
    show 1024+(2*(256+2*c+i)+1) = 1537+4*c+2*i by omega,
    show 2*(256+2*c+i) = 512+4*c+2*i by omega]

theorem word_bound {p : Nat} {i : Instr} (op : atWord p = some i) : p < 10819 := by
  by_contra h
  simp [atWord,h] at op

/-- Neq of two bits as registers. -/
theorem bt_w_eq (x y : Bool) : (w (P93.Open.bt x) = w (P93.Open.bt y)) ↔ x = y := by
  cases x <;> cases y <;> decide

/-- Emissions of the height-15 pair below the height-16 node `n`. -/
def leafE (gs : List Nat) (n : Nat) : Nat :=
  if capIsMarked gs n 1 = true then
    P93.Open.neq (P93.Open.bt (capIsMarked gs (2*n) 0)) (P93.Open.bt (capIsMarked gs (2*n+1) 0))
  else 0

/-- The ids emitted by the height-15 pair below the height-16 node `n`. -/
def leafQ (gs : List Nat) (n : Nat) : List Nat :=
  List.replicate (leafE gs n) (2*n + P93.Open.bt (capIsMarked gs (2*n) 0))

/-- A height-15 pair behind its guard (register `r` holds the mark of the height-16 node `n`). -/
theorem leaf_run {s : MachineState} {gs : List Nat} {k f a l P p c i : Nat} {r : Reg} {L : List Nat}
    (pc : At p s) (op : atWord p = some (.BEQ r .x0 32)) (cov : covers (p+1) (leafPair c i) = true)
    (h : GQ M k gs f a l P L s) (lim : k ≤ 16777216) (size : f + 1 ≤ 1000) (hc : c < 128) (hi : i ≤ 1)
    (hr : s.getReg r = w (P93.Open.bt (capIsMarked gs (256+2*c+i) 1))) :
    SegR s (1 + 3*P93.Open.bt (capIsMarked gs (256+2*c+i) 1) + 4*leafE gs (256+2*c+i)) 0 (fun v => At (p+8) v ∧
      GQ M k gs (f+leafE gs (256+2*c+i)) a (l+leafE gs (256+2*c+i)) (P+1406*leafE gs (256+2*c+i))
        (L ++ leafQ gs (256+2*c+i)) v ∧
      ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x3 → q ≠ .x21 → q ≠ .x27 → v.getReg q = s.getReg q) := by
  have bound := word_bound op
  have lv : lvl 1 (256+2*c+i) := by unfold lvl; norm_num; omega
  rw [Nat.add_assoc]
  refine (beq_run (d := 8) pc op (by decide) (by omega)).bind (b := 0) ?_
  rintro v ⟨pv,mv,rv⟩
  have hv : GQ M k gs f a l P L v := h.move mv (fun q _ _ _ _ _ _ _ => rv q)
  have z : s.getReg .x0 = w 0 := rfl
  unfold leafQ leafE
  cases m : capIsMarked gs (256+2*c+i) 1
  · rw [hr,z,m,show P93.Open.bt false = 0 from rfl,if_pos rfl] at pv
    simp only [show P93.Open.bt false = 0 from rfl,Bool.false_eq_true,↓reduceIte,Nat.mul_zero,Nat.add_zero,
      List.replicate_zero,List.append_nil]
    exact .refl ⟨pv,hv,fun q _ _ _ _ _ => rv q⟩
  · rw [hr,z,m,show P93.Open.bt true = 1 from rfl,if_neg (by decide)] at pv
    simp only [show P93.Open.bt true = 1 from rfl,↓reduceIte]
    rw [leaf_eq,covers_append] at cov
    obtain ⟨cH,cR⟩ := cov
    obtain ⟨ok,hp,hl,r1,r2,mem,keep⟩ := head12_run (s := v) (d := 0) hv.low (by decide) lv
    rw [hl] at cR
    obtain ⟨o2,cP⟩ := covers_at cR
    rw [covers_append] at cP
    obtain ⟨cP,cI⟩ := cP
    rw [show (push .x1 (2*(256+2*c+i))).length = 3 from rfl] at cI
    have s1 := straightR pv cH ok
    rw [hp] at s1
    generalize hE : P93.Open.neq (P93.Open.bt (capIsMarked gs (2*(256+2*c+i)) 0))
      (P93.Open.bt (capIsMarked gs (2*(256+2*c+i)+1) 0)) = E
    rw [show 3*1 + 4*E = 2 + (1 + 4*E) by omega]
    refine s1.bind (b := 0) ?_
    rintro _ ⟨p1,rfl⟩
    have h1 : GQ M k gs f a l P L (seq v (head12 (256+2*c+i))) := hv.move mem (fun q a1 a2 _ _ _ _ _ => keep q a1 a2)
    rw [hl] at p1
    refine (beq_run (d := 5) p1 o2 (by decide) (by omega)).bind (b := 0) ?_
    rintro u ⟨pu,mu,ru⟩
    have hu : GQ M k gs f a l P L u := h1.move mu (fun q _ _ _ _ _ _ _ => ru q)
    simp only [r1,r2,bt_w_eq] at pu
    by_cases same : capIsMarked gs (2*(256+2*c+i)) 0 = capIsMarked gs (2*(256+2*c+i)+1) 0
    · have e0 : E = 0 := by rw [← hE,same]; simp [P93.Open.neq]
      rw [if_pos same] at pu
      subst e0
      refine .refl ⟨by unfold At at pu ⊢; omega,by simpa using hu,fun q a1 a2 a3 _ _ => ?_⟩
      rw [ru q,keep q a1 a2,rv q]
    · have e1 : E = 1 := by
        rw [← hE]; unfold P93.Open.neq; rw [if_neg]; intro e; apply same
        revert e; cases capIsMarked gs (2*(256+2*c+i)) 0 <;>
          cases capIsMarked gs (2*(256+2*c+i)+1) 0 <;> simp [P93.Open.bt]
      rw [if_neg same] at pu
      subst e1
      have x1u : u.getReg .x1 = w (P93.Open.bt (capIsMarked gs (2*(256+2*c+i)) 0)) := (ru _).trans r1
      have hb : P93.Open.bt (capIsMarked gs (2*(256+2*c+i)) 0) ≤ 1 := P93.Open.bt_le_one _
      have s2 := straightR pu cP (push_ok (r := .x1) (m := 2*(256+2*c+i)) (by omega) hu.endPtr)
      rw [show 4*1 = 3 + 1 from rfl]
      refine s2.bind (b := 0) ?_
      rintro _ ⟨p2,rfl⟩
      have h2 := push_state (m := 2*(256+2*c+i)) hu lim (by omega) (by omega) hb x1u (by decide) (by decide)
      have pr : nodePrice (2*(256+2*c+i) + P93.Open.bt (capIsMarked gs (2*(256+2*c+i)) 0)) = 1406 := by
        unfold nodePrice; rw [if_neg (by omega),if_neg (by omega)]
      rw [pr] at h2
      have p2' : At (p+4+3) (seq u (push .x1 (2*(256+2*c+i)))) := p2
      refine ((straightR p2' cI (inc_ok _ _)).imp ?_)
      rintro _ ⟨p3,rfl⟩
      obtain ⟨h3,k3⟩ := inc_state h2
      refine ⟨by unfold At at p3 ⊢; simp at p3; omega,by simpa using h3,fun q a1 a2 a3 a4 a5 => ?_⟩
      rw [k3 q a5,push_reg q a3 a4,ru q,keep q a1 a2,rv q]

theorem cblock_eq (c : Nat) : cBlock c = head45 (128+c) ++ (.OR .x1 .x4 .x5 :: .BEQ .x1 .x7 16 ::
    (push .x0 (128+c) ++ (.BEQ .x4 .x0 32 :: (leafPair c 0 ++ (.BEQ .x4 .x5 20 ::
      (push .x4 (256+2*c) ++ (.ADDI .x27 .x27 1 :: .BEQ .x5 .x0 32 :: leafPair c 1))))))) := by
  unfold cBlock head45 push em
  simp only [List.cons_append,List.nil_append,List.append_nil,Bool.false_eq_true,↓reduceIte]
  rw [show 1024+2*(128+c) = 1280+2*c by omega,show 1024+(2*(128+c)+1) = 1281+2*c by omega]

theorem or_bits (x y : Bool) : w (P93.Open.bt x) ||| w (P93.Open.bt y) = w (P93.Open.bt (x || y)) := by
  cases x <;> cases y <;> decide

theorem or_ok (s : MachineState) : linearOK s [.OR .x1 .x4 .x5] := by
  simp [linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,instructionCycles,pcPut]

theorem leafE_eq (gs : List Nat) (c : Nat) :
    leafE gs (256+2*c+0) = (if P93.Open.cA gs c = 1 then P93.Open.neq (P93.Open.cX gs c 0) (P93.Open.cX gs c 1) else 0) ∧
    leafE gs (256+2*c+1) = (if P93.Open.cB gs c = 1 then P93.Open.neq (P93.Open.cX gs c 2) (P93.Open.cX gs c 3) else 0) := by
  unfold leafE P93.Open.cA P93.Open.cB P93.Open.cX
  rw [show 2*(256+2*c+0)+1 = 512+4*c+1 by omega,show 2*(256+2*c+1)+1 = 512+4*c+3 by omega,
    show 2*(256+2*c+0) = 512+4*c+0 by omega,show 2*(256+2*c+1) = 512+4*c+2 by omega,
    show 256+2*c+0 = 256+2*c by omega,show 256+2*c+1 = 257+2*c by omega]
  constructor
  · cases capIsMarked gs (256+2*c) 1 <;> rfl
  · cases capIsMarked gs (257+2*c) 1 <;> rfl

theorem leafE_le (gs : List Nat) (n : Nat) : leafE gs n ≤ 1 := by
  unfold leafE P93.Open.neq; split
  · split <;> omega
  · omega

/-- The ids emitted by the block of the height-17 node `128+c` (gate `t` = mark of its T node). -/
def cQ (gs : List Nat) (t : Bool) (c : Nat) : List Nat :=
  List.replicate (P93.Open.e238 gs t c) (128+c) ++ leafQ gs (256+2*c+0) ++
    List.replicate (P93.Open.neq (P93.Open.cA gs c) (P93.Open.cB gs c)) (256+2*c+P93.Open.cA gs c) ++
    leafQ gs (256+2*c+1)

/-- One height-17 block of G. `x7` holds the mark `t` of its T node. -/
theorem cblock_run {s : MachineState} {gs : List Nat} {k f a l P p c : Nat} {t : Bool} {L : List Nat}
    (pc : At p s) (cov : covers p (cBlock c) = true) (h : GQ M k gs f a l P L s)
    (lim : k ≤ 16777216) (size : f + 4 ≤ 1000) (hc : c < 128)
    (x7 : s.getReg .x7 = w (P93.Open.bt t)) (ht : P93.Open.cMk gs c = true → t = true) :
    SegR s (7 + 3*P93.Open.e238 gs t c + 3*P93.Open.m16c gs c + 4*P93.Open.e230 gs c) 0 (fun v => At (p+28) v ∧
      GQ M k gs (f + P93.Open.e238 gs t c + P93.Open.e230 gs c) a (l + P93.Open.e230 gs c)
        (P + 1574*P93.Open.e238 gs t c + 1406*P93.Open.e230 gs c) (L ++ cQ gs t c) v ∧
      v.getReg .x7 = s.getReg .x7 ∧ v.getReg .x8 = s.getReg .x8) := by
  have lv : lvl 2 (128+c) := by unfold lvl; norm_num; omega
  rw [cblock_eq,covers_append] at cov
  obtain ⟨cH,c1⟩ := cov
  obtain ⟨ok,hp,hl,r4,r5,mem,keep⟩ := head45_run (s := s) (d := 1) h.low (by decide) lv
  rw [hl] at c1
  obtain ⟨oOr,c2⟩ := covers_at c1
  obtain ⟨oB1,c3⟩ := covers_at c2
  rw [covers_append] at c3
  obtain ⟨cE,c4⟩ := c3
  rw [show (push .x0 (128+c)).length = 3 from rfl] at c4
  obtain ⟨oG0,c5⟩ := covers_at c4
  rw [covers_append] at c5
  obtain ⟨cL0,c6⟩ := c5
  rw [show (leafPair c 0).length = 7 from rfl] at c6
  obtain ⟨oM,c7⟩ := covers_at c6
  rw [covers_append] at c7
  obtain ⟨cM,c8⟩ := c7
  rw [show (push .x4 (256+2*c)).length = 3 from rfl] at c8
  obtain ⟨oI,c9⟩ := covers_at c8
  obtain ⟨oG1,cL1⟩ := covers_at c9
  have bound := word_bound oOr
  -- marks
  have hA : P93.Open.cA gs c = P93.Open.bt (capIsMarked gs (256+2*c+0) 1) := by
    unfold P93.Open.cA; rfl
  have hB : P93.Open.cB gs c = P93.Open.bt (capIsMarked gs (256+2*c+1) 1) := by
    unfold P93.Open.cB; rw [show 256+2*c+1 = 257+2*c by omega]
  have hM : P93.Open.cMk gs c = (capIsMarked gs (256+2*c+0) 1 || capIsMarked gs (256+2*c+1) 1) := by
    unfold P93.Open.cMk
    rw [cap_marked_children,show 2*(128+c) = 256+2*c+0 by omega]
  rw [show 2*(128+c) = 256+2*c+0 by omega] at r4 r5
  obtain ⟨eL0,eL1⟩ := leafE_eq gs c
  have e230e : P93.Open.e230 gs c = leafE gs (256+2*c+0) +
      P93.Open.neq (P93.Open.cA gs c) (P93.Open.cB gs c) + leafE gs (256+2*c+1) := by
    unfold P93.Open.e230; rw [eL0,eL1]
  have m16e : P93.Open.m16c gs c = P93.Open.cA gs c + P93.Open.cB gs c := rfl
  -- head and or
  have s1 := straightR pc cH ok
  rw [hp] at s1
  have h1 : GQ M k gs f a l P L (seq s (head45 (128+c))) := h.move mem (fun q _ _ _ a4 a5 _ _ => keep q a4 a5)
  unfold cQ
  rw [e230e,m16e,hA,hB]
  generalize hE : P93.Open.e238 gs t c = E
  generalize hL0 : leafE gs (256+2*c+0) = L0
  generalize hL1 : leafE gs (256+2*c+1) = L1
  generalize hMM : P93.Open.neq (P93.Open.bt (capIsMarked gs (256+2*c+0) 1))
    (P93.Open.bt (capIsMarked gs (256+2*c+1) 1)) = MM
  have bE : E ≤ 1 := by rw [← hE]; unfold P93.Open.e238; split <;> omega
  have bL0 : L0 ≤ 1 := by rw [← hL0]; exact leafE_le _ _
  have bL1 : L1 ≤ 1 := by rw [← hL1]; exact leafE_le _ _
  have bMM : MM ≤ 1 := by rw [← hMM]; unfold P93.Open.neq; split <;> omega
  rw [show 7 + 3*E + 3*(P93.Open.bt (capIsMarked gs (256+2*c+0) 1) + P93.Open.bt (capIsMarked gs (256+2*c+1) 1)) +
      4*(L0 + MM + L1) = 2 + (1 + (1 + (3*E + ((1 + 3*P93.Open.bt (capIsMarked gs (256+2*c+0) 1) + 4*L0) +
      ((1 + 4*MM) + (1 + 3*P93.Open.bt (capIsMarked gs (256+2*c+1) 1) + 4*L1)))))) by omega]
  refine s1.bind (b := 0) ?_
  rintro _ ⟨p1,rfl⟩
  rw [hl] at p1
  have s2 := straightR p1 (show covers (p+2) [.OR .x1 .x4 .x5] = true by simp [covers,oOr]) (or_ok _)
  refine s2.bind (b := 0) ?_
  rintro _ ⟨p2,rfl⟩
  set u := seq (seq s (head45 (128+c))) [.OR .x1 .x4 .x5] with hu
  have u1 : u.getReg .x1 = w (P93.Open.bt (P93.Open.cMk gs c)) := by
    rw [hM,← or_bits,← r4,← r5]
    simp (disch := decide) only [u,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq]
  have ureg : ∀ q, q ≠ .x1 → u.getReg q = (seq s (head45 (128+c))).getReg q := by
    intro q hq
    simp only [u,seq,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)]
  have hu1 : GQ M k gs f a l P L u := h1.move rfl (fun q a1 _ _ _ _ _ _ => ureg q a1)
  have u7 : u.getReg .x7 = s.getReg .x7 := (ureg _ (by decide)).trans (keep _ (by decide) (by decide))
  have u8 : u.getReg .x8 = s.getReg .x8 := (ureg _ (by decide)).trans (keep _ (by decide) (by decide))
  have u4 : u.getReg .x4 = w (P93.Open.bt (capIsMarked gs (256+2*c+0) 1)) := (ureg _ (by decide)).trans r4
  have u5 : u.getReg .x5 = w (P93.Open.bt (capIsMarked gs (256+2*c+1) 1)) := (ureg _ (by decide)).trans r5
  have p2' : At (p+3) u := p2
  refine (beq_run (d := 4) p2' oB1 (by decide) (by omega)).bind (b := 0) ?_
  rintro v ⟨pv,mv,rv⟩
  have hv : GQ M k gs f a l P L v := hu1.move mv (fun q _ _ _ _ _ _ _ => rv q)
  simp only [u1,u7,x7,bt_w_eq] at pv
  -- the T gate: after it, state `y` at p+7 with E emitted
  have gate : SegR v (3*E) 0 (fun y => At (p+7) y ∧ GQ M k gs (f+E) a l (P+1574*E) (L ++ List.replicate E (128+c)) y ∧
      ∀ q, q ≠ .x3 → q ≠ .x21 → y.getReg q = v.getReg q) := by
    by_cases same : P93.Open.cMk gs c = t
    · have e0 : E = 0 := by
        rw [← hE]; unfold P93.Open.e238; rw [if_neg]; rintro ⟨a1,a2⟩; rw [same] at a2; rw [a1] at a2; exact Bool.noConfusion a2
      rw [if_pos same] at pv
      subst e0
      exact .refl ⟨pv,by simpa using hv,fun q _ _ => rfl⟩
    · have tt : t = true ∧ P93.Open.cMk gs c = false := by
        cases t <;> cases e : P93.Open.cMk gs c <;> simp_all
      have e1 : E = 1 := by rw [← hE]; unfold P93.Open.e238; rw [if_pos tt]
      rw [if_neg same] at pv
      subst e1
      have z : v.getReg .x0 = w 0 := rfl
      apply (straightR pv cE (push_ok (r := .x0) (m := 128+c) (by omega) hv.endPtr)).imp
      rintro _ ⟨py,rfl⟩
      have hy := push_state (m := 128+c) hv lim (by omega) (by omega) (by decide) z (by decide) (by decide)
      have pr : nodePrice (128+c+0) = 1574 := by unfold nodePrice; rw [if_neg (by omega),if_pos (by omega)]
      rw [pr] at hy
      exact ⟨py,by simpa using hy,fun q a1 a2 => push_reg q a1 a2⟩
  refine gate.bind (b := 0) ?_
  rintro y ⟨py,hy,ry⟩
  have y4 : y.getReg .x4 = w (P93.Open.bt (capIsMarked gs (256+2*c+0) 1)) :=
    (ry _ (by decide) (by decide)).trans ((rv _).trans u4)
  have y5 : y.getReg .x5 = w (P93.Open.bt (capIsMarked gs (256+2*c+1) 1)) :=
    (ry _ (by decide) (by decide)).trans ((rv _).trans u5)
  have yk : ∀ q, q ≠ .x1 → q ≠ .x3 → q ≠ .x21 → y.getReg q = u.getReg q :=
    fun q _ a3 a21 => (ry q a3 a21).trans (rv q)
  -- leaf pair 0
  have l0 := leaf_run (i := 0) py oG0 cL0 hy lim (by omega) hc (by decide) y4
  rw [hL0] at l0
  refine l0.bind (b := 0) ?_
  rintro z ⟨pz,hz,rz⟩
  have z4 : z.getReg .x4 = y.getReg .x4 := rz _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have z5 : z.getReg .x5 = y.getReg .x5 := rz _ (by decide) (by decide) (by decide) (by decide) (by decide)
  -- middle
  have pz' : At (p+15) z := pz
  have mid : SegR z (1 + 4*MM) 0 (fun x => At (p+20) x ∧ GQ M k gs (f+E+L0+MM) a (l+L0+MM)
      (P+1574*E+1406*L0+1406*MM) (L ++ List.replicate E (128+c) ++ leafQ gs (256+2*c+0) ++
        List.replicate MM (256+2*c+P93.Open.bt (capIsMarked gs (256+2*c+0) 1))) x ∧ ∀ q, q ≠ .x3 → q ≠ .x21 → q ≠ .x27 → x.getReg q = z.getReg q) := by
    refine (beq_run (d := 5) pz' oM (by decide) (by omega)).bind (b := 0) ?_
    rintro x ⟨px,mx,rx⟩
    have hx : GQ M k gs (f+E+L0) a (l+L0) (P+1574*E+1406*L0) (L ++ List.replicate E (128+c) ++ leafQ gs (256+2*c+0)) x :=
      hz.move mx (fun q _ _ _ _ _ _ _ => rx q)
    simp only [z4,z5,y4,y5,bt_w_eq] at px
    by_cases same : capIsMarked gs (256+2*c+0) 1 = capIsMarked gs (256+2*c+1) 1
    · have e0 : MM = 0 := by rw [← hMM,same]; simp [P93.Open.neq]
      rw [if_pos same] at px
      subst e0
      exact .refl ⟨px,by simpa using hx,fun q _ _ _ => rx q⟩
    · have e1 : MM = 1 := by
        rw [← hMM]; unfold P93.Open.neq; rw [if_neg]; intro e; apply same
        revert e; cases capIsMarked gs (256+2*c+0) 1 <;> cases capIsMarked gs (256+2*c+1) 1 <;> simp [P93.Open.bt]
      rw [if_neg same] at px
      subst e1
      have x4 : x.getReg .x4 = w (P93.Open.bt (capIsMarked gs (256+2*c+0) 1)) := (rx _).trans (z4.trans y4)
      rw [show 4*1 = 3 + 1 from rfl]
      refine (straightR px cM (push_ok (r := .x4) (m := 256+2*c) (by omega) hx.endPtr)).bind (b := 0) ?_
      rintro _ ⟨pq,rfl⟩
      have hq := push_state (m := 256+2*c) hx lim (by omega) (by omega) (P93.Open.bt_le_one _) x4 (by decide) (by decide)
      have pr : nodePrice (256+2*c+P93.Open.bt (capIsMarked gs (256+2*c+0) 1)) = 1406 := by
        unfold nodePrice; rw [if_neg (by omega),if_neg (by omega)]
      rw [pr] at hq
      have pq' : At (p+19) (seq x (push .x4 (256+2*c))) := pq
      apply (straightR pq' (show covers (p+19) [.ADDI .x27 .x27 1] = true by simp [covers,oI]) (inc_ok _ _)).imp
      rintro _ ⟨pr2,rfl⟩
      obtain ⟨h3,k3⟩ := inc_state hq
      refine ⟨pr2,by simpa [Nat.add_assoc] using h3,fun q a3 a21 a27 => ?_⟩
      rw [k3 q a27,push_reg q a3 a21,rx q]
  refine mid.bind (b := 0) ?_
  rintro x ⟨px,hx,rx⟩
  have x5 : x.getReg .x5 = w (P93.Open.bt (capIsMarked gs (256+2*c+1) 1)) :=
    (rx _ (by decide) (by decide) (by decide)).trans (z5.trans y5)
  have l1 := leaf_run (i := 1) px oG1 cL1 hx lim (by omega) hc (by decide) x5
  rw [hL1] at l1
  apply l1.imp
  rintro e ⟨pe,he,re⟩
  refine ⟨pe,by simpa [Nat.add_assoc,Nat.mul_add,List.append_assoc] using he,?_,?_⟩
  · rw [re _ (by decide) (by decide) (by decide) (by decide) (by decide),
      rx _ (by decide) (by decide) (by decide),rz _ (by decide) (by decide) (by decide) (by decide) (by decide),
      ry _ (by decide) (by decide),rv,u7]
  · rw [re _ (by decide) (by decide) (by decide) (by decide) (by decide),
      rx _ (by decide) (by decide) (by decide),rz _ (by decide) (by decide) (by decide) (by decide) (by decide),
      ry _ (by decide) (by decide),rv,u8]

end C19B.Op
