import CommitGolfCandidate.C19B.OpenScan

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Table-driven frontier scan in opening words 34..2850.

Each slot reads both sibling flags with one halfword load and maps the pair to twice the
selection bit through an eight-byte table written by two doubleword stores. The end pointer
then advances directly by the looked-up value, the height-16 counter accumulates twice its
value, and the frontier count is recovered from the end pointer once the traversal is done.
A jump returns to word 4374 with exactly the registers of the former byte-pair scan. -/
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 GradedParent.C4

def startScanT : List Instr :=
  [.LUI .x20 2, .ADDI .x21 .x20 0, .ADDI .x27 .x0 0, .ADDI .x26 .x0 2,
   .SD .x0 .x26 768, .SLLI .x26 .x26 24, .SD .x0 .x26 512]

def scanStepT (n : Nat) : List Instr :=
  [.LHU .x1 .x0 (BitVec.ofNat 12 (1024+2*(n/2))), .LBU .x1 .x1 (BitVec.ofNat 12 (512+2*(n%2))),
   .ADDI .x2 .x0 (BitVec.ofNat 12 n), .SH .x21 .x2 0] ++
  ((if 256 ≤ n then [Instr.ADD .x27 .x27 .x1] else []) ++ [.ADD .x21 .x21 .x1])

def dfsT (n : Nat) : Nat → List Instr
  | 0 => scanStepT n
  | d+1 => scanStepT n ++ (dfsT (2*n) d ++ dfsT (2*n+1) d)

def finishScan : List Instr := [.SUB .x26 .x21 .x20, .SRLI .x26 .x26 1, .SRLI .x27 .x27 1]

theorem startT_code : covers 36 startScanT = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem leftT_code : covers 4937 (dfsT 2 8) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem rightT_code : covers 7876 (dfsT 3 8) = true := by decide +kernel
theorem finish_code : covers 10815 finishScan = true := by decide +kernel
theorem leftT_len : (dfsT 2 8).length = 2939 := by decide +kernel
theorem rightT_len : (dfsT 3 8).length = 2939 := by decide +kernel

/-! ### The lookup table -/

def Table (s : MachineState) : Prop :=
  mb s 512 = 0 ∧ mb s 513 = 0 ∧ mb s 514 = 0 ∧ mb s 515 = 2 ∧
  mb s 768 = 2 ∧ mb s 769 = 0 ∧ mb s 770 = 0 ∧ mb s 771 = 0

structure ScanT (k : Nat) (gs : List Nat) (f l : Nat) (s : MachineState) : Prop extends Base k s where
  flags : Marks s gs
  table : Table s
  begin : s.getReg .x20 = 8192
  endPtr : s.getReg .x21 = w (8192+2*f)
  lower : s.getReg .x27 = w (2*l)

theorem low_mb {s t : MachineState} (h : ∀ a : Word, a.toNat < 8192 → t.mem a = s.mem a)
    (m : Nat) (hm : m < 8192) : mb t m = mb s m := by
  simp only [mb,MachineState.getByte,MachineState.getMem]
  rw [h _ (by rw [align_toNat,BitVec.toNat_ofNat,two_pow_64]; omega)]

theorem table_low {s t : MachineState} (h : ∀ a : Word, a.toNat < 8192 → t.mem a = s.mem a)
    (tab : Table s) : Table t := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := tab
  exact ⟨(low_mb h _ (by decide)).trans a0,(low_mb h _ (by decide)).trans a1,
    (low_mb h _ (by decide)).trans a2,(low_mb h _ (by decide)).trans a3,
    (low_mb h _ (by decide)).trans a4,(low_mb h _ (by decide)).trans a5,
    (low_mb h _ (by decide)).trans a6,(low_mb h _ (by decide)).trans a7⟩

theorem table_store {s : MachineState} (tab : Table s) (a : Word) (lo : 8192 ≤ a.toNat)
    (v : BitVec 16) : Table (s.setHalfword a v) :=
  table_low (fun x hx => setHalfword_low (by decide : 8192%8 = 0) lo x hx) tab

/-! ### One slot -/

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

def halfT (s : MachineState) (n : Nat) : Word :=
  (s.getHalfword (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+2*(n/2))))).zeroExtend 64
def selT (s : MachineState) (n : Nat) : Word :=
  (s.getByte (halfT s n + signExtend12 (BitVec.ofNat 12 (512+2*(n%2))))).zeroExtend 64

theorem sibling_lvl {d n : Nat} (hd : d < 9) (b : lvl d n) :
    lvl d (2*(n/2)) ∧ lvl d (2*(n/2)+1) := by
  have e : 2^(9-d) = 2*2^(9-(d+1)) := by
    rw [show 9-d=9-(d+1)+1 by omega,pow_succ,Nat.mul_comm]
  unfold lvl at *; omega

theorem lit_toNat (b : Bool) : (lit b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem half_value {s : MachineState} {gs : List Nat} {n d : Nat} (flags : Marks s gs)
    (hd : d < 9) (b : lvl d n) :
    halfT s n = w ((if capIsMarked gs (2*(n/2)) d then 1 else 0) +
      256 * (if capIsMarked gs (2*(n/2)+1) d then 1 else 0)) := by
  have hl := lvl_lt b
  obtain ⟨l0,l1⟩ := sibling_lvl hd b
  have addr : s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+2*(n/2))) =
      BitVec.ofNat 64 (1024+2*(n/2)) := by
    rw [offset_of_small (by omega),show s.getReg .x0 = 0#64 by rfl,BitVec.zero_add]
  have hb := half_bytes s (a := 1024+2*(n/2)) (by omega) (by omega)
  have f0 := flags d (2*(n/2)) hd.le l0
  have f1 := flags d (2*(n/2)+1) hd.le l1
  unfold flag at f0 f1
  rw [show 1024+2*(n/2)+1 = 1024+(2*(n/2)+1) by omega,f1,f0,lit_toNat,lit_toNat] at hb
  unfold halfT
  rw [addr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,hb]
  simp only [w,BitVec.toNat_ofNat,two_pow_64]
  all_goals (split <;> split <;> omega)

theorem sel_addr (s : MachineState) (A c : Nat) (hc : c < 2048) :
    (s.getByte (w A + signExtend12 (BitVec.ofNat 12 c))).zeroExtend 64 =
      (mb s (c+A)).zeroExtend 64 := by
  rw [offset_of_small hc]
  unfold w mb
  rw [BitVec.ofNat_add_ofNat,Nat.add_comm A c]

theorem table_value {s : MachineState} {gs : List Nat} {n d : Nat} (flags : Marks s gs)
    (tab : Table s) (hd : d < 9) (b : lvl d n) :
    selT s n = w (2 * addSlot gs n d) := by
  have hv := half_value flags hd b
  have cl := cap_marked_children gs (n/2) d
  have hn : n = 2*(n/2) + n%2 := by omega
  have hm : n%2 < 2 := Nat.mod_lt _ (by decide)
  unfold selT addSlot
  rw [hv,sel_addr s _ (512+2*(n%2)) (by omega),cl]
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7⟩ := tab
  generalize n%2 = r at hn hm ⊢
  generalize n/2 = q at hn ⊢
  subst hn
  interval_cases r
  · simp only [Nat.add_zero,Nat.mul_zero]
    cases capIsMarked gs (2*q) d <;> cases capIsMarked gs (2*q+1) d <;>
      norm_num [t0,t1,t4,t5] <;> rfl
  · simp only [Nat.mul_one]
    cases capIsMarked gs (2*q) d <;> cases capIsMarked gs (2*q+1) d <;>
      norm_num [t2,t3,t6,t7] <;> rfl

theorem half_valid (h : BitVec 16) (c : Nat) (hc : c < 2048) :
    accessValid (h.zeroExtend 64 + signExtend12 (BitVec.ofNat 12 c)) 1 = true := by
  rw [offset_of_small hc]
  have lt := h.isLt
  simp only [accessValid,rangeValid,BitVec.toNat_add,BitVec.toNat_setWidth,w,BitVec.toNat_ofNat,
    MEMORY_BYTES,Nat.mod_one,decide_true,Bool.and_true,decide_eq_true_eq]
  omega

theorem slot_okT {s : MachineState} {n f : Nat} (lt : n < 1024) (size : f ≤ 1000)
    (endPtr : s.getReg .x21 = w (8192+2*f)) : linearOK s (scanStepT n) := by
  have ok : accessValid (s.getReg .x21 + signExtend12 0) 2 = true := by
    rw [endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  have v : accessValid (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 (1024+2*(n/2)))) 2 = true := by
    rw [offset_of_small (by omega),show s.getReg .x0 = 0#64 by rfl,BitVec.zero_add]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  have u := fun h : BitVec 16 => half_valid h (512+2*(n%2)) (by omega)
  unfold scanStepT; split <;>
    simp (disch := decide) only [List.cons_append,List.nil_append,linearOK,ordinaryStep,
      memoryArgumentsValid,memAccess,execInstrBr,instructionCycles,pcPut,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,ok,v,u,↓reduceIte] <;> simp

theorem slot_priceT (n : Nat) : price (scanStepT n) = (scanStepT n).length := by
  unfold scanStepT; split <;> rfl

theorem slot_effectT {k f l n d : Nat} {gs : List Nat} {s : MachineState}
    (b : ScanT k gs f l s) (lim : k ≤ 16777216) (size : f ≤ 1000) (hd : d < 9) (lv : lvl d n) :
    ScanT k gs (f+addSlot gs n d) (l+extra n (addSlot gs n d)) (seq s (scanStepT n)) := by
  let a := s.getReg .x21 + signExtend12 0
  have ha : a = w (8192+2*f) := by
    unfold a; rw [b.endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  let v := (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 n)).truncate 16
  have ld := low_store b.loaded lim size _ ha v
  have marks := store_flags b.flags size _ ha v
  have tab := table_store b.table a (by rw [ha]; simp only [w,BitVec.toNat_ofNat,two_pow_64]; omega) v
  have sel := table_value b.flags b.table hd lv
  have hx : addSlot gs n d ≤ 1 := by unfold addSlot; split <;> decide
  have endp : s.getReg .x21 + selT s n = w (8192+2*(f+addSlot gs n d)) := by
    rw [b.endPtr,sel]; unfold w; rw [BitVec.ofNat_add_ofNat]; congr 1; omega
  have lower : s.getReg .x27 + selT s n = w (2*(l+addSlot gs n d)) := by
    rw [b.lower,sel]; unfold w; rw [BitVec.ofNat_add_ofNat]; congr 1; omega
  unfold scanStepT extra
  split
  · exact ⟨⟨b.trap,b.out,b.size,b.start,ld⟩,marks,tab,b.begin,endp,lower⟩
  · exact ⟨⟨b.trap,b.out,b.size,b.start,ld⟩,marks,tab,b.begin,endp,
      by rw [Nat.add_zero]; exact b.lower⟩

theorem slotT {s : MachineState} {gs : List Nat} {p k f l n d : Nat}
    (pc : At p s) (cov : covers p (scanStepT n) = true)
    (state : ScanT k gs f l s) (lim : k ≤ 16777216) (size : f ≤ 1000)
    (hd : d < 9) (b : lvl d n) :
    Seg s (scanStepT n).length 0 (fun v => At (p+(scanStepT n).length) v ∧
      ScanT k gs (f+addSlot gs n d) (l+extra n (addSlot gs n d)) v) := by
  have run := straight pc cov (slot_okT (lvl_lt b) size state.endPtr)
  rw [slot_priceT] at run
  apply run.imp
  rintro _ ⟨a,rfl⟩
  exact ⟨a,slot_effectT state lim size hd b⟩

theorem scan_countT {s : MachineState} {g : List Nat} {k f l p n : Nat} (d : Nat)
    (pc : At p s) (cov : covers p (dfsT n d) = true) (state : ScanT k g f l s)
    (lim : k ≤ 16777216) (space : 5*f+(dfsT n d).length ≤ 5000) (hd : d < 9) (b : lvl d n) :
    Seg s (dfsT n d).length 0 (fun v => At (p+(dfsT n d).length) v ∧
      ScanT k g (f+(picked g n d).length) (l+leaves16 (picked g n d)) v ∧
      5*(picked g n d).length ≤ (dfsT n d).length) := by
  induction d generalizing s f l p n with
  | zero =>
    rw [dfsT] at cov space ⊢
    apply (slotT pc cov state lim (by omega) hd b).imp
    rintro v ⟨a,m⟩
    rw [(picked_zero g n b).1,(picked_zero g n b).2]
    refine ⟨a,m,?_⟩
    have len : 5 ≤ (scanStepT n).length := by unfold scanStepT; split <;> simp
    unfold addSlot; split <;> omega
  | succ d ih =>
    let z := (scanStepT n).length
    let a := (dfsT (2*n) d).length
    let y := (dfsT (2*n+1) d).length
    have len : 5 ≤ z := by unfold z scanStepT; split <;> simp
    have sel : addSlot g n (d+1) ≤ 1 := by unfold addSlot; split <;> decide
    rw [dfsT,covers_append] at cov
    simp only [covers_append] at cov
    rw [dfsT,List.length_append,List.length_append] at space ⊢
    obtain ⟨lb,rb⟩ := child_bounds hd b
    refine (slotT pc cov.1 state lim (by omega) hd b).bind (a := a+y) (b := 0) ?_
    rintro v ⟨pcv,m⟩
    have left := ih pcv cov.2.1 m (by omega) (by omega) lb
    refine left.bind (a := y) (b := 0) ?_
    rintro t ⟨pct,mt,c⟩
    have right := ih pct cov.2.2 mt (by omega) (by omega) rb
    apply right.imp
    rintro u ⟨pcu,mu,c'⟩
    obtain ⟨fe,le⟩ := picked_succ g d n hd b
    rw [fe,le]
    refine ⟨by unfold At at *; omega,?_,by omega⟩
    simp only [Nat.add_assoc] at mu ⊢
    exact mu

/-! ### Entry and exit -/

theorem getReg_x0' (X : MachineState) : X.getReg .x0 = 0#64 := rfl
theorem memPC' (s : MachineState) (x : Word) : (s.setPC x).mem = s.mem := rfl
theorem memReg' (s : MachineState) (r : Reg) (x : Word) : (s.setReg r x).mem = s.mem := by cases r <;> rfl
theorem regSet' (s : MachineState) (A v : Word) (r : Reg) : (s.setMem A v).getReg r = s.getReg r := by
  cases r <;> rfl
theorem sx512 : (0#64 : Word) + signExtend12 512 = 512#64 := by decide
theorem sx768 : (0#64 : Word) + signExtend12 768 = 768#64 := by decide
theorem sx2 : (0#64 : Word) + signExtend12 2 = 2#64 := by decide
theorem sh24 : (2#64 : Word) <<< (24 : BitVec 6).toNat = 33554432#64 := by decide
theorem memSet' (s : MachineState) (A v a : Word) :
    (s.setMem A v).mem a = if a == A then v else s.mem a := rfl

theorem start_mem (s : MachineState) (a : Word) :
    (seq s startScanT).mem a =
      if a == 512#64 then 33554432#64 else if a == 768#64 then 2#64 else s.mem a := by
  simp (disch := decide) only [seq,startScanT,List.foldl_cons,List.foldl_nil,execInstrBr,memPC',memReg',memSet',regSet',
    MachineState.getReg_setPC,MachineState.getReg_setReg_eq,getReg_x0']
  simp only [sx512,sx768,sx2,sh24]

theorem start_frame (s : MachineState) (a : Word)
    (ne : a.toNat ≠ 512 ∧ a.toNat ≠ 768) :
    (seq s startScanT).mem a = s.mem a := by
  rw [start_mem]
  have h1 : (a == 512#64) = false := by
    rw [beq_eq_false_iff_ne]; intro e; apply ne.1; rw [e]; rfl
  have h2 : (a == 768#64) = false := by
    rw [beq_eq_false_iff_ne]; intro e; apply ne.2; rw [e]; rfl
  simp only [h1,h2,Bool.false_eq_true,↓reduceIte]

theorem start_table (s : MachineState) : Table (seq s startScanT) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (unfold mb MachineState.getByte MachineState.getMem
     rw [align_ofNat (by norm_num),byteOffset_ofNat (by norm_num),start_mem]
     simp (config := {decide := true}) only [↓reduceIte,Bool.false_eq_true]
     try decide)


theorem start_ok (s : MachineState) : linearOK s startScanT := by
  simp (disch := decide) only [startScanT,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,instructionCycles,↓reduceIte,pcPut,getReg_x0']
  simp only [show accessValid (0#64 + signExtend12 768) 8 = true by decide,
    show accessValid (0#64 + signExtend12 512) 8 = true by decide]
  simp

theorem start_state {s : MachineState} {k : Nat} {gs : List Nat}
    (base : Base k s) (h : Marks s gs) (lim : k ≤ 16777216) :
    ScanT k gs 0 0 (seq s startScanT) ∧ high s (seq s startScanT) := by
  have mid : ∀ x : Word, 1024 ≤ x.toNat → (seq s startScanT).mem x = s.mem x :=
    fun x hx => start_frame s x (by omega)
  have marks : Marks (seq s startScanT) gs := by
    intro d n hd b
    rw [← h d n hd b]
    have lt := lvl_lt b
    simp only [flag,mb,MachineState.getByte,MachineState.getMem]
    rw [mid _ (by rw [align_toNat,BitVec.toNat_ofNat,two_pow_64]; omega)]
  have ld : Loaded (seq s startScanT) k := by
    intro j hj
    have e := start_frame s (BitVec.ofNat 64 (17179869184+8*j)) (by
      simp only [BitVec.toNat_ofNat,two_pow_64]; omega)
    simp only [MachineState.getMem] at e ⊢
    rw [e]; exact base.loaded j hj
  refine ⟨⟨⟨base.trap,base.out,base.size,base.start,ld⟩,marks,start_table s,rfl,rfl,rfl⟩,?_⟩
  intro x hx
  exact start_frame s x (by omega)

theorem scan_initT {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 36 s) (base : Base k s) (h : Marks s gs) (lim : k ≤ 16777216) :
    Seg s 7 0 (fun v => At 43 v ∧ ScanT k gs 0 0 v ∧ high s v) := by
  apply (straight pc startT_code (start_ok s)).imp
  rintro _ ⟨a,rfl⟩
  exact ⟨a,start_state base h lim⟩

theorem jumpT {s : MachineState} {k f l : Nat} {gs : List Nat}
    (pc : At 43 s) (h : ScanT k gs f l s) :
    Seg s 1 0 (fun v => At 4937 v ∧ ScanT k gs f l v ∧ v.mem = s.mem) := by
  let v := s.setPC (s.pc + signExtend21 19576)
  have hv : execInstrBr s (.JAL .x0 19576) = v := rfl
  apply ord (i := .JAL .x0 19576) pc (by decide +kernel) (by simp)
    (t := v) (by simp [ordinaryStep, memoryArgumentsValid, memAccess]; exact hv) rfl (by exact Nat.le_refl 1)
  have hpc : At 4937 v := pc_branch pc (signExtend21 19576) rfl (by decide +kernel)
  have hreg : ∀ r, v.getReg r = s.getReg r := fun r => MachineState.getReg_setPC ..
  have hmem : v.mem = s.mem := by simp [v, MachineState.setPC]
  exact ⟨hpc, ⟨⟨by rw [hreg]; exact h.trap, by rw [hreg]; exact h.out, by rw [hreg]; exact h.size,
    by rw [hreg]; exact h.start, fun j hj => by simpa [MachineState.getMem, hmem] using h.loaded j hj⟩,
    fun d n hd b => by simpa [flag, mb, MachineState.getByte, MachineState.getMem, hmem] using h.flags d n hd b,
    table_low (fun x _ => congrFun hmem x) h.table,
    by rw [hreg]; exact h.begin, by rw [hreg]; exact h.endPtr, by rw [hreg]; exact h.lower⟩, hmem⟩

theorem finish_value {F : Nat} (hF : F < 2^40) :
    (w (8192+2*F) - w 8192) >>> (1 : Nat) = w F := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_ushiftRight,BitVec.toNat_sub,BitVec.toNat_ofNat,two_pow_64,
    Nat.shiftRight_eq_div_pow]
  omega

theorem half_shift {L : Nat} (hL : L < 2^40) : w (2*L) >>> (1 : Nat) = w L := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,two_pow_64,Nat.shiftRight_eq_div_pow]
  omega

theorem finish_ok (s : MachineState) : linearOK s finishScan := by
  simp only [finishScan,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcPut]; simp

theorem finish_state {s : MachineState} {k f l : Nat} {gs : List Nat}
    (h : ScanT k gs f l s) (hf : f ≤ 1000) (hl : l ≤ 1000) :
    Scan k gs f l (execInstrBr (seq s finishScan) (.JAL .x0 2071376)) ∧
      (execInstrBr (seq s finishScan) (.JAL .x0 2071376)).mem = s.mem := by
  have cnt : (s.getReg .x21 - s.getReg .x20) >>> (1 : Nat) = w f := by
    rw [h.endPtr,h.begin]; exact finish_value (by omega)
  have low : s.getReg .x27 >>> (1 : Nat) = w l := by
    rw [h.lower]; exact half_shift (by omega)
  exact ⟨⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.flags,h.begin,h.endPtr,cnt,low⟩,rfl⟩

theorem finishT {s : MachineState} {k f l : Nat} {gs : List Nat}
    (pc : At 10815 s) (h : ScanT k gs f l s) (hf : f ≤ 1000) (hl : l ≤ 1000) :
    Seg s 4 0 (fun v => At 4374 v ∧ Scan k gs f l v ∧ v.mem = s.mem) := by
  refine (straight pc finish_code (finish_ok s)).bind (a := 1) (b := 0) ?_
  rintro _ ⟨a,rfl⟩
  apply ord (i := .JAL .x0 2071376) a (by decide +kernel) (by simp)
    (t := execInstrBr (seq s finishScan) (.JAL .x0 2071376)) rfl rfl (by exact Nat.le_refl 1)
  exact ⟨pc_branch a (signExtend21 2071376) rfl rfl,finish_state h hf hl⟩

theorem scannedT {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 43 s) (lim : k ≤ 16777216) (h : ScanT k gs 0 0 s) :
    Seg s 5883 0 (fun v => At 4374 v ∧ Total k v) := by
  have c := caps gs
  dsimp only at c
  have c1 := c.count
  have c2 := c.subset
  refine (jumpT pc h).bind (a := 5882) (b := 0) ?_
  rintro s' ⟨ps',hs',_⟩
  have u := scan_countT 8 ps' leftT_code hs' lim (by rw [leftT_len]; decide)
    (by decide) (by unfold lvl; decide)
  rw [leftT_len] at u
  refine u.bind (a := 2943) (b := 0) ?_
  rintro t ⟨pt,ht,lt⟩
  have v := scan_countT 8 (show At 7876 t from pt) rightT_code ht lim (by rw [rightT_len]; omega)
    (by decide) (by unfold lvl; decide)
  rw [rightT_len] at v
  refine v.bind (a := 4) (b := 0) ?_
  rintro z ⟨pz,hz,lz⟩
  simp only [zero_add] at hz
  apply (finishT (show At 10815 z from pz) hz (by omega) (by omega)).imp
  rintro v ⟨pv,hv,_⟩
  exact ⟨pv,gs,_,_,hv,c⟩

theorem prefix_runT (d : TD) (p : Positions) (pos : 0 < p.card) :
    Seg (init d p) (5898 + 24*p.card) 0 (fun v => At 4374 v ∧ Total p.card v) := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  rw [show 5898+24*p.card = (7+(24*p.card+1)) + (7+5883) by omega]
  refine (marked d p pos lim).bind (a:=7+5883) (b:=0) ?_
  rintro n ⟨pn,h,gs,g⟩
  refine (scan_initT pn h g lim).bind (a:=5883) (b:=0) ?_
  rintro v ⟨pv,hv,_⟩
  exact scannedT pv lim hv

end C19B.Op
