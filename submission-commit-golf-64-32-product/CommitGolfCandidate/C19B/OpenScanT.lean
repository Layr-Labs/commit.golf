import CommitGolfCandidate.C19B.OpenScan

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000

/-! Frontier scan per sibling pair (opening words 4937..10881) with Cuts S1 & S2:
- Cut S1: 11-word zero-SLTU `widePairB` for `16 ≤ k < 128` (`ext e = 1`, 4c non-emit, 8–9c emit).
- Cut S2: 36-word 16-bit `LHU` paired height-1 flag `gateB` for `128 ≤ k < 256` with singletons first.
  Empty gates cost 4. A singleton costs 9 plus 3 per leaf emitted. A double costs 11 plus
  3 per leaf emitted. Each gate costs at most `5 + 5*mk + emit` because each leaf pair
  emits at most one element and a singleton emits one extra sibling. -/
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 GradedParent.C4

def SegLe (s : MachineState) (c q : Nat) (post : MachineState → Prop) : Prop :=
  ∀ enable f, c ≤ f → ∀ e ∈ support (execute im f s enable),
    ∃ n g z d, d ≤ c ∧ post n ∧ f ≤ g+d ∧ z ∈ support (execute im g n enable) ∧ e = z.charge d q

theorem SegLe.refl {s : MachineState} {P : MachineState → Prop} (h : P s) : SegLe s 0 0 P :=
  fun _ f _ e he => ⟨s, f, e, 0, le_rfl, h, le_rfl, he, by simp [Execution.charge]⟩

theorem SegLe.ofSeg {s : MachineState} {c d q : Nat} {P : MachineState → Prop}
    (le : d ≤ c) (h : Seg s d q P) : SegLe s c q P := by
  intro enable f hf e he
  obtain ⟨n,g,z,hn,hg,hz,rfl⟩ := h enable f (le.trans hf) e he
  exact ⟨n,g,z,d,le,hn,hg,hz,rfl⟩

theorem SegLe.bind {s : MachineState} {c q a b : Nat} {P Q : MachineState → Prop}
    (l : SegLe s c q P) (r : ∀ n, P n → SegLe n a b Q) : SegLe s (c+a) (q+b) Q := by
  intro enable f hf e he
  obtain ⟨n,g,z,d1,hd1,hn,hg,hz,rfl⟩ := l enable f (by omega) e he
  obtain ⟨m,g',z',d2,hd2,hm,hg',hz',rfl⟩ := r n hn enable g (by omega) z hz
  refine ⟨m,g',z',d1+d2,by omega,hm,by omega,hz',?_⟩
  simp [Execution.charge, Nat.add_assoc]

theorem SegLe.bind0 {s : MachineState} {c a : Nat} {P Q : MachineState → Prop}
    (l : SegLe s c 0 P) (r : ∀ n, P n → SegLe n a 0 Q) : SegLe s (c+a) 0 Q :=
  l.bind (b := 0) r

theorem SegLe.imp {s : MachineState} {c q : Nat} {P Q : MachineState → Prop}
    (h : SegLe s c q P) (k : ∀ n, P n → Q n) : SegLe s c q Q := by
  intro enable f hf e he
  obtain ⟨n,g,z,d,hd,hn,hg,hz,rfl⟩ := h enable f hf e he
  exact ⟨n,g,z,d,hd,k n hn,hg,hz,rfl⟩

theorem SegLe.mono {s : MachineState} {c c' q : Nat} {P : MachineState → Prop}
    (le : c ≤ c') (h : SegLe s c q P) : SegLe s c' q P := by
  intro enable f hf e he
  obtain ⟨n,g,z,d,hd,hn,hg,hz,rfl⟩ := h enable f (le.trans hf) e he
  exact ⟨n,g,z,d,hd.trans le,hn,hg,hz,rfl⟩

def startScanP : List Instr :=
  [.LUI .x20 2, .ADDI .x21 .x20 0, .ADDI .x27 .x0 0, .ADDI .x6 .x0 1, .ADDI .x7 .x0 256]

def pairHead (k : Nat) : List Instr :=
  [.LBU .x1 .x0 (BitVec.ofNat 12 (1024+2*k)), .LBU .x2 .x0 (BitVec.ofNat 12 (1024+(2*k+1)))]

def pairTail (r : Reg) (k : Nat) : List Instr :=
  [.ADDI .x3 r (BitVec.ofNat 12 (2*k)), .SH .x21 .x3 0, .ADDI .x21 .x21 2] ++
  (if k < 128 then [Instr.ADDI .x27 .x27 1] else [])

def pairSkip (k : Nat) : BitVec 13 := if k < 128 then 20 else 16

def emitConst (c : Nat) : List Instr :=
  [.ADDI .x3 .x0 (BitVec.ofNat 12 c), .SH .x21 .x3 0, .ADDI .x21 .x21 2]

def emitUpperTail : List Instr :=
  [.SH .x21 .x3 0, .ADDI .x21 .x21 2, .ADDI .x27 .x27 1]

def widePairB (j k : Nat) : List Instr :=
  [ldI j .x1 (BitVec.ofNat 12 (1024+span j*(2*k))),
   ldI j .x2 (BitVec.ofNat 12 (1024+span j*(2*k+1))),
   .BEQ .x1 .x0 16,
   .BNE .x2 .x0 32,
   .ADDI .x3 .x0 (BitVec.ofNat 12 (2*k+1)),
   .JAL .x0 12,
   .BEQ .x2 .x0 20,
   .ADDI .x3 .x0 (BitVec.ofNat 12 (2*k))] ++ emitUpperTail

def ext (e : Nat) : Nat := if 2 ≤ e ∧ e ≤ 4 then 1 else 0

def pairB (k : Nat) : List Instr :=
  if 64 ≤ k ∧ k < 128 then widePairB 1 k
  else if 32 ≤ k ∧ k < 64 then widePairB 2 k
  else if 16 ≤ k ∧ k < 32 then widePairB 3 k
  else pairHead k ++ (.BEQ .x1 .x2 (pairSkip k) :: pairTail .x1 k)

def gateB (k : Nat) : List Instr :=
  [.LHU .x4 .x0 (BitVec.ofNat 12 (1024+2*k)),
   .BEQ .x4 .x6 64,
   .BEQ .x4 .x7 100,
   .BEQ .x4 .x0 132] ++
  pairB (2*k) ++ pairB (2*k+1) ++ [.JAL .x0 80] ++
  pairB (2*k) ++ emitConst (2*k+1) ++ [.JAL .x0 40] ++
  emitConst (2*k) ++ pairB (2*k+1)

def scanP : Nat → Nat → List Instr
  | k, 0 => gateB k
  | k, d+1 => scanP (2*k) d ++ (pairB k ++ scanP (2*k+1) d)

def finishP : List Instr := [.SUB .x26 .x21 .x20, .SRLI .x26 .x26 1, .SUB .x27 .x26 .x27]

theorem startP_code : covers 144 startScanP = true := by decide +kernel
set_option maxHeartbeats 30000000 in
theorem scanP_code : covers 4937 (scanP 1 7) = true := by decide +kernel
theorem finishP_code : covers 10882 finishP = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem scanP_len : (scanP 1 7).length = 5945 := by decide +kernel

/-! ### The emitted list -/

def pick (g : List Nat) (k e : Nat) : List Nat :=
  if capIsMarked g (2*k) e = capIsMarked g (2*k+1) e then []
  else [2*k + (if capIsMarked g (2*k) e then 1 else 0)]

def emitP (g : List Nat) : Nat → Nat → List Nat
  | k, 0 => pick g k 0
  | k, d+1 => emitP g (2*k) d ++ (pick g k (d+1) ++ emitP g (2*k+1) d)

theorem emit_eq (g : List Nat) (k d : Nat) :
    emitP g k d = if capIsMarked g k (d+1) then
      capFrontierNodes g (2*k) d ++ capFrontierNodes g (2*k+1) d else [] := by
  induction d generalizing k with
  | zero =>
    rw [emitP,pick,cap_marked_children]
    cases a : capIsMarked g (2*k) 0 <;> cases b : capIsMarked g (2*k+1) 0 <;>
      simp [capFrontierNodes,a,b]
  | succ d ih =>
    rw [emitP,ih,ih,pick,cap_marked_children g k (d+1)]
    cases a : capIsMarked g (2*k) (d+1) <;> cases b : capIsMarked g (2*k+1) (d+1) <;>
      simp [capFrontierNodes,a,b]

theorem emit_root (g : List Nat) : emitP g 1 8 = picked g 2 8 ++ picked g 3 8 := by
  rw [emit_eq]
  unfold picked
  cases h : capIsMarked g 1 (8+1) <;> simp [h]

def uppers (xs : List Nat) := (xs.filter (fun n => decide (n < 256))).length

theorem uppers_eq (xs : List Nat) : uppers xs = xs.length - leaves16 xs := by
  have eq : uppers xs + leaves16 xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      unfold uppers leaves16 at *
      by_cases h : i < 256
      · simp [h,show ¬ 256 ≤ i by omega]; omega
      · simp [h,show 256 ≤ i by omega]; omega
  omega

theorem uppers_app (xs ys : List Nat) : uppers (xs++ys) = uppers xs + uppers ys := by
  simp [uppers]

theorem pick_len (g : List Nat) (k e : Nat) :
    (pick g k e).length ≤ 1 ∧ uppers (pick g k e) = if k < 128 then (pick g k e).length else 0 := by
  unfold pick
  split
  · simp [uppers]
  · by_cases h : k < 128
    · have : 2*k + (if capIsMarked g (2*k) e then 1 else 0) < 256 := by split <;> omega
      simp [uppers,h,this]
    · have : ¬ 2*k + (if capIsMarked g (2*k) e then 1 else 0) < 256 := by split <;> omega
      simp [uppers,h,this]

/-! ### Marked height-1 nodes -/

def bit (b : Bool) : Nat := if b then 1 else 0

def mk (g : List Nat) : Nat → Nat → Nat
  | k, 0 => bit (capIsMarked g (2*k) 1) + bit (capIsMarked g (2*k+1) 1)
  | k, d+1 => mk g (2*k) d + mk g (2*k+1) d

def fixedG : Nat → Nat
  | 0 => 5
  | d+1 => fixedG d + (3 + ext (d+2) + fixedG d)

def inside (g : List Nat) (h n : Nat) : Nat := (g.filter (fun x => x / 2^h == n)).length

theorem bit_le (g : List Nat) (h n : Nat) : bit (capIsMarked g n h) ≤ inside g h n := by
  unfold capIsMarked inside bit
  induction g with
  | nil => simp
  | cons x g ih =>
    cases hx : (x / 2^h == n)
    · simp only [List.any_cons,List.filter_cons,hx,Bool.false_or,Bool.false_eq_true,↓reduceIte]
      exact ih
    · simp only [List.any_cons,List.filter_cons,hx,Bool.true_or,↓reduceIte,List.length_cons]
      omega

theorem inside_split (g : List Nat) (h n : Nat) :
    inside g (h+1) n = inside g h (2*n) + inside g h (2*n+1) := by
  unfold inside
  induction g with
  | nil => rfl
  | cons x g ih =>
    have e : x / 2^(h+1) = x / 2^h / 2 := by rw [Nat.div_div_eq_div_mul,← Nat.pow_succ]
    simp only [List.filter_cons,e,beq_iff_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem mk_le (g : List Nat) (k d : Nat) : mk g k d ≤ inside g (d+2) k := by
  induction d generalizing k with
  | zero =>
    have a := bit_le g 1 (2*k)
    have b := bit_le g 1 (2*k+1)
    have c := inside_split g 1 k
    rw [mk]
    exact (Nat.add_le_add a b).trans (Nat.le_of_eq c.symm)
  | succ d ih =>
    have a := ih (2*k)
    have b := ih (2*k+1)
    have c := inside_split g (d+2) k
    rw [mk]
    exact (Nat.add_le_add a b).trans (Nat.le_of_eq c.symm)

theorem mk_top (g : List Nat) : mk g 1 7 ≤ g.length :=
  (mk_le g 1 7).trans (List.length_filter_le _ _)

theorem unmarked_pick (g : List Nat) (j : Nat) (h : capIsMarked g j 1 = false) : pick g j 0 = [] := by
  have c : capIsMarked g j 1 = _ := cap_marked_children g j 0
  rw [h] at c
  unfold pick
  cases a : capIsMarked g (2*j) 0 <;> cases b : capIsMarked g (2*j+1) 0 <;> simp [a,b] at c ⊢

/-! ### Scan state & helpers -/

structure ScanP (k : Nat) (gs : List Nat) (f l : Nat) (s : MachineState) : Prop extends Base k s where
  flags : WMarks s gs
  begin : s.getReg .x20 = 8192
  endPtr : s.getReg .x21 = w (8192+2*f)
  upper : s.getReg .x27 = w l
  one6 : s.getReg .x6 = 1#64
  hi7 : s.getReg .x7 = 256#64

theorem ScanP.move {k f l : Nat} {gs : List Nat} {s t : MachineState} (h : ScanP k gs f l s)
    (mem : t.mem = s.mem)
    (reg : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → t.getReg r = s.getReg r) :
    ScanP k gs f l t :=
  ⟨⟨(reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.trap,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.out,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.size,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.start,
    fun j hj => by simpa [MachineState.getMem, mem] using h.loaded j hj⟩,
    fun d n hd ok b => by
      simpa [flag, mb, MachineState.getByte, MachineState.getMem, mem] using h.flags d n hd ok b,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.begin,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.endPtr,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.upper,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.one6,
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.hi7⟩

theorem ScanP.pc {k f l : Nat} {gs : List Nat} {s : MachineState} (h : ScanP k gs f l s)
    (x : Word) : ScanP k gs f l (s.setPC x) :=
  h.move rfl (fun _ _ _ _ _ _ => MachineState.getReg_setPC ..)

theorem pair_lvl {e k : Nat} (he : e ≤ 8) (b : lvl (e+1) k) : lvl e (2*k) ∧ lvl e (2*k+1) := by
  have p : 2^(9-e) = 2*2^(9-(e+1)) := by
    rw [show 9-e=9-(e+1)+1 by omega,pow_succ,Nat.mul_comm]
  unfold lvl at *; omega

theorem flag_word {s : MachineState} {gs : List Nat} {n e : Nat} (m : WMarks s gs) (he : e ≤ 9)
    (ok : e ≤ 1 ∨ 5 ≤ e) (lv : lvl e n) : byteR s n = w (if capIsMarked gs n e then 1 else 0) := by
  unfold byteR
  rw [byte_addr s n (lvl_lt lv)]
  have h := m e n he ok lv
  unfold flag mb at h
  change (s.getByte (BitVec.ofNat 64 (1024+n))).zeroExtend 64 = _
  rw [h]
  cases capIsMarked gs n e <;> rfl

theorem head_ok (s : MachineState) {k : Nat} (lt : 2*k+1 < 1024) : linearOK s (pairHead k) := by
  have v := byte_valid s (2*k) (by omega)
  have u := byte_valid s (2*k+1) lt
  simp (disch := decide) only [pairHead,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,instructionCycles,pcPut,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    v,u,↓reduceIte] <;> simp

theorem head_state {s : MachineState} {gs : List Nat} {k e : Nat} (m : WMarks s gs) (he : e ≤ 9)
    (ok : e ≤ 1 ∨ 5 ≤ e) (l0 : lvl e (2*k)) (l1 : lvl e (2*k+1)) :
    (seq s (pairHead k)).getReg .x1 = w (if capIsMarked gs (2*k) e then 1 else 0) ∧
    (seq s (pairHead k)).getReg .x2 = w (if capIsMarked gs (2*k+1) e then 1 else 0) ∧
    (seq s (pairHead k)).mem = s.mem ∧
    ∀ r, r ≠ .x1 → r ≠ .x2 → (seq s (pairHead k)).getReg r = s.getReg r := by
  have a := flag_word m he ok l0
  have b := flag_word m he ok l1
  unfold byteR at a b
  refine ⟨?_,?_,rfl,?_⟩
  · simp (disch := decide) only [seq,pairHead,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
    exact a
  · simp (disch := decide) only [seq,pairHead,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
    exact b
  · intro r h1 h2
    simp only [seq,pairHead,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2)]

theorem bit_eq {a b : Bool} :
    (w (if a then 1 else 0) == w (if b then 1 else 0)) = decide (a = b) := by
  cases a <;> cases b <;> rfl

theorem tail_ok {s : MachineState} {r : Reg} {k f : Nat} (size : f ≤ 1000)
    (endPtr : s.getReg .x21 = w (8192+2*f)) : linearOK s (pairTail r k) := by
  have ok : accessValid (s.getReg .x21 + signExtend12 0) 2 = true := by
    rw [endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  unfold pairTail; split <;>
    simp (disch := decide) only [List.cons_append,List.nil_append,List.append_nil,linearOK,
      ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,instructionCycles,pcPut,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      ok,↓reduceIte] <;> simp

theorem tail_price (r : Reg) (k : Nat) : price (pairTail r k) = 3 + (if k < 128 then 1 else 0) := by
  unfold pairTail; split <;> rfl

theorem tail_len (r : Reg) (k : Nat) : (pairTail r k).length = 3 + (if k < 128 then 1 else 0) := by
  unfold pairTail; split <;> rfl

theorem end2 (f : Nat) : w (8192+2*f) + signExtend12 2 = w (8192+2*(f+1)) := by
  change w (8192+2*f) + w 2 = _
  unfold w
  rw [BitVec.ofNat_add_ofNat,show 8192+2*f+2 = 8192+2*(f+1) by omega]

theorem low1 (l : Nat) : w l + signExtend12 1 = w (l+1) := by
  change w l + w 1 = _
  unfold w
  rw [BitVec.ofNat_add_ofNat]

theorem tail_mem {s : MachineState} {r : Reg} {k f b : Nat} (hk : k < 512) (hb : b ≤ 1)
    (endPtr : s.getReg .x21 = w (8192+2*f)) (x1 : s.getReg r = w b) :
    (seq s (pairTail r k)).mem =
      (s.setHalfword (w (8192+2*f)) (BitVec.ofNat 16 (2*k+b))).mem := by
  have addr : s.getReg .x21 + signExtend12 0 = w (8192+2*f) := by
    rw [endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  have val : (s.getReg r + signExtend12 (BitVec.ofNat 12 (2*k))).truncate 16 =
      BitVec.ofNat 16 (2*k+b) := by
    rw [offset_of_small (by omega),x1]
    unfold w
    rw [BitVec.ofNat_add_ofNat,Nat.add_comm]
    simp [BitVec.truncate]
  rw [← addr,← val]
  unfold pairTail
  split <;> rfl

theorem tail_state {s : MachineState} {r : Reg} {K k f l : Nat} {gs : List Nat}
    (h : ScanP K gs f l s) (lim : K ≤ 16777216) (size : f ≤ 1000) :
    ScanP K gs (f+1) (l + if k < 128 then 1 else 0) (seq s (pairTail r k)) := by
  let a := s.getReg .x21 + signExtend12 0
  have ha : a = w (8192+2*f) := by
    unfold a; rw [h.endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  let v := (s.getReg r + signExtend12 (BitVec.ofNat 12 (2*k))).truncate 16
  have ld := low_store h.loaded lim size _ ha v
  have marks := store_flags h.flags size _ ha v
  have endp : s.getReg .x21 + signExtend12 2 = w (8192+2*(f+1)) := by
    rw [h.endPtr]; exact end2 f
  unfold pairTail
  split
  · exact ⟨⟨h.trap,h.out,h.size,h.start,ld⟩,marks,h.begin,endp,by
      change s.getReg .x27 + signExtend12 1 = _
      rw [h.upper]; exact low1 l, h.one6, h.hi7⟩
  · exact ⟨⟨h.trap,h.out,h.size,h.start,ld⟩,marks,h.begin,endp,by
      rw [Nat.add_zero]; exact h.upper, h.one6, h.hi7⟩

theorem emitConst_ok {s : MachineState} (c : Nat) {f : Nat} (size : f ≤ 1000)
    (endPtr : s.getReg .x21 = w (8192+2*f)) : linearOK s (emitConst c) := by
  have ok : accessValid (s.getReg .x21 + signExtend12 0) 2 = true := by
    rw [endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  simp (disch := decide) only [emitConst,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,instructionCycles,pcPut,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,ok,↓reduceIte] <;> simp

theorem emitConst_mem {s : MachineState} {c f : Nat} (hc : c < 1024)
    (endPtr : s.getReg .x21 = w (8192+2*f)) :
    (seq s (emitConst c)).mem =
      (s.setHalfword (w (8192+2*f)) (BitVec.ofNat 16 c)).mem := by
  have addr : s.getReg .x21 + signExtend12 0 = w (8192+2*f) := by
    rw [endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  have x0 : s.getReg .x0 = 0#64 := rfl
  have val : (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 c)).truncate 16 =
      BitVec.ofNat 16 c := by
    rw [x0, BitVec.zero_add, offset_of_small (by omega)]
    simp [w, BitVec.truncate]
  rw [← addr, ← val]
  rfl

theorem emitConst_state {s : MachineState} {K c f l : Nat} {gs : List Nat}
    (h : ScanP K gs f l s) (lim : K ≤ 16777216) (size : f ≤ 1000) :
    ScanP K gs (f+1) l (seq s (emitConst c)) := by
  let a := s.getReg .x21 + signExtend12 0
  have ha : a = w (8192+2*f) := by
    unfold a; rw [h.endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  let v := (s.getReg .x0 + signExtend12 (BitVec.ofNat 12 c)).truncate 16
  have ld := low_store h.loaded lim size _ ha v
  have marks := store_flags h.flags size _ ha v
  have endp : s.getReg .x21 + signExtend12 2 = w (8192+2*(f+1)) := by
    rw [h.endPtr]; exact end2 f
  exact ⟨⟨h.trap,h.out,h.size,h.start,ld⟩,marks,h.begin,endp,h.upper,h.one6,h.hi7⟩

theorem emitUpperTail_ok {s : MachineState} {f : Nat} (size : f ≤ 1000)
    (endPtr : s.getReg .x21 = w (8192+2*f)) : linearOK s emitUpperTail := by
  have ok : accessValid (s.getReg .x21 + signExtend12 0) 2 = true := by
    rw [endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
    simp [accessValid,rangeValid,w,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  simp (disch := decide) only [emitUpperTail,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,instructionCycles,pcPut,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,ok,↓reduceIte] <;> simp

theorem emitUpperTail_mem {s : MachineState} {c f : Nat}
    (endPtr : s.getReg .x21 = w (8192+2*f)) (hx3 : s.getReg .x3 = w c) :
    (seq s emitUpperTail).mem =
      (s.setHalfword (w (8192+2*f)) (BitVec.ofNat 16 c)).mem := by
  have addr : s.getReg .x21 + signExtend12 0 = w (8192+2*f) := by
    rw [endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  have val : (s.getReg .x3).truncate 16 = BitVec.ofNat 16 c := by
    rw [hx3]; simp [w, BitVec.truncate]
  rw [← addr, ← val]
  rfl

theorem emitUpperTail_state {s : MachineState} {K f l : Nat} {gs : List Nat}
    (h : ScanP K gs f l s) (lim : K ≤ 16777216) (size : f ≤ 1000) :
    ScanP K gs (f+1) (l+1) (seq s emitUpperTail) := by
  let a := s.getReg .x21 + signExtend12 0
  have ha : a = w (8192+2*f) := by
    unfold a; rw [h.endPtr,show signExtend12 0 = 0#64 by decide,BitVec.add_zero]
  let v := (s.getReg .x3).truncate 16
  have ld := low_store h.loaded lim size _ ha v
  have marks := store_flags h.flags size _ ha v
  have endp : s.getReg .x21 + signExtend12 2 = w (8192+2*(f+1)) := by
    rw [h.endPtr]; exact end2 f
  refine ⟨⟨h.trap,h.out,h.size,h.start,ld⟩,marks,h.begin,endp, ?_, h.one6, h.hi7⟩
  change s.getReg .x27 + signExtend12 1 = _
  rw [h.upper]; exact low1 l

theorem skip_target {q k : Nat} (hq : q < 40000) :
    tgt q (signExtend13 (pairSkip k)).toNat = some (q+4+(if k < 128 then 1 else 0)) := by
  unfold pairSkip tgt
  by_cases h : k < 128
  · simp only [h,↓reduceIte]
    rw [show (signExtend13 20).toNat = 20 by decide,ite_eq_left (by omega)]; congr 1; omega
  · simp only [h,↓reduceIte]
    rw [show (signExtend13 16).toNat = 16 by decide,ite_eq_left (by omega)]; congr 1; omega

theorem pair_min_upper {k : Nat} (hk : k < 128) : 7 ≤ (pairB k).length ∧ (pairB k).length ≤ 11 := by
  unfold pairB
  by_cases a : 64 ≤ k ∧ k < 128
  · rw [if_pos a]; simp [widePairB, emitUpperTail]
  · rw [if_neg a]
    by_cases b : 32 ≤ k ∧ k < 64
    · rw [if_pos b]; simp [widePairB, emitUpperTail]
    · rw [if_neg b]
      by_cases c : 16 ≤ k ∧ k < 32
      · rw [if_pos c]; simp [widePairB, emitUpperTail]
      · rw [if_neg c]
        simp only [List.length_append,List.length_cons,List.length_nil,tail_len,if_pos hk,pairHead]
        omega

theorem leaf_length {j : Nat} (hj : 128 ≤ j) : (pairB j).length = 6 := by
  unfold pairB
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp only [List.length_append,List.length_cons,List.length_nil,tail_len,
    if_neg (Nat.not_lt.mpr hj),pairHead]

theorem gate_length {k : Nat} (hk : 128 ≤ k) : (gateB k).length = 36 := by
  unfold gateB emitConst
  simp only [List.length_append,List.length_cons,List.length_nil,
    leaf_length (show 128 ≤ 2*k by omega),leaf_length (show 128 ≤ 2*k+1 by omega)]

theorem stored_pair_parts {p k : Nat} (h1 : ¬ (64 ≤ k ∧ k < 128))
    (h2 : ¬ (32 ≤ k ∧ k < 64)) (h3 : ¬ (16 ≤ k ∧ k < 32)) (cov : covers p (pairB k) = true) :
    covers p (pairHead k) = true ∧
    atWord (p+2) = some (.BEQ .x1 .x2 (pairSkip k)) ∧
    covers (p+3) (pairTail .x1 k) = true ∧ p+2 < 30272 := by
  unfold pairB at cov
  rw [if_neg h1, if_neg h2, if_neg h3, covers_append] at cov
  obtain ⟨op, rest⟩ := covers_at cov.2
  rw [show (pairHead k).length = 2 from rfl] at op rest
  have bound : p+2 < 30272 := by by_contra h; simp [atWord,h] at op
  exact ⟨cov.1, op, rest, bound⟩

theorem widePair_parts {p j k : Nat} (cov : covers p (widePairB j k) = true) :
    atWord p = some (ldI j .x1 (BitVec.ofNat 12 (1024+span j*(2*k)))) ∧
    atWord (p+1) = some (ldI j .x2 (BitVec.ofNat 12 (1024+span j*(2*k+1)))) ∧
    atWord (p+2) = some (.BEQ .x1 .x0 16) ∧
    atWord (p+3) = some (.BNE .x2 .x0 32) ∧
    atWord (p+4) = some (.ADDI .x3 .x0 (BitVec.ofNat 12 (2*k+1))) ∧
    atWord (p+5) = some (.JAL .x0 12) ∧
    atWord (p+6) = some (.BEQ .x2 .x0 20) ∧
    atWord (p+7) = some (.ADDI .x3 .x0 (BitVec.ofNat 12 (2*k))) ∧
    covers (p+8) emitUpperTail = true ∧ p+8 < 30272 := by
  unfold widePairB at cov
  obtain ⟨o0, c1⟩ := covers_at cov
  obtain ⟨o1, c2⟩ := covers_at c1
  obtain ⟨o2, c3⟩ := covers_at c2
  obtain ⟨o3, c4⟩ := covers_at c3
  obtain ⟨o4, c5⟩ := covers_at c4
  obtain ⟨o5, c6⟩ := covers_at c5
  obtain ⟨o6, c7⟩ := covers_at c6
  obtain ⟨o7, c8⟩ := covers_at c7
  have o8 := (covers_at c8).1
  have bnd : p+8 < 30272 := by by_contra h; simp [atWord,h] at o8
  exact ⟨o0, o1, o2, o3, o4, o5, o6, o7, c8, bnd⟩

theorem pair_kind {k e : Nat} (he : e ≤ 8) (lv : lvl (e+1) k) :
    (2 ≤ e ∧ e ≤ 4 ∧ k < 128 ∧ pairB k = widePairB (e-1) k) ∨
    ((e ≤ 1 ∨ 5 ≤ e) ∧ ¬ (64 ≤ k ∧ k < 128) ∧ ¬ (32 ≤ k ∧ k < 64) ∧ ¬ (16 ≤ k ∧ k < 32)) := by
  unfold lvl at lv
  interval_cases e <;> norm_num at lv
  all_goals first
    | exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
    | exact Or.inl ⟨by omega, by omega, by omega, by unfold pairB; rw [if_pos ⟨by omega, by omega⟩]⟩
    | exact Or.inl ⟨by omega, by omega, by omega, by unfold pairB; rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]⟩
    | exact Or.inl ⟨by omega, by omega, by omega, by unfold pairB; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]⟩

theorem pair_branch {t : MachineState} {gs : List Nat} {a b : Reg} {k e : Nat}
    (r1 : t.getReg a = w (if capIsMarked gs (2*k) e then 1 else 0))
    (r2 : t.getReg b = w (if capIsMarked gs (2*k+1) e then 1 else 0)) :
    execInstrBr t (.BEQ a b (pairSkip k)) =
      if capIsMarked gs (2*k) e = capIsMarked gs (2*k+1) e then
        t.setPC (t.pc + signExtend13 (pairSkip k)) else t.setPC (t.pc + 4) := by
  simp only [execInstrBr,r1,r2,bit_eq,decide_eq_true_eq]

theorem branch_run {t : MachineState} {gs : List Nat} {a b : Reg} {q K k f l e : Nat}
    (pt : At q t) (op : atWord q = some (.BEQ a b (pairSkip k)))
    (covT : covers (q+1) (pairTail a k) = true) (bound : q < 40000)
    (r1 : t.getReg a = w (if capIsMarked gs (2*k) e then 1 else 0))
    (r2 : t.getReg b = w (if capIsMarked gs (2*k+1) e then 1 else 0))
    (stT : ScanP K gs f l t) (lim : K ≤ 16777216) (size : f ≤ 1000) :
    Seg t (1 + (3*(pick gs k e).length + uppers (pick gs k e))) 0
      (fun v => At (q+4+(if k < 128 then 1 else 0)) v ∧
        ScanP K gs (f+(pick gs k e).length) (l+uppers (pick gs k e)) v) := by
  have hn := pair_branch (k := k) r1 r2
  have fst : Seg t 1 0 (fun v => v = execInstrBr t (.BEQ a b (pairSkip k))) :=
    ord (i := .BEQ a b (pairSkip k)) pt op (by simp) rfl rfl (Nat.le_refl 1) rfl
  refine fst.bind (b := 0) ?_
  rintro _ rfl
  obtain ⟨plen,pupper⟩ := pick_len gs k e
  by_cases same : capIsMarked gs (2*k) e = capIsMarked gs (2*k+1) e
  · have none : pick gs k e = [] := by unfold pick; rw [ite_eq_left same]
    rw [none,hn,ite_eq_left same]
    exact .refl ⟨pc_branch pt (signExtend13 (pairSkip k)) rfl (skip_target bound),stT.pc _⟩
  · have one : (pick gs k e).length = 1 := by unfold pick; rw [ite_eq_right same]; rfl
    rw [hn,ite_eq_right same]
    have pn : At (q+1) (t.setPC (t.pc + 4)) := pc_next pt (by omega)
    have stN := stT.pc (t.pc + 4)
    have run := straight pn covT (tail_ok size stN.endPtr)
    rw [tail_price,tail_len] at run
    rw [pupper,one,show 3*1 + (if k < 128 then 1 else 0) = 3 + (if k < 128 then 1 else 0) by omega]
    apply run.imp
    rintro _ ⟨pv,rfl⟩
    exact ⟨by unfold At at pv ⊢; omega, tail_state stN lim size⟩

theorem w_beq_zero {n : Nat} (hn : n < 18446744073709551616) :
    (w n == 0#64) = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro eq
    have := congrArg BitVec.toNat eq
    simp only [w, BitVec.toNat_ofNat, two_pow_64, Nat.mod_eq_of_lt hn] at this
    exact h this

theorem w_bne_zero {n : Nat} (hn : n < 18446744073709551616) :
    (w n != 0#64) = decide (n ≠ 0) := by
  rw [bne, w_beq_zero hn]
  by_cases h : n = 0 <;> simp [h]

theorem widePair_run {s : MachineState} {gs : List Nat} {p K k f l j : Nat}
    (pc : At p s) (cov : covers p (widePairB j k) = true) (st : ScanP K gs f l s)
    (lim : K ≤ 16777216) (size : f ≤ 1000) (hk : k < 128) (h1 : 1 ≤ j) (h3 : j ≤ 3)
    (lv : lvl (j+2) k) :
    SegLe s (4 + (3*(pick gs k (j+1)).length + 2*uppers (pick gs k (j+1)))) 0
      (fun v => At (p+11) v ∧
        ScanP K gs (f+(pick gs k (j+1)).length) (l+uppers (pick gs k (j+1))) v) := by
  obtain ⟨op0, op1, op2, op3, op4, op5, op6, op7, cov8, bnd⟩ := widePair_parts cov
  obtain ⟨l0, l1⟩ := pair_lvl (e := j+1) (by omega) lv
  have low : ∀ c, lvl 1 c → flag s c = lit (capIsMarked gs c 1) :=
    fun c lc => st.flags 1 c (by decide) (Or.inl le_rfl) lc
  obtain ⟨ba, pa⟩ := lowSum_spec low j (by omega) l0
  obtain ⟨bb, pb⟩ := lowSum_spec low j (by omega) l1
  have big : 2^(8*2^j) ≤ 18446744073709551616 := by
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals norm_num
  let a := lowSum s (2*k) j
  let b := lowSum s (2*k+1) j
  have ha : a < 18446744073709551616 := by omega
  have hb : b < 18446744073709551616 := by omega
  obtain ⟨e0, o0⟩ := ld_step s .x1 h1 h3 l0
  let s1 := (s.setReg .x1 (w a)).setPC (s.pc+4)
  have p1 : At (p+1) s1 := pc_next pc (by omega)
  obtain ⟨e1, o1⟩ := ld_step s1 .x2 h1 h3 l1
  rw [lowSum_congr (show s1.mem = s.mem from rfl)] at e1
  let s2 := (s1.setReg .x2 (w b)).setPC (s1.pc+4)
  have p2 : At (p+2) s2 := pc_next p1 (by omega)
  have st2 : ScanP K gs f l s2 := st.move rfl (fun r r1 r2 _ _ _ => by
    simp only [s2, s1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm r2),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm r1)])
  have step0 : Seg s 1 0 (· = s1) :=
    ord pc op0 (ld_cost ..).2 (o0.trans (congrArg some e0)) (ld_cost ..).1 le_rfl rfl
  have step1 : Seg s1 1 0 (· = s2) :=
    ord p1 op1 (ld_cost ..).2 (o1.trans (congrArg some e1)) (ld_cost ..).1 le_rfl rfl
  have pre2 : Seg s 2 0 (· = s2) := step0.bind (b := 0) fun _ h => h ▸ step1
  cases m0 : capIsMarked gs (2*k) (j+1) <;> cases m1 : capIsMarked gs (2*k+1) (j+1)
  · have za : a = 0 := by
      by_contra nz; have t := pa.mp (Nat.pos_of_ne_zero nz); rw [m0] at t; cases t
    have zb : b = 0 := by
      by_contra nz; have t := pb.mp (Nat.pos_of_ne_zero nz); rw [m1] at t; cases t
    have hp : pick gs k (j+1) = [] := by unfold pick; rw [m0, m1]; rfl
    rw [hp]; simp only [List.length_nil, uppers, List.filter_nil, Nat.mul_zero, Nat.add_zero]
    apply SegLe.ofSeg le_rfl
    rw [show (4:Nat) = 2 + (1 + 1) from rfl]
    refine pre2.bind (b := 0) ?_; rintro _ rfl
    let s3 := s2.setPC (s2.pc + signExtend13 16)
    have br1 : execInstrBr s2 (.BEQ .x1 .x0 16) = s3 := by
      simp only [execInstrBr]
      rw [show s2.getReg .x1 = w a from rfl, show s2.getReg .x0 = 0#64 from rfl, w_beq_zero ha]
      simp [za, s3]
    have d1 : tgt (p+2) (signExtend13 16).toNat = some (p+6) := by
      unfold tgt; rw [show (signExtend13 16).toNat = 16 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p6 : At (p+6) s3 := pc_branch p2 (signExtend13 16) rfl d1
    refine (ord p2 op2 (by simp) (congrArg some br1) rfl le_rfl rfl).bind (b := 0) ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + signExtend13 20)
    have br2 : execInstrBr s3 (.BEQ .x2 .x0 20) = s4 := by
      simp only [execInstrBr]
      rw [show s3.getReg .x2 = w b from rfl, show s3.getReg .x0 = 0#64 from rfl, w_beq_zero hb]
      simp [zb, s4]
    have d2 : tgt (p+6) (signExtend13 20).toNat = some (p+11) := by
      unfold tgt; rw [show (signExtend13 20).toNat = 20 by decide, ite_eq_left (by omega)]; congr 1; omega
    exact ord p6 op6 (by simp) (congrArg some br2) rfl le_rfl
      ⟨pc_branch p6 (signExtend13 20) rfl d2, (st2.pc (s2.pc + signExtend13 16)).pc (s3.pc + signExtend13 20)⟩
  · have za : a = 0 := by
      by_contra nz; have t := pa.mp (Nat.pos_of_ne_zero nz); rw [m0] at t; cases t
    have pb_pos : 0 < b := pb.mpr m1
    have hp : pick gs k (j+1) = [2*k] := by unfold pick; rw [m0, m1]; simp
    have hlen : (pick gs k (j+1)).length = 1 := by rw [hp]; rfl
    have hup : uppers (pick gs k (j+1)) = 1 := by rw [(pick_len gs k (j+1)).2, if_pos hk, hlen]
    rw [hlen, hup]
    apply SegLe.ofSeg (d := 8) (by decide)
    rw [show (8:Nat) = 2 + (1 + (1 + (1 + 3))) from rfl]
    refine pre2.bind (b := 0) ?_; rintro _ rfl
    let s3 := s2.setPC (s2.pc + signExtend13 16)
    have br1 : execInstrBr s2 (.BEQ .x1 .x0 16) = s3 := by
      simp only [execInstrBr]
      rw [show s2.getReg .x1 = w a from rfl, show s2.getReg .x0 = 0#64 from rfl, w_beq_zero ha]
      simp [za, s3]
    have d1 : tgt (p+2) (signExtend13 16).toNat = some (p+6) := by
      unfold tgt; rw [show (signExtend13 16).toNat = 16 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p6 : At (p+6) s3 := pc_branch p2 (signExtend13 16) rfl d1
    refine (ord p2 op2 (by simp) (congrArg some br1) rfl le_rfl rfl).bind (b := 0) ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + 4)
    have br2 : execInstrBr s3 (.BEQ .x2 .x0 20) = s4 := by
      simp only [execInstrBr]
      rw [show s3.getReg .x2 = w b from rfl, show s3.getReg .x0 = 0#64 from rfl, w_beq_zero hb]
      simp [show ¬ (b = 0) by omega, s4]
    have p7 : At (p+7) s4 := pc_next p6 (by omega)
    refine (ord p6 op6 (by simp) (congrArg some br2) rfl le_rfl rfl).bind (b := 0) ?_; rintro _ rfl
    let s5 := execInstrBr s4 (.ADDI .x3 .x0 (BitVec.ofNat 12 (2*k)))
    have p8 : At (p+8) s5 := pc_next p7 (by omega)
    have st4 : ScanP K gs f l s4 := (st2.pc (s2.pc + signExtend13 16)).pc (s3.pc + 4)
    have st5 : ScanP K gs f l s5 := st4.move rfl (fun r _ _ r3 _ _ => by
      simp only [s5, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm r3)])
    refine (ord p7 op7 (by simp) rfl rfl le_rfl rfl).bind (b := 0) ?_; rintro _ rfl
    apply (straight p8 cov8 (emitUpperTail_ok size st5.endPtr)).imp
    rintro _ ⟨pv, rfl⟩
    exact ⟨by unfold At at pv ⊢; simpa [emitUpperTail] using pv, emitUpperTail_state st5 lim size⟩
  · have pa_pos : 0 < a := pa.mpr m0
    have zb : b = 0 := by
      by_contra nz; have t := pb.mp (Nat.pos_of_ne_zero nz); rw [m1] at t; cases t
    have hp : pick gs k (j+1) = [2*k+1] := by unfold pick; rw [m0, m1]; simp
    have hlen : (pick gs k (j+1)).length = 1 := by rw [hp]; rfl
    have hup : uppers (pick gs k (j+1)) = 1 := by rw [(pick_len gs k (j+1)).2, if_pos hk, hlen]
    rw [hlen, hup]
    apply SegLe.ofSeg (d := 9) (by decide)
    rw [show (9:Nat) = 2 + (1 + (1 + (1 + (1 + 3)))) from rfl]
    refine pre2.bind (b := 0) ?_; rintro _ rfl
    let s3 := s2.setPC (s2.pc + 4)
    have br1 : execInstrBr s2 (.BEQ .x1 .x0 16) = s3 := by
      simp only [execInstrBr]
      rw [show s2.getReg .x1 = w a from rfl, show s2.getReg .x0 = 0#64 from rfl, w_beq_zero ha]
      simp [show ¬ (a = 0) by omega, s3]
    have p3 : At (p+3) s3 := pc_next p2 (by omega)
    refine (ord p2 op2 (by simp) (congrArg some br1) rfl le_rfl rfl).bind (b := 0) ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + 4)
    have br2 : execInstrBr s3 (.BNE .x2 .x0 32) = s4 := by
      simp only [execInstrBr]
      rw [show s3.getReg .x2 = w b from rfl, show s3.getReg .x0 = 0#64 from rfl, w_bne_zero hb]
      simp [zb, s4]
    have p4 : At (p+4) s4 := pc_next p3 (by omega)
    refine (ord p3 op3 (by simp) (congrArg some br2) rfl le_rfl rfl).bind (b := 0) ?_; rintro _ rfl
    let s5 := execInstrBr s4 (.ADDI .x3 .x0 (BitVec.ofNat 12 (2*k+1)))
    have p5 : At (p+5) s5 := pc_next p4 (by omega)
    have st4 : ScanP K gs f l s4 := (st2.pc (s2.pc + 4)).pc (s3.pc + 4)
    have st5 : ScanP K gs f l s5 := st4.move rfl (fun r _ _ r3 _ _ => by
      simp only [s5, execInstrBr, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm r3)])
    refine (ord p4 op4 (by simp) rfl rfl le_rfl rfl).bind (b := 0) ?_; rintro _ rfl
    let s6 := s5.setPC (s5.pc + signExtend21 12)
    have dj : tgt (p+5) (signExtend21 12).toNat = some (p+8) := by
      unfold tgt; rw [show (signExtend21 12).toNat = 12 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p8 : At (p+8) s6 := pc_branch p5 (signExtend21 12) rfl dj
    refine (ord p5 op5 (by simp) (t := s6) rfl rfl le_rfl rfl).bind (b := 0) ?_; rintro _ rfl
    have st6 : ScanP K gs f l s6 := st5.pc (s5.pc + signExtend21 12)
    apply (straight p8 cov8 (emitUpperTail_ok size st6.endPtr)).imp
    rintro _ ⟨pv, rfl⟩
    exact ⟨by unfold At at pv ⊢; simpa [emitUpperTail] using pv, emitUpperTail_state st6 lim size⟩
  · have pa_pos : 0 < a := pa.mpr m0
    have pb_pos : 0 < b := pb.mpr m1
    have hp : pick gs k (j+1) = [] := by unfold pick; rw [m0, m1]; rfl
    rw [hp]; simp only [List.length_nil, uppers, List.filter_nil, Nat.mul_zero, Nat.add_zero]
    apply SegLe.ofSeg le_rfl
    rw [show (4:Nat) = 2 + (1 + 1) from rfl]
    refine pre2.bind (b := 0) ?_; rintro _ rfl
    let s3 := s2.setPC (s2.pc + 4)
    have br1 : execInstrBr s2 (.BEQ .x1 .x0 16) = s3 := by
      simp only [execInstrBr]
      rw [show s2.getReg .x1 = w a from rfl, show s2.getReg .x0 = 0#64 from rfl, w_beq_zero ha]
      simp [show ¬ (a = 0) by omega, s3]
    have p3 : At (p+3) s3 := pc_next p2 (by omega)
    refine (ord p2 op2 (by simp) (congrArg some br1) rfl le_rfl rfl).bind (b := 0) ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + signExtend13 32)
    have br2 : execInstrBr s3 (.BNE .x2 .x0 32) = s4 := by
      simp only [execInstrBr]
      rw [show s3.getReg .x2 = w b from rfl, show s3.getReg .x0 = 0#64 from rfl, w_bne_zero hb]
      simp [show b ≠ 0 by omega, s4]
    have d2 : tgt (p+3) (signExtend13 32).toNat = some (p+11) := by
      unfold tgt; rw [show (signExtend13 32).toNat = 32 by decide, ite_eq_left (by omega)]; congr 1; omega
    exact ord p3 op3 (by simp) (congrArg some br2) rfl le_rfl
      ⟨pc_branch p3 (signExtend13 32) rfl d2, (st2.pc (s2.pc + 4)).pc (s3.pc + signExtend13 32)⟩

theorem pair_run {s : MachineState} {gs : List Nat} {p K k f l e : Nat}
    (pc : At p s) (cov : covers p (pairB k) = true) (st : ScanP K gs f l s)
    (lim : K ≤ 16777216) (size : f ≤ 1000) (he : e ≤ 8) (lv : lvl (e+1) k) :
    SegLe s (3 + ext e + (3*(pick gs k e).length + 2*uppers (pick gs k e))) 0
      (fun v => At (p+(pairB k).length) v ∧
        ScanP K gs (f+(pick gs k e).length) (l+uppers (pick gs k e)) v) := by
  rcases pair_kind he lv with ⟨e2, e4, hk, hwide⟩ | ⟨ok, n1, n2, n3⟩
  · have hx : ext e = 1 := by unfold ext; rw [if_pos ⟨e2, e4⟩]
    obtain ⟨j, rfl⟩ : ∃ j, e = j+1 := ⟨e-1, by omega⟩
    rw [Nat.add_sub_cancel] at hwide
    rw [hwide] at cov
    rw [hwide, hx]
    exact widePair_run pc cov st lim size hk (by omega) (by omega) lv
  · have hx : ext e = 0 := by unfold ext; rw [if_neg (by omega)]
    obtain ⟨covH, op, covT, bound⟩ := stored_pair_parts n1 n2 n3 cov
    obtain ⟨l0, l1⟩ := pair_lvl he lv
    obtain ⟨r1, r2, mem, keep⟩ := head_state st.flags (by omega) ok l0 l1
    have hlen : (pairB k).length = 6 + (if k < 128 then 1 else 0) := by
      unfold pairB; rw [if_neg n1, if_neg n2, if_neg n3]
      simp only [List.length_append, List.length_cons, List.length_nil, tail_len, pairHead]; omega
    rw [hx, Nat.add_zero, hlen]
    apply SegLe.ofSeg (d := 3 + (3*(pick gs k e).length + uppers (pick gs k e))) (by omega)
    rw [show 3 + (3*(pick gs k e).length + uppers (pick gs k e)) =
      2 + (1 + (3*(pick gs k e).length + uppers (pick gs k e))) by omega]
    refine (straight pc covH (head_ok s (lvl_lt l1))).bind (b := 0) ?_
    rintro _ ⟨pt, rfl⟩
    have stT : ScanP K gs f l (seq s (pairHead k)) :=
      st.move mem (fun r h1 h2 _ _ _ => keep r h1 h2)
    apply (branch_run (q := p+2) pt op covT (by omega) r1 r2 stT lim size).imp
    rintro v ⟨pv, sv⟩
    exact ⟨by unfold At at pv ⊢; omega, sv⟩

/-! ### 16-bit LHU paired-flag `gateB` -/

theorem gate_parts {p k : Nat} (hk : 128 ≤ k) (cov : covers p (gateB k) = true) :
    atWord p = some (.LHU .x4 .x0 (BitVec.ofNat 12 (1024+2*k))) ∧
    atWord (p+1) = some (.BEQ .x4 .x6 64) ∧
    atWord (p+2) = some (.BEQ .x4 .x7 100) ∧
    atWord (p+3) = some (.BEQ .x4 .x0 132) ∧
    covers (p+4) (pairB (2*k)) = true ∧
    covers (p+10) (pairB (2*k+1)) = true ∧
    atWord (p+16) = some (.JAL .x0 80) ∧
    covers (p+17) (pairB (2*k)) = true ∧
    covers (p+23) (emitConst (2*k+1)) = true ∧
    atWord (p+26) = some (.JAL .x0 40) ∧
    covers (p+27) (emitConst (2*k)) = true ∧
    covers (p+30) (pairB (2*k+1)) = true ∧
    p+30 < 30272 := by
  have ll : (pairB (2*k)).length = 6 := leaf_length (by omega)
  have lr : (pairB (2*k+1)).length = 6 := leaf_length (by omega)
  have le1 : (emitConst (2*k+1)).length = 3 := rfl
  have le0 : (emitConst (2*k)).length = 3 := rfl
  unfold gateB at cov
  simp only [List.cons_append, List.nil_append, List.append_assoc] at cov
  obtain ⟨o0, c1⟩ := covers_at cov
  obtain ⟨o1, c2⟩ := covers_at c1
  obtain ⟨o2, c3⟩ := covers_at c2
  obtain ⟨o3, c4⟩ := covers_at c3
  rw [covers_append] at c4; obtain ⟨cb1, c5⟩ := c4; rw [ll] at c5
  rw [covers_append] at c5; obtain ⟨cb2, c6⟩ := c5; rw [lr] at c6
  obtain ⟨oj1, c7⟩ := covers_at c6
  rw [covers_append] at c7; obtain ⟨cl1, c8⟩ := c7; rw [ll] at c8
  rw [covers_append] at c8; obtain ⟨ce1, c9⟩ := c8; rw [le1] at c9
  obtain ⟨oj2, c10⟩ := covers_at c9
  rw [covers_append] at c10; obtain ⟨ce0, cr1⟩ := c10; rw [le0] at cr1
  have cr1' : covers (p+30) (pairB (2*k+1)) = true := by simpa [Nat.add_assoc] using cr1
  have bnd : p+30 < 30272 := by
    have hph : ∃ i rest, pairB (2*k+1) = i :: rest := by
      unfold pairB; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact ⟨_, _, rfl⟩
    obtain ⟨i0, rest0, hpr⟩ := hph
    have o30 := (covers_at (hpr ▸ cr1')).1
    by_contra h; simp [atWord, h] at o30
  refine ⟨o0, o1, o2, o3, cb1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, bnd⟩
  · simpa [Nat.add_assoc] using cb2
  · simpa [Nat.add_assoc] using oj1
  · simpa [Nat.add_assoc] using cl1
  · simpa [Nat.add_assoc] using ce1
  · simpa [Nat.add_assoc] using oj2
  · simpa [Nat.add_assoc] using ce0
  · simpa [Nat.add_assoc] using cr1

theorem emit_one (g : List Nat) (k : Nat) :
    emitP g k 1 = pick g (2*k) 0 ++ (pick g k 1 ++ pick g (2*k+1) 0) := rfl

theorem lowSum_gate {s : MachineState} {gs : List Nat} {k : Nat}
    (m : WMarks s gs) (l0 : lvl 1 (2*k)) (l1 : lvl 1 (2*k+1)) :
    lowSum s k 1 = bit (capIsMarked gs (2*k) 1) + 256 * bit (capIsMarked gs (2*k+1) 1) := by
  have f0 := m 1 (2*k) (by decide) (Or.inl le_rfl) l0
  have f1 := m 1 (2*k+1) (by decide) (Or.inl le_rfl) l1
  simp only [lowSum, f0, f1, lit_toNat, bit]
  omega

theorem gate_run {s : MachineState} {gs : List Nat} {p K k f l : Nat}
    (pc : At p s) (cov : covers p (gateB k) = true) (st : ScanP K gs f l s)
    (lim : K ≤ 16777216) (size : f+3 ≤ 1000) (lv : lvl 2 k) :
    SegLe s (5 + 5*mk gs k 0 + ((emitP gs k 1).length + 4*uppers (emitP gs k 1))) 0
      (fun v => At (p+36) v ∧
        ScanP K gs (f+(emitP gs k 1).length) (l+uppers (emitP gs k 1)) v) := by
  have hk : 128 ≤ k ∧ k < 256 := by unfold lvl at lv; norm_num at lv; exact lv
  obtain ⟨o0, o1, o2, o3, cb1, cb2, oj1, cl1, ce1, oj2, ce0, cr1, bnd⟩ := gate_parts hk.1 cov
  obtain ⟨l0, l1⟩ := pair_lvl (e := 1) (by decide) lv
  obtain ⟨e0, step_lhu⟩ := ld_step s .x4 (j := 1) le_rfl (by decide) lv
  have op0' : atWord p = some (ldI 1 .x4 (BitVec.ofNat 12 (1024+span 1*k))) := o0
  let s1 := (s.setReg .x4 (w (lowSum s k 1))).setPC (s.pc+4)
  have p1 : At (p+1) s1 := pc_next pc (by omega)
  have st1 : ScanP K gs f l s1 := st.move rfl (fun r _ _ _ r4 _ => by
    simp only [s1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm r4)])
  have hsum := lowSum_gate st.flags l0 l1
  have pre0 : SegLe s 1 0 (· = s1) :=
    SegLe.ofSeg le_rfl (ord pc op0' (ld_cost ..).2 (step_lhu.trans (congrArg some e0)) (ld_cost ..).1 le_rfl rfl)
  have hup_k : uppers (pick gs k 1) = 0 := by rw [(pick_len gs k 1).2, if_neg (by omega)]
  have hup_l : uppers (pick gs (2*k) 0) = 0 := by rw [(pick_len gs (2*k) 0).2, if_neg (by omega)]
  have hup_r : uppers (pick gs (2*k+1) 0) = 0 := by rw [(pick_len gs (2*k+1) 0).2, if_neg (by omega)]
  have ll : (pairB (2*k)).length = 6 := leaf_length (by omega)
  have lr : (pairB (2*k+1)).length = 6 := leaf_length (by omega)
  rw [emit_one, mk]
  simp only [List.length_append, uppers_app, hup_k, hup_l, hup_r, Nat.add_zero, Nat.mul_zero]
  cases m0 : capIsMarked gs (2*k) 1 <;> cases m1 : capIsMarked gs (2*k+1) 1
  · have ul := unmarked_pick gs (2*k) m0
    have ur := unmarked_pick gs (2*k+1) m1
    have uk : pick gs k 1 = [] := by unfold pick; rw [m0, m1]; rfl
    rw [ul, ur, uk]; simp only [bit, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.add_zero]
    have hx4 : s1.getReg .x4 = 0#64 := by show w (lowSum s k 1) = 0#64; rw [hsum, m0, m1]; rfl
    apply SegLe.mono (c := 1 + (1 + (1 + 1))) (by omega)
    refine pre0.bind0 ?_; rintro _ rfl
    let s2 := s1.setPC (s1.pc + 4)
    have br1 : execInstrBr s1 (.BEQ .x4 .x6 64) = s2 := by
      have h6 : s1.getReg .x6 = 1#64 := st1.one6
      have h4 : s1.getReg .x4 = 0#64 := hx4
      simp only [execInstrBr, h4, h6]; rfl
    have p2 : At (p+2) s2 := pc_next p1 (by omega)
    refine (SegLe.ofSeg le_rfl (ord p1 o1 (by simp) (congrArg some br1) rfl le_rfl rfl)).bind0 ?_; rintro _ rfl
    let s3 := s2.setPC (s2.pc + 4)
    have br2 : execInstrBr s2 (.BEQ .x4 .x7 100) = s3 := by
      have h7 : s2.getReg .x7 = 256#64 := (st1.pc _).hi7
      have h4 : s2.getReg .x4 = 0#64 := hx4
      simp only [execInstrBr, h4, h7]; rfl
    have p3 : At (p+3) s3 := pc_next p2 (by omega)
    refine (SegLe.ofSeg le_rfl (ord p2 o2 (by simp) (congrArg some br2) rfl le_rfl rfl)).bind0 ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + signExtend13 132)
    have br3 : execInstrBr s3 (.BEQ .x4 .x0 132) = s4 := by
      have h0 : s3.getReg .x0 = 0#64 := rfl
      have h4 : s3.getReg .x4 = 0#64 := hx4
      simp only [execInstrBr, h4, h0]; rfl
    have d3 : tgt (p+3) (signExtend13 132).toNat = some (p+36) := by
      unfold tgt; rw [show (signExtend13 132).toNat = 132 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p36 : At (p+36) s4 := pc_branch p3 (signExtend13 132) rfl d3
    exact SegLe.ofSeg le_rfl (ord p3 o3 (by simp) (congrArg some br3) rfl le_rfl
      ⟨p36, (((st1.pc (s1.pc + 4)).pc (s2.pc + 4)).pc (s3.pc + signExtend13 132))⟩)
  · have ul := unmarked_pick gs (2*k) m0
    have uk : pick gs k 1 = [2*k] := by unfold pick; rw [m0, m1]; simp
    rw [ul, uk]; simp only [bit, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_singleton, Nat.zero_add]
    have hx4 : s1.getReg .x4 = 256#64 := by show w (lowSum s k 1) = 256#64; rw [hsum, m0, m1]; rfl
    have le_r := (pick_len gs (2*k+1) 0).1
    apply SegLe.mono (c := 1 + (1 + (1 + (3 + (3 + 3*(pick gs (2*k+1) 0).length))))) (by omega)
    refine pre0.bind0 ?_; rintro _ rfl
    let s2 := s1.setPC (s1.pc + 4)
    have br1 : execInstrBr s1 (.BEQ .x4 .x6 64) = s2 := by
      have h6 : s1.getReg .x6 = 1#64 := st1.one6
      have h4 : s1.getReg .x4 = 256#64 := hx4
      simp only [execInstrBr, h4, h6]; rfl
    have p2 : At (p+2) s2 := pc_next p1 (by omega)
    refine (SegLe.ofSeg le_rfl (ord p1 o1 (by simp) (congrArg some br1) rfl le_rfl rfl)).bind0 ?_; rintro _ rfl
    let s3 := s2.setPC (s2.pc + signExtend13 100)
    have br2 : execInstrBr s2 (.BEQ .x4 .x7 100) = s3 := by
      have h7 : s2.getReg .x7 = 256#64 := (st1.pc _).hi7
      have h4 : s2.getReg .x4 = 256#64 := hx4
      simp only [execInstrBr, h4, h7]; rfl
    have d2 : tgt (p+2) (signExtend13 100).toNat = some (p+27) := by
      unfold tgt; rw [show (signExtend13 100).toNat = 100 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p27 : At (p+27) s3 := pc_branch p2 (signExtend13 100) rfl d2
    refine (SegLe.ofSeg le_rfl (ord p2 o2 (by simp) (congrArg some br2) rfl le_rfl rfl)).bind0 ?_; rintro _ rfl
    have st3 : ScanP K gs f l s3 := ((st1.pc (s1.pc + 4)).pc (s2.pc + signExtend13 100))
    refine (SegLe.ofSeg le_rfl (straight p27 ce0 (emitConst_ok (2*k) (by omega) st3.endPtr))).bind0 ?_
    rintro _ ⟨p30, rfl⟩
    have p30' : At (p+30) (seq s3 (emitConst (2*k))) := by unfold At at p30 ⊢; simpa [emitConst] using p30
    have st30 := emitConst_state (c := 2*k) st3 lim (by omega)
    have pr := pair_run (e := 0) p30' cr1 st30 lim (by omega) (by decide) l1
    rw [show ext 0 = 0 from rfl, hup_r, lr] at pr
    simp only [Nat.add_zero, Nat.mul_zero] at pr
    apply pr.imp
    rintro v ⟨pv, sv⟩
    exact ⟨by unfold At at pv ⊢; omega, by simpa only [Nat.add_assoc] using sv⟩
  · have ur := unmarked_pick gs (2*k+1) m1
    have uk : pick gs k 1 = [2*k+1] := by unfold pick; rw [m0, m1]; simp
    rw [ur, uk]; simp only [bit, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_singleton, Nat.add_zero]
    have hx4 : s1.getReg .x4 = 1#64 := by show w (lowSum s k 1) = 1#64; rw [hsum, m0, m1]; rfl
    have le_l := (pick_len gs (2*k) 0).1
    apply SegLe.mono (c := 1 + (1 + ((3 + 3*(pick gs (2*k) 0).length) + (3 + 1)))) (by omega)
    refine pre0.bind0 ?_; rintro _ rfl
    let s2 := s1.setPC (s1.pc + signExtend13 64)
    have br1 : execInstrBr s1 (.BEQ .x4 .x6 64) = s2 := by
      have h6 : s1.getReg .x6 = 1#64 := st1.one6
      have h4 : s1.getReg .x4 = 1#64 := hx4
      simp only [execInstrBr, h4, h6]; rfl
    have d1 : tgt (p+1) (signExtend13 64).toNat = some (p+17) := by
      unfold tgt; rw [show (signExtend13 64).toNat = 64 by decide, ite_eq_left (by omega)]; congr 1; omega
    have p17 : At (p+17) s2 := pc_branch p1 (signExtend13 64) rfl d1
    refine (SegLe.ofSeg le_rfl (ord p1 o1 (by simp) (congrArg some br1) rfl le_rfl rfl)).bind0 ?_; rintro _ rfl
    have st2 : ScanP K gs f l s2 := (st1.pc (s1.pc + signExtend13 64))
    have pr := pair_run (e := 0) p17 cl1 st2 lim (by omega) (by decide) l0
    rw [show ext 0 = 0 from rfl, hup_l, ll] at pr
    simp only [Nat.add_zero, Nat.mul_zero] at pr
    refine pr.bind0 ?_
    rintro u ⟨pu, su⟩
    have p23 : At (p+23) u := by unfold At at pu ⊢; omega
    refine (SegLe.ofSeg le_rfl (straight p23 ce1 (emitConst_ok (2*k+1) (by omega) su.endPtr))).bind0 ?_
    rintro _ ⟨p26, rfl⟩
    have p26' : At (p+26) (seq u (emitConst (2*k+1))) := by unfold At at p26 ⊢; simpa [emitConst] using p26
    have st26 := emitConst_state (c := 2*k+1) su lim (by omega)
    let z := (seq u (emitConst (2*k+1))).setPC ((seq u (emitConst (2*k+1))).pc + signExtend21 40)
    have dj : tgt (p+26) (signExtend21 40).toNat = some (p+36) := by
      unfold tgt; rw [show (signExtend21 40).toNat = 40 by decide, ite_eq_left (by omega)]; congr 1; omega
    exact SegLe.ofSeg le_rfl (ord p26' oj2 (by simp) (t := z) rfl rfl le_rfl
      ⟨pc_branch p26' (signExtend21 40) rfl dj, by simpa only [Nat.add_assoc] using st26.pc _⟩)
  · have uk : pick gs k 1 = [] := by unfold pick; rw [m0, m1]; rfl
    rw [uk]; simp only [bit, ↓reduceIte, List.length_nil, Nat.zero_add]
    have hx4 : s1.getReg .x4 = 257#64 := by show w (lowSum s k 1) = 257#64; rw [hsum, m0, m1]; rfl
    have le_l := (pick_len gs (2*k) 0).1
    have le_r := (pick_len gs (2*k+1) 0).1
    apply SegLe.mono (c := 1 + (1 + (1 + (1 + ((3 + 3*(pick gs (2*k) 0).length) +
        ((3 + 3*(pick gs (2*k+1) 0).length) + 1)))))) (by omega)
    refine pre0.bind0 ?_; rintro _ rfl
    let s2 := s1.setPC (s1.pc + 4)
    have br1 : execInstrBr s1 (.BEQ .x4 .x6 64) = s2 := by
      have h6 : s1.getReg .x6 = 1#64 := st1.one6
      have h4 : s1.getReg .x4 = 257#64 := hx4
      simp only [execInstrBr, h4, h6]; rfl
    have p2 : At (p+2) s2 := pc_next p1 (by omega)
    refine (SegLe.ofSeg le_rfl (ord p1 o1 (by simp) (congrArg some br1) rfl le_rfl rfl)).bind0 ?_; rintro _ rfl
    let s3 := s2.setPC (s2.pc + 4)
    have br2 : execInstrBr s2 (.BEQ .x4 .x7 100) = s3 := by
      have h7 : s2.getReg .x7 = 256#64 := (st1.pc _).hi7
      have h4 : s2.getReg .x4 = 257#64 := hx4
      simp only [execInstrBr, h4, h7]; rfl
    have p3 : At (p+3) s3 := pc_next p2 (by omega)
    refine (SegLe.ofSeg le_rfl (ord p2 o2 (by simp) (congrArg some br2) rfl le_rfl rfl)).bind0 ?_; rintro _ rfl
    let s4 := s3.setPC (s3.pc + 4)
    have br3 : execInstrBr s3 (.BEQ .x4 .x0 132) = s4 := by
      have h0 : s3.getReg .x0 = 0#64 := rfl
      have h4 : s3.getReg .x4 = 257#64 := hx4
      simp only [execInstrBr, h4, h0]; rfl
    have p4 : At (p+4) s4 := pc_next p3 (by omega)
    refine (SegLe.ofSeg le_rfl (ord p3 o3 (by simp) (congrArg some br3) rfl le_rfl rfl)).bind0 ?_; rintro _ rfl
    have st4 : ScanP K gs f l s4 := (((st1.pc (s1.pc + 4)).pc (s2.pc + 4)).pc (s3.pc + 4))
    have prL := pair_run (e := 0) p4 cb1 st4 lim (by omega) (by decide) l0
    rw [show ext 0 = 0 from rfl, hup_l, ll] at prL
    simp only [Nat.add_zero, Nat.mul_zero] at prL
    refine prL.bind0 ?_
    rintro u ⟨pu, su⟩
    have p10 : At (p+10) u := by unfold At at pu ⊢; omega
    have prR := pair_run (e := 0) p10 cb2 su lim (by omega) (by decide) l1
    rw [show ext 0 = 0 from rfl, hup_r, lr] at prR
    simp only [Nat.add_zero, Nat.mul_zero] at prR
    refine prR.bind0 ?_
    rintro v ⟨pv, sv⟩
    have p16 : At (p+16) v := by unfold At at pv ⊢; omega
    let z := v.setPC (v.pc + signExtend21 80)
    have dj : tgt (p+16) (signExtend21 80).toNat = some (p+36) := by
      unfold tgt; rw [show (signExtend21 80).toNat = 80 by decide, ite_eq_left (by omega)]; congr 1; omega
    exact SegLe.ofSeg le_rfl (ord p16 oj1 (by simp) (t := z) rfl rfl le_rfl
      ⟨pc_branch p16 (signExtend21 80) rfl dj, by simpa only [Nat.add_assoc] using sv.pc _⟩)

/-! ### The whole scan -/

theorem scanP_run (d : Nat) {s : MachineState} {gs : List Nat} {p K k f l : Nat}
    (pc : At p s) (cov : covers p (scanP k d) = true) (st : ScanP K gs f l s)
    (lim : K ≤ 16777216) (space : 7*f+(scanP k d).length ≤ 7000) (hd : d ≤ 7)
    (lv : lvl (d+2) k) :
    SegLe s (fixedG d + 5*mk gs k d +
        ((emitP gs k (d+1)).length + 4*uppers (emitP gs k (d+1)))) 0
      (fun v => At (p+(scanP k d).length) v ∧
        ScanP K gs (f+(emitP gs k (d+1)).length) (l+uppers (emitP gs k (d+1))) v ∧
        7*(emitP gs k (d+1)).length ≤ (scanP k d).length) := by
  induction d generalizing s f l p k with
  | zero =>
    have hk : 128 ≤ k := by unfold lvl at lv; omega
    rw [scanP] at cov space ⊢
    rw [gate_length hk] at space ⊢
    apply (gate_run pc cov st lim (by omega) lv).imp
    rintro v ⟨a,m⟩
    refine ⟨a,m,?_⟩
    have a := (pick_len gs (2*k) 0).1
    have b := (pick_len gs k 1).1
    have c := (pick_len gs (2*k+1) 0).1
    rw [emit_one]
    simp only [List.length_append]
    omega
  | succ d ih =>
    have hk128 : k < 128 := by
      unfold lvl at lv
      rw [show 9 - (d + 1 + 2) = 6 - d by omega] at lv
      have hpow : 2^(6 - d) ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hpow
      omega
    have eq_up : uppers (pick gs k (d+2)) = (pick gs k (d+2)).length := by
      rw [(pick_len gs k (d+2)).2, if_pos hk128]
    have len := pair_min_upper hk128
    have sel := (pick_len gs k (d+2)).1
    have lv' : lvl (d+2+1) k := lv
    rw [scanP,covers_append] at cov
    simp only [covers_append] at cov
    rw [scanP,List.length_append,List.length_append] at space ⊢
    obtain ⟨lb,rb⟩ := pair_lvl (by omega) lv'
    rw [show emitP gs k (d+1+1) = emitP gs (2*k) (d+1) ++ (pick gs k (d+2) ++ emitP gs (2*k+1) (d+1))
      by rw [emitP],mk,fixedG]
    simp only [List.length_append,uppers_app]
    rw [show fixedG d + (3 + ext (d+2) + fixedG d) + 5*(mk gs (2*k) d + mk gs (2*k+1) d) +
        (((emitP gs (2*k) (d+1)).length+((pick gs k (d+2)).length+(emitP gs (2*k+1) (d+1)).length)) +
          4*(uppers (emitP gs (2*k) (d+1))+(uppers (pick gs k (d+2))+uppers (emitP gs (2*k+1) (d+1))))) =
      (fixedG d + 5*mk gs (2*k) d +
          ((emitP gs (2*k) (d+1)).length + 4*uppers (emitP gs (2*k) (d+1)))) +
        ((3 + ext (d+2) + (3*(pick gs k (d+2)).length + 2*uppers (pick gs k (d+2)))) +
          (fixedG d + 5*mk gs (2*k+1) d +
            ((emitP gs (2*k+1) (d+1)).length + 4*uppers (emitP gs (2*k+1) (d+1))))) by omega]
    have left := ih pc cov.1 st (by omega) (by omega) lb
    refine left.bind0 ?_
    rintro v ⟨pv,mv,c⟩
    have mid := pair_run pv cov.2.1 mv lim (by omega) (by omega) lv'
    refine mid.bind0 ?_
    rintro t ⟨pt,mt⟩
    have right := ih pt cov.2.2 mt (by omega) (by omega) rb
    apply right.imp
    rintro u ⟨pu,mu,c'⟩
    refine ⟨by unfold At at *; omega,?_,by omega⟩
    simp only [Nat.add_assoc] at mu ⊢
    exact mu

/-! ### Entry and exit -/

theorem start_ok (s : MachineState) : linearOK s startScanP := by
  simp only [startScanP,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcPut]; simp

theorem start_state {s : MachineState} {k : Nat} {gs : List Nat}
    (base : Base k s) (h : WMarks s gs) :
    ScanP k gs 0 0 (seq s startScanP) ∧ (seq s startScanP).mem = s.mem :=
  ⟨⟨⟨base.trap,base.out,base.size,base.start,base.loaded⟩,h,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem jumpTo {s : MachineState} {p q : Nat} {off : BitVec 21}
    (pc : At p s) (op : atWord p = some (.JAL .x0 off))
    (dest : tgt p (signExtend21 off).toNat = some q) :
    Seg s 1 0 (fun v => At q v ∧ v = s.setPC (s.pc + signExtend21 off)) := by
  apply ord pc op (by simp) (t := execInstrBr s (.JAL .x0 off)) rfl rfl (by exact Nat.le_refl 1)
  exact ⟨pc_branch pc (signExtend21 off) rfl dest,rfl⟩

theorem scan_initT {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 144 s) (base : Base k s) (h : WMarks s gs) :
    Seg s 5 0 (fun v => At 149 v ∧ ScanP k gs 0 0 v ∧ v.mem = s.mem) := by
  apply (straight pc startP_code (start_ok s)).imp
  rintro _ ⟨a,rfl⟩
  exact ⟨a,start_state base h⟩

theorem jumpT {s : MachineState} {k f l : Nat} {gs : List Nat}
    (pc : At 149 s) (h : ScanP k gs f l s) :
    Seg s 1 0 (fun v => At 4937 v ∧ ScanP k gs f l v ∧ v.mem = s.mem) := by
  apply (jumpTo (q := 4937) (off := 19152) pc (by decide +kernel) (by decide +kernel)).imp
  rintro _ ⟨p,rfl⟩
  exact ⟨p,h.pc _,by simp [MachineState.setPC]⟩

theorem finish_value {F : Nat} (hF : F < 2^40) :
    (w (8192+2*F) - w 8192) >>> (1 : Nat) = w F := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_ushiftRight,BitVec.toNat_sub,BitVec.toNat_ofNat,two_pow_64,
    Nat.shiftRight_eq_div_pow]
  omega

theorem finish_ok (s : MachineState) : linearOK s finishP := by
  simp only [finishP,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
    instructionCycles,↓reduceIte,pcPut]; simp

theorem finish_state {s : MachineState} {k : Nat} {gs ns : List Nat}
    (h : ScanP k gs ns.length (uppers ns) s) (hf : ns.length ≤ 1000) (x : Word) :
    Scan k gs ns.length (leaves16 ns) ((seq s finishP).setPC x) ∧
      ((seq s finishP).setPC x).mem = s.mem := by
  have cnt : (s.getReg .x21 - s.getReg .x20) >>> (1 : Nat) = w ns.length := by
    rw [h.endPtr,h.begin]; exact finish_value (by omega)
  have low : ((s.getReg .x21 - s.getReg .x20) >>> (1 : Nat)) - s.getReg .x27 = w (leaves16 ns) := by
    have sub := (node_sums ns).2.2
    rw [cnt,h.upper,uppers_eq]
    unfold w
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    congr 1; omega
  exact ⟨⟨⟨h.trap,h.out,h.size,h.start,h.loaded⟩,h.flags,h.begin,h.endPtr,cnt,low⟩,rfl⟩

theorem finishT {s : MachineState} {k : Nat} {gs ns : List Nat}
    (pc : At 10882 s) (h : ScanP k gs ns.length (uppers ns) s) (hf : ns.length ≤ 1000) :
    Seg s 4 0 (fun v => At 2978 v ∧ Scan k gs ns.length (leaves16 ns) v ∧ v.mem = s.mem) := by
  refine (straight pc finishP_code (finish_ok s)).bind (a := 1) (b := 0) ?_
  rintro _ ⟨a,rfl⟩
  apply (jumpTo (q := 2978) (off := 2065524) a (by decide +kernel) (by decide +kernel)).imp
  rintro _ ⟨p,rfl⟩
  exact ⟨p,finish_state h hf _⟩

theorem scannedT {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 144 s) (base : Base k s) (marks : WMarks s gs) (lim : k ≤ 16777216) :
    SegLe s (1143 + 5*mk gs 1 7 + (((picked gs 2 8).length + (picked gs 3 8).length) +
        4*(((picked gs 2 8).length + (picked gs 3 8).length) -
          (leaves16 (picked gs 2 8) + leaves16 (picked gs 3 8))))) 0
      (fun v => At 2978 v ∧ Scan k gs ((picked gs 2 8).length + (picked gs 3 8).length)
        (leaves16 (picked gs 2 8) + leaves16 (picked gs 3 8)) v) := by
  have c := caps gs
  dsimp only at c
  have c1 := c.count
  have e := emit_root gs
  have el : (emitP gs 1 8).length = (picked gs 2 8).length + (picked gs 3 8).length := by
    rw [e,List.length_append]
  have ev : leaves16 (emitP gs 1 8) = leaves16 (picked gs 2 8) + leaves16 (picked gs 3 8) := by
    simp [e,leaves16]
  rw [← el,← ev,← uppers_eq]
  rw [show 1143 + 5*mk gs 1 7 + ((emitP gs 1 8).length + 4*uppers (emitP gs 1 8)) =
    5 + (1 + ((fixedG 7 + 5*mk gs 1 7 + ((emitP gs 1 8).length + 4*uppers (emitP gs 1 8))) + 4)) by
      rw [show fixedG 7 = 1133 by rfl]; omega]
  refine (SegLe.ofSeg le_rfl (scan_initT pc base marks)).bind0 ?_
  rintro s1 ⟨p1,h1,_⟩
  refine (SegLe.ofSeg le_rfl (jumpT p1 h1)).bind0 ?_
  rintro s2 ⟨p2,h2,_⟩
  have u := scanP_run 7 p2 scanP_code h2 lim (by rw [scanP_len]; decide) (by decide)
    (by unfold lvl; decide)
  rw [scanP_len] at u
  refine u.bind0 ?_
  rintro s3 ⟨p3,h3,_⟩
  simp only [zero_add] at h3
  apply (SegLe.ofSeg le_rfl (finishT (show At 10882 s3 from p3) h3 (by omega))).imp
  rintro v ⟨pv,hv,_⟩
  exact ⟨pv,hv⟩

theorem scan_caps (gs : List Nat) :
    Caps ((picked gs 2 8).length + (picked gs 3 8).length)
      (leaves16 (picked gs 2 8) + leaves16 (picked gs 3 8)) := caps gs

end C19B.Op
