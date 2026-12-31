import CommitGolfCandidate.C19B.OpenScan

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Frontier scan per sibling pair (opening words 4937..8609).

For the pair `k` (nodes `2k` and `2k+1`) both flag bytes are loaded and compared. When they
differ, exactly one node of the pair is unmarked below a marked parent, and its id is
`2k + flag(2k)`. It is appended to the queue, and the upper-node counter is incremented for
ids below 256. Pairs are laid out in order (subtree of `2k`, pair `k`, subtree of `2k+1`), which
is the canonical frontier order. The cost is 3 cycles per pair, 3 per frontier node and one
more per counted node. After the scan, subtract this count from the queue length to recover
the number of height-15/16 nodes. Jump to word 2978 for the length calculation.

The pairs of height-1 nodes are gated: their two flags stay in `x4` and `x5`, and the leaf pair
below a node is only run when that node is marked, because an unmarked node has two unmarked
leaves. A gated pair costs 5 cycles and each marked height-1 node 3 more.

The flags of the nodes 32..255 are not stored. A pair of such nodes reads each flag as one
halfword, word or dword over the height-1 flag bytes below the node, followed by `sltu`, which
costs two more cycles for each of these 112 pairs. -/
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18 GradedParent.C4

def startScanP : List Instr := [.LUI .x20 2, .ADDI .x21 .x20 0, .ADDI .x27 .x0 0]

def pairHead (k : Nat) : List Instr :=
  [.LBU .x1 .x0 (BitVec.ofNat 12 (1024+2*k)), .LBU .x2 .x0 (BitVec.ofNat 12 (1024+(2*k+1)))]

def pairTail (r : Reg) (k : Nat) : List Instr :=
  [.ADDI .x3 r (BitVec.ofNat 12 (2*k)), .SH .x21 .x3 0, .ADDI .x21 .x21 2] ++
  (if k < 128 then [Instr.ADDI .x27 .x27 1] else [])

def pairSkip (k : Nat) : BitVec 13 := if k < 128 then 20 else 16

/-- The two flags of a pair of nodes whose flags are not stored, each read wide. -/
def wideHead (j k : Nat) : List Instr :=
  [ldI j .x1 (BitVec.ofNat 12 (1024+span j*(2*k))), ldI j .x2 (BitVec.ofNat 12 (1024+span j*(2*k+1))),
   .SLTU .x1 .x0 .x1, .SLTU .x2 .x0 .x2]

def headP (k : Nat) : List Instr :=
  if 64 ≤ k ∧ k < 128 then wideHead 1 k
  else if 32 ≤ k ∧ k < 64 then wideHead 2 k
  else if 16 ≤ k ∧ k < 32 then wideHead 3 k
  else pairHead k

/-- The extra cycles of a pair whose children are at height `e`. -/
def ext (e : Nat) : Nat := if 2 ≤ e ∧ e ≤ 4 then 2 else 0

def pairB (k : Nat) : List Instr := headP k ++ (.BEQ .x1 .x2 (pairSkip k) :: pairTail .x1 k)

def gateHead (k : Nat) : List Instr :=
  [.LBU .x4 .x0 (BitVec.ofNat 12 (1024+2*k)), .LBU .x5 .x0 (BitVec.ofNat 12 (1024+(2*k+1)))]

/-- The pair `k` of two height-1 nodes together with the two leaf pairs below it. -/
def gateB (k : Nat) : List Instr :=
  gateHead k ++ (.BEQ .x4 .x0 28 :: (pairB (2*k) ++ (.BEQ .x4 .x5 (pairSkip k) ::
    (pairTail .x4 k ++ (.BEQ .x5 .x0 28 :: pairB (2*k+1))))))

def scanP : Nat → Nat → List Instr
  | k, 0 => gateB k
  | k, d+1 => scanP (2*k) d ++ (pairB k ++ scanP (2*k+1) d)

def finishP : List Instr := [.SUB .x26 .x21 .x20, .SRLI .x26 .x26 1, .SUB .x27 .x26 .x27]

theorem startP_code : covers 144 startScanP = true := by decide +kernel
set_option maxHeartbeats 20000000 in
theorem scanP_code : covers 4937 (scanP 1 7) = true := by decide +kernel
theorem finishP_code : covers 8610 finishP = true := by decide +kernel
theorem scanP_len : (scanP 1 7).length = 3673 := by decide +kernel

/-! ### The emitted list -/

/-- The node appended by the pair `k`, whose children are at level `e`. -/
def pick (g : List Nat) (k e : Nat) : List Nat :=
  if capIsMarked g (2*k) e = capIsMarked g (2*k+1) e then []
  else [2*k + (if capIsMarked g (2*k) e then 1 else 0)]

def emitP (g : List Nat) : Nat → Nat → List Nat
  | k, 0 => pick g k 0
  | k, d+1 => emitP g (2*k) d ++ (pick g k (d+1) ++ emitP g (2*k+1) d)

def pairCount : Nat → Nat
  | 0 => 1
  | d+1 => pairCount d + (1 + pairCount d)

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

/-- The number of marked height-1 nodes below the node `k`, which is `d+2` levels above the leaves. -/
def mk (g : List Nat) : Nat → Nat → Nat
  | k, 0 => bit (capIsMarked g (2*k) 1) + bit (capIsMarked g (2*k+1) 1)
  | k, d+1 => mk g (2*k) d + mk g (2*k+1) d

def fixedG : Nat → Nat
  | 0 => 5
  | d+1 => fixedG d + (3 + ext (d+2) + fixedG d)

/-- The number of groups below the node `n` of height `h`. -/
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

/-! ### One pair -/

structure ScanP (k : Nat) (gs : List Nat) (f l : Nat) (s : MachineState) : Prop extends Base k s where
  flags : WMarks s gs
  begin : s.getReg .x20 = 8192
  endPtr : s.getReg .x21 = w (8192+2*f)
  upper : s.getReg .x27 = w l

/-- Registers `x1` to `x5` and the program counter are scratch for the scan. -/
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
    (reg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.upper⟩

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

/-- After the two loads `x1` and `x2` hold the two flags. -/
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

/-- The stored halfword of the tail. -/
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
      rw [h.upper]; exact low1 l⟩
  · exact ⟨⟨h.trap,h.out,h.size,h.start,ld⟩,marks,h.begin,endp,by
      rw [Nat.add_zero]; exact h.upper⟩

theorem skip_target {q k : Nat} (hq : q < 20000) :
    tgt q (signExtend13 (pairSkip k)).toNat = some (q+4+(if k < 128 then 1 else 0)) := by
  unfold pairSkip tgt
  by_cases h : k < 128
  · simp only [h,↓reduceIte]
    rw [show (signExtend13 20).toNat = 20 by decide,ite_eq_left (by omega)]; congr 1; omega
  · simp only [h,↓reduceIte]
    rw [show (signExtend13 16).toNat = 16 by decide,ite_eq_left (by omega)]; congr 1; omega

theorem headP_len (k : Nat) : (headP k).length = 2 + (if 16 ≤ k ∧ k < 128 then 2 else 0) := by
  unfold headP
  by_cases a : 64 ≤ k ∧ k < 128
  · rw [if_pos a,if_pos ⟨by omega,a.2⟩]; rfl
  · rw [if_neg a]
    by_cases b : 32 ≤ k ∧ k < 64
    · rw [if_pos b,if_pos ⟨by omega,by omega⟩]; rfl
    · rw [if_neg b]
      by_cases c : 16 ≤ k ∧ k < 32
      · rw [if_pos c,if_pos ⟨c.1,by omega⟩]; rfl
      · rw [if_neg c,if_neg (by omega)]; rfl

theorem pair_length (k : Nat) :
    (pairB k).length = (headP k).length + 4 + (if k < 128 then 1 else 0) := by
  unfold pairB
  simp only [List.length_append,List.length_cons,List.length_nil,tail_len]; omega

theorem pair_min (k : Nat) : 6 ≤ (pairB k).length ∧ (pairB k).length ≤ 9 := by
  have a := pair_length k
  have b := headP_len k
  constructor
  · omega
  · split at a <;> split at b <;> omega

theorem leaf_length {j : Nat} (hj : 128 ≤ j) : (pairB j).length = 6 := by
  rw [pair_length,headP_len,if_neg (by omega),if_neg (Nat.not_lt.mpr hj)]

/-- The parts of a covered pair. -/
theorem pair_parts {p k : Nat} (cov : covers p (pairB k) = true) :
    covers p (headP k) = true ∧
    atWord (p+(headP k).length) = some (.BEQ .x1 .x2 (pairSkip k)) ∧
    covers (p+(headP k).length+1) (pairTail .x1 k) = true ∧ p+(headP k).length < 10819 := by
  unfold pairB at cov
  rw [covers_append] at cov
  obtain ⟨op,rest⟩ := covers_at cov.2
  have bound : p+(headP k).length < 10819 := by
    by_contra h
    simp [atWord,h] at op
  exact ⟨cov.1,op,rest,bound⟩

/-- The two flags of a pair that are read wide. -/
theorem wide_state {s : MachineState} {gs : List Nat} {j k : Nat}
    (low : ∀ c, lvl 1 c → flag s c = lit (capIsMarked gs c 1)) (h1 : 1 ≤ j) (h3 : j ≤ 3)
    (l0 : lvl (j+1) (2*k)) (l1 : lvl (j+1) (2*k+1)) :
    linearOK s (wideHead j k) ∧ price (wideHead j k) = 2 + 2 ∧
    (wideHead j k).length = 2 + 2 ∧
    (seq s (wideHead j k)).getReg .x1 = w (if capIsMarked gs (2*k) (j+1) then 1 else 0) ∧
    (seq s (wideHead j k)).getReg .x2 = w (if capIsMarked gs (2*k+1) (j+1) then 1 else 0) ∧
    (seq s (wideHead j k)).mem = s.mem ∧
    ∀ r, r ≠ .x1 → r ≠ .x2 → (seq s (wideHead j k)).getReg r = s.getReg r := by
  obtain ⟨ba,pa⟩ := lowSum_spec low j (by omega) l0
  obtain ⟨bb,pb⟩ := lowSum_spec low j (by omega) l1
  have big : 2^(8*2^j) ≤ 18446744073709551616 := by
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals norm_num
  let a := lowSum s (2*k) j
  let b := lowSum s (2*k+1) j
  have ha : a < 18446744073709551616 := by
    have h : 255 * a < 2^(8*2^j) := ba
    omega
  have hb : b < 18446744073709551616 := by
    have h : 255 * b < 2^(8*2^j) := bb
    omega
  obtain ⟨e1,o1⟩ := ld_step s .x1 h1 h3 l0
  let s1 := (s.setReg .x1 (w a)).setPC (s.pc+4)
  obtain ⟨e2,o2⟩ := ld_step s1 .x2 h1 h3 l1
  rw [lowSum_congr (show s1.mem = s.mem from rfl)] at e2
  let s2 := (s1.setReg .x2 (w b)).setPC (s1.pc+4)
  let s3 := (s2.setReg .x1 (w (if 0 < a then 1 else 0))).setPC (s2.pc+4)
  let s4 := (s3.setReg .x2 (w (if 0 < b then 1 else 0))).setPC (s3.pc+4)
  have e3 : execInstrBr s2 (.SLTU .x1 .x0 .x1) = s3 := by
    simp only [execInstrBr,s3]
    rw [show s2.getReg .x0 = 0#64 from rfl,show s2.getReg .x1 = w a from rfl,sltu_w ha]
  have e4 : execInstrBr s3 (.SLTU .x2 .x0 .x2) = s4 := by
    simp only [execInstrBr,s4]
    rw [show s3.getReg .x0 = 0#64 from rfl,show s3.getReg .x2 = w b from rfl,sltu_w hb]
  have run : seq s (wideHead j k) = s4 := by
    simp only [seq,wideHead,List.foldl_cons,List.foldl_nil,e1,e2,e3,e4,a,b,s1,s2,s3]
  have va : (if 0 < a then 1 else 0) = (if capIsMarked gs (2*k) (j+1) then 1 else 0) := by
    cases x : capIsMarked gs (2*k) (j+1)
    · have no : ¬ 0 < a := fun h => by
        have t := pa.mp h
        rw [x] at t
        exact Bool.false_ne_true t
      rw [ite_eq_right no]; rfl
    · rw [ite_eq_left (pa.mpr x)]; rfl
  have vb : (if 0 < b then 1 else 0) = (if capIsMarked gs (2*k+1) (j+1) then 1 else 0) := by
    cases x : capIsMarked gs (2*k+1) (j+1)
    · have no : ¬ 0 < b := fun h => by
        have t := pb.mp h
        rw [x] at t
        exact Bool.false_ne_true t
      rw [ite_eq_right no]; rfl
    · rw [ite_eq_left (pb.mpr x)]; rfl
  rw [run]
  refine ⟨?_,?_,rfl,?_,?_,rfl,?_⟩
  · rw [wideHead,linearOK,e1,linearOK,e2,linearOK,e3,linearOK,e4,linearOK]
    refine ⟨(ld_cost ..).2,o1.trans (congrArg some e1),rfl,Nat.le_of_eq (ld_cost ..).1.symm,
      (ld_cost ..).2,o2.trans (congrArg some e2),rfl,Nat.le_of_eq (ld_cost ..).1.symm,
      by simp,?_,rfl,by decide,by simp,?_,rfl,by decide,trivial⟩
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte]
      exact congrArg some e3
    · simp only [ordinaryStep,memoryArgumentsValid,memAccess,↓reduceIte]
      exact congrArg some e4
  · simp only [wideHead,price,ld_cycles]
    rfl
  · show s4.getReg .x1 = _
    rw [← va]; rfl
  · show s4.getReg .x2 = _
    rw [← vb]; rfl
  · intro r h1 h2
    simp only [s4,s3,s2,s1,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2)]

/-- Which head a pair has, by the height of its children. -/
theorem head_kind {k e : Nat} (he : e ≤ 8) (lv : lvl (e+1) k) :
    (2 ≤ e ∧ e ≤ 4 ∧ headP k = wideHead (e-1) k) ∨ ((e ≤ 1 ∨ 5 ≤ e) ∧ headP k = pairHead k) := by
  unfold lvl at lv
  interval_cases e <;> norm_num at lv
  all_goals first
    | exact Or.inr ⟨by omega,by
        unfold headP; rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]⟩
    | exact Or.inl ⟨by omega,by omega,by unfold headP; rw [if_pos ⟨by omega,by omega⟩]⟩
    | exact Or.inl ⟨by omega,by omega,by
        unfold headP; rw [if_neg (by omega),if_pos ⟨by omega,by omega⟩]⟩
    | exact Or.inl ⟨by omega,by omega,by
        unfold headP; rw [if_neg (by omega),if_neg (by omega),if_pos ⟨by omega,by omega⟩]⟩

/-- After the head of a pair `x1` and `x2` hold the two flags, read stored or wide. -/
theorem headP_state {s : MachineState} {gs : List Nat} {k e : Nat} (m : WMarks s gs)
    (he : e ≤ 8) (lv : lvl (e+1) k) :
    linearOK s (headP k) ∧ price (headP k) = 2 + ext e ∧ (headP k).length = 2 + ext e ∧
    (seq s (headP k)).getReg .x1 = w (if capIsMarked gs (2*k) e then 1 else 0) ∧
    (seq s (headP k)).getReg .x2 = w (if capIsMarked gs (2*k+1) e then 1 else 0) ∧
    (seq s (headP k)).mem = s.mem ∧
    ∀ r, r ≠ .x1 → r ≠ .x2 → (seq s (headP k)).getReg r = s.getReg r := by
  obtain ⟨l0,l1⟩ := pair_lvl he lv
  rcases head_kind he lv with ⟨e2,e4,hk⟩ | ⟨ok,hk⟩
  · have x : ext e = 2 := by unfold ext; rw [if_pos ⟨e2,e4⟩]
    obtain ⟨j,rfl⟩ : ∃ j, e = j+1 := ⟨e-1,by omega⟩
    rw [Nat.add_sub_cancel] at hk
    rw [hk,x]
    exact wide_state (fun c lc => m 1 c (by decide) (Or.inl (Nat.le_refl 1)) lc)
      (by omega) (by omega) l0 l1
  · have x : ext e = 0 := by unfold ext; rw [if_neg (by omega)]
    rw [hk,x]
    obtain ⟨r1,r2,mem,keep⟩ := head_state m (by omega) ok l0 l1
    exact ⟨head_ok s (lvl_lt l1),rfl,rfl,r1,r2,mem,keep⟩

/-- The branch of a pair, as a state equation. -/
theorem pair_branch {t : MachineState} {gs : List Nat} {a b : Reg} {k e : Nat}
    (r1 : t.getReg a = w (if capIsMarked gs (2*k) e then 1 else 0))
    (r2 : t.getReg b = w (if capIsMarked gs (2*k+1) e then 1 else 0)) :
    execInstrBr t (.BEQ a b (pairSkip k)) =
      if capIsMarked gs (2*k) e = capIsMarked gs (2*k+1) e then
        t.setPC (t.pc + signExtend13 (pairSkip k)) else t.setPC (t.pc + 4) := by
  simp only [execInstrBr,r1,r2,bit_eq,decide_eq_true_eq]

/-- The compare and append of a pair whose two flags are in the registers `a` and `b`. -/
theorem branch_run {t : MachineState} {gs : List Nat} {a b : Reg} {q K k f l e : Nat}
    (pt : At q t) (op : atWord q = some (.BEQ a b (pairSkip k)))
    (covT : covers (q+1) (pairTail a k) = true) (bound : q < 20000)
    (r1 : t.getReg a = w (if capIsMarked gs (2*k) e then 1 else 0))
    (r2 : t.getReg b = w (if capIsMarked gs (2*k+1) e then 1 else 0))
    (stT : ScanP K gs f l t) (lim : K ≤ 16777216) (size : f ≤ 1000) :
    Seg t (1 + (3*(pick gs k e).length + uppers (pick gs k e))) 0
      (fun v => At (q+4+(if k < 128 then 1 else 0)) v ∧
        ScanP K gs (f+(pick gs k e).length) (l+uppers (pick gs k e)) v ∧
        v.getReg .x4 = t.getReg .x4 ∧ v.getReg .x5 = t.getReg .x5) := by
  have hn := pair_branch (k := k) r1 r2
  have fst : Seg t 1 0 (fun v => v = execInstrBr t (.BEQ a b (pairSkip k))) :=
    ord (i := .BEQ a b (pairSkip k)) pt op (by simp) rfl rfl (Nat.le_refl 1) rfl
  refine fst.bind (b := 0) ?_
  rintro _ rfl
  obtain ⟨plen,pupper⟩ := pick_len gs k e
  by_cases same : capIsMarked gs (2*k) e = capIsMarked gs (2*k+1) e
  · have none : pick gs k e = [] := by unfold pick; rw [ite_eq_left same]
    rw [none,hn,ite_eq_left same]
    exact .refl ⟨pc_branch pt (signExtend13 (pairSkip k)) rfl (skip_target bound),stT.pc _,
      MachineState.getReg_setPC ..,MachineState.getReg_setPC ..⟩
  · have one : (pick gs k e).length = 1 := by unfold pick; rw [ite_eq_right same]; rfl
    rw [hn,ite_eq_right same]
    have pn : At (q+1) (t.setPC (t.pc + 4)) := pc_next pt (by omega)
    have stN := stT.pc (t.pc + 4)
    have run := straight pn covT (tail_ok size stN.endPtr)
    rw [tail_price,tail_len] at run
    rw [pupper,one,show 3*1 + (if k < 128 then 1 else 0) = 3 + (if k < 128 then 1 else 0) by omega]
    apply run.imp
    rintro _ ⟨pv,rfl⟩
    refine ⟨by unfold At at pv ⊢; omega,tail_state stN lim size,?_,?_⟩
    · unfold pairTail; split <;> rfl
    · unfold pairTail; split <;> rfl

theorem pair_run {s : MachineState} {gs : List Nat} {p K k f l e : Nat}
    (pc : At p s) (cov : covers p (pairB k) = true) (st : ScanP K gs f l s)
    (lim : K ≤ 16777216) (size : f ≤ 1000) (he : e ≤ 8) (lv : lvl (e+1) k) :
    Seg s (3 + ext e + (3*(pick gs k e).length + uppers (pick gs k e))) 0
      (fun v => At (p+(pairB k).length) v ∧
        ScanP K gs (f+(pick gs k e).length) (l+uppers (pick gs k e)) v ∧
        v.getReg .x4 = s.getReg .x4 ∧ v.getReg .x5 = s.getReg .x5) := by
  obtain ⟨covH,op,covT,bound⟩ := pair_parts cov
  obtain ⟨ok,hp,hl,r1,r2,mem,keep⟩ := headP_state (s := s) st.flags he lv
  rw [show 3 + ext e + (3*(pick gs k e).length + uppers (pick gs k e)) =
    (2 + ext e) + (1 + (3*(pick gs k e).length + uppers (pick gs k e))) by omega]
  have run := straight pc covH ok
  rw [hp] at run
  refine run.bind (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  have stT : ScanP K gs f l (seq s (headP k)) := st.move mem (fun r h1 h2 _ _ _ => keep r h1 h2)
  apply (branch_run (q := p+(headP k).length) pt op covT (by omega) r1 r2 stT lim size).imp
  rintro v ⟨pv,sv,k4,k5⟩
  exact ⟨by rw [pair_length]; unfold At at pv ⊢; omega,sv,
    k4.trans (keep _ (by decide) (by decide)),k5.trans (keep _ (by decide) (by decide))⟩

/-! ### A gated pair -/

theorem ghead_ok (s : MachineState) {k : Nat} (lt : 2*k+1 < 1024) : linearOK s (gateHead k) := by
  have v := byte_valid s (2*k) (by omega)
  have u := byte_valid s (2*k+1) lt
  simp (disch := decide) only [gateHead,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,instructionCycles,pcPut,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    v,u,↓reduceIte] <;> simp

theorem ghead_state {s : MachineState} {gs : List Nat} {k e : Nat} (m : WMarks s gs) (he : e ≤ 9)
    (ok : e ≤ 1 ∨ 5 ≤ e) (l0 : lvl e (2*k)) (l1 : lvl e (2*k+1)) :
    (seq s (gateHead k)).getReg .x4 = w (if capIsMarked gs (2*k) e then 1 else 0) ∧
    (seq s (gateHead k)).getReg .x5 = w (if capIsMarked gs (2*k+1) e then 1 else 0) ∧
    (seq s (gateHead k)).mem = s.mem ∧
    ∀ r, r ≠ .x4 → r ≠ .x5 → (seq s (gateHead k)).getReg r = s.getReg r := by
  have a := flag_word m he ok l0
  have b := flag_word m he ok l1
  unfold byteR at a b
  refine ⟨?_,?_,rfl,?_⟩
  · simp (disch := decide) only [seq,gateHead,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
    exact a
  · simp (disch := decide) only [seq,gateHead,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq]
    exact b
  · intro r h1 h2
    simp only [seq,gateHead,List.foldl_cons,List.foldl_nil,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h2)]

theorem guard_branch {t : MachineState} {r : Reg} {b : Bool}
    (hr : t.getReg r = w (if b then 1 else 0)) :
    execInstrBr t (.BEQ r .x0 28) =
      if b then t.setPC (t.pc + 4) else t.setPC (t.pc + signExtend13 28) := by
  have z : t.getReg .x0 = w (if false then 1 else 0) := rfl
  simp only [execInstrBr,hr,z,bit_eq]
  cases b <;> simp

theorem gate_length {k : Nat} (hk : 128 ≤ k) : (gateB k).length = 20 := by
  unfold gateB gateHead
  simp only [List.length_append,List.length_cons,List.length_nil,tail_len,
    leaf_length (show 128 ≤ 2*k by omega),leaf_length (show 128 ≤ 2*k+1 by omega)]
  rw [if_neg (Nat.not_lt.mpr hk)]

/-- The parts of a covered gated pair. -/
theorem gate_parts {p k : Nat} (hk : 128 ≤ k) (cov : covers p (gateB k) = true) :
    covers p (gateHead k) = true ∧ atWord (p+2) = some (.BEQ .x4 .x0 28) ∧
    covers (p+3) (pairB (2*k)) = true ∧ atWord (p+9) = some (.BEQ .x4 .x5 (pairSkip k)) ∧
    covers (p+10) (pairTail .x4 k) = true ∧ atWord (p+13) = some (.BEQ .x5 .x0 28) ∧
    covers (p+14) (pairB (2*k+1)) = true ∧ p < 10819 := by
  have l1 : (pairB (2*k)).length = 6 := leaf_length (by omega)
  have l2 : (pairTail .x4 k).length = 3 := by rw [tail_len,if_neg (Nat.not_lt.mpr hk)]
  unfold gateB at cov
  rw [covers_append] at cov
  obtain ⟨c0,c1⟩ := cov
  obtain ⟨o1,c2⟩ := covers_at c1
  rw [covers_append] at c2
  obtain ⟨c3,c4⟩ := c2
  obtain ⟨o2,c5⟩ := covers_at c4
  rw [covers_append] at c5
  obtain ⟨c6,c7⟩ := c5
  obtain ⟨o3,c8⟩ := covers_at c7
  rw [l1] at o2 c6 o3 c8
  rw [l2] at o3 c8
  have first : atWord p = some (.LBU .x4 .x0 (BitVec.ofNat 12 (1024+2*k))) := (covers_at c0).1
  have bound : p < 10819 := by
    by_contra h
    simp [atWord,h] at first
  exact ⟨c0,o1,c3,o2,c6,o3,c8,bound⟩

/-- A leaf pair behind its guard: it runs only when the node above it is marked. -/
theorem guard_run {s : MachineState} {gs : List Nat} {r : Reg} {p K j f l : Nat}
    (pc : At p s) (op : atWord p = some (.BEQ r .x0 28)) (cov : covers (p+1) (pairB j) = true)
    (hr : s.getReg r = w (if capIsMarked gs j 1 then 1 else 0))
    (st : ScanP K gs f l s) (lim : K ≤ 16777216) (size : f ≤ 1000) (lv : lvl 1 j) :
    Seg s (1 + 3*bit (capIsMarked gs j 1) + (3*(pick gs j 0).length + uppers (pick gs j 0))) 0
      (fun v => At (p+7) v ∧ ScanP K gs (f+(pick gs j 0).length) (l+uppers (pick gs j 0)) v ∧
        v.getReg .x4 = s.getReg .x4 ∧ v.getReg .x5 = s.getReg .x5) := by
  have hj : 128 ≤ j := by unfold lvl at lv; omega
  have len : (pairB j).length = 6 := leaf_length hj
  have hn := guard_branch hr
  have bound : p < 10819 := by
    by_contra h
    simp [atWord,h] at op
  have fst : Seg s 1 0 (fun v => v = execInstrBr s (.BEQ r .x0 28)) :=
    ord (i := .BEQ r .x0 28) pc op (by simp) rfl rfl (Nat.le_refl 1) rfl
  rw [Nat.add_assoc]
  refine fst.bind (b := 0) ?_
  rintro _ rfl
  rw [hn]
  cases m : capIsMarked gs j 1
  · rw [unmarked_pick gs j m]
    simp only [Bool.false_eq_true,↓reduceIte]
    have dest : tgt p (signExtend13 28).toNat = some (p+7) := by
      unfold tgt
      rw [show (signExtend13 28).toNat = 28 by decide,ite_eq_left (by omega)]; congr 1; omega
    exact .refl ⟨pc_branch pc (signExtend13 28) rfl dest,st.pc _,
      MachineState.getReg_setPC ..,MachineState.getReg_setPC ..⟩
  · simp only [↓reduceIte]
    have pn : At (p+1) (s.setPC (s.pc + 4)) := pc_next pc (by omega)
    have run := pair_run (e := 0) pn cov (st.pc _) lim size (by decide) lv
    rw [show ext 0 = 0 from rfl,Nat.add_zero] at run
    rw [show 3*bit true + (3*(pick gs j 0).length + uppers (pick gs j 0)) =
      3 + (3*(pick gs j 0).length + uppers (pick gs j 0)) from rfl]
    apply run.imp
    rintro v ⟨pv,sv,k4,k5⟩
    exact ⟨by rw [len] at pv; unfold At at pv ⊢; omega,sv,
      k4.trans (MachineState.getReg_setPC ..),k5.trans (MachineState.getReg_setPC ..)⟩

theorem emit_one (g : List Nat) (k : Nat) :
    emitP g k 1 = pick g (2*k) 0 ++ (pick g k 1 ++ pick g (2*k+1) 0) := rfl

theorem gate_run {s : MachineState} {gs : List Nat} {p K k f l : Nat}
    (pc : At p s) (cov : covers p (gateB k) = true) (st : ScanP K gs f l s)
    (lim : K ≤ 16777216) (size : f+3 ≤ 1000) (lv : lvl 2 k) :
    Seg s (5 + 3*mk gs k 0 + (3*(emitP gs k 1).length + uppers (emitP gs k 1))) 0
      (fun v => At (p+20) v ∧
        ScanP K gs (f+(emitP gs k 1).length) (l+uppers (emitP gs k 1)) v) := by
  have hk : 128 ≤ k := by unfold lvl at lv; omega
  obtain ⟨cH,o1,cL,o2,cT,o3,cR,bound⟩ := gate_parts hk cov
  obtain ⟨l0,l1⟩ := pair_lvl (e := 1) (by decide) lv
  obtain ⟨r4,r5,mem,keep⟩ := ghead_state st.flags (by decide) (Or.inl (Nat.le_refl 1)) l0 l1
  have a := (pick_len gs (2*k) 0).1
  have b := (pick_len gs k 1).1
  rw [emit_one]
  simp only [List.length_append,uppers_app]
  rw [show 5 + 3*mk gs k 0 + (3*((pick gs (2*k) 0).length + ((pick gs k 1).length +
        (pick gs (2*k+1) 0).length)) + (uppers (pick gs (2*k) 0) + (uppers (pick gs k 1) +
        uppers (pick gs (2*k+1) 0)))) =
    2 + ((1 + 3*bit (capIsMarked gs (2*k) 1) +
        (3*(pick gs (2*k) 0).length + uppers (pick gs (2*k) 0))) +
      ((1 + (3*(pick gs k 1).length + uppers (pick gs k 1))) +
        (1 + 3*bit (capIsMarked gs (2*k+1) 1) +
          (3*(pick gs (2*k+1) 0).length + uppers (pick gs (2*k+1) 0))))) by
    rw [mk]; omega]
  refine (straight pc cH (ghead_ok s (lvl_lt l1))).bind (b := 0) ?_
  rintro _ ⟨pt,rfl⟩
  have stT : ScanP K gs f l (seq s (gateHead k)) :=
    st.move mem (fun r _ _ _ h4 h5 => keep r h4 h5)
  refine (guard_run (p := p+2) pt o1 cL r4 stT lim (by omega) l0).bind (b := 0) ?_
  rintro u ⟨pu,su,u4,u5⟩
  refine (branch_run (e := 1) (q := p+9) pu o2 cT (by omega) (u4.trans r4) (u5.trans r5) su lim
    (by omega)).bind (b := 0) ?_
  rintro v ⟨pv,sv,_,v5⟩
  have pv' : At (p+13) v := by rw [if_neg (Nat.not_lt.mpr hk)] at pv; exact pv
  apply (guard_run pv' o3 cR ((v5.trans u5).trans r5) sv lim (by omega) l1).imp
  rintro z ⟨pz,sz,_,_⟩
  refine ⟨pz,?_⟩
  simp only [Nat.add_assoc] at sz ⊢
  exact sz

/-! ### The whole scan -/

theorem scanP_run (d : Nat) {s : MachineState} {gs : List Nat} {p K k f l : Nat}
    (pc : At p s) (cov : covers p (scanP k d) = true) (st : ScanP K gs f l s)
    (lim : K ≤ 16777216) (space : 6*f+(scanP k d).length ≤ 6000) (hd : d ≤ 7)
    (lv : lvl (d+2) k) :
    Seg s (fixedG d + 3*mk gs k d +
        (3*(emitP gs k (d+1)).length + uppers (emitP gs k (d+1)))) 0
      (fun v => At (p+(scanP k d).length) v ∧
        ScanP K gs (f+(emitP gs k (d+1)).length) (l+uppers (emitP gs k (d+1))) v ∧
        6*(emitP gs k (d+1)).length ≤ (scanP k d).length) := by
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
    have len := pair_min k
    have sel := (pick_len gs k (d+2)).1
    have lv' : lvl (d+2+1) k := lv
    rw [scanP,covers_append] at cov
    simp only [covers_append] at cov
    rw [scanP,List.length_append,List.length_append] at space ⊢
    obtain ⟨lb,rb⟩ := pair_lvl (by omega) lv'
    rw [show emitP gs k (d+1+1) = emitP gs (2*k) (d+1) ++ (pick gs k (d+2) ++ emitP gs (2*k+1) (d+1))
      by rw [emitP],mk,fixedG]
    simp only [List.length_append,uppers_app]
    rw [show fixedG d + (3 + ext (d+2) + fixedG d) + 3*(mk gs (2*k) d + mk gs (2*k+1) d) +
        (3*((emitP gs (2*k) (d+1)).length+((pick gs k (d+2)).length+(emitP gs (2*k+1) (d+1)).length)) +
          (uppers (emitP gs (2*k) (d+1))+(uppers (pick gs k (d+2))+uppers (emitP gs (2*k+1) (d+1))))) =
      (fixedG d + 3*mk gs (2*k) d +
          (3*(emitP gs (2*k) (d+1)).length + uppers (emitP gs (2*k) (d+1)))) +
        ((3 + ext (d+2) + (3*(pick gs k (d+2)).length + uppers (pick gs k (d+2)))) +
          (fixedG d + 3*mk gs (2*k+1) d +
            (3*(emitP gs (2*k+1) (d+1)).length + uppers (emitP gs (2*k+1) (d+1))))) by omega]
    have left := ih pc cov.1 st (by omega) (by omega) lb
    refine left.bind (b := 0) ?_
    rintro v ⟨pv,mv,c⟩
    have mid := pair_run pv cov.2.1 mv lim (by omega) (by omega) lv'
    refine mid.bind (b := 0) ?_
    rintro t ⟨pt,mt,_,_⟩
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
  ⟨⟨⟨base.trap,base.out,base.size,base.start,base.loaded⟩,h,rfl,rfl,rfl⟩,rfl⟩

theorem jumpTo {s : MachineState} {p q : Nat} {off : BitVec 21}
    (pc : At p s) (op : atWord p = some (.JAL .x0 off))
    (dest : tgt p (signExtend21 off).toNat = some q) :
    Seg s 1 0 (fun v => At q v ∧ v = s.setPC (s.pc + signExtend21 off)) := by
  apply ord pc op (by simp) (t := execInstrBr s (.JAL .x0 off)) rfl rfl (by exact Nat.le_refl 1)
  exact ⟨pc_branch pc (signExtend21 off) rfl dest,rfl⟩

theorem scan_initT {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 144 s) (base : Base k s) (h : WMarks s gs) :
    Seg s 3 0 (fun v => At 147 v ∧ ScanP k gs 0 0 v ∧ v.mem = s.mem) := by
  apply (straight pc startP_code (start_ok s)).imp
  rintro _ ⟨a,rfl⟩
  exact ⟨a,start_state base h⟩

theorem jumpT {s : MachineState} {k f l : Nat} {gs : List Nat}
    (pc : At 147 s) (h : ScanP k gs f l s) :
    Seg s 1 0 (fun v => At 4937 v ∧ ScanP k gs f l v ∧ v.mem = s.mem) := by
  apply (jumpTo (q := 4937) (off := 19160) pc (by decide +kernel) (by decide +kernel)).imp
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
    (pc : At 8610 s) (h : ScanP k gs ns.length (uppers ns) s) (hf : ns.length ≤ 1000) :
    Seg s 4 0 (fun v => At 2978 v ∧ Scan k gs ns.length (leaves16 ns) v ∧ v.mem = s.mem) := by
  refine (straight pc finishP_code (finish_ok s)).bind (a := 1) (b := 0) ?_
  rintro _ ⟨a,rfl⟩
  apply (jumpTo (q := 2978) (off := 2074612) a (by decide +kernel) (by decide +kernel)).imp
  rintro _ ⟨p,rfl⟩
  exact ⟨p,finish_state h hf _⟩

/-- The scan from its first word to the length block. Its cost depends on the frontier and on
the number of marked height-1 nodes. -/
theorem scannedT {s : MachineState} {k : Nat} {gs : List Nat}
    (pc : At 144 s) (base : Base k s) (marks : WMarks s gs) (lim : k ≤ 16777216) :
    Seg s (1253 + 3*mk gs 1 7 + (3*((picked gs 2 8).length + (picked gs 3 8).length) +
        (((picked gs 2 8).length + (picked gs 3 8).length) -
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
  rw [show 1253 + 3*mk gs 1 7 + (3*(emitP gs 1 8).length + uppers (emitP gs 1 8)) =
    3 + (1 + ((fixedG 7 + 3*mk gs 1 7 + (3*(emitP gs 1 8).length + uppers (emitP gs 1 8))) + 4)) by
      rw [show fixedG 7 = 1245 by rfl]; omega]
  refine (scan_initT pc base marks).bind (b := 0) ?_
  rintro s1 ⟨p1,h1,_⟩
  refine (jumpT p1 h1).bind (b := 0) ?_
  rintro s2 ⟨p2,h2,_⟩
  have u := scanP_run 7 p2 scanP_code h2 lim (by rw [scanP_len]; decide) (by decide)
    (by unfold lvl; decide)
  rw [scanP_len] at u
  refine u.bind (b := 0) ?_
  rintro s3 ⟨p3,h3,_⟩
  simp only [zero_add] at h3
  apply (finishT (show At 8610 s3 from p3) h3 (by omega)).imp
  rintro v ⟨pv,hv,_⟩
  exact ⟨pv,hv⟩

theorem scan_caps (gs : List Nat) :
    Caps ((picked gs 2 8).length + (picked gs 3 8).length)
      (leaves16 (picked gs 2 8) + leaves16 (picked gs 3 8)) := caps gs

end C19B.Op
