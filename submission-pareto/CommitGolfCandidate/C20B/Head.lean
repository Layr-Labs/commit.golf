import CommitGolfCandidate.C20B.Start

/-! Graft record head (words 2947..2968): value of the counter-permutation salt.
The block at 336 is `[256 (i - r + 16)][key][0]` (`r = (i & 4095) % 11`), i.e. the rival
`CounterSalt.input (coord i).1 key`; its forward permutation lands at 128 and the 16-byte window
`bitOffset r` of the reply is copied into the record. -/

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

namespace CS
export CommitGolfCandidate.Permutation.CounterSalt (input ctr coord firstLeaf bitOffset splitReply salts)
end CS

/-- The permutation block with a zero counter word. -/
def blockWords (k : Key) : BitVec 1600 := 0#1344 ++ (k ++ 0#64)

/-- Words 1..24 of the block at 336: the key at 344..367 and zeros up to 535. -/
def KeyBlock (td : TD) (s : MachineState) : Prop :=
  ∀ j, 1 ≤ j → j < 25 → wordAt s (336+8*j) = (blockWords (gsparse td).key).extractLsb' (64*j) 64

theorem input_word (g : Fin CommitGolfCandidate.Permutation.CounterSalt.groups) (k : Key) (j : Nat)
    (lo : 1 ≤ j) :
    (CS.input g k).extractLsb' (64*j) 64 = (blockWords k).extractLsb' (64*j) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [CS.input, blockWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb,
    decide_true, Bool.true_and]
  have n64 : ¬ (64*j+b < 64) := by omega
  simp only [n64, if_false, BitVec.getLsbD_zero]

theorem input_low (g : Fin CommitGolfCandidate.Permutation.CounterSalt.groups) (k : Key) :
    (CS.input g k).extractLsb' 0 64 = CS.ctr g := by
  unfold CS.input
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide : 0+64≤256)]
  exact BitVec.extractLsb'_append_eq_right

theorem block_read {s : MachineState} {td : TD} (g : Fin CommitGolfCandidate.Permutation.CounterSalt.groups)
    (kb : KeyBlock td s) (c : wordAt s 336 = CS.ctr g) :
    readBuffer s 336 200 = CS.input g (gsparse td).key := by
  apply read_buffer_of_words s 336 200 (by decide)
  intro j hj
  by_cases z : j = 0
  · subst z; rw [Nat.mul_zero, Nat.add_zero, c]; exact (input_low g _).symm
  · rw [kb j (by omega) (by omega), input_word g _ j (by omega)]

/-- The residue and the counter computed by the head. -/
theorem first_leaf (i : Index) :
    CS.firstLeaf (CS.coord i).1 = i.val - (i.val % 4096) % 11 := by
  unfold CS.firstLeaf CS.coord
  dsimp only
  have h1 : (i.val % 4096) / 11 < 373 := by omega
  have e1 : (373 * (i.val / 4096) + i.val % 4096 / 11) / 373 = i.val / 4096 := by omega
  have e2 : (373 * (i.val / 4096) + i.val % 4096 / 11) % 373 = i.val % 4096 / 11 := by omega
  rw [e1, e2]; omega

/-- The salt is the reply window at `bitOffset r`. -/
theorem salt_window (π : Equiv.Perm (BitVec 1600)) (k : Key) (i : Index) :
    CS.salts π k i = (π (CS.input (CS.coord i).1 k)).extractLsb' (CS.bitOffset (CS.coord i).2) 128 := rfl

theorem residue_val (i : Index) :
    (rv64_remu (bv i.val &&& 4095#64) 11#64).toNat = (i.val % 4096) % 11 := by
  have lim : i.val < 16777216 := i.isLt
  unfold rv64_remu
  rw [if_neg (by decide), BitVec.toNat_umod, BitVec.toNat_and]
  have a : (bv i.val).toNat = i.val := by rw [bv, BitVec.toNat_ofNat]; omega
  rw [a, show (4095#64).toNat = 2^12-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem counter_val (i : Index) :
    ((bv i.val - rv64_remu (bv i.val &&& 4095#64) 11#64) + signExtend12 16) <<< (8 : Nat) =
      CS.ctr (CS.coord i).1 := by
  have lim : i.val < 16777216 := i.isLt
  have r := residue_val i
  have a : (bv i.val).toNat = i.val := by rw [bv, BitVec.toNat_ofNat]; omega
  have rl : (i.val % 4096) % 11 ≤ i.val := by omega
  apply BitVec.eq_of_toNat_eq
  rw [CS.ctr, first_leaf, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_add,
    BitVec.toNat_sub, a, r, show (signExtend12 16).toNat = 16 from rfl, Nat.shiftLeft_eq]
  omega

theorem head_pre (o : Oracle) {s : MachineState} {i : Index} {addr : Nat} {td : TD}
    (pc : At 2947 s) (pre : Incoming i addr s) (k : Consts s) (kb : KeyBlock td s) :
    Reaches o s (fun u => At 2958 u ∧
      u.getReg .x10 = 336 ∧ u.getReg .x11 = 200 ∧ u.getReg .x12 = 128 ∧ u.getReg .x13 = 1 ∧
      u.getReg .x19 = bv i.val ∧ (u.getReg .x1).toNat = (CS.coord i).2.val ∧
      readBuffer u 336 200 = CS.input (CS.coord i).1 (gsparse td).key ∧
      (∀ q : Word, q ≠ bv 336 → u.mem q = s.mem q) ∧
      (∀ r : Reg, r ∉ [Reg.x1, .x2, .x10, .x11, .x12, .x13, .x19] → u.getReg r = s.getReg r)) := by
  have hv := pre.valid
  unfold Readable at hv
  have load := offset8 (i := 0) (x := 0) pre.loc rfl (by omega) hv.2 (by decide)
  have st := offset8 (i := 336) (x := 336) (show s.getReg .x0 = bv 0 from rfl) (by decide) (by decide)
    (by decide) (by decide)
  have ok : linearOK s headPre := by
    simp (disch := decide) only [headPre,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,load,st,↓reduceIte]
    simp
  have z0 : s.getMem (s.getReg .x18 + signExtend12 0) = bv i.val := by
    rw [show signExtend12 0 = 0#64 by rfl,BitVec.add_zero,pre.loc]; exact pre.value
  have a336 : s.getReg .x0 + signExtend12 336 = bv 336 := by
    rw [show s.getReg .x0 = 0#64 from rfl]; decide
  apply (fixedStraight pc headPre_code ok).reaches.imp
  rintro _ ⟨pt,rfl⟩
  have r19 : (seq s headPre).getReg .x19 = bv i.val := by
    rw [← z0]
    simp (disch := decide) only [seq,headPre,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  have r1 : (seq s headPre).getReg .x1 = rv64_remu (bv i.val &&& 4095#64) 11#64 := by
    rw [← z0, ← k.x31, ← k.x29]
    simp (disch := decide) only [seq,headPre,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
  have m336 : wordAt (seq s headPre) 336 = CS.ctr (CS.coord i).1 := by
    rw [← counter_val i, ← z0, ← k.x31, ← k.x29]
    simp (disch := decide) only [wordAt,seq,headPre,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem,
      MachineState.getMem_setPC,MachineState.getMem_setReg,a336,MachineState.getMem_setMem_eq]
    rfl
  have far : ∀ q : Word, q ≠ bv 336 → (seq s headPre).mem q = s.mem q := by
    intro q ne
    rw [← a336] at ne
    simp (disch := decide) only [seq,headPre,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne]
  have kb' : KeyBlock td (seq s headPre) := by
    intro j lo hi
    rw [← kb j lo hi]
    have ne : (BitVec.ofNat 64 (336+8*j)) ≠ bv 336 := address_ne (by omega) (by omega) (by omega)
    exact far _ ne
  refine ⟨pt,rfl,rfl,rfl,rfl,r19,?_,block_read _ kb' m336,far,?_⟩
  · rw [r1, residue_val]; rfl
  · intro r hr
    cases r <;> first | (simp at hr; done) | rfl

theorem perm_call (o : Oracle) {u : MachineState} {x : BitVec 1600} (pc : At 2958 u)
    (tag : u.getReg .x5 = 0) (x10 : u.getReg .x10 = 336) (x11 : u.getReg .x11 = 200)
    (x12 : u.getReg .x12 = 128) (x13 : u.getReg .x13 = 1) (buf : readBuffer u 336 200 = x) :
    Reaches o u (fun w => At 2959 w ∧ w = writeBits (bits := 1600) u (bv 128) (o.permutation x)) := by
  have inp : oracleInput u = some (.inr (.inl x)) := by
    have a : (u.getReg .x11).toNat = 200 := by rw [x11]; rfl
    have b : (u.getReg .x12).toNat = 128 := by rw [x12]; rfl
    have c : (u.getReg .x13).toNat = 1 := by rw [x13]; rfl
    have addr : (u.getReg .x10).toNat = 336 := by rw [x10]; rfl
    simp [oracleInput, c, a, b, addr, rangeValid, MEMORY_BYTES, PERMUTATION_WIDTH, buf]
    rw [c]
    show BitVec.setWidth 1600 (readBuffer u 336 200) = x
    rw [buf]; exact BitVec.setWidth_eq x
  apply (fixedOracleCall pc (by decide +kernel) tag inp).reaches.imp
  intro w hw
  rw [x12] at hw
  change w = writeBits (bits := 1600) u (bv 128) (o.permutation x) at hw
  subst hw
  exact ⟨pc_next pc (by decide), rfl⟩

theorem reply_word (u : MachineState) (ans : BitVec 1600) (j : Nat) (hj : j < 25) :
    wordAt (writeBits u (bv 128) ans) (128+8*j) = ans.extractLsb' (64*j) 64 :=
  write_bits_word u 128 j ans (by decide) (by omega) (by decide)

theorem reply_frame (u : MachineState) (ans : BitVec 1600) (x : Word) (large : 328 ≤ x.toNat) :
    (writeBits u (bv 128) ans).mem x = u.mem x := by
  change (writeBits u (bv 128) ans).getMem x = u.getMem x
  apply writeBits_memory_outside
  intro j hj eq
  rw [eq, align_toNat, BitVec.toNat_add, show (bv 128).toNat = 128 by decide,
    BitVec.toNat_ofNat] at large
  omega

theorem select_cut (o : Oracle) {w : MachineState} (pc : At 2959 w) (r11 : (w.getReg .x1).toNat < 11) :
    Reaches o w (fun t => At 2962 t ∧ t.mem = w.mem ∧
      t.getReg .x2 = bv (if (w.getReg .x1).toNat = 0 then 200 else 16*(w.getReg .x1).toNat) ∧
      ∀ q : Reg, q ≠ .x2 → t.getReg q = w.getReg q) := by
  have ok1 : linearOK w saltSel := by
    simp only [saltSel,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  refine (fixedStraight pc saltSel_code ok1).reaches.bind ?_
  rintro _ ⟨p1,rfl⟩
  let t1 := seq w saltSel
  have e2 : t1.getReg .x2 = w.getReg .x1 <<< (4 : Nat) := by
    simp (disch := decide) only [t1,seq,saltSel,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_eq]
    rfl
  have e1 : ∀ q : Reg, q ≠ .x2 → t1.getReg q = w.getReg q := by
    intro q hq
    simp only [t1,seq,saltSel,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ hq.symm]
  have m1 : t1.mem = w.mem := rfl
  let n := execInstrBr t1 (.BNE .x1 .x0 8)
  refine (fixedOrd (i := .BNE .x1 .x0 8) p1 (by decide +kernel) (by simp) (t := n) rfl).reaches.bind ?_
  rintro _ rfl
  by_cases hr : (w.getReg .x1).toNat = 0
  · have z1 : t1.getReg .x1 = 0#64 := by
      rw [e1 _ (by decide)]; apply BitVec.eq_of_toNat_eq; simpa using hr
    have eq : (t1.getReg .x1 != t1.getReg .x0) = false := by rw [z1]; rfl
    have pn : At 2961 n := by
      simp only [n,execInstrBr,eq,Bool.false_eq_true,↓reduceIte]; exact pc_next p1 (by decide)
    have regs (q : Reg) : n.getReg q = t1.getReg q := by
      simp only [n,execInstrBr,eq,Bool.false_eq_true,↓reduceIte,MachineState.getReg_setPC]
    have mem : n.mem = t1.mem := by
      simp only [n,execInstrBr,eq,Bool.false_eq_true,↓reduceIte]; rfl
    have ok2 : linearOK n saltZero := by
      simp only [saltZero,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        instructionCycles,↓reduceIte,pcSet]; simp
    apply (fixedStraight pn saltZero_code ok2).reaches.imp
    rintro _ ⟨p2,rfl⟩
    refine ⟨p2, mem.trans m1, ?_, ?_⟩
    · rw [if_pos hr]
      simp (disch := decide) only [seq,saltZero,List.foldl_cons,List.foldl_nil,execInstrBr,
        MachineState.getReg_setPC,MachineState.getReg_setReg_eq,show n.getReg .x0 = 0#64 from rfl]
      decide
    · intro q hq
      rw [← e1 q hq, ← regs q]
      simp only [seq,saltZero,List.foldl_cons,List.foldl_nil,execInstrBr,
        MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ hq.symm]
  · have eq : (t1.getReg .x1 != t1.getReg .x0) = true := by
      rw [e1 _ (by decide)]
      simp only [bne_iff_ne, ne_eq, show t1.getReg .x0 = 0#64 from rfl]
      intro h; apply hr; rw [h]; rfl
    have pn : At 2962 n := by
      simp only [n, execInstrBr, eq, ↓reduceIte]
      exact pc_branch p1 (signExtend13 8) rfl (by decide +kernel)
    have regs (q : Reg) : n.getReg q = t1.getReg q := by
      simp only [n, execInstrBr, eq, ↓reduceIte, MachineState.getReg_setPC]
    have mem : n.mem = t1.mem := by
      simp only [n, execInstrBr, eq, ↓reduceIte]; rfl
    refine ⟨0,0,0,n,⟨pn, mem.trans m1, ?_, fun q hq => (regs q).trans (e1 q hq)⟩,
      fun _ => by simp [Execution.charge]⟩
    rw [if_neg hr, regs, e2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega

theorem salt_copy_cut (o : Oracle) {s : MachineState} {a b u q : Nat}
    (pc : At 2962 s) (c : Cursor a b u s) (aw : Window a) (src : s.getReg .x2 = bv q)
    (qb : q + 128 ≤ 328) (qa : q % 8 = 0) :
    FixedCut o s saltCopy.length (price saltCopy) 0 (fun v => At 2969 v ∧ SaltEmitted s v a b u (q+112) ∧
      v.getReg .x27 = ((s.getReg .x19 ^^^ signExtend12 1) <<< (5:Nat)) + s.getReg .x28 ∧
      (∀ r : Reg, r ∉ [Reg.x1, .x3, .x27] → v.getReg r = s.getReg r)) := by
  have big := aw.2.1
  have rd0 := offset8 (i := 112) (x := 112) src rfl (by omega) qa (by decide)
  have wr0 := offset8 (i := 0) (x := 0) c.fast rfl (by omega) aw.2.2 (by decide)
  have rd8 := offset8 (i := 120) (x := 120) src rfl (by omega) qa (by decide)
  have wr8 := offset8 (i := 8) (x := 8) c.fast rfl (by omega) aw.2.2 (by decide)
  have ok : linearOK s saltCopy := by
    simp (disch := decide) only [saltCopy,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
      execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
      MachineState.getReg_setReg_eq,getReg_setMem,rd0,wr0,rd8,wr8,↓reduceIte]
    simp
  have add0 : bv a + signExtend12 0 = bv a := by simpa using add_small a 0 (by decide)
  have add8 : bv a + signExtend12 8 = bv (a+8) := add_small a 8 (by decide)
  have r0 : bv q + signExtend12 112 = bv (q+112) := add_small q 112 (by decide)
  have r8 : bv q + signExtend12 120 = bv (q+112+8) := add_small q 120 (by decide)
  have sep : 328 ≤ a := le_trans (by decide : 328 ≤ 34359738368) aw.1
  have d8 : bv (q+112+8) ≠ bv a := address_ne (by omega) (by omega) (by omega)
  have frame : Protect s (seq s saltCopy) := by
    intro p _ hi
    have ne0 : p ≠ s.getReg .x15 + signExtend12 0 :=
      fastNe (d := 0) (k := 0) c.fast (by simpa using aw) (by decide) (by decide) hi
    have ne8 : p ≠ s.getReg .x15 + signExtend12 8 :=
      fastNe (d := 0) (k := 8) c.fast (by simpa using aw) (by decide) (by decide) hi
    simp (disch := decide) only [seq,saltCopy,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,memReg,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    simp only [memPC,memReg,memFar _ _ ne0,memFar _ _ ne8]
  have vals : (seq s saltCopy).mem = (storeSalt s a (q+112)).mem := by
    simp (disch := decide) only [seq,saltCopy,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      getReg_setMem,MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,
      c.fast,src,add0,add8,r0,r8,MachineState.getMem_setMem_ne d8,storeSalt]
    rfl
  apply (fixedStraight pc saltCopy_code ok).imp
  rintro _ ⟨pq,rfl⟩
  refine ⟨pq,
    ⟨⟨c.fast,c.slow,c.used⟩,
     ⟨frame,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
     vals, rfl⟩, ?_, ?_⟩
  · simp (disch := decide) only [seq,saltCopy,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,getReg_setMem]
    rfl
  · intro r hr
    cases r <;> first | (simp at hr; done) | rfl

/-- Window index of the salt in the reply: words `2 (r-1)` (r >= 1) or `23` (r = 0) of 128. -/
def saltWord (r : Nat) : Nat := if r = 0 then 23 else 2*(r-1)
def saltSrc (r : Nat) : Nat := if r = 0 then 200 else 16*r

theorem salt_src (r : Nat) (hr : r < 11) : saltSrc r + 112 = 128 + 8*saltWord r := by
  unfold saltSrc saltWord; split <;> omega

theorem salt_off (r : Fin 11) : CS.bitOffset r = 64*saltWord r.val := by
  unfold CS.bitOffset saltWord; split <;> omega

theorem salt_words (π : Equiv.Perm (BitVec 1600)) (k : Key) (i : Index) :
    ((CS.salts π k i).setWidth 256).extractLsb' 0 64 =
        (π (CS.input (CS.coord i).1 k)).extractLsb' (64*saltWord (CS.coord i).2.val) 64 ∧
    ((CS.salts π k i).setWidth 256).extractLsb' 64 64 =
        (π (CS.input (CS.coord i).1 k)).extractLsb' (64*(saltWord (CS.coord i).2.val+1)) 64 := by
  rw [salt_extract0, salt_extract1, salt_window, extract_extract _ (by decide),
    extract_extract _ (by decide), salt_off]
  exact ⟨rfl, by rw [Nat.mul_add, Nat.mul_one]⟩

/-- The graft record head refines the counter salt of position `i`. -/
theorem salt_head {o : Oracle} {td : TD} (i : Index) (addr : Nat) :
    Stage 0 16 o td (fun s => (Incoming i addr s ∧ KeyBlock td s) ∧ Consts s)
      (fun s => OnPair i s ∧ Consts s) 2947 2969 [saltField td o i] := by
  intro s b fs pc ⟨⟨pre,kb⟩,k⟩ stored stream room
  have aw := room.left.fast
  have bw := room.left.slow
  have hiA : fastEnd fs + 8 < 2^64 := by have := aw.2.1; omega
  have hiB : slowEnd b fs < 2^64 := by have := bw.2.1; omega
  have lim : i.val < 16777216 := i.isLt
  refine (head_pre o pc pre k kb).bind ?_
  rintro u ⟨pu,u10,u11,u12,u13,u19,u1,ubuf,umem,ureg⟩
  have utag : u.getReg .x5 = 0 := (ureg _ (by decide)).trans pre.tag
  refine (perm_call o pu utag u10 u11 u12 u13 ubuf).bind ?_
  rintro w ⟨pw,rfl⟩
  let ans : BitVec 1600 := o.permutation (CS.input (CS.coord i).1 (gsparse td).key)
  have wreg : ∀ r, (writeBits u (bv 128) ans).getReg r = u.getReg r :=
    fun r => writeBits_register _ _ _ r
  have r11 : ((writeBits u (bv 128) ans).getReg .x1).toNat < 11 := by
    rw [wreg, u1]; exact (CS.coord i).2.isLt
  refine (select_cut o pw r11).bind ?_
  rintro t ⟨pt,tmem,t2,treg⟩
  rw [wreg, u1] at t2
  let rr := (CS.coord i).2.val
  have rlt : rr < 11 := (CS.coord i).2.isLt
  have t2' : t.getReg .x2 = bv (saltSrc rr) := t2
  have c := stream.cursor
  have R : ∀ q : Reg, q ∉ [Reg.x1, .x2, .x10, .x11, .x12, .x13, .x19] → t.getReg q = s.getReg q := by
    intro q hq
    rw [treg q (by intro e; subst e; simp at hq), wreg, ureg q hq]
  have ct : Cursor (fastEnd fs) (slowEnd b fs) (fill fs) t :=
    ⟨(R _ (by decide)).trans c.fast,(R _ (by decide)).trans c.slow,(R _ (by decide)).trans c.used⟩
  have tm : ∀ x : Word, 328 ≤ x.toNat → x ≠ bv 336 → t.mem x = s.mem x := by
    intro x lo ne
    exact (congrFun tmem x).trans ((reply_frame u ans x lo).trans (umem x ne))
  have n336 : ∀ x : Word, 8192 ≤ x.toNat → x ≠ bv 336 := by
    intro x lo e; rw [e] at lo; revert lo; decide
  have rest : Rest s t := by
    refine ⟨fun x lo _ => tm x (by omega) (n336 x (by omega)),R _ (by decide),R _ (by decide),
      R _ (by decide),R _ (by decide),R _ (by decide),R _ (by decide),R _ (by decide),
      R _ (by decide),R _ (by decide),R _ (by decide),?_⟩
    unfold Hi
    rw [R .x4 (by decide), R .x29 (by decide), R .x31 (by decide), R .x8 (by decide),
      R .x30 (by decide), R .x7 (by decide)]
  have frst : Frame s t := ⟨rest, fun x lo _ => tm x (by omega) (n336 x lo),
    fun x lo _ => tm x (by omega) (by intro e; rw [e] at lo; revert lo; decide)⟩
  have sv : Streams t b fs := stream.move room.left
    (fun z hz => tm z (by unfold proofBase at hz; omega) (n336 z (by unfold proofBase at hz; omega)))
    ct (R _ (by decide))
  apply (salt_copy_cut o pt ct aw t2' (by unfold saltSrc; split <;> omega)
    (by unfold saltSrc; split <;> omega)).reaches.imp
  rintro v ⟨pv,se,v27,vreg⟩
  have frv := se.frame aw.1 bw.1 hiB hiA
  have tw : ∀ x, wordAt t x = wordAt (writeBits u (bv 128) ans) x := by
    intro x; show t.mem _ = _; rw [tmem]; rfl
  have sw := salt_words o.permutation (gsparse td).key i
  have src0 : wordAt t (saltSrc rr + 112) = (saltField td o i).2.extractLsb' 0 64 := by
    have hw : saltWord rr < 25 := by unfold saltWord; split <;> omega
    rw [salt_src rr rlt]
    exact (tw _).trans ((reply_word u ans _ hw).trans sw.1.symm)
  have src1 : wordAt t (saltSrc rr + 112 + 8) = (saltField td o i).2.extractLsb' 64 64 := by
    have hw : saltWord rr + 1 < 25 := by unfold saltWord; split <;> omega
    rw [salt_src rr rlt, show 128 + 8*saltWord rr + 8 = 128 + 8*(saltWord rr + 1) by omega]
    exact (tw _).trans ((reply_word u ans _ hw).trans sw.2.symm)
  have v19 : v.getReg .x19 = bv i.val := by
    rw [vreg _ (by decide), treg _ (by decide), wreg, u19]
  have frsv := frst.trans frv
  refine ⟨pv, ⟨⟨⟨⟨?_,?_,?_,?_⟩,v19⟩,?_⟩,k.move frsv.rest⟩, frsv, se.streams sv room src0 src1⟩
  · exact frsv.rest.x5.trans pre.tag
  · exact frsv.rest.x9.trans pre.trap
  · exact frsv.rest.x28.trans pre.pairs
  · rw [v19, bv, BitVec.toNat_ofNat]; omega
  · rw [v27, treg .x19 (by decide), wreg, u19, R .x28 (by decide), pre.pairs, shift5]
    have xv : (bv i.val ^^^ signExtend12 1).toNat = i.val ^^^ 1 := by
      rw [BitVec.toNat_xor, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    rw [xv]
    change BitVec.ofNat 64 (32*(i.val ^^^ 1)) + BitVec.ofNat 64 9126805504 =
      BitVec.ofNat 64 (8589934592 + (536870912 + 32*(i.val ^^^ 1)))
    rw [BitVec.ofNat_add_ofNat]; congr 1; omega

/-- Words 4..24 of the block (368..535) are zero. -/
def LowZero (s : MachineState) : Prop := ∀ j, 4 ≤ j → j < 25 → wordAt s (336+8*j) = 0

theorem block_key (k : Key) (m : Nat) (hm : m < 3) :
    (blockWords k).extractLsb' (64*(m+1)) 64 = k.extractLsb' (64*m) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [blockWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true,
    Bool.true_and]
  have n64 : ¬ (64*(m+1)+b < 64) := by omega
  have l256 : 64*(m+1)+b < 256 := by omega
  have l192 : 64*m+b < 192 := by omega
  simp only [n64, l256, l192, ite_false, ite_true, decide_true, Bool.true_and]
  congr 1; omega

theorem block_zero (k : Key) (j : Nat) (hj : 4 ≤ j) :
    (blockWords k).extractLsb' (64*j) 64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [blockWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true,
    Bool.true_and, BitVec.getLsbD_zero]
  have n256 : ¬ (64*j+b < 256) := by omega
  simp only [n256, ite_false, BitVec.getLsbD_zero]

end C20B
