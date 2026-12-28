import CommitGolfCandidate.C19B.OpenChain

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Sibling roots compressed straight into their proof slots. The last compression of
each sibling subtree (heights two to five) writes its 32-byte output at the field's
fixed offset `d` from the record start `x15`; the trim clears bytes 30 and 31, the first
three words are the field's full words in place, and the fourth word goes to the packed
stream from `x1`. The output spills eight bytes into the next slot, which the next
field overwrites. Writes at or above `2^35` leave the index buffer intact. -/

theorem write_protectP {n : Nat} (s : MachineState) (a : Word) (v : BitVec n)
    (lo : 34359738368 ≤ a.toNat) (hi : a.toNat + 200 ≤ 18446744073709551616)
    (cap : (n+7)/8 ≤ 200) : Protect s (writeBits s a v) := by
  have aux (l : List Nat) (t : MachineState) (lim : ∀ i ∈ l, i < 200) :
      Protect t (l.foldl (fun state i => state.setByte (a + BitVec.ofNat 64 i)
        (BitVec.ofNat 8 (v.toNat / 2 ^ (8*i)))) t) := by
    induction l generalizing t with
    | nil => exact Protect.refl _
    | cons i l ih =>
      rw [List.foldl_cons]
      refine Protect.trans ?_ (ih _ (fun j h => lim j (by simp [h])))
      intro x _ hx
      have b := lim i (by simp)
      have ne : x ≠ alignToDword (a + BitVec.ofNat 64 i) := by
        intro eq
        rw [eq,align_toNat,BitVec.toNat_add,BitVec.toNat_ofNat,two_pow_64,
          Nat.mod_eq_of_lt (by omega : i < 18446744073709551616),
          Nat.mod_eq_of_lt (by omega : a.toNat + i < 18446744073709551616)] at hx
        omega
      simp [MachineState.setByte,MachineState.setMem,ne]
  exact aux _ s (fun i hi => lt_of_lt_of_le (List.mem_range.mp hi) cap)

theorem askP {s : MachineState} {p cost : Nat} (pc : At p s) (op : atWord p = some .ECALL)
    (tag : s.getReg .x5 = 0) (lo : 34359738368 ≤ (s.getReg .x12).toNat)
    (hi : (s.getReg .x12).toNat + 200 ≤ 18446744073709551616)
    (arg : ∃ q, oracleInput s = some q ∧ oracleCycles q = cost) :
    Seg s cost 1 (fun v => At (p+1) v ∧ SameRegs s v) := by
  obtain ⟨q,hq,rfl⟩ := arg
  have pos : 0 < oracleCycles q := by cases q <;> simp [oracleCycles,COMPRESSION_CYCLES,PERMUTATION_CYCLES]
  have bound : p < 10819 := by by_contra h; simp [atWord,h] at op
  have fetch := fetchO pc op
  intro enable f hf e he
  cases f with
  | zero => omega
  | succ f =>
    simp only [execute,fetch,tag,↓reduceIte,hq,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at he
    obtain ⟨v,_,z,hz,rfl⟩ := he
    obtain ⟨pp,rg⟩ := Prover.after_reply s (s.getReg .x12) q v
    refine ⟨_,f,z,⟨?_,?_,rg⟩,by omega,hz,rfl⟩
    · unfold At; rw [pp]; exact pc_next pc (by omega)
    · rcases q with _|_|_ <;> exact write_protectP _ _ _ lo hi (by decide)

/-- A compression whose output lands in the proof area. -/
theorem compressP {s : MachineState} {p x y : Nat} (pc : At p s) (op : atWord p = some .ECALL)
    (tag : s.getReg .x5 = 0) (src : s.getReg .x10 = bv x) (bytes : s.getReg .x11 = 64)
    (dst : s.getReg .x12 = bv y) (kind : s.getReg .x13 = 0)
    (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736)
    (ylo : 34359738368 ≤ y) (yb : y+40 ≤ 68719476736) :
    Seg s 8 1 (fun v => At (p+1) v ∧ SameRegs s v) := by
  have X : regs s .x10 = x := by
    rw [regs,src,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  have Y : regs s .x12 = y := by
    rw [regs,dst,bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  refine askP pc op tag (by unfold regs at Y; omega) (by unfold regs at Y; omega) ?_
  exact Prover.oracle_ok (k := 0) (by rw [regs,kind];rfl) (by decide)
    (by rw [regs,bytes];rfl) (X.symm ▸ xa) (Y.symm ▸ ya) (by rw [X];exact xb) (by rw [Y];simp;omega)

/-- The trim of a root in the proof area. -/
theorem trimP {s : MachineState} {p y : Nat} (pc : At p s) (op : atWord p = some (.SH .x12 .x0 30))
    (dst : s.getReg .x12 = bv y) (ya : y%8=0) (ylo : 34359738368 ≤ y) (yb : y+40 ≤ 68719476736) :
    Seg s 1 0 (fun v => At (p+1) v ∧ SameRegs s v) := by
  have bound : p < 10819 := by by_contra h; simp [atWord,h] at op
  have loc : (s.getReg .x12+signExtend12 30).toNat = y+30 := by
    rw [dst,bv,show signExtend12 30=BitVec.ofNat 64 30 by rfl,BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]
  have ok : accessValid (s.getReg .x12+signExtend12 30) 2 = true := by
    simp only [accessValid,rangeValid,loc,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq];omega
  apply ord pc op (by simp) (t := execInstrBr s (.SH .x12 .x0 30))
    (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,ok,↓reduceIte]) rfl (by decide)
  refine ⟨pc_next pc (by omega),?_,fun r => by cases r <;> rfl⟩
  intro a _ hi
  have ne : a ≠ alignToDword (s.getReg .x12+signExtend12 30) := by
    intro eq; rw [eq,align_toNat,loc] at hi;omega
  change (s.setHalfword (s.getReg .x12 + signExtend12 30) _).mem a = _
  exact memFar _ _ ne

def slotA (d : Nat) : List Instr := [.ADDI .x12 .x15 (BitVec.ofNat 12 d)]
def slotB (c d : Nat) : List Instr :=
  [.ADDI .x10 .x26 (BitVec.ofNat 12 c), .ADDI .x12 .x15 (BitVec.ofNat 12 d)]
def setX (c : Nat) : List Instr := [.ADDI .x10 .x26 (BitVec.ofNat 12 c)]
def topA (r : Nat) : List Instr :=
  [.LD .x1 .x12 24, .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]
def topB (r : Nat) : List Instr :=
  [.LD .x1 .x12 24, .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

/-- Registers a root keeps: everything but the work registers, `x10` and `x12`. -/
structure Keep (s v : MachineState) : Prop where
  save : Save s v
  x5 : v.getReg .x5 = s.getReg .x5

theorem Keep.trans {s t v : MachineState} (h : Keep s t) (g : Keep t v) : Keep s v :=
  ⟨h.save.trans g.save,g.x5.trans h.x5⟩
theorem Stable.keepR {s t : MachineState} (h : Stable s t) : Keep s t :=
  ⟨h.save,h.x5⟩
theorem SameRegs.keepR {s t : MachineState} (h : SameRegs s t) : Keep s t :=
  ⟨h.stable.save,h.reg _⟩

theorem topA_ok {s : MachineState} {y : Nat} (r : Nat) (dst : s.getReg .x12 = bv y)
    (yw : Window y) : linearOK s (topA r) := by
  obtain ⟨_,hi,al⟩ := yw
  have r24 := offset8 (i := 24) (x := 24) dst rfl (by omega) al (by decide)
  simp (disch := decide) only [topA,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,r24,↓reduceIte]
  simp

theorem topB_ok {s : MachineState} {y : Nat} (r : Nat) (dst : s.getReg .x12 = bv y)
    (yw : Window y) : linearOK s (topB r) := by
  obtain ⟨_,hi,al⟩ := yw
  have r24 := offset8 (i := 24) (x := 24) dst rfl (by omega) al (by decide)
  simp (disch := decide) only [topB,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,r24,↓reduceIte]
  simp

/-- Inputs of a root: the two children at `x`, the call registers set. -/
structure RootIn (x : Nat) (s : MachineState) : Prop where
  tag : s.getReg .x5 = 0
  src : s.getReg .x10 = bv x
  bytes : s.getReg .x11 = 64
  kind : s.getReg .x13 = 0
  xa : x%8=0
  xb : x+64 ≤ 8192

theorem slot_value {s : MachineState} {a d : Nat} (h : s.getReg .x15 = bv a) (ds : d < 2048) :
    s.getReg .x15 + signExtend12 (BitVec.ofNat 12 d) = bv (a+d) := by
  rw [h,smallOff ds]; exact BitVec.ofNat_add_ofNat _ _

/-- The compression, its trim and the top-word reader of a root (field A). -/
theorem rootA_seg {s : MachineState} {p a b u d r x : Nat}
    (pc : At p s) (c1 : covers p (slotA d) = true) (op : atWord (p+1) = some .ECALL)
    (tr : atWord (p+2) = some (.SH .x12 .x0 30)) (c2 : covers (p+3) (topA r) = true)
    (c3 : covers (p+7) tailA = true) (bd : p+13 ≤ 4937)
    (hu : u < 64) (small : r < 64) (cur : Cursor a b u s) (inp : RootIn x s)
    (aw : Window (a+d)) (ds : d < 2048) (bw : Window b) :
    Seg s (15+5*((u+r)/64)) 1 (fun v => At (p+13) v ∧ Keep s v ∧
      CursorX a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  have ok1 : linearOK s (slotA d) := by
    simp only [slotA,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  rw [show 15+5*((u+r)/64) = 1+(8+(1+(4+(1+5*((u+r)/64))))) by omega,
    show (1:Nat) = 0+(1+(0+(0+0))) from rfl]
  refine (straight pc c1 ok1).bind ?_
  rintro t ⟨pt,rfl⟩
  have y12 : (seq s (slotA d)).getReg .x12 = bv (a+d) := slot_value cur.fast ds
  obtain ⟨wlo,whi,wal⟩ := aw
  refine (compressP (y := a+d) pt op inp.tag inp.src inp.bytes y12 inp.kind inp.xa wal
    (by have := inp.xb; omega) wlo (by omega)).bind ?_
  rintro t' ⟨pt',g1⟩
  have y12' : t'.getReg .x12 = bv (a+d) := (g1.reg _).trans y12
  refine (trimP pt' tr y12' wal wlo (by omega)).bind ?_
  rintro t'' ⟨pt'',g2⟩
  have g := g1.trans g2
  have y12'' : t''.getReg .x12 = bv (a+d) := (g.reg _).trans y12
  have c' : Cursor a b u t'' := ⟨(g.reg _).trans cur.fast,(g.reg _).trans cur.slow,(g.reg _).trans cur.used⟩
  refine (straight pt'' c2 (topA_ok r y12'' ⟨wlo,whi,wal⟩)).bind ?_
  rintro w ⟨pw,rfl⟩
  have unused : t''.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c'.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have k3 : Stable t'' (seq t'' (topA r)) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cw : Cursor a b u (seq t'' (topA r)) := ⟨c'.fast,c'.slow,c'.used⟩
  apply (tail_stepA (p := p+7) (by simpa [slotA,topA] using pw) c3 (by omega) hu small cw unused
    (k3.x11.trans ((g.reg _).trans inp.bytes)) bw).imp
  rintro v ⟨pv,sv,cv⟩
  have k1 : Keep s (seq s (slotA d)) :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨by simpa using pv,k1.trans (g.keepR.trans (k3.trans sv).keepR),cv⟩

/-- Field B's root: the source and slot setters, the compression, its trim and the
top-word reader; the bit count comes in `x2` and returns to `x23`. -/
theorem rootB_seg {s : MachineState} {p a b u c d r : Nat}
    (pc : At p s) (c1 : covers p (slotB c d) = true) (op : atWord (p+2) = some .ECALL)
    (tr : atWord (p+3) = some (.SH .x12 .x0 30)) (c2 : covers (p+4) (topB r) = true)
    (c3 : covers (p+8) tailB = true) (bd : p+14 ≤ 4937)
    (hu : u < 64) (small : r < 64) (cur : CursorX a b u s)
    (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (base : s.getReg .x26 = bv 2048) (cs : c%8=0) (cb : 2048+c+64 ≤ 8192) (cl : c < 2048)
    (aw : Window (a+d)) (ds : d < 2048) (bw : Window b) :
    Seg s (16+5*((u+r)/64)) 1 (fun v => At (p+14) v ∧ Keep s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  have ok1 : linearOK s (slotB c d) := by
    simp only [slotB,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  rw [show 16+5*((u+r)/64) = 2+(8+(1+(4+(1+5*((u+r)/64))))) by omega,
    show (1:Nat) = 0+(1+(0+(0+0))) from rfl]
  refine (straight pc c1 ok1).bind ?_
  rintro t ⟨pt,rfl⟩
  have y12 : (seq s (slotB c d)).getReg .x12 = bv (a+d) := slot_value cur.fast ds
  have x10 : (seq s (slotB c d)).getReg .x10 = bv (2048+c) := by
    change s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [base,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  obtain ⟨wlo,whi,wal⟩ := aw
  refine (compressP (x := 2048+c) (y := a+d) pt op tag x10 bytes y12 kind (by omega) wal
    (by omega) wlo (by omega)).bind ?_
  rintro t' ⟨pt',g1⟩
  have y12' : t'.getReg .x12 = bv (a+d) := (g1.reg _).trans y12
  refine (trimP pt' tr y12' wal wlo (by omega)).bind ?_
  rintro t'' ⟨pt'',g2⟩
  have g := g1.trans g2
  have y12'' : t''.getReg .x12 = bv (a+d) := (g.reg _).trans y12
  have c' : CursorX a b u t'' := ⟨(g.reg _).trans cur.fast,(g.reg _).trans cur.slow,(g.reg _).trans cur.used⟩
  refine (straight pt'' c2 (topB_ok r y12'' ⟨wlo,whi,wal⟩)).bind ?_
  rintro w ⟨pw,rfl⟩
  have unused : t''.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c'.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have k3 : Stable t'' (seq t'' (topB r)) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cw : CursorX a b u (seq t'' (topB r)) := ⟨c'.fast,c'.slow,c'.used⟩
  apply (tail_stepB (p := p+8) (by simpa [slotB,topB] using pw) c3 (by omega) hu small cw unused
    (k3.x11.trans ((g.reg _).trans bytes)) bw).imp
  rintro v ⟨pv,sv,cv⟩
  have k1 : Keep s (seq s (slotB c d)) :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨by simpa using pv,k1.trans (g.keepR.trans (k3.trans sv).keepR),cv⟩

/-- The registers the rebuilt siblings need after their scratch rows: `Ready` without
the scratch pointer. -/
structure Low (s : MachineState) : Prop where
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 8589934592
  idx : (s.getReg .x19).toNat < 16777216
  bytes : s.getReg .x11 = 64
  kind : s.getReg .x13 = 0
  base : s.getReg .x26 = bv 2048

theorem Low.keep {s t : MachineState} (h : Low s) (k : Keep s t) : Low t :=
  ⟨k.x5.trans h.tag,k.save.rest.x9.trans h.trap,by rw [k.save.x19];exact h.idx,
   k.save.x11.trans h.bytes,k.save.x13.trans h.kind,k.save.x26.trans h.base⟩

theorem Ready.low {w : Nat} {s : MachineState} (h : Ready 2048 w s) : Low s :=
  ⟨h.tag,h.trap,h.idx,h.bytes,h.kind,h.base⟩

/-- Two sibling roots: field A from the children at `x10`, field B from the children at
the fixed scratch offset `c`. -/
theorem rootPairP {p c d r1 r2 : Nat}
    (c1 : covers p (slotA d) = true) (op1 : atWord (p+1) = some .ECALL)
    (tr1 : atWord (p+2) = some (.SH .x12 .x0 30)) (c2 : covers (p+3) (topA r1) = true)
    (c3 : covers (p+7) tailA = true)
    (c4 : covers (p+13) (slotB c (d+24)) = true) (op2 : atWord (p+15) = some .ECALL)
    (tr2 : atWord (p+16) = some (.SH .x12 .x0 30)) (c5 : covers (p+17) (topB r2) = true)
    (c6 : covers (p+21) tailB = true) (bd : p+27 ≤ 4937)
    (dd : d+48 ≤ 384) (dal : d%8=0) (s1 : r1 < 64) (s2 : r2 < 64)
    (cs : c%8=0) (cb : 2048+c+64 ≤ 8192) (cl : c < 2048) :
    Piece (fun s => Low s ∧ ∃ x, RootIn x s) Low p (p+27) (r1+r2) 31 2 := by
  intro s a b u pc g cur hu aw bw
  obtain ⟨lo,x,inp⟩ := g
  have sum : (u+r1)/64 + ((u+r1)%64+r2)/64 = (u+(r1+r2))/64 := by omega
  have rem : ((u+r1)%64+r2)%64 = (u+(r1+r2))%64 := by omega
  rw [show 31+5*((u+(r1+r2))/64) = (15+5*((u+r1)/64))+(16+5*(((u+r1)%64+r2)/64)) by omega,
    show (2:Nat) = 1+1 from rfl]
  have bw1 : Window (b+8*((u+r1)/64)) :=
    (bw.next (8*((u+r1)/64)) (8*(((u+r1)%64+r2)/64)) (by omega) (by omega)).front
  refine (rootA_seg pc c1 op1 tr1 c2 c3 (by omega) hu s1 cur inp (aw.field (by omega) dal)
    (by omega) bw.front).bind ?_
  rintro v ⟨pv,kv,cv⟩
  have lv := lo.keep kv
  apply (rootB_seg (p := p+13) pv c4 op2 tr2 c5 c6 (by omega) (by omega) s2 cv lv.tag lv.bytes lv.kind
    lv.base cs cb cl (aw.field (by omega) (by omega)) (by omega) bw1).imp
  rintro w ⟨pw,kw,cw⟩
  rw [show p+13+14 = p+27 by omega] at pw
  have k := kv.trans kw
  refine ⟨pw,lo.keep k,k.save.rest,?_⟩
  rw [← rem,
    show b+8*((u+(r1+r2))/64) = b+8*((u+r1)/64)+8*(((u+r1)%64+r2)/64) by omega]
  exact cw

/-! MB-1: the roots of heights two to five are trimmed to 238 bits in the register. The
compression output stays raw in the slot; the top word is read, masked to its low 46 bits
by a shift pair, and goes to the stream. -/

def topA238 (r : Nat) : List Instr :=
  [.LD .x1 .x12 24, .SLLI .x1 .x1 18, .SRLI .x1 .x1 18,
   .SLL .x2 .x1 .x23, .OR .x24 .x24 .x2, .ADDI .x2 .x23 (BitVec.ofNat 12 r)]
def topB238 (r : Nat) : List Instr :=
  [.LD .x1 .x12 24, .SLLI .x1 .x1 18, .SRLI .x1 .x1 18,
   .SLL .x3 .x1 .x2, .OR .x24 .x24 .x3, .ADDI .x23 .x2 (BitVec.ofNat 12 r)]

theorem topA238_ok {s : MachineState} {y : Nat} (r : Nat) (dst : s.getReg .x12 = bv y)
    (yw : Window y) : linearOK s (topA238 r) := by
  obtain ⟨_,hi,al⟩ := yw
  have r24 := offset8 (i := 24) (x := 24) dst rfl (by omega) al (by decide)
  simp (disch := decide) only [topA238,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,r24,↓reduceIte]
  simp

theorem topB238_ok {s : MachineState} {y : Nat} (r : Nat) (dst : s.getReg .x12 = bv y)
    (yw : Window y) : linearOK s (topB238 r) := by
  obtain ⟨_,hi,al⟩ := yw
  have r24 := offset8 (i := 24) (x := 24) dst rfl (by omega) al (by decide)
  simp (disch := decide) only [topB238,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,
    execInstrBr,pcSet,instructionCycles,MachineState.getReg_setPC,MachineState.getReg_setReg_ne,
    MachineState.getReg_setReg_eq,r24,↓reduceIte]
  simp

/-- The compression and the masked top-word reader of a 238-bit root (field A). -/
theorem rootA238_seg {s : MachineState} {p a b u d r x : Nat}
    (pc : At p s) (c1 : covers p (slotA d) = true) (op : atWord (p+1) = some .ECALL)
    (c2 : covers (p+2) (topA238 r) = true)
    (c3 : covers (p+8) tailA = true) (bd : p+14 ≤ 4937)
    (hu : u < 64) (small : r < 64) (cur : Cursor a b u s) (inp : RootIn x s)
    (aw : Window (a+d)) (ds : d < 2048) (bw : Window b) :
    Seg s (16+5*((u+r)/64)) 1 (fun v => At (p+14) v ∧ Keep s v ∧
      CursorX a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  have ok1 : linearOK s (slotA d) := by
    simp only [slotA,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  rw [show 16+5*((u+r)/64) = 1+(8+(6+(1+5*((u+r)/64)))) by omega,
    show (1:Nat) = 0+(1+(0+0)) from rfl]
  refine (straight pc c1 ok1).bind ?_
  rintro t ⟨pt,rfl⟩
  have y12 : (seq s (slotA d)).getReg .x12 = bv (a+d) := slot_value cur.fast ds
  obtain ⟨wlo,whi,wal⟩ := aw
  refine (compressP (y := a+d) pt op inp.tag inp.src inp.bytes y12 inp.kind inp.xa wal
    (by have := inp.xb; omega) wlo (by omega)).bind ?_
  rintro t' ⟨pt',g⟩
  have y12' : t'.getReg .x12 = bv (a+d) := (g.reg _).trans y12
  have c' : Cursor a b u t' := ⟨(g.reg _).trans cur.fast,(g.reg _).trans cur.slow,(g.reg _).trans cur.used⟩
  refine (straight pt' c2 (topA238_ok r y12' ⟨wlo,whi,wal⟩)).bind ?_
  rintro w ⟨pw,rfl⟩
  have unused : t'.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c'.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have k3 : Stable t' (seq t' (topA238 r)) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cw : Cursor a b u (seq t' (topA238 r)) := ⟨c'.fast,c'.slow,c'.used⟩
  apply (tail_stepA (p := p+8) (by simpa [slotA,topA238] using pw) c3 (by omega) hu small cw unused
    (k3.x11.trans ((g.reg _).trans inp.bytes)) bw).imp
  rintro v ⟨pv,sv,cv⟩
  have k1 : Keep s (seq s (slotA d)) :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨by simpa using pv,k1.trans (g.keepR.trans (k3.trans sv).keepR),cv⟩

/-- Field B's 238-bit root: the source and slot setters, the compression and the masked
top-word reader; the bit count comes in `x2` and returns to `x23`. -/
theorem rootB238_seg {s : MachineState} {p a b u c d r : Nat}
    (pc : At p s) (c1 : covers p (slotB c d) = true) (op : atWord (p+2) = some .ECALL)
    (c2 : covers (p+3) (topB238 r) = true)
    (c3 : covers (p+9) tailB = true) (bd : p+15 ≤ 4937)
    (hu : u < 64) (small : r < 64) (cur : CursorX a b u s)
    (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (base : s.getReg .x26 = bv 2048) (cs : c%8=0) (cb : 2048+c+64 ≤ 8192) (cl : c < 2048)
    (aw : Window (a+d)) (ds : d < 2048) (bw : Window b) :
    Seg s (17+5*((u+r)/64)) 1 (fun v => At (p+15) v ∧ Keep s v ∧
      Cursor a (b+8*((u+r)/64)) ((u+r)%64) v) := by
  have ok1 : linearOK s (slotB c d) := by
    simp only [slotB,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  rw [show 17+5*((u+r)/64) = 2+(8+(6+(1+5*((u+r)/64)))) by omega,
    show (1:Nat) = 0+(1+(0+0)) from rfl]
  refine (straight pc c1 ok1).bind ?_
  rintro t ⟨pt,rfl⟩
  have y12 : (seq s (slotB c d)).getReg .x12 = bv (a+d) := slot_value cur.fast ds
  have x10 : (seq s (slotB c d)).getReg .x10 = bv (2048+c) := by
    change s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [base,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  obtain ⟨wlo,whi,wal⟩ := aw
  refine (compressP (x := 2048+c) (y := a+d) pt op tag x10 bytes y12 kind (by omega) wal
    (by omega) wlo (by omega)).bind ?_
  rintro t' ⟨pt',g⟩
  have y12' : t'.getReg .x12 = bv (a+d) := (g.reg _).trans y12
  have c' : CursorX a b u t' := ⟨(g.reg _).trans cur.fast,(g.reg _).trans cur.slow,(g.reg _).trans cur.used⟩
  refine (straight pt' c2 (topB238_ok r y12' ⟨wlo,whi,wal⟩)).bind ?_
  rintro w ⟨pw,rfl⟩
  have unused : t'.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = bv (u+r) := by
    rw [c'.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have k3 : Stable t' (seq t' (topB238 r)) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cw : CursorX a b u (seq t' (topB238 r)) := ⟨c'.fast,c'.slow,c'.used⟩
  apply (tail_stepB (p := p+9) (by simpa [slotB,topB238] using pw) c3 (by omega) hu small cw unused
    (k3.x11.trans ((g.reg _).trans bytes)) bw).imp
  rintro v ⟨pv,sv,cv⟩
  have k1 : Keep s (seq s (slotB c d)) :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨by simpa using pv,k1.trans (g.keepR.trans (k3.trans sv).keepR),cv⟩

/-- Two 238-bit sibling roots: field A from the children at `x10`, field B from the
children at the fixed scratch offset `c`. -/
theorem rootPair238P {p c d r1 r2 : Nat}
    (c1 : covers p (slotA d) = true) (op1 : atWord (p+1) = some .ECALL)
    (c2 : covers (p+2) (topA238 r1) = true) (c3 : covers (p+8) tailA = true)
    (c4 : covers (p+14) (slotB c (d+24)) = true) (op2 : atWord (p+16) = some .ECALL)
    (c5 : covers (p+17) (topB238 r2) = true)
    (c6 : covers (p+23) tailB = true) (bd : p+29 ≤ 4937)
    (dd : d+48 ≤ 384) (dal : d%8=0) (s1 : r1 < 64) (s2 : r2 < 64)
    (cs : c%8=0) (cb : 2048+c+64 ≤ 8192) (cl : c < 2048) :
    Piece (fun s => Low s ∧ ∃ x, RootIn x s) Low p (p+29) (r1+r2) 33 2 := by
  intro s a b u pc g cur hu aw bw
  obtain ⟨lo,x,inp⟩ := g
  have sum : (u+r1)/64 + ((u+r1)%64+r2)/64 = (u+(r1+r2))/64 := by omega
  have rem : ((u+r1)%64+r2)%64 = (u+(r1+r2))%64 := by omega
  rw [show 33+5*((u+(r1+r2))/64) = (16+5*((u+r1)/64))+(17+5*(((u+r1)%64+r2)/64)) by omega,
    show (2:Nat) = 1+1 from rfl]
  have bw1 : Window (b+8*((u+r1)/64)) :=
    (bw.next (8*((u+r1)/64)) (8*(((u+r1)%64+r2)/64)) (by omega) (by omega)).front
  refine (rootA238_seg pc c1 op1 c2 c3 (by omega) hu s1 cur inp (aw.field (by omega) dal)
    (by omega) bw.front).bind ?_
  rintro v ⟨pv,kv,cv⟩
  have lv := lo.keep kv
  apply (rootB238_seg (p := p+14) pv c4 op2 c5 c6 (by omega) (by omega) s2 cv lv.tag lv.bytes
    lv.kind lv.base cs cb cl (aw.field (by omega) (by omega)) (by omega) bw1).imp
  rintro w ⟨pw,kw,cw⟩
  rw [show p+14+15 = p+29 by omega] at pw
  have k := kv.trans kw
  refine ⟨pw,lo.keep k,k.save.rest,?_⟩
  rw [← rem,
    show b+8*((u+(r1+r2))/64) = b+8*((u+r1)/64)+8*(((u+r1)%64+r2)/64) by omega]
  exact cw

theorem chain2_bound : ∀ a : Fin 32, 2048+64*((a.val/2) ^^^ 1)+64 ≤ 8192 ∧
    (2048+64*((a.val/2) ^^^ 1))%8 = 0 := by decide

/-- The height-two sibling: its two level-one children, located from the key. -/
theorem chainRootP {p w : Nat} (cov : covers p (chainH 4063 64) = true) :
    Piece (ReadyK w) (fun s => Low s ∧ ∃ x, RootIn x s) p (p+2) 0 2 0 := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero]
  obtain ⟨r,c,hc,key⟩ := g
  have run := straight pc cov (chain2.ok s)
  rw [show price (chainH 4063 64) = 2 from rfl] at run
  apply run.imp
  rintro _ ⟨pt,rfl⟩
  have st := chain2.stable s
  have bd := chain2_bound ⟨c,hc⟩
  dsimp only at bd
  refine ⟨pt,⟨r.low.keep st.keepR,_,⟨st.x5.trans r.tag,chain2.val s c hc key,st.x11.trans r.bytes,
    st.x13.trans r.kind,bd.2,by omega⟩⟩,st.rest,?_⟩
  exact ⟨(chain2.x15 s).trans cur.fast,(chain2.x22 s).trans cur.slow,(chain2.x23 s).trans cur.used⟩

/-- A sibling whose children sit at the fixed scratch offset `c` from the level-one base. -/
theorem setRootP {p c : Nat} (cov : covers p (setX c) = true) (cs : c%8=0) (cb : 2048+c+64 ≤ 8192)
    (cl : c < 2048) :
    Piece Low (fun s => Low s ∧ ∃ x, RootIn x s) p (p+1) 0 1 0 := by
  intro s a b u pc g cur hu aw bw
  rw [Nat.add_zero u,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.mul_zero,Nat.add_zero]
  have ok : linearOK s (setX c) := by
    simp only [setX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  apply (straight pc cov ok).imp
  rintro _ ⟨pt,rfl⟩
  have st : Stable s (seq s (setX c)) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have x10 : (seq s (setX c)).getReg .x10 = bv (2048+c) := by
    change s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [g.base,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  exact ⟨pt,⟨g.keep st.keepR,_,⟨st.x5.trans g.tag,x10,st.x11.trans g.bytes,st.x13.trans g.kind,
    by omega,by omega⟩⟩,st.rest,cur.fast,cur.slow,cur.used⟩

end C19B.Op
