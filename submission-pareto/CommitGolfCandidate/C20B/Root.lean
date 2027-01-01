import CommitGolfCandidate.C20B.Sub
import CommitGolfCandidate.C19B.OpenRoot

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)
open GradedParent.ShortTree GradedTwoPermutation.Hybrid
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

/-! Values of the sibling roots compressed into their proof slots (see `C19B.Op.rootA_seg`).
A root's output is the field's own slot: its first three words are the field's full words
in place, so the field's emission copies nothing (`storeFast s a a` is `s`). The 32-byte
output reaches eight bytes past the field, so a root needs eight bytes of room after its
stage's fields: `StageX`. -/

theorem last_halfP (y : Nat) (al : y%8 = 0) (hi : y+40 ≤ 68719476736) :
    alignToDword (bv (y+22)) = bv (y+16) ∧ byteOffset (bv (y+22))/2 = 3 := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [align_toNat, bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : y+22 < 2^64), Nat.mod_eq_of_lt (by omega : y+16 < 2^64)]
    omega
  · rw [byteOffset_mod, bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : y+22 < 2^64)]
    omega

theorem trim_readP (s : MachineState) (y : Nat) (al : y%8=0) (hi : y+40 ≤ 68719476736) :
    readBuffer (s.setHalfword (bv (y+22)) 0) y 32 = GradedParent.C2.T.wideStore (readBuffer s y 32) := by
  obtain ⟨a,b⟩ := last_halfP y al hi
  have ne (x : Nat) (hx : x ≠ 16) (hx2 : x < 32) : bv (y+x) ≠ bv (y+16) := by
    intro e
    have he := congrArg BitVec.toNat e
    rw [bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at he
    omega
  have ne0 : bv y ≠ bv (y+16) := by simpa using ne 0 (by decide) (by decide)
  rw [read_digest_words _ _ al,read_digest_words s _ al]
  simp only [MachineState.setHalfword, a, b, MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne ne0, MachineState.getMem_setMem_ne (ne 8 (by decide) (by decide)),
    MachineState.getMem_setMem_ne (ne 24 (by decide) (by decide))]
  exact pad_concat _ _ _ _

theorem compression_inputP {s : MachineState} {x y : Nat} (src : s.getReg .x10 = bv x)
    (bytes : s.getReg .x11 = 64) (dst : s.getReg .x12 = bv y) (kind : s.getReg .x13 = 0)
    (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736) (yb : y+40 ≤ 68719476736) :
    oracleInput s = some (.inl (readBuffer s (x+32) 32 ++ readBuffer s x 32)) := by
  have a : (s.getReg .x10).toNat = x := by
    rw [src,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have b : (s.getReg .x12).toNat = y := by
    rw [dst,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have c : (s.getReg .x11).toNat = 64 := by rw [bytes];rfl
  have d : (s.getReg .x13).toNat = 0 := by rw [kind];rfl
  have out : y+32 ≤ 68719476736 := by omega
  rw [← read_compression_halves s x xa]
  simp [oracleInput,d,c,a,b,xa,ya,rangeValid,MEMORY_BYTES,
    COMPRESSION_INPUT_LENGTH,COMPRESSION_OUTPUT_LENGTH,xb,out]
  erw [ite_eq_left d]
  exact BitVec.setWidth_eq _

theorem write_rowP (s : MachineState) (y : Nat) (ya : y%8=0) (yb : y+40 ≤ 68719476736) (d : Digest) :
    RowResult s (writeBits s (bv y) d) y d := by
  refine ⟨?_, writeBits_register s _ d, ?_⟩
  · have h := write_bits_digest s y 0 d (by decide) (by decide)
    simpa using h
  intro q sep
  apply writeBits_memory_outside
  intro k hk eq
  rw [eq,align_toNat,BitVec.toNat_add,bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : y < 2^64),Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega : y+k < 2^64)] at sep
  omega

theorem compress_cutP (o : Oracle) {s : MachineState} {p x y : Nat}
    (pc : At p s) (op : atWord p = some .ECALL) (inp : RootIn x s) (dst : s.getReg .x12 = bv y)
    (ya : y%8=0) (yb : y+40 ≤ 68719476736) :
    FixedCut o s 1 8 1 (fun t => At (p+1) t ∧ RowResult s t y
      (combine o.compression (readBuffer s x 32) (readBuffer s (x+32) 32))) := by
  have bound : p < 10819 := by by_contra h; simp [atWord,h] at op
  have xb := inp.xb
  apply (fixedOracleCall (o := o) pc op inp.tag
    (compression_inputP inp.src inp.bytes dst inp.kind inp.xa ya (by omega) yb)).imp
  rintro _ rfl
  rw [dst]
  exact ⟨pc_next pc (by omega),write_rowP _ _ ya yb _⟩

theorem trim_cutP (o : Oracle) {s t : MachineState} {p y : Nat} {d : Digest}
    (pc : At p t) (op : atWord p = some (.SH .x12 .x0 22)) (dst : t.getReg .x12 = bv y)
    (al : y%8=0) (hi : y+40 ≤ 68719476736) (h : RowResult s t y d) :
    FixedCut o t 1 1 0 (fun v => At (p+1) v ∧ RowResult s v y (GradedParent.C2.T.wideStore d)) := by
  have bound : p < 10819 := by by_contra h; simp [atWord,h] at op
  have loc : t.getReg .x12+signExtend12 22 = bv (y+22) := by
    rw [dst]; exact BitVec.ofNat_add_ofNat y 22
  have ok : accessValid (t.getReg .x12+signExtend12 22) 2 = true := by
    rw [loc]
    simp only [accessValid, rangeValid, bv, BitVec.toNat_ofNat, MEMORY_BYTES,
      Nat.mod_eq_of_lt (by omega : y+22 < 2^64), Bool.and_eq_true, decide_eq_true_eq];omega
  apply (fixedOrd pc op (by simp) (t := execInstrBr t (.SH .x12 .x0 22))
    (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,ok,↓reduceIte])).imp
  rintro _ rfl
  refine ⟨pc_next pc (by omega),?_,?_,?_⟩
  · change readBuffer (t.setHalfword (t.getReg .x12+signExtend12 22) 0) y 32 = GradedParent.C2.T.wideStore d
    rw [loc, trim_readP t y al hi, h.1]
  · intro r
    exact Eq.trans (by cases r <;> rfl) (h.2.1 r)
  · intro q sep
    change (t.setHalfword (t.getReg .x12+signExtend12 22) 0).mem q = _
    rw [loc,MachineState.setHalfword,(last_halfP y al hi).1]
    refine (memFar _ _ ?_).trans (h.2.2 q sep)
    intro eq
    rw [eq,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : y+16 < 2^64)] at sep
    omega

/-- A root's compression and trim: the slot holds the node. -/
theorem root_node (o : Oracle) (td : TD) {s : MachineState} {p x y j : Nat}
    (pc : At p s) (op : atWord p = some .ECALL) (tr : atWord (p+1) = some (.SH .x12 .x0 22))
    (inp : RootIn x s) (dst : s.getReg .x12 = bv y) (ya : y%8=0) (yb : y+40 ≤ 68719476736)
    (lo : 524288 ≤ j) (hi : j < LENGTH/2)
    (left : readBuffer s x 32 = gnodes (gsparse td) o.compression (2*j))
    (right : readBuffer s (x+32) 32 = gnodes (gsparse td) o.compression (2*j+1)) :
    FixedCut o s 2 9 1 (fun t => At (p+2) t ∧
      RowResult s t y (gnodes (gsparse td) o.compression j)) := by
  refine (compress_cutP o pc op inp dst ya yb).bind (m := 1) (d := 1) (r := 0) ?_
  rintro t ⟨pt,ht⟩
  rw [left,right] at ht
  have node := rebuild_node o td j lo (by omega)
  rw [if_pos hi] at node
  rw [node]
  exact trim_cutP o pt tr ((ht.2.1 _).trans dst) ya yb ht

theorem storeFast_self (s : MachineState) (a : Nat) :
    (storeFast s a a).mem = (s.setMem (bv (a+16)) (s.getMem (bv (a+24)))).mem := by
  funext z
  simp only [storeFast,MachineState.setMem,MachineState.getMem]
  by_cases h3 : z = bv (a+16)
  · subst h3; simp
  · by_cases h2 : z = bv (a+8)
    · subst h2; simp [h3]
    · by_cases h1 : z = bv a
      · subst h1; simp [h3,h2]
      · simp [h3,h2,h1]

theorem top_valuesA {s : MachineState} {y u : Nat} (r : Nat) (dst : s.getReg .x12 = bv y)
    (used : s.getReg .x23 = bv u) (hu : u < 64) :
    let t := seq s (topA r)
    t.mem = (storeFast s y y).mem ∧ t.getReg .x1 = s.getMem (bv (y+16)) ∧
    t.getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+16)) <<< u)) := by
  have shift : u % 18446744073709551616 % 64 = u := by omega
  have a16 : bv y + signExtend12 16 = bv (y+16) := BitVec.ofNat_add_ofNat y 16
  have a24 : bv y + signExtend12 24 = bv (y+24) := BitVec.ofNat_add_ofNat y 24
  rw [storeFast_self]
  simp (disch := decide) only [seq, topA, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    dst, used, a16, a24, shift, BitVec.toNat_ofNat, Nat.reducePow, and_true]
  rfl

theorem top_valuesB {s : MachineState} {y u : Nat} (r : Nat) (dst : s.getReg .x12 = bv y)
    (used : s.getReg .x2 = bv u) (hu : u < 64) :
    let t := seq s (topB r)
    t.mem = (storeFast s y y).mem ∧ t.getReg .x1 = s.getMem (bv (y+16)) ∧
    t.getReg .x24 = (s.getReg .x24 ||| (s.getMem (bv (y+16)) <<< u)) := by
  have shift : u % 18446744073709551616 % 64 = u := by omega
  have a16 : bv y + signExtend12 16 = bv (y+16) := BitVec.ofNat_add_ofNat y 16
  have a24 : bv y + signExtend12 24 = bv (y+24) := BitVec.ofNat_add_ofNat y 24
  rw [storeFast_self]
  simp (disch := decide) only [seq, topB, List.foldl_cons, List.foldl_nil, execInstrBr,
    MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq,
    getReg_setMem, MachineState.getMem_setPC, MachineState.getMem_setReg, memPC, memReg,
    dst, used, a16, a24, shift, BitVec.toNat_ofNat, Nat.reducePow, and_true]
  rfl

/-- Field A from a node already in its slot. -/
theorem field_cutTA (o : Oracle) {p e a b u r : Nat} {s : MachineState}
    (pc : At p s) (c2 : covers p (topA r) = true) (c3 : covers (p+6) tailA = true)
    (bd : p+12 ≤ 4937) (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (a+16))) r = s.getMem (bv (a+16)))
    (cu : Cursor e b u s) (dst : s.getReg .x12 = bv a) (aw : Window a) (bw : Window b) :
    FixedCut o s (7+5*((u+r)/64)) (7+5*((u+r)/64)) 0
      (fun v => At (p+12) v ∧ Emitted e s (shadow v) a b u a r) := by
  rw [show 7+5*((u+r)/64) = 6+(1+5*((u+r)/64)) by omega]
  have stable : Stable s (seq s (topA r)) :=
    ⟨topA_frame r dst aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := top_valuesA (r := r) dst cu.used hu
  have num : (seq s (topA r)).getReg .x2 = bv (u+r) := by
    change s.getReg .x23 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : Cursor e b u (seq s (topA r)) := ⟨cu.fast,cu.slow,cu.used⟩
  refine (fixedStraight pc c2 (topA_ok r dst aw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutA o (p := p+6) pt c3 (by omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1
    (vals.2.1.trans fit.symm) (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨pv,ev⟩

/-- Field B from a node already in its slot. -/
theorem field_cutTB (o : Oracle) {p e a b u r : Nat} {s : MachineState}
    (pc : At p s) (c2 : covers p (topB r) = true) (c3 : covers (p+6) tailB = true)
    (bd : p+12 ≤ 4937) (hu : u < 64) (small : r < 64) (k64 : s.getReg .x11 = 64)
    (fit : maskRemainder (s.getMem (bv (a+16))) r = s.getMem (bv (a+16)))
    (cu : CursorX e b u s) (dst : s.getReg .x12 = bv a) (aw : Window a) (bw : Window b) :
    FixedCut o s (7+5*((u+r)/64)) (7+5*((u+r)/64)) 0
      (fun v => At (p+12) v ∧ Emitted e s v a b u a r) := by
  rw [show 7+5*((u+r)/64) = 6+(1+5*((u+r)/64)) by omega]
  have stable : Stable s (seq s (topB r)) :=
    ⟨topB_frame r dst aw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have vals := top_valuesB (r := r) dst cu.used hu
  have num : (seq s (topB r)).getReg .x23 = bv (u+r) := by
    change s.getReg .x2 + signExtend12 (BitVec.ofNat 12 r) = _
    rw [cu.used,smallOff (by omega)]; exact BitVec.ofNat_add_ofNat _ _
  have cur : CursorX e b u (seq s (topB r)) := ⟨cu.fast,cu.slow,cu.used⟩
  refine (fixedStraight pc c2 (topB_ok r dst aw)).bind
    (m := 1+5*((u+r)/64)) (d := 1+5*((u+r)/64)) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  apply (tail_cutB o (p := p+6) pt c3 (by omega)
    hu small bw stable cur num (stable.x11.trans k64) vals.1
    (vals.2.1.trans fit.symm) (by rw [vals.2.2,fit])).imp
  rintro v ⟨pv,ev⟩
  exact ⟨pv,ev⟩

theorem RowResult.protect {s t : MachineState} {y : Nat} {d : Digest} (h : RowResult s t y d)
    (lo : 34359738368 ≤ y) : Protect s t :=
  fun z _ hi => h.2.2 z (Or.inl (by omega))

theorem RowResult.low {s t : MachineState} {y : Nat} {d : Digest} (h : RowResult s t y d)
    (lo : proofBase ≤ y) : ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z :=
  fun z hz => h.2.2 z (Or.inl (by omega))

theorem RowResult.keepR {s t : MachineState} {y : Nat} {d : Digest} (h : RowResult s t y d)
    (lo : 34359738368 ≤ y) : Keep s t := (show SameRegs s t from ⟨h.protect lo,h.2.1⟩).keepR

/-- The streams survive a root written at or after the fast end and before the slow base. -/
theorem RowResult.streams {lag : Nat} {s t : MachineState} {b : Nat} {fs : Fields} {d : Digest}
    (h : StreamsL lag s b fs) (r : RowResult s t (fastEnd fs) d) (room : Room b fs)
    (extra : fastEnd fs + 32 ≤ b) : StreamsL lag t b fs := by
  have eq (x : Nat) (far : x < fastEnd fs ∨ fastEnd fs + 32 ≤ x) (hi : x < 68719476736) :
      wordAt t x = wordAt s x := by
    apply r.2.2 (bv x)
    rw [bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x < 2^64)]; exact far
  have c := h.cursor
  refine ⟨h.fast.move ?_,h.slow.move ?_,(r.2.1 _).symm ▸ h.carry,
    ⟨(r.2.1 _).trans c.fast,(r.2.1 _).trans c.slow,(r.2.1 _).trans c.used⟩⟩
  · intro x _ hi
    exact eq _ (Or.inl hi) (by have := room.fast.2.1; unfold fastEnd at *;omega)
  · intro x lo hi
    have l := room.hi
    exact eq _ (Or.inr (by omega)) (by unfold slowEnd at l;omega)

theorem keep_slotA (s : MachineState) (d : Nat) : Keep s (seq s (slotA d)) :=
  ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem keep_slotB (s : MachineState) (c d : Nat) : Keep s (seq s (slotB c d)) :=
  ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩

/-- Field A of a root pair: compress the children at `x` into the slot at the fast end,
then append the field. The bit count is left in `x2`. -/
theorem root_emitA (o : Oracle) (td : TD) {s : MachineState} {lag b p x j r : Nat} {fs : Fields}
    (pc : At p s) (c1 : covers p (slotA lag) = true) (op : atWord (p+1) = some .ECALL)
    (tr : atWord (p+2) = some (.SH .x12 .x0 22)) (c2 : covers (p+3) (topA r) = true)
    (c3 : covers (p+9) tailA = true) (bd : p+15 ≤ 4937) (ds : lag < 2048)
    (hr : 0 < r) (small : r < 64) (h : StreamsL lag s b fs) (inp : RootIn x s)
    (room : Room b fs) (extra : fastEnd fs + 32 ≤ b)
    (lo : 524288 ≤ j) (hi : j < LENGTH/2)
    (left : readBuffer s x 32 = gnodes (gsparse td) o.compression (2*j))
    (right : readBuffer s (x+32) 32 = gnodes (gsparse td) o.compression (2*j+1))
    (top : (GradedParent.C2.T.swapW23 (gnodes (gsparse td) o.compression j)).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+15) t ∧ Keep s t ∧
      StreamsL (lag+24) (shadow t) b (fs++[(192+r,gnodes (gsparse td) o.compression j)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.fast
  have bw := room.slow
  have low := aw.1
  have fe : fastEnd fs = cursorAt proofBase (fastBits fs) := rfl
  have c := h.cursor
  have back : fastEnd fs - lag + lag = fastEnd fs := Nat.sub_add_cancel (by omega)
  have ok1 : linearOK s (slotA lag) := by
    simp only [slotA,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  refine (fixedStraight pc c1 ok1).reaches.bind ?_
  rintro t1 ⟨pt1,rfl⟩
  have y12 : (seq s (slotA lag)).getReg .x12 = bv (fastEnd fs) := by
    have v := slot_value (d := lag) c.fast ds
    rw [back] at v
    exact v
  have inp1 : RootIn x (seq s (slotA lag)) := ⟨inp.tag,inp.src,inp.bytes,inp.kind,inp.xa,inp.xb⟩
  have pt1' : At (p+1) (seq s (slotA lag)) := by simpa [slotA] using pt1
  refine (root_node o td (p := p+1) pt1' op tr inp1 y12 aw.2.2 (by have := aw.2.1; omega) lo hi
    left right).reaches.bind ?_
  rintro t2 ⟨pt2,rr⟩
  have h1 : StreamsL lag (seq s (slotA lag)) b fs :=
    ⟨h.fast,h.slow,h.carry,⟨c.fast,c.slow,c.used⟩⟩
  have h2 : StreamsL lag t2 b fs := RowResult.streams h1 rr room extra
  have c2' := h2.cursor
  have dst2 : t2.getReg .x12 = bv (fastEnd fs) := (rr.2.1 _).trans y12
  have fit := top_fit hr small aw.2.2 rr.1 top
  refine (field_cutTA o (p := p+3) (by simpa using pt2) c2 c3 (by omega) (Nat.mod_lt _ (by decide))
    small ((rr.2.1 _).trans inp.bytes) fit c2' dst2 aw bw).reaches.imp ?_
  rintro v ⟨pv,e⟩
  have keep1 := (keep_slotA s lag).trans
    ((rr.keepR (by omega)).trans e.stable.of_shadow.keepR)
  refine ⟨by simpa using pv,keep1,?_,?_⟩
  · rw [← rr.1]
    exact extend_field h2 (by omega) hr small
      (by omega) (by have := bw.2.1; unfold slowEnd at *; omega) aw.2.2 e
  · intro z hz
    have m1 := rr.low (by omega) z hz
    have m2 := e.frame aw bw z hz
    exact m2.trans m1

/-- Field B of a root pair: the children at the fixed scratch offset `c`; the bit count comes
in `x2` (the streams hold of the shadow) and returns to `x23`. -/
theorem root_emitB (o : Oracle) (td : TD) {s : MachineState} {lag b p c j r : Nat} {fs : Fields}
    (pc : At p s) (c1 : covers p (slotB c lag) = true) (op : atWord (p+2) = some .ECALL)
    (tr : atWord (p+3) = some (.SH .x12 .x0 22)) (c2 : covers (p+4) (topB r) = true)
    (c3 : covers (p+10) tailB = true) (bd : p+16 ≤ 4937) (ds : lag < 2048)
    (hr : 0 < r) (small : r < 64) (h : StreamsL lag (shadow s) b fs)
    (tag : s.getReg .x5 = 0) (bytes : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (base : s.getReg .x26 = bv 2048) (cs : c%8=0) (cb : 2048+c+64 ≤ 8192) (cl : c < 2048)
    (room : Room b fs) (extra : fastEnd fs + 32 ≤ b)
    (lo : 524288 ≤ j) (hi : j < LENGTH/2)
    (left : readBuffer s (2048+c) 32 = gnodes (gsparse td) o.compression (2*j))
    (right : readBuffer s (2048+c+32) 32 = gnodes (gsparse td) o.compression (2*j+1))
    (top : (GradedParent.C2.T.swapW23 (gnodes (gsparse td) o.compression j)).toNat < 2^(192+r)) :
    Reaches o s (fun t => At (p+16) t ∧ Keep s t ∧
      StreamsL (lag+24) t b (fs++[(192+r,gnodes (gsparse td) o.compression j)]) ∧
      ∀ z : Word, z.toNat < proofBase → t.mem z = s.mem z) := by
  have aw := room.fast
  have bw := room.slow
  have low := aw.1
  have fe : fastEnd fs = cursorAt proofBase (fastBits fs) := rfl
  have cc := h.cursor
  have back : fastEnd fs - lag + lag = fastEnd fs := Nat.sub_add_cancel (by omega)
  have cx : CursorX (fastEnd fs - lag) (slowEnd b fs) (fill fs) s :=
    ⟨(shadow_reg s (by decide)).symm.trans cc.fast,(shadow_reg s (by decide)).symm.trans cc.slow,
      (shadow_x23 s).symm.trans cc.used⟩
  have ok1 : linearOK s (slotB c lag) := by
    simp only [slotB,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  refine (fixedStraight pc c1 ok1).reaches.bind ?_
  rintro t1 ⟨pt1,rfl⟩
  have y12 : (seq s (slotB c lag)).getReg .x12 = bv (fastEnd fs) := by
    have v := slot_value (d := lag) cx.fast ds
    rw [back] at v
    exact v
  have x10 : (seq s (slotB c lag)).getReg .x10 = bv (2048+c) := by
    change s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [base,smallOff cl]; exact BitVec.ofNat_add_ofNat _ _
  have inp1 : RootIn (2048+c) (seq s (slotB c lag)) := ⟨tag,x10,bytes,kind,by omega,by omega⟩
  have pt1' : At (p+2) (seq s (slotB c lag)) := by simpa [slotB] using pt1
  refine (root_node o td (p := p+2) pt1' op tr inp1 y12 aw.2.2 (by have := aw.2.1; omega) lo hi
    left right).reaches.bind ?_
  rintro t2 ⟨pt2,rr⟩
  have h1 : StreamsL lag (shadow (seq s (slotB c lag))) b fs :=
    ⟨h.fast,h.slow,h.carry,⟨cc.fast,cc.slow,cc.used⟩⟩
  have rr' : RowResult (shadow (seq s (slotB c lag))) (shadow t2) (fastEnd fs)
      (gnodes (gsparse td) o.compression j) := by
    refine ⟨rr.1,fun q => ?_,rr.2.2⟩
    by_cases e : q = .x23
    · subst e; rw [shadow_x23,shadow_x23]; exact rr.2.1 _
    · rw [shadow_reg _ (Ne.symm e),shadow_reg _ (Ne.symm e)]; exact rr.2.1 _
  have h2 : StreamsL lag (shadow t2) b fs := RowResult.streams h1 rr' room extra
  have cu2 := h2.cursor
  have cx2 : CursorX (fastEnd fs - lag) (slowEnd b fs) (fill fs) t2 :=
    ⟨(shadow_reg t2 (by decide)).symm.trans cu2.fast,(shadow_reg t2 (by decide)).symm.trans cu2.slow,
      (shadow_x23 t2).symm.trans cu2.used⟩
  have dst2 : t2.getReg .x12 = bv (fastEnd fs) := (rr.2.1 _).trans y12
  have fit := top_fit hr small aw.2.2 rr.1 top
  refine (field_cutTB o (p := p+4) (by simpa using pt2) c2 c3 (by omega) (Nat.mod_lt _ (by decide))
    small ((rr.2.1 _).trans bytes) fit cx2 dst2 aw bw).reaches.imp ?_
  rintro v ⟨pv,e⟩
  have keep1 := (keep_slotB s c lag).trans
    ((rr.keepR (by omega)).trans e.stable.keepR)
  refine ⟨by simpa using pv,keep1,?_,?_⟩
  · have rb : readBuffer (shadow t2) (fastEnd fs) 32 = readBuffer t2 (fastEnd fs) 32 := rfl
    rw [← rr.1,← rb]
    exact extend_field h2 (by omega) hr small
      (by omega) (by have := bw.2.1; unfold slowEnd at *; omega) aw.2.2 e.unshadow
  · intro z hz
    have m1 := rr.low (by omega) z hz
    have m2 := e.frame aw bw z hz
    exact m2.trans m1

/-! Stages whose last write reaches `k` bytes past their own fields: the following stage's
fields cover the overhang. -/

def StageX (k l l' : Nat) (o : Oracle) (td : TD) (P Q : MachineState → Prop) (p q : Nat) (more : Fields) : Prop :=
  ∀ {s : MachineState} {b : Nat} {fs : Fields}, At p s → P s → Stored td s →
    StreamsL l s b fs → Room b (fs++more) → fastEnd (fs++more) + k ≤ b →
    Reaches o s (fun t => At q t ∧ Q t ∧ Frame s t ∧ StreamsL l' t b (fs++more))

theorem Stage.joinX {k l₁ l₂ l₃ : Nat} {o : Oracle} {td : TD} {P Q R : MachineState → Prop} {p q z : Nat}
    {l r : Fields} (h : Stage l₁ l₂ o td P Q p q l) (g : StageX k l₂ l₃ o td Q R q z r) :
    StageX k l₁ l₃ o td P R p z (l++r) := by
  intro s b fs pc pre stored stream room extra
  rw [← List.append_assoc] at room extra ⊢
  refine (h pc pre stored stream room.left).bind ?_
  rintro t ⟨pt,qt,fr,wt⟩
  apply (g pt qt (fr.stored stored) wt room extra).imp
  rintro v ⟨pv,rv,gv,wv⟩
  exact ⟨pv,rv,fr.trans gv,wv⟩

theorem StageX.join {k l₁ l₂ l₃ : Nat} {o : Oracle} {td : TD} {P Q R : MachineState → Prop} {p q z : Nat}
    {l r : Fields} (h : StageX k l₁ l₂ o td P Q p q l) (g : Stage l₂ l₃ o td Q R q z r)
    (wide : k ≤ 8*widths (· / 64) r) :
    Stage l₁ l₃ o td P R p z (l++r) := by
  intro s b fs pc pre stored stream room
  rw [← List.append_assoc] at room ⊢
  have extra : fastEnd (fs++l) + k ≤ b := by
    have f := room.fits
    rw [fastEnd_append] at f
    omega
  refine (h pc pre stored stream room.left extra).bind ?_
  rintro t ⟨pt,qt,fr,wt⟩
  apply (g pt qt (fr.stored stored) wt room).imp
  rintro v ⟨pv,rv,gv,wv⟩
  exact ⟨pv,rv,fr.trans gv,wv⟩

theorem StageX.joinX {k k' l₁ l₂ l₃ : Nat} {o : Oracle} {td : TD} {P Q R : MachineState → Prop} {p q z : Nat}
    {l r : Fields} (h : StageX k l₁ l₂ o td P Q p q l) (g : StageX k' l₂ l₃ o td Q R q z r)
    (wide : k ≤ 8*widths (· / 64) r) :
    StageX k' l₁ l₃ o td P R p z (l++r) := by
  intro s b fs pc pre stored stream room extra'
  rw [← List.append_assoc] at room extra' ⊢
  have extra : fastEnd (fs++l) + k ≤ b := by
    have f := room.fits
    rw [fastEnd_append] at f
    omega
  refine (h pc pre stored stream room.left extra).bind ?_
  rintro t ⟨pt,qt,fr,wt⟩
  apply (g pt qt (fr.stored stored) wt room extra').imp
  rintro v ⟨pv,rv,gv,wv⟩
  exact ⟨pv,rv,fr.trans gv,wv⟩

theorem StageX.keep {k l₁ l₂ : Nat} {o : Oracle} {td : TD} {P Q : MachineState → Prop} {p q : Nat} {l : Fields}
    (h : StageX k l₁ l₂ o td P Q p q l) :
    StageX k l₁ l₂ o td (fun s => P s ∧ Consts s) (fun s => Q s ∧ Consts s) p q l := by
  intro s b fs pc pre stored stream room extra
  apply (h pc pre.1 stored stream room extra).imp
  rintro t ⟨pt,qt,fr,wt⟩
  exact ⟨pt,⟨qt,pre.2.move fr.rest⟩,fr,wt⟩

theorem StageX.mono {k l₁ l₂ : Nat} {o : Oracle} {td : TD} {P Q P' Q' : MachineState → Prop} {p q : Nat}
    {l : Fields} (h : StageX k l₁ l₂ o td P Q p q l) (f : ∀ s, P' s → P s) (g : ∀ s, Q s → Q' s) :
    StageX k l₁ l₂ o td P' Q' p q l := by
  intro s b fs pc pre stored stream room extra
  apply (h pc (f s pre) stored stream room extra).imp
  rintro t ⟨pt,qt,fr,wt⟩
  exact ⟨pt,g t qt,fr,wt⟩

/-! The rows after the scratch pointer is given up: the roots go to the proof area. -/

structure Lowered (td : TD) (o : Oracle) (i : Index) (w : Nat) (l : List (Nat × Nat × Nat))
    (s : MachineState) : Prop where
  pick : Chosen i s
  low : Low s
  rows : Rows td o s w l
  lim : w ≤ 8192

theorem Lowered.move {td : TD} {o : Oracle} {i : Index} {w : Nat} {l : List (Nat × Nat × Nat)}
    {s v : MachineState} (h : Lowered td o i w l s) (k : Keep s v)
    (keep : ∀ z : Word, z.toNat < proofBase → v.mem z = s.mem z) : Lowered td o i w l v := by
  refine ⟨⟨h.pick.env.move k.save.rest k.save.x19,k.save.x19.trans h.pick.idx⟩,h.low.keep k,
    fun r hr => ?_,h.lim⟩
  obtain ⟨a,b,c⟩ := h.rows r hr
  exact ⟨a.keep b (by have := h.lim; omega) keep,b,c⟩

theorem Built.lowered {td : TD} {o : Oracle} {i : Index} {w : Nat} {l : List (Nat × Nat × Nat)}
    {s : MachineState} (h : Built td o i w l s) : Lowered td o i w l s :=
  ⟨h.pick,h.ready.low,h.rows,h.lim⟩

/-- Ready to compress a root whose two children sit at `x10`. -/
def PreRoot (td : TD) (o : Oracle) (i : Index) (w : Nat) (l : List (Nat × Nat × Nat)) (j : Nat)
    (s : MachineState) : Prop :=
  Lowered td o i w l s ∧ ∃ x, s.getReg .x10 = bv x ∧ HeapRow td o s x (2*j) 2 ∧ x%8=0 ∧ x+64 ≤ 8192

theorem sibling_root (td : TD) (o : Oracle) (i : Index) {h : Nat} (lo : 2 ≤ h) (hi : h ≤ 5) :
    sibling td o i h = (192+48,gnodes (gsparse td) o.compression (((LENGTH+i.val)/2^h) ^^^ 1)) := by
  simp [sibling,levelWidth,hi,show ¬ h ≤ 1 by omega,show h ≠ 0 by omega]

/-- Two sibling roots compressed into their proof slots: field A from the children at `x10`,
field B from the children at the scratch offset `c`. -/
theorem root_pair (o : Oracle) (td : TD) (i : Index) {p d c w hA hB : Nat} {l : List (Nat × Nat × Nat)}
    (c1 : covers p (slotA d) = true) (op1 : atWord (p+1) = some .ECALL)
    (tr1 : atWord (p+2) = some (.SH .x12 .x0 22)) (c2 : covers (p+3) (topA 48) = true)
    (c3 : covers (p+9) tailA = true)
    (c4 : covers (p+15) (slotB c (d+24)) = true) (op2 : atWord (p+17) = some .ECALL)
    (tr2 : atWord (p+18) = some (.SH .x12 .x0 22)) (c5 : covers (p+19) (topB 48) = true)
    (c6 : covers (p+25) tailB = true) (bd : p+31 ≤ 4937) (ds : d+24 < 2048)
    (cs : c%8=0) (cb : 2048+c+64 ≤ 8192) (cl : c < 2048)
    (loA : 2 ≤ hA) (hiA : hA ≤ 5) (loB : 2 ≤ hB) (hiB : hB ≤ 5)
    (jA : 524288 ≤ ((LENGTH+i.val)/2^hA) ^^^ 1 ∧ ((LENGTH+i.val)/2^hA) ^^^ 1 < LENGTH/2)
    (jB : 524288 ≤ ((LENGTH+i.val)/2^hB) ^^^ 1 ∧ ((LENGTH+i.val)/2^hB) ^^^ 1 < LENGTH/2)
    (mB : (2048+c,2*(((LENGTH+i.val)/2^hB) ^^^ 1),2) ∈ l) :
    StageX 8 d (d+48) o td (PreRoot td o i w l (((LENGTH+i.val)/2^hA) ^^^ 1)) (Lowered td o i w l)
      p (p+31) [sibling td o i hA, sibling td o i hB] := by
  intro s b fs pc pre stored stream room extra
  obtain ⟨L,x,hx,row,xa,xb⟩ := pre
  have top1 := local_top o td i loA hiA
  have top2 := local_top o td i loB hiB
  rw [sibling_root td o i loA hiA,sibling_root td o i loB hiB] at room extra ⊢
  rw [show ∀ (u v : Nat × Digest), fs ++ [u,v] = (fs ++ [u]) ++ [v] from fun _ _ => by simp] at room extra ⊢
  have f1 := room.fits
  rw [fastEnd_append,fastEnd_append] at f1 extra
  simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at f1 extra
  have left1 : readBuffer s x 32 = gnodes (gsparse td) o.compression (2*(((LENGTH+i.val)/2^hA) ^^^ 1)) := by
    simpa using row 0 (by norm_num)
  have right1 : readBuffer s (x+32) 32 =
      gnodes (gsparse td) o.compression (2*(((LENGTH+i.val)/2^hA) ^^^ 1)+1) := by
    simpa using row 1 (by norm_num)
  refine (root_emitA o td pc c1 op1 tr1 c2 c3 (by omega) (by omega) (by decide) (by decide) stream
    ⟨L.low.tag,hx,L.low.bytes,L.low.kind,xa,xb⟩ room.left.left (by omega) jA.1 jA.2
    left1 right1 top1).bind ?_
  rintro t ⟨pt,kt,wt,mt⟩
  have Lt := L.move kt mt
  obtain ⟨r2,a2,b2⟩ := Lt.rows _ mB
  dsimp only at r2 a2 b2
  have left2 : readBuffer t (2048+c) 32 = gnodes (gsparse td) o.compression (2*(((LENGTH+i.val)/2^hB) ^^^ 1)) := by
    simpa using r2 0 (by norm_num)
  have right2 : readBuffer t (2048+c+32) 32 =
      gnodes (gsparse td) o.compression (2*(((LENGTH+i.val)/2^hB) ^^^ 1)+1) := by
    simpa [Nat.add_assoc] using r2 1 (by norm_num)
  have e2 : fastEnd (fs ++ [(192+48,gnodes (gsparse td) o.compression (((LENGTH+i.val)/2^hA) ^^^ 1))]) + 32 ≤ b := by
    rw [fastEnd_append]
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  apply (root_emitB o td (p := p+15) pt c4 op2 tr2 c5 c6 (by omega) (by omega) (by decide) (by decide) wt
    Lt.low.tag Lt.low.bytes Lt.low.kind Lt.low.base cs cb cl room.left e2 jB.1 jB.2
    left2 right2 top2).imp
  rintro v ⟨pv,kv,wv,mv⟩
  rw [show p+15+16 = p+31 by omega] at pv
  have k := kt.trans kv
  refine ⟨pv,Lt.move kv mv,⟨k.save.rest,fun z lo hi => (mv z hi).trans (mt z hi),
    fun z lo hi => (mv z (by unfold proofBase; omega)).trans (mt z (by unfold proofBase; omega))⟩,?_⟩
  simpa [show d+24+24 = d+48 by omega] using wv

/-- The height-two sibling's children, located from the height-one key. -/
theorem root2_stage (o : Oracle) (td : TD) (i : Index) {lag p w : Nat} {l : List (Nat × Nat × Nat)}
    (cov : covers p (chainH 4063 64) = true) (mem1 : (2048,groupBase i 32,32) ∈ l) (room : 3072 ≤ w) :
    Stage lag lag o td (fun s => Built td o i w l s ∧ KeyV i s)
      (PreRoot td o i w l (((LENGTH+i.val)/2^2) ^^^ 1)) p (p+2) [] := by
  intro s b fs pc pre stored stream room'
  apply (chain_stage (lag := lag) o td i (p := p) (L := 2) (K := 64) (C := 1) (nn := 16) (D := 2) 2 chain2
    rfl cov (by decide) (by decide) (by decide) (fun v => by simp only [Nat.reducePow]; omega)
    (by decide) (by decide) (by decide) mem1 room pc pre stored stream room').imp
  rintro t ⟨pt,⟨⟨B,_⟩,hx,row,xa,xb⟩,fr,wt⟩
  exact ⟨pt,⟨B.lowered,_,hx,by simpa using row,xa,by have := B.lim; omega⟩,fr,wt⟩

theorem level_stageN {lag : Nat} (o : Oracle) (td : TD) (i : Index) {p n w x j jj cnt : Nat}
    {l : List (Nat × Nat × Nat)} (block : covers p (rowsUN 64 1 n) = true)
    (hj : jj = 2*j) (hc : cnt = 2*(n+1)) (lim : w+32*(n+1) ≤ 8192)
    (lo : 524288 ≤ j) (hi : j+(n+1) ≤ LENGTH/2) (wlo : 536 ≤ w := by decide) :
    Stage lag lag o td (fun s => (Built td o i w l s ∧ KeyV i s) ∧ s.getReg .x10 = bv x ∧ HeapRow td o s x jj cnt ∧
      x%8=0 ∧ x+64*(n+1) ≤ w)
      (fun s => Lowered td o i (w+32*(n+1)) ((w,j,n+1)::l) s ∧ KeyV i s) p (p+4*n+2) [] := by
  intro s b fs pc pre stored stream room
  obtain ⟨⟨B,key⟩,hx,row,xa,xb⟩ := pre
  subst hj hc
  rw [List.append_nil] at room ⊢
  have ins := row.inputsS xa xb B.lim lo hi
  apply (rebuild_rowsUN o td (by decide) (by decide) (by decide) (by decide) n block pc stream.cursor
    (row_any x w B.ready.tag hx B.ready.bytes B.ready.dst B.ready.kind) B.wa lim ins).reaches.imp
  rintro v ⟨pv,sv,cur,cv,keep,out,-,kv⟩
  rw [show p+(3+1)*n+(1+1) = p+4*n+2 by ring] at pv
  have ch := B.pick
  have keepR : Keep s v := ⟨sv,sv.rest.x5⟩
  refine ⟨pv,⟨⟨⟨ch.env.move sv.rest sv.x19,sv.x19.trans ch.idx⟩,B.ready.low.keep keepR,?_,lim⟩,kv.trans key⟩,
    ⟨sv.rest,fun z lo _ => keep z (Or.inr (by omega)),fun z _ _ => keep z (Or.inl (by omega))⟩,?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with e | hr
    · subst e
      exact ⟨out,B.wa,le_refl _⟩
    · obtain ⟨a,al,c⟩ := B.rows r hr
      exact ⟨a.away al c B.lim keep,al,by omega⟩
  · exact stream.move room (fun z lo => keep z (Or.inr (by unfold proofBase at lo;omega))) cur cv

/-- The height-two sibling's children, located from the height-one key, without needing `x12`. -/
theorem root2_stageN (o : Oracle) (td : TD) (i : Index) {lag p w : Nat} {l : List (Nat × Nat × Nat)}
    (cov : covers p (chainH 4063 64) = true) (mem1 : (2048,groupBase i 32,32) ∈ l) (room : 3072 ≤ w) :
    Stage lag lag o td (fun s => Lowered td o i w l s ∧ KeyV i s)
      (PreRoot td o i w l (((LENGTH+i.val)/2^2) ^^^ 1)) p (p+2) [] := by
  intro s b fs pc ⟨L,key⟩ stored stream room'
  rw [List.append_nil] at room' ⊢
  obtain ⟨below,eq⟩ := local_address i (h := 2) (by decide) (by decide) (n := 16) rfl
  have st := chain2.stable s
  have keep : ∀ z : Word, z.toNat < proofBase → (seq s (chainH 4063 64)).mem z = s.mem z :=
    fun z _ => congrFun (chain2.mem s) z
  have val := chain2.val s (i.val/2^1 % 32) (Nat.mod_lt _ (by decide)) key
  have hidx : (i.val/2^1 % 32)/2 = i.val/2^2 % 16 := by omega
  rw [hidx] at val
  obtain ⟨row1,_,_⟩ := L.rows _ mem1
  set Lx := localIndex i 2 16 with hLx
  have hlt : (i.val / 2^2 % 16) ^^^ 1 < 16 :=
    Nat.xor_lt_two_pow (n := 4) (Nat.mod_lt _ (by decide)) (by decide)
  have m1 : 1*(Lx+1) ≤ 16 := by
    have : Lx < 16 := hlt
    omega
  have sub := (row1.keep (by norm_num) (by norm_num) keep).sub (a := 2*Lx) (m := 2) (by omega)
  rw [show 2048+32*(2*Lx) = 2048+64*Lx by ring,
    show groupBase i 32 + 2*Lx = 2*(((LENGTH+i.val)/2^2) ^^^ 1) by
      rw [← eq]; unfold groupBase; ring] at sub
  have c := stream.cursor
  have ts : StreamsL lag (seq s (chainH 4063 64)) b fs :=
    stream.move room' (fun z _ => congrFun (chain2.mem s) z)
      ⟨(chain2.x15 s).trans c.fast,(chain2.x22 s).trans c.slow,(chain2.x23 s).trans c.used⟩ (chain2.x24 s)
  apply (fixedStraight pc cov (chain2.ok s)).reaches.imp
  rintro _ ⟨pt,rfl⟩
  exact ⟨pt,⟨L.move st.keepR keep,_,val,sub,by omega,by have := hlt; omega⟩,
    ⟨st.rest,fun z _ hz => keep z hz,fun z _ hz => keep z (by unfold proofBase; omega)⟩,ts⟩

/-- A sibling whose children sit at the fixed scratch offset `c`. -/
theorem set_stage (o : Oracle) (td : TD) (i : Index) {lag p w c j : Nat} {l : List (Nat × Nat × Nat)}
    (cov : covers p (setX c) = true) (cs : c%8=0) (cb : 2048+c+64 ≤ 8192) (cl : c < 2048)
    (m : (2048+c,2*j,2) ∈ l) :
    Stage lag lag o td (Lowered td o i w l) (PreRoot td o i w l j) p (p+1) [] := by
  intro s b fs pc pre stored stream room
  rw [List.append_nil] at room ⊢
  have ok : linearOK s (setX c) := by
    simp only [setX,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcSet]; simp
  have st : Stable s (seq s (setX c)) :=
    ⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have keep : ∀ z : Word, z.toNat < proofBase → (seq s (setX c)).mem z = s.mem z := fun _ _ => rfl
  have x10 : (seq s (setX c)).getReg .x10 = bv (2048+c) := by
    change s.getReg .x26 + signExtend12 (BitVec.ofNat 12 c) = _
    rw [pre.low.base,smallOff cl]; exact BitVec.ofNat_add_ofNat _ _
  have L := pre.move st.keepR keep
  obtain ⟨row,_,_⟩ := L.rows _ m
  have c' := stream.cursor
  apply (fixedStraight pc cov ok).reaches.imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨by simpa [setX] using pt,⟨L,_,x10,row,by omega,cb⟩,⟨st.rest,fun _ _ _ => rfl,fun _ _ _ => rfl⟩,
    stream.fast,stream.slow,stream.carry,c'.fast,c'.slow,c'.used⟩

end C20B
