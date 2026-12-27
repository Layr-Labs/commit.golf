import CommitGolfCandidate.C20B.Carry
import CommitGolfCandidate.C20B.Storage
import CommitGolfCandidate.C20B.Trim
import CommitGolfCandidate.C20B.Fixed

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open GradedParent.ShortTree GradedTwoPermutation.Hybrid

/-- A compression row reads left and right in memory order. -/
theorem compression_input {s : MachineState} {x y n : Nat} (row : Row x y n s)
    (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192) :
    oracleInput s = some (.inl (readBuffer s (x+32) 32 ++ readBuffer s x 32)) := by
  have a : (s.getReg .x10).toNat = x := by
    rw [row.source,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have b : (s.getReg .x12).toNat = y := by
    rw [row.dst,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have c : (s.getReg .x11).toNat = 64 := by rw [row.bytes];rfl
  have d : (s.getReg .x13).toNat = 0 := by rw [row.kind];rfl
  have out : y+32 ≤ 68719476736 := by omega
  rw [← read_compression_halves s x xa]
  simp [oracleInput,d,c,a,b,xa,ya,rangeValid,MEMORY_BYTES,
    COMPRESSION_INPUT_LENGTH,COMPRESSION_OUTPUT_LENGTH,xb,out]
  erw [ite_eq_left d]
  exact BitVec.setWidth_eq _

def RowResult (s t : MachineState) (y : Nat) (digest : Digest) : Prop :=
  readBuffer t y 32 = digest ∧ (∀ r, t.getReg r = s.getReg r) ∧
    ∀ q : Word, q.toNat < y ∨ y+32 ≤ q.toNat → t.mem q = s.mem q

theorem write_row (s : MachineState) (y : Nat) (ya : y%8=0) (yb : y ≤ 8192) (d : Digest) :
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

theorem compress_cut (o : Oracle) {s : MachineState} {p x y n : Nat}
    (pc : At p s) (op : atWord p = some .ECALL) (row : Row x y n s)
    (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192) :
    FixedCut o s 1 8 1 (fun t => At (p+1) t ∧ RowResult s t y
      (combine o.compression (readBuffer s x 32) (readBuffer s (x+32) 32))) := by
  have bound : p < 10819 := by by_contra h; simp [atWord,h] at op
  apply (fixedOracleCall (o := o) pc op row.tag (compression_input row xa ya xb yb)).imp
  rintro _ rfl
  rw [row.dst]
  exact ⟨pc_next pc (by omega),write_row _ _ ya yb _⟩

open GradedParent.C2.T in
theorem narrow_concat (w x y z : Word) :
    (((w ++ maskRemainder x 46) ++ y) ++ z) = Rows.narrowStore (((w ++ x) ++ y) ++ z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Rows.narrowStore, swapW23_getLsbD _ j hj]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases h1 : j < 128
  · simp only [h1, show j < 238 by omega, ↓reduceIte, decide_true, Bool.true_and]
    rw [swapW23_getLsbD _ j hj]
    simp only [h1, ↓reduceIte]
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
    by_cases h0 : j < 64
    · simp only [h0, ↓reduceIte]
    · simp only [h0, show j - 64 < 64 by omega, ↓reduceIte]
  · by_cases h2 : j < 192
    · simp only [h1, h2, ↓reduceIte]
      have lt : j - 64 - 64 < 64 := by omega
      simp only [show ¬(j < 64) by omega, show ¬(j - 64 < 64) by omega, lt, ↓reduceIte]
      rw [mask_remainder_bits x 46 _ (by decide) (by decide)]
      by_cases h3 : j + 64 < 238
      · simp only [h3, ↓reduceIte, decide_true, Bool.true_and]
        rw [swapW23_getLsbD _ (j + 64) (by omega)]
        simp only [show ¬(j + 64 < 128) by omega, show ¬(j + 64 < 192) by omega,
          show j + 64 - 64 = j by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
        simp only [show ¬(j < 64) by omega, show ¬(j - 64 < 64) by omega, lt,
          show j - 64 - 64 < 46 by omega, ↓reduceIte, decide_true, Bool.true_and]
      · simp [h3, show ¬(j - 64 - 64 < 46) by omega]
    · simp only [h1, h2, show j - 64 < 238 by omega, ↓reduceIte, decide_true, Bool.true_and]
      rw [swapW23_getLsbD _ (j - 64) (by omega)]
      simp only [show ¬(j - 64 < 128) by omega, show j - 64 < 192 by omega,
        show j - 64 + 64 = j by omega, ↓reduceIte]
      rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
      simp only [show ¬(j < 64) by omega, show ¬(j - 64 < 64) by omega,
        show ¬(j - 64 - 64 < 64) by omega, ↓reduceIte]

/-- The same shift pair handles the two root grades. -/
def shifted (r : Nat) (v : Digest) := if r = 46 then GradedParent.C2.T.Rows.narrowStore v
  else GradedParent.C2.T.wideStore v

theorem shift_concat (w x y z : Word) {r : Nat} (hr : r = 46 ∨ r = 48) :
    (((w ++ maskRemainder x r) ++ y) ++ z) = shifted r (((w ++ x) ++ y) ++ z) := by
  rcases hr with rfl|rfl
  · exact narrow_concat w x y z
  have he : maskRemainder x 48 = replaceHalfword x 3 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [mask_remainder_bits x 48 _ (by decide) (by decide),trim_word x j hj]
  rw [he]; exact pad_concat w x y z

theorem masked_read (s : MachineState) (y : Nat) (al : y%8=0) (hi : y+40 ≤ 68719476736)
    {r : Nat} (hr : r = 46 ∨ r = 48) :
    readBuffer (s.setMem (bv (y+16)) (maskRemainder (s.getMem (bv (y+16))) r)) y 32 =
      shifted r (readBuffer s y 32) := by
  have ne (x : Nat) (hx : x ≠ 16) (hx2 : x < 32) : bv (y+x) ≠ bv (y+16) := by
    intro e
    have he := congrArg BitVec.toNat e
    rw [bv,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at he
    omega
  have ne0 : bv y ≠ bv (y+16) := by simpa using ne 0 (by decide) (by decide)
  rw [read_digest_words _ _ al,read_digest_words s _ al]
  simp only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne ne0,
    MachineState.getMem_setMem_ne (ne 8 (by decide) (by decide)),
    MachineState.getMem_setMem_ne (ne 24 (by decide) (by decide))]
  exact shift_concat _ _ _ _ hr

theorem mask_cut (o : Oracle) {s t : MachineState} {p r y : Nat} {d : Digest}
    (pc : At p t) (op : covers p (mask5 r) = true) (dst : t.getReg .x12 = bv y)
    (al : y%8=0) (hi : y+40 ≤ 68719476736) (h : RowResult s t y d)
    (tag : s.getReg .x5 = 0) (hr : r = 46 ∨ r = 48) :
    FixedCut o t 5 5 0 (fun v => At (p+5) v ∧ RowResult s v y (shifted r d)) := by
  have loc : t.getReg .x12 + signExtend12 16 = bv (y+16) := by
    rw [dst]; exact BitVec.ofNat_add_ofNat y 16
  let v := t.setMem (bv (y+16)) (maskRemainder (t.getMem (bv (y+16))) r)
  have mem : (seq t (mask5 r)).mem = v.mem := by
    simp (disch := decide) only [seq,mask5,List.foldl_cons,List.foldl_nil,execInstrBr,
      MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
      MachineState.getMem_setPC,MachineState.getMem_setReg,memPC,memReg,loc,BitVec.toNat_ofNat,
      v,maskRemainder,Nat.reducePow]
    rfl
  apply (fixedStraight (o := o) pc op (mask5_ok r dst al hi)).imp
  rintro _ ⟨pt,rfl⟩
  refine ⟨pt,?_,fun a => (mask5_regs r ((h.2.1 _).trans tag) a).trans (h.2.1 a),?_⟩
  · rw [← h.1,← masked_read t y al hi hr,read_digest_words _ _ al,read_digest_words _ _ al]
    simp only [MachineState.getMem,mem,v]
  · intro q sep
    rw [mem]
    refine (memFar _ _ ?_).trans (h.2.2 q sep)
    intro eq
    rw [eq,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : y+16 < 2^64)] at sep
    omega

def projected (e : Nat) (d : Digest) := if e = 0 then d else if e = 5 then GradedParent.C2.T.Rows.narrowStore d else GradedParent.C2.T.wideStore d

theorem trim_cut (o : Oracle) {s t : MachineState} {p e y : Nat} {d : Digest}
    (pc : At p t) (op : trimOp p e) (dst : t.getReg .x12 = bv y)
    (al : y%8=0) (hi : y ≤ 8192) (h : RowResult s t y d) (tag : s.getReg .x5 = 0) :
    FixedCut o t e e 0 (fun v => At (p+e) v ∧ RowResult s v y (projected e d)) := by
  rcases op with ⟨rfl,op⟩|rfl|⟨rfl,op⟩
  · exact mask_cut o pc op dst al (by omega) h tag (Or.inl rfl)
  · exact ⟨t,⟨pc,h⟩,fun _ => by simp [Execution.charge]⟩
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
    rw [loc, trim_read t y al hi, h.1]
  · intro r
    exact Eq.trans (by cases r <;> rfl) (h.2.1 r)
  · intro q sep
    change (t.setHalfword (t.getReg .x12+signExtend12 22) 0).mem q = _
    rw [loc,MachineState.setHalfword,(last_half y al hi).1]
    refine (memFar _ _ ?_).trans (h.2.2 q sep)
    intro eq
    rw [eq,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : y+16 < 2^64)] at sep
    omega

/-- All five rebuilt heights are in the non-hardened part of the heap. -/
theorem rebuild_node (o : Oracle) (d : TD) (n : Nat) (lo : 524288 ≤ n) (hi : n < LENGTH) :
    nodes (sparse d) o.compression n =
      projected (if n < 8388608 then 5 else 1)
        (combine o.compression (nodes (sparse d) o.compression (2*n))
          (nodes (sparse d) o.compression (2*n+1))) := by
  simp only [nodes,ite_eq_right (by omega : ¬ n < 524288),
    ite_eq_right (by omega : ¬ 2*n < 524288), ite_eq_right (by omega : ¬ 2*n+1 < 524288)]
  rw [gradedHeap,dite_eq_left (show 0 < n ∧ n < LENGTH by omega),
    ite_eq_right (by omega : ¬ (256 ≤ n ∧ n < 65536))]
  rw [if_pos hi]; split <;> simp_all [projected]

theorem rebuild_cut (o : Oracle) (d : TD) {s : MachineState} {p x y count n e : Nat}
    (pc : At p s) (op : atWord p = some .ECALL) (next : trimOp (p+1) e)
    (row : Row x y count s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192)
    (lo : 524288 ≤ n) (hi : n < LENGTH) (trimmed : e = if n < 8388608 then 5 else 1)
    (left : readBuffer s x 32 = nodes (sparse d) o.compression (2*n))
    (right : readBuffer s (x+32) 32 = nodes (sparse d) o.compression (2*n+1)) :
    FixedCut o s (1+e) (8+e) 1 (fun v => At (p+1+e) v ∧
      RowResult s v y (nodes (sparse d) o.compression n)) := by
  refine (compress_cut o pc op row xa ya xb yb).bind (r := 0) ?_
  rintro t ⟨pt,ht⟩
  rw [left,right] at ht
  rw [rebuild_node o d n lo hi, ← trimmed]
  exact trim_cut o pt next ((ht.2.1 _).trans row.dst) ya yb ht row.tag

end C20B
