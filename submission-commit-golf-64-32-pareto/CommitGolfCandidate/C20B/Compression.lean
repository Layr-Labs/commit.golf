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

/-- A row result after a trim: the 238-bit trim works in `x1`. -/
def RowResultX (s t : MachineState) (y : Nat) (digest : Digest) : Prop :=
  readBuffer t y 32 = digest ∧ (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) ∧
    ∀ q : Word, q.toNat < y ∨ y+32 ≤ q.toNat → t.mem q = s.mem q

theorem RowResult.x {s t : MachineState} {y : Nat} {d : Digest} (h : RowResult s t y d) :
    RowResultX s t y d :=
  ⟨h.1,fun r _ => h.2.1 r,h.2.2⟩

/-- The trims: none (`0`), the 240-bit halfword clear (`1`), the 238-bit shared mask (`3`). -/
def projected (e : Nat) (d : Digest) :=
  if e = 0 then d else if e = 1 then padLow d else GradedTwoPermutation.Hybrid.pad238 d

/-- MB-1: rebuilt height-1 nodes keep 240 bits, rebuilt heights two to five keep 238. -/
def trimFor (n : Nat) : Nat := if n < LENGTH/2 then 3 else 1

theorem trimMaskWord (w : Word) :
    w &&& (70368744177663 : Word) = (w <<< (18:Nat)) >>> (18:Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,show (70368744177663:Word).toNat = 2^46-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    show (2:Nat)^64 = 2^46 * 2^18 by decide,Nat.mul_mod_mul_right,Nat.mul_div_cancel _ (by decide)]

theorem trim_cut (o : Oracle) {s t : MachineState} {p e y : Nat} {d : Digest}
    (pc : At p t) (op : trimOp p e) (dst : t.getReg .x12 = bv y)
    (al : y%8=0) (hi : y ≤ 8192) (h : RowResult s t y d)
    (mask : e = 3 → t.getReg .x6 = 70368744177663) :
    FixedCut o t e e 0 (fun v => At (p+e) v ∧ RowResultX s v y (projected e d)) := by
  rcases op with rfl|⟨rfl,op⟩|⟨rfl,cov⟩
  · exact ⟨t,⟨pc,h.x⟩,fun _ => by simp [Execution.charge]⟩
  · have bound : p < 10819 := by by_contra h; simp [atWord,h] at op
    have loc : t.getReg .x12+signExtend12 30 = bv (y+30) := by
      rw [dst]; exact BitVec.ofNat_add_ofNat y 30
    have ok : accessValid (t.getReg .x12+signExtend12 30) 2 = true := by
      rw [loc]
      simp only [accessValid, rangeValid, bv, BitVec.toNat_ofNat, MEMORY_BYTES,
        Nat.mod_eq_of_lt (by omega : y+30 < 2^64), Bool.and_eq_true, decide_eq_true_eq];omega
    apply (fixedOrd pc op (by simp) (t := execInstrBr t (.SH .x12 .x0 30))
      (by simp only [ordinaryStep,memoryArgumentsValid,memAccess,ok,↓reduceIte])).imp
    rintro _ rfl
    refine ⟨pc_next pc (by omega),?_,?_,?_⟩
    · change readBuffer (t.setHalfword (t.getReg .x12+signExtend12 30) 0) y 32 = padLow d
      rw [loc, trim_read t y al hi, h.1]
    · intro r _
      exact Eq.trans (by cases r <;> rfl) (h.2.1 r)
    · intro q sep
      change (t.setHalfword (t.getReg .x12+signExtend12 30) 0).mem q = _
      rw [loc,MachineState.setHalfword,(last_half y al hi).1]
      refine (memFar _ _ ?_).trans (h.2.2 q sep)
      intro eq
      rw [eq,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : y+24 < 2^64)] at sep
      omega
  · apply (fixedStraight (o := o) pc cov (trim238_ok dst al hi)).imp
    rintro _ ⟨pv,rfl⟩
    have loc : t.getReg .x12 + signExtend12 24 = bv (y+24) := by
      rw [dst]; exact BitVec.ofNat_add_ofNat y 24
    have mk : t.getReg .x6 = 70368744177663 := mask rfl
    have mem : (seq t trim238).mem = (t.setMem (t.getReg .x12 + signExtend12 24)
        ((t.getMem (t.getReg .x12 + signExtend12 24) <<< (18:Nat)) >>> (18:Nat))).mem := by
      simp (disch := decide) only [seq,trim238,List.foldl_cons,List.foldl_nil,execInstrBr,memPC,
        MachineState.getReg_setPC,MachineState.getReg_setReg_ne,MachineState.getReg_setReg_eq,
        mk,trimMaskWord] <;> rfl
    rw [loc] at mem
    refine ⟨pv,?_,fun r hr => ((trim238_same dst hi).reg r hr).trans (h.2.1 r),?_⟩
    · change readBuffer (seq t trim238) y 32 = GradedTwoPermutation.Hybrid.pad238 d
      rw [readBuffer_mem mem, trim238_read t y al, h.1]
    · intro q sep
      have ne : q ≠ bv (y+24) := by
        intro eq
        rw [eq,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : y+24 < 2^64)] at sep
        omega
      rw [congrFun mem q, memFar _ _ ne]
      exact h.2.2 q sep

/-- All five rebuilt heights are in the non-hardened part of the heap. -/
theorem rebuild_node (o : Oracle) (d : TD) (n : Nat) (lo : 524288 ≤ n) (hi : n < LENGTH) :
    nodes (sparse d) o.compression n =
      projected (trimFor n)
        (combine o.compression (nodes (sparse d) o.compression (2*n))
          (nodes (sparse d) o.compression (2*n+1))) := by
  have len : LENGTH = 16777216 := rfl
  simp only [nodes,ite_eq_right (by omega : ¬ n < 524288),
    ite_eq_right (by omega : ¬ 2*n < 524288), ite_eq_right (by omega : ¬ 2*n+1 < 524288)]
  rw [gradedHeap,dite_eq_left (show 0 < n ∧ n < LENGTH by omega),
    ite_eq_right (by omega : ¬ (256 ≤ n ∧ n < 65536))]
  unfold GradedTwoPermutation.Hybrid.normalize trimFor
  by_cases h : n < LENGTH/2
  · simp [projected, h, show n < 8388608 by omega]
  · simp [projected, h]

theorem rebuild_cut (o : Oracle) (d : TD) {s : MachineState} {p x y count n e : Nat}
    (pc : At p s) (op : atWord p = some .ECALL) (next : trimOp (p+1) e)
    (row : Row x y count s) (xa : x%8=0) (ya : y%8=0)
    (xb : x+64 ≤ 68719476736) (yb : y ≤ 8192)
    (lo : 524288 ≤ n) (hi : n < LENGTH) (trimmed : e = trimFor n)
    (left : readBuffer s x 32 = nodes (sparse d) o.compression (2*n))
    (right : readBuffer s (x+32) 32 = nodes (sparse d) o.compression (2*n+1))
    (mask : e = 3 → s.getReg .x6 = 70368744177663) :
    FixedCut o s (1+e) (8+e) 1 (fun v => At (p+1+e) v ∧
      RowResultX s v y (nodes (sparse d) o.compression n)) := by
  refine (compress_cut o pc op row xa ya xb yb).bind (r := 0) ?_
  rintro t ⟨pt,ht⟩
  rw [left,right] at ht
  rw [rebuild_node o d n lo hi, ← trimmed]
  exact trim_cut o pt next ((ht.2.1 _).trans row.dst) ya yb ht (fun eq => (ht.2.1 _).trans (mask eq))

end C20B
