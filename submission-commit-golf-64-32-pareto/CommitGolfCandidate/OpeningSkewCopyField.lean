import CommitGolfCandidate.OpeningSkewCopyRun

namespace CommitGolfCandidate.OpeningSkewCopy
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OpeningWordCopy

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private def chunkState (j : Fin 4) (s : MachineState) :=
  (chunkCode (8*j.val) (decide (j.val=3))).foldl execInstrBr s

private def stores (last : Bool) (s : MachineState) (a b c value : Word) : MachineState :=
  let first := s.setHalfword a (value.truncate 16)
  let middle := first.setWord32 b ((value >>> 16).truncate 32)
  if last then middle else middle.setHalfword c (((value >>> 16) >>> 32).truncate 16)

private theorem chunk_data (j : Fin 4) (s : MachineState) :
    (chunkState j s).mem =
      (storeChunk (decide (j.val=3)) s (s.getReg .x21+BitVec.ofNat 64 (8*j.val))
        (s.getMem (s.getReg .x7+BitVec.ofNat 64 (8*j.val)))).mem := by
  let offset := 8*j.val
  let dst := s.getReg .x21
  let value := s.getMem (s.getReg .x7+BitVec.ofNat 64 offset)
  have raw : (chunkState j s).mem =
      (stores (decide (j.val=3)) s (dst+BitVec.ofNat 64 offset)
        (dst+BitVec.ofNat 64 (offset+2)) (dst+BitVec.ofNat 64 (offset+6)) value).mem := by
    fin_cases j <;> rfl
  rw [raw]
  change _ = (stores _ s (dst+BitVec.ofNat 64 offset) (dst+BitVec.ofNat 64 offset+2)
    (dst+BitVec.ofNat 64 offset+6) value).mem
  simp only [BitVec.ofNat_add,BitVec.add_assoc]
  rfl

private def count (j : Fin 4) : Nat := if j.val=3 then 3 else 4
private def next (j : Fin 4) : Nat := if j.val=3 then 22 else 6*(j.val+1)

theorem field_memory (s : MachineState) (source target : Nat)
    (src : s.getReg .x7=BitVec.ofNat 64 source) (dst : s.getReg .x21=BitVec.ofNat 64 target)
    (sa : source%8=0) (ta : target%4=2) (gap : source+40≤target) (fit : target+30≤MEMORY_BYTES) :
    (copyPrefix s 23).mem =
      (ProjectedHalfword.copyLoopMemory false 15 s (BitVec.ofNat 64 source) (BitVec.ofNat 64 target)).mem := by
  have whole (j : Fin 4) : copyPrefix s (next j) = chunkState j (copyPrefix s (6*j.val)) := by
    fin_cases j <;> rfl
  have extend (j : Fin 4) (prior : (copyPrefix s (6*j.val)).mem =
      (halfMemory (4*j.val) s (BitVec.ofNat 64 source) (BitVec.ofNat 64 target)).mem) :
      (copyPrefix s (next j)).mem =
      (halfMemory (4*j.val+count j) s (BitVec.ofNat 64 source) (BitVec.ofNat 64 target)).mem := by
    let t := copyPrefix s (6*j.val)
    have bound := j.isLt
    have limit : MEMORY_BYTES+32<2^64 := by decide
    have curSrc : t.getReg .x7 = BitVec.ofNat 64 source := (prefix_reg _ _ (by omega) _ (by decide)).trans src
    have curDst : t.getReg .x21 = BitVec.ofNat 64 target := (prefix_reg _ _ (by omega) _ (by decide)).trans dst
    have within := chunk_memory t (source+8*j.val) (target+8*j.val) (decide (j.val=3))
      (by omega) (by omega) (by omega) (by omega)
    rw [whole,chunk_data]
    change (storeChunk _ t (t.getReg .x21+_) (t.getMem (t.getReg .x7+_))).mem=_
    rw [curSrc,curDst,←BitVec.ofNat_add,←BitVec.ofNat_add,within,halfMemory_add]
    have twice : 2*(4*j.val)=8*j.val := by omega
    rw [twice,←BitVec.ofNat_add,←BitVec.ofNat_add]
    simp only [decide_eq_true_eq, count]
    exact halfMemory_congr _ _ _ _ _ prior
  have one := extend 0 rfl
  have two := extend 1 one
  have three := extend 2 two
  have four := extend 3 three
  have jump (st : MachineState) : (execInstrBr st (instr 22)).mem=st.mem := rfl
  change (execInstrBr (copyPrefix s 22) (instr 22)).mem = _
  rw [jump,←halfMemory_projected]
  exact four

end CommitGolfCandidate.OpeningSkewCopy
