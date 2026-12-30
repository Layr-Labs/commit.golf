import CommitGolfCandidate.S10Schedule
set_option Elab.async false
namespace CommitGolfCandidate.S10
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 3000000
set_option maxRecDepth 40000
attribute [local simp] rowQuotient
attribute [local irreducible] clear13Mask holeBase topBase
/-- For i = 6m + r, the product is m*2^28 + (2m + 44739243r).
The residual term selects the six hole rows 0, 1, 2, 4, 5, 6. -/
private theorem indexProduct (i : Nat) (bi : i < 16777216) :
    i*44739243 / 134217728 = i/3 ∧
    i*44739243 / 524288 / 64 % 8 = i%6 + i%6/3 := by
  have residues : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
  have tags : i*44739243 / 524288 / 64 = 8*(i/6) + (i%6 + i%6/3) := by
    rcases residues with h | h | h | h | h | h <;> omega
  exact ⟨by omega, by rw [tags]; omega⟩

/-- Keep the multiplier symbolic while simplifying the address program.
    The byte-level proof needs only a range, a quotient, and a residue. -/
private def altFixed (k : Nat) (tile : Nat) : NRegs
  | .x1=>some tableBase | .x2=>some (tableBase+8192)
  | .x3=>some 8128
  | .x4=>some k
  | .x5=>some clear13Mask
  | .x10=>some 92 | .x11=>some topBase | .x13=>some (Machine.indexBase+512*tile)
  | .x16=>some holeBase | _=>none
private def altRowQuotient (rq i q : Nat) :=
  if q≤3 then rq else if q≤10 then 8192*(i/3/128) else i/3/128/128
private def altLocals (rq i q : Nat) : NRegs
  | .x8=>if q=1 then some i else none
  | .x28=>if 1≤q then some (altRowQuotient rq i q) else none
  | .x21=>if q=1 ∨ q=2 then some (92*i) else
      if 4≤q ∧ q<12 then some (high i (q-3)) else none
  | .x22=>if q=1 ∨ q=2 then some (holeBase+16*holeTag i) else none
  | .x14=>if 3≤q ∧ q<12 ∧ part (q-3)≠0 then some (pointer i (q-3)) else none
  | .x18=>if 11≤q ∧ q<17 then some (topBase+64*(i/1536)) else none
  | _=>none
private def altEnv (k rq : Nat) (tile i q : Nat) : NRegs :=
  fun r => (altLocals rq i q r).or (altFixed k tile r)

private def altFieldFacts (k rq : Nat) (tile l i q : Nat) : Prop :=
  let x:=reads (64*tile+l) i
  let pre:=altEnv k rq tile i q
  let ops:=addressOps l q
  let out:=finalRegs x pre ops
  okList x pre ops ∧ out .x12=some (logicalSource i q) ∧
    ∀ r n,altLocals rq i (q+1) r=some n → out r=some n

private theorem startRecord (k rq : Nat) (t l i : Nat) (_bt : t<2) (bl : l<64) (_bi : i<16777216)
    (room : i*k < 18446744073709551616)
    (quot : i*k / 2097152 = rq)
    (tag : rq / 16 % 8 = holeTag i) :
    altFieldFacts k rq t l i 0 := by
  have short : 8*l < 2048 := by omega
  have base : 7650414624+512*t+8*l=7650414624+8*(64*t+l) := by omega
  have slot (v : Nat) : 16*v=8*(2*v) := by omega
  refine ⟨?_,?_,?_⟩
  · simp [addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, altEnv, altFixed, altLocals, altRowQuotient, reads, topSlot, holeIdx, holeTag, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase, quot, tag]
    exact ⟨⟨short, base⟩, room, slot _⟩
  · simp [addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, altEnv, altFixed, altLocals, altRowQuotient, reads, topSlot, holeIdx, holeTag, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase, quot, tag] <;> rw [Nat.mul_comm i 92]
  · intro r n hr;cases r <;> simp [altLocals, altRowQuotient, part] at hr <;> subst n <;> simp [addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, altEnv, altFixed, altLocals, altRowQuotient, reads, topSlot, holeIdx, holeTag, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase, quot, tag] <;> rw [Nat.mul_comm i 92]

theorem facts0 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 0 := by
  have h:=indexProduct i bi
  have room : i*44739243 < 18446744073709551616 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right bi (by decide : 0 < 44739243)) (by decide)
  have tag : (i*44739243/2097152) / 16 % 8 = holeTag i := by
    have eq1 : 2097152 * 16 = 524288 * 64 := by decide
    rw [Nat.div_div_eq_div_mul, eq1, ← Nat.div_div_eq_div_mul]
    exact h.2
  exact startRecord 44739243 (i*44739243/2097152) t l i bt bl bi room rfl tag

theorem facts1 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 1 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts2 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 2 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

private theorem startGroup0 (k rq : Nat) (t l i : Nat) (_bt : t<2) (_bl : l<64) (bi : i<16777216)
    (qBound : rq < 18446744073709551616)
    (q64 : rq / 64 = i / 3)
    (q8192 : rq / 8192 = i / 3 / 128) :
    altFieldFacts k rq t l i 3 := by
  refine ⟨?_,?_,?_⟩
  · simp [addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, altEnv, altFixed, altLocals, altRowQuotient, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase, qBound, q64, q8192] <;> omega
  · simp [addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, altEnv, altFixed, altLocals, altRowQuotient, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase, q64, q8192] <;> omega
  · intro r n h;cases r <;> simp [altLocals, altRowQuotient, part] at h <;> subst n <;> simp [addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, altEnv, altFixed, altLocals, altRowQuotient, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase, q64, q8192] <;> omega

theorem facts3 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 3 := by
  have room : i*44739243 < 18446744073709551616 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right bi (by decide : 0 < 44739243)) (by decide)
  have qBound : i*44739243/2097152 < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) room
  have q64 : i*44739243/2097152/64 = i/3 := by
    rw [Nat.div_div_eq_div_mul]; exact (indexProduct i bi).1
  have q8192 : i*44739243/2097152/8192 = i/3/128 := by
    have : 2097152 * 8192 = 2097152 * 64 * 128 := by decide
    rw [Nat.div_div_eq_div_mul, this, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, q64]
  exact startGroup0 44739243 (i*44739243/2097152) t l i bt bl bi qBound q64 q8192

theorem facts4 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 4 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts5 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 5 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts6 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 6 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts7 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 7 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts8 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 8 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts9 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 9 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts10 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 10 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts11 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 11 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts12 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 12 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts13 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 13 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts14 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 14 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts15 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 15 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem facts16 (t l i : Nat) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i 16 := by
  refine ⟨?_,?_,?_⟩
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · simp [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega
  · intro r n h;cases r <;> simp_all [fieldFacts, addressOps, okList, Op.ok, Op.inputs, Op.dest, Op.put, Op.val, finalRegs, number, env, fixed, locals, reads, topSlot, holeIdx, holeTag, virtualSlot, holeSlot, tableRow, blockIndex, group, part, high, pointer, logicalSource, tableBase, tdBase, Machine.indexBase, rowBase] <;> omega

theorem allFacts {q t l i : Nat} (bq : q<17) (bt : t<2) (bl : l<64) (bi : i<16777216) :
    fieldFacts t l i q := by
  let j : Fin 17:=⟨q,bq⟩
  change fieldFacts t l i j.val
  clear_value j
  fin_cases j
  · exact facts0 _ _ _ bt bl bi
  · exact facts1 _ _ _ bt bl bi
  · exact facts2 _ _ _ bt bl bi
  · exact facts3 _ _ _ bt bl bi
  · exact facts4 _ _ _ bt bl bi
  · exact facts5 _ _ _ bt bl bi
  · exact facts6 _ _ _ bt bl bi
  · exact facts7 _ _ _ bt bl bi
  · exact facts8 _ _ _ bt bl bi
  · exact facts9 _ _ _ bt bl bi
  · exact facts10 _ _ _ bt bl bi
  · exact facts11 _ _ _ bt bl bi
  · exact facts12 _ _ _ bt bl bi
  · exact facts13 _ _ _ bt bl bi
  · exact facts14 _ _ _ bt bl bi
  · exact facts15 _ _ _ bt bl bi
  · exact facts16 _ _ _ bt bl bi
end CommitGolfCandidate.S10
