import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Execution
import CommitGolfCandidate.Stage3cTagStore

namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option Elab.async false

/-- One private draw is 40 bytes, five query-words, six cycles. -/
abbrev Draw40 := BitVec 320
def draw40 : OracleComp World Draw40 :=
  liftM ($ᵗ Draw40 : ProbComp Draw40)

theorem fetch_word {s : MachineState} {i : Nat} (ip : s.pc = pcAt i)
    (small : i < 12961) {w : BitVec 32} (atWord : commitImage.code[i]? = some w) :
    fetch commitImage s = decodeInstruction w := by
  have bound : 4096 + 4*i < 2^64 := by omega
  simp only [fetch, ip, pcAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  rw [if_pos (by constructor <;> omega)]
  simpa only [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 4), atWord]

private theorem packed_at {n : Nat} (p : CommitGolf.ArtifactEncoding.Packed n) (i : Fin n) :
    (CommitGolf.ArtifactEncoding.decode 32 p)[i.val]?=some (p.get 32 i) := by
  simp only [CommitGolf.ArtifactEncoding.decode,List.getElem?_ofFn,dif_pos i.isLt]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem random_table : ∀ i : Fin 4096,
    atWord .commit ⟨12+i.val, by have := i.isLt; simp only [words]; omega⟩ =
      if i.val%4=0 then (0x73 : BitVec 32) else if i.val%4=1 then 0x01e50fb3
      else if i.val%4=2 then 0x01f53823 else 0x0b850513 := by decide +kernel

private theorem random_word (k : Nat) (bound : k<4096) :
    commitImage.code[12+k]?=some (if k%4=0 then 0x73 else if k%4=1 then 0x01e50fb3
      else if k%4=2 then 0x01f53823 else 0x0b850513) := by
  have site := random_table ⟨k,bound⟩
  exact (word_delivered .commit ⟨12+k, by simp only [words]; omega⟩).trans (congrArg some site)

private theorem random_call (s : MachineState)
    (fetched : fetch commitImage s = some (.base .ECALL))
    (selector : s.getReg .x5 = 2) (length : s.getReg .x11 = 40)
    (valid : randomArgumentsValid s = true) (fuel : Nat) :
    execute commitImage (fuel+1) s true =
      (do let w ← draw40
          let result ← execute commitImage fuel (writeBits s (s.getReg .x10) w) true
          return result.charge 6 0) := by
  have resize (bits : Nat) (eq : bits = 320) :
      (do let w ← (liftM ($ᵗ BitVec bits : ProbComp (BitVec bits)) : OracleComp World _)
          let result ← execute commitImage fuel (writeBits s (s.getReg .x10) w) true
          return result.charge 6 0) =
      (do let w ← draw40
          let result ← execute commitImage fuel (writeBits s (s.getReg .x10) w) true
          return result.charge 6 0) := by subst bits; rfl
  simp only [execute, fetched, selector, show (2 : Word) ≠ 0 by decide,
    show (2 : Word) ≠ 1 by decide, if_false, valid, length]
  exact resize _ (by rw [length]; rfl)

/-- The single 8-byte offset draw. -/
theorem offset_call (s : MachineState)
    (fetched : fetch commitImage s = some (.base .ECALL))
    (selector : s.getReg .x5 = 2) (length : s.getReg .x11 = 8)
    (valid : randomArgumentsValid s = true) (fuel : Nat) :
    execute commitImage (fuel+1) s true =
      (do let g ← Late.drawOffset
          let result ← execute commitImage fuel (writeBits s (s.getReg .x10) g) true
          return result.charge 2 0) := by
  have resize (bits : Nat) (eq : bits = 64) :
      (do let w ← (liftM ($ᵗ BitVec bits : ProbComp (BitVec bits)) : OracleComp World _)
          let result ← execute commitImage fuel (writeBits s (s.getReg .x10) w) true
          return result.charge 2 0) =
      (do let g ← Late.drawOffset
          let result ← execute commitImage fuel (writeBits s (s.getReg .x10) g) true
          return result.charge 2 0) := by subst bits; rfl
  simp only [execute, fetched, selector, show (2 : Word) ≠ 0 by decide,
    show (2 : Word) ≠ 1 by decide, if_false, valid, length]
  exact resize _ (by rw [length]; rfl)

/-- Four fetched machine instructions draw one word, write it in place, store the pair's
tag over its middle doubleword and advance the destination pointer. -/
theorem execute_pair (s : MachineState) (j fuel A : Nat) (bound : j < 1024)
    (ip : s.pc = pcAt (12+4*j)) (selector : s.getReg .x5 = 2)
    (length : s.getReg .x11 = 40) (valid : randomArgumentsValid s = true)
    (dest : s.getReg .x10 = BitVec.ofNat 64 A) (al : A%8=0) (fit : A+40 ≤ MEMORY_BYTES) :
    execute commitImage (fuel+4) s true =
      (do let w ← draw40
          let result ← execute commitImage fuel (honestStep s w) true
          return result.charge 9 0) := by
  have f : fetch commitImage s = some (.base .ECALL) := by
    have e := random_word (4*j) (by omega)
    rw [if_pos (by omega)] at e
    exact fetch_word ip (by omega) e |>.trans (by rfl)
  rw [show fuel+4 = (fuel+3)+1 by omega, random_call s f selector length valid]
  apply bind_congr
  intro w
  let t := writeBits s (s.getReg .x10) w
  let u := execInstrBr t (.ADD .x31 .x10 .x30)
  let v := execInstrBr u (.SD .x10 .x31 16)
  have tp : t.pc = pcAt (12+(4*j+1)) :=
    (congrArg (·+4) ip).trans ((pc_succ _).trans (congrArg pcAt (by omega)))
  have up : u.pc = pcAt (12+(4*j+2)) :=
    (congrArg (·+4) tp).trans ((pc_succ _).trans (congrArg pcAt (by omega)))
  have vp : v.pc = pcAt (12+(4*j+3)) :=
    (congrArg (·+4) up).trans ((pc_succ _).trans (congrArg pcAt (by omega)))
  have f1 : fetch commitImage t = some (.base (.ADD .x31 .x10 .x30)) := by
    have e := random_word (4*j+1) (by omega)
    rw [if_neg (by omega), if_pos (by omega)] at e
    exact fetch_word tp (by omega) e |>.trans (by rfl)
  have f2 : fetch commitImage u = some (.base (.SD .x10 .x31 16)) := by
    have e := random_word (4*j+2) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)] at e
    exact fetch_word up (by omega) e |>.trans (by rfl)
  have f3 : fetch commitImage v = some (.base (.ADDI .x10 .x10 184)) := by
    have e := random_word (4*j+3) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at e
    exact fetch_word vp (by omega) e |>.trans (by rfl)
  have keep : u.getReg .x10 = s.getReg .x10 := by
    change ((t.setReg .x31 _).setPC _).getReg .x10 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x31 ≠ .x10)]
    exact writeBits_register s _ w .x10
  have ad : u.getReg .x10 + signExtend12 16 = BitVec.ofNat 64 (A+16) := by
    rw [keep, dest, BitVec.ofNat_add]; rfl
  have ok : accessValid (BitVec.ofNat 64 (A+16)) 8 = true := by
    change _ ≤ 2^36 at fit
    have small : A+16 < 2^64 := by omega
    simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    rw [decide_eq_true (show A+16+8 ≤ MEMORY_BYTES by change _ ≤ 2^36; omega),
      decide_eq_true (show (A+16)%8=0 by omega)]; rfl
  have s2 : ordinaryStep u (.base (.SD .x10 .x31 16)) = some v := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, ad, ok, ite_true]
    rfl
  rw [execute_ordinary_step commitImage _ _ u _ _ f1 rfl,
    execute_ordinary_step commitImage _ _ v _ _ f2 s2,
    execute_ordinary_step commitImage _ _ (honestStep s w) _ _ f3 rfl]
  simp [Execution.charge, instructionCycles, bind_assoc, ← Nat.add_assoc]

end CommitGolfCandidate.Chained.BinaryMachine
