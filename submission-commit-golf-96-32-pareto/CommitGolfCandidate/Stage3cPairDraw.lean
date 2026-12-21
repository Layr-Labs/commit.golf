import CommitGolfCandidate.Stage3cCode
import CommitGolfCandidate.Execution

namespace CommitGolfCandidate.Chained.BinaryMachine
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option Elab.async false

/-- One private draw is 43 bytes (344 bits), seven cycles. The name is historical. -/
abbrev Draw48 := BitVec 344
def draw48 : OracleComp World Draw48 :=
  liftM ($ᵗ Draw48 : ProbComp Draw48)

theorem fetch_word {s : MachineState} {i : Nat} (ip : s.pc = pcAt i)
    (small : i < 10529) {w : BitVec 32} (atWord : commitImage.code[i]? = some w) :
    fetch commitImage s = decodeInstruction w := by
  have bound : 4096 + 4*i < 2^64 := by omega
  simp only [fetch, ip, pcAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  rw [if_pos (by constructor <;> omega)]
  simpa only [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 4), atWord]

private theorem packed_at {n : Nat} (p : CommitGolf.ArtifactEncoding.Packed n) (i : Fin n) :
    (CommitGolf.ArtifactEncoding.decode 32 p)[i.val]?=some (p.get 32 i) := by
  simp only [CommitGolf.ArtifactEncoding.decode,List.getElem?_ofFn,dif_pos i.isLt]

def tagStoreEven : Instr := .SW .x10 .x10 20
def tagStoreOdd : Instr := .SW .x10 .x10 44
/-- Clears byte 19 of the even salt slot, so both salts carry a zero byte under the tag. -/
def zeroStore : Instr := .SB .x10 .x0 19
def randomWord (k : Nat) : BitVec 32 :=
  if k%5=0 then 0x73 else if k%5=1 then 0x00a52a23 else if k%5=2 then 0x02a52623
  else if k%5=3 then 0x000509a3 else 0x0c050513

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem random_table : ∀ i : Fin 2560,
    atWord .commit ⟨12+i.val, by have := i.isLt; simp only [words]; omega⟩ = randomWord i.val := by
  decide +kernel

private theorem random_word (k : Nat) (bound : k<2560) :
    commitImage.code[12+k]?=some (randomWord k) := by
  have site := random_table ⟨k,bound⟩
  exact (word_delivered .commit ⟨12+k, by simp only [words]; omega⟩).trans (congrArg some site)

/-- The draw, then the two tag stores, the zero byte and the pointer step. -/
def randomStep (s : MachineState) (w : Draw48) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr (writeBits s (s.getReg .x10) w) tagStoreEven)
    tagStoreOdd) zeroStore) (.ADDI .x10 .x10 192)

private theorem random_call (s : MachineState)
    (fetched : fetch commitImage s = some (.base .ECALL))
    (selector : s.getReg .x5 = 2) (length : s.getReg .x11 = 43)
    (valid : randomArgumentsValid s = true) (fuel : Nat) :
    execute commitImage (fuel+1) s true =
      (do let w ← draw48
          let result ← execute commitImage fuel (writeBits s (s.getReg .x10) w) true
          return result.charge 7 0) := by
  have resize (bits : Nat) (eq : bits = 344) :
      (do let w ← (liftM ($ᵗ BitVec bits : ProbComp (BitVec bits)) : OracleComp World _)
          let result ← execute commitImage fuel (writeBits s (s.getReg .x10) w) true
          return result.charge 7 0) =
      (do let w ← draw48
          let result ← execute commitImage fuel (writeBits s (s.getReg .x10) w) true
          return result.charge 7 0) := by subst bits; rfl
  simp only [execute, fetched, selector, show (2 : Word) ≠ 0 by decide,
    show (2 : Word) ≠ 1 by decide, if_false, valid, length]
  exact resize _ (by rw [length]; rfl)

private theorem store_ok (s : MachineState) (a k : Nat) (addr : s.getReg .x10 = BitVec.ofNat 64 a)
    (aligned : a % 8 = 0) (room : a + 48 ≤ 2^36) (k4 : k % 4 = 0) (kb : k + 4 ≤ 48) :
    memoryArgumentsValid s (.SW .x10 .x10 (BitVec.ofNat 12 k)) = true := by
  change accessValid (s.getReg .x10 + signExtend12 (BitVec.ofNat 12 k)) 4 = true
  have e : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 (a+k) := by
    rw [addr, BitVec.ofNat_add]
    congr 1
    have : k < 48 := by omega
    interval_cases k <;> first | omega | rfl
  rw [e]
  simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a+k < 2^64 by omega)]
  simp only [decide_eq_true_eq, Bool.and_eq_true, show MEMORY_BYTES = 2^36 from rfl]
  omega

private theorem byte_ok (s : MachineState) (a k : Nat) (addr : s.getReg .x10 = BitVec.ofNat 64 a)
    (room : a + 48 ≤ 2^36) (kb : k < 48) :
    memoryArgumentsValid s (.SB .x10 .x0 (BitVec.ofNat 12 k)) = true := by
  change accessValid (s.getReg .x10 + signExtend12 (BitVec.ofNat 12 k)) 1 = true
  have e : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 (a+k) := by
    rw [addr, BitVec.ofNat_add]
    congr 1
    interval_cases k <;> first | omega | rfl
  rw [e]
  simp only [accessValid, rangeValid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a+k < 2^64 by omega)]
  simp only [decide_eq_true_eq, Bool.and_eq_true, show MEMORY_BYTES = 2^36 from rfl, Nat.mod_one]
  exact ⟨by omega, trivial⟩

theorem byte_store_reg (s : MachineState) (k : BitVec 12) (q : Reg) :
    (execInstrBr s (.SB .x10 .x0 k)).getReg q = s.getReg q := rfl

theorem byte_store_pc (s : MachineState) (k : BitVec 12) :
    (execInstrBr s (.SB .x10 .x0 k)).pc = s.pc + 4 := rfl

theorem store_reg (s : MachineState) (r : Reg) (k : BitVec 12) (q : Reg) :
    (execInstrBr s (.SW .x10 r k)).getReg q = s.getReg q := rfl

theorem store_pc (s : MachineState) (r : Reg) (k : BitVec 12) :
    (execInstrBr s (.SW .x10 r k)).pc = s.pc + 4 := rfl

/-- Five fetched machine instructions draw one word, write it in place, store the pair's
tag twice, clear the even salt's byte 19 and advance the destination pointer. -/
theorem execute_pair (s : MachineState) (j fuel a : Nat) (bound : j < 512)
    (ip : s.pc = pcAt (12+5*j)) (selector : s.getReg .x5 = 2)
    (length : s.getReg .x11 = 43) (valid : randomArgumentsValid s = true)
    (addr : s.getReg .x10 = BitVec.ofNat 64 a) (aligned : a % 8 = 0) (room : a + 48 ≤ 2^36) :
    execute commitImage (fuel+5) s true =
      (do let w ← draw48
          let result ← execute commitImage fuel (randomStep s w) true
          return result.charge 11 0) := by
  have f : fetch commitImage s = some (.base .ECALL) := by
    have e := random_word (5*j) (by omega)
    simp only [randomWord, show 5*j%5=0 by omega, if_true] at e
    exact fetch_word ip (by omega) e |>.trans (by rfl)
  rw [show fuel+5 = (fuel+4)+1 by omega, random_call s f selector length valid]
  apply bind_congr
  intro w
  let t := writeBits s (s.getReg .x10) w
  have treg : t.getReg .x10 = BitVec.ofNat 64 a := (writeBits_register _ _ _ _).trans addr
  have tp : t.pc = pcAt (12+(5*j+1)) := by
    change s.pc + 4 = _
    rw [ip]
    simp [pcAt, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have f1 : fetch commitImage t = some (.base tagStoreEven) := by
    have e := random_word (5*j+1) (by omega)
    simp only [randomWord, show (5*j+1)%5=1 by omega] at e
    exact fetch_word tp (by omega) e |>.trans (by rfl)
  let t1 := execInstrBr t tagStoreEven
  have v1 : memoryArgumentsValid t tagStoreEven = true := store_ok t a 20 treg aligned room (by decide) (by decide)
  have t1reg : t1.getReg .x10 = BitVec.ofNat 64 a := (store_reg t .x10 20 .x10).trans treg
  have t1p : t1.pc = pcAt (12+(5*j+2)) := by
    rw [show t1.pc = t.pc + 4 from store_pc t .x10 20, tp]
    simp [pcAt, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have f2 : fetch commitImage t1 = some (.base tagStoreOdd) := by
    have e := random_word (5*j+2) (by omega)
    simp only [randomWord, show (5*j+2)%5=2 by omega] at e
    exact fetch_word t1p (by omega) e |>.trans (by rfl)
  let t2 := execInstrBr t1 tagStoreOdd
  have v2 : memoryArgumentsValid t1 tagStoreOdd = true := store_ok t1 a 44 t1reg aligned room (by decide) (by decide)
  have t2reg : t2.getReg .x10 = BitVec.ofNat 64 a := (store_reg t1 .x10 44 .x10).trans t1reg
  have t2p : t2.pc = pcAt (12+(5*j+3)) := by
    rw [show t2.pc = t1.pc + 4 from store_pc t1 .x10 44, t1p]
    simp [pcAt, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have f3 : fetch commitImage t2 = some (.base zeroStore) := by
    have e := random_word (5*j+3) (by omega)
    simp only [randomWord, show (5*j+3)%5=3 by omega] at e
    exact fetch_word t2p (by omega) e |>.trans (by rfl)
  let t3 := execInstrBr t2 zeroStore
  have v3 : memoryArgumentsValid t2 zeroStore = true := byte_ok t2 a 19 t2reg room (by decide)
  have t3p : t3.pc = pcAt (12+(5*j+4)) := by
    rw [show t3.pc = t2.pc + 4 from byte_store_pc t2 19, t2p]
    simp [pcAt, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have f4 : fetch commitImage t3 = some (.base (.ADDI .x10 .x10 192)) := by
    have e := random_word (5*j+4) (by omega)
    simp only [randomWord, show (5*j+4)%5=4 by omega] at e
    exact fetch_word t3p (by omega) e |>.trans (by rfl)
  rw [show fuel+4 = (fuel+3)+1 by omega,
    execute_ordinary_step commitImage _ _ t1 _ _ f1 (by simp only [ordinaryStep, tagStoreEven] at v1 ⊢; simp only [v1, ↓reduceIte]; rfl),
    show fuel+3 = (fuel+2)+1 by omega,
    execute_ordinary_step commitImage _ _ t2 _ _ f2 (by simp only [ordinaryStep, tagStoreOdd] at v2 ⊢; simp only [v2, ↓reduceIte]; rfl),
    show fuel+2 = (fuel+1)+1 by omega,
    execute_ordinary_step commitImage _ _ t3 _ _ f3 (by simp only [ordinaryStep, zeroStore] at v3 ⊢; simp only [v3, ↓reduceIte]; rfl),
    execute_ordinary_step commitImage _ _ _ _ _ f4 (show ordinaryStep t3 _ = some (randomStep s w) by rfl)]
  simp [Execution.charge, instructionCycles, tagStoreEven, tagStoreOdd, zeroStore, bind_assoc, ← Nat.add_assoc]

end CommitGolfCandidate.Chained.BinaryMachine
