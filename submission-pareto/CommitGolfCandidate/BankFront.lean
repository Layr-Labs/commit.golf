import CommitGolfCandidate.BankWords
namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling OracleComp
open QOpening (OpeningLayout trapdoorBase proofBase nonceBase indicesBase)
open TwoPermutationPrototype.RV64
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
attribute [local simp] QOpening.getReg_setReg MachineState.getReg_setPC
def fPC : Nat → Nat
 | 0 => 42
 | k+1 => fPC k + (fpreCode k).length + 1 + 1

def fSteps : Nat → Nat → Nat
 | 0, _ => 0
 | n+1, k => (fpreCode k).length+2+fSteps n (k+1)

def fCycles : Nat → Nat → Nat
 | 0, _ => 0
 | n+1, k => cost (fpreCode k)+9+fCycles n (k+1)

theorem forward_bill : fSteps 7 0 = 35 ∧ fCycles 7 0 = 90 ∧ fPC 7 = 77 := by decide +kernel

def headCode (k : Nat) : List Instr := if k = 0 then pointers else []
def midPC (k : Nat) := fPC k + (headCode k).length

set_option maxRecDepth 100000 in
theorem accesses :
    (∀ k < 7, CodeAt (fPC k) (headCode k)) ∧
    (∀ k < 7, program[midPC k]? = some (.LD .x10 .x24 (BitVec.ofNat 12 (8*k)))) ∧
    (∀ k < 4, program[midPC k + 1]? = some (.LD .x6 .x25 (BitVec.ofNat 12 (8*k)))) ∧
    (∀ k < 4, program[midPC k + 1 + 1]? = some (.ADD .x10 .x10 .x6)) ∧
    (∀ k < 7, program[fPC k + (fpreCode k).length]? = some .ECALL) ∧
    (∀ k < 7, CodeAt (fPC k + (fpreCode k).length + 1) [.ADDI .x12 .x12 200]) := by
  decide +kernel

structure RFwd (x TW k : Nat) (s : MachineState) : Prop where
  pc : s.pc = BitVec.ofNat 64 (4096+4*fPC k)
  x6 : k = 0 → s.getReg .x6 = BitVec.ofNat 64 x
  x12 : s.getReg .x12 = wordAddress (TW+25*k)
  sel : s.getReg .x5 = 0
  size : s.getReg .x11 = 200
  prim : s.getReg .x13 = 1
  five : s.getReg .x19 = BitVec.ofNat 64 5
  width : s.getReg .x23 = BitVec.ofNat 64 368
  bases : ∀ j < 7, s.getReg (recBase j) = BitVec.ofNat 64 (bankBase j)
  upper : 0 < k → s.getReg .x24 = wordAddress (hiRow x)
  lower : 0 < k → s.getReg .x25 = wordAddress (loRow x)
  tabs : Tables s
  space : TW + 175 ≤ 8589879140

def viaHead (k : Nat) (s : MachineState) := (headCode k).foldl execInstrBr s

private theorem scale_high (x : Nat) (hx : x < LENGTH) :
    (BitVec.ofNat 64 (x/3125) <<< (6 : Nat)) + BitVec.ofNat 64 68719033120 =
      wordAddress (hiRow x) := by
  change x < 16777216 at hx
  unfold wordAddress hiRow
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, word_lt _ (by omega), word_lt _ (by omega),
    word_lt _ (by omega), Nat.shiftLeft_eq]
  omega

private theorem scale_low (x : Nat) :
    (BitVec.ofNat 64 (x%3125) <<< (5 : Nat)) + BitVec.ofNat 64 68719376736 =
      wordAddress (loRow x) := by
  unfold wordAddress loRow
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, word_lt _ (by omega), word_lt _ (by omega),
    word_lt _ (by omega), Nat.shiftLeft_eq]
  omega

theorem via_head (s : MachineState) (x TW k : Nat) (hk : k < 7) (hx : x < LENGTH) (a : RFwd x TW k s) :
    Runs s (viaHead k s) (headCode k).length (cost (headCode k)) ∧
    (viaHead k s).pc = BitVec.ofNat 64 (4096+4*midPC k) ∧
    (viaHead k s).getReg .x24 = wordAddress (hiRow x) ∧
    (viaHead k s).getReg .x25 = wordAddress (loRow x) ∧
    (viaHead k s).mem = s.mem ∧
    ∀ r, r ≠ .x24 → r ≠ .x25 → (viaHead k s).getReg r = s.getReg r := by
  have pure : (headCode k).all pureOp = true := by unfold headCode; split <;> rfl
  refine ⟨runs_pure _ _ _ (accesses.1 k hk) a.pc pure, ?_, ?_, ?_, pure_mem _ _ pure, ?_⟩
  · rw [viaHead, pure_pc _ _ pure, a.pc, pc_offset]; rfl
  · by_cases z : k=0
    · have hL : LENGTH = 16777216 := rfl
      have q : rv64_divu (BitVec.ofNat 64 x) (BitVec.ofNat 64 3125) = BitVec.ofNat 64 (x/3125) := by
        unfold rv64_divu
        rw [if_neg (by decide)]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv, word_lt x (by omega), word_lt 3125 (by decide), word_lt _ (by omega)]
      have b : s.getReg .x2 = BitVec.ofNat 64 68719033120 := a.bases 0 (by decide)
      have d : s.getReg .x4 = BitVec.ofNat 64 3125 := a.bases 2 (by decide)
      simp [viaHead, headCode, z, pointers, execInstrBr, a.x6 z, b, d, q]
      exact scale_high x hx
    · simpa [viaHead, headCode, z] using a.upper (by omega)
  · by_cases z : k=0
    · have hL : LENGTH = 16777216 := rfl
      have q : rv64_remu (BitVec.ofNat 64 x) (BitVec.ofNat 64 3125) = BitVec.ofNat 64 (x%3125) := by
        unfold rv64_remu
        rw [if_neg (by decide)]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_umod, word_lt x (by omega), word_lt 3125 (by decide), word_lt _ (by omega)]
      have b : s.getReg .x3 = BitVec.ofNat 64 68719376736 := a.bases 1 (by decide)
      have d : s.getReg .x4 = BitVec.ofNat 64 3125 := a.bases 2 (by decide)
      simp [viaHead, headCode, z, pointers, execInstrBr, a.x6 z, b, d, q]
      exact scale_low x
    · simpa [viaHead, headCode, z] using a.lower (by omega)
  · intro r hr ht
    by_cases z : k=0 <;> simp [viaHead, headCode, z, pointers, execInstrBr, Ne.symm hr, Ne.symm ht]
end TwoPermutationPrototype.QuadOpening
