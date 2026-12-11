import CommitGolfCandidate.BankFront
namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64 TwoPermutationPrototype.Sampling OracleComp
open QOpening (OpeningLayout trapdoorBase proofBase nonceBase indicesBase)
open TwoPermutationPrototype.RV64
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
attribute [local simp] QOpening.getReg_setReg MachineState.getReg_setPC

/-! Included address, data and straight-line execution facts. -/
/-- Word index of the level-`j` group holding position `x`. -/
def grpWord (j x : Nat) : Nat := (trapdoorBase + pentaGroupBase j + 40)/8 + 46*(x/5^(j+1))

theorem grp_word_address (j x : Nat) (hj : j < 7) :
    8*grpWord j x = trapdoorBase+pentaGroupBase j+40+368*(x/5^(j+1)) := by
  have a := group_aligned j (by omega)
  have tb : trapdoorBase = 4294971424 := rfl
  unfold grpWord; omega

theorem view_of_mem {a b : MachineState} (same : a.mem = b.mem) : memoryView a = memoryView b := by
  funext w
  simp only [memoryView, MachineState.getMem, same]

theorem view_get (s : MachineState) (w : Nat) : s.getMem (BitVec.ofNat 64 (8*w)) = memoryView s w := rfl

/-! ### One record -/

/-- Registers and the input frame at a record boundary. -/
theorem run_ld (state : MachineState) (rd rs : Reg) (imm : BitVec 12) (index : Nat)
    (code : program[index]? = some (.LD rd rs imm)) (pc : state.pc = BitVec.ofNat 64 (4096+4*index))
    (A : Nat) (addr : state.getReg rs + signExtend12 imm = BitVec.ofNat 64 A) (al : A % 8 = 0)
    (bound : A + 8 ≤ MEMORY_BYTES) (nz : rd ≠ .x0) :
    Runs state (execInstrBr state (.LD rd rs imm)) 1 1 ∧
      (execInstrBr state (.LD rd rs imm)).getReg rd = state.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → (execInstrBr state (.LD rd rs imm)).getReg r = state.getReg r) ∧
      (execInstrBr state (.LD rd rs imm)).mem = state.mem ∧
      (execInstrBr state (.LD rd rs imm)).pc = BitVec.ofNat 64 (4096+4*(index+1)) := by
  have valid : memoryArgumentsValid state (.LD rd rs imm) = true := by
    simp only [memoryArgumentsValid, memAccess, addr]
    exact QOpening.aligned_access _ al bound
  refine ⟨runs_one state _ index code pc rfl valid, ?_, ?_, mem_set_reg _ _ _, ?_⟩
  · simp [execInstrBr, addr, nz]
  · intro r a; simp [execInstrBr, Ne.symm a]
  · exact (straight_pc state _ rfl).trans (pc_next _ _ pc)



def fpre (k : Nat) (s : MachineState) : MachineState := (fpreCode k).foldl execInstrBr s

theorem fpre_mem (k : Nat) (s : MachineState) : (fpre k s).mem = s.mem := by
  unfold fpre fpreCode
  split_ifs <;> rfl

theorem fpre_ok (s : MachineState) (x TW k : Nat) (hk : k < 7) (hx : x < LENGTH) (a : RFwd x TW k s) :
    Runs s (fpre k s) (fpreCode k).length (cost (fpreCode k)) ∧
    (fpre k s).pc = BitVec.ofNat 64 (4096+4*(fPC k+(fpreCode k).length)) ∧
    (fpre k s).getReg .x10 = wordAddress (grpWord k x) ∧
    (fpre k s).getReg .x24 = wordAddress (hiRow x) ∧
    (fpre k s).getReg .x25 = wordAddress (loRow x) ∧
    ∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x24 → r ≠ .x25 → (fpre k s).getReg r = s.getReg r := by
  let imm := BitVec.ofNat 12 (8*k)
  have ext : signExtend12 imm = wordAddress k := by unfold imm; interval_cases k <;> decide
  have room : MEMORY_BYTES = 68719476736 := rfl
  have hL : LENGTH = 16777216 := rfl
  have one : 8*(hiRow x+k)+8 ≤ MEMORY_BYTES := by unfold hiRow; omega
  obtain ⟨run₁, pc₁, p, q, m₁, keep₁⟩ := via_head s x TW k hk hx a
  obtain ⟨_, hc, lc, ac, _, _⟩ := accesses
  obtain ⟨run₂, v₂, keep₂, m₂, pc₂⟩ := run_ld (viaHead k s) .x10 .x24 imm (midPC k) (hc k hk) pc₁
    (8*(hiRow x+k)) (by rw [p,ext, ← wordAddress_add]; rfl) (by omega) one (by decide)
  generalize h₂ : execInstrBr (viaHead k s) (.LD .x10 .x24 imm) = t at run₂ v₂ keep₂ m₂ pc₂
  have high : t.getReg .x10 = BitVec.ofNat 64 (Banks.upper (x/3125) k) := by
    rw [v₂, view_get, view_of_mem m₁, a.tabs.high x k hx hk]
  have first : t.getReg .x24 = wordAddress (hiRow x) := (keep₂ _ (by decide)).trans p
  have second : t.getReg .x25 = wordAddress (loRow x) := (keep₂ _ (by decide)).trans q
  have keep (r : Reg) (b : r ≠ .x10) (c : r ≠ .x24) (d : r ≠ .x25) :
      t.getReg r = s.getReg r := (keep₂ r b).trans (keep₁ r c d)
  have key := bank_identity x k hk
  rw [← grp_word_address k x hk] at key
  by_cases small : k < 4
  · have two : 8*(loRow x+k)+8 ≤ MEMORY_BYTES := by unfold loRow; omega
    obtain ⟨run₃, v₃, keep₃, _, pc₃⟩ := run_ld t .x6 .x25 imm (midPC k+1) (lc k small) pc₂
      (8*(loRow x+k)) (by rw [second,ext, ← wordAddress_add]; rfl) (by omega) two (by decide)
    generalize h₃ : execInstrBr t (.LD .x6 .x25 imm) = u at run₃ v₃ keep₃ pc₃
    have low : u.getReg .x6 = BitVec.ofNat 64 (Banks.lower (x%3125) k) := by
      rw [v₃, view_get, view_of_mem m₂, view_of_mem m₁, a.tabs.low x k small]
    have run₄ := runs_one u _ _ (ac k small) pc₃ rfl rfl
    have shape : fpre k s = execInstrBr u (.ADD .x10 .x10 .x6) := by
      rw [← h₃, ← h₂, fpre, fpreCode, if_pos small, List.foldl_append, List.foldl_append]
      rfl
    rw [shape]
    refine ⟨(run₁.trans (run₂.trans (run₃.trans run₄))).cast ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [fpreCode, headCode, small]
    · simp [cost, fpreCode, headCode, small, instructionCycles, List.sum_append, Nat.add_assoc]
    · rw [straight_pc _ _ rfl, pc_next _ _ pc₃]
      unfold midPC headCode
      simp only [fpreCode, if_pos small, List.length_append, List.length_cons, List.length_nil]
      congr 2
    · rw [if_pos small] at key
      simp only [execInstrBr, MachineState.getReg_setPC, QOpening.getReg_setReg]
      simp [keep₃ .x10 (by decide), high, low, ← BitVec.ofNat_add, key, wordAddress]
    · simp [execInstrBr, keep₃ .x24 (by decide), first]
    · simp [execInstrBr, keep₃ .x25 (by decide), second]
    · intro r hr b c d
      simp [execInstrBr, Ne.symm b, keep₃ r hr, keep r b c d]
  · have shape : fpre k s = t := by
      rw [← h₂, fpre, fpreCode, if_neg small, List.foldl_append, List.foldl_append]; rfl
    rw [shape]
    refine ⟨(run₁.trans run₂).cast ?_ ?_, ?_, ?_, first, second, fun r _ => keep r⟩
    · simp [fpreCode, headCode, small]
    · simp [cost, fpreCode, headCode, small, instructionCycles, List.sum_append]
    · rw [pc₂]
      simp [midPC, fpreCode, headCode, small, Nat.add_assoc]
    · rw [if_neg small, Nat.add_zero] at key
      rw [high, key]; rfl
end TwoPermutationPrototype.QuadOpening
