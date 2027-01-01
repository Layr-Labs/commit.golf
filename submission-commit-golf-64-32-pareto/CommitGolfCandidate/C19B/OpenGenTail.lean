import CommitGolfCandidate.C19B.OpenGenSizes
import CommitGolfCandidate.C19B.OpenRecords
import CommitGolfCandidate.C19B.OpenFront

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
variable {M : MachineState}
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open GradedTwoPermutation.Sampling P93.Open

/-! The jump back from the frontier generator (word 8828) to R1's length tail (4388..4395),
ending at 4396 in the record loop's state `LiveAt k k f o ln 0`. -/

def lenTail : List Instr :=
  [.ADDI .x2 .x2 7, .SRLI .x2 .x2 3, .ADD .x25 .x1 .x2, .ADDI .x23 .x0 0, .ADDI .x24 .x0 0,
   .ADDI .x5 .x0 0, .LUI .x28 0x20000, .ADD .x28 .x9 .x28]

theorem lenTail_code : covers 4388 lenTail = true := by decide +kernel

/-- Section-B origin and reported length computed by the generator. -/
def gOrg (k f a : Nat) : Nat := 34359738368 + 8*(49*k+3*f+a)
def gLen (k f a l : Nat) : Nat := 8*(49*k+3*f+a) + (572*k+46*(f-a)-8*l+7)/8

theorem t6_3' : (3 : BitVec 6).toNat = 3 := rfl
theorem lui_pairs : (4311744512 : Word) + ((0x20000 : BitVec 20).zeroExtend 32 <<< 12 : BitVec 32).signExtend 64
    = 4848615424 := by decide

theorem jump0R {s : MachineState} {p q : Nat} {off : BitVec 21}
    (pc : At p s) (op : atWord p = some (.JAL .x0 off))
    (dest : tgt p (signExtend21 off).toNat = some q) :
    SegR s 1 0 (fun v => At q v ∧ v = s.setPC (s.pc + signExtend21 off)) :=
  ordR pc op (by simp) (t := execInstrBr s (.JAL .x0 off)) rfl rfl (Nat.le_refl 1)
    ⟨pc_branch pc (signExtend21 off) rfl dest,rfl⟩

theorem gen_live {k : Nat} {gs : List Nat} {f a l P : Nat} {L : List Nat} {s : MachineState} (lim : k ≤ 16777216)
    (pc : At 8810 s) (h : GQ M k gs f a l P L s) (hf : f ≤ 1000) (ha : a ≤ f) (hl : 8*l ≤ 46*(f-a)) :
    SegR s 33 0 (fun v => At 4396 v ∧ v.mem = s.mem ∧ LiveAt k k f (gOrg k f a) (gLen k f a l) 0 v ∧
      v.getReg .x24 = 0) := by
  refine ((sizes_run lim pc h hf ha hl).bind (b := 0) (fun u hu => ?_) : SegR s (24+(1+8)) 0 _)
  obtain ⟨pu,mu,x1,x22,x2,x26,rest⟩ := hu
  have op := (covers_at gen_exit).1
  refine (jump0R (q := 4388) pu op (by decide +kernel)).bind (b := 0) (fun t ht => ?_)
  obtain ⟨pt,et⟩ := ht
  have ok : linearOK t lenTail := by
    simp only [lenTail,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  apply (straightR pt lenTail_code ok).imp
  rintro _ ⟨pv,rfl⟩
  have g : ∀ r, t.getReg r = u.getReg r := by
    intro r; rw [et, MachineState.getReg_setPC]
  have tm : t.mem = u.mem := by
    rw [et, mem_setPC']
  have keep : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x22 → r ≠ .x26 → t.getReg r = s.getReg r :=
    fun r a1 a2 a3 a4 a5 a6 => (g r).trans (rest r a1 a2 a3 a4 a5 a6)
  have i7 : signExtend12 (7 : BitVec 12) = w 7 := offset_of_small (by decide)
  have i0 : signExtend12 (0 : BitVec 12) = w 0 := offset_of_small (by decide)
  have x0 : t.getReg .x0 = w 0 := rfl
  have nk : ∀ r, r ≠ .x2 → r ≠ .x25 → r ≠ .x23 → r ≠ .x24 → r ≠ .x5 → r ≠ .x28 →
      (seq t lenTail).getReg r = t.getReg r := by
    intro r a1 a2 a3 a4 a5 a6
    simp only [lenTail,seq,List.foldl_cons,List.foldl_nil,nADD _ _ _ _ r,nSUB _ _ _ _ r,
      nSRLI _ _ _ r,nADDI _ _ _ r,nLUI _ _ r,a1,a2,a3,a4,a5,a6,ne_eq,not_false_eq_true]
  have mem : (seq t lenTail).mem = s.mem := by
    rw [← mu,← tm]; simp only [lenTail,seq,List.foldl_cons,List.foldl_nil,execInstrBr,mem_setPC',mem_setReg']
  refine ⟨pv,mem,?_,?_⟩
  rotate_left
  · simp (disch := decide) only [lenTail,seq,List.foldl_cons,List.foldl_nil,rADDI,nADDI,rLUI,nLUI,
      rADD,nADD,rSRLI,nSRLI]
    rw [x0,i0]; rfl
  have base := h.toBase
  have ks : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x22 → r ≠ .x26 → r ≠ .x25 → r ≠ .x23 →
      r ≠ .x24 → r ≠ .x5 → r ≠ .x28 → (seq t lenTail).getReg r = s.getReg r := by
    intro r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact (nk r a2 a7 a8 a9 a10 a11).trans (keep r a1 a2 a3 a4 a5 a6)
  constructor
  · intro j lt
    unfold MachineState.getMem; rw [mem]; exact base.loaded j lt
  · simp (disch := decide) only [lenTail,seq,List.foldl_cons,List.foldl_nil,rADDI,nADDI,rLUI,nLUI,
      rADD,nADD,rSRLI,nSRLI]
    rw [x0,i0]; decide
  · rw [ks .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact base.trap
  · rw [ks .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact base.size
  · rw [ks .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact base.start
  · rw [ks .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact h.begin
  · rw [ks .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact h.endPtr
  · simp (disch := decide) only [lenTail,seq,List.foldl_cons,List.foldl_nil,rADDI,nADDI,rLUI,nLUI,
      rADD,nADD,rSRLI,nSRLI]
    rw [g,g,x1,x2,i7,add_w,t6_3',shr_w _ _ (by omega),add_w]
    exact congrArg w (by unfold gLen; norm_num)
  · simp (disch := decide) only [lenTail,seq,List.foldl_cons,List.foldl_nil,rADDI,nADDI,rLUI,nLUI,
      rADD,nADD,rSRLI,nSRLI]
    rw [g,rest .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),base.trap]
    exact lui_pairs
  · rw [ks .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]; exact base.out
  · rw [nk .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),g,x22]
    exact congrArg w (by unfold gOrg; omega)
  · simp (disch := decide) only [lenTail,seq,List.foldl_cons,List.foldl_nil,rADDI,nADDI,rLUI,nLUI,
      rADD,nADD,rSRLI,nSRLI]
    rw [x0,i0]; decide

end C19B.Op
