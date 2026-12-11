import CommitGolfCandidate.QuadOpeningWide

/-! # Copy chunks with a destination offset

The record chains keep `x21` at the record base and fold each field's offset `o` into the store
immediates. These are the chunk lemmas of `QuadOpeningWide` with every `x21` store immediate
shifted by `o`; `x21 + o` plays the role of the destination `T`. -/

namespace TwoPermutationPrototype.QuadOpening
open CommitGolf CommitGolf.Riscv CommitGolfCandidate RiscvZkvm.Rv64
open Wide

theorem dst_off (x : Word) (o X T : Nat) (h : x + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (small : o+X < 2048) :
    x + signExtend12 (BitVec.ofNat 12 (o+X)) = BitVec.ofNat 64 (T+X) := by
  rw [sign12 _ small, BitVec.ofNat_add, ← BitVec.add_assoc, h, ← BitVec.ofNat_add]

def PairsAtO (o : Nat) (word count width load : Nat) : Prop :=
  ∀ k < count, Decodes (word+2*k) (wideLoad width (load+width*k)) ∧
    Decodes (word+2*k+1) (wideStore width (o+(load+width*k)))

instance (o : Nat) (word count width load : Nat) : Decidable (PairsAtO o word count width load) := by
  unfold PairsAtO; infer_instance

def SplitAtO (o : Nat) (word k : Nat) (full : Bool) : Prop :=
  Decodes word (.LD .x31 .x7 (BitVec.ofNat 12 k)) ∧ Decodes (word+1) (.SH .x21 .x31 (BitVec.ofNat 12 (o+k))) ∧
  Decodes (word+2) (.SRLI .x31 .x31 16) ∧ Decodes (word+3) (.SW .x21 .x31 (BitVec.ofNat 12 (o+(k+2)))) ∧
  (full = true → Decodes (word+4) (.SRLI .x31 .x31 32) ∧
    Decodes (word+5) (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6)))))

instance (o : Nat) (word k : Nat) (full : Bool) : Decidable (SplitAtO o word k full) := by
  unfold SplitAtO; infer_instance
def pairStepO (o : Nat) (width load k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr s (wideLoad width (load+width*k))) (wideStore width (o+(load+width*k)))

def pairsRunO (o : Nat) (width load : Nat) : Nat → Nat → MachineState → MachineState
  | _, 0, s => s
  | k, n+1, s => pairsRunO o width load (k+1) n (pairStepO o width load k s)

theorem pair_postO (o : Nat) (width : Nat) (hw : width = 2 ∨ width = 4 ∨ width = 8)
    (load k S T : Nat) (s : MachineState)
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T)
    (immL : load + width*k < 2048) (immO : o + (load + width*k) < 2048)
    (sa : (S+load+width*k) % width = 0) (ta : (T+load+width*k) % width = 0)
    (sf : S+load+width*k+width ≤ MEMORY_BYTES) (tf : T+load+width*k+width ≤ MEMORY_BYTES) :
    memoryArgumentsValid s (wideLoad width (load+width*k)) = true ∧
    memoryArgumentsValid (execInstrBr s (wideLoad width (load+width*k))) (wideStore width (o+(load+width*k))) = true ∧
    PairPost s (pairStepO o width load k s) (S+load+width*k) (T+load+width*k) width := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 (load+width*k)) =
      BitVec.ofNat 64 (S+load+width*k) := by
    rw [sr, sign12 _ immL, ← BitVec.ofNat_add, Nat.add_assoc]
  have dstAddr (u : MachineState) (same : u.getReg .x21 = s.getReg .x21) :
      u.getReg .x21 + signExtend12 (BitVec.ofNat 12 (o+(load+width*k))) = BitVec.ofNat 64 (T+load+width*k) := by
    rw [same, dst_off _ o _ T dr immO, Nat.add_assoc]
  have regs (u : MachineState) (r : Reg) (h : r ≠ .x31) (v : Word) : (u.setReg .x31 v).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  have eight : s.pc + 4 + 4 = s.pc + BitVec.ofNat 64 8 := by rw [BitVec.add_assoc]; rfl
  rcases hw with rfl | rfl | rfl
  · -- halfwords
    simp only [pairStepO, wideLoad, wideStore, show (2 = 8) = False from by decide, show (2 = 4) = False from by decide,
      if_false]
    let a := execInstrBr s (.LHU .x31 .x7 (BitVec.ofNat 12 (load+2*k)))
    have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
    have a21 : a.getReg .x21 = s.getReg .x21 := by
      simp only [a, execInstrBr, MachineState.getReg_setPC]; exact regs _ _ (by decide) _
    have a31 : (a.getReg .x31).truncate 16 = s.getHalfword (BitVec.ofNat 64 (S+load+2*k)) := by
      simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
        MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), zero_truncate]
    obtain ⟨copy, frame⟩ := half_store s (S+load+2*k) (T+load+2*k) sa ta (by omega) (by omega)
    have tMem : (execInstrBr a (.SH .x21 .x31 (BitVec.ofNat 12 (o+(load+2*k))))).mem =
        (s.setHalfword (BitVec.ofNat 64 (T+load+2*k)) (s.getHalfword (BitVec.ofNat 64 (S+load+2*k)))).mem := by
      simp only [execInstrBr, MachineState.setPC, dstAddr a a21, a31]
      unfold MachineState.setHalfword
      simp only [MachineState.setMem, MachineState.getMem, aMem]
    refine ⟨?_, ?_, ⟨?_, ?_, copy_congr_mem tMem copy, fun q other => (getMem_congr tMem q).trans (frame q other)⟩⟩
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [srcAddr]
      exact access_ok _ _ sa (by omega)
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [dstAddr a a21]
      exact access_ok _ _ ta (by omega)
    · simp only [execInstrBr, MachineState.setPC, a]
      exact eight
    · intro r h
      simp only [execInstrBr, MachineState.getReg_setPC, a, reg_setHalfword]
      exact regs _ _ h _
  · -- words
    simp only [pairStepO, wideLoad, wideStore, show (4 = 8) = False from by decide, if_true, if_false]
    let a := execInstrBr s (.LW .x31 .x7 (BitVec.ofNat 12 (load+4*k)))
    have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
    have a21 : a.getReg .x21 = s.getReg .x21 := by
      simp only [a, execInstrBr, MachineState.getReg_setPC]; exact regs _ _ (by decide) _
    have a31 : (a.getReg .x31).truncate 32 = s.getWord32 (BitVec.ofNat 64 (S+load+4*k)) := by
      simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
        MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0), sign_truncate]
    obtain ⟨copy, frame⟩ := word_store s (S+load+4*k) (T+load+4*k) sa ta (by omega) (by omega)
    have tMem : (execInstrBr a (.SW .x21 .x31 (BitVec.ofNat 12 (o+(load+4*k))))).mem =
        (s.setWord32 (BitVec.ofNat 64 (T+load+4*k)) (s.getWord32 (BitVec.ofNat 64 (S+load+4*k)))).mem := by
      simp only [execInstrBr, MachineState.setPC, dstAddr a a21, a31]
      unfold MachineState.setWord32
      simp only [MachineState.setMem, MachineState.getMem, aMem]
    refine ⟨?_, ?_, ⟨?_, ?_, copy_congr_mem tMem copy, fun q other => (getMem_congr tMem q).trans (frame q other)⟩⟩
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [srcAddr]
      exact access_ok _ _ sa (by omega)
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [dstAddr a a21]
      exact access_ok _ _ ta (by omega)
    · simp only [execInstrBr, MachineState.setPC, a]
      exact eight
    · intro r h
      simp only [execInstrBr, MachineState.getReg_setPC, a, reg_setWord32]
      exact regs _ _ h _
  · -- dwords
    simp only [pairStepO, wideLoad, wideStore, if_true]
    let a := execInstrBr s (.LD .x31 .x7 (BitVec.ofNat 12 (load+8*k)))
    have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
    have a21 : a.getReg .x21 = s.getReg .x21 := by
      simp only [a, execInstrBr, MachineState.getReg_setPC]; exact regs _ _ (by decide) _
    have a31 : a.getReg .x31 = s.getMem (BitVec.ofNat 64 (S+load+8*k)) := by
      simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
        MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0)]
    obtain ⟨copy, frame⟩ := dword_store s (S+load+8*k) (T+load+8*k) sa ta (by omega) (by omega)
    have tMem : (execInstrBr a (.SD .x21 .x31 (BitVec.ofNat 12 (o+(load+8*k))))).mem =
        (s.setMem (BitVec.ofNat 64 (T+load+8*k)) (s.getMem (BitVec.ofNat 64 (S+load+8*k)))).mem := by
      simp only [execInstrBr, MachineState.setPC, dstAddr a a21, a31]
      simp only [MachineState.setMem, aMem]
    have alignT : alignToDword (BitVec.ofNat 64 (T+load+8*k)) = BitVec.ofNat 64 (T+load+8*k) := by
      rw [align_eq _ (by omega), ta, Nat.sub_zero]
    refine ⟨?_, ?_, ⟨?_, ?_, copy_congr_mem tMem copy,
      fun q other => (getMem_congr tMem q).trans (frame q (by rwa [alignT] at other))⟩⟩
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [srcAddr]
      exact access_ok _ _ sa (by omega)
    · unfold memoryArgumentsValid
      simp only [memAccess]
      rw [dstAddr a a21]
      exact access_ok _ _ ta (by omega)
    · simp only [execInstrBr, MachineState.setPC, a]
      exact eight
    · intro r h
      simp only [execInstrBr, MachineState.getReg_setPC, a, reg_setMem]
      exact regs _ _ h _

theorem run_pairsO (o : Nat) (width : Nat) (hw : width = 2 ∨ width = 4 ∨ width = 8)
    (word load S T : Nat) (sa : (S+load) % width = 0) (ta : (T+load) % width = 0) :
    ∀ (n j : Nat) (s : MachineState), PairsAtO o word (j+n) width load → word+2*(j+n) ≤ 3524 →
      s.pc = BitVec.ofNat 64 (4096+4*(word+2*j)) →
      s.getReg .x7 = BitVec.ofNat 64 S → s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T →
      o + (load + width*(j+n)) ≤ 2048 →
      S+load+width*(j+n) ≤ T → T+load+width*(j+n) ≤ MEMORY_BYTES →
      RunsOpeningBlock s (pairsRunO o width load j n s) (2*n) ∧
      (pairsRunO o width load j n s).pc = BitVec.ofNat 64 (4096+4*(word+2*(j+n))) ∧
      BlockPost s (pairsRunO o width load j n s) (S+load+width*j) (T+load+width*j) (width*n) := by
  have wpos : 2 ≤ width := by omega
  intro n
  induction n with
  | zero =>
    intro j s _ _ pc _ _ _ _ _
    refine ⟨run_zero s, by simpa [pairsRunO] using pc, ⟨fun r _ => rfl, ⟨fun i h => absurd h (by omega), fun q _ => rfl⟩,
      fun q _ => rfl⟩⟩
  | succ n ih =>
    intro j s code fits pc sr dr immL apart room
    have e3 : width*(j+1) = width*j + width := by rw [Nat.mul_add, Nat.mul_one]
    have e4 : width*(n+1) = width + width*n := by rw [Nat.mul_add, Nat.mul_one]; omega
    have e1 : width*(j+(n+1)) = width*j + width*n + width := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have e2 : width*(j+1+n) = width*j + width*n + width := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have saj : (S+load+width*j) % width = 0 := by rw [Nat.add_mul_mod_self_left]; exact sa
    have taj : (T+load+width*j) % width = 0 := by rw [Nat.add_mul_mod_self_left]; exact ta
    obtain ⟨vl, vs, post⟩ := pair_postO o width hw load j S T s sr dr (by omega) (by omega) saj taj (by omega) (by omega)
    let m := pairStepO o width load j s
    have codeJ := code j (by omega)
    have ranPair : RunsOpeningBlock s m 2 :=
      (run_step s (word+2*j) _ (by omega) pc codeJ.1 (load_kind _ _) vl).next
        (run_step _ (word+2*j+1) _ (by omega) (by
          rw [load_pc, pc, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1)
          codeJ.2 (store_kind _ _) vs)
    have mpc : m.pc = BitVec.ofNat 64 (4096+4*(word+2*(j+1))) := by
      rw [post.pc, pc, ← BitVec.ofNat_add]; congr 1
    have rest := ih (j+1) m (by rw [show j+1+n = j+(n+1) by omega]; exact code) (by omega) mpc
      ((post.regs .x7 (by decide)).trans sr) (by rw [post.regs .x21 (by decide)]; exact dr) (by omega)
      (by omega) (by omega)
    obtain ⟨rRun, rPC, ⟨rRegs, rCopy, rFrame⟩⟩ := rest
    have total : pairsRunO o width load j (n+1) s = pairsRunO o width load (j+1) n m := rfl
    rw [total]
    refine ⟨?_, by rw [rPC]; congr 2; omega, ⟨fun r h => (rRegs r h).trans (post.regs r h), ?_, ?_⟩⟩
    · rw [show 2*(n+1) = 2+2*n by omega]; exact ranPair.next rRun
    · have tail : ByteCopy m (pairsRunO o width load (j+1) n m) (S+load+width*j+width) (T+load+width*j+width)
          (width*n) := by
        rw [show S+load+width*j+width = S+load+width*(j+1) by omega,
          show T+load+width*j+width = T+load+width*(j+1) by omega]
        exact rCopy
      rw [e4]
      exact copy_extend post.bytes tail (by omega) (by unfold MEMORY_BYTES at room; omega)
    · intro q below
      rw [rFrame q (by omega)]
      apply post.frame
      intro same
      have := align_nat (T+load+width*j) (by unfold MEMORY_BYTES at room; omega)
      rw [← same] at this
      omega

def splitPrefixO (o : Nat) (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr s (.LD .x31 .x7 (BitVec.ofNat 12 k)))
    (.SH .x21 .x31 (BitVec.ofNat 12 (o+k)))) (.SRLI .x31 .x31 16)) (.SW .x21 .x31 (BitVec.ofNat 12 (o+(k+2))))

def splitStepO (o : Nat) (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (splitPrefixO o k s) (.SRLI .x31 .x31 32)) (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6))))

private theorem ne_of_nat {a b : Nat} (fa : a < 2^64) (fb : b < 2^64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun same => h (QOpening.nat_address_injective fa fb same)

private theorem below_align (T q : Nat) (fit : T < 2^64) (below : q < T - T % 8) :
    BitVec.ofNat 64 q ≠ alignToDword (BitVec.ofNat 64 T) := by
  intro same
  have := align_nat T fit
  rw [← same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

private theorem word_below {q : Word} {T : Nat} (fit : T < 2^64) (below : q.toNat < T - T % 8) :
    q ≠ alignToDword (BitVec.ofNat 64 T) := by
  intro same
  have := align_nat T fit
  rw [← same] at this
  omega

theorem split_chunkO (o : Nat) (word k S T : Nat) (full : Bool) (s : MachineState) (code : SplitAtO o word k full)
    (fits : word+6 ≤ 3524) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T)
    (immK : o+(k+6) < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k) % 4 = 2)
    (sf : S+k+8 ≤ MEMORY_BYTES) (tfAny : T+k+(if full then 8 else 6) ≤ MEMORY_BYTES) :
    let t := if full then splitStepO o k s else splitPrefixO o k s
    RunsOpeningBlock s t (if full then 6 else 4) ∧
    t.pc = BitVec.ofNat 64 (4096+4*(word+(if full then 6 else 4))) ∧
    BlockPost s t (S+k) (T+k) (if full then 8 else 6) := by
  intro t
  have ram : MEMORY_BYTES < 2^64 := by decide
  have tf : T+k+6 ≤ MEMORY_BYTES := by cases full <;> simp at tfAny <;> omega
  let v := s.getMem (BitVec.ofNat 64 (S+k))
  have regs (u : MachineState) (r : Reg) (h : r ≠ .x31) (x : Word) : (u.setReg .x31 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  -- the six states
  let a := execInstrBr s (.LD .x31 .x7 (BitVec.ofNat 12 k))
  let b := execInstrBr a (.SH .x21 .x31 (BitVec.ofNat 12 (o+k)))
  let c := execInstrBr b (.SRLI .x31 .x31 16)
  let d := execInstrBr c (.SW .x21 .x31 (BitVec.ofNat 12 (o+(k+2))))
  let e := execInstrBr d (.SRLI .x31 .x31 32)
  let f := execInstrBr e (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6))))
  have hd : splitPrefixO o k s = d := rfl
  have hf : splitStepO o k s = f := rfl
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 (S+k) := by
    rw [sr, sign12 _ (by omega), ← BitVec.ofNat_add]
  have dstAddr (u : MachineState) (same : u.getReg .x21 = s.getReg .x21) (X : Nat) (small : o + X < 2048) :
      u.getReg .x21 + signExtend12 (BitVec.ofNat 12 (o+X)) = BitVec.ofNat 64 (T+X) := by
    rw [same]; exact dst_off _ o X T dr small
  have aR (r : Reg) (h : r ≠ .x31) : a.getReg r = s.getReg r := by
    simp only [a, execInstrBr, MachineState.getReg_setPC]; exact regs _ _ h _
  have a31 : a.getReg .x31 = v := by
    simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0)]
    rfl
  have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
  have bR (r : Reg) : b.getReg r = a.getReg r := by
    simp only [b, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]
  have bMem : b.mem = (s.setHalfword (BitVec.ofNat 64 (T+k)) (v.truncate 16)).mem := by
    simp only [b, execInstrBr, MachineState.setPC, dstAddr a (aR .x21 (by decide)) k (by omega), a31]
    unfold MachineState.setHalfword
    simp only [MachineState.setMem, MachineState.getMem, aMem]
  have cR (r : Reg) (h : r ≠ .x31) : c.getReg r = s.getReg r := by
    simp only [c, execInstrBr, MachineState.getReg_setPC]; rw [regs _ _ h, bR, aR r h]
  have c31 : c.getReg .x31 = v >>> 16 := by
    simp only [c, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      bR, a31]
    rfl
  have cMem : c.mem = b.mem := by simp only [c, execInstrBr, MachineState.setPC, mem_setReg']
  have dR (r : Reg) : d.getReg r = c.getReg r := by
    simp only [d, execInstrBr, MachineState.getReg_setPC, reg_setWord32]
  have dMem : d.mem = ((s.setHalfword (BitVec.ofNat 64 (T+k)) (v.truncate 16)).setWord32
      (BitVec.ofNat 64 (T+(k+2))) ((v >>> 16).truncate 32)).mem := by
    simp only [d, execInstrBr, MachineState.setPC, dstAddr c (cR .x21 (by decide)) (k+2) (by omega), c31]
    unfold MachineState.setWord32
    simp only [MachineState.setMem, MachineState.getMem, cMem, bMem]
  have eR (r : Reg) (h : r ≠ .x31) : e.getReg r = s.getReg r := by
    simp only [e, execInstrBr, MachineState.getReg_setPC]; rw [regs _ _ h, dR, cR r h]
  have e31 : e.getReg .x31 = (v >>> 16) >>> 32 := by
    simp only [e, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      dR, c31]
    rfl
  have eMem : e.mem = d.mem := by simp only [e, execInstrBr, MachineState.setPC, mem_setReg']
  have fR (r : Reg) : f.getReg r = e.getReg r := by
    simp only [f, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]
  have fMem : f.mem = (((s.setHalfword (BitVec.ofNat 64 (T+k)) (v.truncate 16)).setWord32
      (BitVec.ofNat 64 (T+(k+2))) ((v >>> 16).truncate 32)).setHalfword
      (BitVec.ofNat 64 (T+(k+6))) (((v >>> 16) >>> 32).truncate 16)).mem := by
    have step : f.mem = (d.setHalfword (BitVec.ofNat 64 (T+(k+6))) (((v >>> 16) >>> 32).truncate 16)).mem := by
      simp only [f, execInstrBr, MachineState.setPC, dstAddr e (eR .x21 (by decide)) (k+6) (by omega), e31]
      unfold MachineState.setHalfword
      simp only [MachineState.setMem, MachineState.getMem, eMem]
    exact step.trans (setHalfword_mem_congr dMem _ _)
  -- pure memory states
  let m1 := s.setHalfword (BitVec.ofNat 64 (T+k)) (v.truncate 16)
  let m2 := m1.setWord32 (BitVec.ofNat 64 (T+(k+2))) ((v >>> 16).truncate 32)
  let m3 := m2.setHalfword (BitVec.ofNat 64 (T+(k+6))) (((v >>> 16) >>> 32).truncate 16)
  have even0 : (T+k) % 2 = 0 := by omega
  have word2 : (T+(k+2)) % 4 = 0 := by omega
  have even6 : (T+(k+6)) % 2 = 0 := by omega
  have src (i : Nat) (hi : i < 8) : s.getByte (BitVec.ofNat 64 (S+k+i)) = extractByte v i :=
    byte_at s (S+k) i sa hi (by omega)
  have lowBytes (i : Nat) (hi : i < 2) : m1.getByte (BitVec.ofNat 64 (T+k+i)) = extractByte v i := by
    rw [put_half_hit s (T+k) i _ even0 hi (by omega), bits_low v i hi]
  have midBytes (i : Nat) (hi : 2 ≤ i) (hj : i < 6) : m2.getByte (BitVec.ofNat 64 (T+k+i)) = extractByte v i := by
    have := put_word_hit m1 (T+(k+2)) (i-2) ((v >>> 16).truncate 32) word2 (by omega) (by omega)
    rw [show T+(k+2)+(i-2) = T+k+i by omega] at this
    rw [this, bits_mid v (i-2) (by omega), show 2+(i-2) = i by omega]
  have m2low (i : Nat) (hi : i < 2) : m2.getByte (BitVec.ofNat 64 (T+k+i)) = m1.getByte (BitVec.ofNat 64 (T+k+i)) :=
    put_word_miss m1 (T+(k+2)) _ word2 (by omega) _ (fun j hj => ne_of_nat (by omega) (by omega) (by omega))
  have m3keep (i : Nat) (hi : i < 6) : m3.getByte (BitVec.ofNat 64 (T+k+i)) = m2.getByte (BitVec.ofNat 64 (T+k+i)) :=
    put_half_miss m2 (T+(k+6)) _ even6 (by omega) _ (fun j hj => ne_of_nat (by omega) (by omega) (by omega))
  have highBytes (i : Nat) (hi : 6 ≤ i) (hj : i < 8) : m3.getByte (BitVec.ofNat 64 (T+k+i)) = extractByte v i := by
    have := put_half_hit m2 (T+(k+6)) (i-6) (((v >>> 16) >>> 32).truncate 16) even6 (by omega) (by omega)
    rw [show T+(k+6)+(i-6) = T+k+i by omega] at this
    rw [this, bits_high v (i-6) (by omega), show 6+(i-6) = i by omega]
  have m1frame (q : Word) (out : ∀ i < 2, q ≠ BitVec.ofNat 64 (T+k+i)) : m1.getByte q = s.getByte q :=
    put_half_miss s (T+k) _ even0 (by omega) q out
  have m2frame (q : Word) (out : ∀ i < 4, q ≠ BitVec.ofNat 64 (T+(k+2)+i)) : m2.getByte q = m1.getByte q :=
    put_word_miss m1 (T+(k+2)) _ word2 (by omega) q out
  have m3frame (q : Word) (out : ∀ i < 2, q ≠ BitVec.ofNat 64 (T+(k+6)+i)) : m3.getByte q = m2.getByte q :=
    put_half_miss m2 (T+(k+6)) _ even6 (by omega) q out
  have memBelow (base : Nat) (q : Word) (hb : (T+k) ≤ base) (fb : base < 2^64)
      (below : q.toNat < (T+k) - (T+k) % 8) : q ≠ alignToDword (BitVec.ofNat 64 base) := by
    intro same
    have := align_nat base fb
    rw [← same] at this
    omega
  have m1mem (q : Word) (below : q.toNat < (T+k) - (T+k) % 8) : m1.getMem q = s.getMem q := by
    unfold m1 MachineState.setHalfword; dsimp only
    exact MachineState.getMem_setMem_ne (memBelow (T+k) q (by omega) (by omega) below)
  have m2mem (q : Word) (below : q.toNat < (T+k) - (T+k) % 8) : m2.getMem q = m1.getMem q := by
    unfold m2 MachineState.setWord32; dsimp only
    exact MachineState.getMem_setMem_ne (memBelow (T+(k+2)) q (by omega) (by omega) below)
  have m3mem (q : Word) (below : q.toNat < (T+k) - (T+k) % 8) : m3.getMem q = m2.getMem q := by
    unfold m3 MachineState.setHalfword; dsimp only
    exact MachineState.getMem_setMem_ne (memBelow (T+(k+6)) q (by omega) (by omega) below)
  -- validity and steps
  have code' := code
  obtain ⟨cLD, cSH, cSR, cSW, cRest⟩ := code'
  have vLD : memoryArgumentsValid s (.LD .x31 .x7 (BitVec.ofNat 12 k)) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [srcAddr]; exact access_ok _ _ sa (by omega)
  have vSH : memoryArgumentsValid a (.SH .x21 .x31 (BitVec.ofNat 12 (o+k))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]
    rw [dstAddr a (aR .x21 (by decide)) k (by omega)]; exact access_ok _ _ even0 (by omega)
  have vSW : memoryArgumentsValid c (.SW .x21 .x31 (BitVec.ofNat 12 (o+(k+2)))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]
    rw [dstAddr c (cR .x21 (by decide)) (k+2) (by omega)]; exact access_ok _ _ word2 (by omega)
  have vSH6 (tf8 : T+k+8 ≤ MEMORY_BYTES) : memoryArgumentsValid e (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6)))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]
    rw [dstAddr e (eR .x21 (by decide)) (k+6) (by omega)]; exact access_ok _ _ even6 (by omega)
  have pcStep (u : MachineState) (n : Nat) (h : u.pc = BitVec.ofNat 64 (4096+4*(word+n))) :
      u.pc + 4 = BitVec.ofNat 64 (4096+4*(word+(n+1))) := by
    rw [h, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1
  have pa : a.pc = BitVec.ofNat 64 (4096+4*(word+1)) := pcStep s 0 (by simpa using pc)
  have pb : b.pc = BitVec.ofNat 64 (4096+4*(word+2)) := pcStep a 1 pa
  have pcc : c.pc = BitVec.ofNat 64 (4096+4*(word+3)) := pcStep b 2 pb
  have pd : d.pc = BitVec.ofNat 64 (4096+4*(word+4)) := pcStep c 3 pcc
  have r1 := run_step s word _ (by omega) pc cLD rfl vLD
  have r2 := run_step a (word+1) _ (by omega) pa cSH rfl vSH
  have r3 := run_step b (word+2) _ (by omega) pb cSR rfl rfl
  have r4 := run_step c (word+3) _ (by omega) pcc cSW rfl vSW
  have prefixRun : RunsOpeningBlock s d 4 := ((r1.next r2).next r3).next r4
  have prefixPost : BlockPost s d (S+k) (T+k) 6 := by
    refine ⟨fun r h => by rw [dR, cR r h], ⟨fun i hi => ?_, fun q out => ?_⟩, fun q below => ?_⟩
    · rw [show d.getByte (BitVec.ofNat 64 (T+k+i)) = m2.getByte (BitVec.ofNat 64 (T+k+i)) by
        simp only [MachineState.getByte, MachineState.getMem, dMem]; rfl, src i (by omega)]
      by_cases low : i < 2
      · rw [m2low i low, lowBytes i low]
      · exact midBytes i (by omega) hi
    · rw [show d.getByte q = m2.getByte q by simp only [MachineState.getByte, MachineState.getMem, dMem]; rfl,
        m2frame q (fun i hi => by have := out (2+i) (by omega); rwa [show T+k+(2+i) = T+(k+2)+i by omega] at this),
        m1frame q (fun i hi => out i (by omega))]
    · rw [show d.getMem q = m2.getMem q by simp only [MachineState.getMem, dMem]; rfl, m2mem q below, m1mem q below]
  cases full with
  | false =>
    simp only [t, if_false, Bool.false_eq_true, hd]
    exact ⟨prefixRun, pd, prefixPost⟩
  | true =>
    simp only [t, if_true, hf]
    obtain ⟨cSR2, cSH2⟩ := cRest rfl
    have pe : e.pc = BitVec.ofNat 64 (4096+4*(word+5)) := pcStep d 4 pd
    have pf : f.pc = BitVec.ofNat 64 (4096+4*(word+6)) := pcStep e 5 pe
    have r5 := run_step d (word+4) _ (by omega) pd cSR2 rfl rfl
    have r6 := run_step e (word+5) _ (by omega) pe cSH2 rfl (vSH6 (by simpa using tfAny))
    refine ⟨(prefixRun.next r5).next r6, pf, ⟨fun r h => by rw [fR, eR r h], ⟨fun i hi => ?_, fun q out => ?_⟩,
      fun q below => ?_⟩⟩
    · rw [show f.getByte (BitVec.ofNat 64 (T+k+i)) = m3.getByte (BitVec.ofNat 64 (T+k+i)) by
        simp only [MachineState.getByte, MachineState.getMem, fMem]; rfl, src i hi]
      by_cases high : 6 ≤ i
      · exact highBytes i high hi
      · rw [m3keep i (by omega)]
        by_cases low : i < 2
        · rw [m2low i low, lowBytes i low]
        · exact midBytes i (by omega) (by omega)
    · rw [show f.getByte q = m3.getByte q by simp only [MachineState.getByte, MachineState.getMem, fMem]; rfl,
        m3frame q (fun i hi => by have := out (6+i) (by omega); rwa [show T+k+(6+i) = T+(k+6)+i by omega] at this),
        m2frame q (fun i hi => by have := out (2+i) (by omega); rwa [show T+k+(2+i) = T+(k+2)+i by omega] at this),
        m1frame q (fun i hi => out i (by omega))]
    · rw [show f.getMem q = m3.getMem q by simp only [MachineState.getMem, fMem]; rfl, m3mem q below, m2mem q below,
        m1mem q below]

def mergeBodyO (o : Nat) (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))))
    (.SLLI .x11 .x11 16)) (.OR .x11 .x11 .x31)) (.SD .x21 .x11 (BitVec.ofNat 12 (o+(k+6))))

def mergeStepO (o : Nat) (k : Nat) (s : MachineState) : MachineState := mergeLoad (k+8) (mergeBodyO o k s)

def mergesRunO (o : Nat) : Nat → Nat → MachineState → MachineState
  | _, 0, s => s
  | j, n+1, s => mergesRunO o (j+1) n (mergeStepO o (8*j) s)

def mergeHeadO (o : Nat) (s : MachineState) : MachineState := mergeLoad 0 (splitPrefixO o 0 s)

def mergeTailO (o : Nat) (k : Nat) (s : MachineState) : MachineState := execInstrBr s (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6))))

def MergeBodyAtO (o : Nat) (word k : Nat) : Prop :=
  Decodes word (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))) ∧ Decodes (word+1) (.SLLI .x11 .x11 16) ∧
  Decodes (word+2) (.OR .x11 .x11 .x31) ∧ Decodes (word+3) (.SD .x21 .x11 (BitVec.ofNat 12 (o+(k+6))))

instance (o : Nat) (word k : Nat) : Decidable (MergeBodyAtO o word k) := by unfold MergeBodyAtO; infer_instance

def MergesAtO (o : Nat) (word count : Nat) : Prop :=
  ∀ j < count, MergeBodyAtO o (word+5*j) (8*j) ∧ Decodes (word+5*j+4) (.LHU .x31 .x7 (BitVec.ofNat 12 (8*j+14)))

instance (o : Nat) (word count : Nat) : Decidable (MergesAtO o word count) := by unfold MergesAtO; infer_instance

private theorem pcStep' (u : MachineState) (word n : Nat) (h : u.pc = BitVec.ofNat 64 (4096+4*(word+n))) :
    u.pc + 4 = BitVec.ofNat 64 (4096+4*(word+(n+1))) := by
  rw [h, show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1

private theorem ne_nat {a b : Nat} (fa : a < 2^64) (fb : b < 2^64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun same => h (QOpening.nat_address_injective fa fb same)

theorem merge_bodyO (o : Nat) (word k S T : Nat) (s : MachineState) (code : MergeBodyAtO o word k)
    (fits : word+4 ≤ 3524) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = (s.getHalfword (BitVec.ofNat 64 (S+k+6))).zeroExtend 64)
    (immK : o+(k+8) < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k+6) % 8 = 0)
    (sf : S+k+16 ≤ MEMORY_BYTES) (tf : T+k+14 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (mergeBodyO o k s) 4 ∧
    (mergeBodyO o k s).pc = BitVec.ofNat 64 (4096+4*(word+4)) ∧
    (∀ r, r ≠ .x11 → (mergeBodyO o k s).getReg r = s.getReg r) ∧
    MergePost s (mergeBodyO o k s) (S+k+6) (T+k+6) 8 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  let D := s.getMem (BitVec.ofNat 64 (S+k+8))
  let H := s.getHalfword (BitVec.ofNat 64 (S+k+6))
  let V := (D <<< 16) ||| H.zeroExtend 64
  let a := execInstrBr s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8)))
  let b := execInstrBr a (.SLLI .x11 .x11 16)
  let c := execInstrBr b (.OR .x11 .x11 .x31)
  let d := execInstrBr c (.SD .x21 .x11 (BitVec.ofNat 12 (o+(k+6))))
  have hd : mergeBodyO o k s = d := rfl
  have keep (u : MachineState) (r : Reg) (h : r ≠ .x11) (x : Word) : (u.setReg .x11 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 (k+8)) = BitVec.ofNat 64 (S+k+8) := by
    rw [sr, sign12 _ (by omega), ← BitVec.ofNat_add, Nat.add_assoc]
  have aR (r : Reg) (h : r ≠ .x11) : a.getReg r = s.getReg r := by
    simp only [a, execInstrBr, MachineState.getReg_setPC]; exact keep _ _ h _
  have a11 : a.getReg .x11 = D := by
    simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
      MachineState.getReg_setReg_eq (by decide : Reg.x11 ≠ .x0)]
    rfl
  have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC]; cases s; rfl
  have bR (r : Reg) (h : r ≠ .x11) : b.getReg r = s.getReg r := by
    simp only [b, execInstrBr, MachineState.getReg_setPC]; rw [keep _ _ h, aR r h]
  have b11 : b.getReg .x11 = D <<< 16 := by
    simp only [b, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x11 ≠ .x0),
      a11]
    rfl
  have bMem : b.mem = s.mem := by simp only [b, execInstrBr, MachineState.setPC]; rw [← aMem]; cases a; rfl
  have cR (r : Reg) (h : r ≠ .x11) : c.getReg r = s.getReg r := by
    simp only [c, execInstrBr, MachineState.getReg_setPC]; rw [keep _ _ h, bR r h]
  have c11 : c.getReg .x11 = V := by
    simp only [c, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x11 ≠ .x0),
      b11, bR .x31 (by decide), h31]
    rfl
  have cMem : c.mem = s.mem := by simp only [c, execInstrBr, MachineState.setPC]; rw [← bMem]; cases b; rfl
  have dstAddr : c.getReg .x21 + signExtend12 (BitVec.ofNat 12 (o+(k+6))) = BitVec.ofNat 64 (T+k+6) := by
    rw [cR .x21 (by decide), dst_off _ o (k+6) T dr (by omega), Nat.add_assoc]
  have dMem : d.mem = (s.setMem (BitVec.ofNat 64 (T+k+6)) V).mem := by
    simp only [d, execInstrBr, MachineState.setPC, dstAddr, c11]
    simp only [MachineState.setMem, cMem]
  have dR (r : Reg) (h : r ≠ .x11) : d.getReg r = s.getReg r := by
    simp only [d, execInstrBr, MachineState.getReg_setPC, reg_setMem]; exact cR r h
  -- validity and steps
  obtain ⟨cLD, cSL, cOR, cSD⟩ := code
  have vLD : memoryArgumentsValid s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [srcAddr]; exact access_ok _ _ (by omega) (by omega)
  have vSD : memoryArgumentsValid c (.SD .x21 .x11 (BitVec.ofNat 12 (o+(k+6)))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [dstAddr]; exact access_ok _ _ ta (by omega)
  have pa : a.pc = BitVec.ofNat 64 (4096+4*(word+1)) := pcStep' s word 0 (by simpa using pc)
  have pb : b.pc = BitVec.ofNat 64 (4096+4*(word+2)) := pcStep' a word 1 pa
  have pcc : c.pc = BitVec.ofNat 64 (4096+4*(word+3)) := pcStep' b word 2 pb
  have pd : d.pc = BitVec.ofNat 64 (4096+4*(word+4)) := pcStep' c word 3 pcc
  have r1 := run_step s word _ (by omega) pc cLD rfl vLD
  have r2 := run_step a (word+1) _ (by omega) pa cSL rfl rfl
  have r3 := run_step b (word+2) _ (by omega) pb cOR rfl rfl
  have r4 := run_step c (word+3) _ (by omega) pcc cSD rfl vSD
  rw [hd]
  refine ⟨((r1.next r2).next r3).next r4, pd, dR, ⟨fun r _ h => dR r h, ⟨fun i hi => ?_, fun q out => ?_⟩, fun q below => ?_⟩⟩
  · have mem : d.getByte (BitVec.ofNat 64 (T+k+6+i)) = (s.setMem (BitVec.ofNat 64 (T+k+6)) V).getByte
        (BitVec.ofNat 64 (T+k+6+i)) := by simp only [MachineState.getByte, MachineState.getMem, dMem]
    rw [mem, byte_at _ (T+k+6) i ta hi (by omega), MachineState.getMem_setMem_eq, merge_byte D H i hi]
    by_cases low : i < 2
    · rw [if_pos low, half_src_byte s (S+k+6) i (by omega) low (by omega)]
    · rw [if_neg low, ← byte_at s (S+k+8) (i-2) (by omega) (by omega) (by omega),
        show S+k+8+(i-2) = S+k+6+i by omega]
  · have mem : d.getByte q = (s.setMem (BitVec.ofNat 64 (T+k+6)) V).getByte q := by
      simp only [MachineState.getByte, MachineState.getMem, dMem]
    rw [mem]
    unfold MachineState.getByte
    by_cases same : alignToDword q = BitVec.ofNat 64 (T+k+6)
    · exfalso
      exact out (byteOffset q) byteOffset_lt_8 (of_align q (T+k+6) same)
    · rw [MachineState.getMem_setMem_ne same]
  · have mem : d.getMem q = (s.setMem (BitVec.ofNat 64 (T+k+6)) V).getMem q := by
      simp only [MachineState.getMem, dMem]
    rw [mem]
    apply MachineState.getMem_setMem_ne
    intro same
    rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at below
    omega

/-- A full merge step: the body, then `lhu x31,k+14(x7)`. -/
theorem merge_stepO (o : Nat) (word k S T : Nat) (s : MachineState) (code : MergeBodyAtO o word k)
    (load : Decodes (word+4) (.LHU .x31 .x7 (BitVec.ofNat 12 (k+14))))
    (fits : word+5 ≤ 3524) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = (s.getHalfword (BitVec.ofNat 64 (S+k+6))).zeroExtend 64)
    (immK : o+(k+14) < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k+6) % 8 = 0)
    (sf : S+k+16 ≤ MEMORY_BYTES) (tf : T+k+14 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (mergeStepO o k s) 5 ∧
    (mergeStepO o k s).pc = BitVec.ofNat 64 (4096+4*(word+5)) ∧
    (mergeStepO o k s).getReg .x31 = ((mergeStepO o k s).getHalfword (BitVec.ofNat 64 (S+(k+8)+6))).zeroExtend 64 ∧
    MergePost s (mergeStepO o k s) (S+k+6) (T+k+6) 8 := by
  obtain ⟨run, pcB, regB, post⟩ := merge_bodyO o word k S T s code (by omega) pc sr dr h31 (by omega) sa ta sf tf
  have ld := merge_load (word+4) (k+8) S (mergeBodyO o k s) (by simpa [Nat.add_assoc] using load) (by omega) pcB
    ((regB .x7 (by decide)).trans sr) (by omega) (by omega) (by omega)
  obtain ⟨runL, pcL, regL, memL, x31L⟩ := ld
  rw [show mergeStepO o k s = mergeLoad (k+8) (mergeBodyO o k s) from rfl]
  refine ⟨run.next runL, by simpa [Nat.add_assoc] using pcL, ?_, ⟨fun r h g => (regL r h).trans (post.regs r h g),
    copy_congr_mem memL post.bytes, fun q below => (getMem_congr memL q).trans (post.below q below)⟩⟩
  rw [x31L, getHalfword_congr memL]

theorem run_mergesO (o : Nat) (word S T : Nat) (sa : S % 8 = 0) (ta : T % 8 = 2) :
    ∀ (n j : Nat) (s : MachineState), MergesAtO o word (j+n) → word+5*(j+n) ≤ 3524 →
      s.pc = BitVec.ofNat 64 (4096+4*(word+5*j)) →
      s.getReg .x7 = BitVec.ofNat 64 S → s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T →
      s.getReg .x31 = (s.getHalfword (BitVec.ofNat 64 (S+8*j+6))).zeroExtend 64 →
      o + (8*(j+n)+6) < 2048 → S+8*(j+n)+8 ≤ T → T+8*(j+n)+6 ≤ MEMORY_BYTES →
      RunsOpeningBlock s (mergesRunO o j n s) (5*n) ∧
      (mergesRunO o j n s).pc = BitVec.ofNat 64 (4096+4*(word+5*(j+n))) ∧
      (mergesRunO o j n s).getReg .x31 =
        ((mergesRunO o j n s).getHalfword (BitVec.ofNat 64 (S+8*(j+n)+6))).zeroExtend 64 ∧
      MergePost s (mergesRunO o j n s) (S+8*j+6) (T+8*j+6) (8*n) := by
  intro n
  induction n with
  | zero =>
    intro j s _ _ pc _ _ h31 _ _ _
    refine ⟨run_zero s, by simpa [mergesRunO] using pc, by simpa [mergesRunO] using h31,
      ⟨fun r _ _ => rfl, ⟨fun i h => absurd h (by omega), fun q _ => rfl⟩, fun q _ => rfl⟩⟩
  | succ n ih =>
    intro j s code fits pc sr dr h31 imm apart room
    have ram : MEMORY_BYTES < 2^64 := by decide
    obtain ⟨cRun, cPC, c31, cPost⟩ := merge_stepO o (word+5*j) (8*j) S T s (code j (by omega)).1
      (by simpa [Nat.add_assoc] using (code j (by omega)).2) (by omega) pc sr dr h31 (by omega) (by omega) (by omega)
      (by omega) (by omega)
    let m := mergeStepO o (8*j) s
    have mpc : m.pc = BitVec.ofNat 64 (4096+4*(word+5*(j+1))) := by rw [cPC, show word+5*j+5 = word+5*(j+1) by omega]
    have m31 : m.getReg .x31 = (m.getHalfword (BitVec.ofNat 64 (S+8*(j+1)+6))).zeroExtend 64 := by
      rw [c31, show S+(8*j+8)+6 = S+8*(j+1)+6 by omega]
    have rest := ih (j+1) m (by rw [show j+1+n = j+(n+1) by omega]; exact code) (by omega) mpc
      ((cPost.regs .x7 (by decide) (by decide)).trans sr) (by rw [cPost.regs .x21 (by decide) (by decide)]; exact dr) m31
      (by omega) (by omega) (by omega)
    obtain ⟨rRun, rPC, r31, ⟨rRegs, rCopy, rFrame⟩⟩ := rest
    have total : mergesRunO o j (n+1) s = mergesRunO o (j+1) n m := rfl
    rw [total]
    refine ⟨?_, by rw [rPC]; congr 2; omega, by rw [r31, show S+8*(j+1+n)+6 = S+8*(j+(n+1))+6 by omega],
      ⟨fun r h g => (rRegs r h g).trans (cPost.regs r h g), ?_, ?_⟩⟩
    · rw [show 5*(n+1) = 5+5*n by omega]; exact cRun.next rRun
    · have tail : ByteCopy m (mergesRunO o (j+1) n m) (S+8*j+6+8) (T+8*j+6+8) (8*n) := by
        rw [show S+8*j+6+8 = S+8*(j+1)+6 by omega, show T+8*j+6+8 = T+8*(j+1)+6 by omega]
        exact rCopy
      rw [show 8*(n+1) = 8+8*n by omega]
      exact copy_extend cPost.bytes tail (by omega) (by unfold MEMORY_BYTES at room; omega)
    · intro q below
      rw [rFrame q (by omega)]
      exact cPost.below q (by omega)

/-- The head: `ld; sh; srli 16; sw` (the split prefix) and `lhu x31,6(x7)`. -/
theorem merge_headO (o : Nat) (word S T : Nat) (s : MachineState) (code : SplitAtO o word 0 false)
    (load : Decodes (word+4) (.LHU .x31 .x7 (BitVec.ofNat 12 6)))
    (fits : word+6 ≤ 3524) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (ta : T % 8 = 2) (sf : S+8 ≤ MEMORY_BYTES) (tf : T+6 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (mergeHeadO o s) 5 ∧
    (mergeHeadO o s).pc = BitVec.ofNat 64 (4096+4*(word+5)) ∧
    (mergeHeadO o s).getReg .x31 = ((mergeHeadO o s).getHalfword (BitVec.ofNat 64 (S+6))).zeroExtend 64 ∧
    MergePost s (mergeHeadO o s) S T 6 := by
  obtain ⟨run, pcP, post⟩ := split_chunkO o word 0 S T false s code (by omega) pc sr dr (by omega) (by omega)
    (by omega) (by omega) (by rw [if_neg (by decide)]; omega)
  simp only [Bool.false_eq_true, if_false] at run pcP post
  have ld := merge_load (word+4) 0 S (splitPrefixO o 0 s) (by simpa using load) (by omega) pcP
    ((post.regs .x7 (by decide)).trans sr) (by omega) (by omega) (by omega)
  obtain ⟨runL, pcL, regL, memL, x31L⟩ := ld
  rw [show mergeHeadO o s = mergeLoad 0 (splitPrefixO o 0 s) from rfl]
  refine ⟨run.next runL, by simpa [Nat.add_assoc] using pcL, ?_, ⟨fun r h _ => (regL r h).trans (post.regs r h),
    copy_congr_mem memL (by simpa using post.bytes), fun q below => (getMem_congr memL q).trans (by simpa using post.below q below)⟩⟩
  rw [x31L, getHalfword_congr memL]

/-- The tail: `sh x31,k+6(x21)` with `x31` the zero-extended source halfword at `k+6`. -/
theorem merge_tailO (o : Nat) (word k S T : Nat) (s : MachineState) (code : Decodes word (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6)))))
    (fits : word < 3524) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (dr : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = (s.getHalfword (BitVec.ofNat 64 (S+k+6))).zeroExtend 64)
    (immK : o+(k+6) < 2048) (sa : (S+k+6) % 2 = 0) (ta : (T+k+6) % 2 = 0)
    (sf : S+k+8 ≤ MEMORY_BYTES) (tf : T+k+8 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (mergeTailO o k s) 1 ∧
    (mergeTailO o k s).pc = BitVec.ofNat 64 (4096+4*(word+1)) ∧
    MergePost s (mergeTailO o k s) (S+k+6) (T+k+6) 2 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  have dstAddr : s.getReg .x21 + signExtend12 (BitVec.ofNat 12 (o+(k+6))) = BitVec.ofNat 64 (T+k+6) := by
    rw [dst_off _ o (k+6) T dr (by omega), Nat.add_assoc]
  obtain ⟨copy, frame⟩ := half_store s (S+k+6) (T+k+6) sa ta (by omega) (by omega)
  have tMem : (mergeTailO o k s).mem =
      (s.setHalfword (BitVec.ofNat 64 (T+k+6)) (s.getHalfword (BitVec.ofNat 64 (S+k+6)))).mem := by
    simp only [mergeTailO, execInstrBr, MachineState.setPC, dstAddr, h31, zero_truncate]
  have valid : memoryArgumentsValid s (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6)))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [dstAddr]; exact access_ok _ _ ta (by omega)
  refine ⟨run_step s word _ fits pc code rfl valid, pcStep' s word 0 (by simpa using pc), ⟨?_, copy_congr_mem tMem copy, ?_⟩⟩
  · intro r _ _
    simp only [mergeTailO, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]
  · intro q below
    rw [getMem_congr tMem q]
    apply frame
    intro same
    have := align_nat (T+k+6) (by omega)
    rw [← same] at this
    omega


def fixHeadO (o : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr s (.LD .x31 .x7 (BitVec.ofNat 12 0)))
    (.SH .x21 .x31 (BitVec.ofNat 12 (o+0)))) (.SRLI .x31 .x31 16)

def fixStepO (o : Nat) (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr (execInstrBr (execInstrBr s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))))
    (.SD .x21 .x31 (BitVec.ofNat 12 (o+(k+2))))) (.SH .x21 .x11 (BitVec.ofNat 12 (o+(k+8))))) (.SRLI .x31 .x11 16)

def fixesRunO (o : Nat) : Nat → Nat → MachineState → MachineState
  | _, 0, s => s
  | j, n+1, s => fixesRunO o (j+1) n (fixStepO o (8*j) s)

def fixWordO (o : Nat) (k : Nat) (s : MachineState) : MachineState := execInstrBr s (.SW .x21 .x31 (BitVec.ofNat 12 (o+(k+2))))

def fixHalfO (o : Nat) (k : Nat) (s : MachineState) : MachineState :=
  execInstrBr (execInstrBr s (.SRLI .x31 .x31 32)) (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6))))

def FixHeadAtO (o : Nat) (word : Nat) : Prop :=
  Decodes word (.LD .x31 .x7 (BitVec.ofNat 12 0)) ∧ Decodes (word+1) (.SH .x21 .x31 (BitVec.ofNat 12 (o+0))) ∧
  Decodes (word+2) (.SRLI .x31 .x31 16)

instance (o : Nat) (word : Nat) : Decidable (FixHeadAtO o word) := by unfold FixHeadAtO; infer_instance

def FixStepAtO (o : Nat) (word k : Nat) : Prop :=
  Decodes word (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))) ∧ Decodes (word+1) (.SD .x21 .x31 (BitVec.ofNat 12 (o+(k+2)))) ∧
  Decodes (word+2) (.SH .x21 .x11 (BitVec.ofNat 12 (o+(k+8)))) ∧ Decodes (word+3) (.SRLI .x31 .x11 16)

instance (o : Nat) (word k : Nat) : Decidable (FixStepAtO o word k) := by unfold FixStepAtO; infer_instance

def FixesAtO (o : Nat) (word count : Nat) : Prop := ∀ j < count, FixStepAtO o (word+4*j) (8*j)

instance (o : Nat) (word count : Nat) : Decidable (FixesAtO o word count) := by unfold FixesAtO; infer_instance

def FixHalfAtO (o : Nat) (word k : Nat) : Prop :=
  Decodes word (.SRLI .x31 .x31 32) ∧ Decodes (word+1) (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6))))

instance (o : Nat) (word k : Nat) : Decidable (FixHalfAtO o word k) := by unfold FixHalfAtO; infer_instance

/-- `ld x31,0(x7); sh x31,0(x21); srli x31,x31,16`. -/
theorem fix_headO (o : Nat) (word S T : Nat) (s : MachineState) (code : FixHeadAtO o word)
    (fits : word+3 ≤ 3524) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T) (oSmall : o < 1984)
    (sa : S % 8 = 0) (ta : T % 8 = 6) (apart : S+8 ≤ T) (tf : T+2 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (fixHeadO o s) 3 ∧
    (fixHeadO o s).pc = BitVec.ofNat 64 (4096+4*(word+3)) ∧
    (fixHeadO o s).getReg .x31 = (fixHeadO o s).getMem (BitVec.ofNat 64 S) >>> 16 ∧
    MergePost s (fixHeadO o s) S T 2 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  let v := s.getMem (BitVec.ofNat 64 S)
  let a := execInstrBr s (.LD .x31 .x7 (BitVec.ofNat 12 0))
  let b := execInstrBr a (.SH .x21 .x31 (BitVec.ofNat 12 (o+0)))
  let c := execInstrBr b (.SRLI .x31 .x31 16)
  have hc : fixHeadO o s = c := rfl
  have keep (u : MachineState) (r : Reg) (h : r ≠ .x31) (x : Word) : (u.setReg .x31 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 0) = BitVec.ofNat 64 S := by
    rw [sr, sign12 _ (by omega), ← BitVec.ofNat_add, Nat.add_zero]
  have aR (r : Reg) (h : r ≠ .x31) : a.getReg r = s.getReg r := by
    simp only [a, execInstrBr, MachineState.getReg_setPC]; exact keep _ _ h _
  have a31 : a.getReg .x31 = v := by
    simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
      MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0)]
    rfl
  have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
  have dstAddr : a.getReg .x21 + signExtend12 (BitVec.ofNat 12 (o+0)) = BitVec.ofNat 64 T := by
    rw [aR .x21 (by decide), dst_off _ o 0 T dr (by omega), Nat.add_zero]
  have bR (r : Reg) : b.getReg r = a.getReg r := by
    simp only [b, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]
  have bMem : b.mem = (s.setHalfword (BitVec.ofNat 64 T) (v.truncate 16)).mem := by
    simp only [b, execInstrBr, MachineState.setPC, dstAddr, a31]
    unfold MachineState.setHalfword
    simp only [MachineState.setMem, MachineState.getMem, aMem]
  have cR (r : Reg) (h : r ≠ .x31) : c.getReg r = s.getReg r := by
    simp only [c, execInstrBr, MachineState.getReg_setPC]; rw [keep _ _ h, bR, aR r h]
  have c31 : c.getReg .x31 = v >>> 16 := by
    simp only [c, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      bR, a31]
    rfl
  have cMem : c.mem = (s.setHalfword (BitVec.ofNat 64 T) (v.truncate 16)).mem := by
    rw [← bMem]; simp only [c, execInstrBr, MachineState.setPC, mem_setReg']
  let m1 := s.setHalfword (BitVec.ofNat 64 T) (v.truncate 16)
  have below (q : Word) (hq : q.toNat < T - T % 8) : c.getMem q = s.getMem q := by
    rw [getMem_congr cMem q]
    unfold MachineState.setHalfword; dsimp only
    apply MachineState.getMem_setMem_ne
    intro same
    have := align_nat T (by omega)
    rw [← same] at this
    omega
  obtain ⟨cLD, cSH, cSR⟩ := code
  have vLD : memoryArgumentsValid s (.LD .x31 .x7 (BitVec.ofNat 12 0)) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [srcAddr]; exact access_ok _ _ sa (by omega)
  have vSH : memoryArgumentsValid a (.SH .x21 .x31 (BitVec.ofNat 12 (o+0))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [dstAddr]; exact access_ok _ _ (by omega) (by omega)
  have pa : a.pc = BitVec.ofNat 64 (4096+4*(word+1)) := pcStep' s word 0 (by simpa using pc)
  have pb : b.pc = BitVec.ofNat 64 (4096+4*(word+2)) := pcStep' a word 1 pa
  have pcc : c.pc = BitVec.ofNat 64 (4096+4*(word+3)) := pcStep' b word 2 pb
  have r1 := run_step s word _ (by omega) pc cLD rfl vLD
  have r2 := run_step a (word+1) _ (by omega) pa cSH rfl vSH
  have r3 := run_step b (word+2) _ (by omega) pb cSR rfl rfl
  rw [hc]
  refine ⟨(r1.next r2).next r3, pcc, ?_, ⟨fun r h _ => cR r h, ⟨fun i hi => ?_, fun q out => ?_⟩, below⟩⟩
  · rw [c31, below (BitVec.ofNat 64 S) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  · rw [show c.getByte (BitVec.ofNat 64 (T+i)) = m1.getByte (BitVec.ofNat 64 (T+i)) by
      simp only [MachineState.getByte, MachineState.getMem, cMem]; rfl,
      put_half_hit s T i _ (by omega) hi (by omega), bits_low v i hi, byte_at s S i sa (by omega) (by omega)]
  · rw [show c.getByte q = m1.getByte q by simp only [MachineState.getByte, MachineState.getMem, cMem]; rfl]
    exact put_half_miss s T _ (by omega) (by omega) q out

/-- One fix step at `k`: the 8 source bytes `k+2 .. k+9` land at the 8-aligned `T+k+2`. -/
theorem fix_stepO (o : Nat) (word k S T : Nat) (s : MachineState) (code : FixStepAtO o word k)
    (fits : word+4 ≤ 3524) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (sr : s.getReg .x7 = BitVec.ofNat 64 S) (dr : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = s.getMem (BitVec.ofNat 64 (S+k)) >>> 16)
    (immK : o+(k+8) < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k+2) % 8 = 0)
    (apart : S+k+16 ≤ T+k+2) (tf : T+k+10 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (fixStepO o k s) 4 ∧
    (fixStepO o k s).pc = BitVec.ofNat 64 (4096+4*(word+4)) ∧
    (fixStepO o k s).getReg .x31 = (fixStepO o k s).getMem (BitVec.ofNat 64 (S+(k+8))) >>> 16 ∧
    MergePost s (fixStepO o k s) (S+k+2) (T+k+2) 8 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  let D := s.getMem (BitVec.ofNat 64 (S+k))
  let E := s.getMem (BitVec.ofNat 64 (S+k+8))
  let a := execInstrBr s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8)))
  let b := execInstrBr a (.SD .x21 .x31 (BitVec.ofNat 12 (o+(k+2))))
  let c := execInstrBr b (.SH .x21 .x11 (BitVec.ofNat 12 (o+(k+8))))
  let d := execInstrBr c (.SRLI .x31 .x11 16)
  have hd : fixStepO o k s = d := rfl
  have keep (u : MachineState) (r : Reg) (h : r ≠ .x11) (x : Word) : (u.setReg .x11 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  have srcAddr : s.getReg .x7 + signExtend12 (BitVec.ofNat 12 (k+8)) = BitVec.ofNat 64 (S+k+8) := by
    rw [sr, sign12 _ (by omega), ← BitVec.ofNat_add, Nat.add_assoc]
  have aR (r : Reg) (h : r ≠ .x11) : a.getReg r = s.getReg r := by
    simp only [a, execInstrBr, MachineState.getReg_setPC]; exact keep _ _ h _
  have a11 : a.getReg .x11 = E := by
    simp only [a, execInstrBr, MachineState.getReg_setPC, srcAddr,
      MachineState.getReg_setReg_eq (by decide : Reg.x11 ≠ .x0)]
    rfl
  have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
  have dstAddr (u : MachineState) (same : u.getReg .x21 = s.getReg .x21) (X : Nat) (small : o + X < 2048) :
      u.getReg .x21 + signExtend12 (BitVec.ofNat 12 (o+X)) = BitVec.ofNat 64 (T+X) := by
    rw [same]; exact dst_off _ o X T dr small
  have bR (r : Reg) : b.getReg r = a.getReg r := by
    simp only [b, execInstrBr, MachineState.getReg_setPC, reg_setMem]
  have bMem : b.mem = (s.setMem (BitVec.ofNat 64 (T+(k+2))) (D >>> 16)).mem := by
    simp only [b, execInstrBr, MachineState.setPC, dstAddr a (aR .x21 (by decide)) (k+2) (by omega),
      aR .x31 (by decide), h31]
    simp only [MachineState.setMem, aMem]
    all_goals rfl
  let m1 := s.setMem (BitVec.ofNat 64 (T+(k+2))) (D >>> 16)
  have cR (r : Reg) : c.getReg r = a.getReg r := by
    simp only [c, execInstrBr, MachineState.getReg_setPC, reg_setHalfword, bR]
  have cMem : c.mem = (m1.setHalfword (BitVec.ofNat 64 (T+(k+8))) (E.truncate 16)).mem := by
    simp only [c, execInstrBr, MachineState.setPC, bR, dstAddr a (aR .x21 (by decide)) (k+8) (by omega), a11]
    unfold MachineState.setHalfword
    simp only [MachineState.setMem, MachineState.getMem, bMem, m1]
    all_goals rfl
  let m2 := m1.setHalfword (BitVec.ofNat 64 (T+(k+8))) (E.truncate 16)
  have dR (r : Reg) (h : r ≠ .x31) (g : r ≠ .x11) : d.getReg r = s.getReg r := by
    simp only [d, execInstrBr, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h), cR, aR r g]
  have d31 : d.getReg .x31 = E >>> 16 := by
    simp only [d, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      cR, a11]
    rfl
  have dMem : d.mem = m2.mem := by
    rw [← cMem]; simp only [d, execInstrBr, MachineState.setPC, mem_setReg']
  have even8 : (T+(k+8)) % 2 = 0 := by omega
  have below (q : Word) (hq : q.toNat < (T+k+2) - (T+k+2) % 8) : d.getMem q = s.getMem q := by
    rw [getMem_congr dMem q]
    have one : m2.getMem q = m1.getMem q := by
      unfold m2 MachineState.setHalfword; dsimp only
      apply MachineState.getMem_setMem_ne
      intro same
      have := align_nat (T+(k+8)) (by omega)
      rw [← same] at this
      omega
    rw [one]
    apply MachineState.getMem_setMem_ne
    intro same
    rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hq
    omega
  obtain ⟨cLD, cSD, cSH, cSR⟩ := code
  have vLD : memoryArgumentsValid s (.LD .x11 .x7 (BitVec.ofNat 12 (k+8))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [srcAddr]; exact access_ok _ _ (by omega) (by omega)
  have vSD : memoryArgumentsValid a (.SD .x21 .x31 (BitVec.ofNat 12 (o+(k+2)))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]
    rw [dstAddr a (aR .x21 (by decide)) (k+2) (by omega)]; exact access_ok _ _ (by omega) (by omega)
  have vSH : memoryArgumentsValid b (.SH .x21 .x11 (BitVec.ofNat 12 (o+(k+8)))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]
    rw [dstAddr b ((bR .x21).trans (aR .x21 (by decide))) (k+8) (by omega)]; exact access_ok _ _ even8 (by omega)
  have pa : a.pc = BitVec.ofNat 64 (4096+4*(word+1)) := pcStep' s word 0 (by simpa using pc)
  have pb : b.pc = BitVec.ofNat 64 (4096+4*(word+2)) := pcStep' a word 1 pa
  have pcc : c.pc = BitVec.ofNat 64 (4096+4*(word+3)) := pcStep' b word 2 pb
  have pd : d.pc = BitVec.ofNat 64 (4096+4*(word+4)) := pcStep' c word 3 pcc
  have r1 := run_step s word _ (by omega) pc cLD rfl vLD
  have r2 := run_step a (word+1) _ (by omega) pa cSD rfl vSD
  have r3 := run_step b (word+2) _ (by omega) pb cSH rfl vSH
  have r4 := run_step c (word+3) _ (by omega) pcc cSR rfl rfl
  rw [hd]
  refine ⟨((r1.next r2).next r3).next r4, pd, ?_, ⟨dR, ⟨fun i hi => ?_, fun q out => ?_⟩, below⟩⟩
  · rw [d31, below (BitVec.ofNat 64 (S+(k+8))) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      ← Nat.add_assoc]
  · rw [show d.getByte (BitVec.ofNat 64 (T+k+2+i)) = m2.getByte (BitVec.ofNat 64 (T+k+2+i)) by
      simp only [MachineState.getByte, MachineState.getMem, dMem]]
    by_cases high : 6 ≤ i
    · have hit := put_half_hit m1 (T+(k+8)) (i-6) (E.truncate 16) even8 (by omega) (by omega)
      rw [show T+(k+8)+(i-6) = T+k+2+i by omega] at hit
      rw [hit, bits_low E (i-6) (by omega), ← byte_at s (S+k+8) (i-6) (by omega) (by omega) (by omega),
        show S+k+8+(i-6) = S+k+2+i by omega]
    · have miss := put_half_miss m1 (T+(k+8)) (E.truncate 16) even8 (by omega) (BitVec.ofNat 64 (T+k+2+i))
        (fun j hj => ne_nat (by omega) (by omega) (by omega))
      rw [miss, show T+k+2+i = (T+(k+2))+i by omega, byte_at m1 (T+(k+2)) i (by omega) (by omega) (by omega),
        MachineState.getMem_setMem_eq, shr16_byte D i (by omega),
        ← byte_at s (S+k) (i+2) sa (by omega) (by omega), show S+k+(i+2) = S+k+2+i by omega]
  · rw [show d.getByte q = m2.getByte q by simp only [MachineState.getByte, MachineState.getMem, dMem]]
    rw [put_half_miss m1 (T+(k+8)) _ even8 (by omega) q (fun j hj => by
      have := out (6+j) (by omega); rwa [show T+k+2+(6+j) = T+(k+8)+j by omega] at this)]
    unfold MachineState.getByte
    by_cases same : alignToDword q = BitVec.ofNat 64 (T+(k+2))
    · exfalso
      have back := of_align q (T+(k+2)) same
      exact out (byteOffset q) byteOffset_lt_8 (back.trans (congrArg (BitVec.ofNat 64) (by omega)))
    · rw [MachineState.getMem_setMem_ne same]

theorem fix_regsO (o : Nat) (k : Nat) (s : MachineState) (r : Reg) (h : r ≠ .x31) (g : r ≠ .x11) :
    (fixStepO o k s).getReg r = s.getReg r := by
  have keep (u : MachineState) (x : Word) : (u.setReg .x11 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm g)
  have keep31 (u : MachineState) (x : Word) : (u.setReg .x31 x).getReg r = u.getReg r :=
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  simp only [fixStepO, execInstrBr, MachineState.getReg_setPC, reg_setMem, reg_setHalfword, keep, keep31]

theorem run_fixesO (o : Nat) (word S T : Nat) (sa : S % 8 = 0) (ta : T % 8 = 6) :
    ∀ (n j : Nat) (s : MachineState), FixesAtO o word (j+n) → word+4*(j+n) ≤ 3524 →
      s.pc = BitVec.ofNat 64 (4096+4*(word+4*j)) →
      s.getReg .x7 = BitVec.ofNat 64 S → s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T →
      s.getReg .x31 = s.getMem (BitVec.ofNat 64 (S+8*j)) >>> 16 →
      o + 8*(j+n)+8 < 2048 → S+14 ≤ T → S+8*n ≤ T → T+8*(j+n)+2 ≤ MEMORY_BYTES →
      RunsOpeningBlock s (fixesRunO o j n s) (4*n) ∧
      (fixesRunO o j n s).pc = BitVec.ofNat 64 (4096+4*(word+4*(j+n))) ∧
      (fixesRunO o j n s).getReg .x31 = (fixesRunO o j n s).getMem (BitVec.ofNat 64 (S+8*(j+n))) >>> 16 ∧
      MergePost s (fixesRunO o j n s) (S+8*j+2) (T+8*j+2) (8*n) := by
  intro n
  induction n with
  | zero =>
    intro j s _ _ pc _ _ h31 _ _ _ _
    refine ⟨run_zero s, by simpa [fixesRunO] using pc, by simpa [fixesRunO] using h31,
      ⟨fun r _ _ => rfl, ⟨fun i h => absurd h (by omega), fun q _ => rfl⟩, fun q _ => rfl⟩⟩
  | succ n ih =>
    intro j s code fits pc sr dr h31 imm apart apart2 room
    have ram : MEMORY_BYTES < 2^64 := by decide
    obtain ⟨cRun, cPC, c31, cPost⟩ := fix_stepO o (word+4*j) (8*j) S T s (code j (by omega)) (by omega) pc sr dr h31
      (by omega) (by omega) (by omega) (by omega) (by omega)
    let m := fixStepO o (8*j) s
    have mpc : m.pc = BitVec.ofNat 64 (4096+4*(word+4*(j+1))) := by rw [cPC, show word+4*j+4 = word+4*(j+1) by omega]
    have m31 : m.getReg .x31 = m.getMem (BitVec.ofNat 64 (S+8*(j+1))) >>> 16 := by
      rw [c31, show S+(8*j+8) = S+8*(j+1) by omega]
    have rest := ih (j+1) m (by rw [show j+1+n = j+(n+1) by omega]; exact code) (by omega) mpc
      ((cPost.regs .x7 (by decide) (by decide)).trans sr) (by rw [cPost.regs .x21 (by decide) (by decide)]; exact dr) m31
      (by omega) apart (by omega) (by omega)
    obtain ⟨rRun, rPC, r31, ⟨rRegs, rCopy, rFrame⟩⟩ := rest
    have total : fixesRunO o j (n+1) s = fixesRunO o (j+1) n m := rfl
    rw [total]
    refine ⟨?_, by rw [rPC]; congr 2; omega, by rw [r31, show S+8*(j+1+n) = S+8*(j+(n+1)) by omega],
      ⟨fun r h g => (rRegs r h g).trans (cPost.regs r h g), ?_, ?_⟩⟩
    · rw [show 4*(n+1) = 4+4*n by omega]; exact cRun.next rRun
    · have tail : ByteCopy m (fixesRunO o (j+1) n m) (S+8*j+2+8) (T+8*j+2+8) (8*n) := by
        rw [show S+8*j+2+8 = S+8*(j+1)+2 by omega, show T+8*j+2+8 = T+8*(j+1)+2 by omega]
        exact rCopy
      rw [show 8*(n+1) = 8+8*n by omega]
      exact copy_extend cPost.bytes tail (by omega) (by unfold MEMORY_BYTES at room; omega)
    · intro q below
      rw [rFrame q (by omega)]
      exact cPost.below q (by omega)

/-- `sw x31,k+2(x21)` with `x31 = D_k >>> 16`: the source bytes `k+2 .. k+5` land at `T+k+2`. -/
theorem fix_wordO (o : Nat) (word k S T : Nat) (s : MachineState) (code : Decodes word (.SW .x21 .x31 (BitVec.ofNat 12 (o+(k+2)))))
    (fits : word+1 ≤ 3524) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (dr : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = s.getMem (BitVec.ofNat 64 (S+k)) >>> 16)
    (immK : o+(k+2) < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k+2) % 8 = 0)
    (apart : S+k+8 ≤ T+k+2) (tf : T+k+6 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (fixWordO o k s) 1 ∧
    (fixWordO o k s).pc = BitVec.ofNat 64 (4096+4*(word+1)) ∧
    (fixWordO o k s).getReg .x31 = (fixWordO o k s).getMem (BitVec.ofNat 64 (S+k)) >>> 16 ∧
    MergePost s (fixWordO o k s) (S+k+2) (T+k+2) 4 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  let D := s.getMem (BitVec.ofNat 64 (S+k))
  have dstAddr : s.getReg .x21 + signExtend12 (BitVec.ofNat 12 (o+(k+2))) = BitVec.ofNat 64 (T+(k+2)) :=
    dst_off _ o (k+2) T dr (by omega)
  have tMem : (fixWordO o k s).mem = (s.setWord32 (BitVec.ofNat 64 (T+(k+2))) ((D >>> 16).truncate 32)).mem := by
    simp only [fixWordO, execInstrBr, MachineState.setPC, dstAddr, h31]
    all_goals rfl
  have tR (r : Reg) : (fixWordO o k s).getReg r = s.getReg r := by
    simp only [fixWordO, execInstrBr, MachineState.getReg_setPC, reg_setWord32]
  have word2 : (T+(k+2)) % 4 = 0 := by omega
  have below (q : Word) (hq : q.toNat < (T+k+2) - (T+k+2) % 8) : (fixWordO o k s).getMem q = s.getMem q := by
    rw [getMem_congr tMem q]
    unfold MachineState.setWord32; dsimp only
    apply MachineState.getMem_setMem_ne
    intro same
    have := align_nat (T+(k+2)) (by omega)
    rw [← same] at this
    omega
  have valid : memoryArgumentsValid s (.SW .x21 .x31 (BitVec.ofNat 12 (o+(k+2)))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [dstAddr]; exact access_ok _ _ word2 (by omega)
  refine ⟨run_step s word _ (by omega) pc code rfl valid, pcStep' s word 0 (by simpa using pc), ?_,
    ⟨fun r _ _ => tR r, ⟨fun i hi => ?_, fun q out => ?_⟩, below⟩⟩
  · rw [tR, h31, below (BitVec.ofNat 64 (S+k)) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  · have hit := put_word_hit s (T+(k+2)) i ((D >>> 16).truncate 32) word2 hi (by omega)
    rw [show T+(k+2)+i = T+k+2+i by omega] at hit
    rw [show (fixWordO o k s).getByte (BitVec.ofNat 64 (T+k+2+i)) =
        (s.setWord32 (BitVec.ofNat 64 (T+(k+2))) ((D >>> 16).truncate 32)).getByte (BitVec.ofNat 64 (T+k+2+i)) by
      simp only [MachineState.getByte, MachineState.getMem, tMem], hit, bits_mid D i hi,
      ← byte_at s (S+k) (2+i) sa (by omega) (by omega), show S+k+(2+i) = S+k+2+i by omega]
  · rw [show (fixWordO o k s).getByte q =
        (s.setWord32 (BitVec.ofNat 64 (T+(k+2))) ((D >>> 16).truncate 32)).getByte q by
      simp only [MachineState.getByte, MachineState.getMem, tMem]]
    exact put_word_miss s (T+(k+2)) _ word2 (by omega) q (fun j hj => by
      have := out j hj; rwa [show T+k+2+j = T+(k+2)+j by omega] at this)

/-- `srli x31,x31,32; sh x31,k+6(x21)` with `x31 = D_k >>> 16`: the source bytes `k+6, k+7` land at `T+k+6`. -/
theorem fix_halfO (o : Nat) (word k S T : Nat) (s : MachineState) (code : FixHalfAtO o word k)
    (fits : word+2 ≤ 3524) (pc : s.pc = BitVec.ofNat 64 (4096+4*word))
    (dr : s.getReg .x21 + BitVec.ofNat 64 o = BitVec.ofNat 64 T)
    (h31 : s.getReg .x31 = s.getMem (BitVec.ofNat 64 (S+k)) >>> 16)
    (immK : o+(k+6) < 2048) (sa : (S+k) % 8 = 0) (ta : (T+k+2) % 8 = 0)
    (tf : T+k+8 ≤ MEMORY_BYTES) (sf : S+k+8 ≤ MEMORY_BYTES) :
    RunsOpeningBlock s (fixHalfO o k s) 2 ∧
    (fixHalfO o k s).pc = BitVec.ofNat 64 (4096+4*(word+2)) ∧
    MergePost s (fixHalfO o k s) (S+k+6) (T+k+6) 2 := by
  have ram : MEMORY_BYTES < 2^64 := by decide
  let D := s.getMem (BitVec.ofNat 64 (S+k))
  let a := execInstrBr s (.SRLI .x31 .x31 32)
  have aR (r : Reg) (h : r ≠ .x31) : a.getReg r = s.getReg r := by
    simp only [a, execInstrBr, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  have a31 : a.getReg .x31 = (D >>> 16) >>> 32 := by
    simp only [a, execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x31 ≠ .x0),
      h31]
    rfl
  have aMem : a.mem = s.mem := by simp only [a, execInstrBr, MachineState.setPC, mem_setReg']
  have dstAddr : a.getReg .x21 + signExtend12 (BitVec.ofNat 12 (o+(k+6))) = BitVec.ofNat 64 (T+(k+6)) := by
    rw [aR .x21 (by decide)]; exact dst_off _ o (k+6) T dr (by omega)
  have even6 : (T+(k+6)) % 2 = 0 := by omega
  let u := ((D >>> 16) >>> 32).truncate 16
  have tMem : (fixHalfO o k s).mem = (s.setHalfword (BitVec.ofNat 64 (T+(k+6))) u).mem := by
    rw [show fixHalfO o k s = execInstrBr a (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6)))) from rfl]
    simp only [execInstrBr, MachineState.setPC, dstAddr, a31]
    unfold MachineState.setHalfword
    simp only [MachineState.setMem, MachineState.getMem, aMem]
    all_goals rfl
  have tR (r : Reg) (h : r ≠ .x31) : (fixHalfO o k s).getReg r = s.getReg r := by
    simp only [fixHalfO, execInstrBr, MachineState.getReg_setPC, reg_setHalfword]; exact aR r h
  obtain ⟨cSR, cSH⟩ := code
  have valid : memoryArgumentsValid a (.SH .x21 .x31 (BitVec.ofNat 12 (o+(k+6)))) = true := by
    unfold memoryArgumentsValid; simp only [memAccess]; rw [dstAddr]; exact access_ok _ _ even6 (by omega)
  have pa : a.pc = BitVec.ofNat 64 (4096+4*(word+1)) := pcStep' s word 0 (by simpa using pc)
  have r1 := run_step s word _ (by omega) pc cSR rfl rfl
  have r2 := run_step a (word+1) _ (by omega) pa cSH rfl valid
  refine ⟨r1.next r2, pcStep' a word 1 pa, ⟨fun r h _ => tR r h, ⟨fun i hi => ?_, fun q out => ?_⟩, fun q hq => ?_⟩⟩
  · have hit := put_half_hit s (T+(k+6)) i u even6 hi (by omega)
    rw [show T+(k+6)+i = T+k+6+i by omega] at hit
    rw [show (fixHalfO o k s).getByte (BitVec.ofNat 64 (T+k+6+i)) =
        (s.setHalfword (BitVec.ofNat 64 (T+(k+6))) u).getByte (BitVec.ofNat 64 (T+k+6+i)) by
      simp only [MachineState.getByte, MachineState.getMem, tMem], hit, bits_high D i hi,
      ← byte_at s (S+k) (6+i) sa (by omega) (by omega), show S+k+(6+i) = S+k+6+i by omega]
  · rw [show (fixHalfO o k s).getByte q = (s.setHalfword (BitVec.ofNat 64 (T+(k+6))) u).getByte q by
      simp only [MachineState.getByte, MachineState.getMem, tMem]]
    exact put_half_miss s (T+(k+6)) u even6 (by omega) q (fun j hj => by
      have := out j hj; rwa [show T+k+6+j = T+(k+6)+j by omega] at this)
  · rw [getMem_congr tMem q]
    unfold MachineState.setHalfword; dsimp only
    apply MachineState.getMem_setMem_ne
    intro same
    have := align_nat (T+(k+6)) (by omega)
    rw [← same] at this
    omega


end TwoPermutationPrototype.QuadOpening
