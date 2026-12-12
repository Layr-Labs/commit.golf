import CommitGolfCandidate.W64OpeningPositions
import CommitGolfCandidate.W64OpenMemory

set_option pp.maxSteps 180

-- W64ReplayHandoff
namespace CommitGolfCandidate.W64.Handoff
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening (indexAt virtualTd virtual_slice word_at actual_layout input_trapdoor_slice)
open ReplayStep Initial Seg
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 350000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode virtualTd

theorem end_pointer (n : Nat) (bound : n≤16777216) :
    (BitVec.ofNat 64 n <<< (3:Nat))+GroupedOpening.indexAt 0=GroupedOpening.indexAt (0+n) := by
  have pow : BitVec.twoPow 64 3=BitVec.ofNat 64 (2^3) := by
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_twoPow,BitVec.toNat_ofNat]
  unfold GroupedOpening.indexAt
  rw [BitVec.shiftLeft_eq_mul_twoPow,pow,←BitVec.ofNat_mul,←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64);omega

theorem initial_count (td : TD) (p : Positions) : (orig td p).getReg .x16=BitVec.ofNat 64 p.card := rfl
theorem initial_index (td : TD) (p : Positions) : (orig td p).getReg .x13=GroupedOpening.indexAt 0 := rfl

theorem start (td : TD) (p : Positions) (nz : 0< p.card) : LoopAt 0 p.card (beginAt td p) := by
  have ⟨pc,base,b18,b22,b23,b24,b25,stride,e31,index_,size,kind,mode⟩:=OpeningCode.entry_regs (orig td p) rfl (nonzero td p nz)
  refine ⟨by simpa only [beginAt,loopPC,ite_eq_right (Nat.ne_of_gt nz)] using pc,index_,?_,base,stride,mode,size,kind,?_⟩
  · have c16 : (orig td p).getReg .x16=BitVec.ofNat 64 p.card := initial_count td p
    have c13 : (orig td p).getReg .x13=GroupedOpening.indexAt 0 := initial_index td p
    unfold beginAt;rw [e31,c16,c13];exact end_pointer _ (GroupedOpening.Layout2.card_bound p)
  intro i;fin_cases i
  · exact b22.trans (by decide +kernel)
  · exact b23.trans (by decide +kernel)
  · exact b24.trans (by decide +kernel)
  · exact b25.trans (by decide +kernel)
  · exact b18.trans (by decide +kernel)

private theorem discharge_regs (q : Reg) (w : q∉wild) (s20 : q≠.x20) (s21 : q≠.x21) : q∉positionWrites :=
  (show ∀ q : Reg, q∉wild → q≠.x20 → q≠.x21 → q∉positionWrites by intro x;cases x <;> decide +kernel) q w s20 s21

private theorem abi_at (td : TD) (p : Positions) (nz : 0< p.card) (s : MachineState) (h : Heap)
    (m : MemoryAt (beginAt td p) s h) (keep : ∀ q, q∉positionWrites → s.getReg q=(beginAt td p).getReg q) :
    ABI (orig td p) s := by
  have initial:=entry_abi (orig td p) (nonzero td p nz)
  refine ⟨?_,(keep .x8 (by decide)).trans initial.s0,fun q a b c d e => (keep q (discharge_regs q a d e)).trans
    (initial.stable q a b c d e)⟩
  have frame:=m.outside (8*12) 8 (by omega) (Or.inl (by unfold treeWord;omega))
  exact (read_word s 12).symm.trans (frame.trans ((read_word _ 12).trans initial.saved))

private theorem initial_regs (a : Submission) (td td' : BitVec (8*a.sizes.trapdoor)) (p : Positions) (q : Reg) :
    (a.initialState .opening (td,p)).getReg q=(a.initialState .opening (td',p)).getReg q := by
  have initial (mem : Word → Word) : ({ initialMachine with mem := mem } : MachineState).getReg q=initialMachine.getReg q := rfl
  simp only [Submission.initialState,Opening.getReg_setReg,inputCount,inputProofLength,initial]

theorem relation (td : TD) (p : Positions) (nz : 0< p.card) (s : MachineState) (heap : Heap)
    (m : MemoryAt (beginAt td p) s heap) (keep : ∀ q, q∉positionWrites → s.getReg q=(beginAt td p).getReg q) :
    WriterFrame.RelOn WriterFrame.dirty (returned s) (WriterFrame.pre6 (orig (virtualTd (returned s)) p)) := by
  let vt:=virtualTd (returned s)
  have mem := m.congr (return_mem s)
  have matchWords:=Snapshot.memory (returned s) td p (by
    intro a fit alg visible apart
    have frame:=mem.outside a 8 (by omega)
      (by rcases apart with lo|hi
          · left;change a+8≤4294971424;exact lo
          · right;change 4294971424+5100273664≤ a at hi;unfold treeWord;omega)
    rw [word_at _ _ alg,word_at _ _ alg] at frame
    apply frame.trans
    apply entry_outside _ (nonzero td p nz)
    intro eq;have v:=congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] at v
    change a=96 at v;omega)
  refine ⟨?_,?_,fun a h => ?_⟩
  · rw [WriterFrame.pre6_pc _ rfl (nonzero vt p nz)];rfl
  · intro q out
    have w : q∉wild := (show ∀ x : Reg, x∉WriterFrame.dirty → x∉wild by intro x;cases x <;> decide) q out
    have n18 : q≠.x18 := fun e => out (e ▸ List.mem_cons_self ..)
    rw [return_regs _ _ (abi_at td p nz s heap m keep) q w,WriterFrame.pre6_regs _ q n18]
    have same : ∀ x, (orig td p).getReg x=(orig vt p).getReg x := initial_regs K1Artifact.submission td vt p
    simp only [atRow716,same] <;> rfl
  · rw [show (WriterFrame.pre6 (orig vt p)).getMem a=(orig vt p).getMem a from
      congrFun (WriterFrame.pre6_mem (orig vt p)) a]
    exact matchWords a h

private theorem beginHeap (td : TD) (p : Positions) (nz : 0< p.card) (o : Oracle) :
    MemoryAt (beginAt td p) (returned (fixedPositions o p p.card 0 (beginAt td p))) (replayHeap o td (p.sort (· ≤ ·))) := by
  have h:=fixed_positions_memory o td (beginAt td p) (beginAt td p) p p.card 0 (by omega) (start td p nz) _
    (cells td p nz) (pairs td p nz) (index td p nz)
  rw [all_entries] at h
  exact h.congr (return_mem ..)

theorem snapshot (o : Oracle) (td : TD) (p : Positions) (nz : 0< p.card) :
    virtualTd (returned (fixedPositions o p p.card 0 (beginAt td p)))=virtual o td p := by
  have length : LENGTH=16777216 := rfl
  let s:=returned (fixedPositions o p p.card 0 (beginAt td p))
  have h:=beginHeap td p nz o
  apply Snapshot.virtual_eq o td p s h.nodes
  intro q lo hi
  have room : 8*q+8≤5100273664 := by omega
  have sl:=virtual_slice s (8*q) 8 (by change 8*q+8≤5100273664;exact room)
  rw [show 8*(8*q)=64*q by omega] at sl
  apply sl.trans
  have stable:=h.outside (GroupedOpening.trapdoorBase+8*q) 8 (by unfold GroupedOpening.trapdoorBase;omega)
    (Or.inr (by unfold treeWord GroupedOpening.trapdoorBase;omega))
  have old : readBuffer (orig td p) (GroupedOpening.trapdoorBase+8*q) 8=td.extractLsb' (8*(8*q)) 64 :=
    input_trapdoor_slice K1Artifact.submission actual_layout td p (8*q) 8 room
  rw [show 8*(8*q)=64*q by omega] at old
  exact stable.trans ((above td p nz _ _ (by unfold GroupedOpening.trapdoorBase;omega)
    (by unfold GroupedOpening.trapdoorBase;omega)).trans old)

end CommitGolfCandidate.W64.Handoff
