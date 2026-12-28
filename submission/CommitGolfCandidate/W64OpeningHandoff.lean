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
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode virtualTd

theorem end_pointer (n : Nat) (bound : n≤16777216) :
    (BitVec.ofNat 64 n <<< (3:Nat))+GroupedOpening.indexAt 0=GroupedOpening.indexAt (0+n) := by
  have pow : BitVec.twoPow 64 3=BitVec.ofNat 64 (2^3) := by
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_twoPow,BitVec.toNat_ofNat]
  unfold GroupedOpening.indexAt
  rw [BitVec.shiftLeft_eq_mul_twoPow,pow,←BitVec.ofNat_mul,←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64);omega

/-- The loader computes x2 from the opening data length. Relate the
    restored address to that length without expanding the packed bytes. -/
theorem initial_table (td : TD) (p : Positions) :
    (orig td p).getReg .x2=68719411200 := by
  change BitVec.ofNat 64 (dataBase (K1Artifact.submission.image .opening))=_
  have len : (K1Artifact.submission.image .opening).data.length=65536 :=
    ArtifactEncoding.length_decode 8 K1Artifact.openingData
  rw [dataBase,len]
  decide

theorem initial_count (td : TD) (p : Positions) : (orig td p).getReg .x16=BitVec.ofNat 64 p.card := rfl
theorem initial_index (td : TD) (p : Positions) : (orig td p).getReg .x13=GroupedOpening.indexAt 0 := rfl

theorem start (td : TD) (p : Positions) (nz : 0< p.card) : LoopAt 0 p.card (beginAt td p) := by
  have ⟨pc,base,base1,b18,b26,b27,b14,b21,bp0,bp1,bp2,bp3,bp4,stride,stride2,e31,index_,size,kind,mode,r24,r22,_,x3e⟩ :=
    OpeningCode.entry_regs (orig td p) rfl (nonzero td p nz) rfl rfl
  have m4 : p.card%128<128 := Nat.mod_lt _ (by decide)
  have br (q : Reg) (a : q≠.x7) (b : q≠.x17) (c : q≠.x29) := begin_reg td p nz q a b c
  refine ⟨?_,?_,?_,
    (br .x28 (by decide) (by decide) (by decide)).trans base,
    (br .x20 (by decide) (by decide) (by decide)).trans base1,
    (br .x30 (by decide) (by decide) (by decide)).trans stride,
    (br .x4 (by decide) (by decide) (by decide)).trans stride2,
    (br .x5 (by decide) (by decide) (by decide)).trans mode,
    (br .x11 (by decide) (by decide) (by decide)).trans size,
    (br .x13 (by decide) (by decide) (by decide)).trans kind,
    ?_,?_,
    (br .x3 (by decide) (by decide) (by decide)).trans x3e,
    (br .x9 (by decide) (by decide) (by decide)).trans (OpeningCode.saved_abi _ (nonzero td p nz))⟩
  · rw [beginAt,OpeningCode.dispatched_pc _ _ m4 (entered_pc td p nz) (entered_low td p nz)]
    unfold loopPC;rw [if_neg (Nat.ne_of_gt nz)]
    simp only [OpeningCode.dispTarget,OpeningCode.entryCopy,copyPC,copyOf]
  · have d:=OpeningCode.dispatched_cursor _ _ m4 (entered_pc td p nz) (entered_low td p nz)
    have e : (copyOf p.card).val=OpeningCode.entryCopy (p.card%128) := by simp [copyOf,OpeningCode.entryCopy]
    rw [e];exact d.trans (index_.trans (initial_index td p))
  · have c16 : (orig td p).getReg .x16=BitVec.ofNat 64 p.card := initial_count td p
    have c13 : (orig td p).getReg .x13=GroupedOpening.indexAt 0 := initial_index td p
    rw [br .x31 (by decide) (by decide) (by decide)]
    unfold entered;rw [e31,c16,c13];exact end_pointer _ (GroupedOpening.Layout2.card_bound p)
  · intro i;fin_cases i
    · exact (br _ (by decide) (by decide) (by decide)).trans (b26.trans (by decide +kernel))
    · exact (br _ (by decide) (by decide) (by decide)).trans (b27.trans (by decide +kernel))
    · exact (br _ (by decide) (by decide) (by decide)).trans (b14.trans (by decide +kernel))
    · exact (br _ (by decide) (by decide) (by decide)).trans (b21.trans (by decide +kernel))
    · exact (br _ (by decide) (by decide) (by decide)).trans (b18.trans (by decide +kernel))
  · intro i;fin_cases i
    · exact (br _ (by decide) (by decide) (by decide)).trans (bp0.trans (by decide +kernel))
    · exact (br _ (by decide) (by decide) (by decide)).trans (bp1.trans (by decide +kernel))
    · exact (br _ (by decide) (by decide) (by decide)).trans (bp2.trans (by decide +kernel))
    · exact (br _ (by decide) (by decide) (by decide)).trans (bp3.trans (by decide +kernel))
    · exact (br _ (by decide) (by decide) (by decide)).trans (bp4.trans (by decide +kernel))

private theorem discharge_regs (q : Reg) (w : q∉wild) (s20 : q≠.x20) (s21 : q≠.x21) : q∉positionWrites :=
  (show ∀ q : Reg, q∉wild → q≠.x20 → q≠.x21 → q∉positionWrites by intro x;cases x <;> decide +kernel) q w s20 s21

private theorem abi_at (td : TD) (p : Positions) (nz : 0< p.card) (s : MachineState) (h : Heap)
    (m : MemoryAt (beginAt td p) s h) (keep : ∀ q, q∉positionWrites → s.getReg q=(beginAt td p).getReg q) :
    ABI (orig td p) s := by
  have initial:=entry_abi (orig td p) (nonzero td p nz)
  have br (q : Reg) (a : q≠.x7) (b : q≠.x17) (c : q≠.x29) := begin_reg td p nz q a b c
  exact ⟨(keep .x9 (by decide)).trans ((br .x9 (by decide) (by decide) (by decide)).trans initial.s1),
    (keep .x8 (by decide)).trans ((br .x8 (by decide) (by decide) (by decide)).trans initial.s0),
    fun q a b c d e => (keep q (discharge_regs q a d e)).trans
      ((br q (by intro h;subst h;exact a (by decide)) (by intro h;subst h;exact a (by decide)) (by intro h;subst h;exact a (by decide))).trans
        (initial.stable q a b c d e))⟩

private theorem initial_regs (a : Submission) (td td' : BitVec (8*a.sizes.trapdoor)) (p : Positions) (q : Reg) :
    (a.initialState .opening (td,p)).getReg q=(a.initialState .opening (td',p)).getReg q := by
  have initial (mem : Word → Word) : ({ initialMachine with mem := mem } : MachineState).getReg q=initialMachine.getReg q := rfl
  simp only [Submission.initialState,Opening.getReg_setReg,inputCount,inputProofLength,initial]

theorem final_cursor (s : MachineState) (j : Nat) (st : LoopAt j 0 s) : s.getReg .x17=GroupedOpening.indexAt j := by
  have h:=st.indexPtr
  rw [show (copyOf 0).val=0 from rfl,show (BitVec.ofNat 64 (8*0) : Word)=0#64 from rfl,BitVec.add_zero] at h
  exact h

theorem relation (td : TD) (p : Positions) (nz : 0< p.card) (s : MachineState) (heap : Heap)
    (m : MemoryAt (beginAt td p) s heap) (keep : ∀ q, q∉positionWrites → s.getReg q=(beginAt td p).getReg q)
    (fin : s.getReg .x17=GroupedOpening.indexAt (0+p.card)) :
    WriterFrame.RelOn WriterFrame.dirty (returned s) (WriterFrame.pre6 (orig (virtualTd (returned s)) p)) := by
  let vt:=virtualTd (returned s)
  have mem := m.congr (return_mem s)
  have matchWords:=Snapshot.memory (returned s) td p (by
    intro a fit alg visible apart
    have frame:=mem.outside a 8 (by omega)
      (by rcases apart with lo|hi
          · left;change a+8≤4294971424;exact lo
          · right;change 4294971424+5100273664≤ a at hi;unfold treeWord;omega) (by omega)
    rw [word_at _ _ alg,word_at _ _ alg] at frame
    apply frame.trans
    refine (congrFun (begin_mem td p nz) _).trans ?_
    apply entry_outside _ (nonzero td p nz)
    intro eq;have v:=congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] at v
    change a=96 at v;omega)
  refine ⟨?_,?_,fun a h => ?_⟩
  · rw [WriterFrame.pre6_pc _ rfl (nonzero vt p nz)];rfl
  · intro q out
    have n18 : q≠.x18 := fun e => out (e ▸ List.mem_cons_self ..)
    rw [WriterFrame.pre6_regs _ q n18]
    have same : ∀ x, (orig td p).getReg x=(orig vt p).getReg x := initial_regs K1Artifact.submission td vt p
    by_cases sp : q=.x24 ∨ q=.x22
    · have kq : (returned s).getReg q=(entered td p).getReg q := by
        have np : q∉positionWrites := by rcases sp with h|h <;> subst h <;> decide
        have z : q≠.x0 := by rcases sp with h|h <;> subst h <;> decide
        have a : q≠.x20 := by rcases sp with h|h <;> subst h <;> decide
        have c : q≠.x21 := by rcases sp with h|h <;> subst h <;> decide
        have n : q∉newRegs := by rcases sp with h|h <;> subst h <;> decide
        have a7 : q≠.x7 := by rcases sp with h|h <;> subst h <;> decide
        have a17 : q≠.x17 := by rcases sp with h|h <;> subst h <;> decide
        have a29 : q≠.x29 := by rcases sp with h|h <;> subst h <;> decide
        exact (return_other s q z a c n).trans ((keep q np).trans (begin_reg td p nz q a7 a17 a29))
      have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r24,r22,_,_⟩ :=
        OpeningCode.entry_regs (orig td p) rfl (nonzero td p nz) rfl rfl
      have x12 : ∀ t, (orig t p).getReg .x12=4294971424 := fun _ => rfl
      rw [kq]
      rcases sp with h|h <;> subst h <;> simp only [WriterFrame.at732,entered] <;> simp
      · exact r24.trans ((show (4831842336:Word)=4294971424+536870912#64 by decide).trans
          (congrArg (fun v : Word => v+536870912#64) (x12 _).symm))
      · exact r22.trans ((show (9126809632:Word)=4294971424+536870912#64+4294967296#64 by decide).trans
          (congrArg (fun v : Word => v+536870912#64+4294967296#64) (x12 _).symm))
    by_cases h17 : q=.x17
    · subst q
      rw [return_other s .x17 (by decide) (by decide) (by decide) (by decide),fin,
        show WriterFrame.at732 (orig vt p) .x17=(orig vt p).getReg .x13+((orig vt p).getReg .x16 <<< (3:Nat)) from rfl,
        ←same,←same,initial_index,initial_count,BitVec.add_comm]
      exact (end_pointer _ (GroupedOpening.Layout2.card_bound p)).symm
    · have w : q∈newRegs ∨ q∉wild := (show ∀ x : Reg, x∉WriterFrame.dirty → ¬(x=.x24 ∨ x=.x22) →
          x≠.x17 → x∈newRegs ∨ x∉wild by intro x;cases x <;> decide) q out sp h17
      rw [return_regs _ _ (abi_at td p nz s heap m keep) q w]
      cases q <;> first
        | (exfalso; exact out (by decide))
        | (exfalso; exact sp (by decide))
        | (exfalso; exact h17 rfl)
        | (simp only [atRow732, WriterFrame.at732, reduceCtorEq, or_self, or_false, false_or, ite_true, ite_false, same]; try rfl)
      exact (initial_table (virtualTd (returned s)) p).symm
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
    (Or.inr (by unfold treeWord GroupedOpening.trapdoorBase;omega)) (Or.inr (by unfold GroupedOpening.trapdoorBase;omega))
  have old : readBuffer (orig td p) (GroupedOpening.trapdoorBase+8*q) 8=td.extractLsb' (8*(8*q)) 64 :=
    input_trapdoor_slice K1Artifact.submission actual_layout td p (8*q) 8 room
  rw [show 8*(8*q)=64*q by omega] at old
  exact stable.trans ((above td p nz _ _ (by unfold GroupedOpening.trapdoorBase;omega)
    (by unfold GroupedOpening.trapdoorBase;omega)).trans old)

end CommitGolfCandidate.W64.Handoff
