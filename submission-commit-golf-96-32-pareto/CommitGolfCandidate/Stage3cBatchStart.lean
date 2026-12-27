import CommitGolfCandidate.Stage3cBatchLoop
set_option Elab.async false
namespace CommitGolfCandidate.Chained.BinaryMachine.Open
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
open Late (Levels SaltTape)
open Writer (widths)
/-- The tag field's 8 bytes: the first opened leaf's tag, from its own window. -/
def tagRaw (salt : SaltTape) (i : Index) : BitVec 64 :=
  if i.val.testBit 0 then (salt i).extractLsb' 0 64 else (salt i).extractLsb' 128 64

theorem tag_read (s : MachineState) (salt : SaltTape) (i : Index) (full : readBuffer s (saltAddress i) 24 = salt i) :
    readBuffer s (tagAddress i.val) 8 = tagRaw salt i := by
  have h := i.isLt; change i.val < 16777216 at h
  unfold tagRaw
  by_cases odd : i.val.testBit 0
  · rw [if_pos odd, ← full]
    have e : tagAddress i.val = saltAddress i + 0 := by
      have m : i.val % 2 = 1 := by rw [Nat.testBit_zero] at odd; simpa using odd
      unfold tagAddress saltAddress; (rw [m]) <;> omega
    rw [e, ← read_buffer_slice s (saltAddress i) 24 0 8 (by decide)]
  · rw [if_neg odd, ← full]
    have e : tagAddress i.val = saltAddress i + 16 := by
      have m : i.val % 2 = 0 := by rw [Nat.testBit_zero] at odd; simpa using odd
      unfold tagAddress saltAddress; (rw [m]) <;> omega
    rw [e, ← read_buffer_slice s (saltAddress i) 24 16 8 (by decide)]

def tagField (salt : SaltTape) (xs : List Index) : Binary.Field := ⟨64,Binary.baseTag salt xs⟩

theorem base_tag_first (salt : SaltTape) (xs : List Index) (ne : xs ≠ []) :
    Binary.baseTag salt xs = (tagRaw salt (ix xs 0)).toNat := by
  cases xs with
  | nil => exact absurd rfl ne
  | cons i rest =>
    change Binary.tagAt salt i = _
    unfold Binary.tagAt tagRaw ix
    simp only [List.getElem?_cons_zero, Option.getD_some]
    all_goals (split <;> rfl)

def tagSteps := 9+emitCycles .tag 0

theorem jal_mem (s : MachineState) (imm : BitVec 21) : (execInstrBr s (.JAL .x0 imm)).mem=s.mem := rfl

theorem tail_jump (w : MachineState) (wp : w.pc=pcAt 947) :
    ∃ t,Runs w t 2 2 ∧ t.pc=pcAt 127 ∧ t.mem=w.mem ∧ t.getReg .x22=W 128 ∧ ∀ q,q≠.x22 → t.getReg q=w.getReg q := by
  let z := execInstrBr w (.ADDI .x22 .x0 128)
  let t := execInstrBr z (.JAL .x0 2093868)
  have zp : z.pc = pcAt 948 := by change w.pc+4=_;rw [wp];rfl
  have r3 : Runs w z 1 1 := fun fuel=>execute_ordinary_step _ _ _ _ _ _
    (site (p:=.opening) (n:=947) (op:=.ADDI .x22 .x0 128) (by decide) (by rfl) w wp) rfl
  have r4 : Runs z t 1 1 := fun fuel=>execute_ordinary_step _ _ _ _ _ _
    (site (p:=.opening) (n:=948) (op:=.JAL .x0 2093868) (by decide) (by rfl) z zp) rfl
  refine ⟨t,r3.trans r4,?_,rfl,?_,?_⟩
  · change z.pc+signExtend21 2093868=_;rw [zp];decide
  · change ((((w.setReg .x22 _).setPC _).setReg .x0 _).setPC _).getReg .x22 = _
    rw [MachineState.getReg_setPC]
    change ((w.setReg .x22 _).setPC _).getReg .x22 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    rfl
  · intro q ne
    cases q <;> first | rfl | exact absurd rfl ne

attribute [local irreducible] emitted tagStart in
theorem batch_start (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (agree : TrapdoorAgrees td tree salt)
    (batch : ps.card=128) :
    ∃ t,Runs (initial td ps) t (100+tagSteps) (100+tagSteps+3) ∧ BatchRegs t 0 (indices ps).length ∧
      FieldCursor tree t [tagField salt (indices ps)] ∧ InputRows t (indices ps) [] tree salt := by
  obtain ⟨s,head,pc,regs,table,cap,src,marks⟩:=enter_initial td ps tree salt agree (by omega)
  simp only [batch,decide_true,ite_true] at head pc regs
  have len : (indices ps).length=128 := by simpa only [indices,Finset.length_sort] using batch
  have size : (indices ps).length≤LENGTH := by rw [len]; decide
  let xs := indices ps
  let i := ix xs 0
  -- jump to the prologue
  let s1 := execInstrBr s (.JAL .x0 3252)
  have r1 : Runs s s1 1 1 := fun fuel=>execute_ordinary_step _ _ _ _ _ _
    (site (p:=.opening) (n:=126) (op:=.JAL .x0 3252) (by decide) (by rfl) s pc) rfl
  have p1 : s1.pc=pcAt 939 := by change s.pc+signExtend21 3252=_;rw [pc];decide
  have k1 (q : Reg) : s1.getReg q=s.getReg q := by
    change ((s.setReg .x0 _).setPC _).getReg q = _
    rw [MachineState.getReg_setPC]; cases q <;> rfl
  have m1 : s1.mem=s.mem := jal_mem s 3252
  -- the tag address
  obtain ⟨r2,p2,src2,m2,k2⟩ := tag_lookup s1 i p1 ((k1 _).trans regs.indices)
    ((show wordAt s1 indexBase = wordAt s indexBase by simp only [wordAt,MachineState.getMem,m1]).trans
      (by have h := src.index 0 (by rw [len]; decide); rw [Nat.mul_zero, Nat.add_zero] at h; exact h)) ((k1 _).trans regs.salts)
  let u := tagStart s1
  have eq : u.mem=s.mem := m2.trans m1
  have ku (q : Reg) (h6 : q ≠ .x6) (h7 : q ≠ .x7) (h10 : q ≠ .x10) (h14 : q ≠ .x14) : u.getReg q=s.getReg q :=
    (k2 q h6 h7 h10 h14).trans (k1 q)
  have c0 : FieldCursor tree u [] := ⟨(ku _ (by decide) (by decide) (by decide) (by decide)).trans regs.dest,
    (ku _ (by decide) (by decide) (by decide) (by decide)).trans (regs.pending rfl).2,
    (ku _ (by decide) (by decide) (by decide) (by decide)).trans (regs.constants rfl).2,
    fun _=>Writer.prefix_zero u proofBase ((ku _ (by decide) (by decide) (by decide) (by decide)).trans regs.dest)
      ((ku _ (by decide) (by decide) (by decide) (by decide)).trans (regs.pending rfl).2)
      ((ku _ (by decide) (by decide) (by decide) (by decide)).trans (regs.pending rfl).1)⟩
  have hi := i.isLt; change i.val < 16777216 at hi
  have al : tagAddress i.val % 8 = 0 := by unfold tagAddress rowBase; omega
  have below : tagAddress i.val+32≤proofBase := by unfold tagAddress rowBase proofBase; omega
  have data : InputRows s xs [] tree salt:=⟨src,cap,fun j hj=>marks j (by omega)⟩
  have written:=put_field u .tag [] tree (tagAddress i.val) 8 (tagRaw salt i) c0 p2 src2 al below (by decide)
    (fun _=>(tagRaw salt i).isLt) ((read_congr_mem u s _ 8 eq).trans (tag_read s salt i (src.salts i))) (by decide)
  let w := emitted .tag 0 u
  have wp : w.pc = pcAt 947 := written.pc
  -- set the record counter and return to the loop
  obtain ⟨t,r34,ep,tm,t22,kt⟩:=tail_jump w wp
  have outer (q : Reg) (h : q∈outerRegs) (ne : q≠.x22) : t.getReg q=s.getReg q := by
    apply (kt q ne).trans
    apply (written.outer q h).trans
    apply ku q <;> intro e <;> subst q <;> simp [outerRegs] at h
  have rr : BatchRegs t 0 xs.length := by
    rw [len];refine ⟨ep,(outer _ (by decide) (by decide)).trans table,
      (outer _ (by decide) (by decide)).trans regs.indices,?_,
      (outer _ (by decide) (by decide)).trans regs.salts,(outer _ (by decide) (by decide)).trans regs.start,
      (outer _ (by decide) (by decide)).trans (regs.marks rfl),(outer _ (by decide) (by decide)).trans (regs.constants rfl).1⟩
    rw [t22]
  have cw := written.cursor
  have ct : FieldCursor tree t [tagField salt xs] := by
    have e : (⟨EmitSite.width .tag,(tagRaw salt i).toNat⟩ : Binary.Field) = tagField salt xs := by
      unfold tagField; rw [base_tag_first salt xs (List.ne_nil_of_length_pos (show 0 < (indices ps).length by rw [len]; decide))]; rfl
    rw [List.nil_append, e] at cw
    exact cursor_same cw tm (kt _ (by decide)) (kt _ (by decide)) (kt _ (by decide)) (kt _ (by decide))
  refine ⟨t,?_,rr,ct,inputs_mem (inputs_below (inputs_mem data eq) size written.low) tm⟩
  have all := (((head.trans r1).trans r2).trans written.run).trans r34
  have w0 : widths ([] : List Binary.Field)=0 := rfl
  rw [w0] at all
  have key : ∀ a b c d : Nat,a=c → b=d → Runs (initial td ps) t a b → Runs (initial td ps) t c d := by
    intro a b c d h1 h2 h;subst h1;subst h2;exact h
  exact key _ _ _ _ (by unfold tagSteps;omega) (by unfold tagSteps;omega) all

theorem batch_records (td : Trapdoor) (ps : Positions) (tree : Levels) (salt : SaltTape) (agree : TrapdoorAgrees td tree salt)
    (batch : ps.card=128) :
    let xs:=indices ps
    let n:=recordSteps tree salt 64 xs
    ∃ t,Runs (initial td ps) t (100+tagSteps+n) (100+tagSteps+3+(n+6*128)) ∧ BatchRegs t 128 128 ∧
      FieldCursor tree t (tagField salt xs::recordFields tree salt xs) ∧ InputRows t xs xs tree salt := by
  let xs:=indices ps
  have len : xs.length=128:=by simpa only [xs,indices,Finset.length_sort] using batch
  obtain ⟨u,first,reg,cur,env⟩:=batch_start td ps tree salt agree batch
  obtain ⟨t,all,last,data,input⟩:=batch_loop u xs [] xs tree salt 0 [tagField salt xs] (by rw [len];decide) rfl
    (by rw [len];simp only [Writer.widths,tagField,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega) reg env cur
  rw [len] at all last
  refine ⟨t,first.trans all,last,?_,?_⟩
  · simpa only [List.singleton_append] using data
  · simpa only [List.nil_append] using input
end CommitGolfCandidate.Chained.BinaryMachine.Open
