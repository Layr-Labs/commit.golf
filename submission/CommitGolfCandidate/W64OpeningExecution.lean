import CommitGolfCandidate.W64OpeningHandoff
import CommitGolfCandidate.W64WriterStart

set_option pp.maxSteps 180

-- W64EpilogueRows: the epilogue's copies of donor rows 732..738, its jump to row 4096, and row 4096
namespace CommitGolfCandidate.W64.EpilogueRows
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false

/-- Donor rows 732..738: the table-entry mask and the three key words of the generator input. -/
def keyOps : List Instr := [.SRLI .x1 .x4 48,.LD .x31 .x22 8,.SD .x10 .x31 8,.LD .x31 .x22 16,.SD .x10 .x31 16,
  .LD .x31 .x22 24,.SD .x10 .x31 24]

def rowsFrom : Nat → List Instr → List Row
  | _,[] => []
  | i,op::ops => (i,op)::rowsFrom (i+1) ops

/-- The epilogue's last eight words (13154..13161) and donor rows 4096..4098 (skipping 4095). -/
def epiRows : List Row := rowsFrom 13154 keyOps++[(13161,.JAL .x0 2060892),(4096,.ADDI .x19 .x19 132),(4097,.ADDI .x25 .x9 0),(4098,.SUB .x9 .x9 .x26)]

theorem tail_eq : WriterFrame.tailRows=rowsFrom 732 keyOps++[(739,.JAL .x0 13424),(4095,.SRLI .x19 .x19 1),(4096,.ADDI .x19 .x19 132),(4097,.ADDI .x25 .x9 0),(4098,.SUB .x9 .x9 .x26)] := rfl

/-- An instruction whose effect does not depend on the program counter (other than advancing it by 4). -/
def Shiftable (op : Instr) := ∀ (s : MachineState) (a : Word), execInstrBr (s.setPC a) op=(execInstrBr s op).setPC (a+4)

theorem key_shiftable : ∀ op∈keyOps, Shiftable op := by
  intro op h
  simp only [keyOps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s a <;> rfl

theorem key_valid : ∀ op∈keyOps, plain op=true ∧ ∀ (s : MachineState) (a : Word),
    memoryArgumentsValid (s.setPC a) op=memoryArgumentsValid s op := by
  intro op h
  simp only [keyOps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,fun s a => rfl⟩

theorem fold_shift (ops : List Instr) (h : ∀ op∈ops, Shiftable op) (s : MachineState) (a : Word) :
    ops.foldl execInstrBr (s.setPC a)=(ops.foldl execInstrBr s).setPC (a+BitVec.ofNat 64 (4*ops.length)) := by
  induction ops generalizing s a with
  | nil => simp only [List.foldl_nil,List.length_nil,Nat.mul_zero,BitVec.add_zero]
  | cons op ops ih =>
    simp only [List.foldl_cons]
    rw [h op (List.mem_cons_self ..) s a,ih (fun o m => h o (List.mem_cons_of_mem _ m))]
    congr 1
    rw [BitVec.add_assoc,show (4:Word)=BitVec.ofNat 64 4 from rfl,BitVec.ofNat_add_ofNat,List.length_cons]
    congr 2;omega

theorem rows_ops (i : Nat) (ops : List Instr) : (rowsFrom i ops).map Prod.snd=ops := by
  induction ops generalizing i with
  | nil => rfl
  | cons op ops ih => simp only [rowsFrom,List.map_cons,ih]

theorem walk_ops (s : MachineState) (rows : List Row) : walkRows s rows=(rows.map Prod.snd).foldl execInstrBr s := by
  simp only [walkRows,List.foldl_map]

theorem walk_shift (v : MachineState) (i j : Nat) :
    walkRows (v.setPC (address j)) (rowsFrom j keyOps)=(walkRows v (rowsFrom i keyOps)).setPC (address j+BitVec.ofNat 64 28) := by
  rw [walk_ops,walk_ops,rows_ops,rows_ops,fold_shift keyOps key_shiftable];rfl

theorem legal_shift (ops : List Instr) (sh : ∀ op∈ops, Shiftable op) (mv : ∀ op∈ops, plain op=true ∧ ∀ (s : MachineState) (a : Word),
    memoryArgumentsValid (s.setPC a) op=memoryArgumentsValid s op) (v : MachineState) (i j : Nat)
    (old : legal (rowsFrom i ops) v) : legal (rowsFrom j ops) (v.setPC (address j)) := by
  induction ops generalizing v i j with
  | nil => trivial
  | cons op ops ih =>
    obtain ⟨_,b,c⟩:=old
    have ⟨pl,eqv⟩:=mv op (List.mem_cons_self ..)
    refine ⟨rfl,(ord_iff _ _ pl).2 ((eqv v _).trans ((ord_iff _ _ pl).1 b)),?_⟩
    rw [sh op (List.mem_cons_self ..) v,show address j+4=address (j+1) by
      rw [address,address,show (4:Word)=BitVec.ofNat 64 4 from rfl,BitVec.ofNat_add_ofNat];congr 1]
    exact ih (fun o m => sh o (List.mem_cons_of_mem _ m)) (fun o m => mv o (List.mem_cons_of_mem _ m)) _ (i+1) (j+1) c

theorem legal_join (s : MachineState) (xs ys : List Row) (a : legal xs s) (b : legal ys (walkRows s xs)) : legal (xs++ys) s := by
  induction xs generalizing s with
  | nil => exact b
  | cons x xs ih => obtain ⟨p,q,r⟩:=a;exact ⟨p,q,ih _ r b⟩

private theorem key_setX19 : ∀ op∈keyOps, ∀ (s : MachineState) (v : Word),
    execInstrBr (s.setReg .x19 v) op=(execInstrBr s op).setReg .x19 v ∧
    memoryArgumentsValid (s.setReg .x19 v) op=memoryArgumentsValid s op := by
  intro op h s v
  simp only [keyOps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by
    cases s; simp [execInstrBr,MachineState.setReg,MachineState.setPC,MachineState.getReg,MachineState.setMem,MachineState.getMem] <;>
      funext r <;> cases r <;> simp, by rfl⟩

private theorem fold_setX19 (ops : List Instr)
    (h : ∀ op∈ops, ∀ (s : MachineState) (v : Word),
      execInstrBr (s.setReg .x19 v) op=(execInstrBr s op).setReg .x19 v ∧
      memoryArgumentsValid (s.setReg .x19 v) op=memoryArgumentsValid s op)
    (s : MachineState) (v : Word) :
    ops.foldl execInstrBr (s.setReg .x19 v)=(ops.foldl execInstrBr s).setReg .x19 v := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl_cons]
    rw [(h op (List.mem_cons_self ..) s v).1]
    exact ih (fun o m => h o (List.mem_cons_of_mem _ m)) _

private theorem legal_setX19 (ops : List Instr) (mv : ∀ op∈ops, plain op=true)
    (h : ∀ op∈ops, ∀ (s : MachineState) (v : Word),
      execInstrBr (s.setReg .x19 v) op=(execInstrBr s op).setReg .x19 v ∧
      memoryArgumentsValid (s.setReg .x19 v) op=memoryArgumentsValid s op)
    (s : MachineState) (v : Word) (i : Nat) (old : legal (rowsFrom i ops) s) :
    legal (rowsFrom i ops) (s.setReg .x19 v) := by
  induction ops generalizing s i with
  | nil => trivial
  | cons op ops ih =>
    obtain ⟨p,b,c⟩:=old
    have pl := mv op (List.mem_cons_self ..)
    have ⟨ex,va⟩ := h op (List.mem_cons_self ..) s v
    refine ⟨p,(ord_iff _ _ pl).2 (va.trans ((ord_iff _ _ pl).1 b)),?_⟩
    rw [ex]
    exact ih (fun o m => mv o (List.mem_cons_of_mem _ m)) (fun o m => h o (List.mem_cons_of_mem _ m)) _ (i+1) c

private theorem walk_key_x19 (s : MachineState) (i : Nat) :
    (walkRows s (rowsFrom i keyOps)).getReg .x19 = s.getReg .x19 := by
  have go : ∀ (ops : List Instr), (∀ op∈ops, ∀ (t : MachineState), (execInstrBr t op).getReg .x19 = t.getReg .x19) →
      ∀ (t : MachineState), (ops.foldl execInstrBr t).getReg .x19 = t.getReg .x19 := by
    intro ops ho; induction ops with
    | nil => intro t; rfl
    | cons op ops ih => intro t; simp only [List.foldl_cons]; rw [ih (fun o m => ho o (List.mem_cons_of_mem _ m)), ho op (List.mem_cons_self ..)]
  rw [walk_ops,rows_ops]
  apply go keyOps
  intro op h t
  simp only [keyOps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem jump_skip (u : MachineState) (upc : u.pc=address 739) (hx19 : u.getReg .x19=4194304) :
    execInstrBr ((u.setReg .x19 2097152).setPC (address 13154+BitVec.ofNat 64 28)) (.JAL .x0 2060892) =
    execInstrBr (execInstrBr u (.JAL .x0 13424)) (.SRLI .x19 .x19 1) := by
  have lhs : (execInstrBr ((u.setReg .x19 2097152).setPC (address 13154+BitVec.ofNat 64 28)) (.JAL .x0 2060892)) =
      (u.setReg .x19 2097152).setPC (address 4096) := by
    change ((u.setReg .x19 2097152).setPC _).setPC (address 13154+BitVec.ofNat 64 28+signExtend21 2060892) = _
    rw [show address 13154+BitVec.ofNat 64 28+signExtend21 2060892=address 4096 by decide]; rfl
  have rhs : execInstrBr (execInstrBr u (.JAL .x0 13424)) (.SRLI .x19 .x19 1) =
      (u.setReg .x19 2097152).setPC (address 4096) := by
    have j : execInstrBr u (.JAL .x0 13424) = u.setPC (address 4095) := by
      change u.setPC (u.pc+signExtend21 13424) = _
      rw [upc,show address 739+signExtend21 13424=address 4095 by decide]
    rw [j]
    change ((u.setPC (address 4095)).setReg .x19 (u.getReg .x19 >>> (1:Nat))).setPC (address 4095+4) = _
    rw [hx19,show ((4194304 : Word) >>> (1:Nat))=2097152 by decide,
      show address 4095+4=address 4096 by decide]
    rfl
  exact lhs.trans rhs.symm

/-- From the epilogue's word 13154 (with `x19 = 2097152`), its 7 key words, jump to 4096, and rows 4096..4098 reach the donor writer's start. -/
theorem shifted (v : MachineState) (hv19 : v.getReg .x19=4194304) (l : legal WriterFrame.tailRows v) :
    legal epiRows ((v.setReg .x19 2097152).setPC (address 13154)) ∧
      walkRows ((v.setReg .x19 2097152).setPC (address 13154)) epiRows=WriterFrame.writerStart v := by
  rw [tail_eq] at l
  obtain ⟨l1,l2⟩:=WriterFrame.legal_split v _ _ l
  obtain ⟨upc,_,l3⟩:=l2
  obtain ⟨_,_,l4⟩:=l3
  let u := walkRows v (rowsFrom 732 keyOps)
  have hu19 : u.getReg .x19=4194304 := (walk_key_x19 v 732).trans hv19
  have w : walkRows ((v.setReg .x19 2097152).setPC (address 13154)) (rowsFrom 13154 keyOps) =
      (u.setReg .x19 2097152).setPC (address 13154+BitVec.ofNat 64 28) := by
    rw [walk_ops,rows_ops,fold_shift keyOps key_shiftable,fold_setX19 keyOps key_setX19]
    have e : walkRows v (rowsFrom 732 keyOps) = keyOps.foldl execInstrBr v := by rw [walk_ops,rows_ops]
    rw [←e]; rfl
  have leg1 : legal (rowsFrom 13154 keyOps) ((v.setReg .x19 2097152).setPC (address 13154)) :=
    legal_shift keyOps key_shiftable key_valid (v.setReg .x19 2097152) 732 13154
      (legal_setX19 keyOps (fun op h => (key_valid op h).1) key_setX19 v 2097152 732 l1)
  constructor
  · apply legal_join _ _ _ leg1
    rw [w]
    refine ⟨by rw [pc_of_set];decide,(ord_iff _ _ rfl).2 rfl,?_⟩
    rw [jump_skip u upc hu19];exact l4
  · unfold WriterFrame.writerStart
    rw [tail_eq,epiRows,walkRows,walkRows,List.foldl_append,List.foldl_append]
    change List.foldl _ (walkRows ((v.setReg .x19 2097152).setPC (address 13154)) (rowsFrom 13154 keyOps)) _=
      List.foldl _ u _
    rw [w]
    simp only [List.foldl_cons,List.foldl_nil]
    rw [jump_skip u upc hu19]

set_option maxHeartbeats 4000000 in
theorem present : WriterImage.present epiRows := by
  have c4096 := WriterImage.transfer_rows Layout2F.cursorRows Layout2F.cursor_fetch
    (by intro q hq;simp only [Layout2F.cursorRows,List.mem_cons,List.not_mem_nil,or_false] at hq;rcases hq with rfl|rfl|rfl|rfl <;> decide)
  intro q hq st pc
  rw [show epiRows=[(13154,.SRLI .x1 .x4 48),(13155,.LD .x31 .x22 8),(13156,.SD .x10 .x31 8),(13157,.LD .x31 .x22 16),
    (13158,.SD .x10 .x31 16),(13159,.LD .x31 .x22 24),(13160,.SD .x10 .x31 24),(13161,.JAL .x0 2060892),
    (4096,.ADDI .x19 .x19 132),(4097,.ADDI .x25 .x9 0),(4098,.SUB .x9 .x9 .x26)] from rfl] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact OpeningCode.fetchAt 825 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 826 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 827 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 828 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 829 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 830 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 831 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 832 _ (by decide +kernel) st pc
  all_goals exact c4096 _ (by simp [Layout2F.cursorRows]) st pc

theorem run (s : MachineState) (pc : s.pc=wordPC 13154) (hx19 : s.getReg .x19=2097152)
    (l : legal WriterFrame.tailRows ((s.setPC (wordPC 732)).setReg .x19 4194304)) (fuel : Nat) :
    execute WriterImage.im (11+fuel) s true =
      (do let z ← execute WriterImage.im fuel (WriterFrame.writerStart ((s.setPC (wordPC 732)).setReg .x19 4194304)) true;return z.charge 11 0) := by
  have es : (((s.setPC (wordPC 732)).setReg .x19 4194304).setReg .x19 2097152).setPC (address 13154)=s := by
    cases s; simp [MachineState.setPC,MachineState.setReg] at pc hx19 ⊢
    constructor
    · funext r; by_cases hr : r = .x19
      · subst r; exact hx19.symm
      · simp [hr]
    · rw [pc]; decide
  obtain ⟨leg,walk⟩:=shifted ((s.setPC (wordPC 732)).setReg .x19 4194304) (MachineState.getReg_setReg_eq (by decide)) l
  rw [es] at leg walk
  rw [show 11+fuel=epiRows.length+fuel from rfl,w64_walk_rows_run s epiRows leg present fuel true,walk]
  rfl

theorem virtual_setPC (s : MachineState) (a : Word) : virtualTd (s.setPC a)=virtualTd s := rfl

end CommitGolfCandidate.W64.EpilogueRows

-- W64OpenRun
namespace CommitGolfCandidate.W64.OpenRun
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening (virtualTd keyOf)
open TwoPermutationPrototype.GroupedOpening.Layout2F (Ready loopTrace loopSteps loopCycles loopCalls)
open ReplayStep Initial Seg
open TwoPermutationPrototype.Grouped (wordPC)
set_option autoImplicit false
set_option Elab.async false
set_option pp.maxSteps 180
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode virtualTd loopTrace loopSteps loopCycles loopCalls

def rebuilding (td : TD) (p : Positions) : Trace := do
  let t ← positions p p.card 0 (beginAt td p)
  return midState t
noncomputable def rebuilt (o : Oracle) (td : TD) (p : Positions) := midState (fixedPositions o p p.card 0 (beginAt td p))

theorem counted (o : Oracle) (td : TD) (p : Positions) :
    o.run (rebuilding td p)=pure (rebuilt o td p,57*p.card) := by
  rw [rebuilding,oracle_run_bind,counted_positions,pure_bind];simp only [oracle_run_pure,pure_bind,Nat.add_zero,rebuilt]

def replaySteps (p : Positions) := 44+OpeningCode.dispSteps (p.card%128)+posSteps p.card

theorem replay_run (td : TD) (p : Positions) (nz : 0< p.card) :
    Runs image (orig td p) (rebuilding td p) (replaySteps p) (57*p.card) := by
  let st:=Handoff.start td p nz
  have cm:=cells td p nz
  have ind : IndexWords (beginAt td p) p:=index td p nz
  have a:=run_enter (orig td p) rfl (nonzero td p nz)
  have a2 : Runs image (entered td p) (Pure.pure (beginAt td p)) (OpeningCode.dispSteps (p.card%128)) 0 :=
    deterministic (OpeningCode.dispatch_run _ _ (Nat.mod_lt _ (by decide)) (entered_pc td p nz) (entered_low td p nz))
  have b:=run_positions _ _ p p.card 0 (by omega) st _ cm ind
  have c:=compose (next:=fun t => Pure.pure (midState t)) b (by
    intro t hit
    have done_:=(post_positions _ _ t p p.card 0 (by omega) st _ cm ind hit).1
    exact mid_run t done_.pc)
  have d2:=compose (next:=fun _ => rebuilding td p) a2 (by
    intro t hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t;exact c)
  have d:=compose (next:=fun _ => rebuilding td p) a (by
    intro t hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t
    simpa only [pure_bind,entered] using d2)
  rw [replaySteps,show 44+OpeningCode.dispSteps (p.card%128)+posSteps p.card=33+(OpeningCode.dispSteps (p.card%128)+(posSteps p.card+11)) by omega]
  simpa only [pure_bind,Nat.zero_add,Nat.add_zero] using d

theorem exit (td : TD) (p : Positions) (nz : 0< p.card) (t : MachineState) (hit : t∈support (rebuilding td p)) :
    GroupedOpening.legal WriterFrame.tailRows ((t.setPC (wordPC 732)).setReg .x19 4194304) ∧
      Ready (virtualTd t) p (keyOf (virtualTd t)) (WriterFrame.writerStart ((t.setPC (wordPC 732)).setReg .x19 4194304)) 0 := by
  simp only [rebuilding,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,ran,rfl⟩:=hit
  obtain ⟨fin,keep,heap,m⟩:=post_positions _ _ u p p.card 0 (by omega) (Handoff.start td p nz) _ (cells td p nz) (index td p nz) ran
  have h:=WriterFrame.begin (virtualTd (returned u)) p nz _ (Handoff.relation td p nz u heap m keep (Handoff.final_cursor _ _ fin))
  rw [returned,EpilogueRows.virtual_setPC] at h
  exact h

theorem exit_pc (td : TD) (p : Positions) (nz : 0< p.card) (t : MachineState) (hit : t∈support (rebuilding td p)) :
    t.pc=wordPC 13154 := by
  simp only [rebuilding,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,ran,rfl⟩:=hit
  exact mid_pc u (post_positions _ _ u p p.card 0 (by omega) (Handoff.start td p nz) _ (cells td p nz) (index td p nz) ran).1.pc

theorem exit_x19 (td : TD) (p : Positions) (nz : 0< p.card) (t : MachineState) (hit : t∈support (rebuilding td p)) :
    t.getReg .x19=2097152 := by
  simp only [rebuilding,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,_,rfl⟩:=hit
  rfl

def rest (p : Positions) := 549755813888-(replaySteps p+11+loopSteps p p.card 0)
private theorem allowance (p : Positions) :
    W64.actual.steps .opening=replaySteps p+(11+(loopSteps p p.card 0+rest p)) ∧ 5+2^30≤ rest p := by
  have n:=GroupedOpening.Layout2.card_bound p
  have ps:=pos_steps_le p.card
  have ds:=OpeningCode.disp_le (p.card%128)
  have q:=GroupedOpening.Layout2F.loop_steps_bound p p.card 0
  change 549755813888=_ ∧ _;unfold rest replaySteps;omega

def price (p : Positions) := 55+OpeningCode.dispSteps (p.card%128)+posSteps p.card+399*p.card+loopCycles p p.card 0
def calls (p : Positions) := 57*p.card+loopCalls p p.card 0
def writer (t : MachineState) (p : Positions) := loopTrace p p.card 0 (WriterFrame.writerStart ((t.setPC (wordPC 732)).setReg .x19 4194304))

private theorem hand (td : TD) (p : Positions) (nz : 0< p.card) (s : MachineState) (h : s∈support (rebuilding td p)) :
    execute image (11+(loopSteps p p.card 0+rest p)) s true =
      (do let u ← writer s p; let z ← execute image (rest p) u true
          return z.charge (11+loopCycles p p.card 0) (loopCalls p p.card 0)) := by
  obtain ⟨legal,ready⟩:=exit td p nz s h
  rw [EpilogueRows.run s (exit_pc td p nz s h) (exit_x19 td p nz s h) legal,
    GroupedOpening.Layout2F.w64_loop_run (virtualTd s) p (keyOf (virtualTd s)) _ p.card 0 _ ready (by omega)]
  simp only [writer,bind_assoc,pure_bind]
  apply bind_congr;intro u;apply bind_congr;intro z;apply congrArg Pure.pure;cases z
  simp [Execution.charge,Nat.add_assoc]

private theorem open_run_from (a : Submission) (td : BitVec (8*a.sizes.trapdoor)) (p : Positions) :
    a.run .opening (td,p)=execute (a.image .opening) (a.steps .opening) (a.initialState .opening (td,p)) true := rfl

private theorem at_loader (td : TD) (p : Positions) (nz : 0< p.card) :
    execute image (replaySteps p+(11+(loopSteps p p.card 0+rest p))) (orig td p) true =
      (do let t ← rebuilding td p;let u ← writer t p;let z ← execute image (rest p) u true
          return z.charge (price p) (calls p)) := by
  rw [replay_run td p nz _]
  apply bind_congr_of_forall_mem_support;intro t hit
  rw [hand td p nz t hit]
  simp only [bind_assoc,pure_bind];apply bind_congr;intro u;apply bind_congr;intro z;apply congrArg Pure.pure
  cases z;simp [Execution.charge,price,calls,replaySteps] <;> omega

theorem exposed (td : TD) (p : Positions) (nz : 0< p.card) :
    W64.actual.run .opening (td,p)=(do
      let t ← rebuilding td p
      let u ← writer t p
      let z ← execute image (rest p) u true
      return z.charge (price p) (calls p)) := by
  have a:=congrArg (fun s => execute image (W64.actual.steps .opening) s true) (OpenLoader.eq td p)
  have b:=congrArg (fun n => execute image n (orig td p) true) (allowance p).1
  exact (open_run_from W64.actual td p).trans (a.trans (b.trans (at_loader td p nz)))

theorem room (p : Positions) : 5+2^30≤ rest p := (allowance p).2

end CommitGolfCandidate.W64.OpenRun
