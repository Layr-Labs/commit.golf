import CommitGolfCandidate.W64OpeningHandoff
import CommitGolfCandidate.W64WriterStart

set_option pp.maxSteps 180

-- W64EpilogueRows: the epilogue's copies of donor rows 732..738, its jump to row 4096, and row 4096
namespace CommitGolfCandidate.W64.EpilogueRows
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening
open TwoPermutationPrototype.Grouped (wordPC)
open CommitGolfCandidate.W64.ReplayStep CommitGolfCandidate.W64.Straight
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option autoImplicit false

/-- Donor rows 732..738: the table-entry mask and the three key words of the generator input. -/
def keyOps : List Instr := [.SRLI .x1 .x4 48,.LD .x31 .x22 8,.SD .x10 .x31 8,.LD .x31 .x22 16,.SD .x10 .x31 16,
  .LD .x31 .x22 24,.SD .x10 .x31 24]

def rowsFrom : Nat → List Instr → List Row
  | _,[] => []
  | i,op::ops => (i,op)::rowsFrom (i+1) ops

/-- The epilogue's last eight words (13166..13173). -/
def newTailRows : List Row := [(13173,.JAL .x0 2060860)]
def oldTailRows : List Row := [(13172,.JAL .x0 2060848),(4096,.SRLI .x19 .x19 1),(4097,.ADDI .x19 .x19 132),(4098,.ADDI .x25 .x9 0),(4099,.SUB .x9 .x9 .x26)]
def epiRows : List Row := rowsFrom 13166 keyOps ++ newTailRows
def oldEpiRows : List Row := rowsFrom 13165 keyOps ++ oldTailRows

theorem epi_eq : epiRows = rowsFrom 13166 keyOps ++ newTailRows := rfl
theorem oldEpi_eq : oldEpiRows = rowsFrom 13165 keyOps ++ oldTailRows := rfl

theorem seq_val (s : MachineState) (cs : List Cmd) (q : Reg) (v : BitVec 64)
    (h : (Sym.sym cs).reg q = .val v) : (seq s cs).getReg q = v := by
  rw [Sym.reg s cs q (.val v) h]; rfl

theorem old_x4 (s) : (midState s).getReg .x4 = 18446744073709551615#64 := by
  apply seq_val s returnOps .x4; decide +kernel
theorem old_x10 (s) : (midState s).getReg .x10 = 1024#64 := by
  apply seq_val s returnOps .x10; decide +kernel
theorem old_x22 (s) : (midState s).getReg .x22 = 9126809632#64 := by
  apply seq_val s returnOps .x22; decide +kernel
theorem new_x4 (s) : (seq s newReturnOps).getReg .x4 = 18446744073709551615#64 := by
  apply seq_val s newReturnOps .x4; decide +kernel
theorem new_x10 (s) : (seq s newReturnOps).getReg .x10 = 1024#64 := by
  apply seq_val s newReturnOps .x10; decide +kernel
theorem new_x22 (s) : (seq s newReturnOps).getReg .x22 = 9126809632#64 := by
  apply seq_val s newReturnOps .x22; decide +kernel

theorem new_mem (s : MachineState) : (seq s newReturnOps).mem=s.mem :=
  Straight.noStore s newReturnOps (by intro r j;simp [newReturnOps])
theorem old_mem (s : MachineState) : (midState s).mem=s.mem :=
  Straight.noStore s returnOps (by intro r j;simp [returnOps])

theorem key_keep (j : Nat) (s : MachineState) (q : Reg) (h1 : q≠.x1) (h31 : q≠.x31) :
    (walkRows s (rowsFrom j keyOps)).getReg q = s.getReg q := by
  simp only [walkRows, rowsFrom, keyOps, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.getReg, MachineState.getMem]
  split_ifs <;> simp_all

theorem key_x1v (j : Nat) (s : MachineState) (h4 : s.getReg .x4 = 18446744073709551615#64) :
    (walkRows s (rowsFrom j keyOps)).getReg .x1 = 65535#64 := by
  have h4' : s.regs .x4 = 18446744073709551615#64 := h4
  simp only [walkRows, rowsFrom, keyOps, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.getReg, MachineState.getMem, h4']
  split_ifs <;> simp_all

theorem key_x31v (j : Nat) (s : MachineState) (h22 : s.getReg .x22 = 9126809632#64) (h10 : s.getReg .x10 = 1024#64) :
    (walkRows s (rowsFrom j keyOps)).getReg .x31 = s.getMem 9126809656#64 := by
  have h22' : s.regs .x22 = 9126809632#64 := h22
  have h10' : s.regs .x10 = 1024#64 := h10
  have e8 : signExtend12 8#12 = 8#64 := by decide
  have e16 : signExtend12 16#12 = 16#64 := by decide
  have e24 : signExtend12 24#12 = 24#64 := by decide
  have a8 : (1024#64 : Word) + 8#64 = 1032#64 := by decide
  have a16 : (1024#64 : Word) + 16#64 = 1040#64 := by decide
  have a24 : (1024#64 : Word) + 24#64 = 1048#64 := by decide
  have b8 : (9126809632#64 : Word) + 8#64 = 9126809640#64 := by decide
  have b16 : (9126809632#64 : Word) + 16#64 = 9126809648#64 := by decide
  have b24 : (9126809632#64 : Word) + 24#64 = 9126809656#64 := by decide
  simp only [walkRows, rowsFrom, keyOps, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.getReg, MachineState.getMem, h22', h10', e8,e16,e24,a8,a16,a24,b8,b16,b24]
  split_ifs <;> simp_all

theorem key_memv (j : Nat) (s : MachineState) (h22 : s.getReg .x22 = 9126809632#64) (h10 : s.getReg .x10 = 1024#64) :
    (walkRows s (rowsFrom j keyOps)).mem = fun w =>
      if w = 1032#64 then s.getMem 9126809640#64
      else if w = 1040#64 then s.getMem 9126809648#64
      else if w = 1048#64 then s.getMem 9126809656#64
      else s.getMem w := by
  have h22' : s.regs .x22 = 9126809632#64 := h22
  have h10' : s.regs .x10 = 1024#64 := h10
  have e8 : signExtend12 8#12 = 8#64 := by decide
  have e16 : signExtend12 16#12 = 16#64 := by decide
  have e24 : signExtend12 24#12 = 24#64 := by decide
  have a8 : (1024#64 : Word) + 8#64 = 1032#64 := by decide
  have a16 : (1024#64 : Word) + 16#64 = 1040#64 := by decide
  have a24 : (1024#64 : Word) + 24#64 = 1048#64 := by decide
  have b8 : (9126809632#64 : Word) + 8#64 = 9126809640#64 := by decide
  have b16 : (9126809632#64 : Word) + 16#64 = 9126809648#64 := by decide
  have b24 : (9126809632#64 : Word) + 24#64 = 9126809656#64 := by decide
  funext w
  simp only [walkRows, rowsFrom, keyOps, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.setMem, MachineState.getReg, MachineState.getMem, h22', h10', e8,e16,e24,a8,a16,a24,b8,b16,b24]
  simp [e8,e16,e24,a8,a16,a24,b8,b16,b24]
  by_cases h1 : w = 1032#64
  · subst w; simp
  · by_cases h2 : w = 1040#64
    · subst w; simp [show (1040#64:Word) ≠ 1032#64 by decide]
    · by_cases h3 : w = 1048#64
      · subst w; simp [show (1048#64:Word) ≠ 1032#64 by decide, show (1048#64:Word) ≠ 1040#64 by decide]
      · simp [h1,h2,h3]

theorem tail_mem (t : MachineState) : (walkRows t oldTailRows).mem = t.mem := by
  simp [oldTailRows, walkRows, execInstrBr, MachineState.setReg, MachineState.setPC]

theorem tail_reg (t : MachineState) (q : Reg) :
    (walkRows t oldTailRows).getReg q = (seq t cursorCmds).getReg q := by
  simp only [oldTailRows, cursorCmds, walkRows, seq, Straight.step, Cmd.instr, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.getReg]

theorem newtail_mem (t : MachineState) : (walkRows t newTailRows).mem = t.mem := by
  simp [newTailRows, walkRows, execInstrBr, MachineState.setReg, MachineState.setPC]

theorem newtail_reg (t : MachineState) (q : Reg) :
    (walkRows t newTailRows).getReg q = t.getReg q := by
  simp only [newTailRows, walkRows, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.getReg]

theorem final_reg (s : MachineState) (q : Reg) :
    (walkRows (seq s newReturnOps) epiRows).getReg q =
    (walkRows (midState s) oldEpiRows).getReg q := by
  have hn : walkRows (seq s newReturnOps) epiRows =
      walkRows (walkRows (seq s newReturnOps) (rowsFrom 13166 keyOps)) newTailRows := by
    rw [epi_eq, walk_join]
  have ho : walkRows (midState s) oldEpiRows =
      walkRows (walkRows (midState s) (rowsFrom 13165 keyOps)) oldTailRows := by
    rw [oldEpi_eq, walk_join]
  rw [hn, ho, newtail_reg, tail_reg]
  by_cases h1 : q = .x1
  · subst q
    have hn1 := key_x1v 13166 (seq s newReturnOps) (new_x4 s)
    have ho1 := key_x1v 13165 (midState s) (old_x4 s)
    have htail : (seq (walkRows (midState s) (rowsFrom 13165 keyOps)) cursorCmds).getReg .x1 =
        (walkRows (midState s) (rowsFrom 13165 keyOps)).getReg .x1 := by
      simp only [cursorCmds, seq, Straight.step, Cmd.instr, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.getReg]
      split_ifs <;> simp_all
    rw [hn1, htail, ho1]
  · by_cases h31 : q = .x31
    · subst q
      have hn31 := key_x31v 13166 (seq s newReturnOps) (new_x22 s) (new_x10 s)
      have ho31 := key_x31v 13165 (midState s) (old_x22 s) (old_x10 s)
      have htail : (seq (walkRows (midState s) (rowsFrom 13165 keyOps)) cursorCmds).getReg .x31 =
          (walkRows (midState s) (rowsFrom 13165 keyOps)).getReg .x31 := by
        simp only [cursorCmds, seq, Straight.step, Cmd.instr, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.getReg]
        split_ifs <;> simp_all
      rw [hn31, htail, ho31]
      simp [MachineState.getMem, new_mem s, old_mem s]
    · have hnkeep := key_keep 13166 (seq s newReturnOps) q h1 h31
      have hokeep := key_keep 13165 (midState s) q h1 h31
      rw [hnkeep]
      rw [new_eq_old s q, Straight.seq_append]
      let tk := walkRows (midState s) (rowsFrom 13165 keyOps)
      have hk : ∀ r, r≠.x1 → r≠.x31 → tk.getReg r=(midState s).getReg r :=
        fun r a b => key_keep 13165 (midState s) r a b
      have h9 := hk .x9 (by decide) (by decide)
      have h19 := hk .x19 (by decide) (by decide)
      have h25 := hk .x25 (by decide) (by decide)
      have h26 := hk .x26 (by decide) (by decide)
      have hq := hk q h1 h31
      simp only [cursorCmds, seq, Straight.step, Cmd.instr, List.foldl_cons, List.foldl_nil,
        execInstrBr, MachineState.setReg, MachineState.setPC, MachineState.getReg, tk] at h9 h19 h25 h26 hq ⊢
      simp only [h9,h19,h25,h26,hq]
      split_ifs <;> simp_all

theorem final_mem (s : MachineState) :
    (walkRows (seq s newReturnOps) epiRows).mem =
    (walkRows (midState s) oldEpiRows).mem := by
  have hn : walkRows (seq s newReturnOps) epiRows =
      walkRows (walkRows (seq s newReturnOps) (rowsFrom 13166 keyOps)) newTailRows := by
    rw [epi_eq, walk_join]
  have ho : walkRows (midState s) oldEpiRows =
      walkRows (walkRows (midState s) (rowsFrom 13165 keyOps)) oldTailRows := by
    rw [oldEpi_eq, walk_join]
  rw [hn, ho, newtail_mem, tail_mem]
  have hmN := key_memv 13166 (seq s newReturnOps) (new_x22 s) (new_x10 s)
  have hmO := key_memv 13165 (midState s) (old_x22 s) (old_x10 s)
  rw [hmN, hmO]
  simp [MachineState.getMem, new_mem s, old_mem s]

theorem rows_ops (i : Nat) (ops : List Instr) : (rowsFrom i ops).map Prod.snd=ops := by
  induction ops generalizing i with
  | nil => rfl
  | cons op ops ih => simp only [rowsFrom,List.map_cons,ih]

theorem walk_ops (s : MachineState) (rows : List Row) : walkRows s rows=(rows.map Prod.snd).foldl execInstrBr s := by
  simp only [walkRows,List.foldl_map]

theorem key_pc_new (s : MachineState) (hpc : (seq s newReturnOps).pc = wordPC 13166) :
    (walkRows (seq s newReturnOps) (rowsFrom 13166 keyOps)).pc = wordPC 13173 := by
  rw [walk_ops, rows_ops]
  simp only [keyOps, walkRows, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC]
  rw [hpc]; decide

theorem key_pc_old (s : MachineState) (hpc : (midState s).pc = wordPC 13165) :
    (walkRows (midState s) (rowsFrom 13165 keyOps)).pc = wordPC 13172 := by
  rw [walk_ops, rows_ops]
  simp only [keyOps, walkRows, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC]
  rw [hpc]; decide

theorem tail_pc_new (t : MachineState) (h : t.pc = wordPC 13173) :
    (walkRows t newTailRows).pc = wordPC 4100 := by
  rw [newTailRows, walkRows, List.foldl_cons, List.foldl_nil]
  simp only [execInstrBr, MachineState.setReg, MachineState.setPC]
  rw [h]; decide

theorem tail_pc_old (t : MachineState) (h : t.pc = wordPC 13172) :
    (walkRows t oldTailRows).pc = wordPC 4100 := by
  simp only [oldTailRows, walkRows, List.foldl_cons, List.foldl_nil, execInstrBr, MachineState.setReg, MachineState.setPC]
  rw [h]; decide

theorem final_pc (s : MachineState) (hpc : s.pc=wordPC 13144) :
    (walkRows (seq s newReturnOps) epiRows).pc =
    (walkRows (midState s) oldEpiRows).pc := by
  have hn : (seq s newReturnOps).pc = wordPC 13166 := by rw [Straight.seq_pc, hpc]; decide
  have ho : (midState s).pc = wordPC 13165 := by rw [Straight.seq_pc, hpc]; decide
  rw [epi_eq, oldEpi_eq, walk_join, walk_join]
  rw [tail_pc_new _ (key_pc_new s hn), tail_pc_old _ (key_pc_old s ho)]

theorem setReg_x0 (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).regs .x0 = s.regs .x0 := by cases r <;> rfl
theorem setReg_ib (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).inputBufBase = s.inputBufBase := by cases r <;> rfl
theorem writeWords_regs_x0 (s : MachineState) (base : Word) (ws : List Word) :
    (s.writeWords base ws).regs .x0 = s.regs .x0 := by
  induction ws generalizing s base with
  | nil => rfl
  | cons w ws ih =>
    rw [MachineState.writeWords_cons]
    exact (ih (s.setMem base w) (base+8)).trans rfl
theorem exec_x0 (s : MachineState) (op : RiscvZkvm.Rv64.Instr) :
    (execInstrBr s op).regs .x0 = s.regs .x0 := by
  cases op <;> simp only [execInstrBr, MachineState.setPC, MachineState.setMem, MachineState.setWord32,
    MachineState.setByte, MachineState.setHalfword, setReg_x0, MachineState.execCsrs, writeWords_regs_x0]
  all_goals first | rfl | (split_ifs <;> simp_all)
theorem exec_ib (s : MachineState) (op : RiscvZkvm.Rv64.Instr) :
    (execInstrBr s op).inputBufBase = s.inputBufBase := by
  cases op <;> simp only [execInstrBr, MachineState.setPC, MachineState.setMem, MachineState.setWord32,
    MachineState.setByte, MachineState.setHalfword, setReg_ib, RiscvZkvm.Rv64.MachineState.inputBufBase_execCsrs]
  all_goals first | rfl | (split_ifs <;> simp_all)

theorem seq_field (s : MachineState) (cs : List Cmd) {α : Type} (f : MachineState → α) (hstep : ∀ t c, f (Straight.step t c) = f t) : f (seq s cs)=f s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change f (seq (Straight.step s c) cs)=f s
    rw [ih (Straight.step s c), hstep s c]
theorem walk_field (s : MachineState) (rows : List Row) {α : Type} (f : MachineState → α) (hstep : ∀ (t : MachineState) (p : Row), f (execInstrBr t p.2)=f t) :
    f (walkRows s rows)=f s := by
  induction rows generalizing s with
  | nil => rfl
  | cons p rows ih =>
    change f (walkRows (execInstrBr s p.2) rows)=f s
    rw [ih (execInstrBr s p.2), hstep s p]
theorem seq_code (s cs) : (seq s cs).code=s.code := seq_field s cs (fun t=>t.code) (fun t c=>code_execInstrBr)
theorem seq_committed (s cs) : (seq s cs).committed=s.committed := seq_field s cs (fun t=>t.committed) (fun t c=>committed_execInstrBr)
theorem seq_pub (s cs) : (seq s cs).publicValues=s.publicValues := seq_field s cs (fun t=>t.publicValues) (fun t c=>publicValues_execInstrBr)
theorem seq_priv (s cs) : (seq s cs).privateInput=s.privateInput := seq_field s cs (fun t=>t.privateInput) (fun t c=>privateInput_execInstrBr)
theorem seq_ib (s cs) : (seq s cs).inputBufBase=s.inputBufBase := seq_field s cs (fun t=>t.inputBufBase) (fun t c=>exec_ib t c.instr)
theorem seq_x0 (s cs) : (seq s cs).regs .x0 = s.regs .x0 := seq_field s cs (fun t=>t.regs .x0) (fun t c=>exec_x0 t c.instr)
theorem walk_code (s rows) : (walkRows s rows).code=s.code := walk_field s rows (fun t=>t.code) (fun t p=>code_execInstrBr)
theorem walk_committed (s rows) : (walkRows s rows).committed=s.committed := walk_field s rows (fun t=>t.committed) (fun t p=>committed_execInstrBr)
theorem walk_pub (s rows) : (walkRows s rows).publicValues=s.publicValues := walk_field s rows (fun t=>t.publicValues) (fun t p=>publicValues_execInstrBr)
theorem walk_priv (s rows) : (walkRows s rows).privateInput=s.privateInput := walk_field s rows (fun t=>t.privateInput) (fun t p=>privateInput_execInstrBr)
theorem walk_ib (s rows) : (walkRows s rows).inputBufBase=s.inputBufBase := walk_field s rows (fun t=>t.inputBufBase) (fun t p=>exec_ib t p.2)
theorem walk_x0 (s rows) : (walkRows s rows).regs .x0 = s.regs .x0 := walk_field s rows (fun t=>t.regs .x0) (fun t p=>exec_x0 t p.2)

theorem ms_eq (a b : MachineState) (hregs : a.regs=b.regs) (hmem:a.mem=b.mem) (hcode:a.code=b.code)
    (hpc:a.pc=b.pc) (hcomm:a.committed=b.committed) (hpub:a.publicValues=b.publicValues)
    (hpriv:a.privateInput=b.privateInput) (hib:a.inputBufBase=b.inputBufBase) : a=b := by
  cases a; cases b; simp_all

theorem final_state_eq (s : MachineState) (hpc : s.pc=wordPC 13144) :
    walkRows (seq s newReturnOps) epiRows =
    walkRows (midState s) oldEpiRows := by
  let a := walkRows (seq s newReturnOps) epiRows
  let b := walkRows (midState s) oldEpiRows
  have hregs : a.regs=b.regs := by
    funext r
    cases r with
    | x0 =>
      change a.regs .x0=b.regs .x0
      rw [show a.regs .x0 = (seq s newReturnOps).regs .x0 from walk_x0 _ _, show b.regs .x0=(midState s).regs .x0 from walk_x0 _ _,
        seq_x0, seq_x0]
    | x1 => simpa [MachineState.getReg] using final_reg s .x1
    | x2 => simpa [MachineState.getReg] using final_reg s .x2
    | x3 => simpa [MachineState.getReg] using final_reg s .x3
    | x4 => simpa [MachineState.getReg] using final_reg s .x4
    | x5 => simpa [MachineState.getReg] using final_reg s .x5
    | x6 => simpa [MachineState.getReg] using final_reg s .x6
    | x7 => simpa [MachineState.getReg] using final_reg s .x7
    | x8 => simpa [MachineState.getReg] using final_reg s .x8
    | x9 => simpa [MachineState.getReg] using final_reg s .x9
    | x10 => simpa [MachineState.getReg] using final_reg s .x10
    | x11 => simpa [MachineState.getReg] using final_reg s .x11
    | x12 => simpa [MachineState.getReg] using final_reg s .x12
    | x13 => simpa [MachineState.getReg] using final_reg s .x13
    | x14 => simpa [MachineState.getReg] using final_reg s .x14
    | x15 => simpa [MachineState.getReg] using final_reg s .x15
    | x16 => simpa [MachineState.getReg] using final_reg s .x16
    | x17 => simpa [MachineState.getReg] using final_reg s .x17
    | x18 => simpa [MachineState.getReg] using final_reg s .x18
    | x19 => simpa [MachineState.getReg] using final_reg s .x19
    | x20 => simpa [MachineState.getReg] using final_reg s .x20
    | x21 => simpa [MachineState.getReg] using final_reg s .x21
    | x22 => simpa [MachineState.getReg] using final_reg s .x22
    | x23 => simpa [MachineState.getReg] using final_reg s .x23
    | x24 => simpa [MachineState.getReg] using final_reg s .x24
    | x25 => simpa [MachineState.getReg] using final_reg s .x25
    | x26 => simpa [MachineState.getReg] using final_reg s .x26
    | x27 => simpa [MachineState.getReg] using final_reg s .x27
    | x28 => simpa [MachineState.getReg] using final_reg s .x28
    | x29 => simpa [MachineState.getReg] using final_reg s .x29
    | x30 => simpa [MachineState.getReg] using final_reg s .x30
    | x31 => simpa [MachineState.getReg] using final_reg s .x31
  have hmem : a.mem=b.mem := by
    funext w; change a.getMem w=b.getMem w; exact congrFun (final_mem s) w
  have hcode : a.code=b.code := by simp only [a,b,walk_code, seq_code, seq_code]
  have hcomm : a.committed=b.committed := by simp only [a,b,walk_committed, seq_committed, seq_committed]
  have hpub : a.publicValues=b.publicValues := by simp only [a,b,walk_pub, seq_pub, seq_pub]
  have hpriv : a.privateInput=b.privateInput := by simp only [a,b,walk_priv, seq_priv, seq_priv]
  have hib : a.inputBufBase=b.inputBufBase := by simp only [a,b,walk_ib, seq_ib, seq_ib]
  exact ms_eq a b hregs hmem hcode (final_pc s hpc) hcomm hpub hpriv hib


theorem key_ord_all (t : MachineState) (h22 : t.getReg .x22 = 9126809632#64) (h10 : t.getReg .x10 = 1024#64)
    (op : Instr) (h : op ∈ keyOps) : ordinaryStep t (.base op) = some (execInstrBr t op) := by
  simp only [keyOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rw [ord_iff _ _ (by decide)]
  all_goals simp only [memoryArgumentsValid, memAccess, accessValid, rangeValid, signExtend12, h22, h10]
  all_goals decide

theorem key_step_pc (t : MachineState) (op : Instr) (h : op ∈ keyOps) : (execInstrBr t op).pc = t.pc + 4 := by
  simp only [keyOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem key_step_x22 (t : MachineState) (op : Instr) (h : op ∈ keyOps) : (execInstrBr t op).getReg .x22 = t.getReg .x22 := by
  simp only [keyOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem key_step_x10 (t : MachineState) (op : Instr) (h : op ∈ keyOps) : (execInstrBr t op).getReg .x10 = t.getReg .x10 := by
  simp only [keyOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem key_legal (j : Nat) (s : MachineState) (hpc : s.pc = address j)
    (h22 : s.getReg .x22 = 9126809632#64) (h10 : s.getReg .x10 = 1024#64) :
    legal (rowsFrom j keyOps) s := by
  let op1 : Instr := .SRLI .x1 .x4 48
  let op2 : Instr := .LD .x31 .x22 8
  let op3 : Instr := .SD .x10 .x31 8
  let op4 : Instr := .LD .x31 .x22 16
  let op5 : Instr := .SD .x10 .x31 16
  let op6 : Instr := .LD .x31 .x22 24
  let op7 : Instr := .SD .x10 .x31 24
  have m1 : op1∈keyOps := by decide
  have m2 : op2∈keyOps := by decide
  have m3 : op3∈keyOps := by decide
  have m4 : op4∈keyOps := by decide
  have m5 : op5∈keyOps := by decide
  have m6 : op6∈keyOps := by decide
  have m7 : op7∈keyOps := by decide
  change legal (rowsFrom j (op1::op2::op3::op4::op5::op6::op7::[])) s
  let s1 := execInstrBr s op1
  let s2 := execInstrBr s1 op2
  let s3 := execInstrBr s2 op3
  let s4 := execInstrBr s3 op4
  let s5 := execInstrBr s4 op5
  let s6 := execInstrBr s5 op6
  let s7 := execInstrBr s6 op7
  have pc1 : s1.pc = address (j+1) := by rw [key_step_pc s op1 m1, hpc]; exact address_succ j
  have pc2 : s2.pc = address (j+2) := by rw [key_step_pc s1 op2 m2, pc1]; exact address_succ (j+1)
  have pc3 : s3.pc = address (j+3) := by rw [key_step_pc s2 op3 m3, pc2]; exact address_succ (j+2)
  have pc4 : s4.pc = address (j+4) := by rw [key_step_pc s3 op4 m4, pc3]; exact address_succ (j+3)
  have pc5 : s5.pc = address (j+5) := by rw [key_step_pc s4 op5 m5, pc4]; exact address_succ (j+4)
  have pc6 : s6.pc = address (j+6) := by rw [key_step_pc s5 op6 m6, pc5]; exact address_succ (j+5)
  have pc7 : s7.pc = address (j+7) := by rw [key_step_pc s6 op7 m7, pc6]; exact address_succ (j+6)
  have x22_1 := key_step_x22 s op1 m1
  have x10_1 := key_step_x10 s op1 m1
  have x22_2 := key_step_x22 s1 op2 m2
  have x10_2 := key_step_x10 s1 op2 m2
  have x22_3 := key_step_x22 s2 op3 m3
  have x10_3 := key_step_x10 s2 op3 m3
  have x22_4 := key_step_x22 s3 op4 m4
  have x10_4 := key_step_x10 s3 op4 m4
  have x22_5 := key_step_x22 s4 op5 m5
  have x10_5 := key_step_x10 s4 op5 m5
  have x22_6 := key_step_x22 s5 op6 m6
  have x10_6 := key_step_x10 s5 op6 m6
  have x22_7 := key_step_x22 s6 op7 m7
  have x10_7 := key_step_x10 s6 op7 m7
  refine ⟨hpc, ?_, ?_⟩
  · simpa [op1] using key_ord_all s h22 h10 op1 m1
  · change legal (rowsFrom (j+1) (op2::op3::op4::op5::op6::op7::[])) s1
    refine ⟨pc1, ?_, ?_⟩
    · simpa [op2, s1] using key_ord_all s1 (x22_1.trans h22) (x10_1.trans h10) op2 m2
    · change legal (rowsFrom (j+2) (op3::op4::op5::op6::op7::[])) s2
      refine ⟨pc2, ?_, ?_⟩
      · simpa [op3, s2] using key_ord_all s2 (x22_2.trans (x22_1.trans h22)) (x10_2.trans (x10_1.trans h10)) op3 m3
      · change legal (rowsFrom (j+3) (op4::op5::op6::op7::[])) s3
        refine ⟨pc3, ?_, ?_⟩
        · simpa [op4, s3] using key_ord_all s3 (x22_3.trans (x22_2.trans (x22_1.trans h22))) (x10_3.trans (x10_2.trans (x10_1.trans h10))) op4 m4
        · change legal (rowsFrom (j+4) (op5::op6::op7::[])) s4
          refine ⟨pc4, ?_, ?_⟩
          · simpa [op5, s4] using key_ord_all s4 (x22_4.trans (x22_3.trans (x22_2.trans (x22_1.trans h22)))) (x10_4.trans (x10_3.trans (x10_2.trans (x10_1.trans h10)))) op5 m5
          · change legal (rowsFrom (j+5) (op6::op7::[])) s5
            refine ⟨pc5, ?_, ?_⟩
            · simpa [op6, s5] using key_ord_all s5 (x22_5.trans (x22_4.trans (x22_3.trans (x22_2.trans (x22_1.trans h22))))) (x10_5.trans (x10_4.trans (x10_3.trans (x10_2.trans (x10_1.trans h10))))) op6 m6
            · change legal (rowsFrom (j+6) (op7::[])) s6
              refine ⟨pc6, ?_, ?_⟩
              · simpa [op7, s6] using key_ord_all s6 (x22_6.trans (x22_5.trans (x22_4.trans (x22_3.trans (x22_2.trans (x22_1.trans h22)))))) (x10_6.trans (x10_5.trans (x10_4.trans (x10_3.trans (x10_2.trans (x10_1.trans h10)))))) op7 m7
              · change legal (rowsFrom (j+7) ([])) s7
                exact trivial


theorem tail_eq : WriterFrame.tailRows=rowsFrom 732 keyOps++[(739,.JAL .x0 13428),(4096,.SRLI .x19 .x19 1),(4097,.ADDI .x19 .x19 132),(4098,.ADDI .x25 .x9 0),(4099,.SUB .x9 .x9 .x26)] := rfl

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

private theorem jump (u : MachineState) (upc : u.pc=address 739) :
    execInstrBr (u.setPC (address 13165+BitVec.ofNat 64 28)) (.JAL .x0 2060848)=execInstrBr u (.JAL .x0 13428) := by
  change (u.setPC _).setPC (address 13165+BitVec.ofNat 64 28+signExtend21 2060848)=u.setPC (u.pc+signExtend21 13428)
  rw [upc,show address 13165+BitVec.ofNat 64 28+signExtend21 2060848=address 4096 by decide,
    show address 739+signExtend21 13428=address 4096 by decide];rfl

/-- From the donor row 732 copy the old epilogue path reaches the donor writer's start. -/
theorem shifted (v : MachineState) (l : legal WriterFrame.tailRows v) :
    legal oldEpiRows (v.setPC (address 13165)) ∧ walkRows (v.setPC (address 13165)) oldEpiRows=WriterFrame.writerStart v := by
  rw [tail_eq] at l
  obtain ⟨l1,l2⟩:=WriterFrame.legal_split v _ _ l
  obtain ⟨upc,ordJ,l3⟩:=l2
  have w:=walk_shift v 732 13165
  constructor
  · apply legal_join _ _ _ (legal_shift keyOps key_shiftable key_valid v 732 13165 l1)
    rw [w]
    refine ⟨by rw [pc_of_set];decide,(ord_iff _ _ rfl).2 rfl,?_⟩
    rw [jump _ upc];exact l3
  · unfold WriterFrame.writerStart
    rw [tail_eq,oldEpiRows,oldTailRows,walkRows,walkRows,List.foldl_append,List.foldl_append]
    change List.foldl _ (walkRows (v.setPC (address 13165)) (rowsFrom 13165 keyOps)) _=
      List.foldl _ (walkRows v (rowsFrom 732 keyOps)) _
    rw [w]
    simp only [List.foldl_cons,List.foldl_nil]
    rw [jump _ upc]

set_option maxHeartbeats 4000000 in
theorem present : WriterImage.present epiRows := by
  intro q hq st pc
  rw [show epiRows=[(13166,.SRLI .x1 .x4 48),(13167,.LD .x31 .x22 8),(13168,.SD .x10 .x31 8),(13169,.LD .x31 .x22 16),
    (13170,.SD .x10 .x31 16),(13171,.LD .x31 .x22 24),(13172,.SD .x10 .x31 24),(13173,.JAL .x0 2060860)] from rfl] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact OpeningCode.fetchAt 837 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 838 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 839 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 840 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 841 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 842 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 843 _ (by decide +kernel) st pc
  · exact OpeningCode.fetchAt 844 _ (by decide +kernel) st pc

theorem new_mid_mem (s : MachineState) : (newMidState s).mem=s.mem :=
  Straight.noStore s newReturnOps (by intro r j;simp [newReturnOps])

theorem epi_legal (u : MachineState) (hpc : u.pc=wordPC 13144) : legal epiRows (newMidState u) := by
  have hmid : (newMidState u).pc = wordPC 13166 := new_mid_pc u hpc
  have hkey : legal (rowsFrom 13166 keyOps) (newMidState u) :=
    key_legal 13166 (newMidState u) hmid (new_x22 u) (new_x10 u)
  have hpcK : (walkRows (newMidState u) (rowsFrom 13166 keyOps)).pc = address 13173 := by
    have h := key_pc_new u (show (newMidState u).pc=wordPC 13166 from hmid)
    simpa [newMidState, address, wordPC] using h
  have hlast : legal newTailRows (walkRows (newMidState u) (rowsFrom 13166 keyOps)) := by
    refine ⟨hpcK, ?_, trivial⟩
    simp [ordinaryStep, memoryArgumentsValid, memAccess]
  rw [epiRows]
  exact legal_join _ _ _ hkey hlast

theorem written (u : MachineState) (hpc : u.pc=wordPC 13144) (l : legal WriterFrame.tailRows (returned u)) :
    walkRows (newMidState u) epiRows = WriterFrame.writerStart (returned u) := by
  have hmid : (midState u).pc = wordPC 13165 := by
    rw [show (midState u).pc = u.pc + BitVec.ofNat 64 (4*returnOps.length) from Straight.seq_pc .., hpc]
    decide
  have hset : (returned u).setPC (address 13165) = midState u := by
    change ((midState u).setPC (wordPC 732)).setPC (address 13165) = midState u
    rw [show address 13165 = wordPC 13165 from rfl]
    cases h : midState u
    simp_all [MachineState.setPC]
  have hwalk := final_state_eq u hpc
  rw [← hset] at hwalk
  exact hwalk.trans (shifted (returned u) l).2

theorem run_new (u : MachineState) (hpc : u.pc=wordPC 13144)
    (l : legal WriterFrame.tailRows (returned u)) (fuel : Nat) :
    execute WriterImage.im (8+fuel) (newMidState u) true =
      (do let z ← execute WriterImage.im fuel (WriterFrame.writerStart (returned u)) true;return z.charge 8 0) := by
  have leg := epi_legal u hpc
  have walk := written u hpc l
  rw [show 8+fuel=epiRows.length+fuel from rfl,w64_walk_rows_run (newMidState u) epiRows leg present fuel true,walk]
  rfl

theorem virtual_mem {a b : MachineState} (h : a.mem = b.mem) : virtualTd a = virtualTd b := by
  simp only [virtualTd, readBuffer, MachineState.getByte, MachineState.getMem]
  rw [h]

theorem virtual_new (u : MachineState) : virtualTd (newMidState u) = virtualTd (returned u) := by
  apply virtual_mem
  rw [new_mid_mem, return_mem]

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
  return newMidState t
noncomputable def rebuilt (o : Oracle) (td : TD) (p : Positions) := newMidState (fixedPositions o p p.card 0 (beginAt td p))

theorem counted (o : Oracle) (td : TD) (p : Positions) :
    o.run (rebuilding td p)=pure (rebuilt o td p,30*p.card) := by
  rw [rebuilding,oracle_run_bind,counted_positions,pure_bind];simp only [oracle_run_pure,pure_bind,Nat.add_zero,rebuilt]

def replaySteps (p : Positions) := 57+OpeningCode.dispSteps (p.card%128)+posSteps p.card

theorem replay_run (td : TD) (p : Positions) (nz : 0< p.card) :
    Runs image (orig td p) (rebuilding td p) (replaySteps p) (30*p.card) := by
  let st:=Handoff.start td p nz
  have cm:=cells td p nz
  have ind : IndexWords (beginAt td p) p:=index td p nz
  have a:=run_enter (orig td p) rfl (nonzero td p nz)
  have a2 : Runs image (entered td p) (Pure.pure (beginAt td p)) (OpeningCode.dispSteps (p.card%128)) 0 :=
    deterministic (OpeningCode.dispatch_run _ _ (Nat.mod_lt _ (by decide)) (entered_pc td p nz) (entered_low td p nz))
  have b:=run_positions _ _ p p.card 0 (by omega) st _ cm ind
  have c:=compose (next:=fun t => Pure.pure (newMidState t)) b (by
    intro t hit
    have done_:=(post_positions _ _ t p p.card 0 (by omega) st _ cm ind hit).1
    exact new_mid_run t done_.pc)
  have d2:=compose (next:=fun _ => rebuilding td p) a2 (by
    intro t hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t;exact c)
  have d:=compose (next:=fun _ => rebuilding td p) a (by
    intro t hit;simp only [support_pure,Set.mem_singleton_iff] at hit;subst t
    simpa only [pure_bind,entered] using d2)
  rw [replaySteps,show 57+OpeningCode.dispSteps (p.card%128)+posSteps p.card=35+(OpeningCode.dispSteps (p.card%128)+(posSteps p.card+22)) by omega]
  simpa only [pure_bind,Nat.zero_add,Nat.add_zero] using d

theorem exit (td : TD) (p : Positions) (nz : 0< p.card) (t : MachineState) (hit : t∈support (rebuilding td p)) :
    GroupedOpening.legal EpilogueRows.epiRows t ∧
      Ready (virtualTd t) p (keyOf (virtualTd t)) (GroupedOpening.walkRows t EpilogueRows.epiRows) 0 := by
  simp only [rebuilding,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,ran,rfl⟩:=hit
  obtain ⟨fin,keep,heap,m⟩:=post_positions _ _ u p p.card 0 (by omega) (Handoff.start td p nz) _ (cells td p nz) (index td p nz) ran
  have hupc : u.pc=wordPC 13144 := (post_positions _ _ u p p.card 0 (by omega) (Handoff.start td p nz) _ (cells td p nz) (index td p nz) ran).1.pc
  have hrel := Handoff.relation td p nz u heap m keep (Handoff.final_cursor _ _ fin)
  have hbegin := WriterFrame.begin (virtualTd (returned u)) p nz _ hrel
  constructor
  · exact EpilogueRows.epi_legal u hupc
  · rw [EpilogueRows.written u hupc hbegin.1]
    rw [EpilogueRows.virtual_new u]
    exact hbegin.2

theorem exit_pc (td : TD) (p : Positions) (nz : 0< p.card) (t : MachineState) (hit : t∈support (rebuilding td p)) :
    t.pc=wordPC 13166 := by
  simp only [rebuilding,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,ran,rfl⟩:=hit
  exact new_mid_pc u (post_positions _ _ u p p.card 0 (by omega) (Handoff.start td p nz) _ (cells td p nz) (index td p nz) ran).1.pc

def rest (p : Positions) := 549755813888-(replaySteps p+8+loopSteps p p.card 0)
private theorem allowance (p : Positions) :
    W64.actual.steps .opening=replaySteps p+(8+(loopSteps p p.card 0+rest p)) ∧ 5+2^30≤ rest p := by
  have n:=GroupedOpening.Layout2.card_bound p
  have ps:=pos_steps_le p.card
  have ds:=OpeningCode.disp_le (p.card%128)
  have q:=GroupedOpening.Layout2F.loop_steps_bound p p.card 0
  change 549755813888=_ ∧ _;unfold rest replaySteps;omega

def price (p : Positions) := 65+OpeningCode.dispSteps (p.card%128)+posSteps p.card+210*p.card+loopCycles p p.card 0
def calls (p : Positions) := 30*p.card+loopCalls p p.card 0
def writerStart (t : MachineState) := GroupedOpening.walkRows t EpilogueRows.epiRows
def writer (t : MachineState) (p : Positions) := loopTrace p p.card 0 (writerStart t)

private theorem hand (td : TD) (p : Positions) (nz : 0< p.card) (s : MachineState) (h : s∈support (rebuilding td p)) :
    execute image (8+(loopSteps p p.card 0+rest p)) s true =
      (do let u ← writer s p; let z ← execute image (rest p) u true
          return z.charge (8+loopCycles p p.card 0) (loopCalls p p.card 0)) := by
  simp only [rebuilding,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨u,ran,rfl⟩:=h
  obtain ⟨fin,keep,heap,m⟩:=post_positions _ _ u p p.card 0 (by omega) (Handoff.start td p nz) _ (cells td p nz) (index td p nz) ran
  have hupc : u.pc=wordPC 13144 := (post_positions _ _ u p p.card 0 (by omega) (Handoff.start td p nz) _ (cells td p nz) (index td p nz) ran).1.pc
  have hrel := Handoff.relation td p nz u heap m keep (Handoff.final_cursor _ _ fin)
  have hbegin := WriterFrame.begin (virtualTd (returned u)) p nz _ hrel
  have walkEq := EpilogueRows.written u hupc hbegin.1
  rw [EpilogueRows.run_new u hupc hbegin.1 (loopSteps p p.card 0+rest p)]
  simp only [writer]
  rw [show writerStart (newMidState u)=WriterFrame.writerStart (returned u) from walkEq]
  rw [GroupedOpening.Layout2F.w64_loop_run (virtualTd (returned u)) p (keyOf (virtualTd (returned u))) _ p.card 0 _ hbegin.2 (by omega)]
  simp only [bind_assoc,pure_bind]
  apply bind_congr;intro u';apply bind_congr;intro z;apply congrArg Pure.pure;cases z
  simp [Execution.charge,Nat.add_assoc]

private theorem open_run_from (a : Submission) (td : BitVec (8*a.sizes.trapdoor)) (p : Positions) :
    a.run .opening (td,p)=execute (a.image .opening) (a.steps .opening) (a.initialState .opening (td,p)) true := rfl

private theorem at_loader (td : TD) (p : Positions) (nz : 0< p.card) :
    execute image (replaySteps p+(8+(loopSteps p p.card 0+rest p))) (orig td p) true =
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
