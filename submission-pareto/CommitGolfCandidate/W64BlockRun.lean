import CommitGolfCandidate.W64BlockEntry
import CommitGolfCandidate.W64LaneLoop
import CommitGolfCandidate.W64TileContent
import CommitGolfCandidate.W64Latch

namespace CommitGolfCandidate.W64.Block
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Seg Straight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

/-- The 29 setup instructions reach the first lane at word 181067. -/
def start (s : MachineState) := (prepared s).setPC (wordPC 181064)
/-- The last lane falls into the restore block at word 193642. -/
def back (t : MachineState) := t.setPC (wordPC 193639)

def parents (b : Nat) (s : MachineState) : Trace := do
  let t ← Group.laneTrace (firstG b) 0 64 (start s)
  return seq (back t) restore

def endParents (o : Oracle) (b : Nat) (s : MachineState) :=
  seq (back (Group.laneEnd o (firstG b) 0 64 (start s))) restore

private theorem decodeBaseOf (w : BitVec 32) (op : Instr) (h : Manifest.decodeBase w=some op) :
    decodeInstruction w=some (.base op) := by
  unfold Manifest.decodeBase at h
  cases e : decodeInstruction w with
  | none => simp [e] at h
  | some v => cases v <;> simp_all

theorem back_mem (t : MachineState) : (back t).mem=t.mem := rfl

theorem start_reg (s : MachineState) (q : Reg) : (start s).getReg q=(prepared s).getReg q := by
  unfold start;simp only [MachineState.getReg_setPC]

theorem start_view (s : MachineState) (w : Nat) : memoryView (start s) w=memoryView (prepared s) w := by
  unfold start memoryView;exact MachineState.getMem_setPC

theorem start_outside (s : MachineState) (w : Nat) (low : 32≤w) (top : w<2^33) :
    memoryView (start s) w=memoryView s w :=
  (start_view s w).trans (outside (prologueInput s) prologue w low top)

theorem start_entry (s : MachineState) (b : Nat) (hb : b<1024)
    (msg : s.getReg .x10=W (4152+4194304*(b+1))) (sel : s.getReg .x5=0) (bias : LowBias s) :
    Node.Entry (start s) (firstG b) 0 none ∧ (start s).getReg .x16=131072 := by
  have h := prologue_regs (prologueInput s) b hb msg sel bias
  have key := start_reg s
  exact ⟨⟨fun r x e => (key r).trans (h.1.pointers r x e),(key _).trans h.1.sel,(key _).trans h.1.width,
    (key _).trans h.1.kind,(key _).trans h.1.mask⟩,(key _).trans h.2⟩

theorem counted_parents (o : Oracle) (b : Nat) (s : MachineState) :
    o.run (parents b s)=Pure.pure (endParents o b s,4032) := by
  rw [parents,oracle_run_bind,Group.counted,pure_bind]
  simp only [oracle_run_pure,pure_bind,endParents]

theorem msg_value (b : Nat) : wordAddress (entryWord (Tile.boundary b))=W (4152+4194304*(b+1)) := by
  have h : Tile.boundary b%4096=0 := by dsimp [Tile.boundary,Tile.first];omega
  have rk : rank (Tile.boundary b)=0 := by unfold rank;rw [h]
  rw [entryWord,ite_eq_left (by omega : rank (Tile.boundary b)≤1)]
  unfold wordAddress W;apply congrArg;dsimp [Tile.boundary,Tile.first,msgWord];omega

private theorem prologue_pc (s : MachineState) :
    (prepared s).pc=wordPC 181064 := by unfold prepared;rw [seq_pc];rfl

private theorem start_pc (s : MachineState) :
    (start s).pc=wordPC (GroupCode.startWord 0) := rfl

private theorem last_pc (b : Nat) (s t : MachineState)
    (post : Group.ManyPost (firstG b) 0 64 (start s) t) : t.pc=wordPC 193639 := by
  rw [post.pc,start_pc s];rfl

theorem parents_run (b : Nat) (hb : b<1024) (s : MachineState) (pc : s.pc=wordPC 181038)
    (r : PacketRegs s (Tile.boundary b)) (bias : LowBias s) : Runs Group.img s (parents b s) 12621 4032 := by
  let t := start s
  have ready := start_entry s b hb (r.msg.trans (msg_value b)) r.selector bias
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  have lo : 65536≤firstG b := by unfold firstG;omega
  have lanes := Group.lane_run (firstG b) 0 64 t lo hi (by decide) ready.1 ready.2 (start_pc s)
  have tail (u : MachineState) (hit : u∈support (Group.laneTrace (firstG b) 0 64 t)) :
      Runs Group.img u (Pure.pure (seq (back u) restore)) restore.length 0 := by
    have post := Group.lane_post (firstG b) 0 64 t u lo hi (by decide) ready.1 ready.2 hit
    have lp := last_pc b s u post
    have e : back u=u := by unfold back;rw [←lp];rfl
    rw [e];exact Straight.run _ _ _ (lp ▸ restore_site)
  have inner := Seg.compose lanes tail
  have prep := prepare_run s pc
  have sp : start s=prepared s := by unfold start;rw [←prologue_pc s];rfl
  rw [←sp] at prep
  have both := Seg.compose (next:=fun u => Group.laneTrace (firstG b) 0 64 u >>= fun v => Pure.pure (seq (back v) restore))
    prep (by intro u eq;simp only [support_pure,Set.mem_singleton_iff] at eq;subst u;exact inner)
  rw [pure_bind] at both
  have cost : prologue.length+(Group.laneSteps 0 64+restore.length)=12621 := by decide
  rw [cost] at both
  exact both

theorem restore_readonly : ∀ r j, Cmd.save r j ∉ restore := by intro r j;simp [restore,loadOps,saved,deriveOps,nextOps]

structure ParentsPost (b : Nat) (s t : MachineState) : Prop where
  pc : t.pc=wordPC 193659
  regs : PacketRegs t (Tile.boundary b)
  bias : LowBias t
  frame : ParentFrame (memoryView s) (memoryView t)
  roots : ∀ n, 65536≤n → n<firstG b → nodeDigest t n=nodeDigest s n

private theorem read32 (a b : MachineState) (g : Nat)
    (eq : ∀ j<4, memoryView a (treeWord g+j)=memoryView b (treeWord g+j)) : nodeDigest a g=nodeDigest b g := by
  unfold nodeDigest
  apply aligned_buffer_eq _ _ _ (by decide)
  intro j hj
  rw [eq _ hj]
  have w := read_digest_word b (8*treeWord g) j (by omega) hj
  simpa only [memoryView,wordAddress,Nat.mul_add] using w.symm

theorem post (b : Nat) (hb : b<1024) (s t : MachineState) (pc : s.pc=wordPC 181038)
    (r : PacketRegs s (Tile.boundary b)) (bias : LowBias s) (hit : t∈support (parents b s)) : ParentsPost b s t := by
  simp only [parents,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨u,hit,rfl⟩ := hit
  let p := start s
  have ready := start_entry s b hb (r.msg.trans (msg_value b)) r.selector bias
  have lo : 65536≤firstG b := by unfold firstG;omega
  have hi : firstG b+64≤131072 := by unfold firstG;omega
  have gp := Group.lane_post (firstG b) 0 64 p u lo hi (by decide) ready.1 ready.2 hit
  have flat : (seq (back u) restore).mem=u.mem := noStore (back u) restore restore_readonly
  have restored : Saved s u := by
    intro x hx
    have j := x.2.isLt
    have before := saved_prologue (prologueInput s) x hx
    change memoryView u x.2.val=_
    rw [←read_word,gp.outside _ _ (by omega) (Or.inl (by unfold treeWord;omega)),read_word]
    exact (start_view s _).trans before
  have regs (rr : Reg) (used : rr∈saved.map Prod.fst ∨ rr∈stable) :
      (seq (back u) restore).getReg rr=s.getReg rr := by
    rcases used with h|h
    · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
      exact (restored_saved (back u) x hx).trans (restored x hx)
    · have safe : ∀ rr∈stable, Reg.x10≠rr ∧ Reg.x12≠rr ∧ Reg.x14≠rr := by decide +kernel
      obtain ⟨a,b,c⟩ := safe _ h
      exact (stable_restore (back u) rr h).trans ((gp.regs rr a b c).trans
        ((start_reg s rr).trans (stable_prologue (prologueInput s) rr h)))
  have derived (dest source : Reg) (bias : BitVec 12) (live : source∈stable)
      (check : (Sym.sym restore).reg dest = .plus (.reg source) (.val (signExtend12 bias))) :
      (seq (back u) restore).getReg dest = s.getReg source + signExtend12 bias := by
    have kept := (stable_restore (back u) source live).symm.trans (regs source (Or.inr live))
    have value := Sym.reg (back u) restore dest (.plus (.reg source) (.val (signExtend12 bias))) check
    exact value.trans (congrArg (fun v : Word => v + signExtend12 bias) kept)
  have bias_p : LowBias (prepared s) := bias_prologue (prologueInput s) bias
  have bias_out : LowBias (seq (back u) restore) := by
    constructor
    · change (seq (back u) restore).mem _ = _; rw [flat]
      change memoryView u 11 = _; rw [←read_word,gp.outside _ _ (by omega) (Or.inl (by unfold treeWord;omega)),read_word]
      exact (start_view s 11).trans bias_p.1
    · change (seq (back u) restore).mem _ = _; rw [flat]
      change memoryView u 12 = _; rw [←read_word,gp.outside _ _ (by omega) (Or.inl (by unfold treeWord;omega)),read_word]
      exact (start_view s 12).trans bias_p.2
  refine ⟨?_,?_,bias_out,?_,?_⟩
  · rw [seq_pc];rfl
  · constructor
    · exact (regs .x10 (by decide)).trans r.msg
    · exact (derived .x20 .x28 112 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x23 .x28 3984 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x25 .x28 3760 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x26 .x28 3536 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x27 .x28 224 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (regs .x28 (by decide)).trans r.a1
    · exact (derived .x29 .x28 3872 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x30 .x28 3648 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x8 .x28 2984 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x9 .x28 2760 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x18 .x28 2536 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x19 .x28 2312 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x21 .x28 3096 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x22 .x28 2872 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x4 .x28 2648 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x7 .x28 2424 (by decide) (by decide +kernel)).trans
        (by rw [r.a1]; decide)
    · exact (derived .x1 .x2 4040 (by decide) (by decide +kernel)).trans
        (by rw [r.close]; decide)
    · exact (regs .x2 (by decide)).trans r.close
    · exact (regs .x31 (by decide)).trans r.farOdd
    · exact (derived .x6 .x31 56 (by decide) (by decide +kernel)).trans
        (by rw [r.farOdd]; decide)
    · exact (regs .x3 (by decide)).trans r.link
    · exact (regs .x24 (by decide)).trans r.counter
    · exact (regs .x5 (by decide)).trans r.selector
    · exact Sym.reg (back u) restore .x11 (.val 200) (by decide +kernel)
    · exact Sym.reg (back u) restore .x13 (.val 1) (by decide +kernel)
    · exact (regs .x15 (by decide)).trans r.limit
  · intro w top low away
    change (seq (back u) restore).mem _=_
    rw [flat]
    change memoryView u w=_
    rw [←read_word,gp.outside _ _ (by omega) (by unfold firstG treeWord at *;omega),read_word]
    exact start_outside s w low top
  · intro n lower upper
    rw [nodeDigest,read_buffer_memory_congr _ u flat,gp.outside _ _ (by unfold treeWord firstG at *;omega)
      (Or.inl (by unfold treeWord;omega))]
    apply read32 p s n
    intro j hj;exact start_outside s _ (by unfold treeWord;omega) (by unfold treeWord firstG at *;omega)

end CommitGolfCandidate.W64.Block
