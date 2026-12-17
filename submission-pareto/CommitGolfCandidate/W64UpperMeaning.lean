import CommitGolfCandidate.W64UpperRows
import CommitGolfCandidate.GroupedQMeaning
import CommitGolfCandidate.QuartetWordBridge

namespace CommitGolfCandidate.W64.Upper
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
attribute [local irreducible] execute readBuffer writeBits QuartetCommit.physicalHeap

structure BaseRegs (s : MachineState) : Prop where
  h0 : s.getReg .x5=0
  width : s.getReg .x11=64
  kind : s.getReg .x13=0
  heap : s.getReg .x9=wordAddress (treeWord 0)
  out : s.getReg .x8=4294971392
  mask : s.getReg .x6=16383

structure RowRegs (s : MachineState) (multi : Bool) (n endNode : Nat) extends BaseRegs s, ParentRegs s n where
  counter : multi = true → s.getReg .x20=wordAddress (treeWord endNode)

theorem post_row (s : MachineState) (multi : Bool) (n : Nat) (y : BitVec 256) (left : Nat) (r : RowRegs s multi n left) :
    RowRegs (after s n y) multi (n+1) left := by
  have nx:=next_regs s n y r.toParentRegs
  exact {
    toParentRegs := nx
    h0 := nx.selector
    width := nx.size
    kind := nx.primitive
    out := (keeps s n y _ (by decide) (by decide) (by decide)).trans r.out
    mask := (keeps s n y _ (by decide) (by decide) (by decide)).trans r.mask
    counter := fun hm => (keeps s n y _ (by decide) (by decide) (by decide)).trans (r.counter hm)
  }

theorem rows_post (multi : Bool) (k n left ip : Nat) (s t : MachineState) (r : RowRegs s multi n left) (pc : s.pc=wordPC ip)
    (reach : t∈support (rows k n s)) : RowRegs t multi (n+k) left ∧ t.pc=wordPC (ip+6*k) := by
  induction k generalizing n ip s with
  | zero => simp only [rows,support_pure,Set.mem_singleton_iff] at reach;subst t;simpa using And.intro r pc
  | succ k ih =>
    rw [rows,mem_support_bind_iff] at reach
    obtain ⟨y,_,h⟩:=reach
    have v := ih (n+1) (ip+6) _ (post_row _ multi _ y _ r) (next_pc s n y ip pc) h
    simpa only [show n+(k+1)=n+1+k by omega,show ip+6*(k+1)=ip+6+6*k by omega] using v

def fixedRows (o : Oracle) : Nat → Nat → MachineState → MachineState
  | 0,_,s => s
  | k+1,n,s => fixedRows o k (n+1) (after s n (o.compression (parentInput s n)))

theorem counted_rows (o : Oracle) (k n : Nat) (s : MachineState) :
    o.run (rows k n s)=pure (fixedRows o k n s,k) := by
  induction k generalizing n s with
  | zero => exact oracle_run_pure ..
  | succ k ih =>
    simp only [rows,fixedRows,oracle_run_public_bind,ih,pure_bind,Nat.add_comm 1];rfl

structure LevelMem (heap : Nat → BitVec 256) (before : Memory) (base n : Nat) (s : MachineState) : Prop where
  nodes : ∀ j, base≤j → j<131072 → (j<n ∨ 2*base≤j) → nodeDigest s j=heap j
  high : ∀ w, unitFloor≤w → w<2^33 → memoryView s w=before w

theorem level_mem_congr {heap before base n s t} (mem : t.mem=s.mem) (m : LevelMem heap before base n s) :
    LevelMem heap before base n t := by
  constructor
  · intro j lo hi got
    exact (read_buffer_memory_congr t s mem _ _).trans (m.nodes j lo hi got)
  · intro w lo hi
    change t.mem _=_
    rw [mem];exact m.high w lo hi

theorem row_content (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory) (base n : Nat)
    (positive : 0<base) (level : 2*base≤65536) (lo : base≤n) (hi : n<2*base)
    (s : MachineState) (r : ParentRegs s n) (mask : s.getReg .x6=16383)
    (content : LevelMem (QuartetCommit.physicalHeap o msg salts) before base n s) :
    LevelMem (QuartetCommit.physicalHeap o msg salts) before base (n+1) (after s n (o.compression (parentInput s n))) := by
  let heap:=QuartetCommit.physicalHeap o msg salts
  let y:=o.compression (parentInput s n)
  have stored := row_memory s n y r mask (by omega)
  have val : pad238 y=heap n := by
    dsimp only [y];rw [child_pair,content.nodes (2*n+1) (by omega) (by omega) (Or.inr (by omega)),
      content.nodes (2*n) (by omega) (by omega) (Or.inr (by omega))]
    exact (QuartetCommit.physical_heap_238 o msg salts n (by omega) (by omega)).symm
  have capacity : 8*treeWord n+32 ≤ 2^64 := by unfold treeWord;omega
  constructor
  · intro j jlo jhi got
    unfold nodeDigest;rw [read_buffer_memory_congr _ _ stored]
    by_cases eq : j=n
    · subst j
      have written := write_bits_digest (bits:=256) s (8*treeWord n) 0 (pad238 y) (by decide) (by decide)
      simp only [Nat.add_zero,Nat.mul_zero,BitVec.extractLsb'_eq_self] at written
      exact written.trans val
    · apply Eq.trans _ (content.nodes j jlo jhi (by omega))
      apply write_bits_read_outside
      · exact capacity
      · unfold treeWord;omega
      · unfold treeWord;omega
  · intro w lower upper
    rw [←read_word,read_buffer_memory_congr _ _ stored]
    have sep:=write_bits_read_outside (bits:=256) s (pad238 y) (8*treeWord n) (8*w) 8 capacity
      (by omega) (Or.inr (by unfold treeWord unitFloor cellFirst at *;omega))
    exact sep.trans ((read_word s w).trans (content.high w lower upper))

theorem rows_content (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (before : Memory) (multi : Bool) (base n k left : Nat)
    (positive : 0<base) (level : 2*base≤65536) (lo : base≤n) (hi : n+k≤2*base)
    (s : MachineState) (r : RowRegs s multi n left) (content : LevelMem (QuartetCommit.physicalHeap o msg salts) before base n s) :
    LevelMem (QuartetCommit.physicalHeap o msg salts) before base (n+k) (fixedRows o k n s) := by
  induction k generalizing s n with
  | zero => exact content
  | succ k ih =>
    let y := o.compression (parentInput s n)
    have good := row_content o msg salts before base n positive level lo (by omega) s r.toParentRegs r.mask content
    have v := ih (n+1) (by omega) (by omega) _ (post_row s multi n y left r) good
    simpa only [fixedRows,show n+(k+1)=n+1+k by omega] using v

end CommitGolfCandidate.W64.Upper
