import CommitGolfCandidate.W64ReplayRow
import CommitGolfCandidate.W64Segments
import CommitGolfCandidate.GroupedEval
import CommitGolfCandidate.W64Pairs
import CommitGolfCandidate.TwoPermutationParent

set_option pp.maxSteps 180

-- W64ReplayStep
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open ReplayRow Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

abbrev image := Artifact.submission.image .opening
def first (r : Fin 5) := decide (r.val=0)
def isHole (v : Fin 32) (r : Fin 5) (j : Nat) := decide (j=holeOf v r)
/-- Which cell `(x10, x12)` currently points to when traversal is at `j`: `j` itself on active cells,
`j+1` on a non-trailing hole, and `endCell v r` on a trailing hole or at stage completion. -/
def ptrCell (v : Fin 32) (r : Fin 5) (j : Nat) : Nat :=
  if j < width r then
    if j = holeOf v r then
      if j + 1 < width r then j + 1 else width r - 2
    else j
  else endCell v r

theorem ptrCell_zero (v : Fin 32) (r : Fin 5) : ptrCell v r 0 = startCell v r := by
  revert v r; decide +kernel

theorem ptrCell_end (v : Fin 32) (r : Fin 5) : ptrCell v r (width r) = endCell v r := by
  simp [ptrCell]

theorem ptrCell_active (v : Fin 32) (r : Fin 5) (j : Nat) (hi : j < width r) (lv : j ≠ holeOf v r) :
    ptrCell v r j = j := by
  simp [ptrCell, hi, lv]

theorem ptrCell_step : ∀ v : Fin 32, ∀ r : Fin 5, ∀ j : Fin 32, j.val < width r →
    ptrCell v r j.val + stepKind v r j.val = ptrCell v r (j.val + 1) := by
  decide +kernel

theorem ptrCell_bound (v : Fin 32) (r : Fin 5) (j : Nat) : ptrCell v r j < width r := by
  have w2 : 2 ≤ width r := by fin_cases r <;> decide
  unfold ptrCell endCell
  split <;> repeat (first | split | omega)

/-- Oracle calls a cell makes: none on the position's own path. -/
def live (v : Fin 32) (r : Fin 5) (j : Nat) := if j=holeOf v r then 0 else 1
def cost (v : Fin 32) (r : Fin 5) (j : Nat) := (instructions (first r) (stepKind v r j) (isHole v r j)).length
def node (r : Fin 5) (group j : Nat) := width r*(65536+group)+j
def source (r : Fin 5) (group j : Nat) :=
  if r.val=0 then 603980309+8192*group+256*j else treeWord (2*node r group j)
def target (r : Fin 5) (group j : Nat) := treeWord (node r group j)
def after (v : Fin 32) (r : Fin 5) (group j : Nat) (s : MachineState) (y : BitVec 256) :=
  if j=holeOf v r then s
  else postMove (first r) (stepKind v r j) (postHash (first r) s (target r group j) y)
def query (r : Fin 5) (group j : Nat) (s : MachineState) := readBuffer s (8*source r group j) 64
def cell (v : Fin 32) (r : Fin 5) (group j : Nat) (s : MachineState) : Trace :=
  if j=holeOf v r then pure (after v r group j s 0) else do
  let y ← World.query (.inr (.inl (query r group j s)))
  return after v r group j s y

theorem counted (o : Oracle) (v : Fin 32) (r : Fin 5) (g j : Nat) (s : MachineState) :
    o.run (cell v r g j s)=pure (after v r g j s (o.compression (query r g j s)),live v r j) := by
  unfold cell live
  split
  · rename_i h;rw [oracle_run_pure];simp only [after,if_pos h]
  · simp only [oracle_run_public_bind,oracle_run_pure,pure_bind] <;> rfl

structure Entry (v : Fin 32) (r : Fin 5) (g j : Nat) (s : MachineState) : Prop where
  pc : s.pc=wordPC (ip v r j)
  src : s.getReg .x10=wordAddress (source r g (ptrCell v r j))
  dst : s.getReg .x12=wordAddress (target r g (ptrCell v r j))
  mode : s.getReg .x5=0
  widthReg : s.getReg .x11=64
  kind : s.getReg .x13=0
  stride : s.getReg .x30=2048
  stride2 : s.getReg .x4=4096

theorem bounds (r : Fin 5) (g j : Nat) (small : g<65536) (hi : j< width r) :
    source r g j+8≤2^33 ∧ target r g j+4≤2^33 := by
  fin_cases r <;> simp [source,target,node,width,treeWord] at * <;> omega

theorem run (v : Fin 32) (r : Fin 5) (g j : Nat) (s : MachineState) (small : g<65536) (hi : j< width r) (e : Entry v r g j s) :
    Runs image s (cell v r g j s) (cost v r j) (live v r j) := by
  intro fuel
  by_cases hole : j=holeOf v r
  · have h:=executeHole v r j fuel s
    have cz : cost v r j = 0 := by simp [cost,isHole,hole,instructions]
    simp only [cell,if_pos hole,after,cz,live,pure_bind,Nat.mul_zero,Nat.add_zero,ite_true] at h ⊢
    exact h
  · have b:=bounds r g j small hi
    have pact := ptrCell_active v r j hi hole
    have esrc : s.getReg .x10 = wordAddress (source r g j) := by simpa [pact] using e.src
    have edst : s.getReg .x12 = wordAddress (target r g j) := by simpa [pact] using e.dst
    have h:=executeRow v r j fuel s hi e.pc (source r g j) (target r g j) ⟨esrc,edst,b.1,b.2,e.mode,e.widthReg,e.kind⟩ hole
    simpa only [cell,if_neg hole,bind_assoc,pure_bind,Nat.mul_one,query,after,cost,first,isHole,live,
      decide_eq_false hole] using h

theorem witness (v : Fin 32) (r : Fin 5) (g j : Nat) (s t : MachineState) (h : t∈support (cell v r g j s)) :
    ∃ y, t=after v r g j s y := by
  unfold cell at h;split at h
  · simp only [support_pure,Set.mem_singleton_iff] at h;exact ⟨0,h⟩
  · simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
    obtain ⟨y,_,eq⟩:=h;exact ⟨y,eq⟩

theorem hash_regs (f : Bool) (s : MachineState) (dst : Nat) (y : BitVec 256) (q : Reg) :
    (postHash f s dst y).getReg q=s.getReg q := by
  cases f <;> exact writeBits_register s (wordAddress dst) y q

private theorem move_regs (f : Bool) (kind : Nat) (t : MachineState) (q : Reg)
    (x10 : Reg.x10≠q) (x12 : Reg.x12≠q) : (postMove f kind t).getReg q=t.getReg q := by
  unfold postMove
  split
  · rfl
  · by_cases hk2 : kind = 2 <;> cases f <;>
      simp [ReplayRow.moveOp,hk2,execInstrBr,MachineState.getReg_setPC,Opening.getReg_setReg,x10,x12,false_and,ite_false]

theorem regs (v : Fin 32) (r : Fin 5) (g j : Nat) (s : MachineState) (y : BitVec 256) (q : Reg)
    (a : Reg.x10≠q) (b : Reg.x12≠q) : (after v r g j s y).getReg q=s.getReg q := by
  unfold after;split
  · rfl
  · exact (move_regs _ _ _ q a b).trans (hash_regs ..)

theorem mem (v : Fin 32) (r : Fin 5) (g j : Nat) (s : MachineState) (y : BitVec 256) (small : g<65536) (hi : j< width r)
    (e : Entry v r g j s) (lv : j≠holeOf v r) : (after v r g j s y).mem =
      (writeBits s (wordAddress (target r g j)) (if first r then y else projectReply y)).mem := by
  unfold after;rw [if_neg lv]
  have edst : s.getReg .x12 = wordAddress (target r g j) := by
    simpa [ptrCell_active v r j hi lv] using e.dst
  exact effect _ _ _ _ _ edst (bounds r g j small hi).2

theorem hole_mem (v : Fin 32) (r : Fin 5) (g j : Nat) (s : MachineState) (y : BitVec 256) (hole : j=holeOf v r) :
    (after v r g j s y).mem=s.mem := by
  unfold after;rw [if_pos hole]

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayAdvance
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open ReplayRow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

/-- One past a stage's last word: `width - 1` active cells of `groupStride` words, minus the last active cell's two pointer moves. -/
def finish (v : Fin 32) (r : Fin 5) := base v r+groupStride r*(width r-1)-2
def here (v : Fin 32) (r : Fin 5) (j : Nat) := if j< width r then ip v r j else finish v r

theorem geometry : ∀ v : Fin 32, ∀ r : Fin 5, ∀ j : Fin 32, j.val< width r →
    ip v r j.val + cost v r j.val = here v r (j.val+1) := by decide +kernel

private theorem hash_pc (f : Bool) (s : MachineState) (dst : Nat) (y : BitVec 256) :
    (postHash f s dst y).pc=s.pc+(if f then 4 else 8) := by
  cases f
  · change (writeBits s _ y).pc+4=s.pc+8;rw [written_pc,BitVec.add_assoc] <;> rfl
  · exact written_pc ..

private theorem move_pc (f : Bool) (kind : Nat) (t : MachineState) :
    (postMove f kind t).pc=t.pc+(if kind=0 then 0 else 8) := by
  unfold postMove; split
  · exact (BitVec.add_zero _).symm
  · have step4 : (execInstrBr t (moveOp f kind)).pc = t.pc + 4 := by
      cases f <;> simp [moveOp] <;> split <;> rfl
    change (execInstrBr t (moveOp f kind)).pc + 4 = t.pc + 8
    rw [step4, BitVec.add_assoc]; rfl

private theorem pc_add (a b : Nat) : wordPC (a+b)=wordPC a+BitVec.ofNat 64 (4*b) := by
  simp only [wordPC,Nat.mul_add,←Nat.add_assoc,BitVec.ofNat_add]

theorem step_pc (v : Fin 32) (c : Fin 5) (g j : Nat) (s : MachineState) (y : BitVec 256) (hi : j< width c) (e : Entry v c g j s) :
    (after v c g j s y).pc=wordPC (here v c (j+1)) := by
  have lim : width c≤32 := Nat.div_le_self ..
  rw [←geometry v c ⟨j,by omega⟩ hi]
  unfold after
  split
  · rename_i hole
    have cz : cost v c j = 0 := by simp [cost,isHole,hole,instructions]
    rw [cz,Nat.add_zero,e.pc]
  · rename_i hole
    rw [move_pc,hash_pc,e.pc,pc_add]
    rw [BitVec.add_assoc];apply congrArg
    unfold cost isHole;rw [decide_eq_false hole]
    by_cases kz : stepKind v c j = 0
    · rw [kz]; cases first c <;> rfl
    · simp [instructions,kz]; cases first c <;> rfl

private theorem stepKind_cases : ∀ v : Fin 32, ∀ r : Fin 5, ∀ j : Fin 32,
    stepKind v r j.val = 0 ∨ stepKind v r j.val = 1 ∨ stepKind v r j.val = 2 := by
  decide +kernel

private theorem moved_one (f : Bool) (t : MachineState) :
    (postMove f 1 t).getReg .x10 = t.getReg .x10 + (if f then t.getReg .x30 else 64) ∧
    (postMove f 1 t).getReg .x12 = t.getReg .x12 + 32 := by
  cases f <;> exact ⟨rfl, rfl⟩

private theorem moved_two (f : Bool) (t : MachineState) :
    (postMove f 2 t).getReg .x10 = t.getReg .x10 + (if f then t.getReg .x4 else 128) ∧
    (postMove f 2 t).getReg .x12 = t.getReg .x12 + 64 := by
  cases f <;> exact ⟨rfl, rfl⟩

private theorem after_ptrs (v : Fin 32) (r : Fin 5) (g j : Nat) (s : MachineState) (y : BitVec 256)
    (hi : j < width r) (e : Entry v r g j s) :
    (after v r g j s y).getReg .x10 = wordAddress (source r g (ptrCell v r (j+1))) ∧
    (after v r g j s y).getReg .x12 = wordAddress (target r g (ptrCell v r (j+1))) := by
  have lim : width r ≤ 32 := Nat.div_le_self ..
  have pstep := ptrCell_step v r ⟨j, by omega⟩ hi
  dsimp only at pstep
  rw [← pstep]
  by_cases hole : j = holeOf v r
  · have kz : stepKind v r j = 0 := by simp [stepKind, hole]
    simp only [after, if_pos hole, kz, Nat.add_zero]
    exact ⟨e.src, e.dst⟩
  · simp only [after, if_neg hole]
    let t := postHash (first r) s (target r g j) y
    have tr (q : Reg) : t.getReg q = s.getReg q := hash_regs ..
    have kc := stepKind_cases v r ⟨j, by omega⟩
    dsimp only at kc
    rcases kc with k0 | k1 | k2
    · rw [k0]; simp only [postMove, ite_true, Nat.add_zero, t]
      exact ⟨(tr .x10).trans e.src, (tr .x12).trans e.dst⟩
    · rw [k1]
      have m := moved_one (first r) t
      constructor
      · rw [m.1, tr, tr, e.src, e.stride]
        by_cases zero : r.val = 0
        · simp only [first, decide_eq_true zero, ite_true, source, zero, wordAddress]
          change BitVec.ofNat 64 _ + BitVec.ofNat 64 2048 = _
          rw [← BitVec.ofNat_add]; apply congrArg; omega
        · simp only [first, decide_eq_false zero, ite_false, source, if_neg zero, wordAddress]
          change BitVec.ofNat 64 _ + BitVec.ofNat 64 64 = _
          rw [← BitVec.ofNat_add]; apply congrArg; unfold treeWord node; omega
      · rw [m.2, tr, e.dst, wordAddress]
        change BitVec.ofNat 64 _ + BitVec.ofNat 64 32 = BitVec.ofNat 64 _
        rw [← BitVec.ofNat_add]; apply congrArg; unfold target treeWord node; omega
    · rw [k2]
      have m := moved_two (first r) t
      constructor
      · rw [m.1, tr, tr, e.src, e.stride2]
        by_cases zero : r.val = 0
        · simp only [first, decide_eq_true zero, ite_true, source, zero, wordAddress]
          change BitVec.ofNat 64 _ + BitVec.ofNat 64 4096 = _
          rw [← BitVec.ofNat_add]; apply congrArg; omega
        · simp only [first, decide_eq_false zero, ite_false, source, if_neg zero, wordAddress]
          change BitVec.ofNat 64 _ + BitVec.ofNat 64 128 = _
          rw [← BitVec.ofNat_add]; apply congrArg; unfold treeWord node; omega
      · rw [m.2, tr, e.dst, wordAddress]
        change BitVec.ofNat 64 _ + BitVec.ofNat 64 64 = BitVec.ofNat 64 _
        rw [← BitVec.ofNat_add]; apply congrArg; unfold target treeWord node; omega

theorem next (v : Fin 32) (r : Fin 5) (g j : Nat) (s : MachineState) (y : BitVec 256)
    (hi : j+1< width r) (e : Entry v r g j s) : Entry v r g (j+1) (after v r g j s y) := by
  have ptrs := after_ptrs v r g j s y (by omega) e
  exact ⟨(step_pc _ _ _ _ _ _ (by omega) e).trans (by simp only [here,ite_eq_left hi]),
    ptrs.1, ptrs.2,
    (regs _ _ _ _ _ _ _ (by decide) (by decide)).trans e.mode,
    (regs _ _ _ _ _ _ _ (by decide) (by decide)).trans e.widthReg,
    (regs _ _ _ _ _ _ _ (by decide) (by decide)).trans e.kind,
    (regs _ _ _ _ _ _ _ (by decide) (by decide)).trans e.stride,
    (regs _ _ _ _ _ _ _ (by decide) (by decide)).trans e.stride2⟩

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayRoll
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Grouped (wordPC)
open ReplayRow Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def roll (v : Fin 32) (r : Fin 5) (g : Nat) : Nat → Nat → MachineState → Trace
  | 0,_,s => pure s
  | k+1,j,s => cell v r g j s >>= roll v r g k (j+1)

noncomputable def evaluated (o : Oracle) (v : Fin 32) (r : Fin 5) (g : Nat) : Nat → Nat → MachineState → MachineState
  | 0,_,s => s
  | k+1,j,s => evaluated o v r g k (j+1) (after v r g j s (o.compression (query r g j s)))

def steps (v : Fin 32) (r : Fin 5) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,j => cost v r j + steps v r k (j+1)

def calls (v : Fin 32) (r : Fin 5) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,j => live v r j + calls v r k (j+1)

theorem roll_counted (o : Oracle) (v : Fin 32) (r : Fin 5) (g k j : Nat) (s : MachineState) :
    o.run (roll v r g k j s)=pure (evaluated o v r g k j s,calls v r k j) := by
  induction k generalizing s j with
  | zero => exact oracle_run_pure ..
  | succ k ih =>
    rw [roll,oracle_run_bind,counted,pure_bind];dsimp only
    rw [ih,pure_bind];simp only [evaluated,calls,Nat.add_comm (live v r j)]

structure Cursor (v : Fin 32) (r : Fin 5) (g j : Nat) (s : MachineState) : Prop where
  pc : s.pc=wordPC (here v r j)
  live : j< width r → Entry v r g j s
  last : j=width r → s.getReg .x12=wordAddress (target r g (endCell v r))

theorem Cursor.start {v r g s} (e : Entry v r g 0 s) : Cursor v r g 0 s := by
  have pos : ∀ i : Fin 5, 0< width i := by decide +kernel
  exact ⟨by simpa only [here,ite_eq_left (pos r)] using e.pc,fun _ => e,fun h => absurd h (Nat.ne_of_lt (pos r))⟩

theorem cursor_after {v r g j s} (cur : Cursor v r g j s) (hj : j< width r) (y : BitVec 256) :
    Cursor v r g (j+1) (after v r g j s y) :=
  ⟨step_pc v r g j s y hj (cur.live hj),fun more => next v r g j s y more (cur.live hj),fun eq => by
    have ptrs := after_ptrs v r g j s y hj (cur.live hj)
    rw [eq, ptrCell_end] at ptrs
    exact ptrs.2⟩

theorem roll_run (v : Fin 32) (r : Fin 5) (g k j : Nat) (s : MachineState) (small : g<65536)
    (room : j+k≤ width r) (cur : Cursor v r g j s) : Runs image s (roll v r g k j s) (steps v r k j) (calls v r k j) := by
  induction k generalizing s j with
  | zero => simp [roll,steps,calls,Runs,Execution.charge]
  | succ k ih =>
    change Runs _ _ (cell v r g j s >>= roll v r g k (j+1)) (cost v r j+steps v r k (j+1)) (live v r j+calls v r k (j+1))
    apply compose (run v r g j s small (by omega) (cur.live (by omega)))
    intro t h;obtain ⟨y,rfl⟩:=witness v r g j s t h
    exact ih (j+1) _ (by omega) (cursor_after cur (by omega) y)

theorem roll_post (v : Fin 32) (r : Fin 5) (g k j : Nat) (s t : MachineState)
    (room : j+k≤ width r) (cur : Cursor v r g j s) (hit : t∈support (roll v r g k j s)) :
    Cursor v r g (j+k) t ∧ ∀ q : Reg, Reg.x10≠q → Reg.x12≠q → t.getReg q=s.getReg q := by
  induction k generalizing s j with
  | zero =>
    simp only [roll,support_pure,Set.mem_singleton_iff] at hit
    subst t;exact ⟨cur,fun _ _ _ => rfl⟩
  | succ k ih =>
    rw [roll,mem_support_bind_iff] at hit
    obtain ⟨u,one,more⟩:=hit
    obtain ⟨y,rfl⟩:=witness v r g j s u one
    obtain ⟨done,same⟩:=ih (j+1) _ (by omega) (cursor_after cur (by omega) y) more
    refine ⟨by rwa [show j+(k+1)=j+1+k by omega],fun q a b => (same q a b).trans (regs _ _ _ _ _ _ _ a b)⟩

end CommitGolfCandidate.W64.ReplayStep

-- W64ReplayMemory
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open ReplayRow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

abbrev Heap := Nat → BitVec 256
structure MemoryAt (origin s : MachineState) (heap : Heap) : Prop where
  nodes : ∀ n, n<4194304 → nodeDigest s n=heap n
  outside : ∀ a len, a+len≤2^64 → (a+len≤8*treeWord 0 ∨ 8*treeWord 4194304≤ a) →
    readBuffer s a len=readBuffer origin a len

theorem MemoryAt.congr {origin s t heap} (h : MemoryAt origin s heap) (same : t.mem=s.mem) : MemoryAt origin t heap :=
  ⟨fun n bound => (read_buffer_memory_congr t s same _ _).trans (h.nodes n bound),
   fun a len cap sep => (read_buffer_memory_congr t s same a len).trans (h.outside a len cap sep)⟩

def saved (r : Fin 5) (y : BitVec 256) := if first r then y else projectReply y
theorem node_bounds (r : Fin 5) (g j : Nat) (small : g<65536) (hi : j< width r) :
    131072≤ node r g j ∧ node r g j<4194304 := by
  fin_cases r <;> simp [node,width] at * <;> omega

theorem store (origin s : MachineState) (heap : Heap) (v : Fin 32) (r : Fin 5) (g j : Nat) (y : BitVec 256)
    (small : g<65536) (hi : j< width r) (e : Entry v r g j s) (lv : j≠holeOf v r) (values : MemoryAt origin s heap) :
    MemoryAt origin (after v r g j s y) (fun i => if i=node r g j then saved r y else heap i) := by
  let n:=node r g j
  have bound := node_bounds r g j small hi
  have update := mem v r g j s y small hi e lv
  have cap : 8*treeWord n+32≤2^64 := by dsimp [n,treeWord];omega
  constructor
  · intro i h
    unfold nodeDigest;rw [read_buffer_memory_congr _ _ update]
    by_cases eq : i=node r g j
    · subst i;rw [if_pos rfl]
      have stored := write_bits_digest (bits:=256) s (8*treeWord n) 0 (saved r y) (by decide) (by decide)
      simpa only [n,target,wordAddress,saved,Nat.add_zero,Nat.mul_zero,BitVec.extractLsb'_eq_self] using stored
    · rw [if_neg eq];apply Eq.trans _ (values.nodes i h)
      apply write_bits_read_outside
      · exact cap
      · unfold treeWord;omega
      · unfold target treeWord;omega
  · intro a len room sep
    rw [read_buffer_memory_congr _ _ update]
    apply Eq.trans _ (values.outside a len room sep)
    apply write_bits_read_outside
    · exact cap
    · exact room
    · unfold target treeWord at *;omega

def pairOffset (g j : Nat) := 8*(603980309+8192*g+256*j)
def PairsAt (origin : MachineState) {w : Nat} (td : BitVec w) : Prop :=
  ∀ g j, g<65536 → j<32 → readBuffer origin (pairOffset g j) 64=serializedPair td (32*g+j)

theorem query_eq {w : Nat} (td : BitVec w) (origin s : MachineState) (heap : Heap) (r : Fin 5) (g j : Nat)
    (small : g<65536) (hi : j< width r) (h : MemoryAt origin s heap) (pairs : PairsAt origin td) :
    query r g j s = if r.val=0 then serializedPair td (node r g j-2097152)
      else heap (2*node r g j+1) ++ heap (2*node r g j) := by
  by_cases bottom : r.val=0
  · have w32 : width r=32 := by simp [width,bottom]
    have eq : node r g j-2097152=32*g+j := by unfold node;rw [w32];omega
    rw [if_pos bottom,query,source,if_pos bottom,eq]
    exact (h.outside _ 64 (by omega) (Or.inr (by unfold treeWord;omega))).trans (pairs g j small (by omega))
  · rw [if_neg bottom]
    have lo : node r g j<2097152 := by fin_cases r <;> simp [width,node] at * <;> omega
    change readBuffer s (8*source r g j) 64=_
    rw [source,if_neg bottom]
    exact (child_pair s _).trans (congrArg₂ BitVec.append (h.nodes _ (by omega)) (h.nodes _ (by omega)))

end CommitGolfCandidate.W64.ReplayStep
