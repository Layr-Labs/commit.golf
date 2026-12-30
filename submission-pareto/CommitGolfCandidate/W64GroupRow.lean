import CommitGolfCandidate.W64OpHash
import CommitGolfCandidate.W64GroupRoot

namespace CommitGolfCandidate.W64.Node
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Slots Pointers Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
attribute [local irreducible] execute readBuffer writeBits

def replyStart (g : Nat) := unitBase (32*(g-65536))

def sourceWord (g : Nat) : Op → Nat
  | .pair n _ => replyStart g+256*(n-32)
  | .parent _ r _ => treeWord (g+r)

def inRange : Op → Prop
  | .pair n d => 32≤n ∧ n<64 ∧ d<9200000
  | .parent n r d => 0<n ∧ n<32 ∧ r+1<9200000 ∧ d<9200000
instance (op : Op) : Decidable (inRange op) := by cases op <;> unfold inRange <;> infer_instance

theorem bounds (l : Nat) : ∀ op∈schedule l, inRange op := by
  unfold schedule stripe bridge;rcases (show l%2=0 ∨ l%2=1 by omega) with h|h <;> rw [h] <;> decide +kernel

theorem spread (l : Nat) : ∀ op∈schedule l, Space l (dst op) := by
  unfold schedule
  have test : ∀ v : Fin 2, ∀ op∈schedule v.val, Space v.val (dst op) := by decide +kernel
  have e := test ⟨l%2,by omega⟩
  simp only [schedule,Space,stripe,bridge,Fin.val_mk,Nat.mod_mod] at e ⊢
  exact e

structure Entry (s : MachineState) (g lane : Nat) (prev : Option Op) : Prop where
  pointers : Realizes s (wordAddress (treeWord g)) (wordAddress (replyStart g)) (table lane prev)
  sel : s.getReg .x5=0
  width : s.getReg .x11=64
  kind : s.getReg .x13=0
  mask : s.getReg .x1=16383
  low : (s.getReg .x14).toNat%131072=0x108a8

private theorem inWord (g : Nat) (op : Op) :
    (input op).value (wordAddress (treeWord g)) (wordAddress (replyStart g)) = wordAddress (sourceWord g op) := by
  cases op with
  | pair n d =>
    change BitVec.ofNat 64 (8*replyStart g)+BitVec.ofNat 64 (2048*(n-32))=BitVec.ofNat 64 _
    rw [←BitVec.ofNat_add];apply congrArg;simp only [sourceWord];omega
  | parent n r d =>
    change BitVec.ofNat 64 (8*treeWord g)+BitVec.ofNat 64 (32*r)=BitVec.ofNat 64 _
    rw [←BitVec.ofNat_add];apply congrArg;simp only [sourceWord,treeWord];omega

private theorem outWord (g : Nat) (op : Op) :
    (output op).value (wordAddress (treeWord g)) (wordAddress (replyStart g))=wordAddress (treeWord (g+dst op)) := by
  change BitVec.ofNat 64 (8*treeWord g)+BitVec.ofNat 64 (32*dst op)=BitVec.ofNat 64 _
  rw [←BitVec.ofNat_add];apply congrArg;unfold treeWord;omega

theorem dst_lt (op : Op) (h : inRange op) : dst op<9200000 := by cases op <;> simp_all [inRange,dst]

theorem inputs (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op)
    (bound : g<131072) (shape : inRange op) (r : Entry s g l prev) (ok : valid l prev op=true) :
    Hash.Inputs (assigned s l prev op) (sourceWord g op) (treeWord (g+dst op)) := by
  obtain ⟨src,d⟩ := assigned_addr s l prev op _ _ r.pointers r.low ok
  refine ⟨src.trans (inWord ..),d.trans (outWord ..),?_,?_,?_,?_,?_⟩
  · cases op with
    | pair n d =>
      obtain ⟨_,small,_⟩ := shape
      simp only [sourceWord,replyStart,unitBase,unitFirst,cellFirst,unitStride];omega
    | parent n a d =>
      obtain ⟨_,_,small,_⟩ := shape
      simp only [sourceWord,treeWord];omega
  · have := dst_lt op shape;unfold treeWord;omega
  · exact (assigned_keep _ _ _ _ _ (by decide) (by decide)).trans r.sel
  · exact (assigned_keep _ _ _ _ _ (by decide) (by decide)).trans r.width
  · exact (assigned_keep _ _ _ _ _ (by decide) (by decide)).trans r.kind

def respond (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op) (y : BitVec 256) :=
  finish op (assigned s l prev op) (treeWord (g+dst op)) y

def ask (s : MachineState) (g : Nat) (op : Op) := readBuffer s (8*sourceWord g op) 64

def row (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op) : Trace := do
  let y ← World.query (.inr (.inl (ask s g op)))
  return respond s g l prev op y

theorem row_run (im : Image) (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op)
    (bound : g<131072) (shape : inRange op) (entry : Entry s g l prev) (ok : valid l prev op=true)
    (code : Listed im s.pc (emitted l prev op)) : Runs im s (row s g l prev op) (emitted l prev op).length 1 := by
  rw [emitted_split] at code ⊢
  have c := listed_append code
  let t := assigned s l prev op
  have args := inputs s g l prev op bound shape entry ok
  have tpc := assigned_pc s l prev op
  have c1 := assign_run im s l prev op c.1
  have c2 := hash_run im op t _ _ args (by have := dst_lt op shape;omega) (tpc ▸ c.2)
  have sep : hashTrace op t (sourceWord g op) (treeWord (g+dst op))=row s g l prev op := by
    unfold hashTrace row ask respond
    rw [read_buffer_memory_congr t s (assigned_mem ..)]
  rw [←sep,List.length_append]
  intro fuel
  rw [Nat.add_assoc,c1]
  simp only [pure_bind]
  erw [c2 fuel]
  unfold hashTrace
  simp only [bind_assoc,pure_bind];apply bind_congr;intro y;apply bind_congr;intro z;apply congrArg Pure.pure
  cases z;simp [Execution.charge];omega

theorem response_keep (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op) (y : BitVec 256)
    (r : Reg) (a : Reg.x10≠r) (b : Reg.x12≠r) : (respond s g l prev op y).getReg r=s.getReg r :=
  (finish_keep _ _ _ _ _ (fun _ => a)).trans (assigned_keep _ _ _ _ _ a b)

theorem response_entry (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op) (y : BitVec 256)
    (r : Entry s g l prev) (ok : valid l prev op=true) : Entry (respond s g l prev op y) g l (some op) := by
  obtain ⟨src,dd⟩ := assigned_addr s l prev op _ _ r.pointers r.low ok
  refine ⟨?_,(response_keep _ _ _ _ _ _ _ (by decide) (by decide)).trans r.sel,
    (response_keep _ _ _ _ _ _ _ (by decide) (by decide)).trans r.width,
    (response_keep _ _ _ _ _ _ _ (by decide) (by decide)).trans r.kind,
    (response_keep _ _ _ _ _ _ _ (by decide) (by decide)).trans r.mask,
    by rw [response_keep _ _ _ _ _ _ .x14 (by decide) (by decide)]; exact r.low⟩
  intro reg v hv
  by_cases a : reg=.x10
  · subst reg
    change afterInput op=some v at hv
    by_cases root : node op=1
    · simp [afterInput,root] at hv
    · have e : input op=v := by simpa [afterInput,root] using hv
      subst v
      exact (finish_keep _ _ _ _ _ (fun h => False.elim (root h))).trans src
  by_cases b : reg=.x12
  · subst reg
    change some (output op)=some v at hv
    injection hv with eq
    subst v
    exact (finish_keep _ _ _ _ _ (fun _ => by decide)).trans dd
  have old : table l prev reg=some v := by cases reg <;> first | contradiction | exact hv
  exact (response_keep _ _ _ _ _ _ _ (Ne.symm a) (Ne.symm b)).trans (r.pointers _ _ old)

theorem response_pc (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op) (y : BitVec 256) :
    (respond s g l prev op y).pc = s.pc+BitVec.ofNat 64 (4*(emitted l prev op).length) := by
  rw [respond,finish_pc,assigned_pc,emitted_split,List.length_append,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem response_mem (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op) (y : BitVec 256)
    (bound : g<131072) (shape : inRange op) (r : Entry s g l prev) (ok : valid l prev op=true) :
    (respond s g l prev op y).mem=(parentWritten s (g+dst op) (project op y)).mem := by
  have args := inputs s g l prev op bound shape r ok
  have mask := (assigned_keep s l prev op .x1 (by decide) (by decide)).trans r.mask
  rw [respond,finish_mem op _ _ _ args.target mask (by have := dst_lt op shape;omega)]
  exact write_bits_memory_congr _ _ _ _ (assigned_mem ..)

end CommitGolfCandidate.W64.Node
