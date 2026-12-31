import CommitGolfCandidate.W64GroupRow
import CommitGolfCandidate.GroupedEval

import CommitGolfCandidate.W64GroupBytesLo
import CommitGolfCandidate.W64GroupBytesMid
import CommitGolfCandidate.W64GroupBytesHi

namespace CommitGolfCandidate.W64.Pointers
open CommitGolf RiscvZkvm.Rv64 TwoPermutationPrototype.RV64 W64.Slots
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

theorem decoded (copy : Fin 6) (l : Fin 64) (j : Nat) (hj : j<GroupCode.width l.val) :
    Manifest.decodeBase (GroupCode.delivered copy l.val j) =
      some ((instructions l.val none (schedule l.val))[j]?.getD .EBREAK) := by
  have yes : testedLane l.val=true := by
    have bound:=l.isLt
    generalize l.val=n at *
    interval_cases n
    · exact lane0
    · exact lane1
    · exact lane2
    · exact lane3
    · exact lane4
    · exact lane5
    · exact lane6
    · exact lane7
    · exact lane8
    · exact lane9
    · exact lane10
    · exact lane11
    · exact lane12
    · exact lane13
    · exact lane14
    · exact lane15
    · exact lane16
    · exact lane17
    · exact lane18
    · exact lane19
    · exact lane20
    · exact lane21
    · exact lane22
    · exact lane23
    · exact lane24
    · exact lane25
    · exact lane26
    · exact lane27
    · exact lane28
    · exact lane29
    · exact lane30
    · exact lane31
    · exact lane32
    · exact lane33
    · exact lane34
    · exact lane35
    · exact lane36
    · exact lane37
    · exact lane38
    · exact lane39
    · exact lane40
    · exact lane41
    · exact lane42
    · exact lane43
    · exact lane44
    · exact lane45
    · exact lane46
    · exact lane47
    · exact lane48
    · exact lane49
    · exact lane50
    · exact lane51
    · exact lane52
    · exact lane53
    · exact lane54
    · exact lane55
    · exact lane56
    · exact lane57
    · exact lane58
    · exact lane59
    · exact lane60
    · exact lane61
    · exact lane62
    · exact lane63
  simp only [testedLane,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at yes
  obtain ⟨⟨⟨⟨⟨dec,one⟩,two⟩,three⟩,four⟩,five⟩ := yes.2 j (List.mem_range.mpr hj)
  fin_cases copy
  · exact dec
  · exact (congrArg Manifest.decodeBase one).trans dec
  · exact (congrArg Manifest.decodeBase two).trans dec
  · exact (congrArg Manifest.decodeBase three).trans dec
  · exact (congrArg Manifest.decodeBase four).trans dec
  · exact (congrArg Manifest.decodeBase five).trans dec

end CommitGolfCandidate.W64.Pointers

namespace CommitGolfCandidate.W64.Group
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Grouped TwoPermutationPrototype.Sampling
open Slots Pointers Seg Node
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
attribute [local irreducible] execute writeBits readBuffer ArtifactEncoding.decode

def body (l : Nat) (prev : Option Op) : List Op → List Instr
  | [] => []
  | op::more => emitted l prev op ++ body l (some op) more

theorem instructions_split (l : Nat) (prev : Option Op) (ops : List Op) :
    instructions l prev ops = body l prev ops ++ trailer l := by
  induction ops generalizing prev with
  | nil => rfl
  | cons op more ih => simp only [instructions,body,ih,List.append_assoc]

def walk (g l : Nat) (prev : Option Op) (ops : List Op) (s : MachineState) : Trace :=
  match ops with
  | [] => pure s
  | op::more => row s g l prev op >>= walk g l (some op) more

def applyRow (o : Oracle) (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op) :=
  respond s g l prev op (o.compression (ask s g op))

def fixed (o : Oracle) (g l : Nat) (prev : Option Op) (ops : List Op) (s : MachineState) : MachineState :=
  match ops with
  | [] => s
  | op::more => fixed o g l (some op) more (applyRow o s g l prev op)

theorem fixed_row (o : Oracle) (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op) :
    o.run (row s g l prev op)=pure (applyRow o s g l prev op,1) := by
  simp only [row,applyRow,oracle_run_public_bind,oracle_run_pure,pure_bind];rfl

theorem fixed_walk (o : Oracle) (g l : Nat) (prev : Option Op) (ops : List Op) (s : MachineState) :
    o.run (walk g l prev ops s)=pure (fixed o g l prev ops s,ops.length) := by
  induction ops generalizing s prev with
  | nil => exact oracle_run_pure ..
  | cons op more ih =>
    rw [walk,oracle_run_bind,fixed_row,pure_bind]
    simp only [ih,pure_bind,fixed,List.length_cons,Nat.add_comm 1]

private theorem witness {s g l prev op t} (hit : t ∈ support (row s g l prev op)) :
    ∃ y : BitVec 256, t=respond s g l prev op y := by
  simp only [row,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hit
  obtain ⟨y,_,h⟩ := hit
  exact ⟨y,h⟩

def Apart (g l a n : Nat) : Prop := ∀ d, Space l d →
  a+n≤8*treeWord (g+d) ∨ 8*treeWord (g+d)+32≤a

theorem above {g l a n : Nat} (bound : g<131072) (high : 4700000000≤a) : Apart g l a n := by
  intro d hd;unfold Space stripe bridge at hd;right;unfold treeWord;omega

set_option maxHeartbeats 2400000 in
/-- Any later group stays off all eleven retained cells. Different parities
    have separate stripes; same-parity groups are at least two cells apart. -/
theorem untouched {g l u v i : Nat} (lo : 65536≤g) (hi : u<131072) (later : g<u)
    (par : l%2=g%2) (par' : v%2=u%2) (idx : i<11) :
    Apart u v (8*treeWord (g+indexSlot l i)) 32 := by
  intro d hd
  unfold Space stripe bridge at hd
  unfold indexSlot stripe bridge treeWord
  have far : l%2=v%2 → g+2≤u := by omega
  rcases (show l%2=0 ∨ l%2=1 by omega) with a|a <;>
    rcases (show v%2=0 ∨ v%2=1 by omega) with b|b <;>
    interval_cases i <;> simp only [a,b] at hd ⊢ <;> split_ifs <;> omega

structure Effect (g l : Nat) (s t : MachineState) (steps : Nat) : Prop where
  pc : t.pc=s.pc+BitVec.ofNat 64 (4*steps)
  regs : ∀ r : Reg, Reg.x10≠r → Reg.x12≠r → t.getReg r=s.getReg r
  outside : ∀ a n, a+n≤2^64 → Apart g l a n →
    readBuffer t a n=readBuffer s a n

theorem Effect.refl (g l : Nat) (s : MachineState) : Effect g l s s 0 := ⟨by simp,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem Effect.trans {g l s t u n m} (h : Effect g l s t n) (k : Effect g l t u m) : Effect g l s u (n+m) := by
  refine ⟨?_,fun r a b => (k.regs r a b).trans (h.regs r a b), fun a len hi sep =>
    (k.outside a len hi sep).trans (h.outside a len hi sep)⟩
  rw [k.pc,h.pc,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem row_effect (s : MachineState) (g l : Nat) (prev : Option Op) (op : Op) (y : BitVec 256)
    (bound : g<131072) (shape : inRange op) (r : Entry s g l prev) (ok : valid l prev op=true) :
    Space l (dst op) → Effect g l s (respond s g l prev op y) (emitted l prev op).length := by
  intro inBank
  refine ⟨response_pc ..,response_keep s g l prev op y,?_⟩
  intro a n fit apart
  have mem := response_mem s g l prev op y bound shape r ok
  rw [read_buffer_memory_congr _ _ mem]
  apply write_bits_read_outside
  · have := dst_lt op shape;unfold treeWord;omega
  · exact fit
  · exact apart _ inBank

theorem walk_effect (g l : Nat) (prev : Option Op) (ops : List Op) (s t : MachineState)
    (bound : g<131072) (shape : ∀ op∈ops,inRange op) (r : Entry s g l prev)
    (zones : ∀ op∈ops, Space l (dst op))
    (ok : block l prev ops=true) (hit : t∈support (walk g l prev ops s)) : Effect g l s t (body l prev ops).length := by
  induction ops generalizing prev s with
  | nil =>
    simp only [walk,support_pure,Set.mem_singleton_iff] at hit
    subst t;exact Effect.refl ..
  | cons op more ih =>
    rw [walk,mem_support_bind_iff] at hit
    obtain ⟨u,hu,rest⟩ := hit
    obtain ⟨y,rfl⟩ := witness hu
    simp only [block,Bool.and_eq_true] at ok
    obtain ⟨one,tail⟩ := ok
    rw [body,List.length_append]
    exact (row_effect s g l prev op y bound (shape op (by simp)) r one (zones _ (by simp))).trans
      (ih (some op) _ (fun a h => shape a (by simp [h])) (response_entry _ _ _ _ _ _ r one) (fun a h => zones a (by simp [h])) tail rest)

/-- The last op of a walk, or `prev` if it is empty. -/
def lastOr (prev : Option Op) : List Op → Option Op
  | [] => prev
  | op::more => lastOr (some op) more

theorem walk_entry (g l : Nat) (prev : Option Op) (ops : List Op) (s t : MachineState)
    (r : Entry s g l prev) (ok : block l prev ops=true) (hit : t∈support (walk g l prev ops s)) :
    Entry t g l (lastOr prev ops) := by
  induction ops generalizing prev s with
  | nil =>
    simp only [walk,support_pure,Set.mem_singleton_iff] at hit
    subst t;exact r
  | cons op more ih =>
    rw [walk,mem_support_bind_iff] at hit
    obtain ⟨u,hu,rest⟩ := hit
    obtain ⟨y,rfl⟩ := witness hu
    simp only [block,Bool.and_eq_true] at ok
    exact ih (some op) _ (response_entry _ _ _ _ _ _ r ok.1) ok.2 rest

theorem walk_run (im : Image) (g l : Nat) (prev : Option Op) (ops : List Op) (s : MachineState)
    (bound : g<131072) (shape : ∀ op∈ops,inRange op) (r : Entry s g l prev)
    (ok : block l prev ops=true) (listed : Listed im s.pc (body l prev ops)) :
    Runs im s (walk g l prev ops s) (body l prev ops).length ops.length := by
  induction ops generalizing s prev with
  | nil => simp [body,walk,Runs,Execution.charge]
  | cons op more ih =>
    simp only [block,Bool.and_eq_true] at ok
    obtain ⟨one,tail⟩ := ok
    have c := listed_append (show Listed im s.pc (emitted l prev op ++ body l (some op) more) from listed)
    rw [walk,body,List.length_append,List.length_cons, Nat.add_comm more.length 1]
    apply compose (row_run im s g l prev op bound (shape op (by simp)) r one c.1)
    intro t reach;obtain ⟨y,rfl⟩ := witness reach
    apply ih _ _ (fun a h => shape a (by simp [h])) (response_entry _ _ _ _ _ _ r one) tail
    rw [response_pc]
    exact c.2

theorem listed_schedule (copy : Fin 6) (lane : Fin 64) :
    Listed (Artifact.submission.image .commit) (wordPC (GroupCode.startWord copy lane.val))
      (instructions lane.val none (schedule lane.val)) := by
  have length : ∀ l : Fin 64, (instructions l.val none (schedule l.val)).length=GroupCode.width l.val := by decide +kernel
  intro j bound s pc
  have hj : j<GroupCode.width lane.val := length lane ▸ bound
  let ix := GroupCode.startWord copy lane.val+j
  have inside : ix<262068 := by
    have copyLt := copy.isLt
    have := lane.isLt
    have bump_bound : GroupCode.bump lane.val ≤ 1 := by
      unfold GroupCode.bump
      split <;> omega
    unfold GroupCode.width at hj
    dsimp [ix,GroupCode.startWord];omega
  have addr : s.pc=wordPC ix := by
    rw [pc,wordPC,wordPC,←BitVec.ofNat_add];apply congrArg;dsimp [ix];omega
  rw [W64.fetched (Artifact.submission.image .commit) Artifact.commitCode rfl s ix inside (by omega) addr]
  have dec := decoded copy lane j hj
  change Manifest.decodeBase (if h : ix<262068 then Artifact.commitCode.get 32 ⟨ix,h⟩ else 0)=_ at dec
  simp only [dite_eq_left inside,List.getElem?_eq_getElem bound,Option.getD_some,Manifest.decodeBase] at dec
  cases e : decodeInstruction (Artifact.commitCode.get 32 ⟨ix,inside⟩) with
  | none => simp [e] at dec
  | some a => cases a <;> simp_all

end CommitGolfCandidate.W64.Group
