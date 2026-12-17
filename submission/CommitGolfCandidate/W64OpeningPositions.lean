import CommitGolfCandidate.W64ReplayTraversal

set_option pp.maxSteps 180

-- W64ReplayPositions
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening (indexAt)
open TwoPermutationPrototype.GroupedOpening.Layout2 (posAt)
open Seg
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
attribute [local irreducible] execute writeBits readBuffer ArtifactEncoding.decode

def positions (p : Positions) : Nat → Nat → MachineState → Trace
  | 0,_,s => pure s
  | k+1,j,s => one (posAt p j) (k+1) s >>= positions p k (j+1)
noncomputable def fixedPositions (o : Oracle) (p : Positions) : Nat → Nat → MachineState → MachineState
  | 0,_,s => s
  | k+1,j,s => fixedPositions o p k (j+1) (fixedOne o (posAt p j) (k+1) s)

def IndexWords (origin : MachineState) (p : Positions) : Prop :=
  ∀ s h, MemoryAt origin s h → ∀ j, j< p.card → s.getMem (indexAt j)=BitVec.ofNat 64 (posAt p j).val

theorem counted_positions (o : Oracle) (p : Positions) (k j : Nat) (s : MachineState) :
    o.run (positions p k j s)=pure (fixedPositions o p k j s,62*k) := by
  induction k generalizing j s with
  | zero => exact oracle_run_pure ..
  | succ k ih =>
    rw [positions,oracle_run_bind,one_counted,pure_bind];dsimp only;rw [ih,pure_bind]
    rw [show 62*(k+1)=62+62*k by omega] <;> rfl

def posSteps : Nat → Nat
  | 0 => 0
  | k+1 => stepCost (k+1)+posSteps k

theorem pos_steps_le (k : Nat) : posSteps k≤225*k := by
  induction k with
  | zero => simp [posSteps]
  | succ k ih => simp only [posSteps,stepCost];split <;> omega

theorem pos_steps_four (k : Nat) : posSteps (k+4)=posSteps k+894 := by
  simp only [posSteps,stepCost]
  split_ifs <;> omega

theorem pos_steps_groups (n : Nat) : posSteps (4*n)=894*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 4*(n+1)=4*n+4 by omega,pos_steps_four,ih];omega

theorem pos_steps_batch : posSteps 128=28608 := pos_steps_groups 32

theorem run_positions (origin s : MachineState) (p : Positions) (k j : Nat) (room : j+k≤ p.card)
    (st : LoopAt j k s) (heap : Heap) (mem : MemoryAt origin s heap) (indices : IndexWords origin p) :
    Runs image s (positions p k j s) (posSteps k) (62*k) := by
  induction k generalizing j s heap with
  | zero => simp [Runs,positions,posSteps,Execution.charge]
  | succ k ih =>
    have card:=GroupedOpening.Layout2.card_bound p
    have ix:=indices s heap mem j (by omega)
    rw [show 62*(k+1)=62+62*k by omega,positions,posSteps]
    apply compose (one_run _ s j k (by omega) st ix)
    intro t h
    obtain ⟨next,_⟩:=one_post _ s t j k st ix h
    obtain ⟨h',m'⟩:=one_frame origin s t _ j k st ix heap mem h
    exact ih t (j+1) (by omega) next h' m'

theorem post_positions (origin s t : MachineState) (p : Positions) (k j : Nat) (room : j+k≤ p.card)
    (st : LoopAt j k s) (heap : Heap) (mem : MemoryAt origin s heap) (indices : IndexWords origin p)
    (hit : t∈support (positions p k j s)) :
    LoopAt (j+k) 0 t ∧ (∀ q, q∉positionWrites → t.getReg q=s.getReg q) ∧ ∃ h, MemoryAt origin t h := by
  induction k generalizing s j heap with
  | zero =>
    simp only [positions,support_pure,Set.mem_singleton_iff] at hit;subst t;exact ⟨st,fun _ _ => rfl,_,mem⟩
  | succ k ih =>
    rw [positions,mem_support_bind_iff] at hit;obtain ⟨u,one_,more⟩:=hit
    have v:=indices _ _ mem j (by omega)
    obtain ⟨c,keep⟩:=one_post _ _ _ j k st v one_
    obtain ⟨h',m'⟩:=one_frame origin s u _ j k st v heap mem one_
    obtain ⟨q,held,m⟩:=ih u (j+1) (by omega) c h' m' more
    exact ⟨(show j+(k+1)=j+1+k by omega) ▸ q,fun i h => (held i h).trans (keep i h),m⟩

def entries (p : Positions) : Nat → Nat → List Index
  | 0,_ => []
  | k+1,j => posAt p j :: entries p k (j+1)
theorem entry_length (p : Positions) (k j : Nat) : (entries p k j).length=k := by
  induction k generalizing j with | zero => rfl | succ k ih => simp [entries,ih]

theorem entry_value (p : Positions) (k j i : Nat) (bound : i< k) :
    (entries p k j)[i]'(by rw [entry_length];omega)=posAt p (j+i) := by
  induction k generalizing j i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (entries p k (j+1))[i]'(by rw [entry_length];omega)=_
      exact (ih (j+1) i (by omega)).trans (congrArg (posAt p) (by omega))

theorem all_entries (p : Positions) : entries p p.card 0=p.sort (· ≤ ·) := by
  apply List.ext_getElem
  · simp [entry_length]
  · intro j h _
    have small : j< p.card := by rwa [entry_length] at h
    rw [entry_value _ _ _ _ small,Nat.zero_add]
    simp only [posAt,dif_pos small,Opening.sortedIndex]

theorem fixed_positions_memory {w : Nat} (o : Oracle) (td : BitVec w) (origin s : MachineState)
    (p : Positions) (k j : Nat) (room : j+k≤ p.card) (st : LoopAt j k s)
    (heap : Heap) (m : MemoryAt origin s heap) (pairs : PairsAt origin td) (indices : IndexWords origin p) :
    MemoryAt origin (fixedPositions o p k j s) ((entries p k j).foldl
      (fun h i => Replay.group (fun n => o.compression (serializedPair td (n-2097152))) (Replay.parent o)
         (Replay.groupOf i) h) heap) := by
  induction k generalizing s j heap with
  | zero => exact m
  | succ k ih =>
    let i:=posAt p j
    let u:=fixedOne o i (k+1) s
    have v:=indices _ _ m j (by omega)
    have hit : u∈support (one i (k+1) s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (u,(62:Nat))
      change (_,_)∈support (o.run (one i (k+1) s));rw [one_counted];simp [u]
    exact ih u (j+1) (by omega) (one_post i s u j k st v hit).1 _ (fixed_one o td _ _ i j k st v heap m pairs)

end CommitGolfCandidate.W64.ReplayStep
