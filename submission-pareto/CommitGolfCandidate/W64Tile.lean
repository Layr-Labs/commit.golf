import CommitGolfCandidate.W64Leaf
import CommitGolfCandidate.GroupedSeed

namespace CommitGolfCandidate.W64.Tile
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype.Grouped
open TwoPermutationPrototype.RV64
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 700000

abbrev first (b : Nat) := 16384*b
abbrev lastSlot (b : Nat) := first b+16383

def leaves (b : Nat) (s : MachineState) : OracleComp World MachineState := do
  let t ← scan 16383 (first b) s
  runOps (plan (lastSlot b)) t

private theorem inter (b : Nat) : (first b)%16384=0 ∧ (lastSlot b)%16384=16383 ∧
    (first b)%4096=0 ∧ (lastSlot b)%4096=4095 := by dsimp [lastSlot,first];omega

theorem cost (b : Nat) (hb : b<1024) :
    S (lastSlot b)-S (first b)+(plan (lastSlot b)).length=181000 ∧
    Q (lastSlot b)-Q (first b)+opCalls (plan (lastSlot b))=38356 ∧
    C (lastSlot b)-C (first b)+((plan (lastSlot b)).length+7*opCalls (plan (lastSlot b)))=449492 := by
  obtain ⟨a,bmod,c,d⟩ := inter b
  have len : (plan (lastSlot b)).length=(packet 4095).length := by
    have e := congrArg List.length (plan_words (lastSlot b))
    simpa [d] using e
  have ll := calls_plan (lastSlot b)
  have lmono := monotone_counts (first b) 16383 (by dsimp [first,N];omega)
  have ne : first b≠N := by dsimp [first,N];omega
  have ne' : lastSlot b≠N := by dsimp [lastSlot,first,N];omega
  have r0 : rank (first b)=0 := by unfold rank;rw [c]
  have r3 : rank (lastSlot b)=3 := by unfold rank;rw [d]
  have low : (lastSlot b)%4=3 := by unfold lastSlot first;omega
  rw [r3,low] at ll
  norm_num at ll
  have endw := packet_next 4095 (by decide)
  have zero : firstWord 0=38 := by decide
  have top : firstWord (4095+1)=45288 := by decide
  rw [top] at endw
  have sc : S (lastSlot b)-S (first b)+(plan (lastSlot b)).length=181000 := by
    simp only [S,a,bmod,c,d,ne,ne',ite_false,zero,len]
    have eq1 : lastSlot b/16384=first b/16384 := by unfold lastSlot first;omega
    rw [eq1]
    omega
  have qc : Q (lastSlot b)-Q (first b)+opCalls (plan (lastSlot b))=38356 := by
    simp only [Q,heads,r0,r3,c,d]
    norm_num
    dsimp [lastSlot,first] at *
    omega
  refine ⟨sc,qc,?_⟩
  unfold C
  change S (first b) ≤ S (lastSlot b) ∧ Q (first b) ≤ Q (lastSlot b) ∧ _ at lmono
  omega

theorem execute_leaves (b : Nat) (hb : b<1024) (s : MachineState) (r : Live s (first b)) (fuel : Nat) :
    let im := Artifact.submission.image .commit
    execute im (181000+fuel) s true = (do
      let u ← leaves b s
      let z ← execute im fuel u true
      return z.charge 449492 38356) := by
  intro im
  have c := cost b hb
  have bd : first b+16383 ≤ N := by dsimp [first,N];omega
  have inside : first b%16384+16383<16384 := by rw [(inter b).1];decide
  have hi : lastSlot b<N := by dsimp [lastSlot,first,N];omega
  rw [show 181000+fuel=S (lastSlot b)-S (first b)+((plan (lastSlot b)).length+fuel) by omega,
      Leaf.inside_scan 16383 (first b) s bd inside r]
  simp only [leaves,bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro u reached
  rw [Leaf.packet_body u (lastSlot b) fuel hi (scan_post _ _ _ _ bd r reached)]
  simp only [bind_assoc,pure_bind]
  apply bind_congr;intro t;apply bind_congr;intro z;apply congrArg pure
  cases z;simp only [Execution.charge,Execution.mk.injEq,true_and]
  dsimp only [lastSlot] at *
  constructor <;> omega

theorem entry_pc (b : Nat) (hb : b<1024) (s : MachineState) (r : Live s (first b))
    (u : MachineState) (reach : u∈support (leaves b s)) : u.pc=wordPC 181038 := by
  have bd : first b+16383 ≤ N := by dsimp [first,N];omega
  have hi : lastSlot b<N := by dsimp [lastSlot,first,N];omega
  rw [leaves,mem_support_bind_iff] at reach
  obtain ⟨t,ht,hu⟩ := reach
  have live := scan_post 16383 (first b) s t bd r ht
  have tp : t.pc=wordPC (firstWord4 (lastSlot b%16384)) := by simpa [startPC,Nat.ne_of_lt hi] using live.pc
  have len := congrArg List.length (plan_words (lastSlot b))
  simp only [List.length_map,(inter b).2.2.2] at len
  have eq := packet_next 4095 (by decide)
  have endw : firstWord (4095+1)=45288 := by decide
  rw [endw] at eq
  rw [ops_pc _ t u hu,tp,(inter b).2.1,wordPC,wordPC,←BitVec.ofNat_add]
  apply congrArg
  change 4096+4*(45250*3+firstWord 4095)+4*(plan (lastSlot b)).length = _
  omega

end CommitGolfCandidate.W64.Tile
