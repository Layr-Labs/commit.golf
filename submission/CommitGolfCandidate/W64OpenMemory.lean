import CommitGolfCandidate.W64ReplayMachine
import CommitGolfCandidate.W64OpenSnapshot
import CommitGolfCandidate.W64WriterContext
import CommitGolfCandidate.TwoPermutationPackedCapBytes

set_option pp.maxSteps 180

-- W64ReplayInitial
namespace CommitGolfCandidate.W64.Initial
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open TwoPermutationPrototype.GroupedOpening
open ReplayStep
open TwoPermutationPrototype.Grouped (wordPC)
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def orig (td : TD) (p : Positions) := K1Artifact.submission.initialState .opening (td,p)
def entered (td : TD) (p : Positions) := OpeningCode.entryState (orig td p) 35
/-- Where the four-way unrolled rebuild loop starts: after the prologue and the batch-size dispatch. -/
def beginAt (td : TD) (p : Positions) := OpeningCode.dispatched (entered td p) (p.card%128)

theorem nonzero (td : TD) (p : Positions) (pos : 0< p.card) : (orig td p).getReg .x16≠0 := by
  exact nonempty_count p pos

theorem entered_pc (td : TD) (p : Positions) (pos : 0< p.card) : (entered td p).pc=wordPC 12363 :=
  (OpeningCode.entry_regs (orig td p) rfl (nonzero td p pos) rfl rfl).1

theorem entered_low (td : TD) (p : Positions) (pos : 0< p.card) :
    (entered td p).getReg .x29=BitVec.ofNat 64 (p.card%128) := by
  have h := (OpeningCode.entry_regs (orig td p) rfl (nonzero td p pos) rfl rfl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change (entered td p).getReg .x29 = _ at h
  rw [h, show (orig td p).getReg .x16 = BitVec.ofNat 64 p.card from rfl]
  exact OpeningCode.low_bits p.card

theorem begin_mem (td : TD) (p : Positions) (pos : 0< p.card) : (beginAt td p).mem=(entered td p).mem :=
  OpeningCode.dispatched_mem _ _ (Nat.mod_lt _ (by decide)) (entered_pc td p pos) (entered_low td p pos)

theorem begin_reg (td : TD) (p : Positions) (pos : 0< p.card) (q : Reg) (a : q≠.x7) (b : q≠.x17) (c : q≠.x29) :
    (beginAt td p).getReg q=(entered td p).getReg q :=
  OpeningCode.dispatched_reg _ _ (Nat.mod_lt _ (by decide)) (entered_pc td p pos) (entered_low td p pos) q a b c

theorem above (td : TD) (p : Positions) (pos : 0< p.card) (a len : Nat) (lo : 112≤ a) (hi : a+len≤2^64) :
    readBuffer (beginAt td p) a len=readBuffer (orig td p) a len := by
  rw [read_buffer_memory_congr _ _ (begin_mem td p pos)]
  apply Packed.Checker.read_buffer_above _ _ _ _ 14 (by omega) hi
  intro q l h
  refine entry_outside _ (nonzero td p pos) _ ?_
  have value : (wordAddress q).toNat=8*q := Nat.mod_eq_of_lt (by omega)
  have avoid (j : Nat) (bound : j<112) : wordAddress q≠BitVec.ofNat 64 j := by
    intro eq;have same:=congrArg BitVec.toNat eq
    rw [value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at same;omega
  exact avoid 96 (by decide)

theorem cells (td : TD) (p : Positions) (pos : 0< p.card) :
    MemoryAt (beginAt td p) (beginAt td p) (Opening.trapdoorHeap (s:=GroupedOpening.actual) td) := by
  have length : LENGTH=16777216 := rfl
  constructor
  · intro n hi
    unfold nodeDigest
    rw [above td p pos (8*treeWord n) 32 (by unfold treeWord;omega) (by unfold treeWord;omega),
      show 8*treeWord n=trapdoorBase+32*n by unfold treeWord trapdoorBase;omega]
    have h:=input_trapdoor_slice _ actual_layout td p (32*n) 32 (by change 32*n+32≤5100273664;omega)
    simpa only [orig,GroupedOpening.actual,Opening.trapdoorHeap,show 8*(32*n)=256*n by omega] using h
  · intro a len hi sep low;rfl

theorem pairs (td : TD) (p : Positions) (pos : 0< p.card) : PairsAt (beginAt td p) td := by
  constructor
  · intro g j hg hj
    have length : LENGTH=16777216 := rfl
    rw [above td p pos _ 64 (by unfold pairOffset pairWord;omega) (by unfold pairOffset pairWord;omega)]
    let off:=536870912+2048*(32*g+j)+136
    have eq : pairOffset g j=trapdoorBase+off := by dsimp [off,pairOffset,pairWord,trapdoorBase];omega
    rw [eq];exact input_trapdoor_slice _ actual_layout td p off 64 (by change off+64≤5100273664;dsimp [off];omega)
  · constructor
    · intro g j hg hj
      have length : LENGTH=16777216 := rfl
      let n:=bridgeIndex g+j
      have bound : n<9400000 := by unfold n bridgeIndex Slots.bridge;omega
      rw [above td p pos _ 32 (by unfold bridgeWord treeWord;omega) (by unfold bridgeWord treeWord;omega),
        show 8*bridgeWord g j=trapdoorBase+32*n by unfold n bridgeWord treeWord trapdoorBase;omega]
      have h:=input_trapdoor_slice _ actual_layout td p (32*n) 32 (by change 32*n+32≤5100273664;omega)
      rw [show 8*(32*n)=256*n by omega] at h
      exact h
    intro g j k hg hj hk
    have length : LENGTH=16777216 := rfl
    let n:=cacheIndex g j+k
    have bound : n<9400000 := by unfold n cacheIndex Slots.stripe;omega
    rw [show 8*cacheWord g j+32*k=8*treeWord n by unfold n cacheWord treeWord;omega,
      above td p pos _ 32 (by unfold treeWord;omega) (by unfold treeWord;omega),
      show 8*treeWord n=trapdoorBase+32*n by unfold treeWord trapdoorBase;omega]
    have h:=input_trapdoor_slice _ actual_layout td p (32*n) 32 (by change 32*n+32≤5100273664;omega)
    rw [show 8*(32*n)=256*n by omega] at h
    exact h

theorem index (td : TD) (p : Positions) (pos : 0< p.card) (s : MachineState) (heap : Heap)
    (m : MemoryAt (beginAt td p) s heap) (j : Nat) (hj : j< p.card) :
    s.getMem (indexAt j)=BitVec.ofNat 64 (Layout2.posAt p j).val := by
  let a:=9395245088+8*j
  have bound : p.card≤16777216:=Layout2.card_bound p
  have alg : a%8=0 := by dsimp [a];omega
  have data_:=m.outside a 8 (by dsimp [a];omega) (Or.inr (by dsimp [a,treeWord];omega)) (Or.inr (by dsimp [a];omega))
  have orig_ := Layout2.index_word K1Artifact.submission actual_layout td p (orig td p)
    (fun _ _ _ _ => rfl) j hj
  change s.getMem (BitVec.ofNat 64 a)=_
  rw [←word_at s a alg,data_,above td p pos a 8 (by dsimp [a];omega) (by dsimp [a];omega),
    word_at _ a alg]
  exact orig_

end CommitGolfCandidate.W64.Initial
