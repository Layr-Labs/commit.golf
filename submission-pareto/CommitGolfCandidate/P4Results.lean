import CommitGolfCandidate.P4Physical
import CommitGolfCandidate.TwoPermutationPackedCapBytes
import CommitGolfCandidate.TwoPermutationPackedZeroContent

/-! The serialized P4 commitment and trapdoor (04680e02's `TwoPermutationPackedMeaning.wide_physical_results`, with
the leaf content taken from the grouped invariant and the key recovered from the first two tape slots). -/

namespace TwoPermutationPrototype.Grouped
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate TwoPermutationPrototype.RV64
open TwoPermutationPrototype.Sampling
open CommitGolfCandidate.Permutation.CounterSalt (salts)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local irreducible] checkEvaluation packedParentGroups rootPrefix mixedParents

noncomputable def publicHeap (o : Oracle) (m : Message) (k : Key) : Nat → BitVec 256 :=
  transcriptHeap true o.compression (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (salts o.permutation k))

def tapeOf (s : MachineState) (i : Index) : BitVec 128 := nonceBuffer s i.val

private theorem not_masked (w : Nat) (bound : w < 2^61)
    (avoid : ∀ j < 2^24, w ≠ leafDest j + 3) :
    ¬ ∃ j < 2^24, wordAddress w = zeroAddress j := by
  rintro ⟨j, lt, same⟩
  have n := congrArg BitVec.toNat same
  simp only [zeroAddress, wordAddress, BitVec.toNat_ofNat] at n
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold leafDest; omega)] at n
  exact avoid j lt (by omega)

/-- After the truncation pass (one `sb zero` per leaf) the heap holds the 248-bit projections of the grouped
scan's leaf digests; the salt tape is untouched. -/
theorem leaves_content (o : Oracle) (k : Key) (m : Message) (out : MachineState)
    (good : Good o k m (memoryView out) N) (atLeaves : out.pc = 184608)
    (stride : out.getReg .x19 = 536870912) (stop : out.getReg .x21 = wordAddress (leafDest (2^24)))
    (stop28 : out.getReg .x28 = wordAddress (leafDest (2^24)) + BitVec.ofNat 64 2048) :
    ParentContent (zeroEntry out) (publicHeap o m k) (tapeOf out) (2^24-1) := by
  have mem := zero_entry_mem out atLeaves stride stop stop28
  have view (w : Nat) : memoryView (zeroEntry out) w = maskedMemory out.mem (2^24) (wordAddress w) := by
    rw [PackedLeaves.memory_view_mem, mem]
  constructor
  · intro n lo hi
    have valid : n-LENGTH<LENGTH := by change n<2*2^24 at hi;change n-2^24<2^24;omega
    let i : Index := ⟨n-LENGTH,valid⟩
    have idx : n=LENGTH+i.val := by change n=2^24+(n-2^24);change 2^24-1<n at lo;omega
    rw [idx,publicHeap,transcript_heap_leaf]
    unfold nodeDigest projectLeaf
    rw [if_pos rfl]
    have addr : treeWord (LENGTH+i.val)=leafDest i.val := by change 516+32*2^24+4*(2^24+i.val)=_;unfold leafDest;omega
    rw [addr]
    apply aligned_buffer_eq (zeroEntry out) _ 32 (by decide)
    intro kk hk
    have value := congrFun (good.children i i.isLt) (⟨kk,hk⟩ : Fin 4)
    change memoryView out (leafDest i.val+kk)=_ at value
    rw [view]
    have iLt : i.val < 2^24 := i.isLt
    by_cases top : kk = 3
    · subst top
      have hit : ∃ j < 2^24, wordAddress (leafDest i.val + 3) = zeroAddress j := ⟨i.val, iLt, rfl⟩
      rw [masked_hit _ _ _ hit]
      change memoryView out (leafDest i.val+3) &&& leafMask = _
      rw [value]
      exact (trunc_top_word _).symm
    · have miss := not_masked (leafDest i.val + kk) (by unfold leafDest; omega)
        (fun j _ eq => by unfold leafDest at eq; omega)
      rw [masked_miss _ _ _ miss]
      change memoryView out (leafDest i.val+kk) = _
      rw [value]
      exact (trunc_low_word _ kk (by omega)).symm
  · intro i
    unfold nonceBuffer tapeOf nonceBuffer
    apply aligned_buffer_eq (zeroEntry out) _ 16 (by decide)
    intro kk hk
    have iLt : i.val < 2^24 := i.isLt
    rw [view]
    have miss := not_masked (leafSalt i.val + kk) (by unfold leafSalt; omega)
      (fun j lt eq => by unfold leafSalt leafDest at eq; omega)
    rw [masked_miss _ _ _ miss]
    have slice := read_buffer_slice out (8*leafSalt i.val) 16 (8*kk) 8 (by omega)
    rw [show 8*leafSalt i.val+8*kk=8*(leafSalt i.val+kk) by omega,Packed.Checker.read_buffer_word] at slice
    rw [show 64*kk=8*(8*kk) by omega]
    exact slice.symm

private theorem evaluated_finish (oracle : Oracle) (p : OracleComp World MachineState)
    (finish : MachineState → MachineState) :
    (checkEvaluation oracle (do
      let one ← p
      pure (finish one))).1 =
      finish (checkEvaluation oracle p).1 := by
  simp only [check_evaluation_bind,check_evaluation_pure]

theorem state_mk (e : Exit) (s : MachineState) (c q : Nat) : (Execution.mk e s c q).state=s := rfl

theorem packed_output_state (o : Oracle) (leaves : MachineState) :
    (packedOutput o leaves).state=(checkEvaluation o (postLeaves leaves)).1 := by
  unfold packedOutput
  exact state_mk _ _ _ _

theorem output_state (o : Oracle) (leaves : MachineState) :
    (packedOutput o leaves).state=rootPrefix (checkEvaluation o (mixedParents (zeroEntry leaves))).1 10 := by
  rw [packed_output_state]
  unfold postLeaves
  exact evaluated_finish o _ (fun parents => rootPrefix parents 10)

private def serializationModel := Assembly.checkerReference commitImage

private theorem codecABI : CommitABI serializationModel where
  code := rfl
  message := rfl
  output := rfl
  trapdoor := rfl
  size := rfl
  fuel := by decide

private theorem serialized (parents : MachineState) (heap : Nat → BitVec 256)
    (tape : Index → BitVec 128) (result : Execution)
    (state : result.state=rootPrefix parents 10) (heapReg : parents.getReg .x9=4294971424)
    (outReg : parents.getReg .x8=4294971392) (content : ParentContent parents heap tape 0) :
    (actual.readCommit result).1=heap 1 ∧
    (∀ n, 0<n → n<2*LENGTH → (actual.readCommit result).2.extractLsb' (256*n) 256=heap n) ∧
    (∀ i : Index, (actual.readCommit result).2.extractLsb' (8*(80*LENGTH+16*i.val)) 128=tape i) := by
  have equality : actual.readCommit result = serializationModel.readCommit result := by
    simp only [Submission.readCommit, actual, Artifact.submission, serializationModel, Assembly.checkerReference]
  rw [equality]
  exact serialized_parent_results serializationModel codecABI parents heap tape result state heapReg outReg content

private theorem packed_sequence_keep_output (remaining count : Nat) (state : MachineState) {out : MachineState}
    (reached : out ∈ support (packedParentsTrace remaining count state)) :
    out.getReg .x8=state.getReg .x8 := by
  induction count generalizing state with
  | zero =>
    simp only [packedParentsTrace,support_pure,Set.mem_singleton_iff] at reached
    rw [reached]
  | succ count ih =>
    simp only [packedParentsTrace,mem_support_bind_iff] at reached
    obtain ⟨answer,_,tail⟩ := reached
    exact (ih _ tail).trans (packed_parent_keeps_register state _ answer .x8 (by decide) (by decide) (by decide))

private theorem packed_groups_keep_output (base : Word) (span groups : Nat)
    (state : MachineState) {out : MachineState}
    (reached : out ∈ support (packedParentGroups base span groups state)) :
    out.getReg .x8=state.getReg .x8 := by
  induction groups generalizing state with
  | zero =>
    simp only [packedParentGroups,support_pure,Set.mem_singleton_iff] at reached
    rw [reached]
  | succ groups ih =>
    simp only [packedParentGroups,mem_support_bind_iff] at reached
    obtain ⟨body,path,tail⟩ := reached
    have later := ih _ tail
    rw [MachineState.getReg_setPC] at later
    exact later.trans (packed_sequence_keep_output _ _ _ (out := body) path)

private theorem content_memory (before after : MachineState) (heap : Nat → BitVec 256)
    (tape : Index → BitVec 128) (remaining : Nat) (same : after.mem=before.mem)
    (prior : ParentContent before heap tape remaining) : ParentContent after heap tape remaining := by
  constructor
  · intro node lo hi
    exact (CommitGolfCandidate.read_buffer_memory_congr after before same _ _).trans (prior.nodes node lo hi)
  · intro index
    exact (CommitGolfCandidate.read_buffer_memory_congr after before same _ _).trans (prior.nonces index)

private theorem content_prelude (s : MachineState) (heap : Nat → BitVec 256) (salts : Index → BitVec 128)
    (count : Nat) (prev : ParentContent s heap salts count) : ParentContent (parentPrelude s) heap salts count := by
  constructor
  · intro n lo hi
    rw [nodeDigest,CommitGolfCandidate.read_buffer_memory_congr _ s (parent_prelude_memory s)]
    exact prev.nodes n lo hi
  · intro i
    rw [nonceBuffer,CommitGolfCandidate.read_buffer_memory_congr _ s (parent_prelude_memory s)]
    exact prev.nonces i

theorem parent_phase_facts (oracle : Oracle) (start : MachineState)
    (digests : DigestTape) (tape : Index → BitVec 128)
    (regs : ParentRegs start (2^24-1)) (pc : start.pc=184628)
    (prior : ParentContent start (transcriptHeap true oracle.compression digests) tape (2^24-1))
    (output : start.getReg .x8=4294971392) :
    let parents := (checkEvaluation oracle (mixedParents start)).1
    ParentContent parents (transcriptHeap true oracle.compression digests) tape 0 ∧
      ParentRegs parents 0 ∧ parents.getReg .x8=4294971392 := by
  let heap := transcriptHeap true oracle.compression digests
  have low (n : Nat) (lo : 1048575<n) (hi : n ≤ 2^24-1) :
      heap n=CommitGolfCandidate.ShortTree.pad240 (oracle.compression (heap (2*n+1) ++ heap (2*n))) := by
    rw [show heap n=_ from transcript_heap_parent true _ _ n (by omega) (by change n<2^24; omega)]
    have h : levelLow ≤ n := by unfold levelLow; omega
    unfold projectInternal projectNode
    simp only [↓reduceIte,h,if_true]
    rfl
  have high (n : Nat) (positive : 0<n) (hi : n ≤ 1048575) :
      heap n=projectReply (oracle.compression (heap (2*n+1) ++ heap (2*n))) := by
    rw [show heap n=_ from transcript_heap_parent true _ _ n positive (by change n<2^24; omega)]
    have h : ¬ levelLow ≤ n := by unfold levelLow; omega
    unfold projectInternal projectNode
    simp only [↓reduceIte,h,if_false]
    rfl
  have content : ParentContent (checkEvaluation oracle (mixedParents start)).1 heap tape 0 :=
    mixed_parent_content oracle start heap tape low high prior regs pc
  obtain ⟨endRegs,_,resultReg⟩ := mixed_parent_phase_post start regs pc
    (check_evaluation_support oracle (mixedParents start))
  exact ⟨content,endRegs,resultReg.trans output⟩

theorem slice_of_slice {n outer width start len : Nat} (word : BitVec n) (bound : start+len≤width) :
    (word.extractLsb' outer width).extractLsb' start len=word.extractLsb' (outer+start) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have mid : start+j<width := by omega
  simp [mid,hj,Nat.add_assoc]

/-- Word `w` of the serialized tape is memory word `leafSalt 0 + w`. -/
theorem tape_word {n : Nat} (td : BitVec n) (s : MachineState)
    (slots : ∀ i : Index, td.extractLsb' (8*(80*LENGTH+16*i.val)) 128=tapeOf s i) (w : Nat) (hw : w<2*LENGTH) :
    td.extractLsb' (8*(80*LENGTH+8*w)) 64=memoryView s (leafSalt 0+w) := by
  have valid : w/2<LENGTH := by change w<2*2^24 at hw;change w/2<2^24;omega
  have slot := slots ⟨w/2,valid⟩
  have outer := slice_of_slice (outer := 8*(80*LENGTH+16*(w/2))) td (start := 64*(w%2)) (len := 64)
    (show 64*(w%2)+64≤128 by omega)
  rw [show 8*(80*LENGTH+8*w)=8*(80*LENGTH+16*(w/2))+64*(w%2) by omega,←outer,slot]
  unfold tapeOf nonceBuffer
  have inner := read_buffer_slice s (8*leafSalt (w/2)) 16 (8*(w%2)) 8 (by omega)
  rw [show 64*(w%2)=8*(8*(w%2)) by omega]
  refine inner.trans ?_
  rw [show 8*leafSalt (w/2)+8*(w%2)=8*(leafSalt 0+w) by unfold leafSalt;omega]
  exact Packed.Checker.read_buffer_word s _

theorem physical_results (o : Oracle) (m : Message) (k : Key) :
    let output := actual.readCommit (packedOutput o (seededLeaves o m k))
    output.1=publicHeap o m k 1 ∧
    (∀ n, 0<n → n<2*LENGTH → output.2.extractLsb' (256*n) 256=publicHeap o m k n) ∧
    (∀ i : Index, output.2.extractLsb' (8*(80*LENGTH+16*i.val)) 128=tapeOf (seededLeaves o m k) i) ∧
    (∀ j : Fin 3, output.2.extractLsb' (8*(80*LENGTH+8+8*j.val)) 64=k.extractLsb' (64*j.val) 64) := by
  let leaves := seededLeaves o m k
  obtain ⟨live,good⟩ := seeded_content o m k
  have pc := live_end_pc leaves live
  obtain ⟨regs,spc,keep⟩ := zero_entry_ready leaves pc live.selector live.heapBase live.strideBase live.quartet live.stop
  have facts := parent_phase_facts o (zeroEntry leaves)
    (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (salts o.permutation k)) (tapeOf leaves)
    regs spc (leaves_content o k m leaves good pc live.strideBase live.quartet live.stop) (keep.trans live.out)
  have out := serialized _ (publicHeap o m k) (tapeOf leaves) (packedOutput o leaves) (output_state o leaves)
    facts.2.1.heap facts.2.2 facts.1
  refine ⟨out.1,out.2.1,out.2.2,?_⟩
  intro j
  have word := tape_word _ leaves out.2.2 (1+j.val) (by have:=j.isLt;change 1+j.val<2*2^24;omega)
  rw [show 80*LENGTH+8+8*j.val=80*LENGTH+8*(1+j.val) by omega,word]
  have intact := good.key (1+j.val) (by omega) (by have:=j.isLt;omega)
  change memoryView leaves (leafSalt 0+(1+j.val))=_ at intact
  rw [intact,keyBlock,show 1+j.val-1=j.val by omega]

end TwoPermutationPrototype.Grouped
