import CommitGolfCandidate.W64ReplayCore
import CommitGolfCandidate.TwoPermutationCheckerCopyDigest

/-! A surviving pair of height-three nodes is consumed without any oracle
call. Four aligned LD/SD pairs implement a 32-byte copy into a scratch slot
or the writer's heap. The source lies strictly above both destination areas. -/
namespace CommitGolfCandidate.W64.ReplayStep
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open ReplayRow Seg Straight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

def moving (s : MachineState) (j dstIdx n : Nat) := ((transfer j dstIdx).take n).foldl execInstrBr s

theorem moving_keeps (s : MachineState) (j dstIdx : Nat) (r : Reg) (h : Reg.x10≠r) :
    (moving s j dstIdx 8).getReg r=s.getReg r := by
  by_cases hd : dstIdx=0 <;> simp [moving,transfer,hd,execInstrBr,Opening.getReg_setMem,Opening.getReg_setReg,h]

theorem moving_pc (s : MachineState) (j dstIdx : Nat) : (moving s j dstIdx 8).pc=s.pc+32 := by
  by_cases hd : dstIdx=0 <;> simp [moving,transfer,hd,execInstrBr,MachineState.setPC,BitVec.add_assoc]

theorem bank_limit {a : Job} (h : takeBank a) : a.j<2 := by
  unfold takeBank Stored at h;omega

theorem target_below {g m p a} (hg : g<65536) (ok : Good m p a) :
    target g a+4 ≤ treeWord 4194304 := by
  have := range_node hg ok.1 ok.2.1
  have := ok.2.2.1
  unfold target;split <;> simp only [treeWord,slot] <;> omega

theorem bridge_range {g j : Nat} (hg : g<65536) (hj : j<2) :
    treeWord 4194304≤bridgeWord g j ∧ bridgeWord g j+4≤2^33 := by
  unfold bridgeWord treeWord bridgeIndex Slots.bridge;omega

private theorem dst_base_addr (s : MachineState) (dstIdx dst : Nat) (hdst : dstIdx≤6)
    (dest0 : dstIdx=0 → s.getReg .x12=wordAddress dst)
    (destS : dstIdx≠0 → dst=slot dstIdx) (k : Fin 4) :
    s.getReg (if dstIdx=0 then .x12 else .x0) +
      signExtend12 (BitVec.ofNat 12 ((if dstIdx=0 then 0 else 128+32*dstIdx)+8*k.val)) =
      wordAddress dst + BitVec.ofNat 64 (8*k.val) := by
  by_cases hd : dstIdx=0
  · subst hd
    have imm : signExtend12 (BitVec.ofNat 12 (0+8*k.val))=BitVec.ofNat 64 (8*k.val) := by
      fin_cases k <;> decide
    simp only [ite_true,dest0 rfl,imm]
  · rw [if_neg hd,if_neg hd,destS hd,show s.getReg .x0=0#64 from rfl,BitVec.zero_add]
    interval_cases dstIdx
    · contradiction
    all_goals (fin_cases k <;> decide)

theorem moving_run (s : MachineState) (j dstIdx src dst : Nat) (hj : j<2) (hdst : dstIdx≤6)
    (source : s.getReg .x2+BitVec.ofNat 64 (32*j)=wordAddress src)
    (dest0 : dstIdx=0 → s.getReg .x12=wordAddress dst)
    (destS : dstIdx≠0 → dst=slot dstIdx) (lo : src+4≤2^33) (hi : dst+4≤2^33)
    (ls : Listed image s.pc (transfer j dstIdx)) : Runs image s (pure (moving s j dstIdx 8)) 8 0 := by
  apply deterministic;intro fuel
  apply execute_unit_steps (states:=moving s j dstIdx)
  intro i h
  have fit : i<(transfer j dstIdx).length := h
  refine ⟨.base (transfer j dstIdx)[i],ls i fit _ ?_,?_,?_⟩
  · interval_cases i <;> (by_cases hd : dstIdx=0 <;> simp [moving,transfer,hd,execInstrBr,MachineState.setPC,BitVec.add_assoc])
  · have from_ (k : Fin 4) : accessValid (s.getReg .x2+signExtend12 (BitVec.ofNat 12 (32*j+8*k.val))) 8=true := by
      have imm : signExtend12 (BitVec.ofNat 12 (32*j+8*k.val))=BitVec.ofNat 64 (32*j)+BitVec.ofNat 64 (8*k.val) := by
        interval_cases j <;> fin_cases k <;> decide
      rw [imm,←BitVec.add_assoc,source];exact leaf_word_access _ _ (by omega)
    have to_ (k : Fin 4) : accessValid ((moving s j dstIdx (2*k.val+1)).getReg (if dstIdx=0 then .x12 else .x0)+
        signExtend12 (BitVec.ofNat 12 ((if dstIdx=0 then 0 else 128+32*dstIdx)+8*k.val))) 8=true := by
      have reg_eq : (moving s j dstIdx (2*k.val+1)).getReg (if dstIdx=0 then .x12 else .x0) =
          s.getReg (if dstIdx=0 then .x12 else .x0) := by
        fin_cases k <;> by_cases hd : dstIdx=0 <;> simp [moving,transfer,hd,execInstrBr,Opening.getReg_setReg,Opening.getReg_setMem]
      rw [reg_eq,dst_base_addr s dstIdx dst hdst dest0 destS k]
      exact leaf_word_access _ _ (by omega)
    have valid : memoryArgumentsValid (moving s j dstIdx i) (transfer j dstIdx)[i]=true := by
      interval_cases i
      · exact from_ 0
      · exact to_ 0
      · exact from_ 1
      · exact to_ 1
      · exact from_ 2
      · exact to_ 2
      · exact from_ 3
      · exact to_ 3
    interval_cases i <;> simp only [transfer,List.getElem_cons_zero,List.getElem_cons_succ] at valid ⊢ <;>
      simp only [ordinaryStep,valid,ite_true] <;> rfl
  · interval_cases i <;> rfl

private theorem mem_set_reg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by cases r <;> rfl

private theorem mem_set_pc (s : MachineState) (pc : Word) :
    (s.setPC pc).mem = s.mem := rfl

private theorem mem_set_mem (s : MachineState) (address value : Word) :
    (s.setMem address value).mem =
      fun atAddress => if atAddress = address then value else s.mem atAddress := by
  funext address
  simp [MachineState.setMem]

private theorem as_store (s : MachineState) (j dstIdx src dst : Nat) (hj : j<2) (hdst : dstIdx≤6)
    (source : s.getReg .x2+BitVec.ofNat 64 (32*j)=wordAddress src)
    (dest0 : dstIdx=0 → s.getReg .x12=wordAddress dst)
    (destS : dstIdx≠0 → dst=slot dstIdx) (lo : src+4≤2^33) (sep : dst+4≤src) :
    (moving s j dstIdx 8).mem=(Opening.fourWordStore s (wordAddress src) (wordAddress dst)).mem := by
  have offset (k : Fin 4) : s.getReg .x2+signExtend12 (BitVec.ofNat 12 (32*j+8*k.val))=
      wordAddress src+BitVec.ofNat 64 (8*k.val) := by
    rw [←source,BitVec.add_assoc];congr 1
    interval_cases j <;> fin_cases k <;> decide
  have h0 : s.getReg .x2+signExtend12 (BitVec.ofNat 12 (32*j))=wordAddress src := (offset 0).trans (BitVec.add_zero _)
  have h1 : s.getReg .x2+signExtend12 (BitVec.ofNat 12 (32*j+8))=wordAddress src+8#64 := offset 1
  have h2 : s.getReg .x2+signExtend12 (BitVec.ofNat 12 (32*j+16))=wordAddress src+16#64 := offset 2
  have h3 : s.getReg .x2+signExtend12 (BitVec.ofNat 12 (32*j+24))=wordAddress src+24#64 := offset 3
  have d0 := (dst_base_addr s dstIdx dst hdst dest0 destS 0).trans (BitVec.add_zero _)
  have d1 := dst_base_addr s dstIdx dst hdst dest0 destS 1
  have d2 := dst_base_addr s dstIdx dst hdst dest0 destS 2
  have d3 := dst_base_addr s dstIdx dst hdst dest0 destS 3
  have dis (i k : Fin 4) : wordAddress src+BitVec.ofNat 64 (8*i.val) ≠ wordAddress dst+BitVec.ofNat 64 (8*k.val) :=
    Checker.distinct_word_offset _ _ _ _ (by omega) (by omega) (by omega)
  have h10 : wordAddress src+8#64≠wordAddress dst := by simpa using dis 1 0
  have h20 : wordAddress src+16#64≠wordAddress dst := by simpa using dis 2 0
  have h21 : wordAddress src+16#64≠wordAddress dst+8#64 := dis 2 1
  have h30 : wordAddress src+24#64≠wordAddress dst := by simpa using dis 3 0
  have h31 : wordAddress src+24#64≠wordAddress dst+8#64 := dis 3 1
  have h32 : wordAddress src+24#64≠wordAddress dst+16#64 := dis 3 2
  by_cases hd : dstIdx=0
  · simp [hd] at d0 d1 d2 d3
    simp [moving,transfer,hd,execInstrBr,Opening.getReg_setReg,Opening.getReg_setMem,
      Opening.fourWordStore,d0,d1,d2,d3,h0,h1,h2,h3,mem_set_pc,mem_set_reg,mem_set_mem,MachineState.getMem]
    simp [h10,h20,h21,h30,h31,h32]
  · have z0 (t : MachineState) : t.getReg .x0 = 0#64 := rfl
    simp [hd,z0] at d0 d1 d2 d3
    simp [moving,transfer,hd,execInstrBr,Opening.getReg_setReg,Opening.getReg_setMem,
      Opening.fourWordStore,z0,BitVec.zero_add,d0,d1,d2,d3,h0,h1,h2,h3,mem_set_pc,mem_set_reg,mem_set_mem,MachineState.getMem]
    simp [h10,h20,h21,h30,h31,h32]

private theorem byte_offset (a : Word) : byteOffset a = a.toNat % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

private theorem split_address (a : Word) : alignToDword a + BitVec.ofNat 64 (byteOffset a) = a := by
  unfold alignToDword byteOffset
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have disjoint : (a &&& ~~~7#64) &&& (a &&& 7#64) = 0 := by
    ext i
    simp only [BitVec.getElem_and, BitVec.getElem_not]
    cases h : (7#64)[i] <;> simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ disjoint]
  ext i
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
  cases h : (7#64)[i] <;> simp

private theorem word_address (base i : Nat) (aligned : base % 8 = 0) :
    alignToDword (BitVec.ofNat 64 (base+i)) = BitVec.ofNat 64 (base+8*(i/8)) := by
  have offset : byteOffset (BitVec.ofNat 64 (base+i)) = i%8 := by
    rw [byte_offset, BitVec.toNat_ofNat]; omega
  have parts := split_address (BitVec.ofNat 64 (base+i))
  rw [offset] at parts
  have joined : BitVec.ofNat 64 (base+8*(i/8)) + BitVec.ofNat 64 (i%8) =
      BitVec.ofNat 64 (base+i) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have eq := congrArg (fun v : Word => v - BitVec.ofNat 64 (i%8)) (parts.trans joined.symm)
  simpa only [BitVec.add_sub_cancel] using eq

/-- Relate the concrete stores to the same memory update as an arbitrary
256-bit node write, not a projected hash of the source contents. -/
theorem moving_mem (s : MachineState) (j dstIdx src dst : Nat) (hj : j<2) (hdst : dstIdx≤6)
    (source : s.getReg .x2+BitVec.ofNat 64 (32*j)=wordAddress src)
    (dest0 : dstIdx=0 → s.getReg .x12=wordAddress dst)
    (destS : dstIdx≠0 → dst=slot dstIdx) (lo : src+4≤2^33) (sep : dst+4≤src) :
    (moving s j dstIdx 8).mem=(writeBits s (wordAddress dst) (readBuffer s (8*src) 32)).mem := by
  rw [as_store s j dstIdx src dst hj hdst source dest0 destS lo sep]
  funext q
  change (Opening.fourWordStore s (wordAddress src) (wordAddress dst)).getMem q=
    (writeBits s (wordAddress dst) (readBuffer s (8*src) 32)).getMem q
  by_cases hit : ∃ i : Fin 4, q=wordAddress dst+BitVec.ofNat 64 (8*i.val)
  · obtain ⟨i,rfl⟩:=hit
    rw [Checker.four_word_store_word _ _ _ dst rfl (by omega) i]
    have e:=write_bits_digest (bits:=256) s (8*dst) 0 (readBuffer s (8*src) 32) (by decide) (by decide)
    simp only [Nat.add_zero,Nat.mul_zero,BitVec.extractLsb'_eq_self] at e
    rw [wordAddress,wordAddress,←BitVec.ofNat_add,←BitVec.ofNat_add,
      ←read_digest_word _ _ _ (by omega) i.isLt,←read_digest_word _ _ _ (by omega) i.isLt,e]
  · rw [Opening.four_word_store_outside _ _ _ _ (fun i h => hit ⟨i,h⟩)]
    symm;apply writeBits_memory_outside
    intro i hi eq;apply hit
    change i<32 at hi
    exact ⟨⟨i/8,by omega⟩,eq.trans (by rw [wordAddress,←BitVec.ofNat_add,word_address _ _ (by omega),←BitVec.ofNat_add])⟩

end CommitGolfCandidate.W64.ReplayStep
