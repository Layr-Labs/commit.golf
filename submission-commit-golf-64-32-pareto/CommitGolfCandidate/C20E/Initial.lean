import CommitGolfCandidate.C20E.Honest
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 2500000

abbrev checkStart (x : CheckInput) := candidate.initialState .check x
def ix (j : Nat) := 17179869184 + 8*j
def valptr (j : Nat) := 17314086912 + 256*j

theorem indices_order (p : Positions) :
    (ordered p).map Subtype.val = p.sort (· ≤ ·) := by
  change (p.attach.sort (fun i j => i.val ≤ j.val)).map (Function.Embedding.subtype _) = _
  rw [Finset.map_sort (Function.Embedding.subtype (· ∈ p)) p.attach
    (fun i j => i.val ≤ j.val) (· ≤ ·) (fun _ _ _ _ => Iff.rfl),Finset.attach_map_val]

theorem ix_word (x : CheckInput) (j : Nat) {i : {i // i ∈ x.positions}}
    (hj : (ordered x.positions)[j]? = some i) :
    (checkStart x).getMem (bv (ix j)) = bv i.val.val := by
  have h : j < x.positions.card := by
    have len := List.getElem?_eq_some_iff.mp hj
    simpa [ordered] using len.choose
  have eq : (x.positions.sort (· ≤ ·))[j]? = some i.val := by
    rw [← indices_order,List.getElem?_map,hj];rfl
  have card := card_bound x.positions
  have byte (u : Nat) (hu : u < 8) :
      inputByte candidate .check x (ix j+u) = BitVec.ofNat 8 (i.val.val/2^(8*u)) := by
    have nr : ¬ (candidate.layout.commitment ≤ ix j+u ∧
        ix j+u < candidate.layout.commitment+(DIGEST_BITS+7)/8) := by
      change ¬ (4294971392 ≤ ix j+u ∧ ix j+u < 4294971424);unfold ix;omega
    have sel : candidate.layout.indices ≤ ix j+u ∧
        ix j+u < candidate.layout.indices+8*x.positions.card := by
      change 17179869184 ≤ ix j+u ∧ ix j+u < 17179869184+8*x.positions.card
      unfold ix;omega
    simp only [inputByte,Submission.inputBuffers,List.find?_cons,fixedBuffer,positionsBuffer,
      Finset.length_sort,nr,decide_false,sel,and_self,decide_true]
    have off : ix j+u-candidate.layout.indices = 8*j+u := by
      change ix j+u-17179869184 = _;unfold ix;omega
    rw [off,show (8*j+u)/8=j by omega,show (8*j+u)%8=u by omega,eq]
  rw [checkStart,bv,initial_input_word candidate .check x _ (by unfold ix;omega)]
  have z : i.val.val < 16777216 := i.val.isLt
  congr 1
  refine (Finset.sum_congr rfl (fun u hu => congrArg (fun b : BitVec 8 => b.toNat*2^(8*u))
    (byte u (Finset.mem_range.mp hu)))).trans ?_
  norm_num [Finset.sum_range_succ,BitVec.toNat_ofNat];omega

theorem val_block (x : CheckInput) (j : Nat) {i : {i // i ∈ x.positions}}
    (hj : (ordered x.positions)[j]? = some i) :
    readBuffer (checkStart x) (valptr j) 256 = x.values i := by
  have h : j < x.positions.card := by
    have len := List.getElem?_eq_some_iff.mp hj
    simpa [ordered] using len.choose
  have card := card_bound x.positions
  refine (read_serialized_slice _ (x.values i) _ 0 256 ?_).trans BitVec.extractLsb'_eq_self
  intro u hu
  rw [checkStart,initial_input_byte candidate .check x _ (by unfold valptr;omega)]
  have nr : ¬ (candidate.layout.commitment ≤ valptr j+u ∧
      valptr j+u < candidate.layout.commitment+(DIGEST_BITS+7)/8) := by
    change ¬ (4294971392 ≤ valptr j+u ∧ valptr j+u < 4294971424);unfold valptr;omega
  have ni : ¬ (candidate.layout.indices ≤ valptr j+u ∧
      valptr j+u < candidate.layout.indices+8*x.positions.card) := by
    change ¬ (17179869184 ≤ valptr j+u ∧ valptr j+u < 17179869184+8*x.positions.card)
    unfold valptr;omega
  have sel : candidate.layout.values ≤ valptr j+u ∧
      valptr j+u < candidate.layout.values+(LEAF_SIZE/8)*x.positions.card := by
    change 17314086912 ≤ valptr j+u ∧ valptr j+u < 17314086912+256*x.positions.card
    unfold valptr;omega
  simp only [inputByte,Submission.inputBuffers,List.find?_cons,fixedBuffer,positionsBuffer,
    valuesBuffer,Finset.length_sort,Finset.card_attach,nr,ni,decide_false,sel,and_self,decide_true]
  have off : valptr j+u-candidate.layout.values = 256*j+u := by
    change valptr j+u-17314086912 = _;unfold valptr;omega
  unfold ordered at hj
  rw [off,show LEAF_SIZE/8=256 from rfl,show (256*j+u)/256=j by omega,
    show (256*j+u)%256=u by omega,hj,Nat.zero_add]

theorem val_word (x : CheckInput) (j : Nat) {i : {i // i ∈ x.positions}}
    (hj : (ordered x.positions)[j]? = some i) (k : Nat) (hk : k < 32) :
    ((checkStart x).getMem (bv (valptr j+8*k))).toNat = (x.values i).toNat/2^(64*k)%2^64 := by
  have e := C20B.read_buffer_word (checkStart x) (valptr j) 256 k (by unfold valptr;omega) (by omega)
  rw [val_block x j hj] at e
  exact (congrArg BitVec.toNat e.symm).trans (extract_toNat _ _ _)

theorem commitment_word (x : CheckInput) :
    nw (checkStart x) 4294971392 4 = x.commitment.toNat := by
  have e := read_serialized_slice (checkStart x) x.commitment candidate.layout.commitment 0 32 (by
    intro j hj
    rw [checkStart,initial_input_byte candidate .check x _ (by change 4294971392+j < 2^64;omega)]
    have sel : candidate.layout.commitment ≤ candidate.layout.commitment+j ∧
        candidate.layout.commitment+j < candidate.layout.commitment+(DIGEST_BITS+7)/8 := by
      change _ ≤ _ ∧ _ < candidate.layout.commitment+32;omega
    simp only [inputByte,Submission.inputBuffers,List.find?_cons,fixedBuffer,sel,and_self,
      decide_true,Nat.add_sub_cancel_left,Nat.zero_add])
  have eq : readBuffer (checkStart x) 4294971392 32 = x.commitment := e.trans BitVec.extractLsb'_eq_self
  rw [← eq]
  exact (readBuffer32_nw _ 4294971392 (by decide) (by decide)).symm

end C20E
