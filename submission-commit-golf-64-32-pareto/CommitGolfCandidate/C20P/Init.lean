import CommitGolfCandidate.C20C.Interface
import CommitGolfCandidate.C20B.Memory
import CommitGolfCandidate.C20C.Leaf
import CommitGolfCandidate.GradedReference.InputMemory

/-! # C20-P. Initial check state facts for the P93 pre-record proof (worker PRE).
Copies of the R1 C20E/C20F initial-state lemmas, without the R1 C20E import chain. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

abbrev checkStart (x : CheckInput) := candidate.initialState .check x
abbrev ordered (p : Positions) := p.attach.sort (fun i j => i.val ≤ j.val)

theorem card_bound (p : Positions) : p.card ≤ 16777216 := by
  change p.card ≤ LENGTH
  simpa [Index] using Finset.card_le_univ p

/-- Bytes at or above 16384 are unchanged. -/
def Up (s t : MachineState) : Prop :=
  ∀ x, 16384 ≤ x → x < W64 → t.getByte (bv x) = s.getByte (bv x)

theorem Up.refl' (s : MachineState) : Up s s := fun _ _ _ => rfl

theorem Up.trans {s t u : MachineState} (a : Up s t) (b : Up t u) : Up s u :=
  fun x l h => (b x l h).trans (a x l h)

theorem Up.word {s t : MachineState} (h : Up s t) {a : Nat} (al : a % 8 = 0) (lo : 16384 ≤ a)
    (hi : a + 8 ≤ W64) : t.getMem (bv a) = s.getMem (bv a) :=
  word_congr al hi (fun i _ => h _ (by omega) (by omega))

theorem indices_order (p : Positions) :
    (ordered p).map Subtype.val = p.sort (· ≤ ·) := by
  change (p.attach.sort (fun i j => i.val ≤ j.val)).map (Function.Embedding.subtype _) = _
  rw [Finset.map_sort (Function.Embedding.subtype (· ∈ p)) p.attach
    (fun i j => i.val ≤ j.val) (· ≤ ·) (fun _ _ _ _ => Iff.rfl),Finset.attach_map_val]

theorem ix_word (x : CheckInput) (j : Nat) {i : {i // i ∈ x.positions}}
    (hj : (ordered x.positions)[j]? = some i) :
    (checkStart x).getMem (bv (ixAddr j)) = bv i.val.val := by
  have h : j < x.positions.card := by
    have len := List.getElem?_eq_some_iff.mp hj
    simpa [ordered] using len.choose
  have eq : (x.positions.sort (· ≤ ·))[j]? = some i.val := by
    rw [← indices_order,List.getElem?_map,hj];rfl
  have card := card_bound x.positions
  have byte (u : Nat) (hu : u < 8) :
      inputByte candidate .check x (ixAddr j+u) = BitVec.ofNat 8 (i.val.val/2^(8*u)) := by
    have nr : ¬ (candidate.layout.commitment ≤ ixAddr j+u ∧
        ixAddr j+u < candidate.layout.commitment+(DIGEST_BITS+7)/8) := by
      change ¬ (4294971392 ≤ ixAddr j+u ∧ ixAddr j+u < 4294971424);unfold ixAddr;omega
    have sel : candidate.layout.indices ≤ ixAddr j+u ∧
        ixAddr j+u < candidate.layout.indices+8*x.positions.card := by
      change 17179869184 ≤ ixAddr j+u ∧ ixAddr j+u < 17179869184+8*x.positions.card
      unfold ixAddr;omega
    simp only [inputByte,Submission.inputBuffers,List.find?_cons,fixedBuffer,positionsBuffer,
      Finset.length_sort,nr,decide_false,sel,and_self,decide_true]
    have off : ixAddr j+u-candidate.layout.indices = 8*j+u := by
      change ixAddr j+u-17179869184 = _;unfold ixAddr;omega
    rw [off,show (8*j+u)/8=j by omega,show (8*j+u)%8=u by omega,eq]
  rw [checkStart,bv,initial_input_word candidate .check x _ (by unfold ixAddr;omega)]
  have z : i.val.val < 16777216 := i.val.isLt
  congr 1
  refine (Finset.sum_congr rfl (fun u hu => congrArg (fun b : BitVec 8 => b.toNat*2^(8*u))
    (byte u (Finset.mem_range.mp hu)))).trans ?_
  norm_num [Finset.sum_range_succ,BitVec.toNat_ofNat];omega

theorem val_block (x : CheckInput) (j : Nat) {i : {i // i ∈ x.positions}}
    (hj : (ordered x.positions)[j]? = some i) :
    readBuffer (checkStart x) (valAddr j) 256 = x.values i := by
  have h : j < x.positions.card := by
    have len := List.getElem?_eq_some_iff.mp hj
    simpa [ordered] using len.choose
  have card := card_bound x.positions
  refine (read_serialized_slice _ (x.values i) _ 0 256 ?_).trans BitVec.extractLsb'_eq_self
  intro u hu
  rw [checkStart,initial_input_byte candidate .check x _ (by unfold valAddr;omega)]
  have nr : ¬ (candidate.layout.commitment ≤ valAddr j+u ∧
      valAddr j+u < candidate.layout.commitment+(DIGEST_BITS+7)/8) := by
    change ¬ (4294971392 ≤ valAddr j+u ∧ valAddr j+u < 4294971424);unfold valAddr;omega
  have ni : ¬ (candidate.layout.indices ≤ valAddr j+u ∧
      valAddr j+u < candidate.layout.indices+8*x.positions.card) := by
    change ¬ (17179869184 ≤ valAddr j+u ∧ valAddr j+u < 17179869184+8*x.positions.card)
    unfold valAddr;omega
  have sel : candidate.layout.values ≤ valAddr j+u ∧
      valAddr j+u < candidate.layout.values+(LEAF_SIZE/8)*x.positions.card := by
    change 17314086912 ≤ valAddr j+u ∧ valAddr j+u < 17314086912+256*x.positions.card
    unfold valAddr;omega
  simp only [inputByte,Submission.inputBuffers,List.find?_cons,fixedBuffer,positionsBuffer,
    valuesBuffer,Finset.length_sort,Finset.card_attach,nr,ni,decide_false,sel,and_self,decide_true]
  have off : valAddr j+u-candidate.layout.values = 256*j+u := by
    change valAddr j+u-17314086912 = _;unfold valAddr;omega
  unfold ordered at hj
  rw [off,show LEAF_SIZE/8=256 from rfl,show (256*j+u)/256=j by omega,
    show (256*j+u)%256=u by omega,hj,Nat.zero_add]

theorem val_word (x : CheckInput) (j : Nat) {i : {i // i ∈ x.positions}}
    (hj : (ordered x.positions)[j]? = some i) (k : Nat) (hk : k < 32) :
    ((checkStart x).getMem (bv (valAddr j+8*k))).toNat = chunk (x.values i).toNat k := by
  have e := C20B.read_buffer_word (checkStart x) (valAddr j) 256 k (by unfold valAddr;omega) (by omega)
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

/-- Between the end of the mark area and the first ABI buffer, input memory is zero. -/
theorem unfilled (x : CheckInput) (a : Nat) (ha : a < 49152) :
    inputByte C20C.candidate .check x a = 0 := by
  have h₁ : ¬ C20C.candidate.layout.commitment ≤ a := by change ¬4294971392 ≤ a; omega
  have h₂ : ¬ C20C.candidate.layout.indices ≤ a := by change ¬17179869184 ≤ a; omega
  have h₃ : ¬ C20C.candidate.layout.values ≤ a := by change ¬17314086912 ≤ a; omega
  have h₄ : ¬ C20C.candidate.layout.proof ≤ a := by change ¬34359738368 ≤ a; omega
  have h₅ : ¬ dataBase (C20C.candidate.image .check) ≤ a := by
    have g : dataBase (C20C.candidate.image .check) = 68719476736 := by
      simp only [dataBase,C20C.candidate,Artifact.submission,ArtifactEncoding.length_decode]; rfl
    rw [g]; omega
  simp [inputByte,Submission.inputBuffers,List.find?,fixedBuffer,valuesBuffer,positionsBuffer,
    h₁,h₂,h₃,h₄,h₅]

theorem start_byte_zero (x : CheckInput) (a : Nat) (ha : a < 49152) :
    (checkStart x).getByte (bv a) = 0 := by
  rw [checkStart,bv,initial_input_byte candidate .check x _ (by omega)]
  exact unfilled x a ha

theorem slots_zero {x : CheckInput} {s : MachineState} (h : Up (checkStart x) s)
    (n : Nat) (hn : n < 1024) : nw s (16384+32*n) 4 = 0 := by
  have blank (a : Nat) (al : a % 8 = 0) (lo : 16384 ≤ a) (hi : a+8 ≤ 49152) : s.getMem (bv a) = 0 := by
    rw [h.word al lo (by omega),checkStart,bv,initial_input_word C20C.candidate .check x _ (by omega)]
    rw [Finset.sum_eq_zero]
    · rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [unfilled x _ (by omega)]
    simp
  rw [nw_four,blank _ (by omega) (by omega) (by omega),blank _ (by omega) (by omega) (by omega),
      blank _ (by omega) (by omega) (by omega),blank _ (by omega) (by omega) (by omega)]
  simp

end C20P
