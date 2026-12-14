import CommitGolfCandidate.C20E.Compare
import CommitGolfCandidate.C20E.Cap
import CommitGolfCandidate.C20C.Epilogue
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 3000000

def flagAt (s : MachineState) (n : Nat) := s.getByte (bv (256+n))
structure Saved (f : Nat → Digest) (done : List Nat) (s : MachineState) : Prop where
  marks : ∀ n, 256 ≤ n → n < 512 → (flagAt s n ≠ 0 ↔ n ∈ done)
  values : ∀ n ∈ done, Stored f s n

structure Put (s t : MachineState) (n : Nat) : Prop where
  pc : At 5212 t
  regs : ∀ q, q ≠ .x1 → q ≠ .x2 → q ≠ .x27 → q ≠ .x28 → t.getReg q = s.getReg q
  flag : flagAt t n ≠ 0
  cell : nw t (addr n) 4 = nw s 128 4
  other : ∀ x < W64, x ≠ 256+n → (x < addr n ∨ addr n+32 ≤ x) →
    t.getByte (bv x) = s.getByte (bv x)

theorem nw_copy {s t : MachineState} {a b : Nat}
    (al : a%8=0) (bl : b%8=0) (la : a+32 ≤ W64) (lb : b+32 ≤ W64)
    (same : ∀ j < 32, t.getByte (bv (a+j)) = s.getByte (bv (b+j))) : nw t a 4 = nw s b 4 := by
  have h (k : Nat) (hk : k < 4) :
      t.getMem (bv (a+8*k)) = s.getMem (bv (b+8*k)) := by
    apply mem_of_bytes (by omega) (by omega) (by omega) (by omega)
    intro i hi;rw [Nat.add_assoc,Nat.add_assoc];exact same _ (by omega)
  rw [nw_four,nw_four]
  have e0 := h 0 (by decide)
  have e1 := h 1 (by decide)
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  norm_num at e0 e1 e2 e3
  rw [e0,e1,e2,e3]

theorem duplicate_blocks : ∀ k < 4, covers (5185+4*k) (compareCode 5185 .x26 .x28 k) = true := by
  intro k hk
  interval_cases k
  · exact cCmp0
  · exact cCmp1
  · exact cCmp2
  · exact cCmp3

theorem c4_val (i : Index) : c4Group i = 256+i.val/65536 := by
  change (16777216+i.val)/65536 = _;omega

theorem save (o : Oracle) {s : MachineState} {f : Nat → Digest} {done : List Nat} (i : Index)
    (pc : At 5178 s) (r19 : s.getReg .x19 = bv i.val)
    (r9 : s.getReg .x9 = bv 16384) (r26 : s.getReg .x26 = bv 128)
    (value : nw s 128 4 = (f (c4Group i)).toNat) (saved : Saved f done s) :
    ∃ t, Reach o s t [] ∧ Put s t (c4Group i) := by
  have hi : i.val < 16777216 := i.isLt
  let g := i.val/65536
  have hg : g < 256 := by unfold g;omega
  have num : c4Group i = 256+g := c4_val i
  have fa : 256+c4Group i=512+g := by omega
  have sl : addr (c4Group i) = 24576+32*g := by unfold addr;omega
  obtain ⟨r,a,⟨x27,x28,x1⟩,reg,mem⟩ := epiA_run (o := o) pc i.isLt r19 r9
  let u := seq s epiA
  obtain ⟨v,r',a',reg',mem',_⟩ := beq_to (o := o) 18 a i5184 (by decide) (by decide) (by decide)
  have reg0 (q : Reg) (h : q ≠ .x1) (j : q ≠ .x27) (l : q ≠ .x28) :
      v.getReg q = s.getReg q := (reg' q).trans (reg q h j l)
  have vm : v.mem = s.mem := (show v.mem = u.mem from funext mem').trans mem
  have y26 := (reg0 .x26 (by decide) (by decide) (by decide)).trans r26
  have y28 : v.getReg .x28 = bv (24576+32*g) := (reg' _).trans x28
  have move (z : Nat) : nw v z 4 = nw s z 4 := nw_congr fun _ _ => congrFun vm _
  by_cases zero : s.getByte (bv (512+g)) = 0
  · have h : u.getReg .x1 = u.getReg .x0 := x1.trans (by rw [zero];rfl)
    rw [ite_eq_left h] at a'
    obtain ⟨t,rt,at',bytes,regs⟩ := save_run (o := o) a' hg ((reg' _).trans x27) y28 y26
    refine ⟨t,(r.trans r').trans rt,at',fun q a _ b c => (regs q a).trans (reg0 q a b c),?_,?_,?_⟩
    · unfold flagAt;rw [fa,bytes _ (by omega),ite_eq_right (by omega),ite_eq_left rfl];decide
    · rw [sl,← move 128]
      apply nw_copy (by omega) (by decide) (by omega) (by decide)
      intro j hj
      rw [bytes _ (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
    · intro x hx ne outside
      rw [sl] at outside
      rw [bytes _ hx,ite_eq_right (by omega),ite_eq_right (by omega)]
      unfold MachineState.getByte MachineState.getMem;rw [vm]
  · have h : u.getReg .x1 ≠ u.getReg .x0 := by rw [x1];exact zext_ne zero
    rw [ite_eq_right h] at a'
    have present : flagAt s (c4Group i) ≠ 0 := by unfold flagAt;rw [fa];exact zero
    have old := saved.values _ ((saved.marks _ (by omega) (by omega)).mp present)
    unfold Stored at old
    rw [sl] at old
    have eq : nw v 128 4 = nw v (24576+32*g) 4 := by rw [move,move,old,value]
    obtain ⟨w,rw',aw,sw⟩ := matchDigest o a' (by decide) duplicate_blocks y26 y28
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) eq
    obtain ⟨t,rt,at',regs,mt,_⟩ := jal_to (o := o) 5212 aw i5201 (by decide) (by decide)
    have tm : t.mem = s.mem := (show t.mem = w.mem from funext mt).trans (sw.2.trans vm)
    refine ⟨t,((r.trans r').trans rw').trans rt,at',?_,?_,?_,?_⟩
    · exact fun q a b c d => (regs q).trans ((sw.1 q a b).trans (reg0 q a c d))
    · unfold flagAt MachineState.getByte MachineState.getMem at present ⊢;rw [tm];exact present
    · rw [sl,nw_congr (s := s) (t := t) (fun _ _ => congrFun tm _),old,value]
    · intro x _ _ _;unfold MachineState.getByte MachineState.getMem;rw [tm]

end C20E
