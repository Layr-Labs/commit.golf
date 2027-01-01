import CommitGolfCandidate.C20B.Cached
import CommitGolfCandidate.C20B.Root
import CommitGolfCandidate.C20B.HeapTop
import CommitGolfCandidate.C19B.OpenPath

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedParent.ShortTree GradedTwoPermutation.Hybrid
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! Rebuild the transient height-seven node from two stored height-six roots. -/
theorem seven_children {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {s : MachineState} (stored : Stored r.2 s) :
    GradedParent.C2.T.Rows.narrowStore (combine o.compression (readBuffer s (sevenX i.val) 32)
      (readBuffer s (sevenX i.val+32) 32)) = nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^7) ^^^ 1) := by
  have size : LENGTH = 16777216 := rfl
  have il : i.val < 16777216 := i.isLt
  obtain ⟨a,b⟩ := xor_parts ((LENGTH+i.val)/2^7)
  obtain ⟨c,d⟩ := xor_parts (i.val/128)
  set j := ((LENGTH+i.val)/2^7) ^^^ 1
  have lo : 131072 ≤ j := by omega
  have hi : j < 262144 := by omega
  rw [show sevenX i.val = 4311744512+nodeOff (2*j) by unfold sevenX nodeOff;omega,
    show 4311744512+nodeOff (2*j)+32 = 4311744512+nodeOff (2*j+1) by unfold nodeOff;omega,
    stored.heapAt o.compression _ (by omega) (by omega),stored.heapAt o.compression _ (by omega) (by omega),
    read_node ok.2 (2*j) (by omega) (by unfold TagClass;omega),
    read_node ok.2 (2*j+1) (by omega) (by unfold TagClass;omega),
    read_node ok.2 j (by omega) (by unfold TagClass;omega)]
  conv_rhs => rw [gradedHeap,dite_eq_left ⟨by omega,by omega⟩,ite_eq_right (by omega),
    ite_eq_left (by omega : j < LENGTH/2),ite_eq_left (by omega : j < 524288)]

/-- Everything except the scratch digest window and temporary registers stays put. -/
theorem reload_seven {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {s : MachineState} {p : Nat} (pc : At p s)
    (op : atWord p = some .ECALL) (base : BlockCursor s) (stored : Stored r.2 s)
    (tag : s.getReg .x5 = 0) (len : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661456#64) (idx : s.getReg .x19 = bv i.val)
    {e : Nat} (h15 : s.getReg .x15 = bv e) (aw : Window (e+200)) :
    Reaches o s (fun t => At (p+1) t ∧ Reload s t (e+200) ∧ t.getReg .x0 = bv 0 ∧
      t.getReg .x12 = bv (e+200) ∧
      GradedParent.C2.T.Rows.narrowStore (readBuffer t (e+200) 32) = nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^7) ^^^ 1)) := by
  have rr := seven_row h15 base tag len kind x4 x8
  have il : i.val < 16777216 := i.isLt
  have half := (xor_parts (i.val/128)).1
  have eq : (s.getReg .x19).toNat = i.val := by
    rw [idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [eq] at rr
  apply (compress_cutWide o pc op rr (by unfold sevenX;omega) aw.2.2
    (by unfold sevenX;omega) aw.2.1).reaches.imp
  rintro v ⟨pv,hv⟩
  have prot : Protect s v := fun z lo hi => by
    apply hv.2.2 z (Or.inl _)
    have := aw.1
    omega
  have sm : SameRegs s v := ⟨prot,hv.2.1⟩
  refine ⟨pv,⟨sm.stable.keepR,hv.2.2,
    sm.reg .x2,sm.reg .x15,sm.reg .x22,sm.reg .x24⟩,rfl,?_,?_⟩
  · exact (hv.2.1 .x12).trans rr.dst
  · exact (congrArg GradedParent.C2.T.Rows.narrowStore hv.1).trans (seven_children ok i stored)

end C20B
