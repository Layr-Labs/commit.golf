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

/-- Everything except the scratch digest and temporary registers stays put. -/
structure Reload (s t : MachineState) : Prop where
  keep : Keep s t
  mem : ∀ z : Word, 32 ≤ z.toNat → t.mem z = s.mem z
  x2 : t.getReg .x2 = s.getReg .x2
  x15 : t.getReg .x15 = s.getReg .x15
  x22 : t.getReg .x22 = s.getReg .x22
  x24 : t.getReg .x24 = s.getReg .x24

theorem Reload.frame {s t : MachineState} (k : Reload s t) : Frame s t :=
  ⟨k.keep.save.rest,fun z lo _ => k.mem z (by omega)⟩

theorem Reload.stream {s t : MachineState} (k : Reload s t) {lag b : Nat} {fs : Fields}
    (str : StreamsL lag (shadow s) b fs) (room : Room b fs) : StreamsL lag (shadow t) b fs := by
  have c := str.cursor
  refine str.move (t:=shadow t) room (fun z lo => k.mem z (by unfold proofBase at lo;omega)) ?_ k.x24
  refine ⟨k.x15.trans c.fast,k.x22.trans c.slow,?_⟩
  rw [shadow_x23,k.x2,← shadow_x23];exact c.used

theorem reload_seven {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) {s : MachineState} (pc : At 3256 s) (base : BlockCursor s) (stored : Stored r.2 s)
    (tag : s.getReg .x5 = 0) (len : s.getReg .x11 = 64) (kind : s.getReg .x13 = 0)
    (x4 : s.getReg .x4 = 92160#64) (x8 : s.getReg .x8 = 4848661168#64) (idx : s.getReg .x19 = bv i.val) :
    Reaches o s (fun t => At 3265 t ∧ Reload s t ∧ t.getReg .x0 = bv 0 ∧
      GradedParent.C2.T.Rows.narrowStore (readBuffer t 0 32) = nodes (sparse r.2) o.compression (((LENGTH+i.val)/2^7) ^^^ 1)) := by
  let j := s
  refine (cache_fixed_walk o (seven_walk pc)).reaches.bind ?_
  rintro _ rfl
  let t := sevenState j
  have pt : At 3264 t := rfl
  have rr := seven_row (s:=j) base tag len kind x4 x8
  have il : i.val < 16777216 := i.isLt
  have half := (xor_parts (i.val/128)).1
  have eq : (j.getReg .x19).toNat = i.val := by
    change (s.getReg .x19).toNat = _;rw [idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [eq] at rr
  have kt : Keep s t := ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  have st : Stored r.2 t := fun z a h => stored z a h
  apply (compress_cut o pt (by decide +kernel) rr (by unfold sevenX;omega) (by decide)
    (by unfold sevenX;omega) (by decide)).reaches.imp
  rintro v ⟨pv,hv⟩
  have sm : SameRegs t v := ⟨fun z a _ => hv.2.2 z (Or.inr (by omega)),hv.2.1⟩
  refine ⟨pv,⟨kt.trans sm.stable.keepR,fun z hz => hv.2.2 z (Or.inr hz),
    sm.reg .x2,sm.reg .x15,sm.reg .x22,sm.reg .x24⟩,rfl,?_⟩
  exact (congrArg GradedParent.C2.T.Rows.narrowStore hv.1).trans (seven_children ok i st)

end C20B
