import CommitGolfCandidate.C20Q.Levels
import CommitGolfCandidate.C20E.Honest
namespace C20Q
open C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 1600000

def Unchanged (q : Reg) : Prop := Kept q ∧ q ≠ .x11 ∧ q ≠ .x13 ∧ q ≠ .x19

structure RecordPost (s t : MachineState) (i : Index) (v A Q : Nat) (fs : Fields)
    (heap : Nat → Digest) : Prop where
  pc : At 5183 t
  x19 : t.getReg .x19 = bv i.val
  x26 : t.getReg .x26 = bv 128
  x15 : t.getReg .x15 = bv (A+392)
  x22 : t.getReg .x22 = bv (8*((Q+572)/64))
  x23 : t.getReg .x23 = bv ((Q+572)%64)
  dec : Decoder t (A+392) (Q+572) fs
  group : nw t 128 4 = (heap (c4Group i)).toNat
  pad : PadOK t
  regs : ∀ q, Unchanged q → t.getReg q = s.getReg q
  mem : ∀ a, a%8=0 → a+8 ≤ W64 → 336 ≤ a → (a+8 ≤ 4096 ∨ 4304 ≤ a) → (a+8 ≤ v ∨ v+256 ≤ a) →
    t.getMem (bv a) = s.getMem (bv a)

theorem widths_path (f : Nat → Digest) (i : Index) :
    widths (· / 64) (pathFields f i) = 47 ∧ widths (· % 64) (pathFields f i) = 572 := by
  simp only [pathFields,widths,List.map_map,Function.comp_def,sibling]
  decide +kernel

theorem record (o : Oracle) (m : Message) (z : CompleteSaltTape120) (i : Index)
    {s : MachineState} {X v A Q : Nat} {fs : Fields} (pc : At 4396 s)
    (r18 : s.getReg .x18 = bv X) (r14 : s.getReg .x14 = bv v) (r15 : s.getReg .x15 = bv A)
    (r22 : s.getReg .x22 = bv (8*(Q/64))) (r23 : s.getReg .x23 = bv (Q%64))
    (r5 : s.getReg .x5 = 0) (mI : s.getMem (bv X) = bv i.val)
    (alX : X%8=0) (hX : X+8 ≤ 68719476736)
    (alv : v%8=0) (lov : 4304 ≤ v) (hv : v+256 ≤ proofBase)
    (Ev : ∀ k, k < 32 → (s.getMem (bv (v+8*k))).toNat = (m i).toNat / 2^(64*k) % 2^64)
    (decode : Decoder s A Q
      (GradedParent.P93.positionFields93 (gradedHeap o.compression (honestTape o m z)) i (z i) ++ fs)) :
    ∃ t L, Reach o s t L ∧ RecordPost s t i v A Q fs
      (gradedHeap o.compression (honestTape o m z)) := by
  let d := honestTape o m z
  let f := gradedHeap o.compression d
  have dec : Decoder s A Q ((128,(z i).setWidth 256)::(pathFields f i ++ fs)) := decode
  have low := dec.low
  have qsep := dec.sep
  have qlim := dec.lim
  obtain ⟨u,L,P,R,pc',a,b,c,pin,dig,r19,r26,x15,x22,x23,x11,x13,G,M⟩ :=
    prologue_run (o := o) pc r18 r14 r15 r22 r23 r5 mI i.isLt alX hX alv lov
      (by unfold proofBase at hv;omega) dec.align (by omega) (by omega)
  rw [dec.salt] at pin
  have value : nw u (slot i 0) 4 = (f (nodeAt i.val 0)).toNat := by
    have eq := (leaf_of_prologue (o := o) i (m i) (z i).toNat (z i).isLt Ev alv
      (by unfold proofBase at hv;omega) a b c pin dig).2
    rw [BitVec.ofNat_toNat] at eq
    rw [show nodeAt i.val 0 = LENGTH+i.val by unfold nodeAt;rw [Nat.pow_zero,Nat.div_one];rfl]
    change _ = (gradedHeap o.compression d (LENGTH+i.val)).toNat
    rw [gradedHeap_leaf];exact eq
  have start : Path f i 0 4436 (A+16) Q (pathFields f i ++ fs) u := by
    refine ⟨pc',r19,r26,x15,x22,x23,?_,x11,x13,by simp,?_,value⟩
    · rw [G] <;> first | decide | exact r5
    · exact dec.tail.move fun j h l r => M j h l (by unfold proofBase at r;omega) (by unfold proofBase at r;omega) (.inr (by omega))
  obtain ⟨t,L',R',frame,path⟩ := all_levels o d i start
  have w := widths_path f i
  change Path f i 15 5183 (A+16+8*widths (· / 64) (pathFields f i)) (Q+widths (· % 64) (pathFields f i)) fs t at path
  rw [w.1,w.2,show A+16+8*47=A+392 by omega] at path
  refine ⟨t,_,R.trans R',path.pc,path.x19,path.x26,path.x15,path.x22,path.x23,path.decode,
    path.value,path.pad (by decide),?_,?_⟩
  · rintro q ⟨kept,h11,h13,h19⟩
    rw [frame.reg _ kept]
    obtain ⟨h1,h2,h3,h4,h10,h12,h15,_,_,h26,_⟩ := kept
    exact G q h1 h2 h3 h4 h10 h11 h12 h13 h15 h19 h26
  · intro j al l r scr h
    exact (frame.mem j al l (by omega)).trans (M j al l r scr h)

end C20Q
