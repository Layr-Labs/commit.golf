import CommitGolfCandidate.C20E.RecordState
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

set_option maxHeartbeats 3000000

def clear18 : List Instr :=
  [.LD .x1 .x12 24,.SLLI .x1 .x1 18,.SRLI .x1 .x1 18,.SD .x12 .x1 24]

theorem capMask (o : Oracle) {s : MachineState} {a : Nat} (pc : At 5287 s)
    (dst : s.getReg .x12 = bv a) (al : a%8=0) (hi : a+32 ≤ 32768) :
    ∃ t, Reach o s t [] ∧ At 5291 t ∧ nw t a 4 = nw s a 4 % 2^238 ∧
      (∀ q, q ≠ .x1 → t.getReg q = s.getReg q) ∧
      (∀ b, b%8=0 → b+8 ≤ W64 → b ≠ a+24 → t.getMem (bv b) = s.getMem (bv b)) := by
  have ok : linearOK s clear18 := by sym [clear18,dst]
  obtain ⟨r,a'⟩ := straight (o := o) pc (show covers 5287 clear18 = true by decide +kernel) ok
  let t := seq s clear18
  have mem (b : Nat) (bl : b%8=0) (bh : b+8 ≤ W64) (ne : b ≠ a+24) :
      t.getMem (bv b) = s.getMem (bv b) := by unfold t; sym [clear18,dst]
  refine ⟨t,r,a',?_,?_,mem⟩
  · have w : t.getMem (bv (a+24)) = (s.getMem (bv (a+24)) <<< (18 : Nat)) >>> (18 : Nat) := by
      unfold t;sym [clear18,dst]
    rw [nw_four,nw_four,w,mask_toNat _ _ (by decide : 18 < 64),
      show (238:Nat)=192+46 from rfl,mask_combine _ _ _ _ _ (s.getMem _).isLt
        (s.getMem _).isLt (s.getMem _).isLt,mem _ al (by omega) (by omega),
      mem _ (by omega) (by omega) (by omega),mem _ (by omega) (by omega) (by omega)]
  · intro q h;have e := Ne.symm h;unfold t;sym [clear18,h,e]

structure CapRegs (s : MachineState) (n : Nat) : Prop where
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = bv 4294971392
  x9 : s.getReg .x9 = bv 16384
  x11 : s.getReg .x11 = 64
  x13 : s.getReg .x13 = 0
  x26 : s.getReg .x26 = bv n

def setupCap : List Instr := [.SLLI .x1 .x26 5,.ADD .x12 .x9 .x1,.ADD .x10 .x12 .x1]

theorem capWrite (o : Oracle) {s : MachineState} {n : Nat} (pc : At 5283 s)
    (g : CapRegs s n) (hi : n < 256) :
    ∃ t L, Reach o s t L ∧ At 5291 t ∧ CapRegs t n ∧
      nw t (addr n) 4 = (o.compression (cin s (addr (2*n)))).toNat % 2^238 ∧
      ∀ a, a%8=0 → a+8 ≤ W64 → (a+8 ≤ addr n ∨ addr n+32 ≤ a) →
        t.getMem (bv a) = s.getMem (bv a) := by
  have ok : linearOK s setupCap := by sym [setupCap]
  obtain ⟨r,a⟩ := straight (o := o) pc (show covers 5283 setupCap = true by decide +kernel) ok
  let u := seq s setupCap
  have sh : bv n <<< (5 : Nat) = bv (n*32) := bv_shl 5 (by norm_num;omega)
  have x12 : u.getReg .x12 = bv (addr n) := by
    unfold u;sym [setupCap,g.x26,g.x9,sh];congr 1;unfold addr;omega
  have x10 : u.getReg .x10 = bv (addr (2*n)) := by
    unfold u;sym [setupCap,g.x26,g.x9,sh];congr 1;unfold addr;omega
  have al : addr n%8=0 := by unfold addr;omega
  have lim : addr n+32 ≤ 32768 := by unfold addr;omega
  obtain ⟨v,r',a',G,e,M⟩ := compress_run (o := o) (show At 5286 u from a)
    (by decide +kernel) g.x5 g.x13 g.x11 x10 x12 (by unfold addr;omega) al (by unfold addr;omega) (by omega)
  obtain ⟨t,rt,at',val,F,T⟩ := capMask o a' ((G _).trans x12) al lim
  refine ⟨t,_,(r.trans r').trans rt,at',⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [F _ (by decide),G];exact g.x5
  · rw [F _ (by decide),G];exact g.x8
  · rw [F _ (by decide),G];exact g.x9
  · rw [F _ (by decide),G];exact g.x11
  · rw [F _ (by decide),G];exact g.x13
  · rw [F _ (by decide),G];exact g.x26
  · rw [val,e,cin_of_mem (show u.mem=s.mem from rfl)]
  · intro b bl bh out
    exact (T _ bl bh (by omega)).trans (M b bl bh out)

end C20E
