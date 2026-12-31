import CommitGolfCandidate.C20E.Root
import CommitGolfCandidate.C20C.CapInterface

namespace C20G
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent.C2
open GradedTwoPermutation.Sampling GradedTwoPermutation.Checker
open C20E (CapRegs addr)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open C20E (setupCap capMask)

/-- The exact public row for the two child digests at the compression call. -/
def row (o : Oracle) (s : MachineState) (n : Nat) : PublicRow :=
  .compression (cin s (addr (2*n))) (o.compression (cin s (addr (2*n))))

/-- Refine C20E.capWrite at its existential row cut, using the same setup and mask. -/
theorem write_row (o : Oracle) {s : MachineState} {n : Nat} (pc : At 5283 s)
    (g : CapRegs s n) (hi : n < 256) :
    ∃ t, Reach o s t [row o s n] ∧ At 5291 t ∧ CapRegs t n ∧
      nw t (addr n) 4 = maskW2 (o.compression (cin s (addr (2*n)))).toNat 46 ∧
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
  refine ⟨t,?_,at',⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have run := (r.trans r').trans rt
    rw [cin_of_mem (show u.mem=s.mem from rfl)] at run
    exact run
  · rw [F _ (by decide),G];exact g.x5
  · rw [F _ (by decide),G];exact g.x8
  · rw [F _ (by decide),G];exact g.x9
  · rw [F _ (by decide),G];exact g.x11
  · rw [F _ (by decide),G];exact g.x13
  · rw [F _ (by decide),G];exact g.x26
  · rw [val,e,cin_of_mem (show u.mem=s.mem from rfl)]
  · intro b bl bh out
    exact (T _ bl bh (by omega)).trans (M b bl bh out)

end C20G
