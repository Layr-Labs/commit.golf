import CommitGolfCandidate.C19B.OpenScanT

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

open CommitGolf.C18

def lengths : List Instr := [
  .ADDI .x1 .x0 416, .MUL .x1 .x16 .x1,
  .SLLI .x2 .x26 3, .SLLI .x3 .x26 4, .ADD .x2 .x2 .x3,
  .ADD .x1 .x1 .x2, .ADD .x22 .x15 .x1,
  .ADDI .x2 .x0 609, .MUL .x2 .x16 .x2, .ADDI .x3 .x0 46,
  .MUL .x3 .x26 .x3, .ADD .x2 .x2 .x3,
  .SLLI .x3 .x27 3, .SUB .x3 .x3 .x27,
  .SUB .x2 .x2 .x3, .ADDI .x2 .x2 7,
  .SRLI .x2 .x2 3, .ADD .x25 .x1 .x2, .ADDI .x23 .x0 0,
  .ADDI .x24 .x0 0, .ADDI .x5 .x0 0, .LUI .x28 131072,
  .ADD .x28 .x9 .x28]
theorem lengths_code : covers 4306 lengths = true := by decide +kernel

theorem sh24_small (f : Nat) (hf : f ≤ 1000) :
    ((w f) <<< (3 : Nat)) + ((w f) <<< (4 : Nat)) = w f * w 24 := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, two_pow_64]
  omega

theorem sh7_small (l : Nat) (hl : l ≤ 1000) :
    ((w l) <<< (3 : Nat)) - w l = w l * w 7 := by
  apply BitVec.eq_of_toNat_eq
  simp only [w, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, two_pow_64]
  omega

theorem mulA (k f : Nat) :
    w k * w 416 + w f * w 24 = w (416*k+24*f) := by
  unfold w
  rw [BitVec.ofNat_mul_ofNat,BitVec.ofNat_mul_ofNat,BitVec.ofNat_add_ofNat,
    Nat.mul_comm k,Nat.mul_comm f]

theorem div8 (t : Nat) (h : t < 18446744073709551616) :
    w t >>> (3 : Nat) = w (t/8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,two_pow_64,Nat.shiftRight_eq_div_pow]
  omega

theorem mulB (k f l : Nat) (lim : k ≤ 16777216) (cap : Caps f l) :
    (w k * w 609 + w f * w 46 - w l * w 7 + w 7) >>> (3 : Nat) =
      w ((tailBits k f l + 7)/8) := by
  obtain ⟨a,b,_⟩ := cap
  have h : w k * w 609 + w f * w 46 - w l * w 7 + w 7 = w (tailBits k f l + 7) := by
    unfold w tailBits
    rw [BitVec.ofNat_mul_ofNat,BitVec.ofNat_mul_ofNat,BitVec.ofNat_mul_ofNat,
      BitVec.ofNat_add_ofNat,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
      BitVec.ofNat_add_ofNat,Nat.mul_comm k,Nat.mul_comm f,Nat.mul_comm l]
  rw [h,div8 _ (by unfold tailBits; omega)]

def origin (k f : Nat) := 34359738368 + (416*k+24*f)

structure Live (k f l j : Nat) (s : MachineState) : Prop where
  loaded : Loaded s k
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 8589934592
  left : s.getReg .x16 = w (k-j)
  index : s.getReg .x18 = w (17179869184+8*j)
  begin : s.getReg .x20 = 8192
  endPtr : s.getReg .x21 = w (8192+2*f)
  len : s.getReg .x25 = w (wire k f l)
  pairs : s.getReg .x28 = 9126805504
  fast : s.getReg .x15 = w (34359738368+416*j)
  slow : s.getReg .x22 = w (origin k f+8*(609*j/64))
  bit : s.getReg .x23 = w ((609*j)%64)

theorem length_block {s : MachineState} {k f l : Nat} {g : List Nat}
    (pc : At 4306 s) (h : Scan k g f l s) (cap : Caps f l) (lim : k ≤ 16777216) :
    Seg s 32 0 (fun v => At 4329 v ∧ Live k f l 0 v) := by
  have ⟨hf, hl, _⟩ := cap
  have ok : linearOK s lengths := by
    simp only [lengths,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  let x := s.getReg .x16 * w 416 + ((s.getReg .x26 <<< (3 : Nat)) + (s.getReg .x26 <<< (4 : Nat)))
  let y := (s.getReg .x16 * w 609 + s.getReg .x26 * w 46 - ((s.getReg .x27 <<< (3 : Nat)) - s.getReg .x27) + w 7) >>> (3 : Nat)
  have hx : x = w (416*k+24*f) := by unfold x; rw [h.size,h.count,sh24_small f (by omega),mulA]
  have hy : y = w ((tailBits k f l+7)/8) := by
    unfold y; rw [h.size,h.count,h.lower,sh7_small l (by omega),mulB _ _ _ lim cap]
  have len : x + y = w (wire k f l) := by rw [hx,hy]; exact BitVec.ofNat_add_ofNat _ _
  have start : s.getReg .x15 + x = w (origin k f) := by
    rw [h.out,hx]; exact BitVec.ofNat_add_ofNat 34359738368 _
  have pairs : s.getReg .x9 + w 536870912 = 9126805504 := by rw [h.trap]; rfl
  apply (straight pc lengths_code ok).imp
  rintro _ ⟨a,rfl⟩
  exact ⟨a,h.loaded,rfl,h.trap,h.size,h.start,h.begin,h.endPtr,len,pairs,h.out,start,rfl⟩

theorem to_record (d : TD) (p : Positions) (pos : 0 < p.card) :
    Seg (init d p) (2857 + 22*p.card) 0
      (fun v => At 4329 v ∧ ∃ f l, Caps f l ∧ Live p.card f l 0 v) := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  rw [show 2857+22*p.card=2825+22*p.card+32 by omega]
  refine (prefix_runT d p pos).bind (a := 32) (b := 0) ?_
  rintro n ⟨pc,g,f,l,h,cap⟩
  exact (length_block pc h cap lim).imp (fun _ t => ⟨t.1,f,l,cap,t.2⟩)

end C19B.Op
