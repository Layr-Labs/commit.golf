import CommitGolfCandidate.C19B.OpenScanT

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Exact computation of both stream bases and the reported proof length by
the length block in words 4374 through 4395. -/
open CommitGolf.C18

def lengths : List Instr := [
  .SLLI .x1 .x16 4, .ADD .x1 .x1 .x26, .SLLI .x2 .x1 1,
  .ADD .x1 .x1 .x2, .SLLI .x1 .x1 3,
  .ADD .x22 .x15 .x1,
  .ADDI .x2 .x0 609, .MUL .x2 .x16 .x2, .ADDI .x3 .x0 46,
  .MUL .x3 .x26 .x3, .ADD .x2 .x2 .x3, .SLLI .x3 .x27 3, .SUB .x3 .x3 .x27,
  .SUB .x2 .x2 .x3, .ADDI .x2 .x2 7,
  .SRLI .x2 .x2 3, .ADD .x25 .x1 .x2, .ADDI .x23 .x0 0,
  .ADDI .x24 .x0 0, .ADDI .x5 .x0 0, .LUI .x28 131072,
  .ADD .x28 .x9 .x28]
theorem lengths_code : covers 4374 lengths = true := by decide +kernel


theorem mulA (k f : Nat) :
    (((w k <<< (4 : Nat)) + w f) + (((w k <<< (4 : Nat)) + w f) <<< (1 : Nat))) <<< (3 : Nat) =
      w (384*k+24*f) := by
  have hsh4 : ∀ a : BitVec 64, a <<< (4 : Nat) = a * w 16 := fun a => by
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, two_pow_64, Nat.shiftLeft_eq]
  have hsh1 : ∀ a : BitVec 64, a <<< (1 : Nat) = a * w 2 := fun a => by
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, two_pow_64, Nat.shiftLeft_eq]
  have hsh3 : ∀ a : BitVec 64, a <<< (3 : Nat) = a * w 8 := fun a => by
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, two_pow_64, Nat.shiftLeft_eq]
  rw [hsh3 _, hsh1 _, hsh4 _]
  unfold w
  simp only [BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]
  congr 1; omega

theorem div8 (t : Nat) (h : t < 18446744073709551616) :
    w t >>> (3 : Nat) = w (t/8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,two_pow_64,Nat.shiftRight_eq_div_pow]
  omega

theorem mulB (k f l : Nat) (lim : k ≤ 16777216) (cap : Caps f l) :
    (w k * w 609 + w f * w 46 - ((w l <<< (3 : Nat)) - w l) + w 7) >>> (3 : Nat) =
      w ((tailBits k f l + 7)/8) := by
  obtain ⟨a,b,_⟩ := cap
  have h8 : (w l <<< (3 : Nat)) - w l = w l * w 7 := by
    rw [show w l <<< (3 : Nat) = w l * w 8 by
      apply BitVec.eq_of_toNat_eq
      simp only [w, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, two_pow_64, Nat.shiftLeft_eq]]
    rw [show w 8 = w 7 + 1#64 from rfl, BitVec.mul_add, BitVec.mul_one, BitVec.add_sub_cancel]
  have h : w k * w 609 + w f * w 46 - ((w l <<< (3 : Nat)) - w l) + w 7 = w (tailBits k f l + 7) := by
    rw [h8]
    unfold w tailBits
    rw [BitVec.ofNat_mul_ofNat,BitVec.ofNat_mul_ofNat,BitVec.ofNat_mul_ofNat,
      BitVec.ofNat_add_ofNat,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
      BitVec.ofNat_add_ofNat,Nat.mul_comm k,Nat.mul_comm f,Nat.mul_comm l]
  rw [h,div8 _ (by unfold tailBits; omega)]

def origin (k f : Nat) := 34359738368 + (384*k+24*f)

/-- The record loop's state. `e` is the value of `x16`: the batch size when the
lengths are computed, then the end of the index buffer inside the loop. -/
structure LiveAt (e k f l j : Nat) (s : MachineState) : Prop where
  loaded : Loaded s k
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 4311744512
  left : s.getReg .x16 = w e
  index : s.getReg .x18 = w (17179869184+8*j)
  begin : s.getReg .x20 = 8192
  endPtr : s.getReg .x21 = w (8192+2*f)
  len : s.getReg .x25 = w (wire k f l)
  pairs : s.getReg .x28 = 4848615424
  fast : s.getReg .x15 = w (34359738368+384*j)
  slow : s.getReg .x22 = w (origin k f+8*(609*j/64))
  bit : s.getReg .x23 = w ((609*j)%64)

abbrev Live (k f l j : Nat) (s : MachineState) : Prop := LiveAt (17179869184+8*k) k f l j s

theorem length_block {s : MachineState} {k f l : Nat} {g : List Nat}
    (pc : At 4374 s) (h : Scan k g f l s) (cap : Caps f l) (lim : k ≤ 16777216) :
    Seg s 28 0 (fun v => At 4396 v ∧ LiveAt k k f l 0 v) := by
  have ok : linearOK s lengths := by
    simp only [lengths,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  let x := (((s.getReg .x16 <<< (4 : Nat)) + s.getReg .x26) +
    (((s.getReg .x16 <<< (4 : Nat)) + s.getReg .x26) <<< (1 : Nat))) <<< (3 : Nat)
  let y := (s.getReg .x16 * w 609 + s.getReg .x26 * w 46 - ((s.getReg .x27 <<< (3 : Nat)) - s.getReg .x27) + w 7) >>> (3 : Nat)
  have hx : x = w (384*k+24*f) := by unfold x; rw [h.size,h.count,mulA]
  have hy : y = w ((tailBits k f l+7)/8) := by
    unfold y; rw [h.size,h.count,h.lower,mulB _ _ _ lim cap]
  have len : x + y = w (wire k f l) := by rw [hx,hy]; exact BitVec.ofNat_add_ofNat _ _
  have start : s.getReg .x15 + x = w (origin k f) := by
    rw [h.out,hx]; exact BitVec.ofNat_add_ofNat 34359738368 _
  have pairs : s.getReg .x9 + w 536870912 = 4848615424 := by rw [h.trap]; rfl
  apply (straight pc lengths_code ok).imp
  rintro _ ⟨a,rfl⟩
  exact ⟨a,h.loaded,rfl,h.trap,h.size,h.start,h.begin,h.endPtr,len,pairs,h.out,start,rfl⟩

/-- The fixed part of the prefix: the mark loop (two flags per index) and the derived flags. -/
theorem to_scan (d : TD) (p : Positions) (pos : 0 < p.card) :
    Seg (init d p) (130 + 7*p.card) 0
      (fun v => At 144 v ∧ Base p.card v ∧ ∃ g, g.length ≤ p.card ∧ WMarks v g) := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  exact marked d p pos lim

/-- The scan and the length block. The frontier counts are fixed by the marking. The scan costs
three cycles per frontier node, one more per counted node, and three per marked height-1 node,
of which there are at most as many as groups. -/
theorem to_record {s : MachineState} {k : Nat} {gs : List Nat} (pc : At 144 s) (base : Base k s)
    (marks : WMarks s gs) (lim : k ≤ 16777216) :
    ∃ f l m, Caps f l ∧ m ≤ gs.length ∧
      Seg s (1280 + 3*m + (3*f + l)) 0 (fun v => At 4396 v ∧ LiveAt k k f l 0 v) := by
  refine ⟨_,_,mk gs 1 7,scan_caps gs,mk_top gs,?_⟩
  have e : ∀ y x, 1280 + y + x = 1252 + y + x + 28 := by intro y x; omega
  rw [e]
  refine (scannedT pc base marks lim).bind (a := 28) (b := 0) ?_
  rintro n ⟨pn,h⟩
  exact length_block pn h (scan_caps gs) lim

end C19B.Op
