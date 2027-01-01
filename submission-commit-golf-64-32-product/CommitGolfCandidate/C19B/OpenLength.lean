import CommitGolfCandidate.C19B.OpenScanT

namespace C19B.Op
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-! Exact computation of both stream bases and the reported proof length by
words 2976 through 2998; the two earlier words were padding. Keep 8*k in x16 for the record loop and subtract
the whole-byte leaf discount after rounding the bit count. -/
open CommitGolf.C18

def lengths : List Instr := [
  .SLLI .x1 .x16 4, .ADD .x1 .x1 .x26, .SLLI .x2 .x1 1,
  .ADD .x1 .x1 .x2, .ADD .x1 .x1 .x16, .SLLI .x1 .x1 3,
  .ADD .x22 .x15 .x1,
  .ADD .x2 .x2 .x16, .SLLI .x16 .x16 3, .SUB .x2 .x2 .x16,
  .SLLI .x3 .x2 1, .ADD .x3 .x3 .x2, .SLLI .x3 .x3 3, .SUB .x2 .x3 .x2, .ADDI .x2 .x2 7,
  .SRLI .x2 .x2 3, .SUB .x2 .x2 .x27, .ADD .x25 .x1 .x2, .ADDI .x23 .x0 0,
  .ADDI .x24 .x0 0, .ADDI .x5 .x0 0, .LUI .x28 131072,
  .ADD .x28 .x9 .x28]
theorem lengths_code : covers 2976 lengths = true := by decide +kernel


theorem mulA (k f : Nat) :
    (((w k <<< (4 : Nat)) + w f) + (((w k <<< (4 : Nat)) + w f) <<< (1 : Nat)) + w k) <<< (3 : Nat) =
      w (392*k+24*f) := by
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

/-- The fast stream already left 2*(16*k+f) in x2. Subtracting 7*k lets one
multiply by 23 compute both coefficients of the bit count. -/
theorem tailProduct (k f : Nat) (lim : k ≤ 16777216) (cnt : f ≤ 256) :
    ((((w k <<< (4 : Nat)) + w f) <<< (1 : Nat)) + w k - (w k <<< (3 : Nat))) * w 23 =
      w k * w 575 + w f * w 46 := by
  unfold w
  simp only [BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 from rfl,
    show BitVec.twoPow 64 1 = BitVec.ofNat 64 2 from rfl,
    show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 from rfl,
    BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat]
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega), BitVec.ofNat_mul_ofNat]
  congr 1; omega

theorem div8 (t : Nat) (h : t < 18446744073709551616) :
    w t >>> (3 : Nat) = w (t/8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,two_pow_64,Nat.shiftRight_eq_div_pow]
  omega

theorem mulB (k f l : Nat) (lim : k ≤ 16777216) (cap : Caps f l) :
    ((w k * w 575 + w f * w 46 + w 7) >>> (3 : Nat)) - w l =
      w ((tailBits k f l + 7)/8) := by
  obtain ⟨a,b,_⟩ := cap
  have h : w k * w 575 + w f * w 46 + w 7 = w (575*k + 46*f + 7) := by
    unfold w
    rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_mul_ofNat,
      BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,Nat.mul_comm k,Nat.mul_comm f]
  rw [h,div8 _ (by omega)]
  unfold w tailBits
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
  congr 1; omega

theorem lengthIndex {s : MachineState} {k : Nat} (size : s.getReg .x16 = w k) :
    (seq s lengths).getReg .x16 = w (8*k) := by
  change (s.getReg .x16 <<< (3 : Nat)) = _
  rw [size,BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 3 = w 8 from rfl]
  unfold w
  rw [BitVec.ofNat_mul_ofNat, Nat.mul_comm]

def origin (k f : Nat) := 34359738368 + (392*k+24*f)

/-- After the lengths block x16 holds the index buffer size in bytes and x28
holds the pair base. Setup replaces these by the end pointer and a loop constant. -/
structure LiveAt (e k f l j : Nat) (s : MachineState) (pairVal : Word := 9223372036854775976) : Prop where
  loaded : Loaded s k
  tag : s.getReg .x5 = 0
  trap : s.getReg .x9 = 4311744512
  left : s.getReg .x16 = w e
  index : s.getReg .x18 = w (17179869184+8*j)
  begin : s.getReg .x20 = 8192
  endPtr : s.getReg .x21 = w (8192+2*f)
  len : s.getReg .x25 = w (wire k f l)
  pairs : s.getReg .x28 = pairVal
  fast : s.getReg .x15 = w (34359738368+392*j)
  slow : s.getReg .x22 = w (origin k f+8*(575*j/64))
  bit : s.getReg .x23 = w ((575*j)%64)

abbrev Live (k f l j : Nat) (s : MachineState) : Prop := LiveAt (17179869184+8*k) k f l j s

theorem length_block {s : MachineState} {k f l : Nat} {g : List Nat}
    (pc : At 2976 s) (h : Scan k g f l s) (cap : Caps f l) (lim : k ≤ 16777216) :
    Seg s 23 0 (fun v => At 2999 v ∧ LiveAt (8*k) k f l 0 v 4848615424) := by
  have ok : linearOK s lengths := by
    simp only [lengths,linearOK,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
      instructionCycles,↓reduceIte,pcPut]; simp
  let x := (((s.getReg .x16 <<< (4 : Nat)) + s.getReg .x26) +
    (((s.getReg .x16 <<< (4 : Nat)) + s.getReg .x26) <<< (1 : Nat)) + s.getReg .x16) <<< (3 : Nat)
  let a := (((s.getReg .x16 <<< (4 : Nat)) + s.getReg .x26) <<< (1 : Nat)) +
    s.getReg .x16 - (s.getReg .x16 <<< (3 : Nat))
  let y := ((((a <<< (1 : Nat)) + a) <<< (3 : Nat)) - a + w 7) >>> (3 : Nat) - s.getReg .x27
  have hx : x = w (392*k+24*f) := by unfold x; rw [h.size,h.count,mulA]
  have prod : (((a <<< (1 : Nat)) + a) <<< (3 : Nat)) - a = w k * w 575 + w f * w 46 := by
    calc
      _ = a * w 23 := by
        simp only [BitVec.shiftLeft_eq_mul_twoPow,
          show BitVec.twoPow 64 1 = w 2 from rfl, show BitVec.twoPow 64 3 = w 8 from rfl]
        simp only [w]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
      _ = _ := by unfold a; rw [h.size,h.count,tailProduct _ _ lim cap.count]
  have hy : y = w ((tailBits k f l+7)/8) := by
    unfold y; rw [prod,h.lower,mulB _ _ _ lim cap]
  have len : x + y = w (wire k f l) := by rw [hx,hy]; exact BitVec.ofNat_add_ofNat _ _
  have start : s.getReg .x15 + x = w (origin k f) := by
    rw [h.out,hx]; exact BitVec.ofNat_add_ofNat 34359738368 _
  have pairs : s.getReg .x9 + w 536870912 = 4848615424 := by rw [h.trap]; rfl
  apply (straight pc lengths_code ok).imp
  rintro _ ⟨a,rfl⟩
  exact ⟨a,h.loaded,rfl,h.trap,lengthIndex h.size,h.start,h.begin,h.endPtr,len,pairs,h.out,start,rfl⟩

/-- The fixed part of the prefix: the mark loop (two flags per index) and the derived flags. -/
theorem to_scan (d : TD) (p : Positions) (pos : 0 < p.card) :
    Seg (init d p) (130 + 7*p.card) 0
      (fun v => At 144 v ∧ Base p.card v ∧ ∃ g, g.length ≤ p.card ∧ WMarks v g) := by
  have lim : p.card ≤ 16777216 := by
    change p.card ≤ LENGTH; simpa [Index] using Finset.card_le_univ p
  exact marked d p pos lim

/-- The scan and the length block. The frontier counts are fixed by the marking. The scan costs
one cycle per frontier node, four more per node below ID 256, and five per marked height-1 node,
of which there are at most as many as groups. -/
theorem to_record {s : MachineState} {k : Nat} {gs : List Nat} (pc : At 144 s) (base : Base k s)
    (marks : WMarks s gs) (lim : k ≤ 16777216) :
    ∃ f l m, Caps f l ∧ m ≤ gs.length ∧
      SegLe s (1166 + 5*m + (f + 4*(f-l))) 0 (fun v => At 2999 v ∧ LiveAt (8*k) k f l 0 v 4848615424) := by
  refine ⟨_,_,mk gs 1 7,scan_caps gs,mk_top gs,?_⟩
  have e : ∀ y x, 1166 + y + x = 1143 + y + x + 23 := by intro y x; omega
  rw [e]
  refine (scannedT pc base marks lim).bind (a := 23) (b := 0) ?_
  rintro n ⟨pn,h⟩
  exact SegLe.ofSeg le_rfl (length_block pn h (scan_caps gs) lim)

end C19B.Op
