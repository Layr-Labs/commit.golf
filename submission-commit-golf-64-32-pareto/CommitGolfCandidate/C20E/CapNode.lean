import CommitGolfCandidate.C20E.RecordState
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def clear18 : List Instr :=
  [.LD .x1 .x12 16,.SLLI .x1 .x1 18,.SRLI .x1 .x1 18,.SD .x12 .x1 16]

theorem capMask (o : Oracle) {s : MachineState} {a : Nat} (pc : At 5287 s)
    (dst : s.getReg .x12 = bv a) (al : a%8=0) (hi : a+32 ≤ 32768) :
    ∃ t, Reach o s t [] ∧ At 5291 t ∧ nw t a 4 = maskW2 (nw s a 4) 46 ∧
      (∀ q, q ≠ .x1 → t.getReg q = s.getReg q) ∧
      (∀ b, b%8=0 → b+8 ≤ W64 → b ≠ a+16 → t.getMem (bv b) = s.getMem (bv b)) := by
  have ok : linearOK s clear18 := by sym [clear18,dst]
  obtain ⟨r,a'⟩ := straight (o := o) pc (show covers 5287 clear18 = true by decide +kernel) ok
  let t := seq s clear18
  have mem (b : Nat) (bl : b%8=0) (bh : b+8 ≤ W64) (ne : b ≠ a+16) :
      t.getMem (bv b) = s.getMem (bv b) := by unfold t; sym [clear18,dst]
  refine ⟨t,r,a',?_,?_,mem⟩
  · have w : t.getMem (bv (a+16)) = (s.getMem (bv (a+16)) <<< (18 : Nat)) >>> (18 : Nat) := by
      unfold t;sym [clear18,dst]
    rw [nw_four,nw_four,w,mask_toNat _ _ (by decide : 18 < 64),
      show (64-18:Nat)=46 from rfl,
      mem _ al (by omega) (by omega),
      mem _ (by omega) (by omega) (by omega),mem _ (by omega) (by omega) (by omega),
      maskW2_combine _ _ _ _ _ (s.getMem _).isLt (s.getMem _).isLt (s.getMem _).isLt (s.getMem _).isLt (by decide)]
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

private theorem bv_add_eq (a b c : Nat) (ha : a < 2^64) (hb : b < 2^64) (hc : c < 2^64) (h : a + b = c) :
    bv a + bv b = bv c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_toNat ha, bv_toNat hb, bv_toNat hc]
  omega

private theorem copyInPair (o : Oracle) {s : MachineState} {p src d : Nat}
    (pc : At p s) (cov : covers p [.LD .x1 .x10 (BitVec.ofNat 12 d), .SD .x0 .x1 (BitVec.ofNat 12 d)] = true)
    (hx10 : s.getReg .x10 = bv src)
    (hsrc_al : src % 8 = 0) (hd_al : d % 8 = 0)
    (hd_lo : d < 2048) (hsrc_hi : src + d + 8 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p + 2) t ∧
      t.getMem (bv d) = s.getMem (bv (src + d)) ∧
      (∀ q, q ≠ .x1 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ d → t.getMem (bv a) = s.getMem (bv a)) := by
  have sed : ((BitVec.ofNat 12 d).signExtend 64) = bv d := by
    have := se12 d (by omega); exact this
  have hx0 : s.getReg .x0 = bv 0 := rfl
  have h1 : s.getReg .x10 + bv d = bv (src + d) := by
    rw [hx10]; exact bv_add_eq src d (src + d) (by omega) (by omega) (by omega) rfl
  have h2 : s.getReg .x0 + bv d = bv d := by
    rw [hx0]; exact bv_add_eq 0 d d (by decide) (by omega) (by omega) (by omega)
  have av1 : accessValid (bv (src + d)) 8 = true := accessValid_bv (by omega) (by omega)
  have av2 : accessValid (bv d) 8 = true := accessValid_bv (by omega) (by omega)
  have ok : linearOK s [.LD .x1 .x10 (BitVec.ofNat 12 d), .SD .x0 .x1 (BitVec.ofNat 12 d)] := by
    sym [sed, hx0, hx10, h1, h2, Nat.zero_add, av1, av2]
  obtain ⟨r, a⟩ := straight (o := o) pc cov ok
  let t := seq s [.LD .x1 .x10 (BitVec.ofNat 12 d), .SD .x0 .x1 (BitVec.ofNat 12 d)]
  refine ⟨t, r, a, ?_, ?_, ?_⟩
  · unfold t; sym [sed, hx0, hx10, h1, h2, Nat.zero_add]
  · intro q hq; have hq' := Ne.symm hq; unfold t; sym [hq, hq']
  · intro a al ah ne; unfold t; sym [sed, hx0, hx10, h1, h2, Nat.zero_add]

private theorem copyOutPair (o : Oracle) {s : MachineState} {p dst off : Nat}
    (pc : At p s) (cov : covers p [.LD .x1 .x0 (BitVec.ofNat 12 (128 + off)), .SD .x12 .x1 (BitVec.ofNat 12 off)] = true)
    (hx12 : s.getReg .x12 = bv dst)
    (hdst_al : dst % 8 = 0) (ho_al : off % 8 = 0)
    (ho_lo : off < 64) (hdst_hi : dst + off + 8 ≤ 68719476736) :
    ∃ t, Reach o s t [] ∧ At (p + 2) t ∧
      t.getMem (bv (dst + off)) = s.getMem (bv (128 + off)) ∧
      (∀ q, q ≠ .x1 → t.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ dst + off → t.getMem (bv a) = s.getMem (bv a)) := by
  have se1 : ((BitVec.ofNat 12 (128 + off)).signExtend 64) = bv (128 + off) := by
    have := se12 (128 + off) (by omega); exact this
  have se2 : ((BitVec.ofNat 12 off).signExtend 64) = bv off := by
    have := se12 off (by omega); exact this
  have hx0 : s.getReg .x0 = bv 0 := rfl
  have h1 : s.getReg .x0 + bv (128 + off) = bv (128 + off) := by
    rw [hx0]; exact bv_add_eq 0 (128 + off) (128 + off) (by decide) (by omega) (by omega) (by omega)
  have h2 : s.getReg .x12 + bv off = bv (dst + off) := by
    rw [hx12]; exact bv_add_eq dst off (dst + off) (by omega) (by omega) (by omega) rfl
  have av1 : accessValid (bv (128 + off)) 8 = true := accessValid_bv (by omega) (by omega)
  have av2 : accessValid (bv (dst + off)) 8 = true := accessValid_bv (by omega) (by omega)
  have ok : linearOK s [.LD .x1 .x0 (BitVec.ofNat 12 (128 + off)), .SD .x12 .x1 (BitVec.ofNat 12 off)] := by
    sym [se1, se2, hx0, hx12, h1, h2, Nat.zero_add, av1, av2]
  obtain ⟨r, a⟩ := straight (o := o) pc cov ok
  let t := seq s [.LD .x1 .x0 (BitVec.ofNat 12 (128 + off)), .SD .x12 .x1 (BitVec.ofNat 12 off)]
  refine ⟨t, r, a, ?_, ?_, ?_⟩
  · unfold t; sym [se1, se2, hx0, hx12, h1, h2, Nat.zero_add]
  · intro q hq; have hq' := Ne.symm hq; unfold t; sym [hq, hq']
  · intro a al ah ne; unfold t; sym [se1, se2, hx0, hx12, h1, h2, Nat.zero_add]

theorem copyInA_run (o : Oracle) {s : MachineState} {n : Nat} (pc : At 14289 s)
    (g : CapRegs s n) (lo : 256 ≤ n) (hi : n < 512) :
    ∃ u, Reach o s u [] ∧ At 14307 u ∧
      nw u 0 4 = nw s (addr (2 * n)) 4 ∧
      nw u 32 4 = nw s (addr (2 * n + 1)) 4 ∧
      (∀ q, q ≠ .x1 → q ≠ .x10 → u.getReg q = s.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → 64 ≤ a → u.getMem (bv a) = s.getMem (bv a)) := by
  have sh6 : bv n <<< (6 : Nat) = bv (n * 64) := bv_shl 6 (by norm_num; omega)
  have x10a : bv 16384 + bv (n * 64) = bv (addr (2 * n)) :=
    bv_add_eq 16384 (n * 64) (addr (2 * n)) (by decide) (by omega) (by unfold addr; omega) (by unfold addr; omega)
  let s0i : List Instr := [.SLLI .x1 .x26 6, .ADD .x10 .x9 .x1]
  have ok0 : linearOK s s0i := by sym [s0i]
  obtain ⟨r0, a0⟩ := straight (o := o) pc (show covers 14289 s0i = true by decide +kernel) ok0
  let s0 := seq s s0i
  have s0x10 : s0.getReg .x10 = bv (addr (2 * n)) := by
    unfold s0; sym [s0i, g.x26, g.x9, sh6, x10a]
  have s0reg : ∀ q, q ≠ .x1 → q ≠ .x10 → s0.getReg q = s.getReg q := by
    intro q h1 h10; have h1' := Ne.symm h1; have h10' := Ne.symm h10; unfold s0; sym [s0i, h1, h10, h1', h10']
  have s0mem : ∀ a, s0.getMem a = s.getMem a := fun _ => rfl
  have sal : addr (2 * n) % 8 = 0 := by unfold addr; omega
  have shi : addr (2 * n) + 64 ≤ 68719476736 := by unfold addr; omega
  obtain ⟨s1, r1, a1, m0, g1, f1⟩ := copyInPair o (p := 14291) (d := 0) a0 (by decide +kernel) s0x10 sal (by decide) (by decide) (by omega)
  obtain ⟨s2, r2, a2, m8, g2, f2⟩ := copyInPair o (p := 14293) (d := 8) a1 (by decide +kernel) ((g1 .x10 (by decide)).trans s0x10) sal (by decide) (by decide) (by omega)
  obtain ⟨s3, r3, a3, m16, g3, f3⟩ := copyInPair o (p := 14295) (d := 16) a2 (by decide +kernel) ((g2 .x10 (by decide)).trans ((g1 .x10 (by decide)).trans s0x10)) sal (by decide) (by decide) (by omega)
  obtain ⟨s4, r4, a4, m24, g4, f4⟩ := copyInPair o (p := 14297) (d := 24) a3 (by decide +kernel) ((g3 .x10 (by decide)).trans ((g2 .x10 (by decide)).trans ((g1 .x10 (by decide)).trans s0x10))) sal (by decide) (by decide) (by omega)
  obtain ⟨s5, r5, a5, m32, g5, f5⟩ := copyInPair o (p := 14299) (d := 32) a4 (by decide +kernel) ((g4 .x10 (by decide)).trans ((g3 .x10 (by decide)).trans ((g2 .x10 (by decide)).trans ((g1 .x10 (by decide)).trans s0x10)))) sal (by decide) (by decide) (by omega)
  obtain ⟨s6, r6, a6, m40, g6, f6⟩ := copyInPair o (p := 14301) (d := 40) a5 (by decide +kernel) ((g5 .x10 (by decide)).trans ((g4 .x10 (by decide)).trans ((g3 .x10 (by decide)).trans ((g2 .x10 (by decide)).trans ((g1 .x10 (by decide)).trans s0x10))))) sal (by decide) (by decide) (by omega)
  obtain ⟨s7, r7, a7, m48, g7, f7⟩ := copyInPair o (p := 14303) (d := 48) a6 (by decide +kernel) ((g6 .x10 (by decide)).trans ((g5 .x10 (by decide)).trans ((g4 .x10 (by decide)).trans ((g3 .x10 (by decide)).trans ((g2 .x10 (by decide)).trans ((g1 .x10 (by decide)).trans s0x10)))))) sal (by decide) (by decide) (by omega)
  obtain ⟨s8, r8, a8, m56, g8, f8⟩ := copyInPair o (p := 14305) (d := 56) a7 (by decide +kernel) ((g7 .x10 (by decide)).trans ((g6 .x10 (by decide)).trans ((g5 .x10 (by decide)).trans ((g4 .x10 (by decide)).trans ((g3 .x10 (by decide)).trans ((g2 .x10 (by decide)).trans ((g1 .x10 (by decide)).trans s0x10))))))) sal (by decide) (by decide) (by omega)
  have keep : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → 64 ≤ a → s8.getMem (bv a) = s.getMem (bv a) := fun a al ah h =>
    (f8 a al ah (by omega)).trans ((f7 a al ah (by omega)).trans ((f6 a al ah (by omega)).trans
    ((f5 a al ah (by omega)).trans ((f4 a al ah (by omega)).trans ((f3 a al ah (by omega)).trans
    ((f2 a al ah (by omega)).trans ((f1 a al ah (by omega)).trans (s0mem _))))))))
  have run := ((((r0.trans r1).trans r2).trans r3).trans ((r4.trans r5).trans r6)).trans (r7.trans r8)
  refine ⟨s8, by simpa using run, a8, ?_, ?_, ?_, keep⟩
  · rw [nw_four, nw_four]
    have h0 : s8.getMem (bv 0) = s.getMem (bv (addr (2 * n))) :=
      (f8 0 (by decide) (by decide) (by decide)).trans ((f7 0 (by decide) (by decide) (by decide)).trans
      ((f6 0 (by decide) (by decide) (by decide)).trans ((f5 0 (by decide) (by decide) (by decide)).trans
      ((f4 0 (by decide) (by decide) (by decide)).trans ((f3 0 (by decide) (by decide) (by decide)).trans
      ((f2 0 (by decide) (by decide) (by decide)).trans (m0.trans (s0mem _))))))))
    have h8 : s8.getMem (bv 8) = s.getMem (bv (addr (2 * n) + 8)) :=
      (f8 8 (by decide) (by decide) (by decide)).trans ((f7 8 (by decide) (by decide) (by decide)).trans
      ((f6 8 (by decide) (by decide) (by decide)).trans ((f5 8 (by decide) (by decide) (by decide)).trans
      ((f4 8 (by decide) (by decide) (by decide)).trans ((f3 8 (by decide) (by decide) (by decide)).trans
      (m8.trans ((f1 (addr (2 * n) + 8) (by omega) (by omega) (by unfold addr; omega)).trans (s0mem _))))))))
    have h16 : s8.getMem (bv 16) = s.getMem (bv (addr (2 * n) + 16)) :=
      (f8 16 (by decide) (by decide) (by decide)).trans ((f7 16 (by decide) (by decide) (by decide)).trans
      ((f6 16 (by decide) (by decide) (by decide)).trans ((f5 16 (by decide) (by decide) (by decide)).trans
      ((f4 16 (by decide) (by decide) (by decide)).trans (m16.trans
      ((f2 (addr (2 * n) + 16) (by omega) (by omega) (by unfold addr; omega)).trans ((f1 (addr (2 * n) + 16) (by omega) (by omega) (by unfold addr; omega)).trans (s0mem _))))))))
    have h24 : s8.getMem (bv 24) = s.getMem (bv (addr (2 * n) + 24)) :=
      (f8 24 (by decide) (by decide) (by decide)).trans ((f7 24 (by decide) (by decide) (by decide)).trans
      ((f6 24 (by decide) (by decide) (by decide)).trans ((f5 24 (by decide) (by decide) (by decide)).trans
      (m24.trans ((f3 (addr (2 * n) + 24) (by omega) (by omega) (by unfold addr; omega)).trans ((f2 (addr (2 * n) + 24) (by omega) (by omega) (by unfold addr; omega)).trans
      ((f1 (addr (2 * n) + 24) (by omega) (by omega) (by unfold addr; omega)).trans (s0mem _))))))))
    rw [h0, h8, h16, h24]
  · rw [nw_four, nw_four]
    have e32 : addr (2 * n) + 32 = addr (2 * n + 1) := by unfold addr; omega
    have h32 : s8.getMem (bv 32) = s.getMem (bv (addr (2 * n) + 32)) :=
      (f8 32 (by decide) (by decide) (by decide)).trans ((f7 32 (by decide) (by decide) (by decide)).trans
      ((f6 32 (by decide) (by decide) (by decide)).trans (m32.trans
      ((f4 (addr (2 * n) + 32) (by omega) (by omega) (by unfold addr; omega)).trans ((f3 (addr (2 * n) + 32) (by omega) (by omega) (by unfold addr; omega)).trans
      ((f2 (addr (2 * n) + 32) (by omega) (by omega) (by unfold addr; omega)).trans ((f1 (addr (2 * n) + 32) (by omega) (by omega) (by unfold addr; omega)).trans (s0mem _))))))))
    have h40 : s8.getMem (bv 40) = s.getMem (bv (addr (2 * n) + 40)) :=
      (f8 40 (by decide) (by decide) (by decide)).trans ((f7 40 (by decide) (by decide) (by decide)).trans
      (m40.trans ((f5 (addr (2 * n) + 40) (by omega) (by omega) (by unfold addr; omega)).trans ((f4 (addr (2 * n) + 40) (by omega) (by omega) (by unfold addr; omega)).trans
      ((f3 (addr (2 * n) + 40) (by omega) (by omega) (by unfold addr; omega)).trans ((f2 (addr (2 * n) + 40) (by omega) (by omega) (by unfold addr; omega)).trans
      ((f1 (addr (2 * n) + 40) (by omega) (by omega) (by unfold addr; omega)).trans (s0mem _))))))))
    have h48 : s8.getMem (bv 48) = s.getMem (bv (addr (2 * n) + 48)) :=
      (f8 48 (by decide) (by decide) (by decide)).trans (m48.trans
      ((f6 (addr (2 * n) + 48) (by omega) (by omega) (by unfold addr; omega)).trans ((f5 (addr (2 * n) + 48) (by omega) (by omega) (by unfold addr; omega)).trans
      ((f4 (addr (2 * n) + 48) (by omega) (by omega) (by unfold addr; omega)).trans ((f3 (addr (2 * n) + 48) (by omega) (by omega) (by unfold addr; omega)).trans
      ((f2 (addr (2 * n) + 48) (by omega) (by omega) (by unfold addr; omega)).trans ((f1 (addr (2 * n) + 48) (by omega) (by omega) (by unfold addr; omega)).trans (s0mem _))))))))
    have h56 : s8.getMem (bv 56) = s.getMem (bv (addr (2 * n) + 56)) :=
      m56.trans ((f7 (addr (2 * n) + 56) (by omega) (by omega) (by unfold addr; omega)).trans ((f6 (addr (2 * n) + 56) (by omega) (by omega) (by unfold addr; omega)).trans
      ((f5 (addr (2 * n) + 56) (by omega) (by omega) (by unfold addr; omega)).trans ((f4 (addr (2 * n) + 56) (by omega) (by omega) (by unfold addr; omega)).trans
      ((f3 (addr (2 * n) + 56) (by omega) (by omega) (by unfold addr; omega)).trans ((f2 (addr (2 * n) + 56) (by omega) (by omega) (by unfold addr; omega)).trans
      ((f1 (addr (2 * n) + 56) (by omega) (by omega) (by unfold addr; omega)).trans (s0mem _))))))))
    rw [h32, h40, h48, h56, ← e32]
  · intro q h1 h10
    exact (g8 q h1).trans ((g7 q h1).trans ((g6 q h1).trans ((g5 q h1).trans
      ((g4 q h1).trans ((g3 q h1).trans ((g2 q h1).trans ((g1 q h1).trans (s0reg q h1 h10))))))))

theorem copyOutA_run (o : Oracle) {v : MachineState} {n : Nat} (pc : At 14335 v)
    (vx26 : v.getReg .x26 = bv n) (vx9 : v.getReg .x9 = bv 16384)
    (lo : 256 ≤ n) (hi : n < 512) :
    ∃ t, Reach o v t [] ∧ At 14345 t ∧
      nw t (addr n) 4 = nw v 128 4 ∧
      (∀ q, q ≠ .x1 → q ≠ .x12 → t.getReg q = v.getReg q) ∧
      (∀ a, a % 8 = 0 → a + 8 ≤ W64 → (a + 8 ≤ addr n ∨ addr n + 32 ≤ a) → t.getMem (bv a) = v.getMem (bv a)) := by
  have sh5 : bv n <<< (5 : Nat) = bv (n * 32) := bv_shl 5 (by norm_num; omega)
  have x12a : bv 16384 + bv (n * 32) = bv (addr n) :=
    bv_add_eq 16384 (n * 32) (addr n) (by decide) (by omega) (by unfold addr; omega) (by unfold addr; omega)
  let s0i : List Instr := [.SLLI .x1 .x26 5, .ADD .x12 .x9 .x1]
  have ok0 : linearOK v s0i := by sym [s0i]
  obtain ⟨r0, a0⟩ := straight (o := o) pc (show covers 14335 s0i = true by decide +kernel) ok0
  let s0 := seq v s0i
  have s0x12 : s0.getReg .x12 = bv (addr n) := by
    unfold s0; sym [s0i, vx26, vx9, sh5, x12a]
  have s0reg : ∀ q, q ≠ .x1 → q ≠ .x12 → s0.getReg q = v.getReg q := by
    intro q h1 h12; have h1' := Ne.symm h1; have h12' := Ne.symm h12; unfold s0; sym [s0i, h1, h12, h1', h12']
  have s0mem : ∀ a, s0.getMem a = v.getMem a := fun _ => rfl
  have dal : addr n % 8 = 0 := by unfold addr; omega
  have dhi : addr n + 32 ≤ 68719476736 := by unfold addr; omega
  obtain ⟨s1, r1, a1, m0, g1, f1⟩ := copyOutPair o (p := 14337) (off := 0) a0 (by decide +kernel) s0x12 dal (by decide) (by decide) (by omega)
  obtain ⟨s2, r2, a2, m8, g2, f2⟩ := copyOutPair o (p := 14339) (off := 8) a1 (by decide +kernel) ((g1 .x12 (by decide)).trans s0x12) dal (by decide) (by decide) (by omega)
  obtain ⟨s3, r3, a3, m16, g3, f3⟩ := copyOutPair o (p := 14341) (off := 16) a2 (by decide +kernel) ((g2 .x12 (by decide)).trans ((g1 .x12 (by decide)).trans s0x12)) dal (by decide) (by decide) (by omega)
  obtain ⟨s4, r4, a4, m24, g4, f4⟩ := copyOutPair o (p := 14343) (off := 24) a3 (by decide +kernel) ((g3 .x12 (by decide)).trans ((g2 .x12 (by decide)).trans ((g1 .x12 (by decide)).trans s0x12))) dal (by decide) (by decide) (by omega)
  refine ⟨s4, by simpa using (((r0.trans r1).trans r2).trans (r3.trans r4)), a4, ?_, ?_, ?_⟩
  · rw [nw_four, nw_four]
    have h0 : s4.getMem (bv (addr n)) = v.getMem (bv 128) :=
      (f4 _ dal (by omega) (by omega)).trans ((f3 _ dal (by omega) (by omega)).trans
      ((f2 _ dal (by omega) (by omega)).trans (m0.trans (s0mem _))))
    have h8 : s4.getMem (bv (addr n + 8)) = v.getMem (bv 136) :=
      (f4 _ (by omega) (by omega) (by omega)).trans ((f3 _ (by omega) (by omega) (by omega)).trans
      (m8.trans ((f1 136 (by decide) (by decide) (by unfold addr; omega)).trans (s0mem _))))
    have h16 : s4.getMem (bv (addr n + 16)) = v.getMem (bv 144) :=
      (f4 _ (by omega) (by omega) (by omega)).trans (m16.trans
      ((f2 144 (by decide) (by decide) (by unfold addr; omega)).trans
      ((f1 144 (by decide) (by decide) (by unfold addr; omega)).trans (s0mem _))))
    have h24 : s4.getMem (bv (addr n + 24)) = v.getMem (bv 152) :=
      m24.trans ((f3 152 (by decide) (by decide) (by unfold addr; omega)).trans
      ((f2 152 (by decide) (by decide) (by unfold addr; omega)).trans
      ((f1 152 (by decide) (by decide) (by unfold addr; omega)).trans (s0mem _))))
    rw [h0, h8, h16, h24]
  · intro q h1 h12
    exact (g4 q h1).trans ((g3 q h1).trans ((g2 q h1).trans ((g1 q h1).trans (s0reg q h1 h12))))
  · intro a al ah out
    exact (f4 a al ah (by omega)).trans ((f3 a al ah (by omega)).trans
      ((f2 a al ah (by omega)).trans ((f1 a al ah (by omega)).trans (s0mem _))))

theorem capWriteA (o : Oracle) {s : MachineState} {n : Nat} (pc : At 14289 s)
    (g : CapRegs s n) (lo : 256 ≤ n) (hi : n < 512)
    (pad : PadOK s) (hY : w2Bound (nw s (addr (2 * n + 1)) 4) 46) :
    ∃ (K : BitVec 512) (t : MachineState) (L : List PublicRow),
      K.toNat = nw s (addr (2 * n)) 4 + 2 ^ 256 * (nw s (addr (2 * n + 1)) 4 + 2 ^ 176 * 17) ∧
      Reach o s t L ∧
      (∀ j < 12, PublicRow.compression (ck o.compression (273 * 2 ^ 176) K j)
          (o.compression (ck o.compression (273 * 2 ^ 176) K j)) ∈ L) ∧
      At 14345 t ∧ CapRegs t n ∧ PadOK t ∧
      nw t (addr n) 4 = maskW2 (o.compression (ck o.compression (273 * 2 ^ 176) K 11)).toNat 39 ∧
      ∀ a, a % 8 = 0 → a + 8 ≤ W64 → 192 ≤ a → (a + 8 ≤ addr n ∨ addr n + 32 ≤ a) →
        t.getMem (bv a) = s.getMem (bv a) := by
  obtain ⟨u, r1, a1, unw0, unw32, ureg, umem⟩ := copyInA_run o pc g lo hi
  have upad : PadOK u :=
    ⟨(umem 160 (by decide) (by decide) (by decide)).trans pad.1,
     (umem 168 (by decide) (by decide) (by decide)).trans pad.2.1,
     by rw [umem 176 (by decide) (by decide) (by decide)]; exact pad.2.2.1,
     (umem 184 (by decide) (by decide) (by decide)).trans pad.2.2.2⟩
  let mask12 : List Instr :=
    [.ADDI .x1 .x1 0, .ADDI .x1 .x1 0, .ADDI .x1 .x1 0, .ADDI .x1 .x1 0, .ADDI .x1 .x1 0,
     .LD .x1 .x12 16, .SLLI .x1 .x1 25, .SRLI .x1 .x1 25, .SD .x12 .x1 16]
  have ur5 := (ureg .x5 (by decide) (by decide)).trans g.x5
  have ur11 := (ureg .x11 (by decide) (by decide)).trans g.x11
  have ur13 := (ureg .x13 (by decide) (by decide)).trans g.x13
  obtain ⟨R1t, A1t, ⟨x10a', x12a', m48⟩, G1t, M1t⟩ :=
    C20C.segA_run (o := o) (show At 14307 u from a1) (by decide +kernel) (by decide : 16 < 32)
  let s1 := seq u (C20C.segA 16)
  obtain ⟨s2, R2t, A2t, G2t, N2t, M2t⟩ :=
    C20C.compress_run (o := o) A1t (by decide +kernel)
      (by rw [G1t _ (by decide) (by decide) (by decide)]; exact ur5)
      (by rw [G1t _ (by decide) (by decide) (by decide)]; exact ur13)
      (by rw [G1t _ (by decide) (by decide) (by decide)]; exact ur11) x10a' x12a'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨R3t, A3t, ⟨x10c, m176⟩, G3t, M3t⟩ :=
    C20C.segC_run (o := o) A2t (by decide +kernel) (by decide : 16 < 32)
  let s3 := seq s2 (C20C.segC 16)
  have back3 : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → a ≠ 48 → (a + 8 ≤ 128 ∨ 160 ≤ a) → a ≠ 176 →
      s3.getMem (bv a) = u.getMem (bv a) := fun a al ha n48 out n176 => by
    rw [M3t a al ha n176, M2t a al ha out, M1t a al ha n48]
  have P3 : nw s3 160 4 = 273 * 2 ^ 176 := by
    rw [nw_four]; simp only [Nat.reduceAdd]
    rw [back3 160 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), upad.1,
        back3 168 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), upad.2.1,
        m176, M2t 176 (by norm_num) (by norm_num) (by norm_num), M1t 176 (by norm_num) (by norm_num) (by norm_num),
        upad.2.2.1,
        back3 184 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), upad.2.2.2]
    change (0 : Word).toNat + 2 ^ 64 * (0 : Word).toNat + 2 ^ 128 * (0 + (16 + 257) * 2 ^ 48) +
      2 ^ 192 * (0 : Word).toNat = 273 * 2 ^ 176
    norm_num
  have cur3 : nw s3 128 4 = (o.compression (ck o.compression (273 * 2 ^ 176) (cin s1 0) 0)).toNat := by
    show nw s3 128 4 = (o.compression (cin s1 0)).toNat
    rw [← N2t]; apply nw_congr; intro j hj; exact M3t _ (by omega) (by omega) (by omega)
  obtain ⟨s4, R4t, A4t, N4t, G4t, M4t⟩ :=
    C20C.chain_run (o := o) (k0 := cin s1 0) (by norm_num : 273 * 2 ^ 176 < 2 ^ 256) 11 s3 14315 0 A3t
      (by decide +kernel)
      (by rw [G3t _ (by decide) (by decide), G2t, G1t _ (by decide) (by decide) (by decide)]; exact ur5)
      (by rw [G3t _ (by decide) (by decide), G2t, G1t _ (by decide) (by decide) (by decide)]; exact ur11)
      (by rw [G3t _ (by decide) (by decide), G2t, G1t _ (by decide) (by decide) (by decide)]; exact ur13)
      x10c (by rw [G3t _ (by decide) (by decide), G2t]; exact x12a') P3 cur3
  have s4x12 : s4.getReg .x12 = bv 128 := by
    rw [G4t, G3t _ (by decide) (by decide), G2t]; exact x12a'
  have okM : linearOK s4 mask12 := by sym [mask12, s4x12]
  obtain ⟨R5t, A5t⟩ := straight (o := o) (show At 14326 s4 from A4t) (show covers 14326 mask12 = true by decide +kernel) okM
  let v := seq s4 mask12
  have vreg : ∀ q, q ≠ .x1 → q ≠ .x10 → q ≠ .x12 → v.getReg q = u.getReg q := by
    intro q h1 h10 h12
    have h1' := Ne.symm h1
    have : v.getReg q = s4.getReg q := by unfold v; sym [mask12, h1, h1']
    rw [this, G4t, G3t q h1 h10, G2t, G1t q h1 h10 h12]
  have vmem : ∀ a, a % 8 = 0 → a + 8 ≤ W64 → 192 ≤ a → v.getMem (bv a) = u.getMem (bv a) := by
    intro a al ha h192
    have hm5 : v.getMem (bv a) = s4.getMem (bv a) := by unfold v; sym [mask12, s4x12]
    rw [hm5, M4t a al ha (by omega), M3t a al ha (by omega), M2t a al ha (by omega), M1t a al ha (by omega)]
  have vpad : PadOK v :=
    ⟨(show v.getMem (bv 160) = s4.getMem (bv 160) by unfold v; sym [mask12, s4x12]).trans
      ((M4t 160 (by norm_num) (by norm_num) (by norm_num)).trans
        ((M3t 160 (by norm_num) (by norm_num) (by norm_num)).trans
          ((M2t 160 (by norm_num) (by norm_num) (by norm_num)).trans
            ((M1t 160 (by norm_num) (by norm_num) (by norm_num)).trans upad.1)))),
     (show v.getMem (bv 168) = s4.getMem (bv 168) by unfold v; sym [mask12, s4x12]).trans
      ((M4t 168 (by norm_num) (by norm_num) (by norm_num)).trans
        ((M3t 168 (by norm_num) (by norm_num) (by norm_num)).trans
          ((M2t 168 (by norm_num) (by norm_num) (by norm_num)).trans
            ((M1t 168 (by norm_num) (by norm_num) (by norm_num)).trans upad.2.1)))),
     by have hm5 : v.getMem (bv 176) = s4.getMem (bv 176) := by unfold v; sym [mask12, s4x12]
        rw [hm5, M4t 176 (by norm_num) (by norm_num) (by norm_num), m176,
            M2t 176 (by norm_num) (by norm_num) (by norm_num),
            M1t 176 (by norm_num) (by norm_num) (by norm_num), upad.2.2.1]; norm_num,
     (show v.getMem (bv 184) = s4.getMem (bv 184) by unfold v; sym [mask12, s4x12]).trans
      ((M4t 184 (by norm_num) (by norm_num) (by norm_num)).trans
        ((M3t 184 (by norm_num) (by norm_num) (by norm_num)).trans
          ((M2t 184 (by norm_num) (by norm_num) (by norm_num)).trans
            ((M1t 184 (by norm_num) (by norm_num) (by norm_num)).trans upad.2.2.2))))⟩
  have vout : nw v 128 4 = maskW2 (o.compression (ck o.compression (273 * 2 ^ 176) (cin s1 0) 11)).toNat 39 := by
    have w0 : v.getMem (bv 128) = s4.getMem (bv 128) := by unfold v; sym [mask12, s4x12]
    have w1 : v.getMem (bv 136) = s4.getMem (bv 136) := by unfold v; sym [mask12, s4x12]
    have w2 : v.getMem (bv 144) = (s4.getMem (bv 144) <<< (25 : Nat)) >>> (25 : Nat) := by unfold v; sym [mask12, s4x12]
    have w3 : v.getMem (bv 152) = s4.getMem (bv 152) := by unfold v; sym [mask12, s4x12]
    rw [nw_four, w0, w1, w2, w3, C20C.mask_toNat _ _ (by decide : 25 < 64),
        show (64 - 25 : Nat) = 39 from rfl,
        ← C20C.maskW2_combine _ _ _ _ _ (s4.getMem _).isLt (s4.getMem _).isLt (s4.getMem _).isLt (s4.getMem _).isLt (by decide),
        ← nw_four, N4t]
  have h48 := C20C.top_small (a := 32) (by rw [unw32]; exact hY)
  have hK : (cin s1 0).toNat = nw u 0 4 + 2 ^ 256 * (nw u 32 4 + 2 ^ 176 * 17) := by
    rw [cin_nw s1 0 (by norm_num) (by norm_num), nw_split]
    have lo : nw s1 0 4 = nw u 0 4 := by apply nw_congr; intro j hj; exact M1t _ (by omega) (by omega) (by omega)
    have hi : nw s1 32 4 = nw u 32 4 + 2 ^ 176 * 17 := by
      rw [nw_four, nw_four]; simp only [Nat.reduceAdd] at h48 ⊢
      rw [m48, M1t 32 (by norm_num) (by norm_num) (by norm_num), M1t 40 (by norm_num) (by norm_num) (by norm_num),
          M1t 56 (by norm_num) (by norm_num) (by norm_num), Nat.mod_eq_of_lt (by omega)]
      ring
    rw [lo, show (0 : Nat) + 32 = 32 from rfl, hi]
  have r2 := ((R1t.trans R2t).trans R3t).trans (R4t.trans R5t)
  let L := ([] ++ [PublicRow.compression (cin s1 0) (o.compression (cin s1 0))] ++ [] ++
        (List.range 11).map (fun i =>
          let ki := ck o.compression (273 * 2 ^ 176) (cin s1 0) (1 + i)
          PublicRow.compression ki (o.compression ki)) ++ [])
  have hL : ∀ j < 12, PublicRow.compression (ck o.compression (273 * 2 ^ 176) (cin s1 0) j)
      (o.compression (ck o.compression (273 * 2 ^ 176) (cin s1 0) j)) ∈ L := by
    intro j hj
    cases j with
    | zero =>
      simp only [L, List.nil_append, List.append_nil, List.singleton_append, List.mem_cons]
      left; rfl
    | succ i =>
      simp only [L, List.nil_append, List.append_nil, List.singleton_append, List.mem_cons, List.mem_map, List.mem_range]
      right; exact ⟨i, by omega, by rw [Nat.add_comm]⟩
  let K := cin s1 0
  have vx26 : v.getReg .x26 = bv n :=
    (vreg .x26 (by decide) (by decide) (by decide)).trans ((ureg .x26 (by decide) (by decide)).trans g.x26)
  have vx9 : v.getReg .x9 = bv 16384 :=
    (vreg .x9 (by decide) (by decide) (by decide)).trans ((ureg .x9 (by decide) (by decide)).trans g.x9)
  obtain ⟨t, r3, a3, tout, treg, tmem⟩ := copyOutA_run o (show At 14335 v from A5t) vx26 vx9 lo hi
  refine ⟨K, t, L, ?_, by simpa [L, s1] using (r1.trans r2).trans r3, ?_, a3,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [unw0, unw32] at hK; exact hK
  · intro j hj; simpa using hL j hj
  · exact (treg .x5 (by decide) (by decide)).trans ((vreg .x5 (by decide) (by decide) (by decide)).trans ((ureg .x5 (by decide) (by decide)).trans g.x5))
  · exact (treg .x8 (by decide) (by decide)).trans ((vreg .x8 (by decide) (by decide) (by decide)).trans ((ureg .x8 (by decide) (by decide)).trans g.x8))
  · exact (treg .x9 (by decide) (by decide)).trans vx9
  · exact (treg .x11 (by decide) (by decide)).trans ((vreg .x11 (by decide) (by decide) (by decide)).trans ((ureg .x11 (by decide) (by decide)).trans g.x11))
  · exact (treg .x13 (by decide) (by decide)).trans ((vreg .x13 (by decide) (by decide) (by decide)).trans ((ureg .x13 (by decide) (by decide)).trans g.x13))
  · exact (treg .x26 (by decide) (by decide)).trans vx26
  · exact ⟨(tmem 160 (by decide) (by decide) (by unfold addr; omega)).trans vpad.1,
      (tmem 168 (by decide) (by decide) (by unfold addr; omega)).trans vpad.2.1,
      by rw [tmem 176 (by decide) (by decide) (by unfold addr; omega)]; exact vpad.2.2.1,
      (tmem 184 (by decide) (by decide) (by unfold addr; omega)).trans vpad.2.2.2⟩
  · rw [tout]; exact vout
  · intro a al ah age out
    exact (tmem a al ah out).trans ((vmem a al ah age).trans (umem a al ah (by omega)))

end C20E
