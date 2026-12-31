import CommitGolfCandidate.C19B.Global

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def header9 : Site := ⟨239207,
  [(.x5,some (con 0)), (.x11,some (con 64)), (.x13,some (con 0)), (.x18,some (con 4315938784)), (.x27,some (con 70368744177663))]⟩

/-- Twelve 41-row runs followed by one 20-row tail run cover all 512 rows per trip using 20 offset registers. -/
def fusionRegs (src dst : F) : Env := [
    (.x5, some (con 0)), (.x11, some (con 64)), (.x13, some (con 0)),
    (.x28, some (con 92160)), (.x27, some (con 70368744177663)),
    (.x18, some (con 4315938784)), (.x20, some (con 7557120)),
    (.x1, some (con 184320)), (.x2, some (con 368640)), (.x3, some (con 552960)),
    (.x4, some (con 737280)), (.x6, some (con 921600)), (.x14, some (con 1105920)),
    (.x15, some (con 1290240)), (.x16, some (con 1474560)), (.x17, some (con 1658880)),
    (.x19, some (con 1843200)), (.x22, some (con 2027520)), (.x23, some (con 2211840)),
    (.x24, some (con 2396160)), (.x25, some (con 2580480)), (.x26, some (con 2764800)),
    (.x31, some (con 2949120)), (.x29, some (con 3133440)), (.x30, some (con 3317760)),
    (.x21, some (con 3502080)), (.x8, some (con 3686400)),
    (.x9, some src), (.x12, some dst)]

def fusionStart : Site := ⟨230488,fusionRegs (con 4852440016) (con 4313841632)⟩
def fusionBody : Site := ⟨230488,fusionRegs ⟨4852440016,94371840,94371840⟩ ⟨4313841632,16384,16384⟩⟩
def fuseMid1 : Env := fusionRegs ⟨4859997136,94371840,94371840⟩ ⟨4313842944,16384,16384⟩
def fuseMid2 : Env := fusionRegs ⟨4867554256,94371840,94371840⟩ ⟨4313844256,16384,16384⟩
def fuseMid3 : Env := fusionRegs ⟨4875111376,94371840,94371840⟩ ⟨4313845568,16384,16384⟩
def fuseMid4 : Env := fusionRegs ⟨4882668496,94371840,94371840⟩ ⟨4313846880,16384,16384⟩
def fuseMid5 : Env := fusionRegs ⟨4890225616,94371840,94371840⟩ ⟨4313848192,16384,16384⟩
def fuseMid6 : Env := fusionRegs ⟨4897782736,94371840,94371840⟩ ⟨4313849504,16384,16384⟩
def fuseMid7 : Env := fusionRegs ⟨4905339856,94371840,94371840⟩ ⟨4313850816,16384,16384⟩
def fuseMid8 : Env := fusionRegs ⟨4912896976,94371840,94371840⟩ ⟨4313852128,16384,16384⟩
def fuseMid9 : Env := fusionRegs ⟨4920454096,94371840,94371840⟩ ⟨4313853440,16384,16384⟩
def fuseMid10 : Env := fusionRegs ⟨4928011216,94371840,94371840⟩ ⟨4313854752,16384,16384⟩
def fuseMid11 : Env := fusionRegs ⟨4935568336,94371840,94371840⟩ ⟨4313856064,16384,16384⟩
def fuseMid12 : Env := fusionRegs ⟨4943125456,94371840,94371840⟩ ⟨4313857376,16384,16384⟩
def fusionStep : Env := fusionRegs ⟨4946811856,94371840,94371840⟩ ⟨4313858016,16384,16384⟩
def fusionLatch : Site := ⟨239205,fusionRegs ⟨4946811856,94371840,0⟩ ⟨4313858016,16384,0⟩⟩

theorem fusionTest (t : Nat) (ht : t ≤ 127) (state : MachineState) (h : Fit fusionLatch.env t 0 state) :
    regs state .x12 = regs state .x18 ↔ t = 127 := by
  have hr := h .x12 ⟨4313858016,16384,0⟩ rfl
  have hz := h .x18 (con 4315938784) rfl
  rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega

theorem fusionEntry : Path 0 header7 fusionStart 30 0 :=
  plain 30 rfl (by decide) (by decide +kernel)

private theorem fuseC0 : SegC 127 0 230488 698 fusionBody.env fuseMid1 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC1 : SegC 127 0 231186 698 fuseMid1 fuseMid2 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC2 : SegC 127 0 231884 698 fuseMid2 fuseMid3 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC3 : SegC 127 0 232582 698 fuseMid3 fuseMid4 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC4 : SegC 127 0 233280 698 fuseMid4 fuseMid5 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC5 : SegC 127 0 233978 698 fuseMid5 fuseMid6 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC6 : SegC 127 0 234676 698 fuseMid6 fuseMid7 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC7 : SegC 127 0 235374 698 fuseMid7 fuseMid8 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC8 : SegC 127 0 236072 698 fuseMid8 fuseMid9 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC9 : SegC 127 0 236770 698 fuseMid9 fuseMid10 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC10 : SegC 127 0 237468 698 fuseMid10 fuseMid11 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC11 : SegC 127 0 238166 698 fuseMid11 fuseMid12 1559 123 :=
  SegC.of (by decide +kernel)
private theorem fuseC12 : SegC 127 0 238864 341 fuseMid12 fusionStep 761 60 :=
  SegC.of (by decide +kernel)

theorem fusionInner : Path 127 fusionBody fusionLatch 19469 1536 :=
  unrollS (c := 19469) (q := 1536) 0 8717 fusionStep rfl (by decide) fusionPeriod
    ((((fuseC0.join fuseC1).join (fuseC2.join fuseC3)).join ((fuseC4.join fuseC5).join (fuseC6.join fuseC7))).join (((fuseC8.join fuseC9).join (fuseC10.join fuseC11)).join fuseC12)) (by decide +kernel) (by decide +kernel)

theorem fusionLoop : Path 0 fusionStart header9 2492287 196608 :=
  outerJ (a₀ := fusionStart) (a := fusionBody) (latch := fusionLatch) (b := header9) 127 .x12 .x18 2062280
    rfl (by decide +kernel) fusionInner rfl (by decide) rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) fusionTest


private theorem jal0 {a b : Site} (off : BitVec 21) (lt : a.pc < 262084)
    (jl : read a.pc = .JAL .x0 off) (tg : tgt a.pc (signExtend21 off).toNat = some b.pc)
    (ok : link a.env b.env id id = true) : Path 0 a b 1 0 := by
  intro t ht s hs c' q' tail; rw [Nat.zero_add]
  apply basic (direct hs.1 lt jl (by simp)) (by simp) rfl (n := execInstrBr s (.JAL .x0 off)) rfl
  exact tail (execInstrBr s (.JAL .x0 off)) ⟨pc_branch hs.1 (signExtend21 off) rfl tg,
    (link_ok ok (idF t 0) (idF t 0) hs.2).same (fun r => by cases r <;> rfl)⟩

private theorem bnePass0 {a b : Site} (r1 r2 : Reg) (off : BitVec 13) (v : Nat)
    (lt : a.pc < 262084) (len : b.pc = a.pc + 1) (br : read a.pc = .BNE r1 r2 off)
    (e1 : get a.env r1 = some (con v)) (e2 : get a.env r2 = some (con v)) (vb : v < modulus)
    (ok : link a.env b.env id id = true) : Path 0 a b 1 0 := by
  intro t ht s hs c' q' tail; rw [Nat.zero_add]
  have eqr : s.getReg r1 = s.getReg r2 :=
    BitVec.eq_of_toNat_eq ((hs.2.fixed e1 vb).trans (hs.2.fixed e2 vb).symm)
  apply basic (direct hs.1 lt br (by simp)) (by simp) rfl (n := s.setPC (s.pc + 4))
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, eqr])
  exact tail (s.setPC (s.pc + 4)) ⟨len ▸ pc_next hs.1 (by omega),
    (link_ok ok (idF t 0) (idF t 0) hs.2).same (fun _ => rfl)⟩

private theorem bneTake0 {a b : Site} (r1 r2 : Reg) (off : BitVec 13) (v1 v2 : Nat)
    (lt : a.pc < 262084) (br : read a.pc = .BNE r1 r2 off)
    (tg : tgt a.pc (signExtend13 off).toNat = some b.pc)
    (e1 : get a.env r1 = some (con v1)) (e2 : get a.env r2 = some (con v2))
    (vb1 : v1 < modulus) (vb2 : v2 < modulus) (hne : v1 ≠ v2)
    (ok : link a.env b.env id id = true) : Path 0 a b 1 0 := by
  intro t ht s hs c' q' tail; rw [Nat.zero_add]
  have h1 := hs.2.fixed e1 vb1
  have h2 := hs.2.fixed e2 vb2
  have ner : s.getReg r1 ≠ s.getReg r2 := fun e =>
    hne ((h1.symm.trans (congrArg BitVec.toNat e)).trans h2)
  apply basic (direct hs.1 lt br (by simp)) (by simp) rfl (n := s.setPC (s.pc + signExtend13 off))
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ner])
  exact tail (s.setPC (s.pc + signExtend13 off)) ⟨pc_branch hs.1 (signExtend13 off) rfl tg,
    (link_ok ok (idF t 0) (idF t 0) hs.2).same (fun _ => rfl)⟩

private theorem beqPass0 {a b : Site} (r1 r2 : Reg) (off : BitVec 13) (v1 v2 : Nat)
    (lt : a.pc < 262084) (len : b.pc = a.pc + 1) (br : read a.pc = .BEQ r1 r2 off)
    (e1 : get a.env r1 = some (con v1)) (e2 : get a.env r2 = some (con v2))
    (vb1 : v1 < modulus) (vb2 : v2 < modulus) (hne : v1 ≠ v2)
    (ok : link a.env b.env id id = true) : Path 0 a b 1 0 := by
  intro t ht s hs c' q' tail; rw [Nat.zero_add]
  have h1 := hs.2.fixed e1 vb1
  have h2 := hs.2.fixed e2 vb2
  have ner : s.getReg r1 ≠ s.getReg r2 := fun e =>
    hne ((h1.symm.trans (congrArg BitVec.toNat e)).trans h2)
  apply basic (direct hs.1 lt br (by simp)) (by simp) rfl (n := s.setPC (s.pc + 4))
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, ner])
  exact tail (s.setPC (s.pc + 4)) ⟨len ▸ pc_next hs.1 (by omega),
    (link_ok ok (idF t 0) (idF t 0) hs.2).same (fun _ => rfl)⟩

private theorem beqTake0 {a b : Site} (r1 r2 : Reg) (off : BitVec 13) (v : Nat)
    (lt : a.pc < 262084) (br : read a.pc = .BEQ r1 r2 off)
    (tg : tgt a.pc (signExtend13 off).toNat = some b.pc)
    (e1 : get a.env r1 = some (con v)) (e2 : get a.env r2 = some (con v)) (vb : v < modulus)
    (ok : link a.env b.env id id = true) : Path 0 a b 1 0 := by
  intro t ht s hs c' q' tail; rw [Nat.zero_add]
  have eqr : s.getReg r1 = s.getReg r2 :=
    BitVec.eq_of_toNat_eq ((hs.2.fixed e1 vb).trans (hs.2.fixed e2 vb).symm)
  apply basic (direct hs.1 lt br (by simp)) (by simp) rfl (n := s.setPC (s.pc + signExtend13 off))
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, eqr])
  exact tail (s.setPC (s.pc + signExtend13 off)) ⟨pc_branch hs.1 (signExtend13 off) rfl tg,
    (link_ok ok (idF t 0) (idF t 0) hs.2).same (fun _ => rfl)⟩

def height9 : Site := ⟨239226, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 266)), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x20, some (con 1048576)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x9, some (con 4313843712)), (.x17, some (con 4312795136)), (.x22, some (con 4313847808))]⟩
def loop9Body : Site := ⟨239226, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 266)), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x20, some (con 1048576)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x9, some ⟨4313843712,65536,8192⟩), (.x17, some ⟨4312795136,32768,4096⟩), (.x22, some ⟨4313847808,65536,8192⟩)]⟩
def loop9Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 266)), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x20, some (con 1048576)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x10, some (con 0)), (.x12, some ⟨4312794080,32768,4096⟩), (.x9, some ⟨4313843712,65536,8192⟩), (.x17, some ⟨4312795136,32768,4096⟩), (.x22, some ⟨4313847808,65536,8192⟩)]
def loop9Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 266)), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x20, some (con 1048576)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x10, some (con 0)), (.x12, some ⟨4312795104,32768,4096⟩), (.x9, some ⟨4313843712,65536,8192⟩), (.x17, some ⟨4312795136,32768,4096⟩), (.x22, some ⟨4313847808,65536,8192⟩)]
def loop9Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 266)), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x20, some (con 1048576)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x10, some (con 0)), (.x12, some ⟨4312796128,32768,4096⟩), (.x9, some ⟨4313843712,65536,8192⟩), (.x17, some ⟨4312795136,32768,4096⟩), (.x22, some ⟨4313847808,65536,8192⟩)]
def loop9Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 266)), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x20, some (con 1048576)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x10, some (con 0)), (.x12, some ⟨4312797152,32768,4096⟩), (.x9, some ⟨4313851904,65536,8192⟩), (.x17, some ⟨4312799232,32768,4096⟩), (.x22, some ⟨4313856000,65536,8192⟩)]
def loop9Latch : Site := ⟨250514, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 266)), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x20, some (con 1048576)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x9, some ⟨4313909248,65536,0⟩), (.x17, some ⟨4312827904,32768,0⟩), (.x22, some ⟨4313913344,65536,0⟩)]⟩
def header10 : Site := ⟨250516, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 266)), (.x17, some (con 4313843712)), (.x19, some (con 10)), (.x20, some (con 1048576)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10))]⟩

theorem entry9 : Path 0 header9 height9 19 0 := plain 19 rfl (by decide) (by decide +kernel)
private theorem l9c0 : SegC 31 7 239226 352 loop9Body.env loop9Mid1 1024 96 := SegC.of (by decide +kernel)
private theorem l9c1 : SegC 31 7 239578 352 loop9Mid1 loop9Mid2 1024 96 := SegC.of (by decide +kernel)
private theorem l9c2 : SegC 31 7 239930 352 loop9Mid2 loop9Mid3 1024 96 := SegC.of (by decide +kernel)
private theorem l9c3 : SegC 31 7 240282 355 loop9Mid3 loop9Step 1027 96 := SegC.of (by decide +kernel)
theorem loop9Inner : Path 31 loop9Body loop9Latch 32792 3072 :=
  unrollS (c := 4099) (q := 384) 7 1411 loop9Step
    rfl (by decide) loop9Period ((l9c0.join l9c1).join (l9c2.join l9c3))
    (by decide +kernel) (by decide +kernel)
theorem loop9 : Path 0 height9 header10 1049407 98304 :=
  outerJ (a₀ := height9) (a := loop9Body) (latch := loop9Latch) (b := header10) 31 .x9 .x18 2051996 rfl (by decide +kernel) loop9Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4313909248,65536,0⟩ rfl
      have hz := h .x18 (con 4315940864) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height10 : Site := ⟨239226, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 267)), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x20, some (con 524288)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x9, some (con 4312795136)), (.x17, some (con 4312270848)), (.x22, some (con 4312799232))]⟩
def loop10Body : Site := ⟨239226, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 267)), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x20, some (con 524288)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x9, some ⟨4312795136,65536,8192⟩), (.x17, some ⟨4312270848,32768,4096⟩), (.x22, some ⟨4312799232,65536,8192⟩)]⟩
def loop10Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 267)), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x20, some (con 524288)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x10, some (con 0)), (.x12, some ⟨4312269792,32768,4096⟩), (.x9, some ⟨4312795136,65536,8192⟩), (.x17, some ⟨4312270848,32768,4096⟩), (.x22, some ⟨4312799232,65536,8192⟩)]
def loop10Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 267)), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x20, some (con 524288)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x10, some (con 0)), (.x12, some ⟨4312270816,32768,4096⟩), (.x9, some ⟨4312795136,65536,8192⟩), (.x17, some ⟨4312270848,32768,4096⟩), (.x22, some ⟨4312799232,65536,8192⟩)]
def loop10Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 267)), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x20, some (con 524288)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x10, some (con 0)), (.x12, some ⟨4312271840,32768,4096⟩), (.x9, some ⟨4312795136,65536,8192⟩), (.x17, some ⟨4312270848,32768,4096⟩), (.x22, some ⟨4312799232,65536,8192⟩)]
def loop10Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 267)), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x20, some (con 524288)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x10, some (con 0)), (.x12, some ⟨4312272864,32768,4096⟩), (.x9, some ⟨4312803328,65536,8192⟩), (.x17, some ⟨4312274944,32768,4096⟩), (.x22, some ⟨4312807424,65536,8192⟩)]
def loop10Latch : Site := ⟨250514, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 267)), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x20, some (con 524288)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10)), (.x9, some ⟨4312860672,65536,0⟩), (.x17, some ⟨4312303616,32768,0⟩), (.x22, some ⟨4312864768,65536,0⟩)]⟩
def header11 : Site := ⟨250516, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 267)), (.x17, some (con 4312795136)), (.x19, some (con 11)), (.x20, some (con 524288)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 8796093022207)), (.x28, some (con 10))]⟩

def hdr10Sub : Site := ⟨250517, header10.env⟩
def hdr10Jal : Site := ⟨250525, height10.env⟩
theorem entry10 : Path 0 header10 height10 10 0 :=
  ((bnePass0 (a := header10) (b := hdr10Sub) .x19 .x28 40 10 (by decide) rfl rfl rfl rfl (by decide) (by decide +kernel)).join
   (plain (c := 8) (q := 0) (a := hdr10Sub) (b := hdr10Jal) 8 rfl (by decide) (by decide +kernel))).join
  (jal0 (a := hdr10Jal) (b := height10) 2051956 (by decide) rfl rfl (by decide +kernel))
private theorem l10c0 : SegC 15 7 239226 352 loop10Body.env loop10Mid1 1024 96 := SegC.of (by decide +kernel)
private theorem l10c1 : SegC 15 7 239578 352 loop10Mid1 loop10Mid2 1024 96 := SegC.of (by decide +kernel)
private theorem l10c2 : SegC 15 7 239930 352 loop10Mid2 loop10Mid3 1024 96 := SegC.of (by decide +kernel)
private theorem l10c3 : SegC 15 7 240282 355 loop10Mid3 loop10Step 1027 96 := SegC.of (by decide +kernel)
theorem loop10Inner : Path 15 loop10Body loop10Latch 32792 3072 :=
  unrollS (c := 4099) (q := 384) 7 1411 loop10Step
    rfl (by decide) loop9Period ((l10c0.join l10c1).join (l10c2.join l10c3))
    (by decide +kernel) (by decide +kernel)
theorem loop10 : Path 0 height10 header11 524703 49152 :=
  outerJ (a₀ := height10) (a := loop10Body) (latch := loop10Latch) (b := header11) 15 .x9 .x18 2051996 rfl (by decide +kernel) loop10Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312860672,65536,0⟩ rfl
      have hz := h .x18 (con 4313843712) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height11 : Site := ⟨250536, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 268)), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x20, some (con 262144)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x9, some (con 4312270848)), (.x17, some (con 4312008704)), (.x22, some (con 4312274944))]⟩
def loop11Body : Site := ⟨250536, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 268)), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x20, some (con 262144)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x9, some ⟨4312270848,16384,8192⟩), (.x17, some ⟨4312008704,8192,4096⟩), (.x22, some ⟨4312274944,16384,8192⟩)]⟩
def loop11Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 268)), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x20, some (con 262144)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4312007648,8192,4096⟩), (.x9, some ⟨4312270848,16384,8192⟩), (.x17, some ⟨4312008704,8192,4096⟩), (.x22, some ⟨4312274944,16384,8192⟩)]
def loop11Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 268)), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x20, some (con 262144)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4312008672,8192,4096⟩), (.x9, some ⟨4312270848,16384,8192⟩), (.x17, some ⟨4312008704,8192,4096⟩), (.x22, some ⟨4312274944,16384,8192⟩)]
def loop11Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 268)), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x20, some (con 262144)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4312009696,8192,4096⟩), (.x9, some ⟨4312270848,16384,8192⟩), (.x17, some ⟨4312008704,8192,4096⟩), (.x22, some ⟨4312274944,16384,8192⟩)]
def loop11Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 268)), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x20, some (con 262144)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4312010720,8192,4096⟩), (.x9, some ⟨4312279040,16384,8192⟩), (.x17, some ⟨4312012800,8192,4096⟩), (.x22, some ⟨4312283136,16384,8192⟩)]
def loop11Latch : Site := ⟨254126, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 268)), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x20, some (con 262144)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x9, some ⟨4312287232,16384,0⟩), (.x17, some ⟨4312016896,8192,0⟩), (.x22, some ⟨4312291328,16384,0⟩)]⟩
def header12 : Site := ⟨254128, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 268)), (.x17, some (con 4312270848)), (.x19, some (con 12)), (.x20, some (con 262144)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12))]⟩

def hdr11Sub : Site := ⟨250526, header11.env⟩
theorem entry11 : Path 0 header11 height11 11 0 :=
  (bneTake0 (a := header11) (b := hdr11Sub) .x19 .x28 40 11 10 (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)).join
  (plain (c := 10) (q := 0) (a := hdr11Sub) (b := height11) 10 rfl (by decide) (by decide +kernel))
private theorem l11c0 : SegC 31 1 250536 448 loop11Body.env loop11Mid1 1792 192 := SegC.of (by decide +kernel)
private theorem l11c1 : SegC 31 1 250984 448 loop11Mid1 loop11Mid2 1792 192 := SegC.of (by decide +kernel)
private theorem l11c2 : SegC 31 1 251432 448 loop11Mid2 loop11Mid3 1792 192 := SegC.of (by decide +kernel)
private theorem l11c3 : SegC 31 1 251880 451 loop11Mid3 loop11Step 1795 192 := SegC.of (by decide +kernel)
theorem loop11Inner : Path 31 loop11Body loop11Latch 14342 1536 :=
  unrollS (c := 7171) (q := 768) 1 1795 loop11Step
    rfl (by decide) loop11Period ((l11c0.join l11c1).join (l11c2.join l11c3))
    (by decide +kernel) (by decide +kernel)
theorem loop11 : Path 0 height11 header12 459007 49152 :=
  outerJ (a₀ := height11) (a := loop11Body) (latch := loop11Latch) (b := header12) 31 .x9 .x18 2082788 rfl (by decide +kernel) loop11Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312287232,16384,0⟩ rfl
      have hz := h .x18 (con 4312795136) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height12 : Site := ⟨250536, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 269)), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x20, some (con 131072)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x9, some (con 4312008704)), (.x17, some (con 4311877632)), (.x22, some (con 4312012800))]⟩
def loop12Body : Site := ⟨250536, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 269)), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x20, some (con 131072)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x9, some ⟨4312008704,16384,8192⟩), (.x17, some ⟨4311877632,8192,4096⟩), (.x22, some ⟨4312012800,16384,8192⟩)]⟩
def loop12Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 269)), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x20, some (con 131072)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4311876576,8192,4096⟩), (.x9, some ⟨4312008704,16384,8192⟩), (.x17, some ⟨4311877632,8192,4096⟩), (.x22, some ⟨4312012800,16384,8192⟩)]
def loop12Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 269)), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x20, some (con 131072)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4311877600,8192,4096⟩), (.x9, some ⟨4312008704,16384,8192⟩), (.x17, some ⟨4311877632,8192,4096⟩), (.x22, some ⟨4312012800,16384,8192⟩)]
def loop12Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 269)), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x20, some (con 131072)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4311878624,8192,4096⟩), (.x9, some ⟨4312008704,16384,8192⟩), (.x17, some ⟨4311877632,8192,4096⟩), (.x22, some ⟨4312012800,16384,8192⟩)]
def loop12Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 269)), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x20, some (con 131072)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4311879648,8192,4096⟩), (.x9, some ⟨4312016896,16384,8192⟩), (.x17, some ⟨4311881728,8192,4096⟩), (.x22, some ⟨4312020992,16384,8192⟩)]
def loop12Latch : Site := ⟨254126, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 269)), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x20, some (con 131072)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12)), (.x9, some ⟨4312025088,16384,0⟩), (.x17, some ⟨4311885824,8192,0⟩), (.x22, some ⟨4312029184,16384,0⟩)]⟩
def header13 : Site := ⟨254128, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 269)), (.x17, some (con 4312008704)), (.x19, some (con 13)), (.x20, some (con 131072)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 2199023255551)), (.x28, some (con 12))]⟩

def hdr12Sub : Site := ⟨254129, header12.env⟩
def hdr12Jal : Site := ⟨254137, height12.env⟩
theorem entry12 : Path 0 header12 height12 10 0 :=
  ((bnePass0 (a := header12) (b := hdr12Sub) .x19 .x28 40 12 (by decide) rfl rfl rfl rfl (by decide) (by decide +kernel)).join
   (plain (c := 8) (q := 0) (a := hdr12Sub) (b := hdr12Jal) 8 rfl (by decide) (by decide +kernel))).join
  (jal0 (a := hdr12Jal) (b := height12) 2082748 (by decide) rfl rfl (by decide +kernel))
private theorem l12c0 : SegC 15 1 250536 448 loop12Body.env loop12Mid1 1792 192 := SegC.of (by decide +kernel)
private theorem l12c1 : SegC 15 1 250984 448 loop12Mid1 loop12Mid2 1792 192 := SegC.of (by decide +kernel)
private theorem l12c2 : SegC 15 1 251432 448 loop12Mid2 loop12Mid3 1792 192 := SegC.of (by decide +kernel)
private theorem l12c3 : SegC 15 1 251880 451 loop12Mid3 loop12Step 1795 192 := SegC.of (by decide +kernel)
theorem loop12Inner : Path 15 loop12Body loop12Latch 14342 1536 :=
  unrollS (c := 7171) (q := 768) 1 1795 loop12Step
    rfl (by decide) loop11Period ((l12c0.join l12c1).join (l12c2.join l12c3))
    (by decide +kernel) (by decide +kernel)
theorem loop12 : Path 0 height12 header13 229503 24576 :=
  outerJ (a₀ := height12) (a := loop12Body) (latch := loop12Latch) (b := header13) 15 .x9 .x18 2082788 rfl (by decide +kernel) loop12Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312025088,16384,0⟩ rfl
      have hz := h .x18 (con 4312270848) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height13 : Site := ⟨254147, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 270)), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x20, some (con 65536)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 549755813887)), (.x28, some (con 12)), (.x9, some (con 4311877632)), (.x17, some (con 4311812096)), (.x22, some (con 4311881728))]⟩
def loop13Body : Site := ⟨254147, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 270)), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x20, some (con 65536)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 549755813887)), (.x28, some (con 12)), (.x9, some ⟨4311877632,8192,8192⟩), (.x17, some ⟨4311812096,4096,4096⟩), (.x22, some ⟨4311881728,8192,8192⟩)]⟩
def loop13Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 270)), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x20, some (con 65536)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 549755813887)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4311811040,4096,4096⟩), (.x9, some ⟨4311877632,8192,8192⟩), (.x17, some ⟨4311812096,4096,4096⟩), (.x22, some ⟨4311881728,8192,8192⟩)]
def loop13Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 270)), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x20, some (con 65536)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 549755813887)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4311812064,4096,4096⟩), (.x9, some ⟨4311877632,8192,8192⟩), (.x17, some ⟨4311812096,4096,4096⟩), (.x22, some ⟨4311881728,8192,8192⟩)]
def loop13Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 270)), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x20, some (con 65536)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 549755813887)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4311813088,4096,4096⟩), (.x9, some ⟨4311877632,8192,8192⟩), (.x17, some ⟨4311812096,4096,4096⟩), (.x22, some ⟨4311881728,8192,8192⟩)]
def loop13Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 270)), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x20, some (con 65536)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 549755813887)), (.x28, some (con 12)), (.x10, some (con 0)), (.x12, some ⟨4311814112,4096,4096⟩), (.x9, some ⟨4311885824,8192,8192⟩), (.x17, some ⟨4311816192,4096,4096⟩), (.x22, some ⟨4311889920,8192,8192⟩)]
def loop13Latch : Site := ⟨256710, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 270)), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x20, some (con 65536)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 549755813887)), (.x28, some (con 12)), (.x9, some ⟨4311885824,8192,0⟩), (.x17, some ⟨4311816192,4096,0⟩), (.x22, some ⟨4311889920,8192,0⟩)]⟩
def header14 : Site := ⟨256712, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 270)), (.x17, some (con 4311877632)), (.x19, some (con 14)), (.x20, some (con 65536)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 549755813887)), (.x28, some (con 12))]⟩

def hdr13Sub : Site := ⟨254138, header13.env⟩
theorem entry13 : Path 0 header13 height13 10 0 :=
  (bneTake0 (a := header13) (b := hdr13Sub) .x19 .x28 40 13 12 (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)).join
  (plain (c := 9) (q := 0) (a := hdr13Sub) (b := height13) 9 rfl (by decide) (by decide +kernel))
private theorem l13c0 : SegC 15 0 254147 640 loop13Body.env loop13Mid1 3328 384 := SegC.of (by decide +kernel)
private theorem l13c1 : SegC 15 0 254787 640 loop13Mid1 loop13Mid2 3328 384 := SegC.of (by decide +kernel)
private theorem l13c2 : SegC 15 0 255427 640 loop13Mid2 loop13Mid3 3328 384 := SegC.of (by decide +kernel)
private theorem l13c3 : SegC 15 0 256067 643 loop13Mid3 loop13Step 3331 384 := SegC.of (by decide +kernel)
theorem loop13Inner : Path 15 loop13Body loop13Latch 13315 1536 :=
  unrollS (c := 13315) (q := 1536) 0 2563 loop13Step
    rfl (by decide) loop13Period ((l13c0.join l13c1).join (l13c2.join l13c3))
    (by decide +kernel) (by decide +kernel)
theorem loop13 : Path 0 height13 header14 213071 24576 :=
  outerJ (a₀ := height13) (a := loop13Body) (latch := loop13Latch) (b := header14) 15 .x9 .x18 2086896 rfl (by decide +kernel) loop13Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311885824,8192,0⟩ rfl
      have hz := h .x18 (con 4312008704) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height14 : Site := ⟨256722, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 271)), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x20, some (con 32768)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x9, some (con 4311812096)), (.x17, some (con 4311779328)), (.x22, some (con 4311816192))]⟩
def loop14Body : Site := ⟨256722, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 271)), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x20, some (con 32768)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x9, some ⟨4311812096,8192,8192⟩), (.x17, some ⟨4311779328,4096,4096⟩), (.x22, some ⟨4311816192,8192,8192⟩)]⟩
def loop14Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 271)), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x20, some (con 32768)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311778272,4096,4096⟩), (.x9, some ⟨4311812096,8192,8192⟩), (.x17, some ⟨4311779328,4096,4096⟩), (.x22, some ⟨4311816192,8192,8192⟩)]
def loop14Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 271)), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x20, some (con 32768)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311779296,4096,4096⟩), (.x9, some ⟨4311812096,8192,8192⟩), (.x17, some ⟨4311779328,4096,4096⟩), (.x22, some ⟨4311816192,8192,8192⟩)]
def loop14Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 271)), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x20, some (con 32768)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311780320,4096,4096⟩), (.x9, some ⟨4311812096,8192,8192⟩), (.x17, some ⟨4311779328,4096,4096⟩), (.x22, some ⟨4311816192,8192,8192⟩)]
def loop14Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 271)), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x20, some (con 32768)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311781344,4096,4096⟩), (.x9, some ⟨4311820288,8192,8192⟩), (.x17, some ⟨4311783424,4096,4096⟩), (.x22, some ⟨4311824384,8192,8192⟩)]
def loop14Latch : Site := ⟨259925, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 271)), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x20, some (con 32768)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x9, some ⟨4311820288,8192,0⟩), (.x17, some ⟨4311783424,4096,0⟩), (.x22, some ⟨4311824384,8192,0⟩)]⟩
def header15 : Site := ⟨259927, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 271)), (.x17, some (con 4311812096)), (.x19, some (con 15)), (.x20, some (con 32768)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17))]⟩

theorem entry14 : Path 0 header14 height14 10 0 := plain 10 rfl (by decide) (by decide +kernel)
private theorem l14c0 : SegC 7 0 256722 800 loop14Body.env loop14Mid1 4608 544 := SegC.of (by decide +kernel)
private theorem l14c1 : SegC 7 0 257522 800 loop14Mid1 loop14Mid2 4608 544 := SegC.of (by decide +kernel)
private theorem l14c2 : SegC 7 0 258322 800 loop14Mid2 loop14Mid3 4608 544 := SegC.of (by decide +kernel)
private theorem l14c3 : SegC 7 0 259122 803 loop14Mid3 loop14Step 4611 544 := SegC.of (by decide +kernel)
theorem loop14Inner : Path 7 loop14Body loop14Latch 18435 2176 :=
  unrollS (c := 18435) (q := 2176) 0 3203 loop14Step
    rfl (by decide) loop14Period ((l14c0.join l14c1).join (l14c2.join l14c3))
    (by decide +kernel) (by decide +kernel)
theorem loop14 : Path 0 height14 header15 147495 17408 :=
  outerJ (a₀ := height14) (a := loop14Body) (latch := loop14Latch) (b := header15) 7 .x9 .x18 2084336 rfl (by decide +kernel) loop14Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311820288,8192,0⟩ rfl
      have hz := h .x18 (con 4311877632) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height15 : Site := ⟨256722, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 272)), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x20, some (con 16384)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x9, some (con 4311779328)), (.x17, some (con 4311762944)), (.x22, some (con 4311783424))]⟩
def loop15Body : Site := ⟨256722, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 272)), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x20, some (con 16384)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x9, some ⟨4311779328,8192,8192⟩), (.x17, some ⟨4311762944,4096,4096⟩), (.x22, some ⟨4311783424,8192,8192⟩)]⟩
def loop15Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 272)), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x20, some (con 16384)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311761888,4096,4096⟩), (.x9, some ⟨4311779328,8192,8192⟩), (.x17, some ⟨4311762944,4096,4096⟩), (.x22, some ⟨4311783424,8192,8192⟩)]
def loop15Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 272)), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x20, some (con 16384)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311762912,4096,4096⟩), (.x9, some ⟨4311779328,8192,8192⟩), (.x17, some ⟨4311762944,4096,4096⟩), (.x22, some ⟨4311783424,8192,8192⟩)]
def loop15Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 272)), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x20, some (con 16384)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311763936,4096,4096⟩), (.x9, some ⟨4311779328,8192,8192⟩), (.x17, some ⟨4311762944,4096,4096⟩), (.x22, some ⟨4311783424,8192,8192⟩)]
def loop15Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 272)), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x20, some (con 16384)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311764960,4096,4096⟩), (.x9, some ⟨4311787520,8192,8192⟩), (.x17, some ⟨4311767040,4096,4096⟩), (.x22, some ⟨4311791616,8192,8192⟩)]
def loop15Latch : Site := ⟨259925, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 272)), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x20, some (con 16384)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x9, some ⟨4311787520,8192,0⟩), (.x17, some ⟨4311767040,4096,0⟩), (.x22, some ⟨4311791616,8192,0⟩)]⟩
def header16 : Site := ⟨259927, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 272)), (.x17, some (con 4311779328)), (.x19, some (con 16)), (.x20, some (con 16384)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17))]⟩

def hdr15Sub : Site := ⟨259928, header15.env⟩
def hdr15Jal : Site := ⟨259936, height15.env⟩
theorem entry15 : Path 0 header15 height15 10 0 :=
  ((beqPass0 (a := header15) (b := hdr15Sub) .x19 .x28 40 15 17 (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)).join
   (plain (c := 8) (q := 0) (a := hdr15Sub) (b := hdr15Jal) 8 rfl (by decide) (by decide +kernel))).join
  (jal0 (a := hdr15Jal) (b := height15) 2084296 (by decide) rfl rfl (by decide +kernel))
private theorem l15c0 : SegC 3 0 256722 800 loop15Body.env loop15Mid1 4608 544 := SegC.of (by decide +kernel)
private theorem l15c1 : SegC 3 0 257522 800 loop15Mid1 loop15Mid2 4608 544 := SegC.of (by decide +kernel)
private theorem l15c2 : SegC 3 0 258322 800 loop15Mid2 loop15Mid3 4608 544 := SegC.of (by decide +kernel)
private theorem l15c3 : SegC 3 0 259122 803 loop15Mid3 loop15Step 4611 544 := SegC.of (by decide +kernel)
theorem loop15Inner : Path 3 loop15Body loop15Latch 18435 2176 :=
  unrollS (c := 18435) (q := 2176) 0 3203 loop15Step
    rfl (by decide) loop14Period ((l15c0.join l15c1).join (l15c2.join l15c3))
    (by decide +kernel) (by decide +kernel)
theorem loop15 : Path 0 height15 header16 73747 8704 :=
  outerJ (a₀ := height15) (a := loop15Body) (latch := loop15Latch) (b := header16) 3 .x9 .x18 2084336 rfl (by decide +kernel) loop15Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311787520,8192,0⟩ rfl
      have hz := h .x18 (con 4311812096) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height16 : Site := ⟨256722, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 273)), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x20, some (con 8192)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x9, some (con 4311762944)), (.x17, some (con 4311754752)), (.x22, some (con 4311767040))]⟩
def loop16Body : Site := ⟨256722, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 273)), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x20, some (con 8192)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x9, some ⟨4311762944,8192,8192⟩), (.x17, some ⟨4311754752,4096,4096⟩), (.x22, some ⟨4311767040,8192,8192⟩)]⟩
def loop16Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 273)), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x20, some (con 8192)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311753696,4096,4096⟩), (.x9, some ⟨4311762944,8192,8192⟩), (.x17, some ⟨4311754752,4096,4096⟩), (.x22, some ⟨4311767040,8192,8192⟩)]
def loop16Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 273)), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x20, some (con 8192)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311754720,4096,4096⟩), (.x9, some ⟨4311762944,8192,8192⟩), (.x17, some ⟨4311754752,4096,4096⟩), (.x22, some ⟨4311767040,8192,8192⟩)]
def loop16Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 273)), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x20, some (con 8192)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311755744,4096,4096⟩), (.x9, some ⟨4311762944,8192,8192⟩), (.x17, some ⟨4311754752,4096,4096⟩), (.x22, some ⟨4311767040,8192,8192⟩)]
def loop16Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 273)), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x20, some (con 8192)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x10, some (con 0)), (.x12, some ⟨4311756768,4096,4096⟩), (.x9, some ⟨4311771136,8192,8192⟩), (.x17, some ⟨4311758848,4096,4096⟩), (.x22, some ⟨4311775232,8192,8192⟩)]
def loop16Latch : Site := ⟨259925, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 273)), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x20, some (con 8192)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17)), (.x9, some ⟨4311771136,8192,0⟩), (.x17, some ⟨4311758848,4096,0⟩), (.x22, some ⟨4311775232,8192,0⟩)]⟩
def header17 : Site := ⟨259927, [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x16, some (con 273)), (.x17, some (con 4311762944)), (.x19, some (con 17)), (.x20, some (con 8192)), (.x21, some (con 4311744512)), (.x23, some (con 8192)), (.x27, some (con 274877906943)), (.x28, some (con 17))]⟩

def hdr16Sub : Site := ⟨259928, header16.env⟩
def hdr16Jal : Site := ⟨259936, height16.env⟩
theorem entry16 : Path 0 header16 height16 10 0 :=
  ((beqPass0 (a := header16) (b := hdr16Sub) .x19 .x28 40 16 17 (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)).join
   (plain (c := 8) (q := 0) (a := hdr16Sub) (b := hdr16Jal) 8 rfl (by decide) (by decide +kernel))).join
  (jal0 (a := hdr16Jal) (b := height16) 2084296 (by decide) rfl rfl (by decide +kernel))
private theorem l16c0 : SegC 1 0 256722 800 loop16Body.env loop16Mid1 4608 544 := SegC.of (by decide +kernel)
private theorem l16c1 : SegC 1 0 257522 800 loop16Mid1 loop16Mid2 4608 544 := SegC.of (by decide +kernel)
private theorem l16c2 : SegC 1 0 258322 800 loop16Mid2 loop16Mid3 4608 544 := SegC.of (by decide +kernel)
private theorem l16c3 : SegC 1 0 259122 803 loop16Mid3 loop16Step 4611 544 := SegC.of (by decide +kernel)
theorem loop16Inner : Path 1 loop16Body loop16Latch 18435 2176 :=
  unrollS (c := 18435) (q := 2176) 0 3203 loop16Step
    rfl (by decide) loop14Period ((l16c0.join l16c1).join (l16c2.join l16c3))
    (by decide +kernel) (by decide +kernel)
theorem loop16 : Path 0 height16 header17 36873 4352 :=
  outerJ (a₀ := height16) (a := loop16Body) (latch := loop16Latch) (b := header17) 1 .x9 .x18 2084336 rfl (by decide +kernel) loop16Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311771136,8192,0⟩ rfl
      have hz := h .x18 (con 4311779328) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def hdr17Sub : Site := ⟨259937, header17.env⟩
def height17 : Site := ⟨259942,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311752704,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨4311748608,0,4096⟩), (.x13,some (con 0)), (.x20,some (con 4096)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
def entry17Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311752704)), (.x11,some (con 64)), (.x12,some (con 4311748608)), (.x13,some (con 0)), (.x20,some (con 4096)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]
theorem entry17 : Path 0 header17 height17 6 0 :=
  (beqTake0 (a := header17) (b := hdr17Sub) .x19 .x28 40 17 (by decide) rfl rfl rfl rfl (by decide) (by decide +kernel)).join
  (enter (c := 5) (q := 0) (a := hdr17Sub) (b := height17) 5 entry17Initial rfl (by decide) (by decide +kernel) (by decide +kernel))

def header18 : Site := ⟨260708,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x20,some (con 4096)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
theorem loop17 : Path 0 height17 header18 1662 128 := plain 766 rfl (by decide) (by decide +kernel)

def height18 : Site := ⟨260710,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311748608,0,4096⟩), (.x11,some (con 64)), (.x12,some ⟨4311746560,0,2048⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
def entry18Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311748608)), (.x11,some (con 64)), (.x12,some (con 4311746560)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]
theorem entry18 : Path 0 header18 height18 2 0 := enter 2 entry18Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header19 : Site := ⟨261092, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
theorem loop18 : Path 0 height18 header19 830 64 := plain 382 rfl (by decide) (by decide +kernel)

def height19 : Site := ⟨261094, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311746560,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨4311745536,0,1024⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
def entry19Initial : Env := [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311746560)), (.x11,some (con 64)), (.x12,some (con 4311745536)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]
theorem entry19 : Path 0 header19 height19 2 0 := enter 2 entry19Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header20 : Site := ⟨261284, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
theorem loop19 : Path 0 height19 header20 414 32 := plain 190 rfl (by decide) (by decide +kernel)

def height20 : Site := ⟨261286, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311745536,0,1024⟩), (.x11,some (con 64)), (.x12,some ⟨4311745024,0,512⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
def entry20Initial : Env := [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311745536)), (.x11,some (con 64)), (.x12,some (con 4311745024)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]
theorem entry20 : Path 0 header20 height20 2 0 := enter 2 entry20Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header21 : Site := ⟨261380, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
theorem loop20 : Path 0 height20 header21 206 16 := plain 94 rfl (by decide) (by decide +kernel)

def height21 : Site := ⟨261382, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311745024,0,512⟩), (.x11,some (con 64)), (.x12,some ⟨4311744768,0,256⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
def entry21Initial : Env := [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311745024)), (.x11,some (con 64)), (.x12,some (con 4311744768)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]
theorem entry21 : Path 0 header21 height21 2 0 := enter 2 entry21Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header22 : Site := ⟨261428, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
theorem loop21 : Path 0 height21 header22 102 8 := plain 46 rfl (by decide) (by decide +kernel)

def height22 : Site := ⟨261430, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311744768,0,256⟩), (.x11,some (con 64)), (.x12,some ⟨4311744640,0,128⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
def entry22Initial : Env := [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311744768)), (.x11,some (con 64)), (.x12,some (con 4311744640)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]
theorem entry22 : Path 0 header22 height22 2 0 := enter 2 entry22Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header23 : Site := ⟨261452, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
theorem loop22 : Path 0 height22 header23 50 4 := plain 22 rfl (by decide) (by decide +kernel)

def height23 : Site := ⟨261454, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311744640,0,128⟩), (.x11,some (con 64)), (.x12,some ⟨4311744576,0,64⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
def entry23Initial : Env := [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311744640)), (.x11,some (con 64)), (.x12,some (con 4311744576)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]
theorem entry23 : Path 0 header23 height23 2 0 := enter 2 entry23Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header24 : Site := ⟨261464, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
theorem loop23 : Path 0 height23 header24 24 2 := plain 10 rfl (by decide) (by decide +kernel)

def height24 : Site := ⟨261466, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311744576,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨4311744544,0,32⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
def entry24Initial : Env := [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311744576)), (.x11,some (con 64)), (.x12,some (con 4311744544)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]
theorem entry24 : Path 0 header24 height24 2 0 := enter 2 entry24Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def exitBlock : Site := ⟨261470, [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩
theorem loop24 : Path 0 height24 exitBlock 11 1 := plain 4 rfl (by decide) (by decide +kernel)

def haltSite : Site := ⟨261480, [(.x5,some (con 1)), (.x10,some (con 0))]⟩
theorem rootPath : Path 0 exitBlock haltSite 10 0 := plain 10 rfl (by decide) (by decide +kernel)

theorem upperPath : Path 0 header7 haltSite 5229542 473087 :=
  ((((fusionEntry.join fusionLoop).join ((entry9.join loop9).join (entry10.join (loop10.join entry11)))).join (((loop11.join entry12).join (loop12.join entry13)).join ((loop13.join entry14).join (loop14.join (entry15.join loop15))))).join ((((entry16.join loop16).join (entry17.join loop17)).join ((entry18.join loop18).join (entry19.join (loop19.join entry20)))).join (((loop20.join entry21).join (loop21.join (entry22.join loop22))).join ((entry23.join loop23).join (entry24.join (loop24.join rootPath))))))

end C19B.Prover
