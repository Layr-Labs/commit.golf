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

def height9 : Site := ⟨239225,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4313843712)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4312795136)), (.x18,some (con 4315940864)), (.x19,some (con 10)), (.x21,some (con 4311744512)), (.x22,some (con 4313847808)), (.x23,some (con 8192)), (.x27,some (con 8796093022207))]⟩

def loop9Body : Site := ⟨239225,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4313843712,16384,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312795136,8192,4096⟩), (.x18,some (con 4315940864)), (.x19,some (con 10)), (.x21,some (con 4311744512)), (.x22,some ⟨4313847808,16384,8192⟩), (.x23,some (con 8192)), (.x27,some (con 8796093022207))]⟩

def loop9Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4313843712,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312794080,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312795136,8192,4096⟩), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x21, some (con 4311744512)), (.x22, some ⟨4313847808,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop9Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4313843712,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312795104,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312795136,8192,4096⟩), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x21, some (con 4311744512)), (.x22, some ⟨4313847808,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop9Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4313843712,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312796128,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312795136,8192,4096⟩), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x21, some (con 4311744512)), (.x22, some ⟨4313847808,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop9Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4313851904,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312797152,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312799232,8192,4096⟩), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x21, some (con 4311744512)), (.x22, some ⟨4313856000,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]

def loop9Latch : Site := ⟨242047,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4313860096,16384,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312803328,8192,0⟩), (.x18,some (con 4315940864)), (.x19,some (con 10)), (.x21,some (con 4311744512)), (.x22,some ⟨4313864192,16384,0⟩), (.x23,some (con 8192)), (.x27,some (con 8796093022207))]⟩

def header10 : Site := ⟨242049,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 8796093022207))]⟩

theorem entry9 : Path 0 header9 height9 18 0 :=
  plain 18 rfl (by decide) (by decide +kernel)

private theorem l9c0 : SegC 127 1 239225 352 loop9Body.env loop9Mid1 1024 96 := SegC.of (by decide +kernel)
private theorem l9c1 : SegC 127 1 239577 352 loop9Mid1 loop9Mid2 1024 96 := SegC.of (by decide +kernel)
private theorem l9c2 : SegC 127 1 239929 352 loop9Mid2 loop9Mid3 1024 96 := SegC.of (by decide +kernel)
private theorem l9c3 : SegC 127 1 240281 355 loop9Mid3 loop9Step 1027 96 := SegC.of (by decide +kernel)

theorem loop9Inner : Path 127 loop9Body loop9Latch 8198 768 :=
  unrollS (c := 4099) (q := 384) 1 1411 loop9Step
    rfl (by decide) loop9Period ((l9c0.join l9c1).join (l9c2.join l9c3))
    (by decide +kernel) (by decide +kernel)

theorem loop9 : Path 0 height9 header10 1049599 98304 :=
  outerJ (a₀ := height9) (a := loop9Body) (latch := loop9Latch) (b := header10) 127 .x9 .x18 2085860 rfl (by decide +kernel) loop9Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4313860096,16384,0⟩ rfl
      have hz := h .x18 (con 4315940864) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height10 : Site := ⟨242060,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4312795136)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4312270848)), (.x18,some (con 4313843712)), (.x19,some (con 11)), (.x21,some (con 4311744512)), (.x22,some (con 4312799232)), (.x23,some (con 8192)), (.x27,some (con 8796093022207))]⟩

def loop10Body : Site := ⟨242060,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312795136,8192,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312270848,4096,4096⟩), (.x18,some (con 4313843712)), (.x19,some (con 11)), (.x21,some (con 4311744512)), (.x22,some ⟨4312799232,8192,8192⟩), (.x23,some (con 8192)), (.x27,some (con 8796093022207))]⟩

def loop10Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312795136,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312269792,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312270848,4096,4096⟩), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x21, some (con 4311744512)), (.x22, some ⟨4312799232,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop10Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312795136,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312270816,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312270848,4096,4096⟩), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x21, some (con 4311744512)), (.x22, some ⟨4312799232,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop10Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312795136,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312271840,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312270848,4096,4096⟩), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x21, some (con 4311744512)), (.x22, some ⟨4312799232,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop10Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312803328,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312272864,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312274944,4096,4096⟩), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x21, some (con 4311744512)), (.x22, some ⟨4312807424,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]

def loop10Latch : Site := ⟨243471,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312803328,8192,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312274944,4096,0⟩), (.x18,some (con 4313843712)), (.x19,some (con 11)), (.x21,some (con 4311744512)), (.x22,some ⟨4312807424,8192,0⟩), (.x23,some (con 8192)), (.x27,some (con 8796093022207))]⟩

def header11 : Site := ⟨243473,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 8796093022207))]⟩

theorem entry10 : Path 0 header10 height10 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l10c0 : SegC 127 0 242060 352 loop10Body.env loop10Mid1 1024 96 := SegC.of (by decide +kernel)
private theorem l10c1 : SegC 127 0 242412 352 loop10Mid1 loop10Mid2 1024 96 := SegC.of (by decide +kernel)
private theorem l10c2 : SegC 127 0 242764 352 loop10Mid2 loop10Mid3 1024 96 := SegC.of (by decide +kernel)
private theorem l10c3 : SegC 127 0 243116 355 loop10Mid3 loop10Step 1027 96 := SegC.of (by decide +kernel)

theorem loop10Inner : Path 127 loop10Body loop10Latch 4099 384 :=
  unrollS (c := 4099) (q := 384) 0 1411 loop10Step
    rfl (by decide) loop10Period ((l10c0.join l10c1).join (l10c2.join l10c3))
    (by decide +kernel) (by decide +kernel)

theorem loop10 : Path 0 height10 header11 524927 49152 :=
  outerJ (a₀ := height10) (a := loop10Body) (latch := loop10Latch) (b := header11) 127 .x9 .x18 2091504 rfl (by decide +kernel) loop10Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312803328,8192,0⟩ rfl
      have hz := h .x18 (con 4313843712) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height11 : Site := ⟨243485,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4312270848)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4312008704)), (.x18,some (con 4312795136)), (.x19,some (con 12)), (.x21,some (con 4311744512)), (.x22,some (con 4312274944)), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def loop11Body : Site := ⟨243485,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312270848,8192,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312008704,4096,4096⟩), (.x18,some (con 4312795136)), (.x19,some (con 12)), (.x21,some (con 4311744512)), (.x22,some ⟨4312274944,8192,8192⟩), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def loop11Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312270848,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312007648,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312008704,4096,4096⟩), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x21, some (con 4311744512)), (.x22, some ⟨4312274944,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop11Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312270848,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312008672,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312008704,4096,4096⟩), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x21, some (con 4311744512)), (.x22, some ⟨4312274944,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop11Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312270848,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312009696,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312008704,4096,4096⟩), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x21, some (con 4311744512)), (.x22, some ⟨4312274944,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop11Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312279040,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312010720,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312012800,4096,4096⟩), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x21, some (con 4311744512)), (.x22, some ⟨4312283136,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]

def loop11Latch : Site := ⟨245280,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312279040,8192,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312012800,4096,0⟩), (.x18,some (con 4312795136)), (.x19,some (con 12)), (.x21,some (con 4311744512)), (.x22,some ⟨4312283136,8192,0⟩), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def header12 : Site := ⟨245282,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

theorem entry11 : Path 0 header11 height11 12 0 :=
  plain 12 rfl (by decide) (by decide +kernel)

private theorem l11c0 : SegC 63 0 243485 448 loop11Body.env loop11Mid1 1792 192 := SegC.of (by decide +kernel)
private theorem l11c1 : SegC 63 0 243933 448 loop11Mid1 loop11Mid2 1792 192 := SegC.of (by decide +kernel)
private theorem l11c2 : SegC 63 0 244381 448 loop11Mid2 loop11Mid3 1792 192 := SegC.of (by decide +kernel)
private theorem l11c3 : SegC 63 0 244829 451 loop11Mid3 loop11Step 1795 192 := SegC.of (by decide +kernel)

theorem loop11Inner : Path 63 loop11Body loop11Latch 7171 768 :=
  unrollS (c := 7171) (q := 768) 0 1795 loop11Step
    rfl (by decide) loop11Period ((l11c0.join l11c1).join (l11c2.join l11c3))
    (by decide +kernel) (by decide +kernel)

theorem loop11 : Path 0 height11 header12 459071 49152 :=
  outerJ (a₀ := height11) (a := loop11Body) (latch := loop11Latch) (b := header12) 63 .x9 .x18 2089968 rfl (by decide +kernel) loop11Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312279040,8192,0⟩ rfl
      have hz := h .x18 (con 4312795136) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height12 : Site := ⟨245293,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4312008704)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4311877632)), (.x18,some (con 4312270848)), (.x19,some (con 13)), (.x21,some (con 4311744512)), (.x22,some (con 4312012800)), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def loop12Body : Site := ⟨245293,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312008704,8192,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311877632,4096,4096⟩), (.x18,some (con 4312270848)), (.x19,some (con 13)), (.x21,some (con 4311744512)), (.x22,some ⟨4312012800,8192,8192⟩), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def loop12Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312008704,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311876576,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311877632,4096,4096⟩), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x21, some (con 4311744512)), (.x22, some ⟨4312012800,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop12Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312008704,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311877600,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311877632,4096,4096⟩), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x21, some (con 4311744512)), (.x22, some ⟨4312012800,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop12Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312008704,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311878624,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311877632,4096,4096⟩), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x21, some (con 4311744512)), (.x22, some ⟨4312012800,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop12Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312016896,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311879648,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311881728,4096,4096⟩), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x21, some (con 4311744512)), (.x22, some ⟨4312020992,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]

def loop12Latch : Site := ⟨247088,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312016896,8192,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311881728,4096,0⟩), (.x18,some (con 4312270848)), (.x19,some (con 13)), (.x21,some (con 4311744512)), (.x22,some ⟨4312020992,8192,0⟩), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def header13 : Site := ⟨247090,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

theorem entry12 : Path 0 header12 height12 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l12c0 : SegC 31 0 245293 448 loop12Body.env loop12Mid1 1792 192 := SegC.of (by decide +kernel)
private theorem l12c1 : SegC 31 0 245741 448 loop12Mid1 loop12Mid2 1792 192 := SegC.of (by decide +kernel)
private theorem l12c2 : SegC 31 0 246189 448 loop12Mid2 loop12Mid3 1792 192 := SegC.of (by decide +kernel)
private theorem l12c3 : SegC 31 0 246637 451 loop12Mid3 loop12Step 1795 192 := SegC.of (by decide +kernel)

theorem loop12Inner : Path 31 loop12Body loop12Latch 7171 768 :=
  unrollS (c := 7171) (q := 768) 0 1795 loop12Step
    rfl (by decide) loop12Period ((l12c0.join l12c1).join (l12c2.join l12c3))
    (by decide +kernel) (by decide +kernel)

theorem loop12 : Path 0 height12 header13 229535 24576 :=
  outerJ (a₀ := height12) (a := loop12Body) (latch := loop12Latch) (b := header13) 31 .x9 .x18 2089968 rfl (by decide +kernel) loop12Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312016896,8192,0⟩ rfl
      have hz := h .x18 (con 4312270848) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height13 : Site := ⟨247102,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4311877632)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4311812096)), (.x18,some (con 4312008704)), (.x19,some (con 14)), (.x21,some (con 4311744512)), (.x22,some (con 4311881728)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop13Body : Site := ⟨247102,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311877632,8192,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311812096,4096,4096⟩), (.x18,some (con 4312008704)), (.x19,some (con 14)), (.x21,some (con 4311744512)), (.x22,some ⟨4311881728,8192,8192⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop13Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311877632,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311811040,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311812096,4096,4096⟩), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x21, some (con 4311744512)), (.x22, some ⟨4311881728,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop13Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311877632,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311812064,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311812096,4096,4096⟩), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x21, some (con 4311744512)), (.x22, some ⟨4311881728,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop13Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311877632,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311813088,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311812096,4096,4096⟩), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x21, some (con 4311744512)), (.x22, some ⟨4311881728,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop13Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311885824,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311814112,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311816192,4096,4096⟩), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x21, some (con 4311744512)), (.x22, some ⟨4311889920,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]

def loop13Latch : Site := ⟨249665,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311885824,8192,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311816192,4096,0⟩), (.x18,some (con 4312008704)), (.x19,some (con 14)), (.x21,some (con 4311744512)), (.x22,some ⟨4311889920,8192,0⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def header14 : Site := ⟨249667,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

theorem entry13 : Path 0 header13 height13 12 0 :=
  plain 12 rfl (by decide) (by decide +kernel)

private theorem l13c0 : SegC 15 0 247102 640 loop13Body.env loop13Mid1 3328 384 := SegC.of (by decide +kernel)
private theorem l13c1 : SegC 15 0 247742 640 loop13Mid1 loop13Mid2 3328 384 := SegC.of (by decide +kernel)
private theorem l13c2 : SegC 15 0 248382 640 loop13Mid2 loop13Mid3 3328 384 := SegC.of (by decide +kernel)
private theorem l13c3 : SegC 15 0 249022 643 loop13Mid3 loop13Step 3331 384 := SegC.of (by decide +kernel)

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


def height14 : Site := ⟨249680,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4311812096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4311779328)), (.x18,some (con 4311877632)), (.x19,some (con 15)), (.x21,some (con 4311744512)), (.x22,some (con 4311816192)), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

def loop14Body : Site := ⟨249680,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311812096,8192,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311779328,4096,4096⟩), (.x18,some (con 4311877632)), (.x19,some (con 15)), (.x21,some (con 4311744512)), (.x22,some ⟨4311816192,8192,8192⟩), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

def loop14Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311812096,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311778272,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311779328,4096,4096⟩), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x21, some (con 4311744512)), (.x22, some ⟨4311816192,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop14Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311812096,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311779296,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311779328,4096,4096⟩), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x21, some (con 4311744512)), (.x22, some ⟨4311816192,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop14Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311812096,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311780320,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311779328,4096,4096⟩), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x21, some (con 4311744512)), (.x22, some ⟨4311816192,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop14Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311820288,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311781344,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311783424,4096,4096⟩), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x21, some (con 4311744512)), (.x22, some ⟨4311824384,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]

def loop14Latch : Site := ⟨252883,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311820288,8192,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311783424,4096,0⟩), (.x18,some (con 4311877632)), (.x19,some (con 15)), (.x21,some (con 4311744512)), (.x22,some ⟨4311824384,8192,0⟩), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

def header15 : Site := ⟨252885,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

theorem entry14 : Path 0 header14 height14 13 0 :=
  plain 13 rfl (by decide) (by decide +kernel)

private theorem l14c0 : SegC 7 0 249680 800 loop14Body.env loop14Mid1 4608 544 := SegC.of (by decide +kernel)
private theorem l14c1 : SegC 7 0 250480 800 loop14Mid1 loop14Mid2 4608 544 := SegC.of (by decide +kernel)
private theorem l14c2 : SegC 7 0 251280 800 loop14Mid2 loop14Mid3 4608 544 := SegC.of (by decide +kernel)
private theorem l14c3 : SegC 7 0 252080 803 loop14Mid3 loop14Step 4611 544 := SegC.of (by decide +kernel)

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


def height15 : Site := ⟨252896,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4311779328)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4311762944)), (.x18,some (con 4311812096)), (.x19,some (con 16)), (.x21,some (con 4311744512)), (.x22,some (con 4311783424)), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

def loop15Body : Site := ⟨252896,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311779328,8192,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311762944,4096,4096⟩), (.x18,some (con 4311812096)), (.x19,some (con 16)), (.x21,some (con 4311744512)), (.x22,some ⟨4311783424,8192,8192⟩), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

def loop15Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311779328,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311761888,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311762944,4096,4096⟩), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x21, some (con 4311744512)), (.x22, some ⟨4311783424,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop15Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311779328,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311762912,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311762944,4096,4096⟩), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x21, some (con 4311744512)), (.x22, some ⟨4311783424,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop15Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311779328,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311763936,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311762944,4096,4096⟩), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x21, some (con 4311744512)), (.x22, some ⟨4311783424,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop15Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311787520,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311764960,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311767040,4096,4096⟩), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x21, some (con 4311744512)), (.x22, some ⟨4311791616,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]

def loop15Latch : Site := ⟨256099,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311787520,8192,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311767040,4096,0⟩), (.x18,some (con 4311812096)), (.x19,some (con 16)), (.x21,some (con 4311744512)), (.x22,some ⟨4311791616,8192,0⟩), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

def header16 : Site := ⟨256101,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

theorem entry15 : Path 0 header15 height15 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l15c0 : SegC 3 0 252896 800 loop15Body.env loop15Mid1 4608 544 := SegC.of (by decide +kernel)
private theorem l15c1 : SegC 3 0 253696 800 loop15Mid1 loop15Mid2 4608 544 := SegC.of (by decide +kernel)
private theorem l15c2 : SegC 3 0 254496 800 loop15Mid2 loop15Mid3 4608 544 := SegC.of (by decide +kernel)
private theorem l15c3 : SegC 3 0 255296 803 loop15Mid3 loop15Step 4611 544 := SegC.of (by decide +kernel)

theorem loop15Inner : Path 3 loop15Body loop15Latch 18435 2176 :=
  unrollS (c := 18435) (q := 2176) 0 3203 loop15Step
    rfl (by decide) loop15Period ((l15c0.join l15c1).join (l15c2.join l15c3))
    (by decide +kernel) (by decide +kernel)

theorem loop15 : Path 0 height15 header16 73747 8704 :=
  outerJ (a₀ := height15) (a := loop15Body) (latch := loop15Latch) (b := header16) 3 .x9 .x18 2084336 rfl (by decide +kernel) loop15Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311787520,8192,0⟩ rfl
      have hz := h .x18 (con 4311812096) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height16 : Site := ⟨256112,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4311762944)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4311754752)), (.x18,some (con 4311779328)), (.x19,some (con 17)), (.x21,some (con 4311744512)), (.x22,some (con 4311767040)), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

def loop16Body : Site := ⟨256112,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311762944,8192,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311754752,4096,4096⟩), (.x18,some (con 4311779328)), (.x19,some (con 17)), (.x21,some (con 4311744512)), (.x22,some ⟨4311767040,8192,8192⟩), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

def loop16Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311762944,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311753696,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311754752,4096,4096⟩), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x21, some (con 4311744512)), (.x22, some ⟨4311767040,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop16Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311762944,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311754720,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311754752,4096,4096⟩), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x21, some (con 4311744512)), (.x22, some ⟨4311767040,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop16Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311762944,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311755744,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311754752,4096,4096⟩), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x21, some (con 4311744512)), (.x22, some ⟨4311767040,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop16Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311771136,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311756768,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311758848,4096,4096⟩), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x21, some (con 4311744512)), (.x22, some ⟨4311775232,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]

def loop16Latch : Site := ⟨259315,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311771136,8192,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311758848,4096,0⟩), (.x18,some (con 4311779328)), (.x19,some (con 17)), (.x21,some (con 4311744512)), (.x22,some ⟨4311775232,8192,0⟩), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

def header17 : Site := ⟨259317,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 274877906943))]⟩

theorem entry16 : Path 0 header16 height16 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l16c0 : SegC 1 0 256112 800 loop16Body.env loop16Mid1 4608 544 := SegC.of (by decide +kernel)
private theorem l16c1 : SegC 1 0 256912 800 loop16Mid1 loop16Mid2 4608 544 := SegC.of (by decide +kernel)
private theorem l16c2 : SegC 1 0 257712 800 loop16Mid2 loop16Mid3 4608 544 := SegC.of (by decide +kernel)
private theorem l16c3 : SegC 1 0 258512 803 loop16Mid3 loop16Step 4611 544 := SegC.of (by decide +kernel)

theorem loop16Inner : Path 1 loop16Body loop16Latch 18435 2176 :=
  unrollS (c := 18435) (q := 2176) 0 3203 loop16Step
    rfl (by decide) loop16Period ((l16c0.join l16c1).join (l16c2.join l16c3))
    (by decide +kernel) (by decide +kernel)

theorem loop16 : Path 0 height16 header17 36873 4352 :=
  outerJ (a₀ := height16) (a := loop16Body) (latch := loop16Latch) (b := header17) 1 .x9 .x18 2084336 rfl (by decide +kernel) loop16Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311771136,8192,0⟩ rfl
      have hz := h .x18 (con 4311779328) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height17 : Site := ⟨259322,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311752704,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨4311748608,0,4096⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry17Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311752704)), (.x11,some (con 64)), (.x12,some (con 4311748608)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry17 : Path 0 header17 height17 5 0 :=
  enter 5 entry17Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header18 : Site := ⟨260088,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop17 : Path 0 height17 header18 1662 128 :=
  plain 766 rfl (by decide) (by decide +kernel)


def height18 : Site := ⟨260091,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311748608,0,4096⟩), (.x11,some (con 64)), (.x12,some ⟨4311746560,0,2048⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry18Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311748608)), (.x11,some (con 64)), (.x12,some (con 4311746560)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry18 : Path 0 header18 height18 3 0 :=
  enter 3 entry18Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header19 : Site := ⟨260473,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop18 : Path 0 height18 header19 830 64 :=
  plain 382 rfl (by decide) (by decide +kernel)


def height19 : Site := ⟨260475,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311746560,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨4311745536,0,1024⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry19Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311746560)), (.x11,some (con 64)), (.x12,some (con 4311745536)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry19 : Path 0 header19 height19 2 0 :=
  enter 2 entry19Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header20 : Site := ⟨260665,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop19 : Path 0 height19 header20 414 32 :=
  plain 190 rfl (by decide) (by decide +kernel)


def height20 : Site := ⟨260667,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311745536,0,1024⟩), (.x11,some (con 64)), (.x12,some ⟨4311745024,0,512⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry20Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311745536)), (.x11,some (con 64)), (.x12,some (con 4311745024)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry20 : Path 0 header20 height20 2 0 :=
  enter 2 entry20Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header21 : Site := ⟨260761,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop20 : Path 0 height20 header21 206 16 :=
  plain 94 rfl (by decide) (by decide +kernel)


def height21 : Site := ⟨260763,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311745024,0,512⟩), (.x11,some (con 64)), (.x12,some ⟨4311744768,0,256⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry21Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311745024)), (.x11,some (con 64)), (.x12,some (con 4311744768)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry21 : Path 0 header21 height21 2 0 :=
  enter 2 entry21Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header22 : Site := ⟨260809,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop21 : Path 0 height21 header22 102 8 :=
  plain 46 rfl (by decide) (by decide +kernel)


def height22 : Site := ⟨260811,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311744768,0,256⟩), (.x11,some (con 64)), (.x12,some ⟨4311744640,0,128⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry22Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311744768)), (.x11,some (con 64)), (.x12,some (con 4311744640)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry22 : Path 0 header22 height22 2 0 :=
  enter 2 entry22Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header23 : Site := ⟨260833,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop22 : Path 0 height22 header23 50 4 :=
  plain 22 rfl (by decide) (by decide +kernel)


def height23 : Site := ⟨260835,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311744640,0,128⟩), (.x11,some (con 64)), (.x12,some ⟨4311744576,0,64⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry23Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311744640)), (.x11,some (con 64)), (.x12,some (con 4311744576)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry23 : Path 0 header23 height23 2 0 :=
  enter 2 entry23Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header24 : Site := ⟨260845,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop23 : Path 0 height23 header24 24 2 :=
  plain 10 rfl (by decide) (by decide +kernel)


def height24 : Site := ⟨260847,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311744576,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨4311744544,0,32⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry24Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311744576)), (.x11,some (con 64)), (.x12,some (con 4311744544)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry24 : Path 0 header24 height24 2 0 :=
  enter 2 entry24Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def exitBlock : Site := ⟨260851,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop24 : Path 0 height24 exitBlock 11 1 :=
  plain 4 rfl (by decide) (by decide +kernel)


def haltSite : Site := ⟨260861,
  [(.x5,some (con 1)), (.x10,some (con 0))]⟩

theorem rootPath : Path 0 exitBlock haltSite 10 0 :=
  plain 10 rfl (by decide) (by decide +kernel)

theorem upperPath : Path 0 header7 haltSite 5230063 473087 :=
  ((((fusionEntry.join fusionLoop).join ((entry9.join loop9).join (entry10.join (loop10.join entry11)))).join (((loop11.join entry12).join (loop12.join entry13)).join ((loop13.join entry14).join (loop14.join (entry15.join loop15))))).join ((((entry16.join loop16).join (entry17.join loop17)).join ((entry18.join loop18).join (entry19.join (loop19.join entry20)))).join (((loop20.join entry21).join (loop21.join (entry22.join loop22))).join ((entry23.join loop23).join (entry24.join (loop24.join rootPath))))))

end C19B.Prover
