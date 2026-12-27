import CommitGolfCandidate.C19B.Tile

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def height7 : Site := ⟨192576,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4848661456)), (.x11,some (con 64)), (.x12,some (con 4315938816)), (.x13,some (con 0)), (.x18,some (con 16928256976)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663)), (.x28,some (con 92160))]⟩

def loop7Body : Site := ⟨192576,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4848661456,94371840,92160⟩), (.x11,some (con 64)), (.x12,some ⟨4315938816,32768,32⟩), (.x13,some (con 0)), (.x18,some (con 16928256976)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663)), (.x28,some (con 92160))]⟩

def loop7Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4848753616,94371840,92160⟩), (.x11,some (con 64)), (.x12,some ⟨4315938848,32768,32⟩), (.x13,some (con 0)), (.x18,some (con 16928256976)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663)), (.x28,some (con 92160))]

def loop7Latch : Site := ⟨198720,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4943033296,94371840,0⟩), (.x11,some (con 64)), (.x12,some ⟨4315971584,32768,0⟩), (.x13,some (con 0)), (.x18,some (con 16928256976)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663)), (.x28,some (con 92160))]⟩

def header8 : Site := ⟨198722,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem entry7 : Path 0 header7 height7 13 0 :=
  plain 13 rfl (by decide) (by decide +kernel)

theorem loop7Inner : Path 127 loop7Body loop7Latch 13312 1024 :=
  unroll (c := 13) (q := 1) 1023 6 loop7Step rfl (by decide) loop7Period
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem loop7 : Path 0 height7 header8 1704191 131072 :=
  outerJ (a₀ := height7) (a := loop7Body) (latch := loop7Latch) (b := header8) 127 .x10 .x18 2072572 rfl (by decide +kernel) loop7Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x10 ⟨4943033296,94371840,0⟩ rfl
      have hz := h .x18 (con 16928256976) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height8 : Site := ⟨198727,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4315938816)), (.x11,some (con 64)), (.x12,some (con 4313841664)), (.x13,some (con 0)), (.x18,some (con 4320133120)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def loop8Body : Site := ⟨198727,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4315938816,131072,64⟩), (.x11,some (con 64)), (.x12,some ⟨4313841664,65536,32⟩), (.x13,some (con 0)), (.x18,some (con 4320133120)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def loop8Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4315938880,131072,64⟩), (.x11,some (con 64)), (.x12,some ⟨4313841696,65536,32⟩), (.x13,some (con 0)), (.x18,some (con 4320133120)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

def loop8Latch : Site := ⟨211015,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4316069888,131072,0⟩), (.x11,some (con 64)), (.x12,some ⟨4313907200,65536,0⟩), (.x13,some (con 0)), (.x18,some (con 4320133120)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def header9 : Site := ⟨211017,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem entry8 : Path 0 header8 height8 5 0 :=
  plain 5 rfl (by decide) (by decide +kernel)

theorem loop8Inner : Path 31 loop8Body loop8Latch 26624 2048 :=
  unroll (c := 13) (q := 1) 2047 6 loop8Step rfl (by decide) loop8Period
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem loop8 : Path 0 height8 header9 852031 65536 :=
  outerJ (a₀ := height8) (a := loop8Body) (latch := loop8Latch) (b := header9) 31 .x10 .x18 2047996 rfl (by decide +kernel) loop8Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x10 ⟨4316069888,131072,0⟩ rfl
      have hz := h .x18 (con 4320133120) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height9 : Site := ⟨211033,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4313843712)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4312795136)), (.x18,some (con 4315940864)), (.x19,some (con 10)), (.x21,some (con 4311744512)), (.x22,some (con 4313847808)), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def loop9Body : Site := ⟨211033,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4313843712,65536,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312795136,32768,4096⟩), (.x18,some (con 4315940864)), (.x19,some (con 10)), (.x21,some (con 4311744512)), (.x22,some ⟨4313847808,65536,8192⟩), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def loop9Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4313843712,65536,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312794080,32768,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312795136,32768,4096⟩), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x21, some (con 4311744512)), (.x22, some ⟨4313847808,65536,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop9Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4313843712,65536,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312795104,32768,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312795136,32768,4096⟩), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x21, some (con 4311744512)), (.x22, some ⟨4313847808,65536,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop9Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4313843712,65536,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312796128,32768,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312795136,32768,4096⟩), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x21, some (con 4311744512)), (.x22, some ⟨4313847808,65536,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop9Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4313851904,65536,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312797152,32768,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312799232,32768,4096⟩), (.x18, some (con 4315940864)), (.x19, some (con 10)), (.x21, some (con 4311744512)), (.x22, some ⟨4313856000,65536,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]

def loop9Latch : Site := ⟨225393,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4313909248,65536,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312827904,32768,0⟩), (.x18,some (con 4315940864)), (.x19,some (con 10)), (.x21,some (con 4311744512)), (.x22,some ⟨4313913344,65536,0⟩), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def header10 : Site := ⟨225395,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

theorem entry9 : Path 0 header9 height9 16 0 :=
  plain 16 rfl (by decide) (by decide +kernel)

private theorem l9c0 : SegC 31 7 211033 448 loop9Body.env loop9Mid1 1792 192 := SegC.of (by decide +kernel)
private theorem l9c1 : SegC 31 7 211481 448 loop9Mid1 loop9Mid2 1792 192 := SegC.of (by decide +kernel)
private theorem l9c2 : SegC 31 7 211929 448 loop9Mid2 loop9Mid3 1792 192 := SegC.of (by decide +kernel)
private theorem l9c3 : SegC 31 7 212377 451 loop9Mid3 loop9Step 1795 192 := SegC.of (by decide +kernel)

theorem loop9Inner : Path 31 loop9Body loop9Latch 57368 6144 :=
  unrollS (c := 7171) (q := 768) 7 1795 loop9Step
    rfl (by decide) loop9Period ((l9c0.join l9c1).join (l9c2.join l9c3))
    (by decide +kernel) (by decide +kernel)

theorem loop9 : Path 0 height9 header10 1835839 196608 :=
  outerJ (a₀ := height9) (a := loop9Body) (latch := loop9Latch) (b := header10) 31 .x9 .x18 2039708 rfl (by decide +kernel) loop9Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4313909248,65536,0⟩ rfl
      have hz := h .x18 (con 4315940864) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height10 : Site := ⟨225406,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4312795136)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4312270848)), (.x18,some (con 4313843712)), (.x19,some (con 11)), (.x21,some (con 4311744512)), (.x22,some (con 4312799232)), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def loop10Body : Site := ⟨225406,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312795136,32768,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312270848,16384,4096⟩), (.x18,some (con 4313843712)), (.x19,some (con 11)), (.x21,some (con 4311744512)), (.x22,some ⟨4312799232,32768,8192⟩), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def loop10Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312795136,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312269792,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312270848,16384,4096⟩), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x21, some (con 4311744512)), (.x22, some ⟨4312799232,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop10Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312795136,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312270816,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312270848,16384,4096⟩), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x21, some (con 4311744512)), (.x22, some ⟨4312799232,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop10Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312795136,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312271840,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312270848,16384,4096⟩), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x21, some (con 4311744512)), (.x22, some ⟨4312799232,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop10Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312803328,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312272864,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312274944,16384,4096⟩), (.x18, some (con 4313843712)), (.x19, some (con 11)), (.x21, some (con 4311744512)), (.x22, some ⟨4312807424,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]

def loop10Latch : Site := ⟨232586,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312827904,32768,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312287232,16384,0⟩), (.x18,some (con 4313843712)), (.x19,some (con 11)), (.x21,some (con 4311744512)), (.x22,some ⟨4312832000,32768,0⟩), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

def header11 : Site := ⟨232588,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 2199023255551))]⟩

theorem entry10 : Path 0 header10 height10 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l10c0 : SegC 31 3 225406 448 loop10Body.env loop10Mid1 1792 192 := SegC.of (by decide +kernel)
private theorem l10c1 : SegC 31 3 225854 448 loop10Mid1 loop10Mid2 1792 192 := SegC.of (by decide +kernel)
private theorem l10c2 : SegC 31 3 226302 448 loop10Mid2 loop10Mid3 1792 192 := SegC.of (by decide +kernel)
private theorem l10c3 : SegC 31 3 226750 451 loop10Mid3 loop10Step 1795 192 := SegC.of (by decide +kernel)

theorem loop10Inner : Path 31 loop10Body loop10Latch 28684 3072 :=
  unrollS (c := 7171) (q := 768) 3 1795 loop10Step
    rfl (by decide) loop10Period ((l10c0.join l10c1).join (l10c2.join l10c3))
    (by decide +kernel) (by decide +kernel)

theorem loop10 : Path 0 height10 header11 917951 98304 :=
  outerJ (a₀ := height10) (a := loop10Body) (latch := loop10Latch) (b := header11) 31 .x9 .x18 2068428 rfl (by decide +kernel) loop10Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312827904,32768,0⟩ rfl
      have hz := h .x18 (con 4313843712) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height11 : Site := ⟨232601,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4312270848)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4312008704)), (.x18,some (con 4312795136)), (.x19,some (con 12)), (.x21,some (con 4311744512)), (.x22,some (con 4312274944)), (.x23,some (con 8192)), (.x27,some (con 1099511627775))]⟩

def loop11Body : Site := ⟨232601,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312270848,32768,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312008704,16384,4096⟩), (.x18,some (con 4312795136)), (.x19,some (con 12)), (.x21,some (con 4311744512)), (.x22,some ⟨4312274944,32768,8192⟩), (.x23,some (con 8192)), (.x27,some (con 1099511627775))]⟩

def loop11Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312270848,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312007648,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312008704,16384,4096⟩), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x21, some (con 4311744512)), (.x22, some ⟨4312274944,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 1099511627775))]
def loop11Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312270848,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312008672,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312008704,16384,4096⟩), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x21, some (con 4311744512)), (.x22, some ⟨4312274944,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 1099511627775))]
def loop11Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312270848,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312009696,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312008704,16384,4096⟩), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x21, some (con 4311744512)), (.x22, some ⟨4312274944,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 1099511627775))]
def loop11Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312279040,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4312010720,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4312012800,16384,4096⟩), (.x18, some (con 4312795136)), (.x19, some (con 12)), (.x21, some (con 4311744512)), (.x22, some ⟨4312283136,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 1099511627775))]

def loop11Latch : Site := ⟨241317,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312303616,32768,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4312025088,16384,0⟩), (.x18,some (con 4312795136)), (.x19,some (con 12)), (.x21,some (con 4311744512)), (.x22,some ⟨4312307712,32768,0⟩), (.x23,some (con 8192)), (.x27,some (con 1099511627775))]⟩

def header12 : Site := ⟨241319,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 1099511627775))]⟩

theorem entry11 : Path 0 header11 height11 13 0 :=
  plain 13 rfl (by decide) (by decide +kernel)

private theorem l11c0 : SegC 15 3 232601 544 loop11Body.env loop11Mid1 2560 288 := SegC.of (by decide +kernel)
private theorem l11c1 : SegC 15 3 233145 544 loop11Mid1 loop11Mid2 2560 288 := SegC.of (by decide +kernel)
private theorem l11c2 : SegC 15 3 233689 544 loop11Mid2 loop11Mid3 2560 288 := SegC.of (by decide +kernel)
private theorem l11c3 : SegC 15 3 234233 547 loop11Mid3 loop11Step 2563 288 := SegC.of (by decide +kernel)

theorem loop11Inner : Path 15 loop11Body loop11Latch 40972 4608 :=
  unrollS (c := 10243) (q := 1152) 3 2179 loop11Step
    rfl (by decide) loop11Period ((l11c0.join l11c1).join (l11c2.join l11c3))
    (by decide +kernel) (by decide +kernel)

theorem loop11 : Path 0 height11 header12 655583 73728 :=
  outerJ (a₀ := height11) (a := loop11Body) (latch := loop11Latch) (b := header12) 15 .x9 .x18 2062284 rfl (by decide +kernel) loop11Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312303616,32768,0⟩ rfl
      have hz := h .x18 (con 4312795136) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height12 : Site := ⟨241332,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4312008704)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4311877632)), (.x18,some (con 4312270848)), (.x19,some (con 13)), (.x21,some (con 4311744512)), (.x22,some (con 4312012800)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop12Body : Site := ⟨241332,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312008704,16384,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311877632,8192,4096⟩), (.x18,some (con 4312270848)), (.x19,some (con 13)), (.x21,some (con 4311744512)), (.x22,some ⟨4312012800,16384,8192⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop12Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312008704,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311876576,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311877632,8192,4096⟩), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x21, some (con 4311744512)), (.x22, some ⟨4312012800,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop12Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312008704,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311877600,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311877632,8192,4096⟩), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x21, some (con 4311744512)), (.x22, some ⟨4312012800,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop12Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312008704,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311878624,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311877632,8192,4096⟩), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x21, some (con 4311744512)), (.x22, some ⟨4312012800,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop12Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4312016896,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311879648,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311881728,8192,4096⟩), (.x18, some (con 4312270848)), (.x19, some (con 13)), (.x21, some (con 4311744512)), (.x22, some ⟨4312020992,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]

def loop12Latch : Site := ⟨246458,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4312025088,16384,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311885824,8192,0⟩), (.x18,some (con 4312270848)), (.x19,some (con 13)), (.x21,some (con 4311744512)), (.x22,some ⟨4312029184,16384,0⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def header13 : Site := ⟨246460,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

theorem entry12 : Path 0 header12 height12 13 0 :=
  plain 13 rfl (by decide) (by decide +kernel)

private theorem l12c0 : SegC 15 1 241332 640 loop12Body.env loop12Mid1 3328 384 := SegC.of (by decide +kernel)
private theorem l12c1 : SegC 15 1 241972 640 loop12Mid1 loop12Mid2 3328 384 := SegC.of (by decide +kernel)
private theorem l12c2 : SegC 15 1 242612 640 loop12Mid2 loop12Mid3 3328 384 := SegC.of (by decide +kernel)
private theorem l12c3 : SegC 15 1 243252 643 loop12Mid3 loop12Step 3331 384 := SegC.of (by decide +kernel)

theorem loop12Inner : Path 15 loop12Body loop12Latch 26630 3072 :=
  unrollS (c := 13315) (q := 1536) 1 2563 loop12Step
    rfl (by decide) loop12Period ((l12c0.join l12c1).join (l12c2.join l12c3))
    (by decide +kernel) (by decide +kernel)

theorem loop12 : Path 0 height12 header13 426111 49152 :=
  outerJ (a₀ := height12) (a := loop12Body) (latch := loop12Latch) (b := header13) 15 .x9 .x18 2076644 rfl (by decide +kernel) loop12Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4312025088,16384,0⟩ rfl
      have hz := h .x18 (con 4312270848) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height13 : Site := ⟨246473,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4311877632)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4311812096)), (.x18,some (con 4312008704)), (.x19,some (con 14)), (.x21,some (con 4311744512)), (.x22,some (con 4311881728)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop13Body : Site := ⟨246473,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311877632,16384,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311812096,8192,4096⟩), (.x18,some (con 4312008704)), (.x19,some (con 14)), (.x21,some (con 4311744512)), (.x22,some ⟨4311881728,16384,8192⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop13Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311877632,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311811040,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311812096,8192,4096⟩), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x21, some (con 4311744512)), (.x22, some ⟨4311881728,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop13Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311877632,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311812064,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311812096,8192,4096⟩), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x21, some (con 4311744512)), (.x22, some ⟨4311881728,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop13Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311877632,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311813088,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311812096,8192,4096⟩), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x21, some (con 4311744512)), (.x22, some ⟨4311881728,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop13Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311885824,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311814112,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311816192,8192,4096⟩), (.x18, some (con 4312008704)), (.x19, some (con 14)), (.x21, some (con 4311744512)), (.x22, some ⟨4311889920,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]

def loop13Latch : Site := ⟨251599,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311894016,16384,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311820288,8192,0⟩), (.x18,some (con 4312008704)), (.x19,some (con 14)), (.x21,some (con 4311744512)), (.x22,some ⟨4311898112,16384,0⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def header14 : Site := ⟨251601,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

theorem entry13 : Path 0 header13 height13 13 0 :=
  plain 13 rfl (by decide) (by decide +kernel)

private theorem l13c0 : SegC 7 1 246473 640 loop13Body.env loop13Mid1 3328 384 := SegC.of (by decide +kernel)
private theorem l13c1 : SegC 7 1 247113 640 loop13Mid1 loop13Mid2 3328 384 := SegC.of (by decide +kernel)
private theorem l13c2 : SegC 7 1 247753 640 loop13Mid2 loop13Mid3 3328 384 := SegC.of (by decide +kernel)
private theorem l13c3 : SegC 7 1 248393 643 loop13Mid3 loop13Step 3331 384 := SegC.of (by decide +kernel)

theorem loop13Inner : Path 7 loop13Body loop13Latch 26630 3072 :=
  unrollS (c := 13315) (q := 1536) 1 2563 loop13Step
    rfl (by decide) loop13Period ((l13c0.join l13c1).join (l13c2.join l13c3))
    (by decide +kernel) (by decide +kernel)

theorem loop13 : Path 0 height13 header14 213055 24576 :=
  outerJ (a₀ := height13) (a := loop13Body) (latch := loop13Latch) (b := header14) 7 .x9 .x18 2076644 rfl (by decide +kernel) loop13Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311894016,16384,0⟩ rfl
      have hz := h .x18 (con 4312008704) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height14 : Site := ⟨251612,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4311812096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4311779328)), (.x18,some (con 4311877632)), (.x19,some (con 15)), (.x21,some (con 4311744512)), (.x22,some (con 4311816192)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop14Body : Site := ⟨251612,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311812096,8192,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311779328,4096,4096⟩), (.x18,some (con 4311877632)), (.x19,some (con 15)), (.x21,some (con 4311744512)), (.x22,some ⟨4311816192,8192,8192⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop14Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311812096,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311778272,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311779328,4096,4096⟩), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x21, some (con 4311744512)), (.x22, some ⟨4311816192,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop14Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311812096,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311779296,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311779328,4096,4096⟩), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x21, some (con 4311744512)), (.x22, some ⟨4311816192,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop14Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311812096,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311780320,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311779328,4096,4096⟩), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x21, some (con 4311744512)), (.x22, some ⟨4311816192,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop14Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311820288,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311781344,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311783424,4096,4096⟩), (.x18, some (con 4311877632)), (.x19, some (con 15)), (.x21, some (con 4311744512)), (.x22, some ⟨4311824384,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]

def loop14Latch : Site := ⟨254175,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311820288,8192,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311783424,4096,0⟩), (.x18,some (con 4311877632)), (.x19,some (con 15)), (.x21,some (con 4311744512)), (.x22,some ⟨4311824384,8192,0⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def header15 : Site := ⟨254177,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

theorem entry14 : Path 0 header14 height14 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l14c0 : SegC 7 0 251612 640 loop14Body.env loop14Mid1 3328 384 := SegC.of (by decide +kernel)
private theorem l14c1 : SegC 7 0 252252 640 loop14Mid1 loop14Mid2 3328 384 := SegC.of (by decide +kernel)
private theorem l14c2 : SegC 7 0 252892 640 loop14Mid2 loop14Mid3 3328 384 := SegC.of (by decide +kernel)
private theorem l14c3 : SegC 7 0 253532 643 loop14Mid3 loop14Step 3331 384 := SegC.of (by decide +kernel)

theorem loop14Inner : Path 7 loop14Body loop14Latch 13315 1536 :=
  unrollS (c := 13315) (q := 1536) 0 2563 loop14Step
    rfl (by decide) loop14Period ((l14c0.join l14c1).join (l14c2.join l14c3))
    (by decide +kernel) (by decide +kernel)

theorem loop14 : Path 0 height14 header15 106535 12288 :=
  outerJ (a₀ := height14) (a := loop14Body) (latch := loop14Latch) (b := header15) 7 .x9 .x18 2086896 rfl (by decide +kernel) loop14Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311820288,8192,0⟩ rfl
      have hz := h .x18 (con 4311877632) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height15 : Site := ⟨254188,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4311779328)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4311762944)), (.x18,some (con 4311812096)), (.x19,some (con 16)), (.x21,some (con 4311744512)), (.x22,some (con 4311783424)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop15Body : Site := ⟨254188,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311779328,8192,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311762944,4096,4096⟩), (.x18,some (con 4311812096)), (.x19,some (con 16)), (.x21,some (con 4311744512)), (.x22,some ⟨4311783424,8192,8192⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop15Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311779328,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311761888,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311762944,4096,4096⟩), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x21, some (con 4311744512)), (.x22, some ⟨4311783424,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop15Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311779328,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311762912,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311762944,4096,4096⟩), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x21, some (con 4311744512)), (.x22, some ⟨4311783424,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop15Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311779328,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311763936,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311762944,4096,4096⟩), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x21, some (con 4311744512)), (.x22, some ⟨4311783424,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop15Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311787520,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311764960,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311767040,4096,4096⟩), (.x18, some (con 4311812096)), (.x19, some (con 16)), (.x21, some (con 4311744512)), (.x22, some ⟨4311791616,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]

def loop15Latch : Site := ⟨256751,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311787520,8192,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311767040,4096,0⟩), (.x18,some (con 4311812096)), (.x19,some (con 16)), (.x21,some (con 4311744512)), (.x22,some ⟨4311791616,8192,0⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def header16 : Site := ⟨256753,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

theorem entry15 : Path 0 header15 height15 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l15c0 : SegC 3 0 254188 640 loop15Body.env loop15Mid1 3328 384 := SegC.of (by decide +kernel)
private theorem l15c1 : SegC 3 0 254828 640 loop15Mid1 loop15Mid2 3328 384 := SegC.of (by decide +kernel)
private theorem l15c2 : SegC 3 0 255468 640 loop15Mid2 loop15Mid3 3328 384 := SegC.of (by decide +kernel)
private theorem l15c3 : SegC 3 0 256108 643 loop15Mid3 loop15Step 3331 384 := SegC.of (by decide +kernel)

theorem loop15Inner : Path 3 loop15Body loop15Latch 13315 1536 :=
  unrollS (c := 13315) (q := 1536) 0 2563 loop15Step
    rfl (by decide) loop15Period ((l15c0.join l15c1).join (l15c2.join l15c3))
    (by decide +kernel) (by decide +kernel)

theorem loop15 : Path 0 height15 header16 53267 6144 :=
  outerJ (a₀ := height15) (a := loop15Body) (latch := loop15Latch) (b := header16) 3 .x9 .x18 2086896 rfl (by decide +kernel) loop15Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311787520,8192,0⟩ rfl
      have hz := h .x18 (con 4311812096) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height16 : Site := ⟨256764,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 4311762944)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 4311754752)), (.x18,some (con 4311779328)), (.x19,some (con 17)), (.x21,some (con 4311744512)), (.x22,some (con 4311767040)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop16Body : Site := ⟨256764,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311762944,8192,8192⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311754752,4096,4096⟩), (.x18,some (con 4311779328)), (.x19,some (con 17)), (.x21,some (con 4311744512)), (.x22,some ⟨4311767040,8192,8192⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def loop16Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311762944,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311753696,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311754752,4096,4096⟩), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x21, some (con 4311744512)), (.x22, some ⟨4311767040,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop16Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311762944,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311754720,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311754752,4096,4096⟩), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x21, some (con 4311744512)), (.x22, some ⟨4311767040,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop16Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311762944,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311755744,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311754752,4096,4096⟩), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x21, some (con 4311744512)), (.x22, some ⟨4311767040,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop16Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨4311771136,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨4311756768,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨4311758848,4096,4096⟩), (.x18, some (con 4311779328)), (.x19, some (con 17)), (.x21, some (con 4311744512)), (.x22, some ⟨4311775232,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]

def loop16Latch : Site := ⟨259327,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨4311771136,8192,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨4311758848,4096,0⟩), (.x18,some (con 4311779328)), (.x19,some (con 17)), (.x21,some (con 4311744512)), (.x22,some ⟨4311775232,8192,0⟩), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

def header17 : Site := ⟨259329,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 4311744512)), (.x23,some (con 8192)), (.x27,some (con 549755813887))]⟩

theorem entry16 : Path 0 header16 height16 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l16c0 : SegC 1 0 256764 640 loop16Body.env loop16Mid1 3328 384 := SegC.of (by decide +kernel)
private theorem l16c1 : SegC 1 0 257404 640 loop16Mid1 loop16Mid2 3328 384 := SegC.of (by decide +kernel)
private theorem l16c2 : SegC 1 0 258044 640 loop16Mid2 loop16Mid3 3328 384 := SegC.of (by decide +kernel)
private theorem l16c3 : SegC 1 0 258684 643 loop16Mid3 loop16Step 3331 384 := SegC.of (by decide +kernel)

theorem loop16Inner : Path 1 loop16Body loop16Latch 13315 1536 :=
  unrollS (c := 13315) (q := 1536) 0 2563 loop16Step
    rfl (by decide) loop16Period ((l16c0.join l16c1).join (l16c2.join l16c3))
    (by decide +kernel) (by decide +kernel)

theorem loop16 : Path 0 height16 header17 26633 3072 :=
  outerJ (a₀ := height16) (a := loop16Body) (latch := loop16Latch) (b := header17) 1 .x9 .x18 2086896 rfl (by decide +kernel) loop16Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨4311771136,8192,0⟩ rfl
      have hz := h .x18 (con 4311779328) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height17 : Site := ⟨259334,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311752704,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨4311748608,0,4096⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry17Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311752704)), (.x11,some (con 64)), (.x12,some (con 4311748608)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry17 : Path 0 header17 height17 5 0 :=
  enter 5 entry17Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header18 : Site := ⟨260100,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop17 : Path 0 height17 header18 1662 128 :=
  plain 766 rfl (by decide) (by decide +kernel)


def height18 : Site := ⟨260103,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311748608,0,4096⟩), (.x11,some (con 64)), (.x12,some ⟨4311746560,0,2048⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry18Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311748608)), (.x11,some (con 64)), (.x12,some (con 4311746560)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry18 : Path 0 header18 height18 3 0 :=
  enter 3 entry18Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header19 : Site := ⟨260485,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop18 : Path 0 height18 header19 830 64 :=
  plain 382 rfl (by decide) (by decide +kernel)


def height19 : Site := ⟨260487,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311746560,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨4311745536,0,1024⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry19Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311746560)), (.x11,some (con 64)), (.x12,some (con 4311745536)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry19 : Path 0 header19 height19 2 0 :=
  enter 2 entry19Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header20 : Site := ⟨260677,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop19 : Path 0 height19 header20 414 32 :=
  plain 190 rfl (by decide) (by decide +kernel)


def height20 : Site := ⟨260679,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311745536,0,1024⟩), (.x11,some (con 64)), (.x12,some ⟨4311745024,0,512⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry20Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311745536)), (.x11,some (con 64)), (.x12,some (con 4311745024)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry20 : Path 0 header20 height20 2 0 :=
  enter 2 entry20Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header21 : Site := ⟨260773,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop20 : Path 0 height20 header21 206 16 :=
  plain 94 rfl (by decide) (by decide +kernel)


def height21 : Site := ⟨260775,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311745024,0,512⟩), (.x11,some (con 64)), (.x12,some ⟨4311744768,0,256⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry21Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311745024)), (.x11,some (con 64)), (.x12,some (con 4311744768)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry21 : Path 0 header21 height21 2 0 :=
  enter 2 entry21Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header22 : Site := ⟨260821,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop21 : Path 0 height21 header22 102 8 :=
  plain 46 rfl (by decide) (by decide +kernel)


def height22 : Site := ⟨260823,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311744768,0,256⟩), (.x11,some (con 64)), (.x12,some ⟨4311744640,0,128⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry22Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311744768)), (.x11,some (con 64)), (.x12,some (con 4311744640)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry22 : Path 0 header22 height22 2 0 :=
  enter 2 entry22Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header23 : Site := ⟨260845,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop22 : Path 0 height22 header23 50 4 :=
  plain 22 rfl (by decide) (by decide +kernel)


def height23 : Site := ⟨260847,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311744640,0,128⟩), (.x11,some (con 64)), (.x12,some ⟨4311744576,0,64⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry23Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311744640)), (.x11,some (con 64)), (.x12,some (con 4311744576)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry23 : Path 0 header23 height23 2 0 :=
  enter 2 entry23Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header24 : Site := ⟨260857,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop23 : Path 0 height23 header24 24 2 :=
  plain 10 rfl (by decide) (by decide +kernel)


def height24 : Site := ⟨260859,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨4311744576,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨4311744544,0,32⟩), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

def entry24Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 4311744576)), (.x11,some (con 64)), (.x12,some (con 4311744544)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]

theorem entry24 : Path 0 header24 height24 2 0 :=
  enter 2 entry24Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def exitBlock : Site := ⟨260863,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 4311744512)), (.x27,some (con 70368744177663))]⟩

theorem loop24 : Path 0 height24 exitBlock 11 1 :=
  plain 4 rfl (by decide) (by decide +kernel)


def haltSite : Site := ⟨260873,
  [(.x5,some (con 1)), (.x10,some (con 0))]⟩

theorem rootPath : Path 0 exitBlock haltSite 10 0 :=
  plain 10 rfl (by decide) (by decide +kernel)

theorem upperPath : Path 0 header7 haltSite 6794642 660735 :=
  (((((entry7.join loop7).join (entry8.join loop8)).join ((entry9.join loop9).join (entry10.join (loop10.join entry11)))).join (((loop11.join entry12).join (loop12.join entry13)).join ((loop13.join entry14).join (loop14.join (entry15.join loop15))))).join ((((entry16.join loop16).join (entry17.join loop17)).join ((entry18.join loop18).join (entry19.join (loop19.join entry20)))).join (((loop20.join entry21).join (loop21.join (entry22.join loop22))).join ((entry23.join loop23).join (entry24.join (loop24.join rootPath))))))

end C19B.Prover
