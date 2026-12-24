import CommitGolfCandidate.C19B.Tile

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def height7 : Site := ⟨180924,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8598323200)), (.x11,some (con 64)), (.x12,some (con 8594128896)), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def loop7Body : Site := ⟨180924,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8598323200,131072,64⟩), (.x11,some (con 64)), (.x12,some ⟨8594128896,65536,32⟩), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def loop7Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8598323264,131072,64⟩), (.x11,some (con 64)), (.x12,some ⟨8594128928,65536,32⟩), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

def loop7Latch : Site := ⟨193212,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8598454272,131072,0⟩), (.x11,some (con 64)), (.x12,some ⟨8594194432,65536,0⟩), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header8 : Site := ⟨193214,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

theorem entry7 : Path 0 header7 height7 7 0 :=
  plain 7 rfl (by decide) (by decide +kernel)

theorem loop7Inner : Path 63 loop7Body loop7Latch 26624 2048 :=
  unroll (c := 13) (q := 1) 2047 6 loop7Step rfl (by decide) loop7Period
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem loop7 : Path 0 height7 header8 1704063 131072 :=
  outerJ (a₀ := height7) (a := loop7Body) (latch := loop7Latch) (b := header8) 63 .x10 .x18 2047996 rfl (by decide +kernel) loop7Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x10 ⟨8598454272,131072,0⟩ rfl
      have hz := h .x18 (con 8606711808) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height8 : Site := ⟨193219,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8594128896)), (.x11,some (con 64)), (.x12,some (con 8592031744)), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def loop8Body : Site := ⟨193219,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8594128896,131072,64⟩), (.x11,some (con 64)), (.x12,some ⟨8592031744,65536,32⟩), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def loop8Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8594128960,131072,64⟩), (.x11,some (con 64)), (.x12,some ⟨8592031776,65536,32⟩), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

def loop8Latch : Site := ⟨205507,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8594259968,131072,0⟩), (.x11,some (con 64)), (.x12,some ⟨8592097280,65536,0⟩), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header9 : Site := ⟨205509,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

theorem entry8 : Path 0 header8 height8 5 0 :=
  plain 5 rfl (by decide) (by decide +kernel)

theorem loop8Inner : Path 31 loop8Body loop8Latch 26624 2048 :=
  unroll (c := 13) (q := 1) 2047 6 loop8Step rfl (by decide) loop8Period
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem loop8 : Path 0 height8 header9 852031 65536 :=
  outerJ (a₀ := height8) (a := loop8Body) (latch := loop8Latch) (b := header9) 31 .x10 .x18 2047996 rfl (by decide +kernel) loop8Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x10 ⟨8594259968,131072,0⟩ rfl
      have hz := h .x18 (con 8598323200) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height9 : Site := ⟨205525,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some (con 8592033792)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some (con 8590985216)), (.x18, some (con 8594130944)), (.x19, some (con 10)), (.x21, some (con 8589934592)), (.x22, some (con 8592037888)), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]⟩

def loop9Body : Site := ⟨205525,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8592033792,65536,8192⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590985216,32768,4096⟩), (.x18, some (con 8594130944)), (.x19, some (con 10)), (.x21, some (con 8589934592)), (.x22, some ⟨8592037888,65536,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]⟩

def loop9Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8592033792,65536,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590984160,32768,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590985216,32768,4096⟩), (.x18, some (con 8594130944)), (.x19, some (con 10)), (.x21, some (con 8589934592)), (.x22, some ⟨8592037888,65536,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop9Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8592033792,65536,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590985184,32768,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590985216,32768,4096⟩), (.x18, some (con 8594130944)), (.x19, some (con 10)), (.x21, some (con 8589934592)), (.x22, some ⟨8592037888,65536,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop9Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8592033792,65536,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590986208,32768,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590985216,32768,4096⟩), (.x18, some (con 8594130944)), (.x19, some (con 10)), (.x21, some (con 8589934592)), (.x22, some ⟨8592037888,65536,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop9Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8592041984,65536,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590987232,32768,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590989312,32768,4096⟩), (.x18, some (con 8594130944)), (.x19, some (con 10)), (.x21, some (con 8589934592)), (.x22, some ⟨8592046080,65536,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]

def loop9Latch : Site := ⟨216813,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8592099328,65536,0⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8591017984,32768,0⟩), (.x18, some (con 8594130944)), (.x19, some (con 10)), (.x21, some (con 8589934592)), (.x22, some ⟨8592103424,65536,0⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]⟩

def header10 : Site := ⟨216815,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x21, some (con 8589934592)), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]⟩

theorem entry9 : Path 0 header9 height9 16 0 :=
  plain 16 rfl (by decide) (by decide +kernel)

private theorem l9c0 : SegC 31 7 205525 352 loop9Body.env loop9Mid1 1024 96 := SegC.of (by decide +kernel)
private theorem l9c1 : SegC 31 7 205877 352 loop9Mid1 loop9Mid2 1024 96 := SegC.of (by decide +kernel)
private theorem l9c2 : SegC 31 7 206229 352 loop9Mid2 loop9Mid3 1024 96 := SegC.of (by decide +kernel)
private theorem l9c3 : SegC 31 7 206581 355 loop9Mid3 loop9Step 1027 96 := SegC.of (by decide +kernel)

theorem loop9Inner : Path 31 loop9Body loop9Latch 32792 3072 :=
  unrollS (c := 4099) (q := 384) 7 1411 loop9Step
    rfl (by decide) loop9Period ((l9c0.join l9c1).join (l9c2.join l9c3))
    (by decide +kernel) (by decide +kernel)

theorem loop9 : Path 0 height9 header10 1049407 98304 :=
  outerJ (a₀ := height9) (a := loop9Body) (latch := loop9Latch) (b := header10) 31 .x9 .x18 2051996 rfl (by decide +kernel) loop9Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8592099328,65536,0⟩ rfl
      have hz := h .x18 (con 8594130944) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height10 : Site := ⟨216826,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some (con 8590985216)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some (con 8590460928)), (.x18, some (con 8592033792)), (.x19, some (con 11)), (.x21, some (con 8589934592)), (.x22, some (con 8590989312)), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]⟩

def loop10Body : Site := ⟨216826,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590985216,32768,8192⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590460928,16384,4096⟩), (.x18, some (con 8592033792)), (.x19, some (con 11)), (.x21, some (con 8589934592)), (.x22, some ⟨8590989312,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]⟩

def loop10Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590985216,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590459872,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590460928,16384,4096⟩), (.x18, some (con 8592033792)), (.x19, some (con 11)), (.x21, some (con 8589934592)), (.x22, some ⟨8590989312,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop10Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590985216,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590460896,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590460928,16384,4096⟩), (.x18, some (con 8592033792)), (.x19, some (con 11)), (.x21, some (con 8589934592)), (.x22, some ⟨8590989312,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop10Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590985216,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590461920,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590460928,16384,4096⟩), (.x18, some (con 8592033792)), (.x19, some (con 11)), (.x21, some (con 8589934592)), (.x22, some ⟨8590989312,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]
def loop10Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590993408,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590462944,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590465024,16384,4096⟩), (.x18, some (con 8592033792)), (.x19, some (con 11)), (.x21, some (con 8589934592)), (.x22, some ⟨8590997504,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]

def loop10Latch : Site := ⟨222470,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8591017984,32768,0⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590477312,16384,0⟩), (.x18, some (con 8592033792)), (.x19, some (con 11)), (.x21, some (con 8589934592)), (.x22, some ⟨8591022080,32768,0⟩), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]⟩

def header11 : Site := ⟨222472,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x21, some (con 8589934592)), (.x23, some (con 8192)), (.x27, some (con 8796093022207))]⟩

theorem entry10 : Path 0 header10 height10 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l10c0 : SegC 31 3 216826 352 loop10Body.env loop10Mid1 1024 96 := SegC.of (by decide +kernel)
private theorem l10c1 : SegC 31 3 217178 352 loop10Mid1 loop10Mid2 1024 96 := SegC.of (by decide +kernel)
private theorem l10c2 : SegC 31 3 217530 352 loop10Mid2 loop10Mid3 1024 96 := SegC.of (by decide +kernel)
private theorem l10c3 : SegC 31 3 217882 355 loop10Mid3 loop10Step 1027 96 := SegC.of (by decide +kernel)

theorem loop10Inner : Path 31 loop10Body loop10Latch 16396 1536 :=
  unrollS (c := 4099) (q := 384) 3 1411 loop10Step
    rfl (by decide) loop10Period ((l10c0.join l10c1).join (l10c2.join l10c3))
    (by decide +kernel) (by decide +kernel)

theorem loop10 : Path 0 height10 header11 524735 49152 :=
  outerJ (a₀ := height10) (a := loop10Body) (latch := loop10Latch) (b := header11) 31 .x9 .x18 2074572 rfl (by decide +kernel) loop10Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8591017984,32768,0⟩ rfl
      have hz := h .x18 (con 8592033792) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height11 : Site := ⟨222485,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some (con 8590460928)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some (con 8590198784)), (.x18, some (con 8590985216)), (.x19, some (con 12)), (.x21, some (con 8589934592)), (.x22, some (con 8590465024)), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]⟩

def loop11Body : Site := ⟨222485,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590460928,32768,8192⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590198784,16384,4096⟩), (.x18, some (con 8590985216)), (.x19, some (con 12)), (.x21, some (con 8589934592)), (.x22, some ⟨8590465024,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]⟩

def loop11Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590460928,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590197728,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590198784,16384,4096⟩), (.x18, some (con 8590985216)), (.x19, some (con 12)), (.x21, some (con 8589934592)), (.x22, some ⟨8590465024,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop11Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590460928,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590198752,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590198784,16384,4096⟩), (.x18, some (con 8590985216)), (.x19, some (con 12)), (.x21, some (con 8589934592)), (.x22, some ⟨8590465024,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop11Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590460928,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590199776,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590198784,16384,4096⟩), (.x18, some (con 8590985216)), (.x19, some (con 12)), (.x21, some (con 8589934592)), (.x22, some ⟨8590465024,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop11Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590469120,32768,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590200800,16384,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590202880,16384,4096⟩), (.x18, some (con 8590985216)), (.x19, some (con 12)), (.x21, some (con 8589934592)), (.x22, some ⟨8590473216,32768,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]

def loop11Latch : Site := ⟨229665,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590493696,32768,0⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590215168,16384,0⟩), (.x18, some (con 8590985216)), (.x19, some (con 12)), (.x21, some (con 8589934592)), (.x22, some ⟨8590497792,32768,0⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]⟩

def header12 : Site := ⟨229667,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x21, some (con 8589934592)), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]⟩

theorem entry11 : Path 0 header11 height11 13 0 :=
  plain 13 rfl (by decide) (by decide +kernel)

private theorem l11c0 : SegC 15 3 222485 448 loop11Body.env loop11Mid1 1792 192 := SegC.of (by decide +kernel)
private theorem l11c1 : SegC 15 3 222933 448 loop11Mid1 loop11Mid2 1792 192 := SegC.of (by decide +kernel)
private theorem l11c2 : SegC 15 3 223381 448 loop11Mid2 loop11Mid3 1792 192 := SegC.of (by decide +kernel)
private theorem l11c3 : SegC 15 3 223829 451 loop11Mid3 loop11Step 1795 192 := SegC.of (by decide +kernel)

theorem loop11Inner : Path 15 loop11Body loop11Latch 28684 3072 :=
  unrollS (c := 7171) (q := 768) 3 1795 loop11Step
    rfl (by decide) loop11Period ((l11c0.join l11c1).join (l11c2.join l11c3))
    (by decide +kernel) (by decide +kernel)

theorem loop11 : Path 0 height11 header12 458975 49152 :=
  outerJ (a₀ := height11) (a := loop11Body) (latch := loop11Latch) (b := header12) 15 .x9 .x18 2068428 rfl (by decide +kernel) loop11Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8590493696,32768,0⟩ rfl
      have hz := h .x18 (con 8590985216) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height12 : Site := ⟨229678,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some (con 8590198784)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some (con 8590067712)), (.x18, some (con 8590460928)), (.x19, some (con 13)), (.x21, some (con 8589934592)), (.x22, some (con 8590202880)), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]⟩

def loop12Body : Site := ⟨229678,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590198784,16384,8192⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590067712,8192,4096⟩), (.x18, some (con 8590460928)), (.x19, some (con 13)), (.x21, some (con 8589934592)), (.x22, some ⟨8590202880,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]⟩

def loop12Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590198784,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590066656,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590067712,8192,4096⟩), (.x18, some (con 8590460928)), (.x19, some (con 13)), (.x21, some (con 8589934592)), (.x22, some ⟨8590202880,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop12Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590198784,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590067680,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590067712,8192,4096⟩), (.x18, some (con 8590460928)), (.x19, some (con 13)), (.x21, some (con 8589934592)), (.x22, some ⟨8590202880,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop12Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590198784,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590068704,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590067712,8192,4096⟩), (.x18, some (con 8590460928)), (.x19, some (con 13)), (.x21, some (con 8589934592)), (.x22, some ⟨8590202880,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]
def loop12Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590206976,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590069728,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590071808,8192,4096⟩), (.x18, some (con 8590460928)), (.x19, some (con 13)), (.x21, some (con 8589934592)), (.x22, some ⟨8590211072,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]

def loop12Latch : Site := ⟨233268,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590215168,16384,0⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590075904,8192,0⟩), (.x18, some (con 8590460928)), (.x19, some (con 13)), (.x21, some (con 8589934592)), (.x22, some ⟨8590219264,16384,0⟩), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]⟩

def header13 : Site := ⟨233270,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x21, some (con 8589934592)), (.x23, some (con 8192)), (.x27, some (con 2199023255551))]⟩

theorem entry12 : Path 0 header12 height12 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l12c0 : SegC 15 1 229678 448 loop12Body.env loop12Mid1 1792 192 := SegC.of (by decide +kernel)
private theorem l12c1 : SegC 15 1 230126 448 loop12Mid1 loop12Mid2 1792 192 := SegC.of (by decide +kernel)
private theorem l12c2 : SegC 15 1 230574 448 loop12Mid2 loop12Mid3 1792 192 := SegC.of (by decide +kernel)
private theorem l12c3 : SegC 15 1 231022 451 loop12Mid3 loop12Step 1795 192 := SegC.of (by decide +kernel)

theorem loop12Inner : Path 15 loop12Body loop12Latch 14342 1536 :=
  unrollS (c := 7171) (q := 768) 1 1795 loop12Step
    rfl (by decide) loop12Period ((l12c0.join l12c1).join (l12c2.join l12c3))
    (by decide +kernel) (by decide +kernel)

theorem loop12 : Path 0 height12 header13 229503 24576 :=
  outerJ (a₀ := height12) (a := loop12Body) (latch := loop12Latch) (b := header13) 15 .x9 .x18 2082788 rfl (by decide +kernel) loop12Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8590215168,16384,0⟩ rfl
      have hz := h .x18 (con 8590460928) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height13 : Site := ⟨233283,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some (con 8590067712)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some (con 8590002176)), (.x18, some (con 8590198784)), (.x19, some (con 14)), (.x21, some (con 8589934592)), (.x22, some (con 8590071808)), (.x23, some (con 8192)), (.x27, some (con 549755813887))]⟩

def loop13Body : Site := ⟨233283,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590067712,16384,8192⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590002176,8192,4096⟩), (.x18, some (con 8590198784)), (.x19, some (con 14)), (.x21, some (con 8589934592)), (.x22, some ⟨8590071808,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]⟩

def loop13Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590067712,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590001120,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590002176,8192,4096⟩), (.x18, some (con 8590198784)), (.x19, some (con 14)), (.x21, some (con 8589934592)), (.x22, some ⟨8590071808,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop13Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590067712,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590002144,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590002176,8192,4096⟩), (.x18, some (con 8590198784)), (.x19, some (con 14)), (.x21, some (con 8589934592)), (.x22, some ⟨8590071808,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop13Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590067712,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590003168,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590002176,8192,4096⟩), (.x18, some (con 8590198784)), (.x19, some (con 14)), (.x21, some (con 8589934592)), (.x22, some ⟨8590071808,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]
def loop13Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590075904,16384,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8590004192,8192,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590006272,8192,4096⟩), (.x18, some (con 8590198784)), (.x19, some (con 14)), (.x21, some (con 8589934592)), (.x22, some ⟨8590080000,16384,8192⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]

def loop13Latch : Site := ⟨238409,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590084096,16384,0⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8590010368,8192,0⟩), (.x18, some (con 8590198784)), (.x19, some (con 14)), (.x21, some (con 8589934592)), (.x22, some ⟨8590088192,16384,0⟩), (.x23, some (con 8192)), (.x27, some (con 549755813887))]⟩

def header14 : Site := ⟨238411,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x21, some (con 8589934592)), (.x23, some (con 8192)), (.x27, some (con 549755813887))]⟩

theorem entry13 : Path 0 header13 height13 13 0 :=
  plain 13 rfl (by decide) (by decide +kernel)

private theorem l13c0 : SegC 7 1 233283 640 loop13Body.env loop13Mid1 3328 384 := SegC.of (by decide +kernel)
private theorem l13c1 : SegC 7 1 233923 640 loop13Mid1 loop13Mid2 3328 384 := SegC.of (by decide +kernel)
private theorem l13c2 : SegC 7 1 234563 640 loop13Mid2 loop13Mid3 3328 384 := SegC.of (by decide +kernel)
private theorem l13c3 : SegC 7 1 235203 643 loop13Mid3 loop13Step 3331 384 := SegC.of (by decide +kernel)

theorem loop13Inner : Path 7 loop13Body loop13Latch 26630 3072 :=
  unrollS (c := 13315) (q := 1536) 1 2563 loop13Step
    rfl (by decide) loop13Period ((l13c0.join l13c1).join (l13c2.join l13c3))
    (by decide +kernel) (by decide +kernel)

theorem loop13 : Path 0 height13 header14 213055 24576 :=
  outerJ (a₀ := height13) (a := loop13Body) (latch := loop13Latch) (b := header14) 7 .x9 .x18 2076644 rfl (by decide +kernel) loop13Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8590084096,16384,0⟩ rfl
      have hz := h .x18 (con 8590198784) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height14 : Site := ⟨238424,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some (con 8590002176)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some (con 8589969408)), (.x18, some (con 8590067712)), (.x19, some (con 15)), (.x21, some (con 8589934592)), (.x22, some (con 8590006272)), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

def loop14Body : Site := ⟨238424,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590002176,8192,8192⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589969408,4096,4096⟩), (.x18, some (con 8590067712)), (.x19, some (con 15)), (.x21, some (con 8589934592)), (.x22, some ⟨8590006272,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

def loop14Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590002176,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589968352,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589969408,4096,4096⟩), (.x18, some (con 8590067712)), (.x19, some (con 15)), (.x21, some (con 8589934592)), (.x22, some ⟨8590006272,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop14Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590002176,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589969376,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589969408,4096,4096⟩), (.x18, some (con 8590067712)), (.x19, some (con 15)), (.x21, some (con 8589934592)), (.x22, some ⟨8590006272,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop14Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590002176,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589970400,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589969408,4096,4096⟩), (.x18, some (con 8590067712)), (.x19, some (con 15)), (.x21, some (con 8589934592)), (.x22, some ⟨8590006272,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop14Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590010368,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589971424,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589973504,4096,4096⟩), (.x18, some (con 8590067712)), (.x19, some (con 15)), (.x21, some (con 8589934592)), (.x22, some ⟨8590014464,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]

def loop14Latch : Site := ⟨241627,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8590010368,8192,0⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589973504,4096,0⟩), (.x18, some (con 8590067712)), (.x19, some (con 15)), (.x21, some (con 8589934592)), (.x22, some ⟨8590014464,8192,0⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

def header15 : Site := ⟨241629,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x21, some (con 8589934592)), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

theorem entry14 : Path 0 header14 height14 13 0 :=
  plain 13 rfl (by decide) (by decide +kernel)

private theorem l14c0 : SegC 7 0 238424 800 loop14Body.env loop14Mid1 4608 544 := SegC.of (by decide +kernel)
private theorem l14c1 : SegC 7 0 239224 800 loop14Mid1 loop14Mid2 4608 544 := SegC.of (by decide +kernel)
private theorem l14c2 : SegC 7 0 240024 800 loop14Mid2 loop14Mid3 4608 544 := SegC.of (by decide +kernel)
private theorem l14c3 : SegC 7 0 240824 803 loop14Mid3 loop14Step 4611 544 := SegC.of (by decide +kernel)

theorem loop14Inner : Path 7 loop14Body loop14Latch 18435 2176 :=
  unrollS (c := 18435) (q := 2176) 0 3203 loop14Step
    rfl (by decide) loop14Period ((l14c0.join l14c1).join (l14c2.join l14c3))
    (by decide +kernel) (by decide +kernel)

theorem loop14 : Path 0 height14 header15 147495 17408 :=
  outerJ (a₀ := height14) (a := loop14Body) (latch := loop14Latch) (b := header15) 7 .x9 .x18 2084336 rfl (by decide +kernel) loop14Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8590010368,8192,0⟩ rfl
      have hz := h .x18 (con 8590067712) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height15 : Site := ⟨241640,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some (con 8589969408)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some (con 8589953024)), (.x18, some (con 8590002176)), (.x19, some (con 16)), (.x21, some (con 8589934592)), (.x22, some (con 8589973504)), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

def loop15Body : Site := ⟨241640,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589969408,8192,8192⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589953024,4096,4096⟩), (.x18, some (con 8590002176)), (.x19, some (con 16)), (.x21, some (con 8589934592)), (.x22, some ⟨8589973504,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

def loop15Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589969408,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589951968,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589953024,4096,4096⟩), (.x18, some (con 8590002176)), (.x19, some (con 16)), (.x21, some (con 8589934592)), (.x22, some ⟨8589973504,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop15Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589969408,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589952992,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589953024,4096,4096⟩), (.x18, some (con 8590002176)), (.x19, some (con 16)), (.x21, some (con 8589934592)), (.x22, some ⟨8589973504,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop15Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589969408,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589954016,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589953024,4096,4096⟩), (.x18, some (con 8590002176)), (.x19, some (con 16)), (.x21, some (con 8589934592)), (.x22, some ⟨8589973504,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop15Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589977600,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589955040,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589957120,4096,4096⟩), (.x18, some (con 8590002176)), (.x19, some (con 16)), (.x21, some (con 8589934592)), (.x22, some ⟨8589981696,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]

def loop15Latch : Site := ⟨244843,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589977600,8192,0⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589957120,4096,0⟩), (.x18, some (con 8590002176)), (.x19, some (con 16)), (.x21, some (con 8589934592)), (.x22, some ⟨8589981696,8192,0⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

def header16 : Site := ⟨244845,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x21, some (con 8589934592)), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

theorem entry15 : Path 0 header15 height15 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l15c0 : SegC 3 0 241640 800 loop15Body.env loop15Mid1 4608 544 := SegC.of (by decide +kernel)
private theorem l15c1 : SegC 3 0 242440 800 loop15Mid1 loop15Mid2 4608 544 := SegC.of (by decide +kernel)
private theorem l15c2 : SegC 3 0 243240 800 loop15Mid2 loop15Mid3 4608 544 := SegC.of (by decide +kernel)
private theorem l15c3 : SegC 3 0 244040 803 loop15Mid3 loop15Step 4611 544 := SegC.of (by decide +kernel)

theorem loop15Inner : Path 3 loop15Body loop15Latch 18435 2176 :=
  unrollS (c := 18435) (q := 2176) 0 3203 loop15Step
    rfl (by decide) loop15Period ((l15c0.join l15c1).join (l15c2.join l15c3))
    (by decide +kernel) (by decide +kernel)

theorem loop15 : Path 0 height15 header16 73747 8704 :=
  outerJ (a₀ := height15) (a := loop15Body) (latch := loop15Latch) (b := header16) 3 .x9 .x18 2084336 rfl (by decide +kernel) loop15Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8589977600,8192,0⟩ rfl
      have hz := h .x18 (con 8590002176) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height16 : Site := ⟨244856,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some (con 8589953024)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some (con 8589944832)), (.x18, some (con 8589969408)), (.x19, some (con 17)), (.x21, some (con 8589934592)), (.x22, some (con 8589957120)), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

def loop16Body : Site := ⟨244856,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589953024,8192,8192⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589944832,4096,4096⟩), (.x18, some (con 8589969408)), (.x19, some (con 17)), (.x21, some (con 8589934592)), (.x22, some ⟨8589957120,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

def loop16Mid1 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589953024,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589943776,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589944832,4096,4096⟩), (.x18, some (con 8589969408)), (.x19, some (con 17)), (.x21, some (con 8589934592)), (.x22, some ⟨8589957120,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop16Mid2 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589953024,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589944800,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589944832,4096,4096⟩), (.x18, some (con 8589969408)), (.x19, some (con 17)), (.x21, some (con 8589934592)), (.x22, some ⟨8589957120,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop16Mid3 : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589953024,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589945824,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589944832,4096,4096⟩), (.x18, some (con 8589969408)), (.x19, some (con 17)), (.x21, some (con 8589934592)), (.x22, some ⟨8589957120,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]
def loop16Step : Env := [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589961216,8192,8192⟩), (.x10, some (con 0)), (.x11, some (con 64)), (.x12, some ⟨8589946848,4096,4096⟩), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589948928,4096,4096⟩), (.x18, some (con 8589969408)), (.x19, some (con 17)), (.x21, some (con 8589934592)), (.x22, some ⟨8589965312,8192,8192⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]

def loop16Latch : Site := ⟨248059,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x9, some ⟨8589961216,8192,0⟩), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x17, some ⟨8589948928,4096,0⟩), (.x18, some (con 8589969408)), (.x19, some (con 17)), (.x21, some (con 8589934592)), (.x22, some ⟨8589965312,8192,0⟩), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

def header17 : Site := ⟨248061,
  [(.x5, some (con 0)), (.x8, some (con 4294971392)), (.x11, some (con 64)), (.x13, some (con 0)), (.x14, some (con 4096)), (.x15, some (con 2048)), (.x21, some (con 8589934592)), (.x23, some (con 8192)), (.x27, some (con 274877906943))]⟩

theorem entry16 : Path 0 header16 height16 11 0 :=
  plain 11 rfl (by decide) (by decide +kernel)

private theorem l16c0 : SegC 1 0 244856 800 loop16Body.env loop16Mid1 4608 544 := SegC.of (by decide +kernel)
private theorem l16c1 : SegC 1 0 245656 800 loop16Mid1 loop16Mid2 4608 544 := SegC.of (by decide +kernel)
private theorem l16c2 : SegC 1 0 246456 800 loop16Mid2 loop16Mid3 4608 544 := SegC.of (by decide +kernel)
private theorem l16c3 : SegC 1 0 247256 803 loop16Mid3 loop16Step 4611 544 := SegC.of (by decide +kernel)

theorem loop16Inner : Path 1 loop16Body loop16Latch 18435 2176 :=
  unrollS (c := 18435) (q := 2176) 0 3203 loop16Step
    rfl (by decide) loop16Period ((l16c0.join l16c1).join (l16c2.join l16c3))
    (by decide +kernel) (by decide +kernel)

theorem loop16 : Path 0 height16 header17 36873 4352 :=
  outerJ (a₀ := height16) (a := loop16Body) (latch := loop16Latch) (b := header17) 1 .x9 .x18 2084336 rfl (by decide +kernel) loop16Inner rfl (by decide)
    rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t ht state h
      have hr := h .x9 ⟨8589961216,8192,0⟩ rfl
      have hz := h .x18 (con 8589969408) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)


def height17 : Site := ⟨248066,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589942784,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨8589938688,0,4096⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry17Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589942784)), (.x11,some (con 64)), (.x12,some (con 8589938688)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry17 : Path 0 header17 height17 5 0 :=
  enter 5 entry17Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header18 : Site := ⟨248832,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

theorem loop17 : Path 0 height17 header18 1662 128 :=
  plain 766 rfl (by decide) (by decide +kernel)


def height18 : Site := ⟨248835,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589938688,0,4096⟩), (.x11,some (con 64)), (.x12,some ⟨8589936640,0,2048⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry18Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589938688)), (.x11,some (con 64)), (.x12,some (con 8589936640)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry18 : Path 0 header18 height18 3 0 :=
  enter 3 entry18Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header19 : Site := ⟨249217,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

theorem loop18 : Path 0 height18 header19 830 64 :=
  plain 382 rfl (by decide) (by decide +kernel)


def height19 : Site := ⟨249219,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589936640,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8589935616,0,1024⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry19Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589936640)), (.x11,some (con 64)), (.x12,some (con 8589935616)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry19 : Path 0 header19 height19 2 0 :=
  enter 2 entry19Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header20 : Site := ⟨249409,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

theorem loop19 : Path 0 height19 header20 414 32 :=
  plain 190 rfl (by decide) (by decide +kernel)


def height20 : Site := ⟨249411,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935616,0,1024⟩), (.x11,some (con 64)), (.x12,some ⟨8589935104,0,512⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry20Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589935616)), (.x11,some (con 64)), (.x12,some (con 8589935104)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry20 : Path 0 header20 height20 2 0 :=
  enter 2 entry20Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header21 : Site := ⟨249505,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

theorem loop20 : Path 0 height20 header21 206 16 :=
  plain 94 rfl (by decide) (by decide +kernel)


def height21 : Site := ⟨249507,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935104,0,512⟩), (.x11,some (con 64)), (.x12,some ⟨8589934848,0,256⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry21Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589935104)), (.x11,some (con 64)), (.x12,some (con 8589934848)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry21 : Path 0 header21 height21 2 0 :=
  enter 2 entry21Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header22 : Site := ⟨249553,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

theorem loop21 : Path 0 height21 header22 102 8 :=
  plain 46 rfl (by decide) (by decide +kernel)


def height22 : Site := ⟨249555,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934848,0,256⟩), (.x11,some (con 64)), (.x12,some ⟨8589934720,0,128⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry22Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934848)), (.x11,some (con 64)), (.x12,some (con 8589934720)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry22 : Path 0 header22 height22 2 0 :=
  enter 2 entry22Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header23 : Site := ⟨249577,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

theorem loop22 : Path 0 height22 header23 50 4 :=
  plain 22 rfl (by decide) (by decide +kernel)


def height23 : Site := ⟨249579,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934720,0,128⟩), (.x11,some (con 64)), (.x12,some ⟨8589934656,0,64⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry23Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934720)), (.x11,some (con 64)), (.x12,some (con 8589934656)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry23 : Path 0 header23 height23 2 0 :=
  enter 2 entry23Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def header24 : Site := ⟨249589,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

theorem loop23 : Path 0 height23 header24 24 2 :=
  plain 10 rfl (by decide) (by decide +kernel)


def height24 : Site := ⟨249591,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934656,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934624,0,32⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry24Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934656)), (.x11,some (con 64)), (.x12,some (con 8589934624)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry24 : Path 0 header24 height24 2 0 :=
  enter 2 entry24Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def exitBlock : Site := ⟨249595,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

theorem loop24 : Path 0 height24 exitBlock 11 1 :=
  plain 4 rfl (by decide) (by decide +kernel)


def haltSite : Site := ⟨249605,
  [(.x5,some (con 1)), (.x10,some (con 0))]⟩

theorem rootPath : Path 0 exitBlock haltSite 10 0 :=
  plain 10 rfl (by decide) (by decide +kernel)

theorem upperPath : Path 0 header7 haltSite 5293324 473087 :=
  (((((entry7.join loop7).join (entry8.join loop8)).join ((entry9.join loop9).join (entry10.join (loop10.join entry11)))).join (((loop11.join entry12).join (loop12.join entry13)).join ((loop13.join entry14).join (loop14.join (entry15.join loop15))))).join ((((entry16.join loop16).join (entry17.join loop17)).join ((entry18.join loop18).join (entry19.join (loop19.join entry20)))).join (((loop20.join entry21).join (loop21.join (entry22.join loop22))).join ((entry23.join loop23).join (entry24.join (loop24.join rootPath))))))

end C19B.Prover
