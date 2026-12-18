import CommitGolfCandidate.C19B.Tile

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def height7 : Site := ⟨86401,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8598323200,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨8594128896,0,4096⟩), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header8 : Site := ⟨87170,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry7Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8598323200)), (.x11,some (con 64)), (.x12,some (con 8594128896)), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry7 : Path 0 header7 height7 7 0 :=
  enter 7 entry7Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop7Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8598331392,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨8594132992,0,4096⟩), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem loop7 : Path 0 height7 header8 1704960 131072 :=
  rolled (c := 1664) (q := 128) 1023 768 loop7Step .x10 .x18 5120 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8598331392,0,8192⟩ rfl
      have hz := h .x18 (con 8606711808) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height8 : Site := ⟨87175,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8594128896,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨8592031744,0,4096⟩), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header9 : Site := ⟨87944,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry8Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8594128896)), (.x11,some (con 64)), (.x12,some (con 8592031744)), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry8 : Path 0 header8 height8 5 0 :=
  enter 5 entry8Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop8Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8594137088,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨8592035840,0,4096⟩), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem loop8 : Path 0 height8 header9 852480 65536 :=
  rolled (c := 1664) (q := 128) 511 768 loop8Step .x10 .x18 5120 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8594137088,0,8192⟩ rfl
      have hz := h .x18 (con 8598323200) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height9 : Site := ⟨87957,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8592033792,0,4096⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨8590983168,0,2048⟩), (.x18,some (con 8594130944)), (.x19,some (con 10)), (.x21,some (con 8589934592)), (.x27,some (con 8796093022207))]⟩

def header10 : Site := ⟨88728,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x21,some (con 8589934592)), (.x27,some (con 8796093022207))]⟩

def entry9Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8592033792)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 8590983168)), (.x18,some (con 8594130944)), (.x19,some (con 10)), (.x21,some (con 8589934592)), (.x27,some (con 8796093022207))]

theorem entry9 : Path 0 header9 height9 13 0 :=
  enter 13 entry9Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop9Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8592037888,0,4096⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨8590985216,0,2048⟩), (.x18,some (con 8594130944)), (.x19,some (con 10)), (.x21,some (con 8589934592)), (.x27,some (con 8796093022207))]

theorem loop9 : Path 0 height9 header10 1082880 98304 :=
  rolled (c := 2114) (q := 192) 511 770 loop9Step .x9 .x18 5112 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8592037888,0,4096⟩ rfl
      have hz := h .x18 (con 8594130944) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height10 : Site := ⟨88739,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590985216,0,4096⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨8590458880,0,2048⟩), (.x18,some (con 8592033792)), (.x19,some (con 11)), (.x21,some (con 8589934592)), (.x27,some (con 2199023255551))]⟩

def header11 : Site := ⟨89702,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x21,some (con 8589934592)), (.x27,some (con 2199023255551))]⟩

def entry10Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590985216)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some (con 8590458880)), (.x18,some (con 8592033792)), (.x19,some (con 11)), (.x21,some (con 8589934592)), (.x27,some (con 2199023255551))]

theorem entry10 : Path 0 header10 height10 11 0 :=
  enter 11 entry10Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop10Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590989312,0,4096⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 4096)), (.x15,some (con 2048)), (.x17,some ⟨8590460928,0,2048⟩), (.x18,some (con 8592033792)), (.x19,some (con 11)), (.x21,some (con 8589934592)), (.x27,some (con 2199023255551))]

theorem loop10 : Path 0 height10 header11 934656 98304 :=
  rolled (c := 3650) (q := 384) 255 962 loop10Step .x9 .x18 4344 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590989312,0,4096⟩ rfl
      have hz := h .x18 (con 8592033792) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height11 : Site := ⟨89712,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590458880,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8590196736,0,1024⟩), (.x18,some (con 8590983168)), (.x19,some (con 12)), (.x21,some (con 8589934592)), (.x27,some (con 1099511627775))]⟩

def header12 : Site := ⟨90291,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x21,some (con 8589934592)), (.x27,some (con 1099511627775))]⟩

def entry11Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590458880)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some (con 8590196736)), (.x18,some (con 8590983168)), (.x19,some (con 12)), (.x21,some (con 8589934592)), (.x27,some (con 1099511627775))]

theorem entry11 : Path 0 header11 height11 10 0 :=
  enter 10 entry11Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop11Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590460928,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8590197760,0,1024⟩), (.x18,some (con 8590983168)), (.x19,some (con 12)), (.x21,some (con 8589934592)), (.x27,some (con 1099511627775))]

theorem loop11 : Path 0 height11 header12 664320 73728 :=
  rolled (c := 2594) (q := 288) 255 578 loop11Step .x9 .x18 5880 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590460928,0,2048⟩ rfl
      have hz := h .x18 (con 8590983168) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height12 : Site := ⟨90301,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590196736,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8590065664,0,1024⟩), (.x18,some (con 8590458880)), (.x19,some (con 13)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def header13 : Site := ⟨90976,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def entry12Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590196736)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some (con 8590065664)), (.x18,some (con 8590458880)), (.x19,some (con 13)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem entry12 : Path 0 header12 height12 10 0 :=
  enter 10 entry12Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop12Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590198784,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8590066688,0,1024⟩), (.x18,some (con 8590458880)), (.x19,some (con 13)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem loop12 : Path 0 height12 header13 430464 49152 :=
  rolled (c := 3362) (q := 384) 127 674 loop12Step .x9 .x18 5496 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590198784,0,2048⟩ rfl
      have hz := h .x18 (con 8590458880) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height13 : Site := ⟨90984,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590065664,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8590000128,0,1024⟩), (.x18,some (con 8590196736)), (.x19,some (con 14)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def header14 : Site := ⟨91659,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def entry13Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590065664)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some (con 8590000128)), (.x18,some (con 8590196736)), (.x19,some (con 14)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem entry13 : Path 0 header13 height13 8 0 :=
  enter 8 entry13Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop13Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590067712,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8590001152,0,1024⟩), (.x18,some (con 8590196736)), (.x19,some (con 14)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem loop13 : Path 0 height13 header14 215232 24576 :=
  rolled (c := 3362) (q := 384) 63 674 loop13Step .x9 .x18 5496 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590067712,0,2048⟩ rfl
      have hz := h .x18 (con 8590196736) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height14 : Site := ⟨91667,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590000128,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8589967360,0,1024⟩), (.x18,some (con 8590065664)), (.x19,some (con 15)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def header15 : Site := ⟨92342,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def entry14Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590000128)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some (con 8589967360)), (.x18,some (con 8590065664)), (.x19,some (con 15)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem entry14 : Path 0 header14 height14 8 0 :=
  enter 8 entry14Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop14Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590002176,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8589968384,0,1024⟩), (.x18,some (con 8590065664)), (.x19,some (con 15)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem loop14 : Path 0 height14 header15 107616 12288 :=
  rolled (c := 3362) (q := 384) 31 674 loop14Step .x9 .x18 5496 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590002176,0,2048⟩ rfl
      have hz := h .x18 (con 8590065664) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height15 : Site := ⟨92350,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589967360,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8589950976,0,1024⟩), (.x18,some (con 8590000128)), (.x19,some (con 16)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def header16 : Site := ⟨93025,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def entry15Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589967360)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some (con 8589950976)), (.x18,some (con 8590000128)), (.x19,some (con 16)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem entry15 : Path 0 header15 height15 8 0 :=
  enter 8 entry15Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop15Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589969408,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8589952000,0,1024⟩), (.x18,some (con 8590000128)), (.x19,some (con 16)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem loop15 : Path 0 height15 header16 53808 6144 :=
  rolled (c := 3362) (q := 384) 15 674 loop15Step .x9 .x18 5496 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8589969408,0,2048⟩ rfl
      have hz := h .x18 (con 8590000128) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height16 : Site := ⟨93033,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589950976,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8589942784,0,1024⟩), (.x18,some (con 8589967360)), (.x19,some (con 17)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def header17 : Site := ⟨93708,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def entry16Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589950976)), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some (con 8589942784)), (.x18,some (con 8589967360)), (.x19,some (con 17)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem entry16 : Path 0 header16 height16 8 0 :=
  enter 8 entry16Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop16Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589953024,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x15,some (con 2048)), (.x17,some ⟨8589943808,0,1024⟩), (.x18,some (con 8589967360)), (.x19,some (con 17)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem loop16 : Path 0 height16 header17 26904 3072 :=
  rolled (c := 3362) (q := 384) 7 674 loop16Step .x9 .x18 5496 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8589953024,0,2048⟩ rfl
      have hz := h .x18 (con 8589967360) rfl
      rw [hr,hz]; simp only [F.val,F.raw,con,modulus]; omega)

def height17 : Site := ⟨93713,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589942784,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨8589938688,0,4096⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header18 : Site := ⟨94479,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry17Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589942784)), (.x11,some (con 64)), (.x12,some (con 8589938688)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry17 : Path 0 header17 height17 5 0 :=
  enter 5 entry17Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem loop17 : Path 0 height17 header18 1662 128 :=
  plain 766 rfl (by decide) (by decide +kernel)

def height18 : Site := ⟨94482,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589938688,0,4096⟩), (.x11,some (con 64)), (.x12,some ⟨8589936640,0,2048⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header19 : Site := ⟨94864,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry18Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589938688)), (.x11,some (con 64)), (.x12,some (con 8589936640)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry18 : Path 0 header18 height18 3 0 :=
  enter 3 entry18Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem loop18 : Path 0 height18 header19 830 64 :=
  plain 382 rfl (by decide) (by decide +kernel)

def height19 : Site := ⟨94866,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589936640,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8589935616,0,1024⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header20 : Site := ⟨95056,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry19Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589936640)), (.x11,some (con 64)), (.x12,some (con 8589935616)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry19 : Path 0 header19 height19 2 0 :=
  enter 2 entry19Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem loop19 : Path 0 height19 header20 414 32 :=
  plain 190 rfl (by decide) (by decide +kernel)

def height20 : Site := ⟨95058,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935616,0,1024⟩), (.x11,some (con 64)), (.x12,some ⟨8589935104,0,512⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header21 : Site := ⟨95152,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry20Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589935616)), (.x11,some (con 64)), (.x12,some (con 8589935104)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry20 : Path 0 header20 height20 2 0 :=
  enter 2 entry20Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem loop20 : Path 0 height20 header21 206 16 :=
  plain 94 rfl (by decide) (by decide +kernel)

def height21 : Site := ⟨95154,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935104,0,512⟩), (.x11,some (con 64)), (.x12,some ⟨8589934848,0,256⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header22 : Site := ⟨95200,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry21Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589935104)), (.x11,some (con 64)), (.x12,some (con 8589934848)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry21 : Path 0 header21 height21 2 0 :=
  enter 2 entry21Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem loop21 : Path 0 height21 header22 102 8 :=
  plain 46 rfl (by decide) (by decide +kernel)

def height22 : Site := ⟨95202,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934848,0,256⟩), (.x11,some (con 64)), (.x12,some ⟨8589934720,0,128⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header23 : Site := ⟨95224,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry22Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934848)), (.x11,some (con 64)), (.x12,some (con 8589934720)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry22 : Path 0 header22 height22 2 0 :=
  enter 2 entry22Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem loop22 : Path 0 height22 header23 50 4 :=
  plain 22 rfl (by decide) (by decide +kernel)

def height23 : Site := ⟨95226,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934720,0,128⟩), (.x11,some (con 64)), (.x12,some ⟨8589934656,0,64⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header24 : Site := ⟨95236,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry23Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934720)), (.x11,some (con 64)), (.x12,some (con 8589934656)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry23 : Path 0 header23 height23 2 0 :=
  enter 2 entry23Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem loop23 : Path 0 height23 header24 24 2 :=
  plain 10 rfl (by decide) (by decide +kernel)

def height24 : Site := ⟨95238,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934656,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934624,0,32⟩), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def exitBlock : Site := ⟨95242,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry24Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934656)), (.x11,some (con 64)), (.x12,some (con 8589934624)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry24 : Path 0 header24 height24 2 0 :=
  enter 2 entry24Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem loop24 : Path 0 height24 exitBlock 11 1 :=
  plain 4 rfl (by decide) (by decide +kernel)

def haltSite : Site := ⟨95252,
  [(.x5,some (con 1)), (.x10,some (con 0))]⟩

theorem rootPath : Path 0 exitBlock haltSite 10 0 :=
  plain 10 rfl (by decide) (by decide +kernel)

theorem upperPath : Path 0 header7 haltSite 6076737 562431 :=
  (((((entry7.join loop7).join (entry8.join loop8)).join ((entry9.join loop9).join (entry10.join (loop10.join entry11)))).join (((loop11.join entry12).join (loop12.join entry13)).join ((loop13.join entry14).join (loop14.join (entry15.join loop15))))).join ((((entry16.join loop16).join (entry17.join loop17)).join ((entry18.join loop18).join (entry19.join (loop19.join entry20)))).join (((loop20.join entry21).join (loop21.join (entry22.join loop22))).join ((entry23.join loop23).join (entry24.join (loop24.join rootPath))))))

end C19B.Prover
