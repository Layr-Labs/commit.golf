import CommitGolfCandidate.C19B.Tile

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def height7 : Site := ⟨86387,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8598323200,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨8594128896,0,4096⟩), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header8 : Site := ⟨87156,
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
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height8 : Site := ⟨87161,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8594128896,0,8192⟩), (.x11,some (con 64)), (.x12,some ⟨8592031744,0,4096⟩), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header9 : Site := ⟨87930,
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
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height9 : Site := ⟨87940,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8592031744,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590983168,0,1024⟩), (.x18,some (con 8594128896)), (.x19,some (con 10)), (.x21,some (con 8589934592)), (.x27,some (con 8796093022207))]⟩

def header10 : Site := ⟨88329,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 8796093022207))]⟩

def entry9Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8592031744)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8590983168)), (.x18,some (con 8594128896)), (.x19,some (con 10)), (.x21,some (con 8589934592)), (.x27,some (con 8796093022207))]

theorem entry9 : Path 0 header9 height9 10 0 :=
  enter 10 entry9Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop9Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8592033792,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590984192,0,1024⟩), (.x18,some (con 8594128896)), (.x19,some (con 10)), (.x21,some (con 8589934592)), (.x27,some (con 8796093022207))]

theorem loop9 : Path 0 height9 header10 1086464 98304 :=
  rolled (c := 1060) (q := 96) 1023 388 loop9Step .x9 .x18 6640 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8592033792,0,2048⟩ rfl
      have hz := h .x18 (con 8594128896) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height10 : Site := ⟨88339,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590983168,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590458880,0,1024⟩), (.x18,some (con 8592031744)), (.x19,some (con 11)), (.x21,some (con 8589934592)), (.x27,some (con 2199023255551))]⟩

def header11 : Site := ⟨88824,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 2199023255551))]⟩

def entry10Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590983168)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8590458880)), (.x18,some (con 8592031744)), (.x19,some (con 11)), (.x21,some (con 8589934592)), (.x27,some (con 2199023255551))]

theorem entry10 : Path 0 header10 height10 10 0 :=
  enter 10 entry10Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop10Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590985216,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590459904,0,1024⟩), (.x18,some (con 8592031744)), (.x19,some (con 11)), (.x21,some (con 8589934592)), (.x27,some (con 2199023255551))]

theorem loop10 : Path 0 height10 header11 936448 98304 :=
  rolled (c := 1828) (q := 192) 511 484 loop10Step .x9 .x18 6256 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590985216,0,2048⟩ rfl
      have hz := h .x18 (con 8592031744) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height11 : Site := ⟨88834,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590458880,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590196736,0,1024⟩), (.x18,some (con 8590983168)), (.x19,some (con 12)), (.x21,some (con 8589934592)), (.x27,some (con 1099511627775))]⟩

def header12 : Site := ⟨89415,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 1099511627775))]⟩

def entry11Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590458880)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8590196736)), (.x18,some (con 8590983168)), (.x19,some (con 12)), (.x21,some (con 8589934592)), (.x27,some (con 1099511627775))]

theorem entry11 : Path 0 header11 height11 10 0 :=
  enter 10 entry11Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop11Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590460928,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590197760,0,1024⟩), (.x18,some (con 8590983168)), (.x19,some (con 12)), (.x21,some (con 8589934592)), (.x27,some (con 1099511627775))]

theorem loop11 : Path 0 height11 header12 664832 73728 :=
  rolled (c := 2596) (q := 288) 255 580 loop11Step .x9 .x18 5872 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590460928,0,2048⟩ rfl
      have hz := h .x18 (con 8590983168) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height12 : Site := ⟨89425,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590196736,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590065664,0,1024⟩), (.x18,some (con 8590458880)), (.x19,some (con 13)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def header13 : Site := ⟨90102,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def entry12Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590196736)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8590065664)), (.x18,some (con 8590458880)), (.x19,some (con 13)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem entry12 : Path 0 header12 height12 10 0 :=
  enter 10 entry12Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop12Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590198784,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590066688,0,1024⟩), (.x18,some (con 8590458880)), (.x19,some (con 13)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem loop12 : Path 0 height12 header13 430720 49152 :=
  rolled (c := 3364) (q := 384) 127 676 loop12Step .x9 .x18 5488 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590198784,0,2048⟩ rfl
      have hz := h .x18 (con 8590458880) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height13 : Site := ⟨90110,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590065664,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590000128,0,1024⟩), (.x18,some (con 8590196736)), (.x19,some (con 14)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def header14 : Site := ⟨90787,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def entry13Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590065664)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8590000128)), (.x18,some (con 8590196736)), (.x19,some (con 14)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem entry13 : Path 0 header13 height13 8 0 :=
  enter 8 entry13Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop13Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590067712,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590001152,0,1024⟩), (.x18,some (con 8590196736)), (.x19,some (con 14)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem loop13 : Path 0 height13 header14 215360 24576 :=
  rolled (c := 3364) (q := 384) 63 676 loop13Step .x9 .x18 5488 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590067712,0,2048⟩ rfl
      have hz := h .x18 (con 8590196736) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height14 : Site := ⟨90795,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590000128,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589967360,0,1024⟩), (.x18,some (con 8590065664)), (.x19,some (con 15)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def header15 : Site := ⟨91472,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def entry14Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590000128)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8589967360)), (.x18,some (con 8590065664)), (.x19,some (con 15)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem entry14 : Path 0 header14 height14 8 0 :=
  enter 8 entry14Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop14Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590002176,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589968384,0,1024⟩), (.x18,some (con 8590065664)), (.x19,some (con 15)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem loop14 : Path 0 height14 header15 107680 12288 :=
  rolled (c := 3364) (q := 384) 31 676 loop14Step .x9 .x18 5488 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590002176,0,2048⟩ rfl
      have hz := h .x18 (con 8590065664) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height15 : Site := ⟨91480,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589967360,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589950976,0,1024⟩), (.x18,some (con 8590000128)), (.x19,some (con 16)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def header16 : Site := ⟨92157,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def entry15Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589967360)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8589950976)), (.x18,some (con 8590000128)), (.x19,some (con 16)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem entry15 : Path 0 header15 height15 8 0 :=
  enter 8 entry15Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop15Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589969408,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589952000,0,1024⟩), (.x18,some (con 8590000128)), (.x19,some (con 16)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem loop15 : Path 0 height15 header16 53840  6144 :=
  rolled (c := 3364) (q := 384) 15 676 loop15Step .x9 .x18 5488 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8589969408,0,2048⟩ rfl
      have hz := h .x18 (con 8590000128) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height16 : Site := ⟨92165,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589950976,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589942784,0,1024⟩), (.x18,some (con 8589967360)), (.x19,some (con 17)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def header17 : Site := ⟨92842,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]⟩

def entry16Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589950976)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8589942784)), (.x18,some (con 8589967360)), (.x19,some (con 17)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem entry16 : Path 0 header16 height16 8 0 :=
  enter 8 entry16Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop16Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589953024,0,2048⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589943808,0,1024⟩), (.x18,some (con 8589967360)), (.x19,some (con 17)), (.x21,some (con 8589934592)), (.x27,some (con 549755813887))]

theorem loop16 : Path 0 height16 header17 26920  3072 :=
  rolled (c := 3364) (q := 384) 7 676 loop16Step .x9 .x18 5488 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8589953024,0,2048⟩ rfl
      have hz := h .x18 (con 8589967360) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height17 : Site := ⟨92849,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589942784,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8589938688,0,1024⟩), (.x13,some (con 0)), (.x18,some (con 8589950976)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header18 : Site := ⟨93042,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry17Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589942784)), (.x11,some (con 64)), (.x12,some (con 8589938688)), (.x13,some (con 0)), (.x18,some (con 8589950976)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry17 : Path 0 header17 height17 7 0 :=
  enter 7 entry17Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop17Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589944832,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8589939712,0,1024⟩), (.x13,some (con 0)), (.x18,some (con 8589950976)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem loop17 : Path 0 height17 header18 1668 128 :=
  rolled (c := 416) (q := 32) 3 192 loop17Step .x10 .x18 7424 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589944832,0,2048⟩ rfl
      have hz := h .x18 (con 8589950976) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height18 : Site := ⟨93047,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589938688,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8589936640,0,1024⟩), (.x13,some (con 0)), (.x18,some (con 8589942784)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header19 : Site := ⟨93240,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry18Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589938688)), (.x11,some (con 64)), (.x12,some (con 8589936640)), (.x13,some (con 0)), (.x18,some (con 8589942784)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry18 : Path 0 header18 height18 5 0 :=
  enter 5 entry18Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop18Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589940736,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8589937664,0,1024⟩), (.x13,some (con 0)), (.x18,some (con 8589942784)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem loop18 : Path 0 height18 header19 834 64 :=
  rolled (c := 416) (q := 32) 1 192 loop18Step .x10 .x18 7424 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589940736,0,2048⟩ rfl
      have hz := h .x18 (con 8589942784) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height19 : Site := ⟨93246,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589936640,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8589935616,0,1024⟩), (.x13,some (con 0)), (.x18,some (con 8589938688)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header20 : Site := ⟨93439,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry19Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589936640)), (.x11,some (con 64)), (.x12,some (con 8589935616)), (.x13,some (con 0)), (.x18,some (con 8589938688)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry19 : Path 0 header19 height19 6 0 :=
  enter 6 entry19Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop19Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589938688,0,2048⟩), (.x11,some (con 64)), (.x12,some ⟨8589936640,0,1024⟩), (.x13,some (con 0)), (.x18,some (con 8589938688)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem loop19 : Path 0 height19 header20 417 32 :=
  rolled (c := 416) (q := 32) 0 192 loop19Step .x10 .x18 7424 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589938688,0,2048⟩ rfl
      have hz := h .x18 (con 8589938688) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height20 : Site := ⟨93444,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935616,0,1024⟩), (.x11,some (con 64)), (.x12,some ⟨8589935104,0,512⟩), (.x13,some (con 0)), (.x18,some (con 8589936640)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header21 : Site := ⟨93541,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry20Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589935616)), (.x11,some (con 64)), (.x12,some (con 8589935104)), (.x13,some (con 0)), (.x18,some (con 8589936640)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry20 : Path 0 header20 height20 5 0 :=
  enter 5 entry20Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop20Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589936640,0,1024⟩), (.x11,some (con 64)), (.x12,some ⟨8589935616,0,512⟩), (.x13,some (con 0)), (.x18,some (con 8589936640)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem loop20 : Path 0 height20 header21 209 16 :=
  rolled (c := 208) (q := 16) 0 96 loop20Step .x10 .x18 7808 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589936640,0,1024⟩ rfl
      have hz := h .x18 (con 8589936640) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height21 : Site := ⟨93546,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935104,0,512⟩), (.x11,some (con 64)), (.x12,some ⟨8589934848,0,256⟩), (.x13,some (con 0)), (.x18,some (con 8589935616)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header22 : Site := ⟨93595,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry21Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589935104)), (.x11,some (con 64)), (.x12,some (con 8589934848)), (.x13,some (con 0)), (.x18,some (con 8589935616)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry21 : Path 0 header21 height21 5 0 :=
  enter 5 entry21Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop21Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935616,0,512⟩), (.x11,some (con 64)), (.x12,some ⟨8589935104,0,256⟩), (.x13,some (con 0)), (.x18,some (con 8589935616)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem loop21 : Path 0 height21 header22 105 8 :=
  rolled (c := 104) (q := 8) 0 48 loop21Step .x10 .x18 8000 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589935616,0,512⟩ rfl
      have hz := h .x18 (con 8589935616) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height22 : Site := ⟨93600,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934848,0,256⟩), (.x11,some (con 64)), (.x12,some ⟨8589934720,0,128⟩), (.x13,some (con 0)), (.x18,some (con 8589935104)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header23 : Site := ⟨93625,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry22Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934848)), (.x11,some (con 64)), (.x12,some (con 8589934720)), (.x13,some (con 0)), (.x18,some (con 8589935104)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry22 : Path 0 header22 height22 5 0 :=
  enter 5 entry22Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop22Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935104,0,256⟩), (.x11,some (con 64)), (.x12,some ⟨8589934848,0,128⟩), (.x13,some (con 0)), (.x18,some (con 8589935104)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem loop22 : Path 0 height22 header23 53 4 :=
  rolled (c := 52) (q := 4) 0 24 loop22Step .x10 .x18 8096 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589935104,0,256⟩ rfl
      have hz := h .x18 (con 8589935104) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height23 : Site := ⟨93630,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934720,0,128⟩), (.x11,some (con 64)), (.x12,some ⟨8589934656,0,64⟩), (.x13,some (con 0)), (.x18,some (con 8589934848)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def header24 : Site := ⟨93643,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry23Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934720)), (.x11,some (con 64)), (.x12,some (con 8589934656)), (.x13,some (con 0)), (.x18,some (con 8589934848)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry23 : Path 0 header23 height23 5 0 :=
  enter 5 entry23Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop23Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934848,0,128⟩), (.x11,some (con 64)), (.x12,some ⟨8589934720,0,64⟩), (.x13,some (con 0)), (.x18,some (con 8589934848)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem loop23 : Path 0 height23 header24 27 2 :=
  rolled (c := 26) (q := 2) 0 12 loop23Step .x10 .x18 8144 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934848,0,128⟩ rfl
      have hz := h .x18 (con 8589934848) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height24 : Site := ⟨93648,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934656,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934624,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589934720)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def exitBlock : Site := ⟨93655,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]⟩

def entry24Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934656)), (.x11,some (con 64)), (.x12,some (con 8589934624)), (.x13,some (con 0)), (.x18,some (con 8589934720)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem entry24 : Path 0 header24 height24 5 0 :=
  enter 5 entry24Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop24Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934720,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934656,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589934720)), (.x21,some (con 8589934592)), (.x27,some (con 70368744177663))]

theorem loop24 : Path 0 height24 exitBlock 14 1 :=
  rolled (c := 13) (q := 1) 0 6 loop24Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934720,0,64⟩ rfl
      have hz := h .x18 (con 8589934720) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def haltSite : Site := ⟨93665,
  [(.x5,some (con 1)), (.x10,some (con 0))]⟩

theorem rootPath : Path 0 exitBlock haltSite 10 0 :=
  plain 10 rfl (by decide) (by decide +kernel)

theorem upperPath : Path 0 header7 haltSite 6083168 562431 :=
  (((((entry7.join loop7).join (entry8.join loop8)).join ((entry9.join loop9).join (entry10.join (loop10.join entry11)))).join (((loop11.join entry12).join (loop12.join entry13)).join ((loop13.join entry14).join (loop14.join (entry15.join loop15))))).join ((((entry16.join loop16).join (entry17.join loop17)).join ((entry18.join loop18).join (entry19.join (loop19.join entry20)))).join (((loop20.join entry21).join (loop21.join (entry22.join loop22))).join ((entry23.join loop23).join (entry24.join (loop24.join rootPath))))))

end C19B.Prover
