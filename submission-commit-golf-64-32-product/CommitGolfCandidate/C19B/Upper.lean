import CommitGolfCandidate.C19B.Tile

/-! The eighteen upper heap loops. -/

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def height7 : Site := ⟨73996,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8598323200,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8594128896,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592))]⟩

def header8 : Site := ⟨74003,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry7Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8598323200)), (.x11,some (con 64)), (.x12,some (con 8594128896)), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592))]

theorem entry7 : Path 0 header7 height7 8 0 :=
  enter 8 entry7Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop7Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8598323264,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8594128928,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8606711808)), (.x21,some (con 8589934592))]

theorem loop7 : Path 0 height7 header8 1835008 131072 :=
  rolled (c := 13) (q := 1) 131071 6 loop7Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8598323264,0,64⟩ rfl
      have hz := h .x18 (con 8606711808) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height8 : Site := ⟨74011,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8594128896,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8592031744,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592))]⟩

def header9 : Site := ⟨74018,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry8Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8594128896)), (.x11,some (con 64)), (.x12,some (con 8592031744)), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592))]

theorem entry8 : Path 0 header8 height8 8 0 :=
  enter 8 entry8Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop8Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8594128960,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8592031776,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8598323200)), (.x21,some (con 8589934592))]

theorem loop8 : Path 0 height8 header9 917504 65536 :=
  rolled (c := 13) (q := 1) 65535 6 loop8Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8594128960,0,64⟩ rfl
      have hz := h .x18 (con 8598323200) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height9 : Site := ⟨74029,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8592031744,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590983168,0,32⟩), (.x18,some (con 8594128896)), (.x21,some (con 8589934592))]⟩

def header10 : Site := ⟨74044,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry9Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8592031744)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8590983168)), (.x18,some (con 8594128896)), (.x21,some (con 8589934592))]

theorem entry9 : Path 0 header9 height9 11 0 :=
  enter 11 entry9Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop9Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8592031808,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590983200,0,32⟩), (.x18,some (con 8594128896)), (.x21,some (con 8589934592))]

theorem loop9 : Path 0 height9 header10 1179648 98304 :=
  rolled (c := 35) (q := 3) 32767 14 loop9Step .x9 .x18 8136 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8592031808,0,64⟩ rfl
      have hz := h .x18 (con 8594128896) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height10 : Site := ⟨74055,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590983168,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590458880,0,32⟩), (.x18,some (con 8592031744)), (.x21,some (con 8589934592))]⟩

def header11 : Site := ⟨74073,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry10Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590983168)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8590458880)), (.x18,some (con 8592031744)), (.x21,some (con 8589934592))]

theorem entry10 : Path 0 header10 height10 11 0 :=
  enter 11 entry10Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop10Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590983232,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590458912,0,32⟩), (.x18,some (con 8592031744)), (.x21,some (con 8589934592))]

theorem loop10 : Path 0 height10 header11 983040 98304 :=
  rolled (c := 59) (q := 6) 16383 17 loop10Step .x9 .x18 8124 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590983232,0,64⟩ rfl
      have hz := h .x18 (con 8592031744) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height11 : Site := ⟨74084,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590458880,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590196736,0,32⟩), (.x18,some (con 8590983168)), (.x21,some (con 8589934592))]⟩

def header12 : Site := ⟨74105,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry11Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590458880)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8590196736)), (.x18,some (con 8590983168)), (.x21,some (con 8589934592))]

theorem entry11 : Path 0 header11 height11 11 0 :=
  enter 11 entry11Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop11Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590458944,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590196768,0,32⟩), (.x18,some (con 8590983168)), (.x21,some (con 8589934592))]

theorem loop11 : Path 0 height11 header12 688128 73728 :=
  rolled (c := 83) (q := 9) 8191 20 loop11Step .x9 .x18 8112 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590458944,0,64⟩ rfl
      have hz := h .x18 (con 8590983168) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height12 : Site := ⟨74116,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590196736,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590065664,0,32⟩), (.x18,some (con 8590458880)), (.x21,some (con 8589934592))]⟩

def header13 : Site := ⟨74140,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry12Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590196736)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8590065664)), (.x18,some (con 8590458880)), (.x21,some (con 8589934592))]

theorem entry12 : Path 0 header12 height12 11 0 :=
  enter 11 entry12Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop12Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590196800,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590065696,0,32⟩), (.x18,some (con 8590458880)), (.x21,some (con 8589934592))]

theorem loop12 : Path 0 height12 header13 442368 49152 :=
  rolled (c := 107) (q := 12) 4095 23 loop12Step .x9 .x18 8100 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590196800,0,64⟩ rfl
      have hz := h .x18 (con 8590458880) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height13 : Site := ⟨74151,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590065664,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590000128,0,32⟩), (.x18,some (con 8590196736)), (.x21,some (con 8589934592))]⟩

def header14 : Site := ⟨74175,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry13Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590065664)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8590000128)), (.x18,some (con 8590196736)), (.x21,some (con 8589934592))]

theorem entry13 : Path 0 header13 height13 11 0 :=
  enter 11 entry13Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop13Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590065728,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8590000160,0,32⟩), (.x18,some (con 8590196736)), (.x21,some (con 8589934592))]

theorem loop13 : Path 0 height13 header14 221184 24576 :=
  rolled (c := 107) (q := 12) 2047 23 loop13Step .x9 .x18 8100 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590065728,0,64⟩ rfl
      have hz := h .x18 (con 8590196736) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height14 : Site := ⟨74186,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590000128,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589967360,0,32⟩), (.x18,some (con 8590065664)), (.x21,some (con 8589934592))]⟩

def header15 : Site := ⟨74210,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry14Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8590000128)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8589967360)), (.x18,some (con 8590065664)), (.x21,some (con 8589934592))]

theorem entry14 : Path 0 header14 height14 11 0 :=
  enter 11 entry14Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop14Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8590000192,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589967392,0,32⟩), (.x18,some (con 8590065664)), (.x21,some (con 8589934592))]

theorem loop14 : Path 0 height14 header15 110592 12288 :=
  rolled (c := 107) (q := 12) 1023 23 loop14Step .x9 .x18 8100 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8590000192,0,64⟩ rfl
      have hz := h .x18 (con 8590065664) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height15 : Site := ⟨74221,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589967360,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589950976,0,32⟩), (.x18,some (con 8590000128)), (.x21,some (con 8589934592))]⟩

def header16 : Site := ⟨74245,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry15Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589967360)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8589950976)), (.x18,some (con 8590000128)), (.x21,some (con 8589934592))]

theorem entry15 : Path 0 header15 height15 11 0 :=
  enter 11 entry15Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop15Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589967424,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589951008,0,32⟩), (.x18,some (con 8590000128)), (.x21,some (con 8589934592))]

theorem loop15 : Path 0 height15 header16 55296 6144 :=
  rolled (c := 107) (q := 12) 511 23 loop15Step .x9 .x18 8100 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8589967424,0,64⟩ rfl
      have hz := h .x18 (con 8590000128) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height16 : Site := ⟨74256,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589950976,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589942784,0,32⟩), (.x18,some (con 8589967360)), (.x21,some (con 8589934592))]⟩

def header17 : Site := ⟨74280,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry16Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some (con 8589950976)), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some (con 8589942784)), (.x18,some (con 8589967360)), (.x21,some (con 8589934592))]

theorem entry16 : Path 0 header16 height16 11 0 :=
  enter 11 entry16Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop16Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x9,some ⟨8589951040,0,64⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x17,some ⟨8589942816,0,32⟩), (.x18,some (con 8589967360)), (.x21,some (con 8589934592))]

theorem loop16 : Path 0 height16 header17 27648 3072 :=
  rolled (c := 107) (q := 12) 255 23 loop16Step .x9 .x18 8100 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x9 ⟨8589951040,0,64⟩ rfl
      have hz := h .x18 (con 8589967360) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height17 : Site := ⟨74288,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589942784,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589938688,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589950976)), (.x21,some (con 8589934592))]⟩

def header18 : Site := ⟨74295,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry17Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589942784)), (.x11,some (con 64)), (.x12,some (con 8589938688)), (.x13,some (con 0)), (.x18,some (con 8589950976)), (.x21,some (con 8589934592))]

theorem entry17 : Path 0 header17 height17 8 0 :=
  enter 8 entry17Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop17Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589942848,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589938720,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589950976)), (.x21,some (con 8589934592))]

theorem loop17 : Path 0 height17 header18 1792 128 :=
  rolled (c := 13) (q := 1) 127 6 loop17Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589942848,0,64⟩ rfl
      have hz := h .x18 (con 8589950976) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height18 : Site := ⟨74303,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589938688,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589936640,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589942784)), (.x21,some (con 8589934592))]⟩

def header19 : Site := ⟨74310,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry18Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589938688)), (.x11,some (con 64)), (.x12,some (con 8589936640)), (.x13,some (con 0)), (.x18,some (con 8589942784)), (.x21,some (con 8589934592))]

theorem entry18 : Path 0 header18 height18 8 0 :=
  enter 8 entry18Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop18Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589938752,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589936672,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589942784)), (.x21,some (con 8589934592))]

theorem loop18 : Path 0 height18 header19 896 64 :=
  rolled (c := 13) (q := 1) 63 6 loop18Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589938752,0,64⟩ rfl
      have hz := h .x18 (con 8589942784) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height19 : Site := ⟨74318,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589936640,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589935616,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589938688)), (.x21,some (con 8589934592))]⟩

def header20 : Site := ⟨74325,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry19Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589936640)), (.x11,some (con 64)), (.x12,some (con 8589935616)), (.x13,some (con 0)), (.x18,some (con 8589938688)), (.x21,some (con 8589934592))]

theorem entry19 : Path 0 header19 height19 8 0 :=
  enter 8 entry19Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop19Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589936704,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589935648,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589938688)), (.x21,some (con 8589934592))]

theorem loop19 : Path 0 height19 header20 448 32 :=
  rolled (c := 13) (q := 1) 31 6 loop19Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589936704,0,64⟩ rfl
      have hz := h .x18 (con 8589938688) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height20 : Site := ⟨74333,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935616,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589935104,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589936640)), (.x21,some (con 8589934592))]⟩

def header21 : Site := ⟨74340,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry20Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589935616)), (.x11,some (con 64)), (.x12,some (con 8589935104)), (.x13,some (con 0)), (.x18,some (con 8589936640)), (.x21,some (con 8589934592))]

theorem entry20 : Path 0 header20 height20 8 0 :=
  enter 8 entry20Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop20Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935680,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589935136,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589936640)), (.x21,some (con 8589934592))]

theorem loop20 : Path 0 height20 header21 224 16 :=
  rolled (c := 13) (q := 1) 15 6 loop20Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589935680,0,64⟩ rfl
      have hz := h .x18 (con 8589936640) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height21 : Site := ⟨74348,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935104,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934848,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589935616)), (.x21,some (con 8589934592))]⟩

def header22 : Site := ⟨74355,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry21Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589935104)), (.x11,some (con 64)), (.x12,some (con 8589934848)), (.x13,some (con 0)), (.x18,some (con 8589935616)), (.x21,some (con 8589934592))]

theorem entry21 : Path 0 header21 height21 8 0 :=
  enter 8 entry21Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop21Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589935168,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934880,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589935616)), (.x21,some (con 8589934592))]

theorem loop21 : Path 0 height21 header22 112 8 :=
  rolled (c := 13) (q := 1) 7 6 loop21Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589935168,0,64⟩ rfl
      have hz := h .x18 (con 8589935616) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height22 : Site := ⟨74363,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934848,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934720,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589935104)), (.x21,some (con 8589934592))]⟩

def header23 : Site := ⟨74370,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry22Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934848)), (.x11,some (con 64)), (.x12,some (con 8589934720)), (.x13,some (con 0)), (.x18,some (con 8589935104)), (.x21,some (con 8589934592))]

theorem entry22 : Path 0 header22 height22 8 0 :=
  enter 8 entry22Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop22Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934912,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934752,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589935104)), (.x21,some (con 8589934592))]

theorem loop22 : Path 0 height22 header23 56 4 :=
  rolled (c := 13) (q := 1) 3 6 loop22Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934912,0,64⟩ rfl
      have hz := h .x18 (con 8589935104) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height23 : Site := ⟨74378,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934720,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934656,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589934848)), (.x21,some (con 8589934592))]⟩

def header24 : Site := ⟨74385,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry23Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934720)), (.x11,some (con 64)), (.x12,some (con 8589934656)), (.x13,some (con 0)), (.x18,some (con 8589934848)), (.x21,some (con 8589934592))]

theorem entry23 : Path 0 header23 height23 8 0 :=
  enter 8 entry23Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop23Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934784,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934688,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589934848)), (.x21,some (con 8589934592))]

theorem loop23 : Path 0 height23 header24 28 2 :=
  rolled (c := 13) (q := 1) 1 6 loop23Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934784,0,64⟩ rfl
      have hz := h .x18 (con 8589934848) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def height24 : Site := ⟨74393,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934656,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934624,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589934720)), (.x21,some (con 8589934592))]⟩

def exitBlock : Site := ⟨74400,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def entry24Initial : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some (con 8589934656)), (.x11,some (con 64)), (.x12,some (con 8589934624)), (.x13,some (con 0)), (.x18,some (con 8589934720)), (.x21,some (con 8589934592))]

theorem entry24 : Path 0 header24 height24 8 0 :=
  enter 8 entry24Initial rfl (by decide) (by decide +kernel) (by decide +kernel)

def loop24Step : Env :=
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x10,some ⟨8589934720,0,64⟩), (.x11,some (con 64)), (.x12,some ⟨8589934656,0,32⟩), (.x13,some (con 0)), (.x18,some (con 8589934720)), (.x21,some (con 8589934592))]

theorem loop24 : Path 0 height24 exitBlock 14 1 :=
  rolled (c := 13) (q := 1) 0 6 loop24Step .x10 .x18 8168 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x10 ⟨8589934720,0,64⟩ rfl
      have hz := h .x18 (con 8589934720) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

def haltSite : Site := ⟨74410,
  [(.x5,some (con 1)), (.x10,some (con 0))]⟩

theorem rootPath : Path 0 exitBlock haltSite 10 0 :=
  plain 10 rfl (by decide) (by decide +kernel)

theorem upperPath : Path 0 header7 haltSite 6464164 562431 :=
  (((((entry7.join loop7).join (entry8.join loop8)).join ((entry9.join loop9).join (entry10.join (loop10.join entry11)))).join (((loop11.join entry12).join (loop12.join entry13)).join ((loop13.join entry14).join (loop14.join (entry15.join loop15))))).join ((((entry16.join loop16).join (entry17.join loop17)).join ((entry18.join loop18).join (entry19.join (loop19.join entry20)))).join (((loop20.join entry21).join (loop21.join (entry22.join loop22))).join ((entry23.join loop23).join (entry24.join (loop24.join rootPath))))))

end C19B.Prover
