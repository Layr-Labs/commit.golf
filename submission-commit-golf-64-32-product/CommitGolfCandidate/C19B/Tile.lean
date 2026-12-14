import CommitGolfCandidate.C19B.Paths
import CommitGolfCandidate.C19B.Periodic

/-! Checked affine register assignments at all tile boundaries. -/

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def entry : Site := ⟨0,
  [(.x10,some (con 4096)), (.x11,some (con 4294971392)), (.x12,some (con 8589934592))]⟩

def tile : Site := ⟨42,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]⟩

def compress : Site := ⟨44,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,256⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,256⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]⟩

def drawPrep : Site := ⟨24620,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]⟩

def draws : Site := ⟨24623,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 2)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,256⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]⟩

def permPrep : Site := ⟨32815,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 2)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]⟩

def perms : Site := ⟨32820,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]⟩

def groupPrep : Site := ⟨73780,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]⟩

def groups64 : Site := ⟨73783,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,32⟩), (.x23,some ⟨9126808104,851968,13312⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x29,some ⟨64,0,18446744073709551615⟩), (.x31,some (con 851968))]⟩

def latch : Site := ⟨73983,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598325248,2048,0⟩), (.x23,some ⟨9127660072,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]⟩

def tileTest : Site := ⟨73986,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some ⟨9127657472,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598325248,2048,0⟩), (.x23,some ⟨9127660072,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]⟩

def header7 : Site := ⟨73988,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def tileZero : Site := ⟨42,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 9126805504)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some (con 8598323200)), (.x23,some (con 9126808104)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]⟩

theorem initPath : Path 0 entry tileZero 42 0 :=
  plain 42 rfl (by decide) (by decide +kernel)

def compEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]

theorem compEntry : Path 4095 tile compress 2 0 :=
  enter 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def compPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4352,1048576,256⟩), (.x11,some (con 64)), (.x12,some ⟨4384,1048576,256⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]

theorem compPath : Path 4095 compress drawPrep 81920 8192 :=
  unroll (c := 20) (q := 2) 4095 6 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def drawEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 2)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,0⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]

theorem drawEntry : Path 4095 drawPrep draws 3 0 :=
  enter 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def drawPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 2)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4576,1048576,256⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]

theorem drawPath : Path 4095 draws permPrep 16384 0 :=
  unroll (c := 4) (q := 0) 4095 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def permEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]

theorem permEntry : Path 4095 permPrep perms 5 0 :=
  enter 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def permPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4648,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805920,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 851968))]

theorem permPath : Path 4095 perms groupPrep 159744 4096 :=
  unroll (c := 78) (q := 2) 2047 20 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def groupEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x29,some (con 64)), (.x31,some (con 851968))]

theorem groupEntry : Path 4095 groupPrep groups64 3 0 :=
  enter 3 groupEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def groupPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some ⟨9126805504,851968,0⟩), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x20,some (con 1048576)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323232,2048,32⟩), (.x23,some ⟨9126821416,851968,13312⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x29,some ⟨63,0,18446744073709551615⟩), (.x31,some (con 851968))]

theorem groupPath : Path 4095 groups64 latch 41024 4032 :=
  rolled (c := 640) (q := 63) 63 199 groupPathStep .x29 .x0 7396 rfl
    (by decide) (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by
      intro t j ht hj state h
      have hr := h .x29 ⟨63,0,18446744073709551615⟩ rfl
      have hz := h .x0 (con 0) rfl
      rw [hr,hz]
      simp only [F.val,F.raw,con,modulus]
      omega)

theorem latchPath : Path 4095 latch tileTest 3 0 :=
  plain 3 rfl (by decide) (by decide +kernel)

theorem tilePath : Path 4095 tile tileTest 299088 16320 :=
  (((((((compEntry.join compPath).join drawEntry).join drawPath).join permEntry).join permPath).join
    groupEntry).join groupPath).join latchPath

end C19B.Prover
