import CommitGolfCandidate.C19B.Paths
import CommitGolfCandidate.C19B.Periodic
import CommitGolfCandidate.C19B.SegC
import CommitGolfCandidate.C19B.GroupEnvs

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def entry : Site := ⟨0,
  [(.x10,some (con 4096)), (.x11,some (con 4294971392)), (.x12,some (con 8589934592))]⟩

def tile : Site := ⟨31,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def compress : Site := ⟨33,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,256⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,256⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def compEnd : Site := ⟨24603,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052416,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨1052448,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def drawPrep : Site := ⟨24607,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def draws : Site := ⟨24610,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,256⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def drawEnd : Site := ⟨32800,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052640,1048576,0⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def permPrep : Site := ⟨32801,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def perms : Site := ⟨32806,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def permEnd : Site := ⟨73746,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052200,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9127657056,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def groupPrep : Site := ⟨73765,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def groups64 : Site := ⟨73767,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,1024⟩), (.x23,some ⟨9126808104,851968,425984⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def latch : Site := ⟨86377,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598325248,2048,0⟩), (.x23,some ⟨9127660072,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def tileTest : Site := ⟨86378,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598325248,2048,0⟩), (.x23,some ⟨9127660072,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def header7 : Site := ⟨86394,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def tileZero : Site := ⟨31,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some (con 8598323200)), (.x23,some (con 9126808104)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

theorem initPath : Path 0 entry tileZero 31 0 :=
  plain 31 rfl (by decide) (by decide +kernel)

def compEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem compEntry : Path 4095 tile compress 2 0 :=
  enter 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def compPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4352,1048576,256⟩), (.x11,some (con 64)), (.x12,some ⟨4384,1048576,256⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem compPath : Path 4095 compress compEnd 81900 8190 :=
  unroll (c := 20) (q := 2) 4094 6 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem compTail : Path 4095 compEnd drawPrep 18 2 :=
  plain 4 rfl (by decide) (by decide +kernel)

def drawEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,0⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem drawEntry : Path 4095 drawPrep draws 3 0 :=
  enter 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def drawPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4576,1048576,256⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem drawPath : Path 4095 draws drawEnd 16380 0 :=
  unroll (c := 4) (q := 0) 4094 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem drawTail : Path 4095 drawEnd permPrep 3 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

def permEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem permEntry : Path 4095 permPrep perms 5 0 :=
  enter 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def permPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4648,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805920,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem permPath : Path 4095 perms permEnd 159666 4094 :=
  unroll (c := 78) (q := 2) 2046 20 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem permTail : Path 4095 permEnd groupPrep 77 2 :=
  plain 19 rfl (by decide) (by decide +kernel)

def groupEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem groupEntry : Path 4095 groupPrep groups64 2 0 :=
  enter 2 groupEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def groupPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,1024⟩), (.x23,some ⟨9127234088,851968,425984⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem groupChunk0 : SegC 4095 1 73767 197 groups64.env groupMid1 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk1 : SegC 4095 1 73964 197 groupMid1 groupMid2 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk2 : SegC 4095 1 74161 197 groupMid2 groupMid3 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk3 : SegC 4095 1 74358 197 groupMid3 groupMid4 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk4 : SegC 4095 1 74555 197 groupMid4 groupMid5 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk5 : SegC 4095 1 74752 197 groupMid5 groupMid6 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk6 : SegC 4095 1 74949 197 groupMid6 groupMid7 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk7 : SegC 4095 1 75146 197 groupMid7 groupMid8 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk8 : SegC 4095 1 75343 197 groupMid8 groupMid9 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk9 : SegC 4095 1 75540 197 groupMid9 groupMid10 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk10 : SegC 4095 1 75737 197 groupMid10 groupMid11 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk11 : SegC 4095 1 75934 197 groupMid11 groupMid12 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk12 : SegC 4095 1 76131 197 groupMid12 groupMid13 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk13 : SegC 4095 1 76328 197 groupMid13 groupMid14 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk14 : SegC 4095 1 76525 197 groupMid14 groupMid15 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk15 : SegC 4095 1 76722 197 groupMid15 groupMid16 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk16 : SegC 4095 1 76919 197 groupMid16 groupMid17 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk17 : SegC 4095 1 77116 197 groupMid17 groupMid18 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk18 : SegC 4095 1 77313 197 groupMid18 groupMid19 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk19 : SegC 4095 1 77510 197 groupMid19 groupMid20 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk20 : SegC 4095 1 77707 197 groupMid20 groupMid21 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk21 : SegC 4095 1 77904 197 groupMid21 groupMid22 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk22 : SegC 4095 1 78101 197 groupMid22 groupMid23 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk23 : SegC 4095 1 78298 197 groupMid23 groupMid24 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk24 : SegC 4095 1 78495 197 groupMid24 groupMid25 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk25 : SegC 4095 1 78692 197 groupMid25 groupMid26 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk26 : SegC 4095 1 78889 197 groupMid26 groupMid27 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk27 : SegC 4095 1 79086 197 groupMid27 groupMid28 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk28 : SegC 4095 1 79283 197 groupMid28 groupMid29 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk29 : SegC 4095 1 79480 197 groupMid29 groupMid30 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk30 : SegC 4095 1 79677 197 groupMid30 groupMid31 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk31 : SegC 4095 1 79874 198 groupMid31 groupPathStep 639 63 :=
  SegC.of (by decide +kernel)

theorem groupSeg : SegC 4095 1 73767 6305 groups64.env groupPathStep 20417 2016 :=
  (((((((((((((((((((((((((((((((groupChunk0).join groupChunk1).join groupChunk2).join groupChunk3).join groupChunk4).join groupChunk5).join groupChunk6).join groupChunk7).join groupChunk8).join groupChunk9).join groupChunk10).join groupChunk11).join groupChunk12).join groupChunk13).join groupChunk14).join groupChunk15).join groupChunk16).join groupChunk17).join groupChunk18).join groupChunk19).join groupChunk20).join groupChunk21).join groupChunk22).join groupChunk23).join groupChunk24).join groupChunk25).join groupChunk26).join groupChunk27).join groupChunk28).join groupChunk29).join groupChunk30).join groupChunk31

theorem groupPath : Path 4095 groups64 latch 40834 4032 :=
  unrollS (c := 20417) (q := 2016) 1 6305 groupPathStep rfl (by decide) groupPeriod groupSeg
    (by decide +kernel) (by decide +kernel)

theorem latchPath : Path 4095 latch tileTest 1 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem tilePath : Path 4095 tile tileTest 298891 16320 :=
  ((((compEntry.join compPath).join compTail).join ((drawEntry.join drawPath).join drawTail)).join
    (((permEntry.join permPath).join permTail).join ((groupEntry.join groupPath).join latchPath)))

end C19B.Prover
