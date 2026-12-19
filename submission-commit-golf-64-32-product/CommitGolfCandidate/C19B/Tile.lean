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
  [(.x10,some (con 4096)), (.x11,some (con 4294971392)), (.x12,some (con 8589934592)), (.x5,some (con 0))]⟩

def tile : Site := ⟨31,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def compress : Site := ⟨33,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,256⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,256⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def compEnd : Site := ⟨24603,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052416,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨1052448,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def drawPrep : Site := ⟨24607,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def draws : Site := ⟨24610,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,256⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def drawEnd : Site := ⟨32800,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052640,1048576,0⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def permPrep : Site := ⟨32801,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def perms : Site := ⟨32806,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def permEnd : Site := ⟨73746,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052200,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9127657056,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def groupPrep : Site := ⟨73765,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def groups64 : Site := ⟨73767,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,2048⟩), (.x23,some ⟨9126808104,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def latch : Site := ⟨86376,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660072,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def tileTest : Site := ⟨86377,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660072,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def header7 : Site := ⟨172725,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def tileZero : Site := ⟨31,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some (con 8598324224)), (.x23,some (con 9126808104)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

theorem initPath : Path 0 entry tileZero 31 0 :=
  plain 31 rfl (by decide) (by decide +kernel)

def compEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem compEntry : Path 4095 tile compress 2 0 :=
  enter 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def compPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4352,1048576,256⟩), (.x11,some (con 64)), (.x12,some ⟨4384,1048576,256⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem compPath : Path 4095 compress compEnd 81900 8190 :=
  unroll (c := 20) (q := 2) 4094 6 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem compTail : Path 4095 compEnd drawPrep 18 2 :=
  plain 4 rfl (by decide) (by decide +kernel)

def drawEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,0⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem drawEntry : Path 4095 drawPrep draws 3 0 :=
  enter 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def drawPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4576,1048576,256⟩), (.x11,some (con 16)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem drawPath : Path 4095 draws drawEnd 16380 0 :=
  unroll (c := 4) (q := 0) 4094 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem drawTail : Path 4095 drawEnd permPrep 3 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

def permEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem permEntry : Path 4095 permPrep perms 5 0 :=
  enter 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def permPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4648,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805920,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem permPath : Path 4095 perms permEnd 159666 4094 :=
  unroll (c := 78) (q := 2) 2046 20 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem permTail : Path 4095 permEnd groupPrep 77 2 :=
  plain 19 rfl (by decide) (by decide +kernel)

def groupEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem groupEntry : Path 4095 groupPrep groups64 2 0 :=
  enter 2 groupEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def groupPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,2048⟩), (.x23,some ⟨9127660072,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

theorem groupChunk0 : SegC 4095 0 73767 197 groups64.env groupMid1 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk1 : SegC 4095 0 73964 197 groupMid1 groupMid2 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk2 : SegC 4095 0 74161 197 groupMid2 groupMid3 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk3 : SegC 4095 0 74358 197 groupMid3 groupMid4 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk4 : SegC 4095 0 74555 197 groupMid4 groupMid5 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk5 : SegC 4095 0 74752 197 groupMid5 groupMid6 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk6 : SegC 4095 0 74949 197 groupMid6 groupMid7 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk7 : SegC 4095 0 75146 197 groupMid7 groupMid8 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk8 : SegC 4095 0 75343 197 groupMid8 groupMid9 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk9 : SegC 4095 0 75540 197 groupMid9 groupMid10 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk10 : SegC 4095 0 75737 197 groupMid10 groupMid11 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk11 : SegC 4095 0 75934 197 groupMid11 groupMid12 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk12 : SegC 4095 0 76131 197 groupMid12 groupMid13 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk13 : SegC 4095 0 76328 197 groupMid13 groupMid14 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk14 : SegC 4095 0 76525 197 groupMid14 groupMid15 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk15 : SegC 4095 0 76722 197 groupMid15 groupMid16 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk16 : SegC 4095 0 76919 197 groupMid16 groupMid17 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk17 : SegC 4095 0 77116 197 groupMid17 groupMid18 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk18 : SegC 4095 0 77313 197 groupMid18 groupMid19 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk19 : SegC 4095 0 77510 197 groupMid19 groupMid20 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk20 : SegC 4095 0 77707 197 groupMid20 groupMid21 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk21 : SegC 4095 0 77904 197 groupMid21 groupMid22 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk22 : SegC 4095 0 78101 197 groupMid22 groupMid23 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk23 : SegC 4095 0 78298 197 groupMid23 groupMid24 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk24 : SegC 4095 0 78495 197 groupMid24 groupMid25 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk25 : SegC 4095 0 78692 197 groupMid25 groupMid26 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk26 : SegC 4095 0 78889 197 groupMid26 groupMid27 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk27 : SegC 4095 0 79086 197 groupMid27 groupMid28 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk28 : SegC 4095 0 79283 197 groupMid28 groupMid29 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk29 : SegC 4095 0 79480 197 groupMid29 groupMid30 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk30 : SegC 4095 0 79677 197 groupMid30 groupMid31 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk31 : SegC 4095 0 79874 197 groupMid31 groupMid32 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk32 : SegC 4095 0 80071 197 groupMid32 groupMid33 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk33 : SegC 4095 0 80268 197 groupMid33 groupMid34 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk34 : SegC 4095 0 80465 197 groupMid34 groupMid35 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk35 : SegC 4095 0 80662 197 groupMid35 groupMid36 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk36 : SegC 4095 0 80859 197 groupMid36 groupMid37 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk37 : SegC 4095 0 81056 197 groupMid37 groupMid38 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk38 : SegC 4095 0 81253 197 groupMid38 groupMid39 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk39 : SegC 4095 0 81450 197 groupMid39 groupMid40 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk40 : SegC 4095 0 81647 197 groupMid40 groupMid41 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk41 : SegC 4095 0 81844 197 groupMid41 groupMid42 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk42 : SegC 4095 0 82041 197 groupMid42 groupMid43 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk43 : SegC 4095 0 82238 197 groupMid43 groupMid44 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk44 : SegC 4095 0 82435 197 groupMid44 groupMid45 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk45 : SegC 4095 0 82632 197 groupMid45 groupMid46 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk46 : SegC 4095 0 82829 197 groupMid46 groupMid47 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk47 : SegC 4095 0 83026 197 groupMid47 groupMid48 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk48 : SegC 4095 0 83223 197 groupMid48 groupMid49 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk49 : SegC 4095 0 83420 197 groupMid49 groupMid50 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk50 : SegC 4095 0 83617 197 groupMid50 groupMid51 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk51 : SegC 4095 0 83814 197 groupMid51 groupMid52 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk52 : SegC 4095 0 84011 197 groupMid52 groupMid53 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk53 : SegC 4095 0 84208 197 groupMid53 groupMid54 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk54 : SegC 4095 0 84405 197 groupMid54 groupMid55 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk55 : SegC 4095 0 84602 197 groupMid55 groupMid56 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk56 : SegC 4095 0 84799 197 groupMid56 groupMid57 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk57 : SegC 4095 0 84996 197 groupMid57 groupMid58 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk58 : SegC 4095 0 85193 197 groupMid58 groupMid59 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk59 : SegC 4095 0 85390 197 groupMid59 groupMid60 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk60 : SegC 4095 0 85587 197 groupMid60 groupMid61 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk61 : SegC 4095 0 85784 197 groupMid61 groupMid62 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk62 : SegC 4095 0 85981 197 groupMid62 groupMid63 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunk63 : SegC 4095 0 86178 198 groupMid63 groupPathStep 639 63 :=
  SegC.of (by decide +kernel)

theorem groupSeg : SegC 4095 0 73767 12609 groups64.env groupPathStep 40833 4032 :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((groupChunk0).join groupChunk1).join groupChunk2).join groupChunk3).join groupChunk4).join groupChunk5).join groupChunk6).join groupChunk7).join groupChunk8).join groupChunk9).join groupChunk10).join groupChunk11).join groupChunk12).join groupChunk13).join groupChunk14).join groupChunk15).join groupChunk16).join groupChunk17).join groupChunk18).join groupChunk19).join groupChunk20).join groupChunk21).join groupChunk22).join groupChunk23).join groupChunk24).join groupChunk25).join groupChunk26).join groupChunk27).join groupChunk28).join groupChunk29).join groupChunk30).join groupChunk31).join groupChunk32).join groupChunk33).join groupChunk34).join groupChunk35).join groupChunk36).join groupChunk37).join groupChunk38).join groupChunk39).join groupChunk40).join groupChunk41).join groupChunk42).join groupChunk43).join groupChunk44).join groupChunk45).join groupChunk46).join groupChunk47).join groupChunk48).join groupChunk49).join groupChunk50).join groupChunk51).join groupChunk52).join groupChunk53).join groupChunk54).join groupChunk55).join groupChunk56).join groupChunk57).join groupChunk58).join groupChunk59).join groupChunk60).join groupChunk61).join groupChunk62).join groupChunk63

theorem groupPath : Path 4095 groups64 latch 40833 4032 :=
  unrollS (c := 40833) (q := 4032) 0 12609 groupPathStep rfl (by decide) groupPeriod groupSeg
    (by decide +kernel) (by decide +kernel)

theorem latchPath : Path 4095 latch tileTest 1 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem tilePath : Path 4095 tile tileTest 298890 16320 :=
  ((((compEntry.join compPath).join compTail).join ((drawEntry.join drawPath).join drawTail)).join
    (((permEntry.join permPath).join permTail).join ((groupEntry.join groupPath).join latchPath)))


theorem compEntryB : Path 4095 (tile.sh 86346) (compress.sh 86346) 2 0 :=
  enterSh 2 compEntryInitial rfl (by decide) (tileSameAt _ _ (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

theorem compPathB : Path 4095 (compress.sh 86346) (compEnd.sh 86346) 81900 8190 :=
  unrollSh (c := 20) (q := 2) 4094 6 compPathStep rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    compressPeriod (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem compTailB : Path 4095 (compEnd.sh 86346) (drawPrep.sh 86346) 18 2 :=
  plainSh 4 rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel)

theorem drawEntryB : Path 4095 (drawPrep.sh 86346) (draws.sh 86346) 3 0 :=
  enterSh 3 drawEntryInitial rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel) (by decide +kernel)

theorem drawPathB : Path 4095 (draws.sh 86346) (drawEnd.sh 86346) 16380 0 :=
  unrollSh (c := 4) (q := 0) 4094 2 drawPathStep rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    drawPeriod (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem drawTailB : Path 4095 (drawEnd.sh 86346) (permPrep.sh 86346) 3 0 :=
  plainSh 1 rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel)

theorem permEntryB : Path 4095 (permPrep.sh 86346) (perms.sh 86346) 5 0 :=
  enterSh 5 permEntryInitial rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel) (by decide +kernel)

theorem permPathB : Path 4095 (perms.sh 86346) (permEnd.sh 86346) 159666 4094 :=
  unrollSh (c := 78) (q := 2) 2046 20 permPathStep rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    permPeriod (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem permTailB : Path 4095 (permEnd.sh 86346) (groupPrep.sh 86346) 77 2 :=
  plainSh 19 rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel)

theorem groupEntryB : Path 4095 (groupPrep.sh 86346) (groups64.sh 86346) 2 0 :=
  enterSh 2 groupEntryInitial rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel) (by decide +kernel)

theorem groupPathB : Path 4095 (groups64.sh 86346) (latch.sh 86346) 40833 4032 :=
  unrollSSh (c := 40833) (q := 4032) 0 12609 groupPathStep rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    groupPeriod groupSeg (by decide +kernel) (by decide +kernel)

theorem latchPathB : Path 4095 (latch.sh 86346) (tileTest.sh 86346) 1 0 :=
  plainSh 1 rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel)

theorem tilePathB : Path 4095 (tile.sh 86346) (tileTest.sh 86346) 298890 16320 :=
  ((((compEntryB.join compPathB).join compTailB).join ((drawEntryB.join drawPathB).join drawTailB)).join
    (((permEntryB.join permPathB).join permTailB).join ((groupEntryB.join groupPathB).join latchPathB)))

end C19B.Prover
