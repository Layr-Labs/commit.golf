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
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def compress : Site := ⟨33,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,256⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,256⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def tileTest : Site := ⟨86377,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660080,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def header7 : Site := ⟨164277,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def tileZero : Site := ⟨31,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some (con 8598324224)), (.x23,some (con 9126808112)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def compEnd : Site := ⟨49179,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨2100992,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨2101024,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def drawPrep : Site := ⟨49183,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def draws : Site := ⟨49186,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,256⟩), (.x11,some (con 15)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def drawEnd : Site := ⟨65568,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨2101216,1048576,0⟩), (.x11,some (con 15)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def permPrep : Site := ⟨65569,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 15)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def perms : Site := ⟨65574,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def permMid : Site := ⟨102438,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052712,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9127657472,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def permBump : Site := ⟨102439,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052712,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9127657472,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def permsB : Site := ⟨102439,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x10,some ⟨4136,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598322176,2048,0⟩), (.x23,some ⟨9125956144,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def permEndB : Site := ⟨139285,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x10,some ⟨1052200,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9127657056,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598322176,2048,0⟩), (.x23,some ⟨9125956144,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def groupPrepB : Site := ⟨139302,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598322176,2048,0⟩), (.x23,some ⟨9125956144,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def groupPrepA : Site := ⟨139302,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def groupsA : Site := ⟨139304,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,2048⟩), (.x23,some ⟨9126808112,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def latchA : Site := ⟨151785,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660080,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def groupsB : Site := ⟨151785,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,2048⟩), (.x23,some ⟨9126808112,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def latchB : Site := ⟨164266,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660080,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def blockTest : Site := ⟨164267,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660080,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def permPathStepB : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x10,some ⟨4648,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805920,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598322176,2048,0⟩), (.x23,some ⟨9125956144,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

def groupEntryInitialA : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

def groupPathStepA : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,2048⟩), (.x23,some ⟨9127660080,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

def compEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

def compPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4352,1048576,256⟩), (.x11,some (con 64)), (.x12,some ⟨4384,1048576,256⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

def drawEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,0⟩), (.x11,some (con 15)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

def drawPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4576,1048576,256⟩), (.x11,some (con 15)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

def permEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

def permPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4648,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805920,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

def groupEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808112,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

def groupPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,2048⟩), (.x23,some ⟨9127660080,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]

theorem initPath : Path 0 entry tileZero 31 0 :=
  plain 31 rfl (by decide) (by decide +kernel)

theorem compEntry : Path 4094 tile compress 2 0 :=
  enter 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem compPath : Path 4094 compress compEnd 163820 16382 :=
  unroll (c := 20) (q := 2) 8190 6 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem compTail : Path 4094 compEnd drawPrep 18 2 :=
  plain 4 rfl (by decide) (by decide +kernel)

theorem drawEntry : Path 4094 drawPrep draws 3 0 :=
  enter 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem drawPath : Path 4094 draws drawEnd 32764 0 :=
  unroll (c := 4) (q := 0) 8190 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem drawTail : Path 4094 drawEnd permPrep 3 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem permEntry : Path 4094 permPrep perms 5 0 :=
  enter 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem permPath : Path 4094 perms permMid 155648 4096 :=
  unroll (c := 76) (q := 2) 2047 18 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bumpPath : Path 4094 permMid permBump 1 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem permPathB : Path 4095 permsB permEndB 155572 4094 :=
  unroll (c := 76) (q := 2) 2046 18 permPathStepB rfl (by decide) permPeriodB
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem permTailB : Path 4095 permEndB groupPrepB 75 2 :=
  plain 17 rfl (by decide) (by decide +kernel)

theorem groupEntryA : Path 4094 groupPrepA groupsA 2 0 :=
  enter 2 groupEntryInitialA rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem groupChunkA0 : SegC 4094 0 139304 195 groupsA.env groupMidA1 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA1 : SegC 4094 0 139499 195 groupMidA1 groupMidA2 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA2 : SegC 4094 0 139694 195 groupMidA2 groupMidA3 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA3 : SegC 4094 0 139889 195 groupMidA3 groupMidA4 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA4 : SegC 4094 0 140084 195 groupMidA4 groupMidA5 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA5 : SegC 4094 0 140279 195 groupMidA5 groupMidA6 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA6 : SegC 4094 0 140474 195 groupMidA6 groupMidA7 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA7 : SegC 4094 0 140669 195 groupMidA7 groupMidA8 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA8 : SegC 4094 0 140864 195 groupMidA8 groupMidA9 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA9 : SegC 4094 0 141059 195 groupMidA9 groupMidA10 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA10 : SegC 4094 0 141254 195 groupMidA10 groupMidA11 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA11 : SegC 4094 0 141449 195 groupMidA11 groupMidA12 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA12 : SegC 4094 0 141644 195 groupMidA12 groupMidA13 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA13 : SegC 4094 0 141839 195 groupMidA13 groupMidA14 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA14 : SegC 4094 0 142034 195 groupMidA14 groupMidA15 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA15 : SegC 4094 0 142229 195 groupMidA15 groupMidA16 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA16 : SegC 4094 0 142424 195 groupMidA16 groupMidA17 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA17 : SegC 4094 0 142619 195 groupMidA17 groupMidA18 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA18 : SegC 4094 0 142814 195 groupMidA18 groupMidA19 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA19 : SegC 4094 0 143009 195 groupMidA19 groupMidA20 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA20 : SegC 4094 0 143204 195 groupMidA20 groupMidA21 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA21 : SegC 4094 0 143399 195 groupMidA21 groupMidA22 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA22 : SegC 4094 0 143594 195 groupMidA22 groupMidA23 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA23 : SegC 4094 0 143789 195 groupMidA23 groupMidA24 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA24 : SegC 4094 0 143984 195 groupMidA24 groupMidA25 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA25 : SegC 4094 0 144179 195 groupMidA25 groupMidA26 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA26 : SegC 4094 0 144374 195 groupMidA26 groupMidA27 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA27 : SegC 4094 0 144569 195 groupMidA27 groupMidA28 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA28 : SegC 4094 0 144764 195 groupMidA28 groupMidA29 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA29 : SegC 4094 0 144959 195 groupMidA29 groupMidA30 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA30 : SegC 4094 0 145154 195 groupMidA30 groupMidA31 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA31 : SegC 4094 0 145349 195 groupMidA31 groupMidA32 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA32 : SegC 4094 0 145544 195 groupMidA32 groupMidA33 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA33 : SegC 4094 0 145739 195 groupMidA33 groupMidA34 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA34 : SegC 4094 0 145934 195 groupMidA34 groupMidA35 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA35 : SegC 4094 0 146129 195 groupMidA35 groupMidA36 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA36 : SegC 4094 0 146324 195 groupMidA36 groupMidA37 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA37 : SegC 4094 0 146519 195 groupMidA37 groupMidA38 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA38 : SegC 4094 0 146714 195 groupMidA38 groupMidA39 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA39 : SegC 4094 0 146909 195 groupMidA39 groupMidA40 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA40 : SegC 4094 0 147104 195 groupMidA40 groupMidA41 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA41 : SegC 4094 0 147299 195 groupMidA41 groupMidA42 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA42 : SegC 4094 0 147494 195 groupMidA42 groupMidA43 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA43 : SegC 4094 0 147689 195 groupMidA43 groupMidA44 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA44 : SegC 4094 0 147884 195 groupMidA44 groupMidA45 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA45 : SegC 4094 0 148079 195 groupMidA45 groupMidA46 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA46 : SegC 4094 0 148274 195 groupMidA46 groupMidA47 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA47 : SegC 4094 0 148469 195 groupMidA47 groupMidA48 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA48 : SegC 4094 0 148664 195 groupMidA48 groupMidA49 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA49 : SegC 4094 0 148859 195 groupMidA49 groupMidA50 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA50 : SegC 4094 0 149054 195 groupMidA50 groupMidA51 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA51 : SegC 4094 0 149249 195 groupMidA51 groupMidA52 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA52 : SegC 4094 0 149444 195 groupMidA52 groupMidA53 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA53 : SegC 4094 0 149639 195 groupMidA53 groupMidA54 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA54 : SegC 4094 0 149834 195 groupMidA54 groupMidA55 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA55 : SegC 4094 0 150029 195 groupMidA55 groupMidA56 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA56 : SegC 4094 0 150224 195 groupMidA56 groupMidA57 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA57 : SegC 4094 0 150419 195 groupMidA57 groupMidA58 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA58 : SegC 4094 0 150614 195 groupMidA58 groupMidA59 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA59 : SegC 4094 0 150809 195 groupMidA59 groupMidA60 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA60 : SegC 4094 0 151004 195 groupMidA60 groupMidA61 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA61 : SegC 4094 0 151199 195 groupMidA61 groupMidA62 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA62 : SegC 4094 0 151394 195 groupMidA62 groupMidA63 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA63 : SegC 4094 0 151589 196 groupMidA63 groupPathStepA 637 63 :=
  SegC.of (by decide +kernel)

theorem groupSegA : SegC 4094 0 139304 12481 groupsA.env groupPathStepA 40705 4032 :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((groupChunkA0).join groupChunkA1).join groupChunkA2).join groupChunkA3).join groupChunkA4).join groupChunkA5).join groupChunkA6).join groupChunkA7).join groupChunkA8).join groupChunkA9).join groupChunkA10).join groupChunkA11).join groupChunkA12).join groupChunkA13).join groupChunkA14).join groupChunkA15).join groupChunkA16).join groupChunkA17).join groupChunkA18).join groupChunkA19).join groupChunkA20).join groupChunkA21).join groupChunkA22).join groupChunkA23).join groupChunkA24).join groupChunkA25).join groupChunkA26).join groupChunkA27).join groupChunkA28).join groupChunkA29).join groupChunkA30).join groupChunkA31).join groupChunkA32).join groupChunkA33).join groupChunkA34).join groupChunkA35).join groupChunkA36).join groupChunkA37).join groupChunkA38).join groupChunkA39).join groupChunkA40).join groupChunkA41).join groupChunkA42).join groupChunkA43).join groupChunkA44).join groupChunkA45).join groupChunkA46).join groupChunkA47).join groupChunkA48).join groupChunkA49).join groupChunkA50).join groupChunkA51).join groupChunkA52).join groupChunkA53).join groupChunkA54).join groupChunkA55).join groupChunkA56).join groupChunkA57).join groupChunkA58).join groupChunkA59).join groupChunkA60).join groupChunkA61).join groupChunkA62).join groupChunkA63

theorem groupPathA : Path 4094 groupsA latchA 40705 4032 :=
  unrollS (c := 40705) (q := 4032) 0 12481 groupPathStepA rfl (by decide) groupPeriodA groupSegA
    (by decide +kernel) (by decide +kernel)

theorem groupChunkB0 : SegC 4095 0 151785 195 groupsB.env groupMid1 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB1 : SegC 4095 0 151980 195 groupMid1 groupMid2 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB2 : SegC 4095 0 152175 195 groupMid2 groupMid3 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB3 : SegC 4095 0 152370 195 groupMid3 groupMid4 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB4 : SegC 4095 0 152565 195 groupMid4 groupMid5 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB5 : SegC 4095 0 152760 195 groupMid5 groupMid6 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB6 : SegC 4095 0 152955 195 groupMid6 groupMid7 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB7 : SegC 4095 0 153150 195 groupMid7 groupMid8 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB8 : SegC 4095 0 153345 195 groupMid8 groupMid9 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB9 : SegC 4095 0 153540 195 groupMid9 groupMid10 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB10 : SegC 4095 0 153735 195 groupMid10 groupMid11 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB11 : SegC 4095 0 153930 195 groupMid11 groupMid12 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB12 : SegC 4095 0 154125 195 groupMid12 groupMid13 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB13 : SegC 4095 0 154320 195 groupMid13 groupMid14 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB14 : SegC 4095 0 154515 195 groupMid14 groupMid15 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB15 : SegC 4095 0 154710 195 groupMid15 groupMid16 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB16 : SegC 4095 0 154905 195 groupMid16 groupMid17 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB17 : SegC 4095 0 155100 195 groupMid17 groupMid18 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB18 : SegC 4095 0 155295 195 groupMid18 groupMid19 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB19 : SegC 4095 0 155490 195 groupMid19 groupMid20 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB20 : SegC 4095 0 155685 195 groupMid20 groupMid21 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB21 : SegC 4095 0 155880 195 groupMid21 groupMid22 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB22 : SegC 4095 0 156075 195 groupMid22 groupMid23 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB23 : SegC 4095 0 156270 195 groupMid23 groupMid24 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB24 : SegC 4095 0 156465 195 groupMid24 groupMid25 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB25 : SegC 4095 0 156660 195 groupMid25 groupMid26 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB26 : SegC 4095 0 156855 195 groupMid26 groupMid27 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB27 : SegC 4095 0 157050 195 groupMid27 groupMid28 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB28 : SegC 4095 0 157245 195 groupMid28 groupMid29 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB29 : SegC 4095 0 157440 195 groupMid29 groupMid30 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB30 : SegC 4095 0 157635 195 groupMid30 groupMid31 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB31 : SegC 4095 0 157830 195 groupMid31 groupMid32 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB32 : SegC 4095 0 158025 195 groupMid32 groupMid33 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB33 : SegC 4095 0 158220 195 groupMid33 groupMid34 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB34 : SegC 4095 0 158415 195 groupMid34 groupMid35 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB35 : SegC 4095 0 158610 195 groupMid35 groupMid36 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB36 : SegC 4095 0 158805 195 groupMid36 groupMid37 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB37 : SegC 4095 0 159000 195 groupMid37 groupMid38 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB38 : SegC 4095 0 159195 195 groupMid38 groupMid39 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB39 : SegC 4095 0 159390 195 groupMid39 groupMid40 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB40 : SegC 4095 0 159585 195 groupMid40 groupMid41 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB41 : SegC 4095 0 159780 195 groupMid41 groupMid42 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB42 : SegC 4095 0 159975 195 groupMid42 groupMid43 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB43 : SegC 4095 0 160170 195 groupMid43 groupMid44 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB44 : SegC 4095 0 160365 195 groupMid44 groupMid45 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB45 : SegC 4095 0 160560 195 groupMid45 groupMid46 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB46 : SegC 4095 0 160755 195 groupMid46 groupMid47 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB47 : SegC 4095 0 160950 195 groupMid47 groupMid48 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB48 : SegC 4095 0 161145 195 groupMid48 groupMid49 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB49 : SegC 4095 0 161340 195 groupMid49 groupMid50 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB50 : SegC 4095 0 161535 195 groupMid50 groupMid51 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB51 : SegC 4095 0 161730 195 groupMid51 groupMid52 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB52 : SegC 4095 0 161925 195 groupMid52 groupMid53 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB53 : SegC 4095 0 162120 195 groupMid53 groupMid54 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB54 : SegC 4095 0 162315 195 groupMid54 groupMid55 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB55 : SegC 4095 0 162510 195 groupMid55 groupMid56 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB56 : SegC 4095 0 162705 195 groupMid56 groupMid57 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB57 : SegC 4095 0 162900 195 groupMid57 groupMid58 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB58 : SegC 4095 0 163095 195 groupMid58 groupMid59 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB59 : SegC 4095 0 163290 195 groupMid59 groupMid60 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB60 : SegC 4095 0 163485 195 groupMid60 groupMid61 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB61 : SegC 4095 0 163680 195 groupMid61 groupMid62 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB62 : SegC 4095 0 163875 195 groupMid62 groupMid63 636 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB63 : SegC 4095 0 164070 196 groupMid63 groupPathStep 637 63 :=
  SegC.of (by decide +kernel)

theorem groupSegB : SegC 4095 0 151785 12481 groupsB.env groupPathStep 40705 4032 :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((groupChunkB0).join groupChunkB1).join groupChunkB2).join groupChunkB3).join groupChunkB4).join groupChunkB5).join groupChunkB6).join groupChunkB7).join groupChunkB8).join groupChunkB9).join groupChunkB10).join groupChunkB11).join groupChunkB12).join groupChunkB13).join groupChunkB14).join groupChunkB15).join groupChunkB16).join groupChunkB17).join groupChunkB18).join groupChunkB19).join groupChunkB20).join groupChunkB21).join groupChunkB22).join groupChunkB23).join groupChunkB24).join groupChunkB25).join groupChunkB26).join groupChunkB27).join groupChunkB28).join groupChunkB29).join groupChunkB30).join groupChunkB31).join groupChunkB32).join groupChunkB33).join groupChunkB34).join groupChunkB35).join groupChunkB36).join groupChunkB37).join groupChunkB38).join groupChunkB39).join groupChunkB40).join groupChunkB41).join groupChunkB42).join groupChunkB43).join groupChunkB44).join groupChunkB45).join groupChunkB46).join groupChunkB47).join groupChunkB48).join groupChunkB49).join groupChunkB50).join groupChunkB51).join groupChunkB52).join groupChunkB53).join groupChunkB54).join groupChunkB55).join groupChunkB56).join groupChunkB57).join groupChunkB58).join groupChunkB59).join groupChunkB60).join groupChunkB61).join groupChunkB62).join groupChunkB63

theorem groupPathB : Path 4095 groupsB latchB 40705 4032 :=
  unrollS (c := 40705) (q := 4032) 0 12481 groupPathStep rfl (by decide) groupPeriodB groupSegB
    (by decide +kernel) (by decide +kernel)

theorem latchPath : Path 4095 latchB blockTest 1 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

def lift (f : F) : F := bumpT (fixI 0 f)

theorem lift_ok (t : Nat) : substF t 0 lift (t+1) 0 :=
  fun f => (bumpT_ok t 0 (fixI 0 f)).trans (fixI_ok (t+1) 0 0 f)

theorem permLink : link permBump.env permsB.env id lift = true := by decide +kernel
theorem groupLink : link groupPrepB.env groupPrepA.env bumpT id = true := by decide +kernel
theorem latchLink : link latchA.env groupsB.env id lift = true := by decide +kernel

theorem blockFirst : Path 4094 tile permBump 352264 20480 :=
  ((((((((compEntry.join compPath).join compTail).join drawEntry).join drawPath).join drawTail).join
    permEntry).join permPath).join bumpPath)

theorem blockPermB : Path 4095 permsB groupPrepB 155647 4096 := permPathB.join permTailB
theorem blockGroupA : Path 4094 groupPrepA latchA 40707 4032 := groupEntryA.join groupPathA
theorem blockGroupB : Path 4095 groupsB blockTest 40706 4032 := groupPathB.join latchPath

theorem blockPath (t : Nat) (ht : t ≤ 4094) (s : MachineState) (h : Ready tile t 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready blockTest (t+1) 0 n → Good n c' q') :
    Good s (589324+c') (32640+q') := by
  rw [show 589324+c' = 352264+(155647+(40707+(40706+c'))) by omega,
      show 32640+q' = 20480+(4096+(4032+(4032+q'))) by omega]
  apply blockFirst t ht s h
  intro n1 h1
  apply blockPermB (t+1) (by omega) n1 ⟨h1.1, link_ok permLink (idF t 0) (lift_ok t) h1.2⟩
  intro n2 h2
  apply blockGroupA t ht n2 ⟨h2.1, link_ok groupLink (bumpT_ok t 0) (idF t 0) h2.2⟩
  intro n3 h3
  exact blockGroupB (t+1) (by omega) n3 ⟨h3.1, link_ok latchLink (idF t 0) (lift_ok t) h3.2⟩ c' q' tail

end C19B.Prover
