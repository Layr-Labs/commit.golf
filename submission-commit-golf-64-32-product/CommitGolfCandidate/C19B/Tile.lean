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

def header7 : Site := ⟨164533,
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

def latchA : Site := ⟨151913,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660080,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def groupsB : Site := ⟨151913,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,2048⟩), (.x23,some ⟨9126808112,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def latchB : Site := ⟨164522,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660080,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549008))]⟩

def blockTest : Site := ⟨164523,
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

theorem groupChunkA0 : SegC 4094 0 139304 197 groupsA.env groupMidA1 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA1 : SegC 4094 0 139501 197 groupMidA1 groupMidA2 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA2 : SegC 4094 0 139698 197 groupMidA2 groupMidA3 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA3 : SegC 4094 0 139895 197 groupMidA3 groupMidA4 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA4 : SegC 4094 0 140092 197 groupMidA4 groupMidA5 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA5 : SegC 4094 0 140289 197 groupMidA5 groupMidA6 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA6 : SegC 4094 0 140486 197 groupMidA6 groupMidA7 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA7 : SegC 4094 0 140683 197 groupMidA7 groupMidA8 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA8 : SegC 4094 0 140880 197 groupMidA8 groupMidA9 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA9 : SegC 4094 0 141077 197 groupMidA9 groupMidA10 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA10 : SegC 4094 0 141274 197 groupMidA10 groupMidA11 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA11 : SegC 4094 0 141471 197 groupMidA11 groupMidA12 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA12 : SegC 4094 0 141668 197 groupMidA12 groupMidA13 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA13 : SegC 4094 0 141865 197 groupMidA13 groupMidA14 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA14 : SegC 4094 0 142062 197 groupMidA14 groupMidA15 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA15 : SegC 4094 0 142259 197 groupMidA15 groupMidA16 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA16 : SegC 4094 0 142456 197 groupMidA16 groupMidA17 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA17 : SegC 4094 0 142653 197 groupMidA17 groupMidA18 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA18 : SegC 4094 0 142850 197 groupMidA18 groupMidA19 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA19 : SegC 4094 0 143047 197 groupMidA19 groupMidA20 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA20 : SegC 4094 0 143244 197 groupMidA20 groupMidA21 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA21 : SegC 4094 0 143441 197 groupMidA21 groupMidA22 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA22 : SegC 4094 0 143638 197 groupMidA22 groupMidA23 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA23 : SegC 4094 0 143835 197 groupMidA23 groupMidA24 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA24 : SegC 4094 0 144032 197 groupMidA24 groupMidA25 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA25 : SegC 4094 0 144229 197 groupMidA25 groupMidA26 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA26 : SegC 4094 0 144426 197 groupMidA26 groupMidA27 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA27 : SegC 4094 0 144623 197 groupMidA27 groupMidA28 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA28 : SegC 4094 0 144820 197 groupMidA28 groupMidA29 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA29 : SegC 4094 0 145017 197 groupMidA29 groupMidA30 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA30 : SegC 4094 0 145214 197 groupMidA30 groupMidA31 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA31 : SegC 4094 0 145411 197 groupMidA31 groupMidA32 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA32 : SegC 4094 0 145608 197 groupMidA32 groupMidA33 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA33 : SegC 4094 0 145805 197 groupMidA33 groupMidA34 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA34 : SegC 4094 0 146002 197 groupMidA34 groupMidA35 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA35 : SegC 4094 0 146199 197 groupMidA35 groupMidA36 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA36 : SegC 4094 0 146396 197 groupMidA36 groupMidA37 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA37 : SegC 4094 0 146593 197 groupMidA37 groupMidA38 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA38 : SegC 4094 0 146790 197 groupMidA38 groupMidA39 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA39 : SegC 4094 0 146987 197 groupMidA39 groupMidA40 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA40 : SegC 4094 0 147184 197 groupMidA40 groupMidA41 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA41 : SegC 4094 0 147381 197 groupMidA41 groupMidA42 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA42 : SegC 4094 0 147578 197 groupMidA42 groupMidA43 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA43 : SegC 4094 0 147775 197 groupMidA43 groupMidA44 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA44 : SegC 4094 0 147972 197 groupMidA44 groupMidA45 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA45 : SegC 4094 0 148169 197 groupMidA45 groupMidA46 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA46 : SegC 4094 0 148366 197 groupMidA46 groupMidA47 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA47 : SegC 4094 0 148563 197 groupMidA47 groupMidA48 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA48 : SegC 4094 0 148760 197 groupMidA48 groupMidA49 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA49 : SegC 4094 0 148957 197 groupMidA49 groupMidA50 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA50 : SegC 4094 0 149154 197 groupMidA50 groupMidA51 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA51 : SegC 4094 0 149351 197 groupMidA51 groupMidA52 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA52 : SegC 4094 0 149548 197 groupMidA52 groupMidA53 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA53 : SegC 4094 0 149745 197 groupMidA53 groupMidA54 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA54 : SegC 4094 0 149942 197 groupMidA54 groupMidA55 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA55 : SegC 4094 0 150139 197 groupMidA55 groupMidA56 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA56 : SegC 4094 0 150336 197 groupMidA56 groupMidA57 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA57 : SegC 4094 0 150533 197 groupMidA57 groupMidA58 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA58 : SegC 4094 0 150730 197 groupMidA58 groupMidA59 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA59 : SegC 4094 0 150927 197 groupMidA59 groupMidA60 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA60 : SegC 4094 0 151124 197 groupMidA60 groupMidA61 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA61 : SegC 4094 0 151321 197 groupMidA61 groupMidA62 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA62 : SegC 4094 0 151518 197 groupMidA62 groupMidA63 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA63 : SegC 4094 0 151715 198 groupMidA63 groupPathStepA 639 63 :=
  SegC.of (by decide +kernel)

theorem groupSegA : SegC 4094 0 139304 12609 groupsA.env groupPathStepA 40833 4032 :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((groupChunkA0).join groupChunkA1).join groupChunkA2).join groupChunkA3).join groupChunkA4).join groupChunkA5).join groupChunkA6).join groupChunkA7).join groupChunkA8).join groupChunkA9).join groupChunkA10).join groupChunkA11).join groupChunkA12).join groupChunkA13).join groupChunkA14).join groupChunkA15).join groupChunkA16).join groupChunkA17).join groupChunkA18).join groupChunkA19).join groupChunkA20).join groupChunkA21).join groupChunkA22).join groupChunkA23).join groupChunkA24).join groupChunkA25).join groupChunkA26).join groupChunkA27).join groupChunkA28).join groupChunkA29).join groupChunkA30).join groupChunkA31).join groupChunkA32).join groupChunkA33).join groupChunkA34).join groupChunkA35).join groupChunkA36).join groupChunkA37).join groupChunkA38).join groupChunkA39).join groupChunkA40).join groupChunkA41).join groupChunkA42).join groupChunkA43).join groupChunkA44).join groupChunkA45).join groupChunkA46).join groupChunkA47).join groupChunkA48).join groupChunkA49).join groupChunkA50).join groupChunkA51).join groupChunkA52).join groupChunkA53).join groupChunkA54).join groupChunkA55).join groupChunkA56).join groupChunkA57).join groupChunkA58).join groupChunkA59).join groupChunkA60).join groupChunkA61).join groupChunkA62).join groupChunkA63

theorem groupPathA : Path 4094 groupsA latchA 40833 4032 :=
  unrollS (c := 40833) (q := 4032) 0 12609 groupPathStepA rfl (by decide) groupPeriodA groupSegA
    (by decide +kernel) (by decide +kernel)

theorem groupChunkB0 : SegC 4095 0 151913 197 groupsB.env groupMid1 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB1 : SegC 4095 0 152110 197 groupMid1 groupMid2 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB2 : SegC 4095 0 152307 197 groupMid2 groupMid3 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB3 : SegC 4095 0 152504 197 groupMid3 groupMid4 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB4 : SegC 4095 0 152701 197 groupMid4 groupMid5 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB5 : SegC 4095 0 152898 197 groupMid5 groupMid6 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB6 : SegC 4095 0 153095 197 groupMid6 groupMid7 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB7 : SegC 4095 0 153292 197 groupMid7 groupMid8 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB8 : SegC 4095 0 153489 197 groupMid8 groupMid9 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB9 : SegC 4095 0 153686 197 groupMid9 groupMid10 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB10 : SegC 4095 0 153883 197 groupMid10 groupMid11 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB11 : SegC 4095 0 154080 197 groupMid11 groupMid12 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB12 : SegC 4095 0 154277 197 groupMid12 groupMid13 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB13 : SegC 4095 0 154474 197 groupMid13 groupMid14 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB14 : SegC 4095 0 154671 197 groupMid14 groupMid15 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB15 : SegC 4095 0 154868 197 groupMid15 groupMid16 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB16 : SegC 4095 0 155065 197 groupMid16 groupMid17 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB17 : SegC 4095 0 155262 197 groupMid17 groupMid18 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB18 : SegC 4095 0 155459 197 groupMid18 groupMid19 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB19 : SegC 4095 0 155656 197 groupMid19 groupMid20 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB20 : SegC 4095 0 155853 197 groupMid20 groupMid21 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB21 : SegC 4095 0 156050 197 groupMid21 groupMid22 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB22 : SegC 4095 0 156247 197 groupMid22 groupMid23 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB23 : SegC 4095 0 156444 197 groupMid23 groupMid24 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB24 : SegC 4095 0 156641 197 groupMid24 groupMid25 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB25 : SegC 4095 0 156838 197 groupMid25 groupMid26 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB26 : SegC 4095 0 157035 197 groupMid26 groupMid27 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB27 : SegC 4095 0 157232 197 groupMid27 groupMid28 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB28 : SegC 4095 0 157429 197 groupMid28 groupMid29 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB29 : SegC 4095 0 157626 197 groupMid29 groupMid30 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB30 : SegC 4095 0 157823 197 groupMid30 groupMid31 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB31 : SegC 4095 0 158020 197 groupMid31 groupMid32 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB32 : SegC 4095 0 158217 197 groupMid32 groupMid33 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB33 : SegC 4095 0 158414 197 groupMid33 groupMid34 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB34 : SegC 4095 0 158611 197 groupMid34 groupMid35 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB35 : SegC 4095 0 158808 197 groupMid35 groupMid36 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB36 : SegC 4095 0 159005 197 groupMid36 groupMid37 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB37 : SegC 4095 0 159202 197 groupMid37 groupMid38 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB38 : SegC 4095 0 159399 197 groupMid38 groupMid39 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB39 : SegC 4095 0 159596 197 groupMid39 groupMid40 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB40 : SegC 4095 0 159793 197 groupMid40 groupMid41 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB41 : SegC 4095 0 159990 197 groupMid41 groupMid42 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB42 : SegC 4095 0 160187 197 groupMid42 groupMid43 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB43 : SegC 4095 0 160384 197 groupMid43 groupMid44 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB44 : SegC 4095 0 160581 197 groupMid44 groupMid45 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB45 : SegC 4095 0 160778 197 groupMid45 groupMid46 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB46 : SegC 4095 0 160975 197 groupMid46 groupMid47 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB47 : SegC 4095 0 161172 197 groupMid47 groupMid48 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB48 : SegC 4095 0 161369 197 groupMid48 groupMid49 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB49 : SegC 4095 0 161566 197 groupMid49 groupMid50 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB50 : SegC 4095 0 161763 197 groupMid50 groupMid51 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB51 : SegC 4095 0 161960 197 groupMid51 groupMid52 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB52 : SegC 4095 0 162157 197 groupMid52 groupMid53 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB53 : SegC 4095 0 162354 197 groupMid53 groupMid54 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB54 : SegC 4095 0 162551 197 groupMid54 groupMid55 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB55 : SegC 4095 0 162748 197 groupMid55 groupMid56 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB56 : SegC 4095 0 162945 197 groupMid56 groupMid57 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB57 : SegC 4095 0 163142 197 groupMid57 groupMid58 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB58 : SegC 4095 0 163339 197 groupMid58 groupMid59 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB59 : SegC 4095 0 163536 197 groupMid59 groupMid60 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB60 : SegC 4095 0 163733 197 groupMid60 groupMid61 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB61 : SegC 4095 0 163930 197 groupMid61 groupMid62 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB62 : SegC 4095 0 164127 197 groupMid62 groupMid63 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB63 : SegC 4095 0 164324 198 groupMid63 groupPathStep 639 63 :=
  SegC.of (by decide +kernel)

theorem groupSegB : SegC 4095 0 151913 12609 groupsB.env groupPathStep 40833 4032 :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((groupChunkB0).join groupChunkB1).join groupChunkB2).join groupChunkB3).join groupChunkB4).join groupChunkB5).join groupChunkB6).join groupChunkB7).join groupChunkB8).join groupChunkB9).join groupChunkB10).join groupChunkB11).join groupChunkB12).join groupChunkB13).join groupChunkB14).join groupChunkB15).join groupChunkB16).join groupChunkB17).join groupChunkB18).join groupChunkB19).join groupChunkB20).join groupChunkB21).join groupChunkB22).join groupChunkB23).join groupChunkB24).join groupChunkB25).join groupChunkB26).join groupChunkB27).join groupChunkB28).join groupChunkB29).join groupChunkB30).join groupChunkB31).join groupChunkB32).join groupChunkB33).join groupChunkB34).join groupChunkB35).join groupChunkB36).join groupChunkB37).join groupChunkB38).join groupChunkB39).join groupChunkB40).join groupChunkB41).join groupChunkB42).join groupChunkB43).join groupChunkB44).join groupChunkB45).join groupChunkB46).join groupChunkB47).join groupChunkB48).join groupChunkB49).join groupChunkB50).join groupChunkB51).join groupChunkB52).join groupChunkB53).join groupChunkB54).join groupChunkB55).join groupChunkB56).join groupChunkB57).join groupChunkB58).join groupChunkB59).join groupChunkB60).join groupChunkB61).join groupChunkB62).join groupChunkB63

theorem groupPathB : Path 4095 groupsB latchB 40833 4032 :=
  unrollS (c := 40833) (q := 4032) 0 12609 groupPathStep rfl (by decide) groupPeriodB groupSegB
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
theorem blockGroupA : Path 4094 groupPrepA latchA 40835 4032 := groupEntryA.join groupPathA
theorem blockGroupB : Path 4095 groupsB blockTest 40834 4032 := groupPathB.join latchPath

theorem blockPath (t : Nat) (ht : t ≤ 4094) (s : MachineState) (h : Ready tile t 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready blockTest (t+1) 0 n → Good n c' q') :
    Good s (589580+c') (32640+q') := by
  rw [show 589580+c' = 352264+(155647+(40835+(40834+c'))) by omega,
      show 32640+q' = 20480+(4096+(4032+(4032+q'))) by omega]
  apply blockFirst t ht s h
  intro n1 h1
  apply blockPermB (t+1) (by omega) n1 ⟨h1.1, link_ok permLink (idF t 0) (lift_ok t) h1.2⟩
  intro n2 h2
  apply blockGroupA t ht n2 ⟨h2.1, link_ok groupLink (bumpT_ok t 0) (idF t 0) h2.2⟩
  intro n3 h3
  exact blockGroupB (t+1) (by omega) n3 ⟨h3.1, link_ok latchLink (idF t 0) (lift_ok t) h3.2⟩ c' q' tail

end C19B.Prover
