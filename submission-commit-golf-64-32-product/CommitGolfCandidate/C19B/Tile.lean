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

def tileTest : Site := ⟨86377,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660072,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def header7 : Site := ⟨172725,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def tileZero : Site := ⟨31,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x5,some (con 0)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some (con 8598324224)), (.x23,some (con 9126808104)), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def compEnd : Site := ⟨49179,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨2100992,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨2101024,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def drawPrep : Site := ⟨49183,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def draws : Site := ⟨49186,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,256⟩), (.x11,some (con 15)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def drawEnd : Site := ⟨65568,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨2101216,1048576,0⟩), (.x11,some (con 15)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def permPrep : Site := ⟨65569,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 15)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def perms : Site := ⟨65574,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def permMid : Site := ⟨106534,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052712,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9127657472,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def permBump : Site := ⟨106535,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052712,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9127657472,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def permsB : Site := ⟨106535,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x10,some ⟨4136,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598322176,2048,0⟩), (.x23,some ⟨9125956136,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def permEndB : Site := ⟨147475,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x10,some ⟨1052200,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9127657056,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598322176,2048,0⟩), (.x23,some ⟨9125956136,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def groupPrepB : Site := ⟨147494,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598322176,2048,0⟩), (.x23,some ⟨9125956136,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def groupPrepA : Site := ⟨147494,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def groupsA : Site := ⟨147496,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,2048⟩), (.x23,some ⟨9126808104,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def latchA : Site := ⟨160105,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660072,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def groupsB : Site := ⟨160105,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,2048⟩), (.x23,some ⟨9126808104,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def latchB : Site := ⟨172714,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660072,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def blockTest : Site := ⟨172715,
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127660072,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]⟩

def permPathStepB : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x10,some ⟨4648,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805920,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598322176,2048,0⟩), (.x23,some ⟨9125956136,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

def groupEntryInitialA : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

def groupPathStepA : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨2101248,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,2048⟩), (.x23,some ⟨9127660072,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

def compEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

def compPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4352,1048576,256⟩), (.x11,some (con 64)), (.x12,some ⟨4384,1048576,256⟩), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

def drawEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,0⟩), (.x11,some (con 15)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

def drawPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4576,1048576,256⟩), (.x11,some (con 15)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

def permEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

def permPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4648,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805920,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

def groupEntryInitial : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126808104,851968,0⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

def groupPathStep : Env :=
  [(.x1,some (con 2144)), (.x2,some (con 2560)), (.x3,some (con 3808)), (.x4,some (con 4640)), (.x6,some (con 5472)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 5888)), (.x15,some (con 7136)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 7968)), (.x21,some (con 8589934592)), (.x22,some ⟨8598326272,2048,2048⟩), (.x23,some ⟨9127660072,851968,851968⟩), (.x24,some (con 8800)), (.x25,some (con 9216)), (.x26,some (con 10464)), (.x27,some (con 16383)), (.x28,some (con 13312)), (.x31,some (con 18446744073709549016))]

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

theorem permPath : Path 4094 perms permMid 159744 4096 :=
  unroll (c := 78) (q := 2) 2047 20 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bumpPath : Path 4094 permMid permBump 1 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem permPathB : Path 4095 permsB permEndB 159666 4094 :=
  unroll (c := 78) (q := 2) 2046 20 permPathStepB rfl (by decide) permPeriodB
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem permTailB : Path 4095 permEndB groupPrepB 77 2 :=
  plain 19 rfl (by decide) (by decide +kernel)

theorem groupEntryA : Path 4094 groupPrepA groupsA 2 0 :=
  enter 2 groupEntryInitialA rfl (by decide) (by decide +kernel) (by decide +kernel)

theorem groupChunkA0 : SegC 4094 0 147496 197 groupsA.env groupMidA1 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA1 : SegC 4094 0 147693 197 groupMidA1 groupMidA2 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA2 : SegC 4094 0 147890 197 groupMidA2 groupMidA3 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA3 : SegC 4094 0 148087 197 groupMidA3 groupMidA4 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA4 : SegC 4094 0 148284 197 groupMidA4 groupMidA5 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA5 : SegC 4094 0 148481 197 groupMidA5 groupMidA6 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA6 : SegC 4094 0 148678 197 groupMidA6 groupMidA7 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA7 : SegC 4094 0 148875 197 groupMidA7 groupMidA8 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA8 : SegC 4094 0 149072 197 groupMidA8 groupMidA9 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA9 : SegC 4094 0 149269 197 groupMidA9 groupMidA10 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA10 : SegC 4094 0 149466 197 groupMidA10 groupMidA11 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA11 : SegC 4094 0 149663 197 groupMidA11 groupMidA12 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA12 : SegC 4094 0 149860 197 groupMidA12 groupMidA13 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA13 : SegC 4094 0 150057 197 groupMidA13 groupMidA14 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA14 : SegC 4094 0 150254 197 groupMidA14 groupMidA15 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA15 : SegC 4094 0 150451 197 groupMidA15 groupMidA16 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA16 : SegC 4094 0 150648 197 groupMidA16 groupMidA17 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA17 : SegC 4094 0 150845 197 groupMidA17 groupMidA18 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA18 : SegC 4094 0 151042 197 groupMidA18 groupMidA19 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA19 : SegC 4094 0 151239 197 groupMidA19 groupMidA20 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA20 : SegC 4094 0 151436 197 groupMidA20 groupMidA21 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA21 : SegC 4094 0 151633 197 groupMidA21 groupMidA22 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA22 : SegC 4094 0 151830 197 groupMidA22 groupMidA23 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA23 : SegC 4094 0 152027 197 groupMidA23 groupMidA24 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA24 : SegC 4094 0 152224 197 groupMidA24 groupMidA25 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA25 : SegC 4094 0 152421 197 groupMidA25 groupMidA26 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA26 : SegC 4094 0 152618 197 groupMidA26 groupMidA27 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA27 : SegC 4094 0 152815 197 groupMidA27 groupMidA28 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA28 : SegC 4094 0 153012 197 groupMidA28 groupMidA29 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA29 : SegC 4094 0 153209 197 groupMidA29 groupMidA30 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA30 : SegC 4094 0 153406 197 groupMidA30 groupMidA31 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA31 : SegC 4094 0 153603 197 groupMidA31 groupMidA32 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA32 : SegC 4094 0 153800 197 groupMidA32 groupMidA33 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA33 : SegC 4094 0 153997 197 groupMidA33 groupMidA34 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA34 : SegC 4094 0 154194 197 groupMidA34 groupMidA35 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA35 : SegC 4094 0 154391 197 groupMidA35 groupMidA36 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA36 : SegC 4094 0 154588 197 groupMidA36 groupMidA37 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA37 : SegC 4094 0 154785 197 groupMidA37 groupMidA38 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA38 : SegC 4094 0 154982 197 groupMidA38 groupMidA39 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA39 : SegC 4094 0 155179 197 groupMidA39 groupMidA40 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA40 : SegC 4094 0 155376 197 groupMidA40 groupMidA41 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA41 : SegC 4094 0 155573 197 groupMidA41 groupMidA42 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA42 : SegC 4094 0 155770 197 groupMidA42 groupMidA43 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA43 : SegC 4094 0 155967 197 groupMidA43 groupMidA44 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA44 : SegC 4094 0 156164 197 groupMidA44 groupMidA45 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA45 : SegC 4094 0 156361 197 groupMidA45 groupMidA46 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA46 : SegC 4094 0 156558 197 groupMidA46 groupMidA47 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA47 : SegC 4094 0 156755 197 groupMidA47 groupMidA48 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA48 : SegC 4094 0 156952 197 groupMidA48 groupMidA49 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA49 : SegC 4094 0 157149 197 groupMidA49 groupMidA50 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA50 : SegC 4094 0 157346 197 groupMidA50 groupMidA51 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA51 : SegC 4094 0 157543 197 groupMidA51 groupMidA52 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA52 : SegC 4094 0 157740 197 groupMidA52 groupMidA53 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA53 : SegC 4094 0 157937 197 groupMidA53 groupMidA54 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA54 : SegC 4094 0 158134 197 groupMidA54 groupMidA55 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA55 : SegC 4094 0 158331 197 groupMidA55 groupMidA56 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA56 : SegC 4094 0 158528 197 groupMidA56 groupMidA57 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA57 : SegC 4094 0 158725 197 groupMidA57 groupMidA58 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA58 : SegC 4094 0 158922 197 groupMidA58 groupMidA59 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA59 : SegC 4094 0 159119 197 groupMidA59 groupMidA60 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA60 : SegC 4094 0 159316 197 groupMidA60 groupMidA61 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA61 : SegC 4094 0 159513 197 groupMidA61 groupMidA62 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA62 : SegC 4094 0 159710 197 groupMidA62 groupMidA63 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkA63 : SegC 4094 0 159907 198 groupMidA63 groupPathStepA 639 63 :=
  SegC.of (by decide +kernel)

theorem groupSegA : SegC 4094 0 147496 12609 groupsA.env groupPathStepA 40833 4032 :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((groupChunkA0).join groupChunkA1).join groupChunkA2).join groupChunkA3).join groupChunkA4).join groupChunkA5).join groupChunkA6).join groupChunkA7).join groupChunkA8).join groupChunkA9).join groupChunkA10).join groupChunkA11).join groupChunkA12).join groupChunkA13).join groupChunkA14).join groupChunkA15).join groupChunkA16).join groupChunkA17).join groupChunkA18).join groupChunkA19).join groupChunkA20).join groupChunkA21).join groupChunkA22).join groupChunkA23).join groupChunkA24).join groupChunkA25).join groupChunkA26).join groupChunkA27).join groupChunkA28).join groupChunkA29).join groupChunkA30).join groupChunkA31).join groupChunkA32).join groupChunkA33).join groupChunkA34).join groupChunkA35).join groupChunkA36).join groupChunkA37).join groupChunkA38).join groupChunkA39).join groupChunkA40).join groupChunkA41).join groupChunkA42).join groupChunkA43).join groupChunkA44).join groupChunkA45).join groupChunkA46).join groupChunkA47).join groupChunkA48).join groupChunkA49).join groupChunkA50).join groupChunkA51).join groupChunkA52).join groupChunkA53).join groupChunkA54).join groupChunkA55).join groupChunkA56).join groupChunkA57).join groupChunkA58).join groupChunkA59).join groupChunkA60).join groupChunkA61).join groupChunkA62).join groupChunkA63

theorem groupPathA : Path 4094 groupsA latchA 40833 4032 :=
  unrollS (c := 40833) (q := 4032) 0 12609 groupPathStepA rfl (by decide) groupPeriodA groupSegA
    (by decide +kernel) (by decide +kernel)

theorem groupChunkB0 : SegC 4095 0 160105 197 groupsB.env groupMid1 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB1 : SegC 4095 0 160302 197 groupMid1 groupMid2 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB2 : SegC 4095 0 160499 197 groupMid2 groupMid3 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB3 : SegC 4095 0 160696 197 groupMid3 groupMid4 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB4 : SegC 4095 0 160893 197 groupMid4 groupMid5 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB5 : SegC 4095 0 161090 197 groupMid5 groupMid6 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB6 : SegC 4095 0 161287 197 groupMid6 groupMid7 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB7 : SegC 4095 0 161484 197 groupMid7 groupMid8 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB8 : SegC 4095 0 161681 197 groupMid8 groupMid9 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB9 : SegC 4095 0 161878 197 groupMid9 groupMid10 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB10 : SegC 4095 0 162075 197 groupMid10 groupMid11 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB11 : SegC 4095 0 162272 197 groupMid11 groupMid12 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB12 : SegC 4095 0 162469 197 groupMid12 groupMid13 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB13 : SegC 4095 0 162666 197 groupMid13 groupMid14 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB14 : SegC 4095 0 162863 197 groupMid14 groupMid15 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB15 : SegC 4095 0 163060 197 groupMid15 groupMid16 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB16 : SegC 4095 0 163257 197 groupMid16 groupMid17 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB17 : SegC 4095 0 163454 197 groupMid17 groupMid18 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB18 : SegC 4095 0 163651 197 groupMid18 groupMid19 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB19 : SegC 4095 0 163848 197 groupMid19 groupMid20 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB20 : SegC 4095 0 164045 197 groupMid20 groupMid21 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB21 : SegC 4095 0 164242 197 groupMid21 groupMid22 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB22 : SegC 4095 0 164439 197 groupMid22 groupMid23 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB23 : SegC 4095 0 164636 197 groupMid23 groupMid24 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB24 : SegC 4095 0 164833 197 groupMid24 groupMid25 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB25 : SegC 4095 0 165030 197 groupMid25 groupMid26 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB26 : SegC 4095 0 165227 197 groupMid26 groupMid27 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB27 : SegC 4095 0 165424 197 groupMid27 groupMid28 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB28 : SegC 4095 0 165621 197 groupMid28 groupMid29 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB29 : SegC 4095 0 165818 197 groupMid29 groupMid30 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB30 : SegC 4095 0 166015 197 groupMid30 groupMid31 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB31 : SegC 4095 0 166212 197 groupMid31 groupMid32 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB32 : SegC 4095 0 166409 197 groupMid32 groupMid33 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB33 : SegC 4095 0 166606 197 groupMid33 groupMid34 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB34 : SegC 4095 0 166803 197 groupMid34 groupMid35 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB35 : SegC 4095 0 167000 197 groupMid35 groupMid36 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB36 : SegC 4095 0 167197 197 groupMid36 groupMid37 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB37 : SegC 4095 0 167394 197 groupMid37 groupMid38 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB38 : SegC 4095 0 167591 197 groupMid38 groupMid39 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB39 : SegC 4095 0 167788 197 groupMid39 groupMid40 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB40 : SegC 4095 0 167985 197 groupMid40 groupMid41 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB41 : SegC 4095 0 168182 197 groupMid41 groupMid42 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB42 : SegC 4095 0 168379 197 groupMid42 groupMid43 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB43 : SegC 4095 0 168576 197 groupMid43 groupMid44 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB44 : SegC 4095 0 168773 197 groupMid44 groupMid45 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB45 : SegC 4095 0 168970 197 groupMid45 groupMid46 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB46 : SegC 4095 0 169167 197 groupMid46 groupMid47 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB47 : SegC 4095 0 169364 197 groupMid47 groupMid48 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB48 : SegC 4095 0 169561 197 groupMid48 groupMid49 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB49 : SegC 4095 0 169758 197 groupMid49 groupMid50 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB50 : SegC 4095 0 169955 197 groupMid50 groupMid51 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB51 : SegC 4095 0 170152 197 groupMid51 groupMid52 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB52 : SegC 4095 0 170349 197 groupMid52 groupMid53 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB53 : SegC 4095 0 170546 197 groupMid53 groupMid54 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB54 : SegC 4095 0 170743 197 groupMid54 groupMid55 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB55 : SegC 4095 0 170940 197 groupMid55 groupMid56 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB56 : SegC 4095 0 171137 197 groupMid56 groupMid57 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB57 : SegC 4095 0 171334 197 groupMid57 groupMid58 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB58 : SegC 4095 0 171531 197 groupMid58 groupMid59 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB59 : SegC 4095 0 171728 197 groupMid59 groupMid60 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB60 : SegC 4095 0 171925 197 groupMid60 groupMid61 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB61 : SegC 4095 0 172122 197 groupMid61 groupMid62 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB62 : SegC 4095 0 172319 197 groupMid62 groupMid63 638 63 :=
  SegC.of (by decide +kernel)

theorem groupChunkB63 : SegC 4095 0 172516 198 groupMid63 groupPathStep 639 63 :=
  SegC.of (by decide +kernel)

theorem groupSegB : SegC 4095 0 160105 12609 groupsB.env groupPathStep 40833 4032 :=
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

theorem blockFirst : Path 4094 tile permBump 356360 20480 :=
  ((((((((compEntry.join compPath).join compTail).join drawEntry).join drawPath).join drawTail).join
    permEntry).join permPath).join bumpPath)

theorem blockPermB : Path 4095 permsB groupPrepB 159743 4096 := permPathB.join permTailB
theorem blockGroupA : Path 4094 groupPrepA latchA 40835 4032 := groupEntryA.join groupPathA
theorem blockGroupB : Path 4095 groupsB blockTest 40834 4032 := groupPathB.join latchPath

theorem blockPath (t : Nat) (ht : t ≤ 4094) (s : MachineState) (h : Ready tile t 0 s)
    (c' q' : Nat) (tail : ∀ n, Ready blockTest (t+1) 0 n → Good n c' q') :
    Good s (597772+c') (32640+q') := by
  rw [show 597772+c' = 356360+(159743+(40835+(40834+c'))) by omega,
      show 32640+q' = 20480+(4096+(4032+(4032+q'))) by omega]
  apply blockFirst t ht s h
  intro n1 h1
  apply blockPermB (t+1) (by omega) n1 ⟨h1.1, link_ok permLink (idF t 0) (lift_ok t) h1.2⟩
  intro n2 h2
  apply blockGroupA t ht n2 ⟨h2.1, link_ok groupLink (bumpT_ok t 0) (idF t 0) h2.2⟩
  intro n3 h3
  exact blockGroupB (t+1) (by omega) n3 ⟨h3.1, link_ok latchLink (idF t 0) (lift_ok t) h3.2⟩ c' q' tail

end C19B.Prover
