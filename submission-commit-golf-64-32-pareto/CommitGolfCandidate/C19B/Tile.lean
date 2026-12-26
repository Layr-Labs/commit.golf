import CommitGolfCandidate.C19B.Paths
import CommitGolfCandidate.C19B.Periodic

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def entry : Site := ⟨0,
  [(.x10,some (con 4096)), (.x11,some (con 4294971392)), (.x12,some (con 8589934592))]⟩

def tile : Site := ⟨31,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def compress : Site := ⟨33,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,512⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,512⟩), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def compEnd : Site := ⟨24597,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052160,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨1052192,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def drawPrep : Site := ⟨24607,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def draws : Site := ⟨24610,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,512⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def drawEnd : Site := ⟨28704,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052384,1048576,0⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def drawJump : Site := ⟨28705,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052384,1048576,0⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def permPrep : Site := ⟨32801,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def perms : Site := ⟨32806,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def permEnd : Site := ⟨69652,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052200,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9127657056,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def groupPrep : Site := ⟨69669,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def groups64 : Site := ⟨69671,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,1024⟩), (.x23,some ⟨9126818784,851968,425984⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def latch : Site := ⟨80137,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598325248,2048,0⟩), (.x23,some ⟨9127670752,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def tileTest : Site := ⟨80138,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨1,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598325248,2048,0⟩), (.x23,some ⟨9127670752,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

def header7 : Site := ⟨80140,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def tileZero : Site := ⟨31,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x5,some (con 0)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x9,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some (con 0)), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some (con 8598323200)), (.x23,some (con 9126818784)), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]⟩

theorem initPath : Path 0 entry tileZero 31 0 :=
  plain 31 rfl (by decide) (by decide +kernel)

theorem jumpPath {x : Nat} {a b : Site} {off : BitVec 21} (lt : a.pc < 88661)
    (jl : read a.pc = .JAL .x0 off) (tg : tgt a.pc (signExtend21 off).toNat = some b.pc)
    (edge : link a.env b.env id id = true) : Path x a b 1 0 := by
  intro t ht s hs c' q' tail
  rw [Nat.zero_add]
  apply basic (direct hs.1 lt jl (by simp)) (by simp) rfl
    (n := execInstrBr s (.JAL .x0 off)) rfl
  apply tail
  exact ⟨pc_branch hs.1 (signExtend21 off) rfl tg,
    (link_ok edge (idF t 0) (idF t 0) hs.2).same (fun r => by simp [execInstrBr, MachineState.setReg])⟩

def compEntryInitial : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]

theorem compEntry : Path 4095 tile compress 2 0 :=
  enter 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def compPathStep : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4608,1048576,512⟩), (.x11,some (con 64)), (.x12,some ⟨4640,1048576,512⟩), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]

theorem compPath : Path 4095 compress compEnd 81880 8188 :=
  unroll (c := 40) (q := 4) 2046 12 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem compTail : Path 4095 compEnd drawPrep 38 4 :=
  plain 10 rfl (by decide) (by decide +kernel)

def drawEntryInitial : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,0⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]

theorem drawEntry : Path 4095 drawPrep draws 3 0 :=
  enter 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def drawPathStep : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 2)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4832,1048576,512⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]

theorem drawPath : Path 4095 draws drawEnd 12282 0 :=
  unroll (c := 6) (q := 0) 2046 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem drawTail : Path 4095 drawEnd drawJump 5 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem drawJumpPath : Path 4095 drawJump permPrep 1 0 :=
  jumpPath (off := 16384) (by decide) rfl rfl (by decide +kernel)

def permEntryInitial : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4136,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]

theorem permEntry : Path 4095 permPrep perms 5 0 :=
  enter 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def permPathStep : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨4096,1048576,0⟩), (.x10,some ⟨4648,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805920,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]

theorem permPath : Path 4095 perms permEnd 155572 4094 :=
  unroll (c := 76) (q := 2) 2046 18 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem permTail : Path 4095 permEnd groupPrep 75 2 :=
  plain 17 rfl (by decide) (by decide +kernel)

def groupEntryInitial : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨8598323200,2048,0⟩), (.x23,some ⟨9126818784,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]

theorem groupEntry : Path 4095 groupPrep groups64 2 0 :=
  enter 2 groupEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def halfEnv (x22b x23b : Nat) : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x8,some (con 4294971392)), (.x5,some (con 0)), (.x9,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x16,some ⟨0,1,0⟩), (.x17,some (con 2048)), (.x18,some (con 4096)), (.x19,some (con 8528)), (.x21,some (con 8589934592)), (.x22,some ⟨x22b,2048,1024⟩), (.x23,some ⟨x23b,851968,425984⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 26624)), (.x31,some (con 18446744073709538336))]

private theorem halfClaim0 : claims 4095 1 69671 654 groups64.env (halfEnv 8598323200 9126872032) 2418 252 = true := by decide +kernel
private theorem halfClaim1 : claims 4095 1 70325 654 (halfEnv 8598323200 9126872032) (halfEnv 8598323200 9126925280) 2418 252 = true := by decide +kernel
private theorem halfClaim2 : claims 4095 1 70979 654 (halfEnv 8598323200 9126925280) (halfEnv 8598323200 9126978528) 2418 252 = true := by decide +kernel
private theorem halfClaim3 : claims 4095 1 71633 654 (halfEnv 8598323200 9126978528) (halfEnv 8598323200 9127031776) 2418 252 = true := by decide +kernel
private theorem halfClaim4 : claims 4095 1 72287 654 (halfEnv 8598323200 9127031776) (halfEnv 8598323200 9127085024) 2418 252 = true := by decide +kernel
private theorem halfClaim5 : claims 4095 1 72941 654 (halfEnv 8598323200 9127085024) (halfEnv 8598323200 9127138272) 2418 252 = true := by decide +kernel
private theorem halfClaim6 : claims 4095 1 73595 654 (halfEnv 8598323200 9127138272) (halfEnv 8598323200 9127191520) 2418 252 = true := by decide +kernel
private theorem halfClaim7 : claims 4095 1 74249 655 (halfEnv 8598323200 9127191520) (halfEnv 8598324224 9127244768) 2419 252 = true := by decide +kernel
private theorem halfLinkAgain : link (halfEnv 8598324224 9127244768) groups64.env id bumpI = true := by decide +kernel
private theorem halfLinkDone : link (halfEnv 8598324224 9127244768) latch.env (fixI 1) id = true := by decide +kernel

theorem groupPath : Path 4095 groups64 latch 38690 4032 := by
  have h : Path 4095 groups64 latch ((1 + 1) * 19345) ((1 + 1) * 2016) := by
    apply repeatPath 1 5233
    intro t ht j hj s hp fit c' q' tail
    have sameOff : ∀ off k, off + k ≤ 5233 →
        ∀ u, u < k → read ((69671 + 5233 * j + off) + u) = read ((69671 + off) + u) := by
      intro off k hok u hu
      rw [show (69671 + 5233 * j + off) + u = 69671 + 5233 * j + (off + u) by omega,
          show (69671 + off) + u = 69671 + (off + u) by omega]
      exact halfPeriod j hj (off + u) (by omega)
    rw [show 19345 + c' = 2418 + (2418 + (2418 + (2418 + (2418 + (2418 + (2418 + (2419 + c'))))))) by omega,
        show 2016 + q' = 252 + (252 + (252 + (252 + (252 + (252 + (252 + (252 + q'))))))) by omega]
    apply linear (e := 69671) ht hj (by change At (69671 + 5233 * j) s at hp; exact hp) (by omega) (sameOff 0 654 (by omega)) fit halfClaim0
    intro n0 hn0 f0
    apply linear (e := 70325) ht hj (by rw [show 69671 + 5233 * j + 654 = 69671 + 5233 * j + 0 + 654 by omega]; exact hn0) (by omega) (sameOff 654 654 (by omega)) f0 halfClaim1
    intro n1 hn1 f1
    apply linear (e := 70979) ht hj (by rw [show 69671 + 5233 * j + 1308 = 69671 + 5233 * j + 654 + 654 by omega]; exact hn1) (by omega) (sameOff 1308 654 (by omega)) f1 halfClaim2
    intro n2 hn2 f2
    apply linear (e := 71633) ht hj (by rw [show 69671 + 5233 * j + 1962 = 69671 + 5233 * j + 1308 + 654 by omega]; exact hn2) (by omega) (sameOff 1962 654 (by omega)) f2 halfClaim3
    intro n3 hn3 f3
    apply linear (e := 72287) ht hj (by rw [show 69671 + 5233 * j + 2616 = 69671 + 5233 * j + 1962 + 654 by omega]; exact hn3) (by omega) (sameOff 2616 654 (by omega)) f3 halfClaim4
    intro n4 hn4 f4
    apply linear (e := 72941) ht hj (by rw [show 69671 + 5233 * j + 3270 = 69671 + 5233 * j + 2616 + 654 by omega]; exact hn4) (by omega) (sameOff 3270 654 (by omega)) f4 halfClaim5
    intro n5 hn5 f5
    apply linear (e := 73595) ht hj (by rw [show 69671 + 5233 * j + 3924 = 69671 + 5233 * j + 3270 + 654 by omega]; exact hn5) (by omega) (sameOff 3924 654 (by omega)) f5 halfClaim6
    intro n6 hn6 f6
    apply linear (e := 74249) ht hj (by rw [show 69671 + 5233 * j + 4578 = 69671 + 5233 * j + 3924 + 654 by omega]; exact hn6) (by omega) (sameOff 4578 655 (by omega)) f6 halfClaim7
    intro n7 hn7 f7
    apply tail n7
    split
    · rename_i eq; subst j
      exact ⟨by rw [show latch.pc = 69671 + 5233 * 1 + 4578 + 655 by decide]; exact hn7,
        link_ok halfLinkDone (fixI_ok t 0 1) (idF t 0) f7⟩
    · exact ⟨by rw [show groups64.pc + 5233 * (j + 1) = 69671 + 5233 * j + 4578 + 655 by dsimp [groups64]; omega]; exact hn7,
        link_ok halfLinkAgain (idF t j) (bumpI_ok t j) f7⟩
  simpa using h

theorem latchPath : Path 4095 latch tileTest 1 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem tilePath : Path 4095 tile tileTest 288556 16320 :=
  (((((((((((compEntry.join compPath).join compTail).join drawEntry).join drawPath).join drawTail).join drawJumpPath).join permEntry).join permPath).join permTail).join
    groupEntry).join groupPath).join latchPath

end C19B.Prover
