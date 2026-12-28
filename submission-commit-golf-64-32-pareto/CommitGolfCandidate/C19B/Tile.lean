import CommitGolfCandidate.C19B.Paths
import CommitGolfCandidate.C19B.Periodic

namespace C19B.Prover
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def entry : Site := ⟨0,
  [(.x5,some (con 0)), (.x10,some (con 4096)), (.x11,some (con 4294971392)), (.x12,some (con 8589934592))]⟩

def tile : Site := ⟨4134,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def compress : Site := ⟨4136,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,512⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,512⟩), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def compEnd : Site := ⟨28700,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052160,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨1052192,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def drawPrep : Site := ⟨28710,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def draws : Site := ⟨28713,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 2)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,512⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def drawEnd : Site := ⟨32807,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 2)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x10,some ⟨1052384,1048576,0⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def permPrep : Site := ⟨32808,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 2)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def perms : Site := ⟨32813,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x10,some ⟨4136,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def permEnd : Site := ⟨69659,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x10,some ⟨1052200,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9127657056,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def groupPrep : Site := ⟨69676,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨1052672,1048576,0⟩), (.x11,some (con 200)), (.x13,some (con 1)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def groups64 : Site := ⟨69679,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752)), (.x30,some (con 26416))]⟩

def latch : Site := ⟨80134,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127657440,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def tileTest : Site := ⟨80135,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967297,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598326272,2048,0⟩), (.x23,some ⟨9127657440,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

def header7 : Site := ⟨80140,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x21,some (con 8589934592))]⟩

def tileZero : Site := ⟨4134,
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x5,some (con 0)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x9,some (con 25584)), (.x29,some (con 4096)), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some (con 4294967296)), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some (con 8598324224)), (.x23,some (con 9126805472)), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]⟩

/-- The one-time jump bypasses the alignment space at startup. -/
def launch : Site := ⟨33,tileZero.env⟩

theorem initLinear : Path 0 entry launch 33 0 :=
  plain 33 rfl (by decide) (by decide +kernel)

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
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x10,some ⟨4096,1048576,0⟩), (.x11,some (con 64)), (.x12,some ⟨4128,1048576,0⟩), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]

theorem compEntry : Path 4095 tile compress 2 0 :=
  enter 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def compPathStep : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x10,some ⟨4608,1048576,512⟩), (.x11,some (con 64)), (.x12,some ⟨4640,1048576,512⟩), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]

theorem compPath : Path 4095 compress compEnd 81880 8188 :=
  unroll (c := 40) (q := 4) 2046 12 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem compTail : Path 4095 compEnd drawPrep 38 4 :=
  plain 10 rfl (by decide) (by decide +kernel)

def drawEntryInitial : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 2)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x10,some ⟨4320,1048576,0⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]

theorem drawEntry : Path 4095 drawPrep draws 3 0 :=
  enter 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def drawPathStep : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 2)), (.x9,some (con 25584)), (.x29,some ⟨4096,1048576,0⟩), (.x10,some ⟨4832,1048576,512⟩), (.x11,some (con 32)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]

theorem drawPath : Path 4095 draws drawEnd 12282 0 :=
  unroll (c := 6) (q := 0) 2046 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem drawTail : Path 4095 drawEnd permPrep 5 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem launchPath : Path 0 launch tileZero 1 0 :=
  jumpPath (off := 16404) (by decide) rfl rfl (by decide +kernel)

theorem initPath : Path 0 entry tileZero 34 0 := initLinear.join launchPath

def permEntryInitial : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x10,some ⟨4136,1048576,0⟩), (.x11,some (con 200)), (.x12,some ⟨9126805504,851968,0⟩), (.x13,some (con 1)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]

theorem permEntry : Path 4095 permPrep perms 5 0 :=
  enter 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def permPathStep : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x10,some ⟨4648,1048576,512⟩), (.x11,some (con 200)), (.x12,some ⟨9126805920,851968,416⟩), (.x13,some (con 1)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752))]

theorem permPath : Path 4095 perms permEnd 155572 4094 :=
  unroll (c := 76) (q := 2) 2046 18 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem permTail : Path 4095 permEnd groupPrep 75 2 :=
  plain 17 rfl (by decide) (by decide +kernel)

def groupEntryInitial : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨8598324224,2048,0⟩), (.x23,some ⟨9126805472,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752)), (.x30,some (con 26416))]

theorem groupEntry : Path 4095 groupPrep groups64 3 0 :=
  enter 3 groupEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel)

def halfEnv (x22b x23b : Nat) : Env :=
  [(.x1,some (con 2704)), (.x2,some (con 3536)), (.x3,some (con 4784)), (.x4,some (con 5200)), (.x6,some (con 6032)), (.x16,some (con 20592)), (.x7,some (con 21424)), (.x5,some (con 0)), (.x9,some (con 25584)), (.x29,some ⟨1052672,1048576,0⟩), (.x11,some (con 64)), (.x13,some (con 0)), (.x14,some (con 7280)), (.x15,some (con 8112)), (.x8,some ⟨4294967296,1,0⟩), (.x17,some (con 23088)), (.x18,some (con 23920)), (.x19,some (con 8528)), (.x21,some (con 21840)), (.x22,some ⟨x22b,2048,0⟩), (.x23,some ⟨x23b,851968,0⟩), (.x24,some (con 9776)), (.x25,some (con 10608)), (.x26,some (con 11440)), (.x27,some (con 12272)), (.x20,some (con 13104)), (.x28,some (con 39936)), (.x31,some (con 24752)), (.x30,some (con 26416))]

def groupSite1 : Site := ⟨69842,halfEnv 8598324224 9126805472⟩
def groupSite2 : Site := ⟨70006,halfEnv 8598324224 9126845408⟩
def groupSite3 : Site := ⟨70169,halfEnv 8598324224 9126845408⟩
def groupSite4 : Site := ⟨70332,halfEnv 8598324224 9126845408⟩
def groupSite5 : Site := ⟨70496,halfEnv 8598324224 9126885344⟩
def groupSite6 : Site := ⟨70659,halfEnv 8598324224 9126885344⟩
def groupSite7 : Site := ⟨70822,halfEnv 8598324224 9126885344⟩
def groupSite8 : Site := ⟨70986,halfEnv 8598324224 9126925280⟩
def groupSite9 : Site := ⟨71149,halfEnv 8598324224 9126925280⟩
def groupSite10 : Site := ⟨71312,halfEnv 8598324224 9126925280⟩
def groupSite11 : Site := ⟨71476,halfEnv 8598324224 9126965216⟩
def groupSite12 : Site := ⟨71639,halfEnv 8598324224 9126965216⟩
def groupSite13 : Site := ⟨71802,halfEnv 8598324224 9126965216⟩
def groupSite14 : Site := ⟨71966,halfEnv 8598324224 9127005152⟩
def groupSite15 : Site := ⟨72129,halfEnv 8598324224 9127005152⟩
def groupSite16 : Site := ⟨72292,halfEnv 8598324224 9127005152⟩
def groupSite17 : Site := ⟨72456,halfEnv 8598324224 9127045088⟩
def groupSite18 : Site := ⟨72619,halfEnv 8598324224 9127045088⟩
def groupSite19 : Site := ⟨72782,halfEnv 8598324224 9127045088⟩
def groupSite20 : Site := ⟨72946,halfEnv 8598324224 9127085024⟩
def groupSite21 : Site := ⟨73109,halfEnv 8598324224 9127085024⟩
def groupSite22 : Site := ⟨73272,halfEnv 8598324224 9127085024⟩
def groupSite23 : Site := ⟨73436,halfEnv 8598324224 9127124960⟩
def groupSite24 : Site := ⟨73599,halfEnv 8598324224 9127124960⟩
def groupSite25 : Site := ⟨73762,halfEnv 8598324224 9127124960⟩
def groupSite26 : Site := ⟨73926,halfEnv 8598324224 9127164896⟩
def groupSite27 : Site := ⟨74089,halfEnv 8598324224 9127164896⟩
def groupSite28 : Site := ⟨74252,halfEnv 8598324224 9127164896⟩
def groupSite29 : Site := ⟨74416,halfEnv 8598324224 9127204832⟩
def groupSite30 : Site := ⟨74579,halfEnv 8598324224 9127204832⟩
def groupSite31 : Site := ⟨74742,halfEnv 8598324224 9127204832⟩
def groupSite32 : Site := ⟨74906,halfEnv 8598324224 9127244768⟩
def groupSite33 : Site := ⟨75069,halfEnv 8598324224 9127244768⟩
def groupSite34 : Site := ⟨75232,halfEnv 8598324224 9127244768⟩
def groupSite35 : Site := ⟨75396,halfEnv 8598324224 9127284704⟩
def groupSite36 : Site := ⟨75559,halfEnv 8598324224 9127284704⟩
def groupSite37 : Site := ⟨75722,halfEnv 8598324224 9127284704⟩
def groupSite38 : Site := ⟨75886,halfEnv 8598324224 9127324640⟩
def groupSite39 : Site := ⟨76049,halfEnv 8598324224 9127324640⟩
def groupSite40 : Site := ⟨76212,halfEnv 8598324224 9127324640⟩
def groupSite41 : Site := ⟨76376,halfEnv 8598324224 9127364576⟩
def groupSite42 : Site := ⟨76539,halfEnv 8598324224 9127364576⟩
def groupSite43 : Site := ⟨76702,halfEnv 8598324224 9127364576⟩
def groupSite44 : Site := ⟨76866,halfEnv 8598324224 9127404512⟩
def groupSite45 : Site := ⟨77029,halfEnv 8598324224 9127404512⟩
def groupSite46 : Site := ⟨77192,halfEnv 8598324224 9127404512⟩
def groupSite47 : Site := ⟨77356,halfEnv 8598324224 9127444448⟩
def groupSite48 : Site := ⟨77519,halfEnv 8598324224 9127444448⟩
def groupSite49 : Site := ⟨77682,halfEnv 8598324224 9127444448⟩
def groupSite50 : Site := ⟨77846,halfEnv 8598324224 9127484384⟩
def groupSite51 : Site := ⟨78009,halfEnv 8598324224 9127484384⟩
def groupSite52 : Site := ⟨78172,halfEnv 8598324224 9127484384⟩
def groupSite53 : Site := ⟨78336,halfEnv 8598324224 9127524320⟩
def groupSite54 : Site := ⟨78499,halfEnv 8598324224 9127524320⟩
def groupSite55 : Site := ⟨78662,halfEnv 8598324224 9127524320⟩
def groupSite56 : Site := ⟨78826,halfEnv 8598324224 9127564256⟩
def groupSite57 : Site := ⟨78989,halfEnv 8598324224 9127564256⟩
def groupSite58 : Site := ⟨79152,halfEnv 8598324224 9127564256⟩
def groupSite59 : Site := ⟨79316,halfEnv 8598324224 9127604192⟩
def groupSite60 : Site := ⟨79479,halfEnv 8598324224 9127604192⟩
def groupSite61 : Site := ⟨79642,halfEnv 8598324224 9127604192⟩
def groupSite62 : Site := ⟨79806,halfEnv 8598324224 9127644128⟩
def groupSite63 : Site := ⟨79969,halfEnv 8598324224 9127644128⟩

private theorem groupPath0 : Path 4095 groups64 groupSite4 2417 252 :=
  plain 653 rfl (by decide) (by decide +kernel)

private theorem groupPath1 : Path 4095 groupSite4 groupSite8 2418 252 :=
  plain 654 rfl (by decide) (by decide +kernel)

private theorem groupPath2 : Path 4095 groupSite8 groupSite12 2417 252 :=
  plain 653 rfl (by decide) (by decide +kernel)

private theorem groupPath3 : Path 4095 groupSite12 groupSite16 2417 252 :=
  plain 653 rfl (by decide) (by decide +kernel)

private theorem groupPath4 : Path 4095 groupSite16 groupSite20 2418 252 :=
  plain 654 rfl (by decide) (by decide +kernel)

private theorem groupPath5 : Path 4095 groupSite20 groupSite24 2417 252 :=
  plain 653 rfl (by decide) (by decide +kernel)

private theorem groupPath6 : Path 4095 groupSite24 groupSite28 2417 252 :=
  plain 653 rfl (by decide) (by decide +kernel)

private theorem groupPath7 : Path 4095 groupSite28 groupSite32 2418 252 :=
  plain 654 rfl (by decide) (by decide +kernel)

private theorem groupPath8 : Path 4095 groupSite32 groupSite36 2417 252 :=
  plain 653 rfl (by decide) (by decide +kernel)

private theorem groupPath9 : Path 4095 groupSite36 groupSite40 2417 252 :=
  plain 653 rfl (by decide) (by decide +kernel)

private theorem groupPath10 : Path 4095 groupSite40 groupSite44 2418 252 :=
  plain 654 rfl (by decide) (by decide +kernel)

private theorem groupPath11 : Path 4095 groupSite44 groupSite48 2417 252 :=
  plain 653 rfl (by decide) (by decide +kernel)

private theorem groupPath12 : Path 4095 groupSite48 groupSite52 2417 252 :=
  plain 653 rfl (by decide) (by decide +kernel)

private theorem groupPath13 : Path 4095 groupSite52 groupSite56 2418 252 :=
  plain 654 rfl (by decide) (by decide +kernel)

private theorem groupPath14 : Path 4095 groupSite56 groupSite60 2417 252 :=
  plain 653 rfl (by decide) (by decide +kernel)

private theorem groupPath15 : Path 4095 groupSite60 latch 2419 252 :=
  plain 655 rfl (by decide) (by decide +kernel)

theorem groupPath : Path 4095 groups64 latch 38679 4032 :=
  ((((groupPath0.join groupPath1).join (groupPath2.join groupPath3)).join ((groupPath4.join groupPath5).join (groupPath6.join groupPath7))).join (((groupPath8.join groupPath9).join (groupPath10.join groupPath11)).join ((groupPath12.join groupPath13).join (groupPath14.join groupPath15))))

def postTile : Site := ⟨80137,
  [(.x5,some (con 0)), (.x8,some (con 4294971392)), (.x11,some (con 64)), (.x13,some (con 0)), (.x22,some (con 8606712832))]⟩

theorem postTilePath : Path 0 postTile header7 3 0 :=
  plain 3 rfl (by decide) (by decide +kernel)

theorem latchPath : Path 4095 latch tileTest 1 0 :=
  plain 1 rfl (by decide) (by decide +kernel)

theorem tilePath : Path 4095 tile tileTest 288545 16320 :=
  ((((((((((compEntry.join compPath).join compTail).join drawEntry).join drawPath).join drawTail).join permEntry).join permPath).join permTail).join
    groupEntry).join groupPath).join latchPath

end C19B.Prover
