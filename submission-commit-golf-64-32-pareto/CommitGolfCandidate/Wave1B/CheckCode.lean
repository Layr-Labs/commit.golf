import CommitGolfCandidate.Wave1B.OpenCode

/-! # Wave 1B checker machine code specification and verification

Verifies all 1,565 words of `Artifact.submission.image .check` against `checkExpected`
in 15 chunks via `decide +kernel`, and provides `fetch_check` plus path-loop periodicity
lemmas for `CheckExec`.

Pair-merged salt: `pc = 17` jumps to the parity dispatch appended at `pc = 1401`. Even leaves
redo the replaced instruction and return to `pc = 18`; odd leaves build their own window
(`salt | values[0:128] | r[0:30] | tile | q[0:6] | offset | q[8:24]`, fold word `q[24:32]`)
in the same scratch `[256, 456)` and rejoin the common code at the permutation call (`pc = 80`). -/

namespace Wave1B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open GradedParent GradedParent.C18Machine
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open GradedTwoPermutation.Sampling.Wave1B
open C19B C20A

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000

abbrev checkImg : Image := Artifact.submission.image .check

/-! ### Checker machine code table (1,565 instructions) -/

def checkHeadExpected (pc : Nat) : Instr :=
  match pc with
  | 0 => .SLLI .x1 .x16 9
  | 1 => .SLLI .x2 .x16 5
  | 2 => .ADD .x1 .x1 .x2
  | 3 => .SLLI .x2 .x16 4
  | 4 => .ADD .x1 .x1 .x2
  | 5 => .ADDI .x2 .x17 (BitVec.ofNat 12 2048)
  | 6 => .JAL .x0 5828
  | 7 => .ADDI .x20 .x13 0
  | 8 => .ADDI .x21 .x14 0
  | 9 => .ADDI .x22 .x15 0
  | 10 => .ADDI .x23 .x11 0
  | 11 => .LUI .x29 4096
  | 12 => .ADD .x24 .x15 .x1
  | 13 => .BEQ .x16 .x0 3028
  | 14 => .LD .x19 .x20 0
  | 15 => .BLTU .x19 .x29 8
  | 16 => .JAL .x0 5528
  | 17 => .JAL .x0 5536
  | 18 => .ADDI .x11 .x0 64
  | 19 => .ADDI .x12 .x0 248
  | 20 => .ADDI .x13 .x0 0
  | 21 => .ECALL
  | _ => .ECALL

def checkMidExpected (k : Nat) : Instr :=
  match k with
  | 0 => .ADDI .x10 .x21 192
  | 1 => .ADDI .x12 .x0 408
  | 2 => .ECALL
  | 3 => .SRLI .x1 .x19 12
  | 4 => .SH .x0 .x1 278
  | 5 => .SLLI .x1 .x19 52
  | 6 => .SRLI .x2 .x1 53
  | 7 => .SLLI .x3 .x2 8
  | 8 => .SLLI .x4 .x2 7
  | 9 => .ADD .x3 .x3 .x4
  | 10 => .SLLI .x4 .x2 5
  | 11 => .ADD .x2 .x3 .x4
  | 12 => .ANDI .x1 .x19 1
  | 13 => .SLLI .x3 .x1 8
  | 14 => .SLLI .x4 .x1 5
  | 15 => .SUB .x3 .x3 .x4
  | 16 => .SLLI .x4 .x1 3
  | 17 => .SUB .x3 .x3 .x4
  | 18 => .ADD .x2 .x2 .x3
  | 19 => .SH .x0 .x2 438
  | 20 => .LD .x1 .x22 0
  | 21 => .SD .x0 .x1 440
  | 22 => .LD .x1 .x22 8
  | 23 => .SD .x0 .x1 448
  | 24 => .ADDI .x22 .x22 16
  | 25 => .LD .x28 .x0 248
  | 26 => .ADDI .x10 .x0 256
  | 27 => .ADDI .x11 .x0 200
  | 28 => .ADDI .x12 .x0 512
  | 29 => .ADDI .x13 .x0 1
  | 30 => .ECALL
  | 31 => .ANDI .x1 .x19 1
  | 32 => .SLLI .x3 .x1 3
  | 33 => .ADDI .x1 .x1 4095
  | 34 => .ANDI .x2 .x1 176
  | 35 => .LD .x4 .x2 512
  | 36 => .SD .x3 .x4 64
  | 37 => .LD .x4 .x2 520
  | 38 => .SD .x3 .x4 72
  | 39 => .LD .x4 .x2 528
  | 40 => .SD .x3 .x4 80
  | 41 => .ANDI .x2 .x1 144
  | 42 => .LD .x4 .x2 536
  | 43 => .XOR .x4 .x4 .x28
  | 44 => .ANDI .x2 .x1 24
  | 45 => .SD .x2 .x4 64
  | 46 => .ADDI .x0 .x0 0
  | 47 => .ADDI .x0 .x0 0
  | 48 => .ADDI .x10 .x0 0
  | 49 => .ADDI .x11 .x0 64
  | 50 => .ADDI .x12 .x0 64
  | _ => .ADDI .x13 .x0 0

def checkPathTailExpected (j : Nat) : Instr :=
  if j = 0 then .BNE .x1 .x0 72
  else if j < 9 then copy4Expected .x0 .x0 64 0 (j - 1)
  else if j < 17 then copy4Expected .x0 .x22 0 32 (j - 9)
  else if j = 17 then .JAL .x0 68
  else if j < 26 then copy4Expected .x0 .x22 0 0 (j - 18)
  else if j < 34 then copy4Expected .x0 .x0 64 32 (j - 26)
  else if j = 34 then .ECALL
  else .ADDI .x22 .x22 32

def checkPathExpected (h j : Nat) : Instr :=
  if h = 0 then
    if j = 0 then .ANDI .x1 .x19 1
    else checkPathTailExpected (j - 1)
  else
    match j with
    | 0 => .SRLI .x1 .x19 (BitVec.ofNat 6 h)
    | 1 => .ANDI .x1 .x1 1
    | k => checkPathTailExpected (k - 2)

def checkTailExpected (k : Nat) : Instr :=
  if k < 3 then
    match k with
    | 0 => .JAL .x0 3140
    | 1 => .SLLI .x3 .x3 5
    | _ => .ADD .x3 .x3 .x24
  else if k < 15 then
    let q := (k - 3) / 3
    match (k - 3) % 3 with
    | 0 => .LD .x1 .x0 (BitVec.ofNat 12 (64 + 8 * q))
    | 1 => .LD .x2 .x3 (BitVec.ofNat 12 (8 * q))
    | _ => .BNE .x1 .x2 (BitVec.ofNat 13 (2568 - 12 * q))
  else
    match k - 15 with
    | 0 => .ADDI .x20 .x20 8
    | 1 => .ADDI .x21 .x21 256
    | 2 => .ADDI .x16 .x16 (BitVec.ofNat 12 4095)
    | 3 => .JAL .x0 (BitVec.ofNat 21 (2^21 - 3024))
    | 4 => .BEQ .x24 .x15 2500
    | 5 => .ADDI .x11 .x0 64
    | 6 => .ADDI .x13 .x0 0
    | 7 => .SUB .x1 .x24 .x15
    | 8 => .ADDI .x2 .x0 560
    | 9 => .BEQ .x1 .x2 1592
    | _ => .ADDI .x7 .x0 1024

/-- Slot index of reduction instruction `j` (`0 ≤ j < 93`) within its stage (32-leaf tree). -/
def redSlot (j : Nat) : Nat :=
  if j < 48 then j / 3 else if j < 72 then (j - 48) / 3 else if j < 84 then (j - 72) / 3
  else if j < 90 then (j - 84) / 3 else (j - 90) / 3

/-- Slot index of reduction instruction `j` (`0 ≤ j < 189`) within its stage (64-leaf tree). -/
def redSlot7 (j : Nat) : Nat :=
  if j < 96 then j / 3 else if j < 144 then (j - 96) / 3 else if j < 168 then (j - 144) / 3
  else if j < 180 then (j - 168) / 3 else if j < 186 then (j - 180) / 3 else (j - 186) / 3

/-- Height-17 layer tail (`pc = 777..1159`): 64 pair compressions and a 63-compression reduction. -/
def bigExpected (j : Nat) : Instr :=
  if j < 96 then
    match j % 3 with
    | 0 => .ADDI .x10 .x24 (BitVec.ofNat 12 (64 * (j / 3)))
    | 1 => .ADDI .x12 .x7 (BitVec.ofNat 12 (32 * (j / 3)))
    | _ => .ECALL
  else if j = 96 then .ADDI .x4 .x24 2047
  else if j = 97 then .ADDI .x4 .x4 1
  else if j < 194 then
    match (j - 98) % 3 with
    | 0 => .ADDI .x10 .x4 (BitVec.ofNat 12 (64 * ((j - 98) / 3)))
    | 1 => .ADDI .x12 .x7 (BitVec.ofNat 12 (1024 + 32 * ((j - 98) / 3)))
    | _ => .ECALL
  else
    match (j - 194) % 3 with
    | 0 => .ADDI .x10 .x7 (BitVec.ofNat 12 (64 * redSlot7 (j - 194)))
    | 1 => .ADDI .x12 .x7 (BitVec.ofNat 12 (32 * redSlot7 (j - 194)))
    | _ => .ECALL

/-- Shared root comparison (`pc = 1160..1172`). -/
def cmpExpected (k : Nat) : Instr :=
  if k < 12 then
    let q := k / 3
    match k % 3 with
    | 0 => .LD .x1 .x0 (BitVec.ofNat 12 (1024 + 8 * q))
    | 1 => .LD .x2 .x23 (BitVec.ofNat 12 (8 * q))
    | _ => .BNE .x1 .x2 (BitVec.ofNat 13 (944 - 12 * q))
  else .JAL .x0 892

/-- Single-position tail (`pc = 1173..1388`): one height-17 step, then the height-18 layer. -/
def oneExpected (j : Nat) : Instr :=
  if j < 11 then
    match j with
    | 0 => .SRLI .x3 .x19 18
    | 1 => .SLLI .x3 .x3 6
    | 2 => .ADD .x10 .x3 .x24
    | 3 => .ADDI .x12 .x0 64
    | 4 => .ECALL
    | 5 => .SRLI .x3 .x19 18
    | 6 => .SLLI .x3 .x3 5
    | 7 => .ADD .x3 .x3 .x24
    | 8 => .ADDI .x3 .x3 2047
    | 9 => .ADDI .x3 .x3 2047
    | _ => .ADDI .x3 .x3 2
  else if j < 23 then
    let q := (j - 11) / 3
    match (j - 11) % 3 with
    | 0 => .LD .x1 .x0 (BitVec.ofNat 12 (64 + 8 * q))
    | 1 => .LD .x2 .x3 (BitVec.ofNat 12 (8 * q))
    | _ => .BNE .x1 .x2 (BitVec.ofNat 13 (848 - 12 * q))
  else if j = 23 then .ADDI .x4 .x24 2047
  else if j = 24 then .ADDI .x4 .x4 2047
  else if j = 25 then .ADDI .x4 .x4 2
  else if j < 122 then
    match (j - 26) % 3 with
    | 0 => .ADDI .x10 .x4 (BitVec.ofNat 12 (64 * ((j - 26) / 3)))
    | 1 => .ADDI .x12 .x0 (BitVec.ofNat 12 (1024 + 32 * ((j - 26) / 3)))
    | _ => .ECALL
  else if j < 215 then
    match (j - 122) % 3 with
    | 0 => .ADDI .x10 .x0 (BitVec.ofNat 12 (1024 + 64 * redSlot (j - 122)))
    | 1 => .ADDI .x12 .x0 (BitVec.ofNat 12 (1024 + 32 * redSlot (j - 122)))
    | _ => .ECALL
  else .JAL .x0 (BitVec.ofNat 21 (2^21 - 912))

/-- Length check continuation (`pc = 1389..1394`) and the exits (`1395..1400`). -/
def checkFinalExpected (k : Nat) : Instr :=
  match k with
  | 0 => .ADDI .x2 .x2 (BitVec.ofNat 12 2048)
  | 1 => .ADDI .x3 .x0 1
  | 2 => .BNE .x16 .x3 8
  | 3 => .ADDI .x2 .x2 (BitVec.ofNat 12 2048)
  | 4 => .BNE .x2 .x1 20
  | 5 => .JAL .x0 (BitVec.ofNat 21 (2^21 - 5548))
  | 6 => .ADDI .x5 .x0 1
  | 7 => .ADDI .x10 .x0 0
  | 8 => .ECALL
  | 9 => .ADDI .x5 .x0 1
  | 10 => .ADDI .x10 .x0 1
  | _ => .ECALL

/-- Parity dispatch (`pc = 1401..1404`) and the odd-leaf window builder (`pc = 1405..1462`):
`q = C(values[192:256]) → 432`, `r = C(values[128:192]) → 400`, `values[0:128] → 272`, tile at `430`,
offset at `438`, salt at `256`, fold word `[456, 464)` in `x28`, then back to the permutation call. -/
def checkOddExpected (k : Nat) : Instr :=
  if k < 12 then
    match k with
    | 0 => .ANDI .x1 .x19 1
    | 1 => .BNE .x1 .x0 12
    | 2 => .ADDI .x10 .x21 0
    | 3 => .JAL .x0 (BitVec.ofNat 21 (2^21 - 5544))
    | 4 => .ADDI .x10 .x21 192
    | 5 => .ADDI .x11 .x0 64
    | 6 => .ADDI .x12 .x0 432
    | 7 => .ADDI .x13 .x0 0
    | 8 => .ECALL
    | 9 => .ADDI .x10 .x21 128
    | 10 => .ADDI .x12 .x0 400
    | _ => .ECALL
  else if k < 44 then
    let q := (k - 12) / 2
    if (k - 12) % 2 = 0 then .LD .x1 .x21 (BitVec.ofNat 12 (0 + 8 * q))
    else .SD .x0 .x1 (BitVec.ofNat 12 (272 + 8 * q))
  else
    match k - 44 with
    | 0 => .SRLI .x1 .x19 12
    | 1 => .SH .x0 .x1 430
    | 2 => .SLLI .x1 .x19 52
    | 3 => .SRLI .x2 .x1 53
    | 4 => .SLLI .x3 .x2 8
    | 5 => .SLLI .x4 .x2 7
    | 6 => .ADD .x3 .x3 .x4
    | 7 => .SLLI .x4 .x2 5
    | 8 => .ADD .x2 .x3 .x4
    | 9 => .ADDI .x2 .x2 216
    | 10 => .SH .x0 .x2 438
    | 11 => .LD .x1 .x22 0
    | 12 => .SD .x0 .x1 256
    | 13 => .LD .x1 .x22 8
    | 14 => .SD .x0 .x1 264
    | 15 => .ADDI .x22 .x22 16
    | 16 => .LD .x28 .x0 456
    | _ => .JAL .x0 (BitVec.ofNat 21 (2^21 - 5528))

/-- c2 additions (`pc = 1463..1565`): the `k = 128` pre-pass that rebuilds the uncovered
height-17 layer entries from the slot-16 fields of non-first records (`1463..1511`), the
level-16 dispatch (`1512..1535`: first records continue at `714`, others compare their
height-16 node with the saved pair), and the first-record store of the pair and the
height-17 node (`1536..1565`). -/
def c2CheckExpected (k : Nat) : Instr :=
  match k with
  | 0 => .ADDI .x25 .x0 128  -- w1463
  | 1 => .ADDI .x3 .x0 128  -- w1464
  | 2 => .BNE .x16 .x3 7888  -- w1465
  | 3 => .BNE .x17 .x1 7920  -- w1466
  | 4 => .LUI .x7 32  -- w1467
  | 5 => .ADD .x7 .x7 .x15  -- w1468
  | 6 => .ADDI .x6 .x7 0  -- w1469
  | 7 => .ADDI .x8 .x7 1024  -- w1470
  | 8 => .SD .x6 .x0 0  -- w1471
  | 9 => .SD .x6 .x0 1024  -- w1472
  | 10 => .ADDI .x6 .x6 8  -- w1473
  | 11 => .BNE .x6 .x8 8180  -- w1474
  | 12 => .ADDI .x26 .x13 0  -- w1475
  | 13 => .ADDI .x27 .x0 4095  -- w1476
  | 14 => .ADDI .x9 .x7 1024  -- w1477
  | 15 => .ADDI .x30 .x15 528  -- w1478
  | 16 => .ADDI .x31 .x13 1024  -- w1479
  | 17 => .LD .x2 .x26 0  -- w1480
  | 18 => .SRLI .x2 .x2 17  -- w1481
  | 19 => .SLLI .x4 .x2 3  -- w1482
  | 20 => .ADD .x4 .x4 .x7  -- w1483
  | 21 => .ADDI .x6 .x0 1  -- w1484
  | 22 => .SD .x4 .x6 0  -- w1485
  | 23 => .BNE .x2 .x27 12  -- w1486
  | 24 => .SD .x9 .x30 0  -- w1487
  | 25 => .ADDI .x9 .x9 8  -- w1488
  | 26 => .ADDI .x27 .x2 0  -- w1489
  | 27 => .ADDI .x30 .x30 560  -- w1490
  | 28 => .ADDI .x26 .x26 8  -- w1491
  | 29 => .BNE .x26 .x31 8144  -- w1492
  | 30 => .ADDI .x6 .x7 0  -- w1493
  | 31 => .ADDI .x9 .x7 1024  -- w1494
  | 32 => .ADD .x30 .x15 .x1  -- w1495
  | 33 => .LD .x2 .x6 0  -- w1496
  | 34 => .BNE .x2 .x0 44  -- w1497
  | 35 => .LD .x4 .x9 0  -- w1498
  | 36 => .ADDI .x9 .x9 8  -- w1499
  | 37 => .LD .x2 .x4 0  -- w1500
  | 38 => .SD .x30 .x2 0  -- w1501
  | 39 => .LD .x2 .x4 8  -- w1502
  | 40 => .SD .x30 .x2 8  -- w1503
  | 41 => .LD .x2 .x4 16  -- w1504
  | 42 => .SD .x30 .x2 16  -- w1505
  | 43 => .LD .x2 .x4 24  -- w1506
  | 44 => .SD .x30 .x2 24  -- w1507
  | 45 => .ADDI .x6 .x6 8  -- w1508
  | 46 => .ADDI .x30 .x30 32  -- w1509
  | 47 => .BNE .x6 .x8 8136  -- w1510
  | 48 => .JAL .x0 2091136  -- w1511
  | 49 => .SRLI .x3 .x19 17  -- w1512
  | 50 => .BEQ .x3 .x25 16  -- w1513
  | 51 => .ADDI .x25 .x3 0  -- w1514
  | 52 => .SRLI .x1 .x19 16  -- w1515
  | 53 => .JAL .x0 2093944  -- w1516
  | 54 => .SRLI .x1 .x19 16  -- w1517
  | 55 => .ANDI .x1 .x1 1  -- w1518
  | 56 => .SLLI .x1 .x1 5  -- w1519
  | 57 => .ADDI .x4 .x1 2047  -- w1520
  | 58 => .ADDI .x4 .x4 1025  -- w1521
  | 59 => .LD .x1 .x0 64  -- w1522
  | 60 => .LD .x2 .x4 0  -- w1523
  | 61 => .BNE .x1 .x2 7688  -- w1524
  | 62 => .LD .x1 .x0 72  -- w1525
  | 63 => .LD .x2 .x4 8  -- w1526
  | 64 => .BNE .x1 .x2 7676  -- w1527
  | 65 => .LD .x1 .x0 80  -- w1528
  | 66 => .LD .x2 .x4 16  -- w1529
  | 67 => .BNE .x1 .x2 7664  -- w1530
  | 68 => .LD .x1 .x0 88  -- w1531
  | 69 => .LD .x2 .x4 24  -- w1532
  | 70 => .BNE .x1 .x2 7652  -- w1533
  | 71 => .ADDI .x22 .x22 32  -- w1534
  | 72 => .JAL .x0 2094076  -- w1535
  | 73 => .ADDI .x4 .x0 2047  -- w1536
  | 74 => .ADDI .x4 .x4 1025  -- w1537
  | 75 => .LD .x1 .x0 0  -- w1538
  | 76 => .SD .x4 .x1 0  -- w1539
  | 77 => .LD .x1 .x0 8  -- w1540
  | 78 => .SD .x4 .x1 8  -- w1541
  | 79 => .LD .x1 .x0 16  -- w1542
  | 80 => .SD .x4 .x1 16  -- w1543
  | 81 => .LD .x1 .x0 24  -- w1544
  | 82 => .SD .x4 .x1 24  -- w1545
  | 83 => .LD .x1 .x0 32  -- w1546
  | 84 => .SD .x4 .x1 32  -- w1547
  | 85 => .LD .x1 .x0 40  -- w1548
  | 86 => .SD .x4 .x1 40  -- w1549
  | 87 => .LD .x1 .x0 48  -- w1550
  | 88 => .SD .x4 .x1 48  -- w1551
  | 89 => .LD .x1 .x0 56  -- w1552
  | 90 => .SD .x4 .x1 56  -- w1553
  | 91 => .SRLI .x3 .x19 17  -- w1554
  | 92 => .SLLI .x3 .x3 5  -- w1555
  | 93 => .ADD .x3 .x3 .x24  -- w1556
  | 94 => .LD .x1 .x0 64  -- w1557
  | 95 => .SD .x3 .x1 0  -- w1558
  | 96 => .LD .x1 .x0 72  -- w1559
  | 97 => .SD .x3 .x1 8  -- w1560
  | 98 => .LD .x1 .x0 80  -- w1561
  | 99 => .SD .x3 .x1 16  -- w1562
  | 100 => .LD .x1 .x0 88  -- w1563
  | 101 => .SD .x3 .x1 24  -- w1564
  | _ => .JAL .x0 2093956  -- w1565

def checkExpected (pc : Nat) : Instr :=
  if pc < 22 then checkHeadExpected pc
  else if pc < 54 then
    let q := (pc - 22) / 2
    if (pc - 22) % 2 = 0 then .LD .x1 .x21 (BitVec.ofNat 12 (64 + 8 * q))
    else .SD .x0 .x1 (BitVec.ofNat 12 (280 + 8 * q))
  else if pc < 106 then checkMidExpected (pc - 54)
  else if pc < 143 then checkPathExpected 0 (pc - 106)
  else if pc < 751 then
    if pc = 713 then .JAL .x0 3196
    else checkPathExpected (1 + (pc - 143) / 38) ((pc - 143) % 38)
  else if pc < 777 then checkTailExpected (pc - 751)
  else if pc < 1160 then bigExpected (pc - 777)
  else if pc < 1173 then cmpExpected (pc - 1160)
  else if pc < 1389 then oneExpected (pc - 1173)
  else if pc < 1401 then checkFinalExpected (pc - 1389)
  else if pc < 1463 then checkOddExpected (pc - 1401)
  else c2CheckExpected (pc - 1463)

private def checkRange (lo hi : Nat) : Bool :=
  (List.range' lo (hi - lo)).all fun pc =>
    decide (instrOfPacked Artifact.checkCode pc = some (checkExpected pc))

private theorem check_ok_0 : checkRange 0 100 = true := by decide +kernel
private theorem check_ok_1 : checkRange 100 200 = true := by decide +kernel
private theorem check_ok_2 : checkRange 200 300 = true := by decide +kernel
private theorem check_ok_3 : checkRange 300 400 = true := by decide +kernel
private theorem check_ok_4 : checkRange 400 500 = true := by decide +kernel
private theorem check_ok_5 : checkRange 500 600 = true := by decide +kernel
private theorem check_ok_6 : checkRange 600 700 = true := by decide +kernel
private theorem check_ok_7 : checkRange 700 800 = true := by decide +kernel
private theorem check_ok_8 : checkRange 800 900 = true := by decide +kernel
private theorem check_ok_9 : checkRange 900 1000 = true := by decide +kernel
private theorem check_ok_10 : checkRange 1000 1100 = true := by decide +kernel
private theorem check_ok_11 : checkRange 1100 1200 = true := by decide +kernel
private theorem check_ok_12 : checkRange 1200 1300 = true := by decide +kernel
private theorem check_ok_13 : checkRange 1300 1401 = true := by decide +kernel
private theorem check_ok_14 : checkRange 1401 1463 = true := by decide +kernel
private theorem check_ok_15 : checkRange 1463 1566 = true := by decide +kernel

theorem check_code_eq (pc : Nat) (hlt : pc < 1566) :
    instrOfPacked Artifact.checkCode pc = some (checkExpected pc) := by
  have hmem : ∀ lo hi, checkRange lo hi = true → lo ≤ pc → pc < hi →
      instrOfPacked Artifact.checkCode pc = some (checkExpected pc) := by
    intro lo hi h hlo hhi
    exact of_decide_eq_true (List.all_eq_true.mp h pc (List.mem_range'.mpr ⟨pc - lo, by omega, by omega⟩))
  by_cases h0 : pc < 100
  · exact hmem 0 100 check_ok_0 (by omega) h0
  by_cases h1 : pc < 200
  · exact hmem 100 200 check_ok_1 (by omega) h1
  by_cases h2 : pc < 300
  · exact hmem 200 300 check_ok_2 (by omega) h2
  by_cases h3 : pc < 400
  · exact hmem 300 400 check_ok_3 (by omega) h3
  by_cases h4 : pc < 500
  · exact hmem 400 500 check_ok_4 (by omega) h4
  by_cases h5 : pc < 600
  · exact hmem 500 600 check_ok_5 (by omega) h5
  by_cases h6 : pc < 700
  · exact hmem 600 700 check_ok_6 (by omega) h6
  by_cases h7 : pc < 800
  · exact hmem 700 800 check_ok_7 (by omega) h7
  by_cases h8 : pc < 900
  · exact hmem 800 900 check_ok_8 (by omega) h8
  by_cases h9 : pc < 1000
  · exact hmem 900 1000 check_ok_9 (by omega) h9
  by_cases h10 : pc < 1100
  · exact hmem 1000 1100 check_ok_10 (by omega) h10
  by_cases h11 : pc < 1200
  · exact hmem 1100 1200 check_ok_11 (by omega) h11
  by_cases h12 : pc < 1300
  · exact hmem 1200 1300 check_ok_12 (by omega) h12
  by_cases h13 : pc < 1401
  · exact hmem 1300 1401 check_ok_13 (by omega) h13
  by_cases h14 : pc < 1463
  · exact hmem 1401 1463 check_ok_14 (by omega) h14
  exact hmem 1463 1566 check_ok_15 (by omega) hlt

theorem fetch_check {s : MachineState} {pc : Nat}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * pc)) (hlt : pc < 1566) :
    fetch checkImg s = some (.base (checkExpected pc)) := by
  have heq := check_code_eq pc hlt
  unfold instrOfPacked at heq
  cases hd : decodeInstruction (packedWord Artifact.checkCode pc) with
  | none => simp [hd] at heq
  | some ins =>
    cases ins with
    | base b =>
      simp only [hd, Option.some.injEq] at heq
      subst b
      exact fetch_packed Artifact.checkCode rfl hpc hlt (by decide) hd
    | word _ _ _ _ => simp [hd] at heq
    | sraiw _ _ _ => simp [hd] at heq

theorem checkExpected_path_ge1 {p : Nat} (hlo : 143 ≤ p) (hhi : p < 713) :
    checkExpected p = checkPathExpected (1 + (p - 143) / 38) ((p - 143) % 38) := by
  unfold checkExpected
  split_ifs <;> first | rfl | omega

/-- Level-16 tail block (`pc = 714..750`) after the first-record dispatch. -/
theorem checkExpected_path16 {p : Nat} (hlo : 714 ≤ p) (hhi : p < 751) :
    checkExpected p = checkPathExpected 16 (p - 713) := by
  unfold checkExpected
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hhi,
    if_neg (by omega)]
  congr 1 <;> omega

end Wave1B
