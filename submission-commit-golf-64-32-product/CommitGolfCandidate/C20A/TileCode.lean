import CommitGolfCandidate.C20A.Blocks
import CommitGolfCandidate.C20A.Seg

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem check_initPath : Connects 0 entry tileZero 31 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 31 rfl (by decide) (by decide +kernel) tr

theorem check_compEntry : Connects 4095 tile compress 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_compPath : Repeats 4095 4094 compress compEnd 20 firstOps :=
  unrolled (c := 20) 4094 6 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_compTail : Connects 4095 compEnd drawPrep 18 (firstOps.map (subAct 0 4095)) := by
  intro b t ht P Q tr
  exact straight (ops := firstOps.map (subAct 0 4095)) ht 4 rfl (by decide) (by decide +kernel) tr

theorem check_drawEntry : Connects 4095 drawPrep draws 3 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_drawPath : Repeats 4095 4094 draws drawEnd 4 coinOps :=
  unrolled (c := 4) 4094 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_drawTail : Connects 4095 drawEnd permPrep 3 (coinOps.map (subAct 0 4095)) := by
  intro b t ht P Q tr
  exact straight (ops := coinOps.map (subAct 0 4095)) ht 1 rfl (by decide) (by decide +kernel) tr

theorem check_permEntry : Connects 4095 permPrep perms 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_permPath : Repeats 4095 2046 perms permEnd 78 pairOps :=
  unrolled (c := 78) 2046 20 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_permTail : Connects 4095 permEnd groupPrep 77 (pairOps.map (subAct 0 2047)) := by
  intro b t ht P Q tr
  exact straight (ops := pairOps.map (subAct 0 2047)) ht 19 rfl (by decide) (by decide +kernel) tr

theorem check_groupEntry : Connects 4095 groupPrep groups64 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 groupEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_groupChunk0 : Seg 4095 1 73767 197 groups64.env groupMid1 638 (bottomOps.map (subAct 32 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk1 : Seg 4095 1 73964 197 groupMid1 groupMid2 638 (bottomOps.map (subAct 32 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk2 : Seg 4095 1 74161 197 groupMid2 groupMid3 638 (bottomOps.map (subAct 32 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk3 : Seg 4095 1 74358 197 groupMid3 groupMid4 638 (bottomOps.map (subAct 32 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk4 : Seg 4095 1 74555 197 groupMid4 groupMid5 638 (bottomOps.map (subAct 32 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk5 : Seg 4095 1 74752 197 groupMid5 groupMid6 638 (bottomOps.map (subAct 32 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk6 : Seg 4095 1 74949 197 groupMid6 groupMid7 638 (bottomOps.map (subAct 32 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk7 : Seg 4095 1 75146 197 groupMid7 groupMid8 638 (bottomOps.map (subAct 32 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk8 : Seg 4095 1 75343 197 groupMid8 groupMid9 638 (bottomOps.map (subAct 32 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk9 : Seg 4095 1 75540 197 groupMid9 groupMid10 638 (bottomOps.map (subAct 32 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk10 : Seg 4095 1 75737 197 groupMid10 groupMid11 638 (bottomOps.map (subAct 32 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk11 : Seg 4095 1 75934 197 groupMid11 groupMid12 638 (bottomOps.map (subAct 32 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk12 : Seg 4095 1 76131 197 groupMid12 groupMid13 638 (bottomOps.map (subAct 32 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk13 : Seg 4095 1 76328 197 groupMid13 groupMid14 638 (bottomOps.map (subAct 32 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk14 : Seg 4095 1 76525 197 groupMid14 groupMid15 638 (bottomOps.map (subAct 32 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk15 : Seg 4095 1 76722 197 groupMid15 groupMid16 638 (bottomOps.map (subAct 32 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk16 : Seg 4095 1 76919 197 groupMid16 groupMid17 638 (bottomOps.map (subAct 32 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk17 : Seg 4095 1 77116 197 groupMid17 groupMid18 638 (bottomOps.map (subAct 32 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk18 : Seg 4095 1 77313 197 groupMid18 groupMid19 638 (bottomOps.map (subAct 32 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk19 : Seg 4095 1 77510 197 groupMid19 groupMid20 638 (bottomOps.map (subAct 32 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk20 : Seg 4095 1 77707 197 groupMid20 groupMid21 638 (bottomOps.map (subAct 32 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk21 : Seg 4095 1 77904 197 groupMid21 groupMid22 638 (bottomOps.map (subAct 32 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk22 : Seg 4095 1 78101 197 groupMid22 groupMid23 638 (bottomOps.map (subAct 32 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk23 : Seg 4095 1 78298 197 groupMid23 groupMid24 638 (bottomOps.map (subAct 32 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk24 : Seg 4095 1 78495 197 groupMid24 groupMid25 638 (bottomOps.map (subAct 32 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk25 : Seg 4095 1 78692 197 groupMid25 groupMid26 638 (bottomOps.map (subAct 32 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk26 : Seg 4095 1 78889 197 groupMid26 groupMid27 638 (bottomOps.map (subAct 32 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk27 : Seg 4095 1 79086 197 groupMid27 groupMid28 638 (bottomOps.map (subAct 32 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk28 : Seg 4095 1 79283 197 groupMid28 groupMid29 638 (bottomOps.map (subAct 32 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk29 : Seg 4095 1 79480 197 groupMid29 groupMid30 638 (bottomOps.map (subAct 32 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk30 : Seg 4095 1 79677 197 groupMid30 groupMid31 638 (bottomOps.map (subAct 32 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk31 : Seg 4095 1 79874 198 groupMid31 groupPathStep 639 (bottomOps.map (subAct 32 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupSeg : Seg 4095 1 73767 6305 groups64.env groupPathStep 20417 (batchOps 32 bottomOps 32) :=
  (((((((((((((((((((((((((((((((check_groupChunk0).join check_groupChunk1).join check_groupChunk2).join check_groupChunk3).join check_groupChunk4).join check_groupChunk5).join check_groupChunk6).join check_groupChunk7).join check_groupChunk8).join check_groupChunk9).join check_groupChunk10).join check_groupChunk11).join check_groupChunk12).join check_groupChunk13).join check_groupChunk14).join check_groupChunk15).join check_groupChunk16).join check_groupChunk17).join check_groupChunk18).join check_groupChunk19).join check_groupChunk20).join check_groupChunk21).join check_groupChunk22).join check_groupChunk23).join check_groupChunk24).join check_groupChunk25).join check_groupChunk26).join check_groupChunk27).join check_groupChunk28).join check_groupChunk29).join check_groupChunk30).join check_groupChunk31

theorem check_groupPath : Repeats 4095 1 groups64 latch 20417 (batchOps 32 bottomOps 32) :=
  unrolledS (c := 20417) 1 6305 groupPathStep rfl (by decide) groupPeriod check_groupSeg
    (by decide +kernel) (by decide +kernel)

theorem check_latchPath : Connects 4095 latch tileTest 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr
end C20A
