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

theorem check_groupChunk0 : Seg 4095 0 73767 197 groups64.env groupMid1 638 (bottomOps.map (subAct 64 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk1 : Seg 4095 0 73964 197 groupMid1 groupMid2 638 (bottomOps.map (subAct 64 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk2 : Seg 4095 0 74161 197 groupMid2 groupMid3 638 (bottomOps.map (subAct 64 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk3 : Seg 4095 0 74358 197 groupMid3 groupMid4 638 (bottomOps.map (subAct 64 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk4 : Seg 4095 0 74555 197 groupMid4 groupMid5 638 (bottomOps.map (subAct 64 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk5 : Seg 4095 0 74752 197 groupMid5 groupMid6 638 (bottomOps.map (subAct 64 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk6 : Seg 4095 0 74949 197 groupMid6 groupMid7 638 (bottomOps.map (subAct 64 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk7 : Seg 4095 0 75146 197 groupMid7 groupMid8 638 (bottomOps.map (subAct 64 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk8 : Seg 4095 0 75343 197 groupMid8 groupMid9 638 (bottomOps.map (subAct 64 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk9 : Seg 4095 0 75540 197 groupMid9 groupMid10 638 (bottomOps.map (subAct 64 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk10 : Seg 4095 0 75737 197 groupMid10 groupMid11 638 (bottomOps.map (subAct 64 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk11 : Seg 4095 0 75934 197 groupMid11 groupMid12 638 (bottomOps.map (subAct 64 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk12 : Seg 4095 0 76131 197 groupMid12 groupMid13 638 (bottomOps.map (subAct 64 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk13 : Seg 4095 0 76328 197 groupMid13 groupMid14 638 (bottomOps.map (subAct 64 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk14 : Seg 4095 0 76525 197 groupMid14 groupMid15 638 (bottomOps.map (subAct 64 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk15 : Seg 4095 0 76722 197 groupMid15 groupMid16 638 (bottomOps.map (subAct 64 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk16 : Seg 4095 0 76919 197 groupMid16 groupMid17 638 (bottomOps.map (subAct 64 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk17 : Seg 4095 0 77116 197 groupMid17 groupMid18 638 (bottomOps.map (subAct 64 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk18 : Seg 4095 0 77313 197 groupMid18 groupMid19 638 (bottomOps.map (subAct 64 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk19 : Seg 4095 0 77510 197 groupMid19 groupMid20 638 (bottomOps.map (subAct 64 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk20 : Seg 4095 0 77707 197 groupMid20 groupMid21 638 (bottomOps.map (subAct 64 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk21 : Seg 4095 0 77904 197 groupMid21 groupMid22 638 (bottomOps.map (subAct 64 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk22 : Seg 4095 0 78101 197 groupMid22 groupMid23 638 (bottomOps.map (subAct 64 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk23 : Seg 4095 0 78298 197 groupMid23 groupMid24 638 (bottomOps.map (subAct 64 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk24 : Seg 4095 0 78495 197 groupMid24 groupMid25 638 (bottomOps.map (subAct 64 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk25 : Seg 4095 0 78692 197 groupMid25 groupMid26 638 (bottomOps.map (subAct 64 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk26 : Seg 4095 0 78889 197 groupMid26 groupMid27 638 (bottomOps.map (subAct 64 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk27 : Seg 4095 0 79086 197 groupMid27 groupMid28 638 (bottomOps.map (subAct 64 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk28 : Seg 4095 0 79283 197 groupMid28 groupMid29 638 (bottomOps.map (subAct 64 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk29 : Seg 4095 0 79480 197 groupMid29 groupMid30 638 (bottomOps.map (subAct 64 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk30 : Seg 4095 0 79677 197 groupMid30 groupMid31 638 (bottomOps.map (subAct 64 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk31 : Seg 4095 0 79874 197 groupMid31 groupMid32 638 (bottomOps.map (subAct 64 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk32 : Seg 4095 0 80071 197 groupMid32 groupMid33 638 (bottomOps.map (subAct 64 32)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk33 : Seg 4095 0 80268 197 groupMid33 groupMid34 638 (bottomOps.map (subAct 64 33)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk34 : Seg 4095 0 80465 197 groupMid34 groupMid35 638 (bottomOps.map (subAct 64 34)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk35 : Seg 4095 0 80662 197 groupMid35 groupMid36 638 (bottomOps.map (subAct 64 35)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk36 : Seg 4095 0 80859 197 groupMid36 groupMid37 638 (bottomOps.map (subAct 64 36)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk37 : Seg 4095 0 81056 197 groupMid37 groupMid38 638 (bottomOps.map (subAct 64 37)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk38 : Seg 4095 0 81253 197 groupMid38 groupMid39 638 (bottomOps.map (subAct 64 38)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk39 : Seg 4095 0 81450 197 groupMid39 groupMid40 638 (bottomOps.map (subAct 64 39)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk40 : Seg 4095 0 81647 197 groupMid40 groupMid41 638 (bottomOps.map (subAct 64 40)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk41 : Seg 4095 0 81844 197 groupMid41 groupMid42 638 (bottomOps.map (subAct 64 41)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk42 : Seg 4095 0 82041 197 groupMid42 groupMid43 638 (bottomOps.map (subAct 64 42)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk43 : Seg 4095 0 82238 197 groupMid43 groupMid44 638 (bottomOps.map (subAct 64 43)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk44 : Seg 4095 0 82435 197 groupMid44 groupMid45 638 (bottomOps.map (subAct 64 44)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk45 : Seg 4095 0 82632 197 groupMid45 groupMid46 638 (bottomOps.map (subAct 64 45)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk46 : Seg 4095 0 82829 197 groupMid46 groupMid47 638 (bottomOps.map (subAct 64 46)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk47 : Seg 4095 0 83026 197 groupMid47 groupMid48 638 (bottomOps.map (subAct 64 47)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk48 : Seg 4095 0 83223 197 groupMid48 groupMid49 638 (bottomOps.map (subAct 64 48)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk49 : Seg 4095 0 83420 197 groupMid49 groupMid50 638 (bottomOps.map (subAct 64 49)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk50 : Seg 4095 0 83617 197 groupMid50 groupMid51 638 (bottomOps.map (subAct 64 50)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk51 : Seg 4095 0 83814 197 groupMid51 groupMid52 638 (bottomOps.map (subAct 64 51)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk52 : Seg 4095 0 84011 197 groupMid52 groupMid53 638 (bottomOps.map (subAct 64 52)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk53 : Seg 4095 0 84208 197 groupMid53 groupMid54 638 (bottomOps.map (subAct 64 53)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk54 : Seg 4095 0 84405 197 groupMid54 groupMid55 638 (bottomOps.map (subAct 64 54)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk55 : Seg 4095 0 84602 197 groupMid55 groupMid56 638 (bottomOps.map (subAct 64 55)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk56 : Seg 4095 0 84799 197 groupMid56 groupMid57 638 (bottomOps.map (subAct 64 56)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk57 : Seg 4095 0 84996 197 groupMid57 groupMid58 638 (bottomOps.map (subAct 64 57)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk58 : Seg 4095 0 85193 197 groupMid58 groupMid59 638 (bottomOps.map (subAct 64 58)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk59 : Seg 4095 0 85390 197 groupMid59 groupMid60 638 (bottomOps.map (subAct 64 59)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk60 : Seg 4095 0 85587 197 groupMid60 groupMid61 638 (bottomOps.map (subAct 64 60)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk61 : Seg 4095 0 85784 197 groupMid61 groupMid62 638 (bottomOps.map (subAct 64 61)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk62 : Seg 4095 0 85981 197 groupMid62 groupMid63 638 (bottomOps.map (subAct 64 62)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunk63 : Seg 4095 0 86178 198 groupMid63 groupPathStep 639 (bottomOps.map (subAct 64 63)) :=
  Seg.of (by decide +kernel)

theorem check_groupSeg : Seg 4095 0 73767 12609 groups64.env groupPathStep 40833 (batchOps 64 bottomOps 64) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunk0).join check_groupChunk1).join check_groupChunk2).join check_groupChunk3).join check_groupChunk4).join check_groupChunk5).join check_groupChunk6).join check_groupChunk7).join check_groupChunk8).join check_groupChunk9).join check_groupChunk10).join check_groupChunk11).join check_groupChunk12).join check_groupChunk13).join check_groupChunk14).join check_groupChunk15).join check_groupChunk16).join check_groupChunk17).join check_groupChunk18).join check_groupChunk19).join check_groupChunk20).join check_groupChunk21).join check_groupChunk22).join check_groupChunk23).join check_groupChunk24).join check_groupChunk25).join check_groupChunk26).join check_groupChunk27).join check_groupChunk28).join check_groupChunk29).join check_groupChunk30).join check_groupChunk31).join check_groupChunk32).join check_groupChunk33).join check_groupChunk34).join check_groupChunk35).join check_groupChunk36).join check_groupChunk37).join check_groupChunk38).join check_groupChunk39).join check_groupChunk40).join check_groupChunk41).join check_groupChunk42).join check_groupChunk43).join check_groupChunk44).join check_groupChunk45).join check_groupChunk46).join check_groupChunk47).join check_groupChunk48).join check_groupChunk49).join check_groupChunk50).join check_groupChunk51).join check_groupChunk52).join check_groupChunk53).join check_groupChunk54).join check_groupChunk55).join check_groupChunk56).join check_groupChunk57).join check_groupChunk58).join check_groupChunk59).join check_groupChunk60).join check_groupChunk61).join check_groupChunk62).join check_groupChunk63

theorem check_groupPath : Repeats 4095 0 groups64 latch 40833 (batchOps 64 bottomOps 64) :=
  unrolledS (c := 40833) 0 12609 groupPathStep rfl (by decide) groupPeriod check_groupSeg
    (by decide +kernel) (by decide +kernel)

theorem check_latchPath : Connects 4095 latch tileTest 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr

theorem check_compEntryB : Connects 4095 (tile.sh 86346) (compress.sh 86346) 2 [] := by
  intro b t ht P Q tr
  exact enterWaySh (ops := []) ht 2 compEntryInitial rfl (by decide) (tileSameAt _ _ (by decide) (by decide)) (by decide +kernel) (by decide +kernel) tr

theorem check_compPathB : Repeats 4095 4094 (compress.sh 86346) (compEnd.sh 86346) 20 firstOps :=
  unrolledSh (c := 20) 4094 6 compPathStep rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    compressPeriod (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_compTailB : Connects 4095 (compEnd.sh 86346) (drawPrep.sh 86346) 18 (firstOps.map (subAct 0 4095)) := by
  intro b t ht P Q tr
  exact straightSh (ops := firstOps.map (subAct 0 4095)) ht 4 rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel) tr

theorem check_drawEntryB : Connects 4095 (drawPrep.sh 86346) (draws.sh 86346) 3 [] := by
  intro b t ht P Q tr
  exact enterWaySh (ops := []) ht 3 drawEntryInitial rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel) (by decide +kernel) tr

theorem check_drawPathB : Repeats 4095 4094 (draws.sh 86346) (drawEnd.sh 86346) 4 coinOps :=
  unrolledSh (c := 4) 4094 2 drawPathStep rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    drawPeriod (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_drawTailB : Connects 4095 (drawEnd.sh 86346) (permPrep.sh 86346) 3 (coinOps.map (subAct 0 4095)) := by
  intro b t ht P Q tr
  exact straightSh (ops := coinOps.map (subAct 0 4095)) ht 1 rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel) tr

theorem check_permEntryB : Connects 4095 (permPrep.sh 86346) (perms.sh 86346) 5 [] := by
  intro b t ht P Q tr
  exact enterWaySh (ops := []) ht 5 permEntryInitial rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel) (by decide +kernel) tr

theorem check_permPathB : Repeats 4095 2046 (perms.sh 86346) (permEnd.sh 86346) 78 pairOps :=
  unrolledSh (c := 78) 2046 20 permPathStep rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    permPeriod (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_permTailB : Connects 4095 (permEnd.sh 86346) (groupPrep.sh 86346) 77 (pairOps.map (subAct 0 2047)) := by
  intro b t ht P Q tr
  exact straightSh (ops := pairOps.map (subAct 0 2047)) ht 19 rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel) tr

theorem check_groupEntryB : Connects 4095 (groupPrep.sh 86346) (groups64.sh 86346) 2 [] := by
  intro b t ht P Q tr
  exact enterWaySh (ops := []) ht 2 groupEntryInitial rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel) (by decide +kernel) tr

theorem check_groupPathB : Repeats 4095 0 (groups64.sh 86346) (latch.sh 86346) 40833 (batchOps 64 bottomOps 64) :=
  unrolledSSh (c := 40833) 0 12609 groupPathStep rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    groupPeriod check_groupSeg (by decide +kernel) (by decide +kernel)

theorem check_latchPathB : Connects 4095 (latch.sh 86346) (tileTest.sh 86346) 1 [] := by
  intro b t ht P Q tr
  exact straightSh (ops := []) ht 1 rfl (by decide)
    (tileSameAt _ _ (by decide) (by decide))
    (by decide +kernel) tr

end C20A
