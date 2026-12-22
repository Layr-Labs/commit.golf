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

theorem check_compEntry : Connects 4094 tile compress 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_compPath : Repeats 4094 8190 compress compEnd 20 firstOps :=
  unrolled (c := 20) 8190 6 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_compTail : Connects 4094 compEnd drawPrep 18 (firstOps.map (subAct 0 8191)) := by
  intro b t ht P Q tr
  exact straight (ops := firstOps.map (subAct 0 8191)) ht 4 rfl (by decide) (by decide +kernel) tr

theorem check_drawEntry : Connects 4094 drawPrep draws 3 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_drawPath : Repeats 4094 8190 draws drawEnd 4 coinOps :=
  unrolled (c := 4) 8190 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_drawTail : Connects 4094 drawEnd permPrep 3 (coinOps.map (subAct 0 8191)) := by
  intro b t ht P Q tr
  exact straight (ops := coinOps.map (subAct 0 8191)) ht 1 rfl (by decide) (by decide +kernel) tr

theorem check_permEntry : Connects 4094 permPrep perms 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_permPath : Repeats 4094 2047 perms permMid 78 pairOps :=
  unrolled (c := 78) 2047 20 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_bump : Connects 4094 permMid permBump 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr

theorem check_permPathB : Repeats 4095 2046 permsB permEndB 78 pairOps :=
  unrolled (c := 78) 2046 20 permPathStepB rfl (by decide) permPeriodB
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_permTailB : Connects 4095 permEndB groupPrepB 77 (pairOps.map (subAct 0 2047)) := by
  intro b t ht P Q tr
  exact straight (ops := pairOps.map (subAct 0 2047)) ht 19 rfl (by decide) (by decide +kernel) tr

theorem check_groupEntryA : Connects 4094 groupPrepA groupsA 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 groupEntryInitialA rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_groupChunkA0 : Seg 4094 0 147496 197 groupsA.env groupMidA1 638 (bottomOps.map (subAct 64 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA1 : Seg 4094 0 147693 197 groupMidA1 groupMidA2 638 (bottomOps.map (subAct 64 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA2 : Seg 4094 0 147890 197 groupMidA2 groupMidA3 638 (bottomOps.map (subAct 64 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA3 : Seg 4094 0 148087 197 groupMidA3 groupMidA4 638 (bottomOps.map (subAct 64 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA4 : Seg 4094 0 148284 197 groupMidA4 groupMidA5 638 (bottomOps.map (subAct 64 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA5 : Seg 4094 0 148481 197 groupMidA5 groupMidA6 638 (bottomOps.map (subAct 64 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA6 : Seg 4094 0 148678 197 groupMidA6 groupMidA7 638 (bottomOps.map (subAct 64 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA7 : Seg 4094 0 148875 197 groupMidA7 groupMidA8 638 (bottomOps.map (subAct 64 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA8 : Seg 4094 0 149072 197 groupMidA8 groupMidA9 638 (bottomOps.map (subAct 64 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA9 : Seg 4094 0 149269 197 groupMidA9 groupMidA10 638 (bottomOps.map (subAct 64 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA10 : Seg 4094 0 149466 197 groupMidA10 groupMidA11 638 (bottomOps.map (subAct 64 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA11 : Seg 4094 0 149663 197 groupMidA11 groupMidA12 638 (bottomOps.map (subAct 64 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA12 : Seg 4094 0 149860 197 groupMidA12 groupMidA13 638 (bottomOps.map (subAct 64 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA13 : Seg 4094 0 150057 197 groupMidA13 groupMidA14 638 (bottomOps.map (subAct 64 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA14 : Seg 4094 0 150254 197 groupMidA14 groupMidA15 638 (bottomOps.map (subAct 64 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA15 : Seg 4094 0 150451 197 groupMidA15 groupMidA16 638 (bottomOps.map (subAct 64 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA16 : Seg 4094 0 150648 197 groupMidA16 groupMidA17 638 (bottomOps.map (subAct 64 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA17 : Seg 4094 0 150845 197 groupMidA17 groupMidA18 638 (bottomOps.map (subAct 64 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA18 : Seg 4094 0 151042 197 groupMidA18 groupMidA19 638 (bottomOps.map (subAct 64 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA19 : Seg 4094 0 151239 197 groupMidA19 groupMidA20 638 (bottomOps.map (subAct 64 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA20 : Seg 4094 0 151436 197 groupMidA20 groupMidA21 638 (bottomOps.map (subAct 64 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA21 : Seg 4094 0 151633 197 groupMidA21 groupMidA22 638 (bottomOps.map (subAct 64 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA22 : Seg 4094 0 151830 197 groupMidA22 groupMidA23 638 (bottomOps.map (subAct 64 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA23 : Seg 4094 0 152027 197 groupMidA23 groupMidA24 638 (bottomOps.map (subAct 64 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA24 : Seg 4094 0 152224 197 groupMidA24 groupMidA25 638 (bottomOps.map (subAct 64 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA25 : Seg 4094 0 152421 197 groupMidA25 groupMidA26 638 (bottomOps.map (subAct 64 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA26 : Seg 4094 0 152618 197 groupMidA26 groupMidA27 638 (bottomOps.map (subAct 64 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA27 : Seg 4094 0 152815 197 groupMidA27 groupMidA28 638 (bottomOps.map (subAct 64 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA28 : Seg 4094 0 153012 197 groupMidA28 groupMidA29 638 (bottomOps.map (subAct 64 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA29 : Seg 4094 0 153209 197 groupMidA29 groupMidA30 638 (bottomOps.map (subAct 64 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA30 : Seg 4094 0 153406 197 groupMidA30 groupMidA31 638 (bottomOps.map (subAct 64 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA31 : Seg 4094 0 153603 197 groupMidA31 groupMidA32 638 (bottomOps.map (subAct 64 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA32 : Seg 4094 0 153800 197 groupMidA32 groupMidA33 638 (bottomOps.map (subAct 64 32)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA33 : Seg 4094 0 153997 197 groupMidA33 groupMidA34 638 (bottomOps.map (subAct 64 33)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA34 : Seg 4094 0 154194 197 groupMidA34 groupMidA35 638 (bottomOps.map (subAct 64 34)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA35 : Seg 4094 0 154391 197 groupMidA35 groupMidA36 638 (bottomOps.map (subAct 64 35)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA36 : Seg 4094 0 154588 197 groupMidA36 groupMidA37 638 (bottomOps.map (subAct 64 36)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA37 : Seg 4094 0 154785 197 groupMidA37 groupMidA38 638 (bottomOps.map (subAct 64 37)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA38 : Seg 4094 0 154982 197 groupMidA38 groupMidA39 638 (bottomOps.map (subAct 64 38)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA39 : Seg 4094 0 155179 197 groupMidA39 groupMidA40 638 (bottomOps.map (subAct 64 39)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA40 : Seg 4094 0 155376 197 groupMidA40 groupMidA41 638 (bottomOps.map (subAct 64 40)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA41 : Seg 4094 0 155573 197 groupMidA41 groupMidA42 638 (bottomOps.map (subAct 64 41)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA42 : Seg 4094 0 155770 197 groupMidA42 groupMidA43 638 (bottomOps.map (subAct 64 42)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA43 : Seg 4094 0 155967 197 groupMidA43 groupMidA44 638 (bottomOps.map (subAct 64 43)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA44 : Seg 4094 0 156164 197 groupMidA44 groupMidA45 638 (bottomOps.map (subAct 64 44)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA45 : Seg 4094 0 156361 197 groupMidA45 groupMidA46 638 (bottomOps.map (subAct 64 45)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA46 : Seg 4094 0 156558 197 groupMidA46 groupMidA47 638 (bottomOps.map (subAct 64 46)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA47 : Seg 4094 0 156755 197 groupMidA47 groupMidA48 638 (bottomOps.map (subAct 64 47)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA48 : Seg 4094 0 156952 197 groupMidA48 groupMidA49 638 (bottomOps.map (subAct 64 48)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA49 : Seg 4094 0 157149 197 groupMidA49 groupMidA50 638 (bottomOps.map (subAct 64 49)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA50 : Seg 4094 0 157346 197 groupMidA50 groupMidA51 638 (bottomOps.map (subAct 64 50)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA51 : Seg 4094 0 157543 197 groupMidA51 groupMidA52 638 (bottomOps.map (subAct 64 51)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA52 : Seg 4094 0 157740 197 groupMidA52 groupMidA53 638 (bottomOps.map (subAct 64 52)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA53 : Seg 4094 0 157937 197 groupMidA53 groupMidA54 638 (bottomOps.map (subAct 64 53)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA54 : Seg 4094 0 158134 197 groupMidA54 groupMidA55 638 (bottomOps.map (subAct 64 54)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA55 : Seg 4094 0 158331 197 groupMidA55 groupMidA56 638 (bottomOps.map (subAct 64 55)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA56 : Seg 4094 0 158528 197 groupMidA56 groupMidA57 638 (bottomOps.map (subAct 64 56)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA57 : Seg 4094 0 158725 197 groupMidA57 groupMidA58 638 (bottomOps.map (subAct 64 57)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA58 : Seg 4094 0 158922 197 groupMidA58 groupMidA59 638 (bottomOps.map (subAct 64 58)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA59 : Seg 4094 0 159119 197 groupMidA59 groupMidA60 638 (bottomOps.map (subAct 64 59)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA60 : Seg 4094 0 159316 197 groupMidA60 groupMidA61 638 (bottomOps.map (subAct 64 60)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA61 : Seg 4094 0 159513 197 groupMidA61 groupMidA62 638 (bottomOps.map (subAct 64 61)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA62 : Seg 4094 0 159710 197 groupMidA62 groupMidA63 638 (bottomOps.map (subAct 64 62)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA63 : Seg 4094 0 159907 198 groupMidA63 groupPathStepA 639 (bottomOps.map (subAct 64 63)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegA : Seg 4094 0 147496 12609 groupsA.env groupPathStepA 40833 (batchOps 64 bottomOps 64) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkA0).join check_groupChunkA1).join check_groupChunkA2).join check_groupChunkA3).join check_groupChunkA4).join check_groupChunkA5).join check_groupChunkA6).join check_groupChunkA7).join check_groupChunkA8).join check_groupChunkA9).join check_groupChunkA10).join check_groupChunkA11).join check_groupChunkA12).join check_groupChunkA13).join check_groupChunkA14).join check_groupChunkA15).join check_groupChunkA16).join check_groupChunkA17).join check_groupChunkA18).join check_groupChunkA19).join check_groupChunkA20).join check_groupChunkA21).join check_groupChunkA22).join check_groupChunkA23).join check_groupChunkA24).join check_groupChunkA25).join check_groupChunkA26).join check_groupChunkA27).join check_groupChunkA28).join check_groupChunkA29).join check_groupChunkA30).join check_groupChunkA31).join check_groupChunkA32).join check_groupChunkA33).join check_groupChunkA34).join check_groupChunkA35).join check_groupChunkA36).join check_groupChunkA37).join check_groupChunkA38).join check_groupChunkA39).join check_groupChunkA40).join check_groupChunkA41).join check_groupChunkA42).join check_groupChunkA43).join check_groupChunkA44).join check_groupChunkA45).join check_groupChunkA46).join check_groupChunkA47).join check_groupChunkA48).join check_groupChunkA49).join check_groupChunkA50).join check_groupChunkA51).join check_groupChunkA52).join check_groupChunkA53).join check_groupChunkA54).join check_groupChunkA55).join check_groupChunkA56).join check_groupChunkA57).join check_groupChunkA58).join check_groupChunkA59).join check_groupChunkA60).join check_groupChunkA61).join check_groupChunkA62).join check_groupChunkA63

theorem check_groupPathA : Repeats 4094 0 groupsA latchA 40833 (batchOps 64 bottomOps 64) :=
  unrolledS (c := 40833) 0 12609 groupPathStepA rfl (by decide) groupPeriodA check_groupSegA
    (by decide +kernel) (by decide +kernel)

theorem check_groupChunkB0 : Seg 4095 0 160105 197 groupsB.env groupMid1 638 (bottomOps.map (subAct 64 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB1 : Seg 4095 0 160302 197 groupMid1 groupMid2 638 (bottomOps.map (subAct 64 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB2 : Seg 4095 0 160499 197 groupMid2 groupMid3 638 (bottomOps.map (subAct 64 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB3 : Seg 4095 0 160696 197 groupMid3 groupMid4 638 (bottomOps.map (subAct 64 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB4 : Seg 4095 0 160893 197 groupMid4 groupMid5 638 (bottomOps.map (subAct 64 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB5 : Seg 4095 0 161090 197 groupMid5 groupMid6 638 (bottomOps.map (subAct 64 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB6 : Seg 4095 0 161287 197 groupMid6 groupMid7 638 (bottomOps.map (subAct 64 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB7 : Seg 4095 0 161484 197 groupMid7 groupMid8 638 (bottomOps.map (subAct 64 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB8 : Seg 4095 0 161681 197 groupMid8 groupMid9 638 (bottomOps.map (subAct 64 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB9 : Seg 4095 0 161878 197 groupMid9 groupMid10 638 (bottomOps.map (subAct 64 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB10 : Seg 4095 0 162075 197 groupMid10 groupMid11 638 (bottomOps.map (subAct 64 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB11 : Seg 4095 0 162272 197 groupMid11 groupMid12 638 (bottomOps.map (subAct 64 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB12 : Seg 4095 0 162469 197 groupMid12 groupMid13 638 (bottomOps.map (subAct 64 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB13 : Seg 4095 0 162666 197 groupMid13 groupMid14 638 (bottomOps.map (subAct 64 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB14 : Seg 4095 0 162863 197 groupMid14 groupMid15 638 (bottomOps.map (subAct 64 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB15 : Seg 4095 0 163060 197 groupMid15 groupMid16 638 (bottomOps.map (subAct 64 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB16 : Seg 4095 0 163257 197 groupMid16 groupMid17 638 (bottomOps.map (subAct 64 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB17 : Seg 4095 0 163454 197 groupMid17 groupMid18 638 (bottomOps.map (subAct 64 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB18 : Seg 4095 0 163651 197 groupMid18 groupMid19 638 (bottomOps.map (subAct 64 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB19 : Seg 4095 0 163848 197 groupMid19 groupMid20 638 (bottomOps.map (subAct 64 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB20 : Seg 4095 0 164045 197 groupMid20 groupMid21 638 (bottomOps.map (subAct 64 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB21 : Seg 4095 0 164242 197 groupMid21 groupMid22 638 (bottomOps.map (subAct 64 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB22 : Seg 4095 0 164439 197 groupMid22 groupMid23 638 (bottomOps.map (subAct 64 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB23 : Seg 4095 0 164636 197 groupMid23 groupMid24 638 (bottomOps.map (subAct 64 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB24 : Seg 4095 0 164833 197 groupMid24 groupMid25 638 (bottomOps.map (subAct 64 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB25 : Seg 4095 0 165030 197 groupMid25 groupMid26 638 (bottomOps.map (subAct 64 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB26 : Seg 4095 0 165227 197 groupMid26 groupMid27 638 (bottomOps.map (subAct 64 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB27 : Seg 4095 0 165424 197 groupMid27 groupMid28 638 (bottomOps.map (subAct 64 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB28 : Seg 4095 0 165621 197 groupMid28 groupMid29 638 (bottomOps.map (subAct 64 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB29 : Seg 4095 0 165818 197 groupMid29 groupMid30 638 (bottomOps.map (subAct 64 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB30 : Seg 4095 0 166015 197 groupMid30 groupMid31 638 (bottomOps.map (subAct 64 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB31 : Seg 4095 0 166212 197 groupMid31 groupMid32 638 (bottomOps.map (subAct 64 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB32 : Seg 4095 0 166409 197 groupMid32 groupMid33 638 (bottomOps.map (subAct 64 32)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB33 : Seg 4095 0 166606 197 groupMid33 groupMid34 638 (bottomOps.map (subAct 64 33)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB34 : Seg 4095 0 166803 197 groupMid34 groupMid35 638 (bottomOps.map (subAct 64 34)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB35 : Seg 4095 0 167000 197 groupMid35 groupMid36 638 (bottomOps.map (subAct 64 35)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB36 : Seg 4095 0 167197 197 groupMid36 groupMid37 638 (bottomOps.map (subAct 64 36)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB37 : Seg 4095 0 167394 197 groupMid37 groupMid38 638 (bottomOps.map (subAct 64 37)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB38 : Seg 4095 0 167591 197 groupMid38 groupMid39 638 (bottomOps.map (subAct 64 38)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB39 : Seg 4095 0 167788 197 groupMid39 groupMid40 638 (bottomOps.map (subAct 64 39)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB40 : Seg 4095 0 167985 197 groupMid40 groupMid41 638 (bottomOps.map (subAct 64 40)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB41 : Seg 4095 0 168182 197 groupMid41 groupMid42 638 (bottomOps.map (subAct 64 41)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB42 : Seg 4095 0 168379 197 groupMid42 groupMid43 638 (bottomOps.map (subAct 64 42)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB43 : Seg 4095 0 168576 197 groupMid43 groupMid44 638 (bottomOps.map (subAct 64 43)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB44 : Seg 4095 0 168773 197 groupMid44 groupMid45 638 (bottomOps.map (subAct 64 44)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB45 : Seg 4095 0 168970 197 groupMid45 groupMid46 638 (bottomOps.map (subAct 64 45)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB46 : Seg 4095 0 169167 197 groupMid46 groupMid47 638 (bottomOps.map (subAct 64 46)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB47 : Seg 4095 0 169364 197 groupMid47 groupMid48 638 (bottomOps.map (subAct 64 47)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB48 : Seg 4095 0 169561 197 groupMid48 groupMid49 638 (bottomOps.map (subAct 64 48)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB49 : Seg 4095 0 169758 197 groupMid49 groupMid50 638 (bottomOps.map (subAct 64 49)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB50 : Seg 4095 0 169955 197 groupMid50 groupMid51 638 (bottomOps.map (subAct 64 50)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB51 : Seg 4095 0 170152 197 groupMid51 groupMid52 638 (bottomOps.map (subAct 64 51)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB52 : Seg 4095 0 170349 197 groupMid52 groupMid53 638 (bottomOps.map (subAct 64 52)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB53 : Seg 4095 0 170546 197 groupMid53 groupMid54 638 (bottomOps.map (subAct 64 53)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB54 : Seg 4095 0 170743 197 groupMid54 groupMid55 638 (bottomOps.map (subAct 64 54)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB55 : Seg 4095 0 170940 197 groupMid55 groupMid56 638 (bottomOps.map (subAct 64 55)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB56 : Seg 4095 0 171137 197 groupMid56 groupMid57 638 (bottomOps.map (subAct 64 56)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB57 : Seg 4095 0 171334 197 groupMid57 groupMid58 638 (bottomOps.map (subAct 64 57)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB58 : Seg 4095 0 171531 197 groupMid58 groupMid59 638 (bottomOps.map (subAct 64 58)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB59 : Seg 4095 0 171728 197 groupMid59 groupMid60 638 (bottomOps.map (subAct 64 59)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB60 : Seg 4095 0 171925 197 groupMid60 groupMid61 638 (bottomOps.map (subAct 64 60)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB61 : Seg 4095 0 172122 197 groupMid61 groupMid62 638 (bottomOps.map (subAct 64 61)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB62 : Seg 4095 0 172319 197 groupMid62 groupMid63 638 (bottomOps.map (subAct 64 62)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB63 : Seg 4095 0 172516 198 groupMid63 groupPathStep 639 (bottomOps.map (subAct 64 63)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegB : Seg 4095 0 160105 12609 groupsB.env groupPathStep 40833 (batchOps 64 bottomOps 64) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkB0).join check_groupChunkB1).join check_groupChunkB2).join check_groupChunkB3).join check_groupChunkB4).join check_groupChunkB5).join check_groupChunkB6).join check_groupChunkB7).join check_groupChunkB8).join check_groupChunkB9).join check_groupChunkB10).join check_groupChunkB11).join check_groupChunkB12).join check_groupChunkB13).join check_groupChunkB14).join check_groupChunkB15).join check_groupChunkB16).join check_groupChunkB17).join check_groupChunkB18).join check_groupChunkB19).join check_groupChunkB20).join check_groupChunkB21).join check_groupChunkB22).join check_groupChunkB23).join check_groupChunkB24).join check_groupChunkB25).join check_groupChunkB26).join check_groupChunkB27).join check_groupChunkB28).join check_groupChunkB29).join check_groupChunkB30).join check_groupChunkB31).join check_groupChunkB32).join check_groupChunkB33).join check_groupChunkB34).join check_groupChunkB35).join check_groupChunkB36).join check_groupChunkB37).join check_groupChunkB38).join check_groupChunkB39).join check_groupChunkB40).join check_groupChunkB41).join check_groupChunkB42).join check_groupChunkB43).join check_groupChunkB44).join check_groupChunkB45).join check_groupChunkB46).join check_groupChunkB47).join check_groupChunkB48).join check_groupChunkB49).join check_groupChunkB50).join check_groupChunkB51).join check_groupChunkB52).join check_groupChunkB53).join check_groupChunkB54).join check_groupChunkB55).join check_groupChunkB56).join check_groupChunkB57).join check_groupChunkB58).join check_groupChunkB59).join check_groupChunkB60).join check_groupChunkB61).join check_groupChunkB62).join check_groupChunkB63

theorem check_groupPathB : Repeats 4095 0 groupsB latchB 40833 (batchOps 64 bottomOps 64) :=
  unrolledS (c := 40833) 0 12609 groupPathStep rfl (by decide) groupPeriodB check_groupSegB
    (by decide +kernel) (by decide +kernel)

theorem check_latchPath : Connects 4095 latchB blockTest 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr

end C20A
