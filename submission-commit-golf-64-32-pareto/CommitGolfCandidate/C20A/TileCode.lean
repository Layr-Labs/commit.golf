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

theorem check_permPath : Repeats 4094 2047 perms permMid 76 pairOps :=
  unrolled (c := 76) 2047 18 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_bump : Connects 4094 permMid permBump 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr

theorem check_permPathB : Repeats 4095 2046 permsB permEndB 76 pairOps :=
  unrolled (c := 76) 2046 18 permPathStepB rfl (by decide) permPeriodB
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_permTailB : Connects 4095 permEndB groupPrepB 75 (pairOps.map (subAct 0 2047)) := by
  intro b t ht P Q tr
  exact straight (ops := pairOps.map (subAct 0 2047)) ht 17 rfl (by decide) (by decide +kernel) tr

theorem check_groupEntryA : Connects 4094 groupPrepA groupsA 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 groupEntryInitialA rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_groupChunkA0 : Seg 4094 0 139304 195 groupsA.env groupMidA1 636 (bottomOps.map (subAct 64 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA1 : Seg 4094 0 139499 195 groupMidA1 groupMidA2 636 (bottomOps.map (subAct 64 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA2 : Seg 4094 0 139694 195 groupMidA2 groupMidA3 636 (bottomOps.map (subAct 64 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA3 : Seg 4094 0 139889 195 groupMidA3 groupMidA4 636 (bottomOps.map (subAct 64 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA4 : Seg 4094 0 140084 195 groupMidA4 groupMidA5 636 (bottomOps.map (subAct 64 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA5 : Seg 4094 0 140279 195 groupMidA5 groupMidA6 636 (bottomOps.map (subAct 64 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA6 : Seg 4094 0 140474 195 groupMidA6 groupMidA7 636 (bottomOps.map (subAct 64 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA7 : Seg 4094 0 140669 195 groupMidA7 groupMidA8 636 (bottomOps.map (subAct 64 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA8 : Seg 4094 0 140864 195 groupMidA8 groupMidA9 636 (bottomOps.map (subAct 64 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA9 : Seg 4094 0 141059 195 groupMidA9 groupMidA10 636 (bottomOps.map (subAct 64 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA10 : Seg 4094 0 141254 195 groupMidA10 groupMidA11 636 (bottomOps.map (subAct 64 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA11 : Seg 4094 0 141449 195 groupMidA11 groupMidA12 636 (bottomOps.map (subAct 64 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA12 : Seg 4094 0 141644 195 groupMidA12 groupMidA13 636 (bottomOps.map (subAct 64 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA13 : Seg 4094 0 141839 195 groupMidA13 groupMidA14 636 (bottomOps.map (subAct 64 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA14 : Seg 4094 0 142034 195 groupMidA14 groupMidA15 636 (bottomOps.map (subAct 64 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA15 : Seg 4094 0 142229 195 groupMidA15 groupMidA16 636 (bottomOps.map (subAct 64 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA16 : Seg 4094 0 142424 195 groupMidA16 groupMidA17 636 (bottomOps.map (subAct 64 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA17 : Seg 4094 0 142619 195 groupMidA17 groupMidA18 636 (bottomOps.map (subAct 64 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA18 : Seg 4094 0 142814 195 groupMidA18 groupMidA19 636 (bottomOps.map (subAct 64 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA19 : Seg 4094 0 143009 195 groupMidA19 groupMidA20 636 (bottomOps.map (subAct 64 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA20 : Seg 4094 0 143204 195 groupMidA20 groupMidA21 636 (bottomOps.map (subAct 64 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA21 : Seg 4094 0 143399 195 groupMidA21 groupMidA22 636 (bottomOps.map (subAct 64 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA22 : Seg 4094 0 143594 195 groupMidA22 groupMidA23 636 (bottomOps.map (subAct 64 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA23 : Seg 4094 0 143789 195 groupMidA23 groupMidA24 636 (bottomOps.map (subAct 64 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA24 : Seg 4094 0 143984 195 groupMidA24 groupMidA25 636 (bottomOps.map (subAct 64 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA25 : Seg 4094 0 144179 195 groupMidA25 groupMidA26 636 (bottomOps.map (subAct 64 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA26 : Seg 4094 0 144374 195 groupMidA26 groupMidA27 636 (bottomOps.map (subAct 64 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA27 : Seg 4094 0 144569 195 groupMidA27 groupMidA28 636 (bottomOps.map (subAct 64 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA28 : Seg 4094 0 144764 195 groupMidA28 groupMidA29 636 (bottomOps.map (subAct 64 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA29 : Seg 4094 0 144959 195 groupMidA29 groupMidA30 636 (bottomOps.map (subAct 64 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA30 : Seg 4094 0 145154 195 groupMidA30 groupMidA31 636 (bottomOps.map (subAct 64 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA31 : Seg 4094 0 145349 195 groupMidA31 groupMidA32 636 (bottomOps.map (subAct 64 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA32 : Seg 4094 0 145544 195 groupMidA32 groupMidA33 636 (bottomOps.map (subAct 64 32)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA33 : Seg 4094 0 145739 195 groupMidA33 groupMidA34 636 (bottomOps.map (subAct 64 33)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA34 : Seg 4094 0 145934 195 groupMidA34 groupMidA35 636 (bottomOps.map (subAct 64 34)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA35 : Seg 4094 0 146129 195 groupMidA35 groupMidA36 636 (bottomOps.map (subAct 64 35)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA36 : Seg 4094 0 146324 195 groupMidA36 groupMidA37 636 (bottomOps.map (subAct 64 36)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA37 : Seg 4094 0 146519 195 groupMidA37 groupMidA38 636 (bottomOps.map (subAct 64 37)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA38 : Seg 4094 0 146714 195 groupMidA38 groupMidA39 636 (bottomOps.map (subAct 64 38)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA39 : Seg 4094 0 146909 195 groupMidA39 groupMidA40 636 (bottomOps.map (subAct 64 39)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA40 : Seg 4094 0 147104 195 groupMidA40 groupMidA41 636 (bottomOps.map (subAct 64 40)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA41 : Seg 4094 0 147299 195 groupMidA41 groupMidA42 636 (bottomOps.map (subAct 64 41)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA42 : Seg 4094 0 147494 195 groupMidA42 groupMidA43 636 (bottomOps.map (subAct 64 42)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA43 : Seg 4094 0 147689 195 groupMidA43 groupMidA44 636 (bottomOps.map (subAct 64 43)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA44 : Seg 4094 0 147884 195 groupMidA44 groupMidA45 636 (bottomOps.map (subAct 64 44)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA45 : Seg 4094 0 148079 195 groupMidA45 groupMidA46 636 (bottomOps.map (subAct 64 45)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA46 : Seg 4094 0 148274 195 groupMidA46 groupMidA47 636 (bottomOps.map (subAct 64 46)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA47 : Seg 4094 0 148469 195 groupMidA47 groupMidA48 636 (bottomOps.map (subAct 64 47)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA48 : Seg 4094 0 148664 195 groupMidA48 groupMidA49 636 (bottomOps.map (subAct 64 48)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA49 : Seg 4094 0 148859 195 groupMidA49 groupMidA50 636 (bottomOps.map (subAct 64 49)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA50 : Seg 4094 0 149054 195 groupMidA50 groupMidA51 636 (bottomOps.map (subAct 64 50)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA51 : Seg 4094 0 149249 195 groupMidA51 groupMidA52 636 (bottomOps.map (subAct 64 51)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA52 : Seg 4094 0 149444 195 groupMidA52 groupMidA53 636 (bottomOps.map (subAct 64 52)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA53 : Seg 4094 0 149639 195 groupMidA53 groupMidA54 636 (bottomOps.map (subAct 64 53)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA54 : Seg 4094 0 149834 195 groupMidA54 groupMidA55 636 (bottomOps.map (subAct 64 54)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA55 : Seg 4094 0 150029 195 groupMidA55 groupMidA56 636 (bottomOps.map (subAct 64 55)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA56 : Seg 4094 0 150224 195 groupMidA56 groupMidA57 636 (bottomOps.map (subAct 64 56)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA57 : Seg 4094 0 150419 195 groupMidA57 groupMidA58 636 (bottomOps.map (subAct 64 57)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA58 : Seg 4094 0 150614 195 groupMidA58 groupMidA59 636 (bottomOps.map (subAct 64 58)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA59 : Seg 4094 0 150809 195 groupMidA59 groupMidA60 636 (bottomOps.map (subAct 64 59)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA60 : Seg 4094 0 151004 195 groupMidA60 groupMidA61 636 (bottomOps.map (subAct 64 60)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA61 : Seg 4094 0 151199 195 groupMidA61 groupMidA62 636 (bottomOps.map (subAct 64 61)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA62 : Seg 4094 0 151394 195 groupMidA62 groupMidA63 636 (bottomOps.map (subAct 64 62)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA63 : Seg 4094 0 151589 196 groupMidA63 groupPathStepA 637 (bottomOps.map (subAct 64 63)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegA : Seg 4094 0 139304 12481 groupsA.env groupPathStepA 40705 (batchOps 64 bottomOps 64) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkA0).join check_groupChunkA1).join check_groupChunkA2).join check_groupChunkA3).join check_groupChunkA4).join check_groupChunkA5).join check_groupChunkA6).join check_groupChunkA7).join check_groupChunkA8).join check_groupChunkA9).join check_groupChunkA10).join check_groupChunkA11).join check_groupChunkA12).join check_groupChunkA13).join check_groupChunkA14).join check_groupChunkA15).join check_groupChunkA16).join check_groupChunkA17).join check_groupChunkA18).join check_groupChunkA19).join check_groupChunkA20).join check_groupChunkA21).join check_groupChunkA22).join check_groupChunkA23).join check_groupChunkA24).join check_groupChunkA25).join check_groupChunkA26).join check_groupChunkA27).join check_groupChunkA28).join check_groupChunkA29).join check_groupChunkA30).join check_groupChunkA31).join check_groupChunkA32).join check_groupChunkA33).join check_groupChunkA34).join check_groupChunkA35).join check_groupChunkA36).join check_groupChunkA37).join check_groupChunkA38).join check_groupChunkA39).join check_groupChunkA40).join check_groupChunkA41).join check_groupChunkA42).join check_groupChunkA43).join check_groupChunkA44).join check_groupChunkA45).join check_groupChunkA46).join check_groupChunkA47).join check_groupChunkA48).join check_groupChunkA49).join check_groupChunkA50).join check_groupChunkA51).join check_groupChunkA52).join check_groupChunkA53).join check_groupChunkA54).join check_groupChunkA55).join check_groupChunkA56).join check_groupChunkA57).join check_groupChunkA58).join check_groupChunkA59).join check_groupChunkA60).join check_groupChunkA61).join check_groupChunkA62).join check_groupChunkA63

theorem check_groupPathA : Repeats 4094 0 groupsA latchA 40705 (batchOps 64 bottomOps 64) :=
  unrolledS (c := 40705) 0 12481 groupPathStepA rfl (by decide) groupPeriodA check_groupSegA
    (by decide +kernel) (by decide +kernel)

theorem check_groupChunkB0 : Seg 4095 0 151785 195 groupsB.env groupMid1 636 (bottomOps.map (subAct 64 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB1 : Seg 4095 0 151980 195 groupMid1 groupMid2 636 (bottomOps.map (subAct 64 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB2 : Seg 4095 0 152175 195 groupMid2 groupMid3 636 (bottomOps.map (subAct 64 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB3 : Seg 4095 0 152370 195 groupMid3 groupMid4 636 (bottomOps.map (subAct 64 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB4 : Seg 4095 0 152565 195 groupMid4 groupMid5 636 (bottomOps.map (subAct 64 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB5 : Seg 4095 0 152760 195 groupMid5 groupMid6 636 (bottomOps.map (subAct 64 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB6 : Seg 4095 0 152955 195 groupMid6 groupMid7 636 (bottomOps.map (subAct 64 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB7 : Seg 4095 0 153150 195 groupMid7 groupMid8 636 (bottomOps.map (subAct 64 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB8 : Seg 4095 0 153345 195 groupMid8 groupMid9 636 (bottomOps.map (subAct 64 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB9 : Seg 4095 0 153540 195 groupMid9 groupMid10 636 (bottomOps.map (subAct 64 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB10 : Seg 4095 0 153735 195 groupMid10 groupMid11 636 (bottomOps.map (subAct 64 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB11 : Seg 4095 0 153930 195 groupMid11 groupMid12 636 (bottomOps.map (subAct 64 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB12 : Seg 4095 0 154125 195 groupMid12 groupMid13 636 (bottomOps.map (subAct 64 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB13 : Seg 4095 0 154320 195 groupMid13 groupMid14 636 (bottomOps.map (subAct 64 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB14 : Seg 4095 0 154515 195 groupMid14 groupMid15 636 (bottomOps.map (subAct 64 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB15 : Seg 4095 0 154710 195 groupMid15 groupMid16 636 (bottomOps.map (subAct 64 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB16 : Seg 4095 0 154905 195 groupMid16 groupMid17 636 (bottomOps.map (subAct 64 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB17 : Seg 4095 0 155100 195 groupMid17 groupMid18 636 (bottomOps.map (subAct 64 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB18 : Seg 4095 0 155295 195 groupMid18 groupMid19 636 (bottomOps.map (subAct 64 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB19 : Seg 4095 0 155490 195 groupMid19 groupMid20 636 (bottomOps.map (subAct 64 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB20 : Seg 4095 0 155685 195 groupMid20 groupMid21 636 (bottomOps.map (subAct 64 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB21 : Seg 4095 0 155880 195 groupMid21 groupMid22 636 (bottomOps.map (subAct 64 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB22 : Seg 4095 0 156075 195 groupMid22 groupMid23 636 (bottomOps.map (subAct 64 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB23 : Seg 4095 0 156270 195 groupMid23 groupMid24 636 (bottomOps.map (subAct 64 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB24 : Seg 4095 0 156465 195 groupMid24 groupMid25 636 (bottomOps.map (subAct 64 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB25 : Seg 4095 0 156660 195 groupMid25 groupMid26 636 (bottomOps.map (subAct 64 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB26 : Seg 4095 0 156855 195 groupMid26 groupMid27 636 (bottomOps.map (subAct 64 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB27 : Seg 4095 0 157050 195 groupMid27 groupMid28 636 (bottomOps.map (subAct 64 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB28 : Seg 4095 0 157245 195 groupMid28 groupMid29 636 (bottomOps.map (subAct 64 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB29 : Seg 4095 0 157440 195 groupMid29 groupMid30 636 (bottomOps.map (subAct 64 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB30 : Seg 4095 0 157635 195 groupMid30 groupMid31 636 (bottomOps.map (subAct 64 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB31 : Seg 4095 0 157830 195 groupMid31 groupMid32 636 (bottomOps.map (subAct 64 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB32 : Seg 4095 0 158025 195 groupMid32 groupMid33 636 (bottomOps.map (subAct 64 32)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB33 : Seg 4095 0 158220 195 groupMid33 groupMid34 636 (bottomOps.map (subAct 64 33)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB34 : Seg 4095 0 158415 195 groupMid34 groupMid35 636 (bottomOps.map (subAct 64 34)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB35 : Seg 4095 0 158610 195 groupMid35 groupMid36 636 (bottomOps.map (subAct 64 35)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB36 : Seg 4095 0 158805 195 groupMid36 groupMid37 636 (bottomOps.map (subAct 64 36)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB37 : Seg 4095 0 159000 195 groupMid37 groupMid38 636 (bottomOps.map (subAct 64 37)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB38 : Seg 4095 0 159195 195 groupMid38 groupMid39 636 (bottomOps.map (subAct 64 38)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB39 : Seg 4095 0 159390 195 groupMid39 groupMid40 636 (bottomOps.map (subAct 64 39)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB40 : Seg 4095 0 159585 195 groupMid40 groupMid41 636 (bottomOps.map (subAct 64 40)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB41 : Seg 4095 0 159780 195 groupMid41 groupMid42 636 (bottomOps.map (subAct 64 41)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB42 : Seg 4095 0 159975 195 groupMid42 groupMid43 636 (bottomOps.map (subAct 64 42)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB43 : Seg 4095 0 160170 195 groupMid43 groupMid44 636 (bottomOps.map (subAct 64 43)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB44 : Seg 4095 0 160365 195 groupMid44 groupMid45 636 (bottomOps.map (subAct 64 44)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB45 : Seg 4095 0 160560 195 groupMid45 groupMid46 636 (bottomOps.map (subAct 64 45)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB46 : Seg 4095 0 160755 195 groupMid46 groupMid47 636 (bottomOps.map (subAct 64 46)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB47 : Seg 4095 0 160950 195 groupMid47 groupMid48 636 (bottomOps.map (subAct 64 47)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB48 : Seg 4095 0 161145 195 groupMid48 groupMid49 636 (bottomOps.map (subAct 64 48)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB49 : Seg 4095 0 161340 195 groupMid49 groupMid50 636 (bottomOps.map (subAct 64 49)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB50 : Seg 4095 0 161535 195 groupMid50 groupMid51 636 (bottomOps.map (subAct 64 50)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB51 : Seg 4095 0 161730 195 groupMid51 groupMid52 636 (bottomOps.map (subAct 64 51)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB52 : Seg 4095 0 161925 195 groupMid52 groupMid53 636 (bottomOps.map (subAct 64 52)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB53 : Seg 4095 0 162120 195 groupMid53 groupMid54 636 (bottomOps.map (subAct 64 53)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB54 : Seg 4095 0 162315 195 groupMid54 groupMid55 636 (bottomOps.map (subAct 64 54)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB55 : Seg 4095 0 162510 195 groupMid55 groupMid56 636 (bottomOps.map (subAct 64 55)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB56 : Seg 4095 0 162705 195 groupMid56 groupMid57 636 (bottomOps.map (subAct 64 56)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB57 : Seg 4095 0 162900 195 groupMid57 groupMid58 636 (bottomOps.map (subAct 64 57)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB58 : Seg 4095 0 163095 195 groupMid58 groupMid59 636 (bottomOps.map (subAct 64 58)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB59 : Seg 4095 0 163290 195 groupMid59 groupMid60 636 (bottomOps.map (subAct 64 59)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB60 : Seg 4095 0 163485 195 groupMid60 groupMid61 636 (bottomOps.map (subAct 64 60)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB61 : Seg 4095 0 163680 195 groupMid61 groupMid62 636 (bottomOps.map (subAct 64 61)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB62 : Seg 4095 0 163875 195 groupMid62 groupMid63 636 (bottomOps.map (subAct 64 62)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB63 : Seg 4095 0 164070 196 groupMid63 groupPathStep 637 (bottomOps.map (subAct 64 63)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegB : Seg 4095 0 151785 12481 groupsB.env groupPathStep 40705 (batchOps 64 bottomOps 64) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkB0).join check_groupChunkB1).join check_groupChunkB2).join check_groupChunkB3).join check_groupChunkB4).join check_groupChunkB5).join check_groupChunkB6).join check_groupChunkB7).join check_groupChunkB8).join check_groupChunkB9).join check_groupChunkB10).join check_groupChunkB11).join check_groupChunkB12).join check_groupChunkB13).join check_groupChunkB14).join check_groupChunkB15).join check_groupChunkB16).join check_groupChunkB17).join check_groupChunkB18).join check_groupChunkB19).join check_groupChunkB20).join check_groupChunkB21).join check_groupChunkB22).join check_groupChunkB23).join check_groupChunkB24).join check_groupChunkB25).join check_groupChunkB26).join check_groupChunkB27).join check_groupChunkB28).join check_groupChunkB29).join check_groupChunkB30).join check_groupChunkB31).join check_groupChunkB32).join check_groupChunkB33).join check_groupChunkB34).join check_groupChunkB35).join check_groupChunkB36).join check_groupChunkB37).join check_groupChunkB38).join check_groupChunkB39).join check_groupChunkB40).join check_groupChunkB41).join check_groupChunkB42).join check_groupChunkB43).join check_groupChunkB44).join check_groupChunkB45).join check_groupChunkB46).join check_groupChunkB47).join check_groupChunkB48).join check_groupChunkB49).join check_groupChunkB50).join check_groupChunkB51).join check_groupChunkB52).join check_groupChunkB53).join check_groupChunkB54).join check_groupChunkB55).join check_groupChunkB56).join check_groupChunkB57).join check_groupChunkB58).join check_groupChunkB59).join check_groupChunkB60).join check_groupChunkB61).join check_groupChunkB62).join check_groupChunkB63

theorem check_groupPathB : Repeats 4095 0 groupsB latchB 40705 (batchOps 64 bottomOps 64) :=
  unrolledS (c := 40705) 0 12481 groupPathStep rfl (by decide) groupPeriodB check_groupSegB
    (by decide +kernel) (by decide +kernel)

theorem check_latchPath : Connects 4095 latchB blockTest 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr

end C20A
