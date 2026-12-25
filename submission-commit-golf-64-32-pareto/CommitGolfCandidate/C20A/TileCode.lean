import CommitGolfCandidate.C19B.Global
import CommitGolfCandidate.C20A.Blocks
import CommitGolfCandidate.C20A.Seg

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- A value-side path from any tile index into a site pinned at tile 0. -/
def Into0 (b : Ctx) (t : Nat) (a z : Site) (c : Nat) (P Q : Inv) : Prop :=
  ∀ s, Ready a t 0 s → ∀ q, P (view s) q → ∀ c',
    (∀ n r, Ready z 0 0 n → Q (view n) r → Runs b n c' r) → Runs b s (c+c') q

theorem enterWay0 {x t : Nat} {a z : Site} {c : Nat} {b : Ctx} {ops : List Act} {P Q : Inv}
    (ht : t ≤ x) (k : Nat) (out : Env) (len : z.pc = a.pc+k) (bound : z.pc ≤ 259465)
    (ok : cert x 0 a.pc k a.env out c ops = true) (init : link out z.env id fix00 = true)
    (tr : Maps b t 0 ops P Q) : Into0 b t a z c P Q := by
  intro s hs q pre c' tail
  rw [len] at bound
  apply line (e := a.pc) ht le_rfl hs.1 bound (fun _ _ => rfl) hs.2 ok tr pre
  intro n r hn f
  exact tail n r ⟨by rw [len];exact hn,link_ok init (idF t 0) (fix00_ok t 0) f⟩

def Enters (x : Nat) (a z : Site) (c : Nat) (ops : List Act) : Prop :=
  ∀ (b : Ctx) (t : Nat), t ≤ x → ∀ P Q : Inv, Maps b t 0 ops P Q → Into0 b t a z c P Q

theorem check_initPath : Connects 0 entry tileZero 31 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 31 rfl (by decide) (by decide +kernel) tr

theorem check_p1Path : Repeats 4094 8191 p1 p1End 20 firstOps :=
  unrolled (c := 20) 8191 6 p1Step rfl (by decide) p1Period
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_drawPrep : Enters 4094 dPrep draws 4 [] := by
  intro b t ht P Q tr
  exact enterWay0 (ops := []) ht 4 dOut rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_drawPath : Repeats 4092 16383 draws drawEnd 4 coinOps :=
  unrolled (c := 4) 16383 2 drawStep rfl (by decide) drawGPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_permPrep : Enters 4094 pPrep perms 5 [] := by
  intro b t ht P Q tr
  exact enterWay0 (ops := []) ht 5 pOut rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_permPathA : Repeats 4095 2047 perms permMid 76 pairOps :=
  unrolled (c := 76) 2047 18 permStep rfl (by decide) permAPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_bumpA : Connects 4095 permMid permBump 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr

theorem check_permPathB : Repeats 4095 2047 permsB permEndB 76 pairOps :=
  unrolled (c := 76) 2047 18 permStep rfl (by decide) permBPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_bumpB : Connects 4095 permEndB pLatch 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr

theorem check_tail : Connects 4095 tailG tailEnd 4 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 4 rfl (by decide) (by decide +kernel) tr

theorem check_groupChunkA0 : Seg 4095 0 155697 289 groupsA.env groupMid1 730 (bottomOps.map (subAct 64 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA1 : Seg 4095 0 155986 289 groupMid1 groupMid2 730 (bottomOps.map (subAct 64 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA2 : Seg 4095 0 156275 289 groupMid2 groupMid3 730 (bottomOps.map (subAct 64 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA3 : Seg 4095 0 156564 289 groupMid3 groupMid4 730 (bottomOps.map (subAct 64 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA4 : Seg 4095 0 156853 289 groupMid4 groupMid5 730 (bottomOps.map (subAct 64 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA5 : Seg 4095 0 157142 289 groupMid5 groupMid6 730 (bottomOps.map (subAct 64 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA6 : Seg 4095 0 157431 289 groupMid6 groupMid7 730 (bottomOps.map (subAct 64 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA7 : Seg 4095 0 157720 289 groupMid7 groupMid8 730 (bottomOps.map (subAct 64 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA8 : Seg 4095 0 158009 289 groupMid8 groupMid9 730 (bottomOps.map (subAct 64 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA9 : Seg 4095 0 158298 289 groupMid9 groupMid10 730 (bottomOps.map (subAct 64 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA10 : Seg 4095 0 158587 289 groupMid10 groupMid11 730 (bottomOps.map (subAct 64 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA11 : Seg 4095 0 158876 289 groupMid11 groupMid12 730 (bottomOps.map (subAct 64 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA12 : Seg 4095 0 159165 289 groupMid12 groupMid13 730 (bottomOps.map (subAct 64 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA13 : Seg 4095 0 159454 289 groupMid13 groupMid14 730 (bottomOps.map (subAct 64 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA14 : Seg 4095 0 159743 289 groupMid14 groupMid15 730 (bottomOps.map (subAct 64 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA15 : Seg 4095 0 160032 289 groupMid15 groupMid16 730 (bottomOps.map (subAct 64 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA16 : Seg 4095 0 160321 289 groupMid16 groupMid17 730 (bottomOps.map (subAct 64 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA17 : Seg 4095 0 160610 289 groupMid17 groupMid18 730 (bottomOps.map (subAct 64 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA18 : Seg 4095 0 160899 289 groupMid18 groupMid19 730 (bottomOps.map (subAct 64 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA19 : Seg 4095 0 161188 289 groupMid19 groupMid20 730 (bottomOps.map (subAct 64 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA20 : Seg 4095 0 161477 289 groupMid20 groupMid21 730 (bottomOps.map (subAct 64 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA21 : Seg 4095 0 161766 289 groupMid21 groupMid22 730 (bottomOps.map (subAct 64 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA22 : Seg 4095 0 162055 289 groupMid22 groupMid23 730 (bottomOps.map (subAct 64 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA23 : Seg 4095 0 162344 289 groupMid23 groupMid24 730 (bottomOps.map (subAct 64 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA24 : Seg 4095 0 162633 289 groupMid24 groupMid25 730 (bottomOps.map (subAct 64 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA25 : Seg 4095 0 162922 289 groupMid25 groupMid26 730 (bottomOps.map (subAct 64 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA26 : Seg 4095 0 163211 289 groupMid26 groupMid27 730 (bottomOps.map (subAct 64 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA27 : Seg 4095 0 163500 289 groupMid27 groupMid28 730 (bottomOps.map (subAct 64 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA28 : Seg 4095 0 163789 289 groupMid28 groupMid29 730 (bottomOps.map (subAct 64 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA29 : Seg 4095 0 164078 289 groupMid29 groupMid30 730 (bottomOps.map (subAct 64 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA30 : Seg 4095 0 164367 289 groupMid30 groupMid31 730 (bottomOps.map (subAct 64 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA31 : Seg 4095 0 164656 289 groupMid31 groupMid32 730 (bottomOps.map (subAct 64 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA32 : Seg 4095 0 164945 289 groupMid32 groupMid33 730 (bottomOps.map (subAct 64 32)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA33 : Seg 4095 0 165234 289 groupMid33 groupMid34 730 (bottomOps.map (subAct 64 33)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA34 : Seg 4095 0 165523 289 groupMid34 groupMid35 730 (bottomOps.map (subAct 64 34)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA35 : Seg 4095 0 165812 289 groupMid35 groupMid36 730 (bottomOps.map (subAct 64 35)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA36 : Seg 4095 0 166101 289 groupMid36 groupMid37 730 (bottomOps.map (subAct 64 36)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA37 : Seg 4095 0 166390 289 groupMid37 groupMid38 730 (bottomOps.map (subAct 64 37)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA38 : Seg 4095 0 166679 289 groupMid38 groupMid39 730 (bottomOps.map (subAct 64 38)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA39 : Seg 4095 0 166968 289 groupMid39 groupMid40 730 (bottomOps.map (subAct 64 39)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA40 : Seg 4095 0 167257 289 groupMid40 groupMid41 730 (bottomOps.map (subAct 64 40)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA41 : Seg 4095 0 167546 289 groupMid41 groupMid42 730 (bottomOps.map (subAct 64 41)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA42 : Seg 4095 0 167835 289 groupMid42 groupMid43 730 (bottomOps.map (subAct 64 42)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA43 : Seg 4095 0 168124 289 groupMid43 groupMid44 730 (bottomOps.map (subAct 64 43)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA44 : Seg 4095 0 168413 289 groupMid44 groupMid45 730 (bottomOps.map (subAct 64 44)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA45 : Seg 4095 0 168702 289 groupMid45 groupMid46 730 (bottomOps.map (subAct 64 45)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA46 : Seg 4095 0 168991 289 groupMid46 groupMid47 730 (bottomOps.map (subAct 64 46)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA47 : Seg 4095 0 169280 289 groupMid47 groupMid48 730 (bottomOps.map (subAct 64 47)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA48 : Seg 4095 0 169569 289 groupMid48 groupMid49 730 (bottomOps.map (subAct 64 48)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA49 : Seg 4095 0 169858 289 groupMid49 groupMid50 730 (bottomOps.map (subAct 64 49)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA50 : Seg 4095 0 170147 289 groupMid50 groupMid51 730 (bottomOps.map (subAct 64 50)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA51 : Seg 4095 0 170436 289 groupMid51 groupMid52 730 (bottomOps.map (subAct 64 51)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA52 : Seg 4095 0 170725 289 groupMid52 groupMid53 730 (bottomOps.map (subAct 64 52)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA53 : Seg 4095 0 171014 289 groupMid53 groupMid54 730 (bottomOps.map (subAct 64 53)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA54 : Seg 4095 0 171303 289 groupMid54 groupMid55 730 (bottomOps.map (subAct 64 54)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA55 : Seg 4095 0 171592 289 groupMid55 groupMid56 730 (bottomOps.map (subAct 64 55)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA56 : Seg 4095 0 171881 289 groupMid56 groupMid57 730 (bottomOps.map (subAct 64 56)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA57 : Seg 4095 0 172170 289 groupMid57 groupMid58 730 (bottomOps.map (subAct 64 57)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA58 : Seg 4095 0 172459 289 groupMid58 groupMid59 730 (bottomOps.map (subAct 64 58)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA59 : Seg 4095 0 172748 289 groupMid59 groupMid60 730 (bottomOps.map (subAct 64 59)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA60 : Seg 4095 0 173037 289 groupMid60 groupMid61 730 (bottomOps.map (subAct 64 60)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA61 : Seg 4095 0 173326 289 groupMid61 groupMid62 730 (bottomOps.map (subAct 64 61)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA62 : Seg 4095 0 173615 289 groupMid62 groupMid63 730 (bottomOps.map (subAct 64 62)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA63 : Seg 4095 0 173904 290 groupMid63 gStep 731 (bottomOps.map (subAct 64 63)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegA : Seg 4095 0 155697 18497 groupsA.env gStep 46721 (batchOps 64 bottomOps 64) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkA0).join check_groupChunkA1).join check_groupChunkA2).join check_groupChunkA3).join check_groupChunkA4).join check_groupChunkA5).join check_groupChunkA6).join check_groupChunkA7).join check_groupChunkA8).join check_groupChunkA9).join check_groupChunkA10).join check_groupChunkA11).join check_groupChunkA12).join check_groupChunkA13).join check_groupChunkA14).join check_groupChunkA15).join check_groupChunkA16).join check_groupChunkA17).join check_groupChunkA18).join check_groupChunkA19).join check_groupChunkA20).join check_groupChunkA21).join check_groupChunkA22).join check_groupChunkA23).join check_groupChunkA24).join check_groupChunkA25).join check_groupChunkA26).join check_groupChunkA27).join check_groupChunkA28).join check_groupChunkA29).join check_groupChunkA30).join check_groupChunkA31).join check_groupChunkA32).join check_groupChunkA33).join check_groupChunkA34).join check_groupChunkA35).join check_groupChunkA36).join check_groupChunkA37).join check_groupChunkA38).join check_groupChunkA39).join check_groupChunkA40).join check_groupChunkA41).join check_groupChunkA42).join check_groupChunkA43).join check_groupChunkA44).join check_groupChunkA45).join check_groupChunkA46).join check_groupChunkA47).join check_groupChunkA48).join check_groupChunkA49).join check_groupChunkA50).join check_groupChunkA51).join check_groupChunkA52).join check_groupChunkA53).join check_groupChunkA54).join check_groupChunkA55).join check_groupChunkA56).join check_groupChunkA57).join check_groupChunkA58).join check_groupChunkA59).join check_groupChunkA60).join check_groupChunkA61).join check_groupChunkA62).join check_groupChunkA63

theorem check_groupChunkB0 : Seg 4095 0 174194 289 groupsB.env groupMid1 730 (bottomOps.map (subAct 64 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB1 : Seg 4095 0 174483 289 groupMid1 groupMid2 730 (bottomOps.map (subAct 64 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB2 : Seg 4095 0 174772 289 groupMid2 groupMid3 730 (bottomOps.map (subAct 64 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB3 : Seg 4095 0 175061 289 groupMid3 groupMid4 730 (bottomOps.map (subAct 64 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB4 : Seg 4095 0 175350 289 groupMid4 groupMid5 730 (bottomOps.map (subAct 64 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB5 : Seg 4095 0 175639 289 groupMid5 groupMid6 730 (bottomOps.map (subAct 64 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB6 : Seg 4095 0 175928 289 groupMid6 groupMid7 730 (bottomOps.map (subAct 64 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB7 : Seg 4095 0 176217 289 groupMid7 groupMid8 730 (bottomOps.map (subAct 64 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB8 : Seg 4095 0 176506 289 groupMid8 groupMid9 730 (bottomOps.map (subAct 64 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB9 : Seg 4095 0 176795 289 groupMid9 groupMid10 730 (bottomOps.map (subAct 64 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB10 : Seg 4095 0 177084 289 groupMid10 groupMid11 730 (bottomOps.map (subAct 64 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB11 : Seg 4095 0 177373 289 groupMid11 groupMid12 730 (bottomOps.map (subAct 64 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB12 : Seg 4095 0 177662 289 groupMid12 groupMid13 730 (bottomOps.map (subAct 64 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB13 : Seg 4095 0 177951 289 groupMid13 groupMid14 730 (bottomOps.map (subAct 64 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB14 : Seg 4095 0 178240 289 groupMid14 groupMid15 730 (bottomOps.map (subAct 64 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB15 : Seg 4095 0 178529 289 groupMid15 groupMid16 730 (bottomOps.map (subAct 64 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB16 : Seg 4095 0 178818 289 groupMid16 groupMid17 730 (bottomOps.map (subAct 64 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB17 : Seg 4095 0 179107 289 groupMid17 groupMid18 730 (bottomOps.map (subAct 64 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB18 : Seg 4095 0 179396 289 groupMid18 groupMid19 730 (bottomOps.map (subAct 64 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB19 : Seg 4095 0 179685 289 groupMid19 groupMid20 730 (bottomOps.map (subAct 64 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB20 : Seg 4095 0 179974 289 groupMid20 groupMid21 730 (bottomOps.map (subAct 64 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB21 : Seg 4095 0 180263 289 groupMid21 groupMid22 730 (bottomOps.map (subAct 64 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB22 : Seg 4095 0 180552 289 groupMid22 groupMid23 730 (bottomOps.map (subAct 64 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB23 : Seg 4095 0 180841 289 groupMid23 groupMid24 730 (bottomOps.map (subAct 64 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB24 : Seg 4095 0 181130 289 groupMid24 groupMid25 730 (bottomOps.map (subAct 64 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB25 : Seg 4095 0 181419 289 groupMid25 groupMid26 730 (bottomOps.map (subAct 64 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB26 : Seg 4095 0 181708 289 groupMid26 groupMid27 730 (bottomOps.map (subAct 64 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB27 : Seg 4095 0 181997 289 groupMid27 groupMid28 730 (bottomOps.map (subAct 64 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB28 : Seg 4095 0 182286 289 groupMid28 groupMid29 730 (bottomOps.map (subAct 64 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB29 : Seg 4095 0 182575 289 groupMid29 groupMid30 730 (bottomOps.map (subAct 64 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB30 : Seg 4095 0 182864 289 groupMid30 groupMid31 730 (bottomOps.map (subAct 64 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB31 : Seg 4095 0 183153 289 groupMid31 groupMid32 730 (bottomOps.map (subAct 64 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB32 : Seg 4095 0 183442 289 groupMid32 groupMid33 730 (bottomOps.map (subAct 64 32)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB33 : Seg 4095 0 183731 289 groupMid33 groupMid34 730 (bottomOps.map (subAct 64 33)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB34 : Seg 4095 0 184020 289 groupMid34 groupMid35 730 (bottomOps.map (subAct 64 34)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB35 : Seg 4095 0 184309 289 groupMid35 groupMid36 730 (bottomOps.map (subAct 64 35)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB36 : Seg 4095 0 184598 289 groupMid36 groupMid37 730 (bottomOps.map (subAct 64 36)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB37 : Seg 4095 0 184887 289 groupMid37 groupMid38 730 (bottomOps.map (subAct 64 37)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB38 : Seg 4095 0 185176 289 groupMid38 groupMid39 730 (bottomOps.map (subAct 64 38)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB39 : Seg 4095 0 185465 289 groupMid39 groupMid40 730 (bottomOps.map (subAct 64 39)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB40 : Seg 4095 0 185754 289 groupMid40 groupMid41 730 (bottomOps.map (subAct 64 40)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB41 : Seg 4095 0 186043 289 groupMid41 groupMid42 730 (bottomOps.map (subAct 64 41)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB42 : Seg 4095 0 186332 289 groupMid42 groupMid43 730 (bottomOps.map (subAct 64 42)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB43 : Seg 4095 0 186621 289 groupMid43 groupMid44 730 (bottomOps.map (subAct 64 43)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB44 : Seg 4095 0 186910 289 groupMid44 groupMid45 730 (bottomOps.map (subAct 64 44)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB45 : Seg 4095 0 187199 289 groupMid45 groupMid46 730 (bottomOps.map (subAct 64 45)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB46 : Seg 4095 0 187488 289 groupMid46 groupMid47 730 (bottomOps.map (subAct 64 46)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB47 : Seg 4095 0 187777 289 groupMid47 groupMid48 730 (bottomOps.map (subAct 64 47)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB48 : Seg 4095 0 188066 289 groupMid48 groupMid49 730 (bottomOps.map (subAct 64 48)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB49 : Seg 4095 0 188355 289 groupMid49 groupMid50 730 (bottomOps.map (subAct 64 49)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB50 : Seg 4095 0 188644 289 groupMid50 groupMid51 730 (bottomOps.map (subAct 64 50)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB51 : Seg 4095 0 188933 289 groupMid51 groupMid52 730 (bottomOps.map (subAct 64 51)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB52 : Seg 4095 0 189222 289 groupMid52 groupMid53 730 (bottomOps.map (subAct 64 52)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB53 : Seg 4095 0 189511 289 groupMid53 groupMid54 730 (bottomOps.map (subAct 64 53)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB54 : Seg 4095 0 189800 289 groupMid54 groupMid55 730 (bottomOps.map (subAct 64 54)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB55 : Seg 4095 0 190089 289 groupMid55 groupMid56 730 (bottomOps.map (subAct 64 55)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB56 : Seg 4095 0 190378 289 groupMid56 groupMid57 730 (bottomOps.map (subAct 64 56)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB57 : Seg 4095 0 190667 289 groupMid57 groupMid58 730 (bottomOps.map (subAct 64 57)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB58 : Seg 4095 0 190956 289 groupMid58 groupMid59 730 (bottomOps.map (subAct 64 58)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB59 : Seg 4095 0 191245 289 groupMid59 groupMid60 730 (bottomOps.map (subAct 64 59)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB60 : Seg 4095 0 191534 289 groupMid60 groupMid61 730 (bottomOps.map (subAct 64 60)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB61 : Seg 4095 0 191823 289 groupMid61 groupMid62 730 (bottomOps.map (subAct 64 61)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB62 : Seg 4095 0 192112 289 groupMid62 groupMid63 730 (bottomOps.map (subAct 64 62)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB63 : Seg 4095 0 192401 290 groupMid63 gStep 731 (bottomOps.map (subAct 64 63)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegB : Seg 4095 0 174194 18497 groupsB.env gStep 46721 (batchOps 64 bottomOps 64) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkB0).join check_groupChunkB1).join check_groupChunkB2).join check_groupChunkB3).join check_groupChunkB4).join check_groupChunkB5).join check_groupChunkB6).join check_groupChunkB7).join check_groupChunkB8).join check_groupChunkB9).join check_groupChunkB10).join check_groupChunkB11).join check_groupChunkB12).join check_groupChunkB13).join check_groupChunkB14).join check_groupChunkB15).join check_groupChunkB16).join check_groupChunkB17).join check_groupChunkB18).join check_groupChunkB19).join check_groupChunkB20).join check_groupChunkB21).join check_groupChunkB22).join check_groupChunkB23).join check_groupChunkB24).join check_groupChunkB25).join check_groupChunkB26).join check_groupChunkB27).join check_groupChunkB28).join check_groupChunkB29).join check_groupChunkB30).join check_groupChunkB31).join check_groupChunkB32).join check_groupChunkB33).join check_groupChunkB34).join check_groupChunkB35).join check_groupChunkB36).join check_groupChunkB37).join check_groupChunkB38).join check_groupChunkB39).join check_groupChunkB40).join check_groupChunkB41).join check_groupChunkB42).join check_groupChunkB43).join check_groupChunkB44).join check_groupChunkB45).join check_groupChunkB46).join check_groupChunkB47).join check_groupChunkB48).join check_groupChunkB49).join check_groupChunkB50).join check_groupChunkB51).join check_groupChunkB52).join check_groupChunkB53).join check_groupChunkB54).join check_groupChunkB55).join check_groupChunkB56).join check_groupChunkB57).join check_groupChunkB58).join check_groupChunkB59).join check_groupChunkB60).join check_groupChunkB61).join check_groupChunkB62).join check_groupChunkB63

theorem check_groupPathA : Repeats 4095 0 groupsA gMid 46721 (batchOps 64 bottomOps 64) :=
  unrolledS (c := 46721) 0 18497 gStep rfl (by decide) groupPeriodA check_groupSegA
    (by decide +kernel) (by decide +kernel)

theorem check_groupPathB : Repeats 4095 0 groupsB gLatch 46721 (batchOps 64 bottomOps 64) :=
  unrolledS (c := 46721) 0 18497 gStep rfl (by decide) groupPeriodB check_groupSegB
    (by decide +kernel) (by decide +kernel)

end C20A
