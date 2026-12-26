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
    (ht : t ≤ x) (k : Nat) (out : Env) (len : z.pc = a.pc+k) (bound : z.pc ≤ 249606)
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

theorem check_p1Path : Repeats 4094 4095 p1 p1End 40 pairFirstOps :=
  unrolled (c := 40) 4095 12 p1Step rfl (by decide) p1Period
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_drawPrep : Enters 4094 dPrep draws 4 [] := by
  intro b t ht P Q tr
  exact enterWay0 (ops := []) ht 4 dOut rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_drawPath : Repeats 4088 16383 draws drawEnd 6 coinOps :=
  unrolled (c := 6) 16383 2 drawStep rfl (by decide) drawGPeriod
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

theorem check_tail : Connects 4095 tailG tailEnd 6 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 6 rfl (by decide) (by decide +kernel) tr

theorem check_groupChunkA0 : Seg 4095 0 155761 196 groupsA.env groupMid1 637 (bottomOps.map (subAct 64 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA1 : Seg 4095 0 155957 197 groupMid1 groupMid2 638 (bottomOps.map (subAct 64 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA2 : Seg 4095 0 156154 196 groupMid2 groupMid3 637 (bottomOps.map (subAct 64 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA3 : Seg 4095 0 156350 197 groupMid3 groupMid4 638 (bottomOps.map (subAct 64 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA4 : Seg 4095 0 156547 196 groupMid4 groupMid5 637 (bottomOps.map (subAct 64 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA5 : Seg 4095 0 156743 197 groupMid5 groupMid6 638 (bottomOps.map (subAct 64 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA6 : Seg 4095 0 156940 196 groupMid6 groupMid7 637 (bottomOps.map (subAct 64 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA7 : Seg 4095 0 157136 197 groupMid7 groupMid8 638 (bottomOps.map (subAct 64 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA8 : Seg 4095 0 157333 196 groupMid8 groupMid9 637 (bottomOps.map (subAct 64 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA9 : Seg 4095 0 157529 197 groupMid9 groupMid10 638 (bottomOps.map (subAct 64 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA10 : Seg 4095 0 157726 196 groupMid10 groupMid11 637 (bottomOps.map (subAct 64 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA11 : Seg 4095 0 157922 197 groupMid11 groupMid12 638 (bottomOps.map (subAct 64 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA12 : Seg 4095 0 158119 196 groupMid12 groupMid13 637 (bottomOps.map (subAct 64 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA13 : Seg 4095 0 158315 197 groupMid13 groupMid14 638 (bottomOps.map (subAct 64 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA14 : Seg 4095 0 158512 196 groupMid14 groupMid15 637 (bottomOps.map (subAct 64 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA15 : Seg 4095 0 158708 197 groupMid15 groupMid16 638 (bottomOps.map (subAct 64 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA16 : Seg 4095 0 158905 196 groupMid16 groupMid17 637 (bottomOps.map (subAct 64 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA17 : Seg 4095 0 159101 197 groupMid17 groupMid18 638 (bottomOps.map (subAct 64 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA18 : Seg 4095 0 159298 196 groupMid18 groupMid19 637 (bottomOps.map (subAct 64 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA19 : Seg 4095 0 159494 197 groupMid19 groupMid20 638 (bottomOps.map (subAct 64 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA20 : Seg 4095 0 159691 196 groupMid20 groupMid21 637 (bottomOps.map (subAct 64 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA21 : Seg 4095 0 159887 197 groupMid21 groupMid22 638 (bottomOps.map (subAct 64 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA22 : Seg 4095 0 160084 196 groupMid22 groupMid23 637 (bottomOps.map (subAct 64 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA23 : Seg 4095 0 160280 197 groupMid23 groupMid24 638 (bottomOps.map (subAct 64 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA24 : Seg 4095 0 160477 196 groupMid24 groupMid25 637 (bottomOps.map (subAct 64 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA25 : Seg 4095 0 160673 197 groupMid25 groupMid26 638 (bottomOps.map (subAct 64 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA26 : Seg 4095 0 160870 196 groupMid26 groupMid27 637 (bottomOps.map (subAct 64 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA27 : Seg 4095 0 161066 197 groupMid27 groupMid28 638 (bottomOps.map (subAct 64 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA28 : Seg 4095 0 161263 196 groupMid28 groupMid29 637 (bottomOps.map (subAct 64 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA29 : Seg 4095 0 161459 197 groupMid29 groupMid30 638 (bottomOps.map (subAct 64 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA30 : Seg 4095 0 161656 196 groupMid30 groupMid31 637 (bottomOps.map (subAct 64 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA31 : Seg 4095 0 161852 197 groupMid31 groupMid32 638 (bottomOps.map (subAct 64 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA32 : Seg 4095 0 162049 196 groupMid32 groupMid33 637 (bottomOps.map (subAct 64 32)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA33 : Seg 4095 0 162245 197 groupMid33 groupMid34 638 (bottomOps.map (subAct 64 33)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA34 : Seg 4095 0 162442 196 groupMid34 groupMid35 637 (bottomOps.map (subAct 64 34)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA35 : Seg 4095 0 162638 197 groupMid35 groupMid36 638 (bottomOps.map (subAct 64 35)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA36 : Seg 4095 0 162835 196 groupMid36 groupMid37 637 (bottomOps.map (subAct 64 36)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA37 : Seg 4095 0 163031 197 groupMid37 groupMid38 638 (bottomOps.map (subAct 64 37)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA38 : Seg 4095 0 163228 196 groupMid38 groupMid39 637 (bottomOps.map (subAct 64 38)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA39 : Seg 4095 0 163424 197 groupMid39 groupMid40 638 (bottomOps.map (subAct 64 39)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA40 : Seg 4095 0 163621 196 groupMid40 groupMid41 637 (bottomOps.map (subAct 64 40)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA41 : Seg 4095 0 163817 197 groupMid41 groupMid42 638 (bottomOps.map (subAct 64 41)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA42 : Seg 4095 0 164014 196 groupMid42 groupMid43 637 (bottomOps.map (subAct 64 42)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA43 : Seg 4095 0 164210 197 groupMid43 groupMid44 638 (bottomOps.map (subAct 64 43)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA44 : Seg 4095 0 164407 196 groupMid44 groupMid45 637 (bottomOps.map (subAct 64 44)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA45 : Seg 4095 0 164603 197 groupMid45 groupMid46 638 (bottomOps.map (subAct 64 45)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA46 : Seg 4095 0 164800 196 groupMid46 groupMid47 637 (bottomOps.map (subAct 64 46)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA47 : Seg 4095 0 164996 197 groupMid47 groupMid48 638 (bottomOps.map (subAct 64 47)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA48 : Seg 4095 0 165193 196 groupMid48 groupMid49 637 (bottomOps.map (subAct 64 48)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA49 : Seg 4095 0 165389 197 groupMid49 groupMid50 638 (bottomOps.map (subAct 64 49)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA50 : Seg 4095 0 165586 196 groupMid50 groupMid51 637 (bottomOps.map (subAct 64 50)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA51 : Seg 4095 0 165782 197 groupMid51 groupMid52 638 (bottomOps.map (subAct 64 51)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA52 : Seg 4095 0 165979 196 groupMid52 groupMid53 637 (bottomOps.map (subAct 64 52)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA53 : Seg 4095 0 166175 197 groupMid53 groupMid54 638 (bottomOps.map (subAct 64 53)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA54 : Seg 4095 0 166372 196 groupMid54 groupMid55 637 (bottomOps.map (subAct 64 54)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA55 : Seg 4095 0 166568 197 groupMid55 groupMid56 638 (bottomOps.map (subAct 64 55)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA56 : Seg 4095 0 166765 196 groupMid56 groupMid57 637 (bottomOps.map (subAct 64 56)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA57 : Seg 4095 0 166961 197 groupMid57 groupMid58 638 (bottomOps.map (subAct 64 57)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA58 : Seg 4095 0 167158 196 groupMid58 groupMid59 637 (bottomOps.map (subAct 64 58)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA59 : Seg 4095 0 167354 197 groupMid59 groupMid60 638 (bottomOps.map (subAct 64 59)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA60 : Seg 4095 0 167551 196 groupMid60 groupMid61 637 (bottomOps.map (subAct 64 60)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA61 : Seg 4095 0 167747 197 groupMid61 groupMid62 638 (bottomOps.map (subAct 64 61)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA62 : Seg 4095 0 167944 196 groupMid62 groupMid63 637 (bottomOps.map (subAct 64 62)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA63 : Seg 4095 0 168140 198 groupMid63 gStep 639 (bottomOps.map (subAct 64 63)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegA : Seg 4095 0 155761 12577 groupsA.env gStep 40801 (batchOps 64 bottomOps 64) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkA0).join check_groupChunkA1).join check_groupChunkA2).join check_groupChunkA3).join check_groupChunkA4).join check_groupChunkA5).join check_groupChunkA6).join check_groupChunkA7).join check_groupChunkA8).join check_groupChunkA9).join check_groupChunkA10).join check_groupChunkA11).join check_groupChunkA12).join check_groupChunkA13).join check_groupChunkA14).join check_groupChunkA15).join check_groupChunkA16).join check_groupChunkA17).join check_groupChunkA18).join check_groupChunkA19).join check_groupChunkA20).join check_groupChunkA21).join check_groupChunkA22).join check_groupChunkA23).join check_groupChunkA24).join check_groupChunkA25).join check_groupChunkA26).join check_groupChunkA27).join check_groupChunkA28).join check_groupChunkA29).join check_groupChunkA30).join check_groupChunkA31).join check_groupChunkA32).join check_groupChunkA33).join check_groupChunkA34).join check_groupChunkA35).join check_groupChunkA36).join check_groupChunkA37).join check_groupChunkA38).join check_groupChunkA39).join check_groupChunkA40).join check_groupChunkA41).join check_groupChunkA42).join check_groupChunkA43).join check_groupChunkA44).join check_groupChunkA45).join check_groupChunkA46).join check_groupChunkA47).join check_groupChunkA48).join check_groupChunkA49).join check_groupChunkA50).join check_groupChunkA51).join check_groupChunkA52).join check_groupChunkA53).join check_groupChunkA54).join check_groupChunkA55).join check_groupChunkA56).join check_groupChunkA57).join check_groupChunkA58).join check_groupChunkA59).join check_groupChunkA60).join check_groupChunkA61).join check_groupChunkA62).join check_groupChunkA63

theorem check_groupChunkB0 : Seg 4095 0 168338 196 groupsB.env groupMid1 637 (bottomOps.map (subAct 64 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB1 : Seg 4095 0 168534 197 groupMid1 groupMid2 638 (bottomOps.map (subAct 64 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB2 : Seg 4095 0 168731 196 groupMid2 groupMid3 637 (bottomOps.map (subAct 64 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB3 : Seg 4095 0 168927 197 groupMid3 groupMid4 638 (bottomOps.map (subAct 64 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB4 : Seg 4095 0 169124 196 groupMid4 groupMid5 637 (bottomOps.map (subAct 64 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB5 : Seg 4095 0 169320 197 groupMid5 groupMid6 638 (bottomOps.map (subAct 64 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB6 : Seg 4095 0 169517 196 groupMid6 groupMid7 637 (bottomOps.map (subAct 64 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB7 : Seg 4095 0 169713 197 groupMid7 groupMid8 638 (bottomOps.map (subAct 64 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB8 : Seg 4095 0 169910 196 groupMid8 groupMid9 637 (bottomOps.map (subAct 64 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB9 : Seg 4095 0 170106 197 groupMid9 groupMid10 638 (bottomOps.map (subAct 64 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB10 : Seg 4095 0 170303 196 groupMid10 groupMid11 637 (bottomOps.map (subAct 64 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB11 : Seg 4095 0 170499 197 groupMid11 groupMid12 638 (bottomOps.map (subAct 64 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB12 : Seg 4095 0 170696 196 groupMid12 groupMid13 637 (bottomOps.map (subAct 64 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB13 : Seg 4095 0 170892 197 groupMid13 groupMid14 638 (bottomOps.map (subAct 64 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB14 : Seg 4095 0 171089 196 groupMid14 groupMid15 637 (bottomOps.map (subAct 64 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB15 : Seg 4095 0 171285 197 groupMid15 groupMid16 638 (bottomOps.map (subAct 64 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB16 : Seg 4095 0 171482 196 groupMid16 groupMid17 637 (bottomOps.map (subAct 64 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB17 : Seg 4095 0 171678 197 groupMid17 groupMid18 638 (bottomOps.map (subAct 64 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB18 : Seg 4095 0 171875 196 groupMid18 groupMid19 637 (bottomOps.map (subAct 64 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB19 : Seg 4095 0 172071 197 groupMid19 groupMid20 638 (bottomOps.map (subAct 64 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB20 : Seg 4095 0 172268 196 groupMid20 groupMid21 637 (bottomOps.map (subAct 64 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB21 : Seg 4095 0 172464 197 groupMid21 groupMid22 638 (bottomOps.map (subAct 64 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB22 : Seg 4095 0 172661 196 groupMid22 groupMid23 637 (bottomOps.map (subAct 64 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB23 : Seg 4095 0 172857 197 groupMid23 groupMid24 638 (bottomOps.map (subAct 64 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB24 : Seg 4095 0 173054 196 groupMid24 groupMid25 637 (bottomOps.map (subAct 64 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB25 : Seg 4095 0 173250 197 groupMid25 groupMid26 638 (bottomOps.map (subAct 64 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB26 : Seg 4095 0 173447 196 groupMid26 groupMid27 637 (bottomOps.map (subAct 64 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB27 : Seg 4095 0 173643 197 groupMid27 groupMid28 638 (bottomOps.map (subAct 64 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB28 : Seg 4095 0 173840 196 groupMid28 groupMid29 637 (bottomOps.map (subAct 64 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB29 : Seg 4095 0 174036 197 groupMid29 groupMid30 638 (bottomOps.map (subAct 64 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB30 : Seg 4095 0 174233 196 groupMid30 groupMid31 637 (bottomOps.map (subAct 64 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB31 : Seg 4095 0 174429 197 groupMid31 groupMid32 638 (bottomOps.map (subAct 64 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB32 : Seg 4095 0 174626 196 groupMid32 groupMid33 637 (bottomOps.map (subAct 64 32)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB33 : Seg 4095 0 174822 197 groupMid33 groupMid34 638 (bottomOps.map (subAct 64 33)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB34 : Seg 4095 0 175019 196 groupMid34 groupMid35 637 (bottomOps.map (subAct 64 34)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB35 : Seg 4095 0 175215 197 groupMid35 groupMid36 638 (bottomOps.map (subAct 64 35)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB36 : Seg 4095 0 175412 196 groupMid36 groupMid37 637 (bottomOps.map (subAct 64 36)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB37 : Seg 4095 0 175608 197 groupMid37 groupMid38 638 (bottomOps.map (subAct 64 37)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB38 : Seg 4095 0 175805 196 groupMid38 groupMid39 637 (bottomOps.map (subAct 64 38)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB39 : Seg 4095 0 176001 197 groupMid39 groupMid40 638 (bottomOps.map (subAct 64 39)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB40 : Seg 4095 0 176198 196 groupMid40 groupMid41 637 (bottomOps.map (subAct 64 40)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB41 : Seg 4095 0 176394 197 groupMid41 groupMid42 638 (bottomOps.map (subAct 64 41)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB42 : Seg 4095 0 176591 196 groupMid42 groupMid43 637 (bottomOps.map (subAct 64 42)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB43 : Seg 4095 0 176787 197 groupMid43 groupMid44 638 (bottomOps.map (subAct 64 43)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB44 : Seg 4095 0 176984 196 groupMid44 groupMid45 637 (bottomOps.map (subAct 64 44)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB45 : Seg 4095 0 177180 197 groupMid45 groupMid46 638 (bottomOps.map (subAct 64 45)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB46 : Seg 4095 0 177377 196 groupMid46 groupMid47 637 (bottomOps.map (subAct 64 46)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB47 : Seg 4095 0 177573 197 groupMid47 groupMid48 638 (bottomOps.map (subAct 64 47)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB48 : Seg 4095 0 177770 196 groupMid48 groupMid49 637 (bottomOps.map (subAct 64 48)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB49 : Seg 4095 0 177966 197 groupMid49 groupMid50 638 (bottomOps.map (subAct 64 49)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB50 : Seg 4095 0 178163 196 groupMid50 groupMid51 637 (bottomOps.map (subAct 64 50)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB51 : Seg 4095 0 178359 197 groupMid51 groupMid52 638 (bottomOps.map (subAct 64 51)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB52 : Seg 4095 0 178556 196 groupMid52 groupMid53 637 (bottomOps.map (subAct 64 52)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB53 : Seg 4095 0 178752 197 groupMid53 groupMid54 638 (bottomOps.map (subAct 64 53)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB54 : Seg 4095 0 178949 196 groupMid54 groupMid55 637 (bottomOps.map (subAct 64 54)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB55 : Seg 4095 0 179145 197 groupMid55 groupMid56 638 (bottomOps.map (subAct 64 55)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB56 : Seg 4095 0 179342 196 groupMid56 groupMid57 637 (bottomOps.map (subAct 64 56)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB57 : Seg 4095 0 179538 197 groupMid57 groupMid58 638 (bottomOps.map (subAct 64 57)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB58 : Seg 4095 0 179735 196 groupMid58 groupMid59 637 (bottomOps.map (subAct 64 58)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB59 : Seg 4095 0 179931 197 groupMid59 groupMid60 638 (bottomOps.map (subAct 64 59)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB60 : Seg 4095 0 180128 196 groupMid60 groupMid61 637 (bottomOps.map (subAct 64 60)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB61 : Seg 4095 0 180324 197 groupMid61 groupMid62 638 (bottomOps.map (subAct 64 61)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB62 : Seg 4095 0 180521 196 groupMid62 groupMid63 637 (bottomOps.map (subAct 64 62)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB63 : Seg 4095 0 180717 198 groupMid63 gStep 639 (bottomOps.map (subAct 64 63)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegB : Seg 4095 0 168338 12577 groupsB.env gStep 40801 (batchOps 64 bottomOps 64) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkB0).join check_groupChunkB1).join check_groupChunkB2).join check_groupChunkB3).join check_groupChunkB4).join check_groupChunkB5).join check_groupChunkB6).join check_groupChunkB7).join check_groupChunkB8).join check_groupChunkB9).join check_groupChunkB10).join check_groupChunkB11).join check_groupChunkB12).join check_groupChunkB13).join check_groupChunkB14).join check_groupChunkB15).join check_groupChunkB16).join check_groupChunkB17).join check_groupChunkB18).join check_groupChunkB19).join check_groupChunkB20).join check_groupChunkB21).join check_groupChunkB22).join check_groupChunkB23).join check_groupChunkB24).join check_groupChunkB25).join check_groupChunkB26).join check_groupChunkB27).join check_groupChunkB28).join check_groupChunkB29).join check_groupChunkB30).join check_groupChunkB31).join check_groupChunkB32).join check_groupChunkB33).join check_groupChunkB34).join check_groupChunkB35).join check_groupChunkB36).join check_groupChunkB37).join check_groupChunkB38).join check_groupChunkB39).join check_groupChunkB40).join check_groupChunkB41).join check_groupChunkB42).join check_groupChunkB43).join check_groupChunkB44).join check_groupChunkB45).join check_groupChunkB46).join check_groupChunkB47).join check_groupChunkB48).join check_groupChunkB49).join check_groupChunkB50).join check_groupChunkB51).join check_groupChunkB52).join check_groupChunkB53).join check_groupChunkB54).join check_groupChunkB55).join check_groupChunkB56).join check_groupChunkB57).join check_groupChunkB58).join check_groupChunkB59).join check_groupChunkB60).join check_groupChunkB61).join check_groupChunkB62).join check_groupChunkB63

theorem check_groupPathA : Repeats 4095 0 groupsA gMid 40801 (batchOps 64 bottomOps 64) :=
  unrolledS (c := 40801) 0 12577 gStep rfl (by decide) groupPeriodA check_groupSegA
    (by decide +kernel) (by decide +kernel)

theorem check_groupPathB : Repeats 4095 0 groupsB gLatch 40801 (batchOps 64 bottomOps 64) :=
  unrolledS (c := 40801) 0 12577 gStep rfl (by decide) groupPeriodB check_groupSegB
    (by decide +kernel) (by decide +kernel)

end C20A
