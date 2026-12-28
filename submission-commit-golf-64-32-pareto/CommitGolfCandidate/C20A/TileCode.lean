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
    (ht : t ≤ x) (k : Nat) (out : Env) (len : z.pc = a.pc+k) (bound : z.pc ≤ 257194)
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

theorem check_permPathA : Repeats 4095 31 perms permMid 4864 blockOps :=
  unrolled (c := 4864) 31 1152 permStep rfl (by decide) permAPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_bumpA : Connects 4095 permMid permBump 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr

theorem check_permPathB : Repeats 4095 31 permsB permEndB 4864 blockOps :=
  unrolled (c := 4864) 31 1152 permStep rfl (by decide) permBPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_bumpB : Connects 4095 permEndB pLatch 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr

theorem check_tail : Connects 4095 tailG tailEnd 31 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 31 rfl (by decide) (by decide +kernel) tr

theorem check_groupChunkA0 : Seg 4095 0 155697 256 groupsA.env groupMid1 697 (bottomOpsE.map (subAct 32 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA1 : Seg 4095 0 155953 256 groupMid1 groupMid2 697 (bottomOpsO.map (subAct 32 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA2 : Seg 4095 0 156209 256 groupMid2 groupMid3 697 (bottomOpsE.map (subAct 32 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA3 : Seg 4095 0 156465 256 groupMid3 groupMid4 697 (bottomOpsO.map (subAct 32 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA4 : Seg 4095 0 156721 256 groupMid4 groupMid5 697 (bottomOpsE.map (subAct 32 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA5 : Seg 4095 0 156977 256 groupMid5 groupMid6 697 (bottomOpsO.map (subAct 32 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA6 : Seg 4095 0 157233 256 groupMid6 groupMid7 697 (bottomOpsE.map (subAct 32 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA7 : Seg 4095 0 157489 256 groupMid7 groupMid8 697 (bottomOpsO.map (subAct 32 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA8 : Seg 4095 0 157745 256 groupMid8 groupMid9 697 (bottomOpsE.map (subAct 32 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA9 : Seg 4095 0 158001 256 groupMid9 groupMid10 697 (bottomOpsO.map (subAct 32 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA10 : Seg 4095 0 158257 256 groupMid10 groupMid11 697 (bottomOpsE.map (subAct 32 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA11 : Seg 4095 0 158513 256 groupMid11 groupMid12 697 (bottomOpsO.map (subAct 32 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA12 : Seg 4095 0 158769 256 groupMid12 groupMid13 697 (bottomOpsE.map (subAct 32 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA13 : Seg 4095 0 159025 256 groupMid13 groupMid14 697 (bottomOpsO.map (subAct 32 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA14 : Seg 4095 0 159281 256 groupMid14 groupMid15 697 (bottomOpsE.map (subAct 32 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA15 : Seg 4095 0 159537 256 groupMid15 groupMid16 697 (bottomOpsO.map (subAct 32 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA16 : Seg 4095 0 159793 256 groupMid16 groupMid17 697 (bottomOpsE.map (subAct 32 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA17 : Seg 4095 0 160049 256 groupMid17 groupMid18 697 (bottomOpsO.map (subAct 32 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA18 : Seg 4095 0 160305 256 groupMid18 groupMid19 697 (bottomOpsE.map (subAct 32 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA19 : Seg 4095 0 160561 256 groupMid19 groupMid20 697 (bottomOpsO.map (subAct 32 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA20 : Seg 4095 0 160817 256 groupMid20 groupMid21 697 (bottomOpsE.map (subAct 32 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA21 : Seg 4095 0 161073 256 groupMid21 groupMid22 697 (bottomOpsO.map (subAct 32 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA22 : Seg 4095 0 161329 256 groupMid22 groupMid23 697 (bottomOpsE.map (subAct 32 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA23 : Seg 4095 0 161585 256 groupMid23 groupMid24 697 (bottomOpsO.map (subAct 32 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA24 : Seg 4095 0 161841 256 groupMid24 groupMid25 697 (bottomOpsE.map (subAct 32 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA25 : Seg 4095 0 162097 256 groupMid25 groupMid26 697 (bottomOpsO.map (subAct 32 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA26 : Seg 4095 0 162353 256 groupMid26 groupMid27 697 (bottomOpsE.map (subAct 32 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA27 : Seg 4095 0 162609 256 groupMid27 groupMid28 697 (bottomOpsO.map (subAct 32 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA28 : Seg 4095 0 162865 256 groupMid28 groupMid29 697 (bottomOpsE.map (subAct 32 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA29 : Seg 4095 0 163121 256 groupMid29 groupMid30 697 (bottomOpsO.map (subAct 32 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA30 : Seg 4095 0 163377 256 groupMid30 groupMid31 697 (bottomOpsE.map (subAct 32 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA31 : Seg 4095 0 163633 256 groupMid31 groupMid32 697 (bottomOpsO.map (subAct 32 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA32 : Seg 4095 0 163889 256 groupMid32 groupMid33 697 (bottomOpsE.map (subAct 32 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA33 : Seg 4095 0 164145 256 groupMid33 groupMid34 697 (bottomOpsO.map (subAct 32 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA34 : Seg 4095 0 164401 256 groupMid34 groupMid35 697 (bottomOpsE.map (subAct 32 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA35 : Seg 4095 0 164657 256 groupMid35 groupMid36 697 (bottomOpsO.map (subAct 32 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA36 : Seg 4095 0 164913 256 groupMid36 groupMid37 697 (bottomOpsE.map (subAct 32 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA37 : Seg 4095 0 165169 256 groupMid37 groupMid38 697 (bottomOpsO.map (subAct 32 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA38 : Seg 4095 0 165425 256 groupMid38 groupMid39 697 (bottomOpsE.map (subAct 32 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA39 : Seg 4095 0 165681 256 groupMid39 groupMid40 697 (bottomOpsO.map (subAct 32 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA40 : Seg 4095 0 165937 256 groupMid40 groupMid41 697 (bottomOpsE.map (subAct 32 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA41 : Seg 4095 0 166193 256 groupMid41 groupMid42 697 (bottomOpsO.map (subAct 32 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA42 : Seg 4095 0 166449 256 groupMid42 groupMid43 697 (bottomOpsE.map (subAct 32 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA43 : Seg 4095 0 166705 256 groupMid43 groupMid44 697 (bottomOpsO.map (subAct 32 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA44 : Seg 4095 0 166961 256 groupMid44 groupMid45 697 (bottomOpsE.map (subAct 32 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA45 : Seg 4095 0 167217 256 groupMid45 groupMid46 697 (bottomOpsO.map (subAct 32 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA46 : Seg 4095 0 167473 256 groupMid46 groupMid47 697 (bottomOpsE.map (subAct 32 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA47 : Seg 4095 0 167729 256 groupMid47 groupMid48 697 (bottomOpsO.map (subAct 32 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA48 : Seg 4095 0 167985 256 groupMid48 groupMid49 697 (bottomOpsE.map (subAct 32 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA49 : Seg 4095 0 168241 256 groupMid49 groupMid50 697 (bottomOpsO.map (subAct 32 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA50 : Seg 4095 0 168497 256 groupMid50 groupMid51 697 (bottomOpsE.map (subAct 32 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA51 : Seg 4095 0 168753 256 groupMid51 groupMid52 697 (bottomOpsO.map (subAct 32 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA52 : Seg 4095 0 169009 256 groupMid52 groupMid53 697 (bottomOpsE.map (subAct 32 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA53 : Seg 4095 0 169265 256 groupMid53 groupMid54 697 (bottomOpsO.map (subAct 32 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA54 : Seg 4095 0 169521 256 groupMid54 groupMid55 697 (bottomOpsE.map (subAct 32 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA55 : Seg 4095 0 169777 256 groupMid55 groupMid56 697 (bottomOpsO.map (subAct 32 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA56 : Seg 4095 0 170033 256 groupMid56 groupMid57 697 (bottomOpsE.map (subAct 32 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA57 : Seg 4095 0 170289 256 groupMid57 groupMid58 697 (bottomOpsO.map (subAct 32 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA58 : Seg 4095 0 170545 256 groupMid58 groupMid59 697 (bottomOpsE.map (subAct 32 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA59 : Seg 4095 0 170801 256 groupMid59 groupMid60 697 (bottomOpsO.map (subAct 32 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA60 : Seg 4095 0 171057 256 groupMid60 groupMid61 697 (bottomOpsE.map (subAct 32 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA61 : Seg 4095 0 171313 256 groupMid61 groupMid62 697 (bottomOpsO.map (subAct 32 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA62 : Seg 4095 0 171569 256 groupMid62 groupMid63 697 (bottomOpsE.map (subAct 32 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA63 : Seg 4095 0 171825 256 groupMid63 gStep 697 (bottomOpsO.map (subAct 32 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegA : Seg 4095 0 155697 16384 groupsA.env gStep 44608 (groupBatch 32) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkA0).join check_groupChunkA1).join check_groupChunkA2).join check_groupChunkA3).join check_groupChunkA4).join check_groupChunkA5).join check_groupChunkA6).join check_groupChunkA7).join check_groupChunkA8).join check_groupChunkA9).join check_groupChunkA10).join check_groupChunkA11).join check_groupChunkA12).join check_groupChunkA13).join check_groupChunkA14).join check_groupChunkA15).join check_groupChunkA16).join check_groupChunkA17).join check_groupChunkA18).join check_groupChunkA19).join check_groupChunkA20).join check_groupChunkA21).join check_groupChunkA22).join check_groupChunkA23).join check_groupChunkA24).join check_groupChunkA25).join check_groupChunkA26).join check_groupChunkA27).join check_groupChunkA28).join check_groupChunkA29).join check_groupChunkA30).join check_groupChunkA31).join check_groupChunkA32).join check_groupChunkA33).join check_groupChunkA34).join check_groupChunkA35).join check_groupChunkA36).join check_groupChunkA37).join check_groupChunkA38).join check_groupChunkA39).join check_groupChunkA40).join check_groupChunkA41).join check_groupChunkA42).join check_groupChunkA43).join check_groupChunkA44).join check_groupChunkA45).join check_groupChunkA46).join check_groupChunkA47).join check_groupChunkA48).join check_groupChunkA49).join check_groupChunkA50).join check_groupChunkA51).join check_groupChunkA52).join check_groupChunkA53).join check_groupChunkA54).join check_groupChunkA55).join check_groupChunkA56).join check_groupChunkA57).join check_groupChunkA58).join check_groupChunkA59).join check_groupChunkA60).join check_groupChunkA61).join check_groupChunkA62).join check_groupChunkA63

theorem check_groupChunkB0 : Seg 4095 0 172081 256 groupsB.env groupMid1 697 (bottomOpsE.map (subAct 32 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB1 : Seg 4095 0 172337 256 groupMid1 groupMid2 697 (bottomOpsO.map (subAct 32 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB2 : Seg 4095 0 172593 256 groupMid2 groupMid3 697 (bottomOpsE.map (subAct 32 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB3 : Seg 4095 0 172849 256 groupMid3 groupMid4 697 (bottomOpsO.map (subAct 32 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB4 : Seg 4095 0 173105 256 groupMid4 groupMid5 697 (bottomOpsE.map (subAct 32 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB5 : Seg 4095 0 173361 256 groupMid5 groupMid6 697 (bottomOpsO.map (subAct 32 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB6 : Seg 4095 0 173617 256 groupMid6 groupMid7 697 (bottomOpsE.map (subAct 32 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB7 : Seg 4095 0 173873 256 groupMid7 groupMid8 697 (bottomOpsO.map (subAct 32 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB8 : Seg 4095 0 174129 256 groupMid8 groupMid9 697 (bottomOpsE.map (subAct 32 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB9 : Seg 4095 0 174385 256 groupMid9 groupMid10 697 (bottomOpsO.map (subAct 32 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB10 : Seg 4095 0 174641 256 groupMid10 groupMid11 697 (bottomOpsE.map (subAct 32 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB11 : Seg 4095 0 174897 256 groupMid11 groupMid12 697 (bottomOpsO.map (subAct 32 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB12 : Seg 4095 0 175153 256 groupMid12 groupMid13 697 (bottomOpsE.map (subAct 32 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB13 : Seg 4095 0 175409 256 groupMid13 groupMid14 697 (bottomOpsO.map (subAct 32 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB14 : Seg 4095 0 175665 256 groupMid14 groupMid15 697 (bottomOpsE.map (subAct 32 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB15 : Seg 4095 0 175921 256 groupMid15 groupMid16 697 (bottomOpsO.map (subAct 32 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB16 : Seg 4095 0 176177 256 groupMid16 groupMid17 697 (bottomOpsE.map (subAct 32 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB17 : Seg 4095 0 176433 256 groupMid17 groupMid18 697 (bottomOpsO.map (subAct 32 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB18 : Seg 4095 0 176689 256 groupMid18 groupMid19 697 (bottomOpsE.map (subAct 32 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB19 : Seg 4095 0 176945 256 groupMid19 groupMid20 697 (bottomOpsO.map (subAct 32 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB20 : Seg 4095 0 177201 256 groupMid20 groupMid21 697 (bottomOpsE.map (subAct 32 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB21 : Seg 4095 0 177457 256 groupMid21 groupMid22 697 (bottomOpsO.map (subAct 32 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB22 : Seg 4095 0 177713 256 groupMid22 groupMid23 697 (bottomOpsE.map (subAct 32 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB23 : Seg 4095 0 177969 256 groupMid23 groupMid24 697 (bottomOpsO.map (subAct 32 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB24 : Seg 4095 0 178225 256 groupMid24 groupMid25 697 (bottomOpsE.map (subAct 32 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB25 : Seg 4095 0 178481 256 groupMid25 groupMid26 697 (bottomOpsO.map (subAct 32 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB26 : Seg 4095 0 178737 256 groupMid26 groupMid27 697 (bottomOpsE.map (subAct 32 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB27 : Seg 4095 0 178993 256 groupMid27 groupMid28 697 (bottomOpsO.map (subAct 32 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB28 : Seg 4095 0 179249 256 groupMid28 groupMid29 697 (bottomOpsE.map (subAct 32 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB29 : Seg 4095 0 179505 256 groupMid29 groupMid30 697 (bottomOpsO.map (subAct 32 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB30 : Seg 4095 0 179761 256 groupMid30 groupMid31 697 (bottomOpsE.map (subAct 32 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB31 : Seg 4095 0 180017 256 groupMid31 groupMid32 697 (bottomOpsO.map (subAct 32 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB32 : Seg 4095 0 180273 256 groupMid32 groupMid33 697 (bottomOpsE.map (subAct 32 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB33 : Seg 4095 0 180529 256 groupMid33 groupMid34 697 (bottomOpsO.map (subAct 32 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB34 : Seg 4095 0 180785 256 groupMid34 groupMid35 697 (bottomOpsE.map (subAct 32 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB35 : Seg 4095 0 181041 256 groupMid35 groupMid36 697 (bottomOpsO.map (subAct 32 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB36 : Seg 4095 0 181297 256 groupMid36 groupMid37 697 (bottomOpsE.map (subAct 32 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB37 : Seg 4095 0 181553 256 groupMid37 groupMid38 697 (bottomOpsO.map (subAct 32 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB38 : Seg 4095 0 181809 256 groupMid38 groupMid39 697 (bottomOpsE.map (subAct 32 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB39 : Seg 4095 0 182065 256 groupMid39 groupMid40 697 (bottomOpsO.map (subAct 32 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB40 : Seg 4095 0 182321 256 groupMid40 groupMid41 697 (bottomOpsE.map (subAct 32 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB41 : Seg 4095 0 182577 256 groupMid41 groupMid42 697 (bottomOpsO.map (subAct 32 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB42 : Seg 4095 0 182833 256 groupMid42 groupMid43 697 (bottomOpsE.map (subAct 32 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB43 : Seg 4095 0 183089 256 groupMid43 groupMid44 697 (bottomOpsO.map (subAct 32 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB44 : Seg 4095 0 183345 256 groupMid44 groupMid45 697 (bottomOpsE.map (subAct 32 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB45 : Seg 4095 0 183601 256 groupMid45 groupMid46 697 (bottomOpsO.map (subAct 32 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB46 : Seg 4095 0 183857 256 groupMid46 groupMid47 697 (bottomOpsE.map (subAct 32 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB47 : Seg 4095 0 184113 256 groupMid47 groupMid48 697 (bottomOpsO.map (subAct 32 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB48 : Seg 4095 0 184369 256 groupMid48 groupMid49 697 (bottomOpsE.map (subAct 32 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB49 : Seg 4095 0 184625 256 groupMid49 groupMid50 697 (bottomOpsO.map (subAct 32 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB50 : Seg 4095 0 184881 256 groupMid50 groupMid51 697 (bottomOpsE.map (subAct 32 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB51 : Seg 4095 0 185137 256 groupMid51 groupMid52 697 (bottomOpsO.map (subAct 32 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB52 : Seg 4095 0 185393 256 groupMid52 groupMid53 697 (bottomOpsE.map (subAct 32 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB53 : Seg 4095 0 185649 256 groupMid53 groupMid54 697 (bottomOpsO.map (subAct 32 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB54 : Seg 4095 0 185905 256 groupMid54 groupMid55 697 (bottomOpsE.map (subAct 32 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB55 : Seg 4095 0 186161 256 groupMid55 groupMid56 697 (bottomOpsO.map (subAct 32 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB56 : Seg 4095 0 186417 256 groupMid56 groupMid57 697 (bottomOpsE.map (subAct 32 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB57 : Seg 4095 0 186673 256 groupMid57 groupMid58 697 (bottomOpsO.map (subAct 32 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB58 : Seg 4095 0 186929 256 groupMid58 groupMid59 697 (bottomOpsE.map (subAct 32 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB59 : Seg 4095 0 187185 256 groupMid59 groupMid60 697 (bottomOpsO.map (subAct 32 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB60 : Seg 4095 0 187441 256 groupMid60 groupMid61 697 (bottomOpsE.map (subAct 32 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB61 : Seg 4095 0 187697 256 groupMid61 groupMid62 697 (bottomOpsO.map (subAct 32 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB62 : Seg 4095 0 187953 256 groupMid62 groupMid63 697 (bottomOpsE.map (subAct 32 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkB63 : Seg 4095 0 188209 256 groupMid63 gStep 697 (bottomOpsO.map (subAct 32 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegB : Seg 4095 0 172081 16384 groupsB.env gStep 44608 (groupBatch 32) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkB0).join check_groupChunkB1).join check_groupChunkB2).join check_groupChunkB3).join check_groupChunkB4).join check_groupChunkB5).join check_groupChunkB6).join check_groupChunkB7).join check_groupChunkB8).join check_groupChunkB9).join check_groupChunkB10).join check_groupChunkB11).join check_groupChunkB12).join check_groupChunkB13).join check_groupChunkB14).join check_groupChunkB15).join check_groupChunkB16).join check_groupChunkB17).join check_groupChunkB18).join check_groupChunkB19).join check_groupChunkB20).join check_groupChunkB21).join check_groupChunkB22).join check_groupChunkB23).join check_groupChunkB24).join check_groupChunkB25).join check_groupChunkB26).join check_groupChunkB27).join check_groupChunkB28).join check_groupChunkB29).join check_groupChunkB30).join check_groupChunkB31).join check_groupChunkB32).join check_groupChunkB33).join check_groupChunkB34).join check_groupChunkB35).join check_groupChunkB36).join check_groupChunkB37).join check_groupChunkB38).join check_groupChunkB39).join check_groupChunkB40).join check_groupChunkB41).join check_groupChunkB42).join check_groupChunkB43).join check_groupChunkB44).join check_groupChunkB45).join check_groupChunkB46).join check_groupChunkB47).join check_groupChunkB48).join check_groupChunkB49).join check_groupChunkB50).join check_groupChunkB51).join check_groupChunkB52).join check_groupChunkB53).join check_groupChunkB54).join check_groupChunkB55).join check_groupChunkB56).join check_groupChunkB57).join check_groupChunkB58).join check_groupChunkB59).join check_groupChunkB60).join check_groupChunkB61).join check_groupChunkB62).join check_groupChunkB63

theorem check_groupPathA : Repeats 4095 0 groupsA gMid 44608 (groupBatch 32) :=
  unrolledS (c := 44608) 0 16384 gStep rfl (by decide) groupPeriodA check_groupSegA
    (by decide +kernel) (by decide +kernel)

theorem check_groupPathB : Repeats 4095 0 groupsB gLatch 44608 (groupBatch 32) :=
  unrolledS (c := 44608) 0 16384 gStep rfl (by decide) groupPeriodB check_groupSegB
    (by decide +kernel) (by decide +kernel)

end C20A
