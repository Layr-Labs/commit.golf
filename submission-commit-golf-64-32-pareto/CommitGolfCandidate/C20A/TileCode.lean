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
    (ht : t ≤ x) (k : Nat) (out : Env) (len : z.pc = a.pc+k) (bound : z.pc ≤ 260861)
    (ok : cert x 0 a.pc k a.env out c ops = true) (init : link out z.env id fix00 = true)
    (tr : Maps b t 0 ops P Q) : Into0 b t a z c P Q := by
  intro s hs q pre c' tail
  rw [len] at bound
  apply line (e := a.pc) ht le_rfl hs.1 bound (fun _ _ => rfl) hs.2 ok tr pre
  intro n r hn f
  exact tail n r ⟨by rw [len];exact hn,link_ok init (idF t 0) (fix00_ok t 0) f⟩

def Enters (x : Nat) (a z : Site) (c : Nat) (ops : List Act) : Prop :=
  ∀ (b : Ctx) (t : Nat), t ≤ x → ∀ P Q : Inv, Maps b t 0 ops P Q → Into0 b t a z c P Q

theorem check_initPath : Connects 0 warmEntry tileZero 10 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 10 rfl (by decide) (by decide +kernel) tr

theorem check_p1FirstPath : Repeats 0 2047 p1First p1End1 40 pairFirstOps :=
  unrolled (c := 40) 2047 12 p1Step rfl (by decide) p1FirstPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_p1Path : Repeats 4093 6143 p1 p1End 40 pairFirstOps :=
  unrolled (c := 40) 6143 12 p1Step rfl (by decide) p1Period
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

theorem check_tail : Connects 4095 tailG tailEnd 28 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 28 rfl (by decide) (by decide +kernel) tr

theorem check_groupChunkA0 : Seg 4095 0 180280 196 groupsA.env groupMid1 637 (bottomOpsE.map (subAct 32 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA1 : Seg 4095 0 180476 196 groupMid1 groupMid2 637 (bottomOpsO.map (subAct 32 0)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA2 : Seg 4095 0 180672 196 groupMid2 groupMid3 637 (bottomOpsE.map (subAct 32 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA3 : Seg 4095 0 180868 196 groupMid3 groupMid4 637 (bottomOpsO.map (subAct 32 1)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA4 : Seg 4095 0 181064 196 groupMid4 groupMid5 637 (bottomOpsE.map (subAct 32 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA5 : Seg 4095 0 181260 196 groupMid5 groupMid6 637 (bottomOpsO.map (subAct 32 2)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA6 : Seg 4095 0 181456 196 groupMid6 groupMid7 637 (bottomOpsE.map (subAct 32 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA7 : Seg 4095 0 181652 196 groupMid7 groupMid8 637 (bottomOpsO.map (subAct 32 3)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA8 : Seg 4095 0 181848 196 groupMid8 groupMid9 637 (bottomOpsE.map (subAct 32 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA9 : Seg 4095 0 182044 196 groupMid9 groupMid10 637 (bottomOpsO.map (subAct 32 4)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA10 : Seg 4095 0 182240 196 groupMid10 groupMid11 637 (bottomOpsE.map (subAct 32 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA11 : Seg 4095 0 182436 196 groupMid11 groupMid12 637 (bottomOpsO.map (subAct 32 5)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA12 : Seg 4095 0 182632 196 groupMid12 groupMid13 637 (bottomOpsE.map (subAct 32 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA13 : Seg 4095 0 182828 196 groupMid13 groupMid14 637 (bottomOpsO.map (subAct 32 6)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA14 : Seg 4095 0 183024 196 groupMid14 groupMid15 637 (bottomOpsE.map (subAct 32 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA15 : Seg 4095 0 183220 196 groupMid15 groupMid16 637 (bottomOpsO.map (subAct 32 7)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA16 : Seg 4095 0 183416 196 groupMid16 groupMid17 637 (bottomOpsE.map (subAct 32 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA17 : Seg 4095 0 183612 196 groupMid17 groupMid18 637 (bottomOpsO.map (subAct 32 8)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA18 : Seg 4095 0 183808 196 groupMid18 groupMid19 637 (bottomOpsE.map (subAct 32 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA19 : Seg 4095 0 184004 196 groupMid19 groupMid20 637 (bottomOpsO.map (subAct 32 9)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA20 : Seg 4095 0 184200 196 groupMid20 groupMid21 637 (bottomOpsE.map (subAct 32 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA21 : Seg 4095 0 184396 196 groupMid21 groupMid22 637 (bottomOpsO.map (subAct 32 10)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA22 : Seg 4095 0 184592 196 groupMid22 groupMid23 637 (bottomOpsE.map (subAct 32 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA23 : Seg 4095 0 184788 196 groupMid23 groupMid24 637 (bottomOpsO.map (subAct 32 11)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA24 : Seg 4095 0 184984 196 groupMid24 groupMid25 637 (bottomOpsE.map (subAct 32 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA25 : Seg 4095 0 185180 196 groupMid25 groupMid26 637 (bottomOpsO.map (subAct 32 12)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA26 : Seg 4095 0 185376 196 groupMid26 groupMid27 637 (bottomOpsE.map (subAct 32 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA27 : Seg 4095 0 185572 196 groupMid27 groupMid28 637 (bottomOpsO.map (subAct 32 13)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA28 : Seg 4095 0 185768 196 groupMid28 groupMid29 637 (bottomOpsE.map (subAct 32 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA29 : Seg 4095 0 185964 196 groupMid29 groupMid30 637 (bottomOpsO.map (subAct 32 14)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA30 : Seg 4095 0 186160 196 groupMid30 groupMid31 637 (bottomOpsE.map (subAct 32 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA31 : Seg 4095 0 186356 196 groupMid31 groupMid32 637 (bottomOpsO.map (subAct 32 15)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA32 : Seg 4095 0 186552 196 groupMid32 groupMid33 637 (bottomOpsE.map (subAct 32 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA33 : Seg 4095 0 186748 196 groupMid33 groupMid34 637 (bottomOpsO.map (subAct 32 16)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA34 : Seg 4095 0 186944 196 groupMid34 groupMid35 637 (bottomOpsE.map (subAct 32 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA35 : Seg 4095 0 187140 196 groupMid35 groupMid36 637 (bottomOpsO.map (subAct 32 17)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA36 : Seg 4095 0 187336 196 groupMid36 groupMid37 637 (bottomOpsE.map (subAct 32 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA37 : Seg 4095 0 187532 196 groupMid37 groupMid38 637 (bottomOpsO.map (subAct 32 18)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA38 : Seg 4095 0 187728 196 groupMid38 groupMid39 637 (bottomOpsE.map (subAct 32 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA39 : Seg 4095 0 187924 196 groupMid39 groupMid40 637 (bottomOpsO.map (subAct 32 19)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA40 : Seg 4095 0 188120 196 groupMid40 groupMid41 637 (bottomOpsE.map (subAct 32 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA41 : Seg 4095 0 188316 196 groupMid41 groupMid42 637 (bottomOpsO.map (subAct 32 20)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA42 : Seg 4095 0 188512 196 groupMid42 groupMid43 637 (bottomOpsE.map (subAct 32 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA43 : Seg 4095 0 188708 196 groupMid43 groupMid44 637 (bottomOpsO.map (subAct 32 21)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA44 : Seg 4095 0 188904 196 groupMid44 groupMid45 637 (bottomOpsE.map (subAct 32 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA45 : Seg 4095 0 189100 196 groupMid45 groupMid46 637 (bottomOpsO.map (subAct 32 22)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA46 : Seg 4095 0 189296 196 groupMid46 groupMid47 637 (bottomOpsE.map (subAct 32 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA47 : Seg 4095 0 189492 196 groupMid47 groupMid48 637 (bottomOpsO.map (subAct 32 23)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA48 : Seg 4095 0 189688 196 groupMid48 groupMid49 637 (bottomOpsE.map (subAct 32 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA49 : Seg 4095 0 189884 196 groupMid49 groupMid50 637 (bottomOpsO.map (subAct 32 24)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA50 : Seg 4095 0 190080 196 groupMid50 groupMid51 637 (bottomOpsE.map (subAct 32 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA51 : Seg 4095 0 190276 196 groupMid51 groupMid52 637 (bottomOpsO.map (subAct 32 25)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA52 : Seg 4095 0 190472 196 groupMid52 groupMid53 637 (bottomOpsE.map (subAct 32 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA53 : Seg 4095 0 190668 196 groupMid53 groupMid54 637 (bottomOpsO.map (subAct 32 26)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA54 : Seg 4095 0 190864 196 groupMid54 groupMid55 637 (bottomOpsE.map (subAct 32 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA55 : Seg 4095 0 191060 196 groupMid55 groupMid56 637 (bottomOpsO.map (subAct 32 27)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA56 : Seg 4095 0 191256 196 groupMid56 groupMid57 637 (bottomOpsE.map (subAct 32 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA57 : Seg 4095 0 191452 196 groupMid57 groupMid58 637 (bottomOpsO.map (subAct 32 28)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA58 : Seg 4095 0 191648 196 groupMid58 groupMid59 637 (bottomOpsE.map (subAct 32 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA59 : Seg 4095 0 191844 196 groupMid59 groupMid60 637 (bottomOpsO.map (subAct 32 29)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA60 : Seg 4095 0 192040 196 groupMid60 groupMid61 637 (bottomOpsE.map (subAct 32 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA61 : Seg 4095 0 192236 196 groupMid61 groupMid62 637 (bottomOpsO.map (subAct 32 30)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA62 : Seg 4095 0 192432 196 groupMid62 groupMid63 637 (bottomOpsE.map (subAct 32 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupChunkA63 : Seg 4095 0 192628 196 groupMid63 gStep 637 (bottomOpsO.map (subAct 32 31)) :=
  Seg.of (by decide +kernel)

theorem check_groupSegA : Seg 4095 0 180280 12544 groupsA.env gStep 40768 (groupBatch 32) :=
  (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((check_groupChunkA0).join check_groupChunkA1).join check_groupChunkA2).join check_groupChunkA3).join check_groupChunkA4).join check_groupChunkA5).join check_groupChunkA6).join check_groupChunkA7).join check_groupChunkA8).join check_groupChunkA9).join check_groupChunkA10).join check_groupChunkA11).join check_groupChunkA12).join check_groupChunkA13).join check_groupChunkA14).join check_groupChunkA15).join check_groupChunkA16).join check_groupChunkA17).join check_groupChunkA18).join check_groupChunkA19).join check_groupChunkA20).join check_groupChunkA21).join check_groupChunkA22).join check_groupChunkA23).join check_groupChunkA24).join check_groupChunkA25).join check_groupChunkA26).join check_groupChunkA27).join check_groupChunkA28).join check_groupChunkA29).join check_groupChunkA30).join check_groupChunkA31).join check_groupChunkA32).join check_groupChunkA33).join check_groupChunkA34).join check_groupChunkA35).join check_groupChunkA36).join check_groupChunkA37).join check_groupChunkA38).join check_groupChunkA39).join check_groupChunkA40).join check_groupChunkA41).join check_groupChunkA42).join check_groupChunkA43).join check_groupChunkA44).join check_groupChunkA45).join check_groupChunkA46).join check_groupChunkA47).join check_groupChunkA48).join check_groupChunkA49).join check_groupChunkA50).join check_groupChunkA51).join check_groupChunkA52).join check_groupChunkA53).join check_groupChunkA54).join check_groupChunkA55).join check_groupChunkA56).join check_groupChunkA57).join check_groupChunkA58).join check_groupChunkA59).join check_groupChunkA60).join check_groupChunkA61).join check_groupChunkA62).join check_groupChunkA63

/-- Reuse the checked operations in the three shifted copies as well. -/
theorem check_groupPath (j : Nat) (hj : j ≤ 3) :
    Repeats 4095 0 (groupsA.sh (12544*j)) (gMid.sh (12544*j)) 40768 (groupBatch 32) :=
  unrolledSSh (a := groupsA) (z := gMid) (c := 40768) 0 12544 gStep rfl
    (by change 192824 + 12544*j ≤ 260861; omega) (fourGroups j hj)
    (periodic_zero 180280 12544) check_groupSegA (by decide +kernel) (by decide +kernel)

end C20A
