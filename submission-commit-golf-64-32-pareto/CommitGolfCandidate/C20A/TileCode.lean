import CommitGolfCandidate.C20A.HalfCert0
import CommitGolfCandidate.C20A.HalfCert1
import CommitGolfCandidate.C20A.HalfCert2
import CommitGolfCandidate.C20A.HalfCert3
import CommitGolfCandidate.C20A.HalfCert4
import CommitGolfCandidate.C20A.HalfCert5
import CommitGolfCandidate.C20A.HalfCert6
import CommitGolfCandidate.C20A.HalfCert7

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem check_initLinear : Connects 0 entry launch 30 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 30 rfl (by decide) (by decide +kernel) tr

theorem check_compEntry : Connects 4095 tile compress 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 compEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_compPath : Repeats 4095 2046 compress compEnd 40 pairFirstOps :=
  unrolled (c := 40) 2046 12 compPathStep rfl (by decide) compressPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_compTail : Connects 4095 compEnd drawPrep 38 (pairFirstOps.map (subAct 0 2047)) := by
  intro b t ht P Q tr
  exact straight (ops := pairFirstOps.map (subAct 0 2047)) ht 10 rfl (by decide) (by decide +kernel) tr

theorem check_drawEntry : Connects 4095 drawPrep draws 3 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 3 drawEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_drawPath : Repeats 4095 2046 draws drawEnd 6 coinOps :=
  unrolled (c := 6) 2046 2 drawPathStep rfl (by decide) drawPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_drawTail : Connects 4095 drawEnd permPrep 5 (coinOps.map (subAct 0 2047)) := by
  intro b t ht P Q tr
  exact straight (ops := coinOps.map (subAct 0 2047)) ht 1 rfl (by decide) (by decide +kernel) tr

theorem jump_view0 (s : MachineState) (k : BitVec 21) :
    view (execInstrBr s (.JAL .x0 k)) = view s :=
  (view_pc (s.setReg .x0 (s.pc+4)) (s.pc + signExtend21 k)).trans (view_reg s .x0 (s.pc+4))

/-- A JAL over dead words between two sites with the same register domain. -/
theorem jumpWay {x : Nat} {a z : Site} {off : BitVec 21} (lt : a.pc < 88661)
    (jl : read a.pc = .JAL .x0 off) (tg : tgt a.pc (signExtend21 off).toNat = some z.pc)
    (edge : link a.env z.env id id = true) : Connects x a z 1 [] := by
  intro b t ht P Q tr s hs q pre c' tail
  apply ordinary (direct hs.1 lt jl (by simp)) (by simp) (n := execInstrBr s (.JAL .x0 off)) rfl
  apply tail _ q
  · exact ⟨pc_branch hs.1 (signExtend21 off) rfl tg,
      (link_ok edge (idF t 0) (idF t 0) hs.2).same (fun r => by simp [execInstrBr, MachineState.setReg])⟩
  · rw [jump_view0]
    exact tr (see s q) pre

theorem check_launch : Connects 0 launch tileZero 1 [] :=
  jumpWay (off := 16388) (by decide) rfl rfl (by decide +kernel)

theorem check_initPath : Connects 0 entry tileZero 31 [] := by
  intro b t ht P Q tr
  exact (check_initLinear b t ht P Q tr).join (check_launch b t ht Q Q (skip b t 0 Q))

theorem check_permEntry : Connects 4095 permPrep perms 5 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 5 permEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

theorem check_permPath : Repeats 4095 2046 perms permEnd 76 pairOps :=
  unrolled (c := 76) 2046 18 permPathStep rfl (by decide) permPeriod
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem check_permTail : Connects 4095 permEnd groupPrep 75 (pairOps.map (subAct 0 2047)) := by
  intro b t ht P Q tr
  exact straight (ops := pairOps.map (subAct 0 2047)) ht 17 rfl (by decide) (by decide +kernel) tr

theorem check_groupEntry : Connects 4095 groupPrep groups64 2 [] := by
  intro b t ht P Q tr
  exact enterWay (ops := []) ht 2 groupEntryInitial rfl (by decide) (by decide +kernel) (by decide +kernel) tr

private theorem halfWayAgain : link (halfEnv 8598324224 9127244768) groups64.env id bumpI = true := by decide +kernel
private theorem halfWayDone : link (halfEnv 8598324224 9127244768) latch.env (fixI 1) id = true := by decide +kernel

theorem check_groupPath (b : Ctx) (t : Nat) (ht : t ≤ 4095) (P : Nat → Inv)
    (step : ∀ k, k ≤ 63 → Maps b t k bottomOps (P k) (P (k + 1))) :
    Way b t groups64 latch 38690 (P 0) (P 64) := by
  have h : Way b t groups64 latch ((1 + 1) * 19345) (P (32 * 0)) (P (32 * (1 + 1))) := by
    apply repeatWay 1 5233 (fun j => P (32 * j))
    intro j hj s hp fit q pre c' tail
    change At (69671 + 5233 * j) s at hp
    rw [show 19345 + c' = 2418 + (2418 + (2418 + (2418 + (2418 + (2418 + (2418 + (2419 + c'))))))) by omega]
    apply halfBlock0 ht hj step (by simpa using hp) fit (by simpa using pre)
    intro n0 r0 hn0 f0 p0
    apply halfBlock1 ht hj step hn0 f0 p0
    intro n1 r1 hn1 f1 p1
    apply halfBlock2 ht hj step hn1 f1 p1
    intro n2 r2 hn2 f2 p2
    apply halfBlock3 ht hj step hn2 f2 p2
    intro n3 r3 hn3 f3 p3
    apply halfBlock4 ht hj step hn3 f3 p3
    intro n4 r4 hn4 f4 p4
    apply halfBlock5 ht hj step hn4 f4 p4
    intro n5 r5 hn5 f5 p5
    apply halfBlock6 ht hj step hn5 f5 p5
    intro n6 r6 hn6 f6 p6
    apply halfBlock7 ht hj step hn6 f6 p6
    intro n7 r7 hn7 f7 p7
    have p7' : P (32 * (j + 1)) (view n7) r7 := by
      simpa only [show 32 * (j + 1) = 32 * j + 32 by omega] using p7
    apply tail n7 r7
    · split
      · rename_i eq; subst j
        exact ⟨by rw [show latch.pc = 69671 + 5233 * 1 + 5233 by decide]; exact hn7,
          link_ok halfWayDone (fixI_ok t 0 1) (idF t 0) f7⟩
      · exact ⟨by rw [show groups64.pc + 5233 * (j + 1) = 69671 + 5233 * j + 5233 by dsimp [groups64]; omega]; exact hn7,
          link_ok halfWayAgain (idF t j) (bumpI_ok t j) f7⟩
    · exact p7'
  simpa only [Nat.mul_zero] using h

theorem check_latchPath : Connects 4095 latch tileTest 1 [] := by
  intro b t ht P Q tr
  exact straight (ops := []) ht 1 rfl (by decide) (by decide +kernel) tr

end C20A
