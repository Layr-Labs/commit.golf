import CommitGolfCandidate.C19B.Upper

namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Prover

theorem upper {s : MachineState} (h : Ready header7 0 0 s) : Good s 6204619 587007 := by
  apply upperPath 0 (by decide) s h 1 0
  intro n hn
  exact halt (direct hn.1 (by decide) (show read haltSite.pc = .ECALL from rfl) (by simp))
    (hn.2.fixed (v := 1) rfl (by decide)) (hn.2.fixed (v := 0) rfl (by decide))

theorem latchNext2 {s : MachineState} {t c q : Nat} (h : Ready (tileTest.sh 86346) t 0 s)
    (lt : t < 4095) (next : ∀ n, Ready tile (t+1) 0 n → Good n c q) :
    Good s (1+(1+c)) q := by
  have x := h.2 .x16 ⟨1,1,0⟩ rfl
  have y := h.2.fixed (r := .x18) (v := 4096) rfl (by decide)
  simp only [F.val,F.raw,modulus,one_mul,zero_mul,add_zero] at x
  have diff : s.getReg .x16 ≠ s.getReg .x18 := by
    intro e; have eq : regs s .x16 = regs s .x18 := congrArg BitVec.toNat e; omega
  have jumpPC : At 172724 (s.setPC (s.pc + 4)) := pc_next h.1 (by decide)
  apply basic (direct h.1 (by decide)
    (show read (tileTest.sh 86346).pc = .BEQ .x16 .x18 8 from rfl) (by simp))
    (by simp) rfl (n := s.setPC (s.pc+4))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,diff])
  apply basic (direct jumpPC (by decide)
    (show read 172724 = .JAL .x0 1406380 from rfl) (by simp))
    (by simp) rfl (n := execInstrBr (s.setPC (s.pc+4)) (.JAL .x0 1406380)) rfl
  apply next
  have edge : link tileTest.env tile.env id bumpT = true := by decide +kernel
  exact ⟨pc_branch jumpPC (signExtend21 1406380) rfl (show tgt 172724 _ = some 31 from rfl),
    (link_ok edge (idF t 0) (bumpT_ok t 0) h.2).same (fun r => by simp [execInstrBr,MachineState.setReg])⟩

theorem latchDone2 {s : MachineState} (h : Ready (tileTest.sh 86346) 4095 0 s) :
    Good s 6204620 587007 := by
  have x := h.2 .x16 ⟨1,1,0⟩ rfl
  have y := h.2.fixed (r := .x18) (v := 4096) rfl (by decide)
  have eq : s.getReg .x16 = s.getReg .x18 := BitVec.eq_of_toNat_eq (x.trans y.symm)
  apply basic (c := 6204619) (q := 587007) (direct h.1 (by decide)
    (show read (tileTest.sh 86346).pc = .BEQ .x16 .x18 8 from rfl) (by simp))
    (by simp) rfl (n := s.setPC (s.pc + signExtend13 8))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq])
  have done : link tileTest.env header7.env id (fixT 0) = true := by decide +kernel
  exact upper ⟨pc_branch h.1 (signExtend13 8) rfl (show tgt (tileTest.sh 86346).pc _ = some header7.pc from rfl),
    (link_ok done (idF 4095 0) (fixT_ok 4095 0 0) h.2).same (fun r => by simp)⟩

theorem pairTile {u : Nat} (hu : u ≤ 2047) {s : MachineState} (h : Ready tile (2*u) 0 s)
    {c' q' : Nat} (tail : ∀ n, Ready (tileTest.sh 86346) (2*u+1) 0 n → Good n c' q') :
    Good s (597780+c') (32640+q') := by
  have edge : link tileTest.env tile.env id bumpT = true := by decide +kernel
  rw [show 597780+c' = 298890+(298890+c') by omega, show 32640+q' = 16320+(16320+q') by omega]
  apply tilePath (2*u) (by omega) s h (298890+c') (16320+q')
  intro m hm
  exact tilePathB (2*u+1) (by omega) m ⟨hm.1, link_ok edge (idF (2*u) 0) (bumpT_ok (2*u) 0) hm.2⟩ c' q' tail

theorem tiles2 (k u : Nat) (e : k+u = 2047) (s : MachineState) (h : Ready tile (2*u) 0 s) :
    Good s (597782*k + 6802400) (32640*k + 619647) := by
  induction k generalizing u s with
  | zero =>
    have hu : u = 2047 := by omega
    subst u
    exact pairTile le_rfl h (fun _ g => latchDone2 g)
  | succ k ih =>
    have g := pairTile (by omega) h (fun n r => latchNext2 r (by omega) (fun m hm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm)))
    rw [show 597782*(k+1)+6802400 = 597780+(1+(1+(597782*k+6802400))) by omega,
        show 32640*(k+1)+619647 = 32640+(32640*k+619647) by omega]
    exact g

theorem boot (m : Message) : Ready entry 0 0 (Artifact.submission.initialState .commit m) := by
  refine ⟨rfl,?_⟩
  intro r v h
  cases r <;> simp [get,entry,lookup] at h <;> subst v <;> rfl

theorem commit_exact (m : Message) : Good (Artifact.submission.initialState .commit m)
    1230462185 67433727 := by
  apply initPath 0 le_rfl _ (boot m) 1230462154 67433727
  intro n hn
  have start : link tileZero.env tile.env id (fixT 0) = true := by decide +kernel
  exact tiles2 2047 0 rfl n ⟨hn.1,link_ok start (idF 0 0) (fixT_ok 0 0 0) hn.2⟩

end Prover
end C19B
