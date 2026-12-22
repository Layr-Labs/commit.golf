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

theorem latchNextB {s : MachineState} {t c q : Nat} (h : Ready blockTest t 0 s)
    (lt : t < 4095) (next : ∀ n, Ready tile (t+1) 0 n → Good n c q) :
    Good s (1+(1+c)) q := by
  have x := h.2 .x16 ⟨1,1,0⟩ rfl
  have y := h.2.fixed (r := .x18) (v := 4096) rfl (by decide)
  simp only [F.val,F.raw,modulus,one_mul,zero_mul,add_zero] at x
  have diff : s.getReg .x16 ≠ s.getReg .x18 := by
    intro e; have eq : regs s .x16 = regs s .x18 := congrArg BitVec.toNat e; omega
  have jumpPC : At 164524 (s.setPC (s.pc + 4)) := pc_next h.1 (by decide)
  apply basic (direct h.1 (by decide)
    (show read blockTest.pc = .BEQ .x16 .x18 40 from rfl) (by simp))
    (by simp) rfl (n := s.setPC (s.pc+4))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,diff])
  apply basic (direct jumpPC (by decide)
    (show read 164524 = .JAL .x0 1439180 from rfl) (by simp))
    (by simp) rfl (n := execInstrBr (s.setPC (s.pc+4)) (.JAL .x0 1439180)) rfl
  apply next
  have edge : link blockTest.env tile.env id bumpT = true := by decide +kernel
  exact ⟨pc_branch jumpPC (signExtend21 1439180) rfl (show tgt 164524 _ = some 31 from rfl),
    (link_ok edge (idF t 0) (bumpT_ok t 0) h.2).same (fun r => by simp [execInstrBr,MachineState.setReg])⟩

theorem latchDoneB {s : MachineState} (h : Ready blockTest 4095 0 s) :
    Good s 6204620 587007 := by
  have x := h.2 .x16 ⟨1,1,0⟩ rfl
  have y := h.2.fixed (r := .x18) (v := 4096) rfl (by decide)
  have eq : s.getReg .x16 = s.getReg .x18 := BitVec.eq_of_toNat_eq (x.trans y.symm)
  apply basic (c := 6204619) (q := 587007) (direct h.1 (by decide)
    (show read blockTest.pc = .BEQ .x16 .x18 40 from rfl) (by simp))
    (by simp) rfl (n := s.setPC (s.pc + signExtend13 40))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq])
  have done : link blockTest.env header7.env id (fixT 0) = true := by decide +kernel
  exact upper ⟨pc_branch h.1 (signExtend13 40) rfl (show tgt blockTest.pc _ = some header7.pc from rfl),
    (link_ok done (idF 4095 0) (fixT_ok 4095 0 0) h.2).same (fun r => by simp)⟩

theorem tilesB (k u : Nat) (e : k+u = 2047) (s : MachineState) (h : Ready tile (2*u) 0 s) :
    Good s (589582*k + 6794200) (32640*k + 619647) := by
  induction k generalizing u s with
  | zero =>
    have hu : u = 2047 := by omega
    subst u
    exact blockPath (2*2047) (by omega) s h 6204620 587007 (fun _ g => latchDoneB g)
  | succ k ih =>
    rw [show 589582*(k+1)+6794200 = 589580+(1+(1+(589582*k+6794200))) by omega,
        show 32640*(k+1)+619647 = 32640+(32640*k+619647) by omega]
    exact blockPath (2*u) (by omega) s h _ _ (fun n r => latchNextB r (by omega)
      (fun m hm => ih (u+1) (by omega) m (by simpa [Nat.mul_add] using hm)))

theorem boot (m : Message) : Ready entry 0 0 (Artifact.submission.initialState .commit m) := by
  refine ⟨rfl,?_⟩
  intro r v h
  cases r <;> simp [get,entry,lookup] at h <;> subst v <;> rfl

theorem commit_exact (m : Message) : Good (Artifact.submission.initialState .commit m)
    1213668585 67433727 := by
  apply initPath 0 le_rfl _ (boot m) 1213668554 67433727
  intro n hn
  have start : link tileZero.env tile.env id (fixT 0) = true := by decide +kernel
  exact tilesB 2047 0 rfl n ⟨hn.1,link_ok start (idF 0 0) (fixT_ok 0 0 0) hn.2⟩

end Prover
end C19B
