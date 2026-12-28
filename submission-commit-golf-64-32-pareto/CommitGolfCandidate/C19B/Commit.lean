import CommitGolfCandidate.C19B.Upper

namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

namespace Prover

theorem upper {s : MachineState} (h : Ready header7 0 0 s) : Good s 2622519 262143 := by
  apply upperPath 0 (by decide) s h 1 0
  intro n hn
  exact halt (direct hn.1 (by decide) (show read haltSite.pc = .ECALL from rfl) (by simp))
    (hn.2.fixed (v := 1) rfl (by decide)) (hn.2.fixed (v := 0) rfl (by decide))

theorem latchNext {s : MachineState} {t c q : Nat} (h : Ready tileTest t 0 s)
    (lt : t < 4095) (next : ∀ n, Ready tile (t + 1) 0 n → Good n c q) :
    Good s (1 + (1 + c)) q := by
  have x := h.2 .x8 ⟨4294967297, 1, 0⟩ rfl
  have y := h.2 .x29 ⟨1052672,1048576,0⟩ rfl
  simp only [F.val, F.raw, modulus, one_mul, zero_mul, add_zero] at x y
  have diff : s.getReg .x8 ≠ s.getReg .x29 := by
    intro e
    have eq : regs s .x8 = regs s .x29 := congrArg BitVec.toNat e
    omega
  have jumpPC : At 80136 (s.setPC (s.pc + 4)) := pc_next h.1 (by decide)
  apply basic (direct h.1 (by decide)
    (show read tileTest.pc = .BEQ .x8 .x29 8 from rfl) (by simp))
    (by simp) rfl (n := s.setPC (s.pc + 4))
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, diff])
  apply basic (direct jumpPC (by decide)
    (show read 80136 = .JAL .x0 1793144 from rfl) (by simp))
    (by simp) rfl (n := execInstrBr (s.setPC (s.pc + 4)) (.JAL .x0 1793144)) rfl
  apply next
  have edge : link tileTest.env tile.env id bumpT = true := by decide +kernel
  exact ⟨pc_branch jumpPC (signExtend21 1793144) rfl (show tgt 80136 _ = some 4134 from rfl),
    (link_ok edge (idF t 0) (bumpT_ok t 0) h.2).same (fun r => by simp [execInstrBr, MachineState.setReg])⟩

theorem latchDone {s : MachineState} (h : Ready tileTest 4095 0 s) :
    Good s 2622523 262143 := by
  have x := h.2 .x8 ⟨4294967297, 1, 0⟩ rfl
  have y := h.2 .x29 ⟨1052672,1048576,0⟩ rfl
  have eq : s.getReg .x8 = s.getReg .x29 :=
    BitVec.eq_of_toNat_eq (x.trans y.symm)
  apply basic (c := 2622522) (q := 262143) (direct h.1 (by decide)
    (show read tileTest.pc = .BEQ .x8 .x29 8 from rfl) (by simp))
    (by simp) rfl (n := s.setPC (s.pc + signExtend13 8))
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, eq])
  have done : link tileTest.env postTile.env (fixT 4095) id = true := by decide +kernel
  have ready : Ready postTile 0 0 (s.setPC (s.pc + signExtend13 8)) :=
    ⟨pc_branch h.1 (signExtend13 8) rfl (show tgt tileTest.pc _ = some postTile.pc from rfl),
      (link_ok done (fixT_ok 0 0 4095) (idF 0 0) h.2).same (fun r => by simp)⟩
  exact postTilePath 0 le_rfl _ ready 2622519 262143 (fun _ hn => upper hn)

theorem tiles (k t : Nat) (e : k + t = 4095) (s : MachineState) (h : Ready tile t 0 s) :
    Good s (288547 * k + 2911068) (16320 * k + 278463) := by
  induction k generalizing t s with
  | zero =>
    have ht : t = 4095 := by omega
    subst t
    exact tilePath 4095 le_rfl s h 2622523 262143 (fun _ g => latchDone g)
  | succ k ih =>
    have g := tilePath t (by omega) s h (1 + (1 + (288547 * k + 2911068))) (16320 * k + 278463)
      (fun n r => latchNext r (by omega) (fun m hm => ih (t + 1) (by omega) m hm))
    rw [show 288547 * (k + 1) + 2911068 = 288545 + (1 + (1 + (288547 * k + 2911068))) by omega,
        show 16320 * (k + 1) + 278463 = 16320 + (16320 * k + 278463) by omega]
    exact g

theorem boot (m : Message) : Ready entry 0 0 (Artifact.submission.initialState .commit m) := by
  refine ⟨rfl, ?_⟩
  intro r v h
  cases r <;> simp [get, entry, lookup] at h <;> subst v <;> rfl

theorem commit_exact (m : Message) : Good (Artifact.submission.initialState .commit m)
    1184511067 67108863 := by
  apply initPath 0 le_rfl _ (boot m) 1184511033 67108863
  intro n hn
  have start : link tileZero.env tile.env id (fixT 0) = true := by decide +kernel
  exact tiles 4095 0 rfl n ⟨hn.1, link_ok start (idF 0 0) (fixT_ok 0 0 0) hn.2⟩

end Prover
end C19B
