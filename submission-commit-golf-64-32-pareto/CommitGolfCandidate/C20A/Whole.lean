import CommitGolfCandidate.C20A.Passes
import CommitGolfCandidate.C20A.Bottom
import CommitGolfCandidate.C20A.Bands
import CommitGolfCandidate.C20A.Root

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option exponentiation.threshold 2048

attribute [local irreducible] rd put
variable {b : Ctx} {msg : MessageAt} {tree : Tree}

theorem asBand (low : Bottom b msg tree) {m : Mem} {q : Nat}
    (h : start b msg tree 4096 m q) : Band b msg tree 262144 m q := by
  refine ⟨h.1,h.2.pad,h.2.past,?_⟩
  intro j lo hi
  have node := h.2.level (j-262144) (by change j-262144 < 262144;omega)
  rw [show 262144+(j-262144)=j by omega] at node
  refine Known.ofNode node ?_
  rw [low.six _ lo hi]
  exact cleanKeep _ (by decide)

theorem runUpper {s : MachineState} {q : Nat} (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m)
    (h : Ready header7 0 0 s) (p : start b msg tree 4096 (view s) q) : Runs b s 6204619 q := by
  have way := (highBands high msg).join (check_rootPath b 0 le_rfl _ _ (rootMap b msg tree))
  apply way s h q (asBand low p) 1
  intro n r hn ok
  have hr : r=LENGTH := ok.1.endTape
  subst r
  exact stop (direct hn.1 (by decide) (show read haltSite.pc = .ECALL from rfl) (by simp))
    (hn.2.fixed (v := 1) rfl (by decide)) (hn.2.fixed (v := 0) rfl (by decide)) (post _ _ ok)

theorem oneTile (low : Bottom b msg tree) (t : Nat) (ht : t ≤ 4095) :
    Way b t tile tileTest 298890 (start b msg tree t) (start b msg tree (t+1)) := by
  have h := check_groupPath b t ht (fun i => pass4 b msg tree t (64*i)) (fun i hi => by
    rw [Nat.mul_succ]
    exact batchMap (P := pass4 b msg tree t) 64 (fun k hk => groupMap low ht (by omega)))
  have last := check_latchPath b t ht (pass4 b msg tree t (64 * (0 + 1))) (start b msg tree (t+1)) (by
    intro d p
    simp only [start,Nat.mul_succ] at p ⊢
    exact p)
  exact ((passes b msg tree t ht).join h).join last

theorem oneTileB (low : Bottom b msg tree) (t : Nat) (ht : t ≤ 4095) :
    Way b t (tile.sh 86346) (tileTest.sh 86346) 298890 (start b msg tree t) (start b msg tree (t+1)) := by
  have h := check_groupPathB b t ht (fun i => pass4 b msg tree t (64*i)) (fun i hi => by
    rw [Nat.mul_succ]
    exact batchMap (P := pass4 b msg tree t) 64 (fun k hk => groupMap low ht (by omega)))
  have last := check_latchPathB b t ht (pass4 b msg tree t (64 * (0 + 1))) (start b msg tree (t+1)) (by
    intro d p
    simp only [start,Nat.mul_succ] at p ⊢
    exact p)
  exact ((passesB b msg tree t ht).join h).join last

theorem jump_view (s : MachineState) (p : Word) (k : BitVec 21) :
    view (execInstrBr (s.setPC p) (.JAL .x0 k)) = view s :=
  (view_pc ((s.setPC p).setReg .x0 ((s.setPC p).pc+4))
    ((s.setPC p).pc + signExtend21 k)).trans
    ((view_reg (s.setPC p) .x0 ((s.setPC p).pc+4)).trans (view_pc s p))

theorem another2 {s : MachineState} {t c q : Nat} (h : Ready (tileTest.sh 86346) t 0 s)
    (lt : t < 4095) (next : ∀ n, Ready tile (t+1) 0 n → view n = view s → Runs b n c q) :
    Runs b s (1+(1+c)) q := by
  have x := h.2 .x16 ⟨1,1,0⟩ rfl
  have y := h.2.fixed (r := .x18) (v := 4096) rfl (by decide)
  simp only [F.val,F.raw,modulus,one_mul,zero_mul,add_zero] at x
  have diff : s.getReg .x16 ≠ s.getReg .x18 := by
    intro e; have eq : regs s .x16 = regs s .x18 := congrArg BitVec.toNat e; omega
  have jumpPC : At 172724 (s.setPC (s.pc + 4)) := pc_next h.1 (by decide)
  apply ordinary (direct h.1 (by decide)
    (show read (tileTest.sh 86346).pc = .BEQ .x16 .x18 8 from rfl) (by simp))
    (by simp) (n := s.setPC (s.pc+4))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,diff])
  apply ordinary (direct jumpPC (by decide)
    (show read 172724 = .JAL .x0 1406380 from rfl) (by simp))
    (by simp) (n := execInstrBr (s.setPC (s.pc+4)) (.JAL .x0 1406380)) rfl
  apply next
  rotate_left
  · exact jump_view s (s.pc+4) 1406380
  have edge : link tileTest.env tile.env id bumpT = true := by decide +kernel
  exact ⟨pc_branch jumpPC (signExtend21 1406380) rfl (show tgt 172724 _ = some 31 from rfl),
    (link_ok edge (idF t 0) (bumpT_ok t 0) h.2).same (fun r => by simp [execInstrBr,MachineState.setReg])⟩

theorem doneTile2 {s : MachineState} {q : Nat} (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m) (h : Ready (tileTest.sh 86346) 4095 0 s)
    (p : start b msg tree 4096 (view s) q) :
    Runs b s 6204620 q := by
  have x := h.2 .x16 ⟨1,1,0⟩ rfl
  have y := h.2.fixed (r := .x18) (v := 4096) rfl (by decide)
  have eq : s.getReg .x16 = s.getReg .x18 := BitVec.eq_of_toNat_eq (x.trans y.symm)
  apply ordinary (c := 6204619) (q := q) (direct h.1 (by decide)
    (show read (tileTest.sh 86346).pc = .BEQ .x16 .x18 8 from rfl) (by simp))
    (by simp) (n := s.setPC (s.pc + signExtend13 8))
    (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,eq])
  have done : link tileTest.env header7.env id (fixT 0) = true := by decide +kernel
  exact runUpper low high post ⟨pc_branch h.1 (signExtend13 8) rfl (show tgt (tileTest.sh 86346).pc _ = some header7.pc from rfl),
    (link_ok done (idF 4095 0) (fixT_ok 4095 0 0) h.2).same (fun r => by simp)⟩ p

theorem twoTiles (low : Bottom b msg tree) (u : Nat) (hu : u ≤ 2047)
    {s : MachineState} (h : Ready tile (2*u) 0 s) {q c' : Nat} (p : start b msg tree (2*u) (view s) q)
    (tail : ∀ n r, Ready (tileTest.sh 86346) (2*u+1) 0 n → start b msg tree (2*u+2) (view n) r → Runs b n c' r) :
    Runs b s (597780+c') q := by
  have edge : link tileTest.env tile.env id bumpT = true := by decide +kernel
  rw [show 597780+c' = 298890+(298890+c') by omega]
  apply oneTile low (2*u) (by omega) s h q p (298890+c')
  intro m rm hm pm
  exact oneTileB low (2*u+1) (by omega) m ⟨hm.1, link_ok edge (idF (2*u) 0) (bumpT_ok (2*u) 0) hm.2⟩ rm pm c' tail

theorem runTiles2 (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m)
    (k u : Nat) (e : k+u = 2047) (s : MachineState) (h : Ready tile (2*u) 0 s)
    (q : Nat) (p : start b msg tree (2*u) (view s) q) : Runs b s (597782*k + 6802400) q := by
  induction k generalizing u s q with
  | zero =>
    have hu : u = 2047 := by omega
    subst u
    exact twoTiles low 2047 le_rfl h p (fun _ _ => doneTile2 low high post)
  | succ k ih =>
    rw [show 597782*(k+1)+6802400 = 597780+(1+(1+(597782*k+6802400))) by omega]
    apply twoTiles low u (by omega) h p
    intro n r hn pn
    apply another2 hn (by omega)
    intro y hy ey
    exact ih (u+1) (by omega) y (by simpa [Nat.mul_add] using hy) r (by rw [ey]; simpa [Nat.mul_add] using pn)

theorem machine (low : Bottom b msg tree) (high : Upper b tree)
    (post : ∀ m j, Final b msg tree m j → b.post m) (m : Message)
    (initial : start b msg tree 0 (view (Artifact.submission.initialState .commit m)) 0) :
    Runs b (Artifact.submission.initialState .commit m) 1230462185 0 := by
  apply check_initPath b 0 le_rfl _ _ (skip b 0 0 (start b msg tree 0)) _ (boot m) 0 initial 1230462154
  intro n r hn p
  have link0 : link tileZero.env tile.env id (fixT 0) = true := by decide +kernel
  exact runTiles2 low high post 2047 0 rfl n ⟨hn.1,link_ok link0 (idF 0 0) (fixT_ok 0 0 0) hn.2⟩ r p

end C20A
