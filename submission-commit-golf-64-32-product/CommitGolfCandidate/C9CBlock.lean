import CommitGolfCandidate.C9CNode

/-! # C9: blocks of 32 hardened parents and the per-height block loop

`nodes_runs`: the 32 parents of a block, each by `node_runs`. `block_runs`: a block followed by its
tail (`s9 -= 2048`, `s10 -= 1024`) and the loop branch `bne s10, s11, L`. `loop_runs`: `c` blocks,
the branch taken exactly while blocks remain (the end pointer `s11` is the slot word after the last
block), for every oracle answer. Control steps (`bne`, `jal`, `jalr`) are the official
`ordinaryStep` through the abstract machine. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim avalid astep ea AValid arun sim_set)
open R1bParents (ip)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! ### Control instructions -/

theorem runs_ctl1 (st : MachineState) (k : Nat) (op : Instr) (code : At k op) (kb : k < 262071)
    (pc : st.pc = ip k) (step : ordinaryStep st (.base op) = some (execInstrBr st op))
    (cyc : instructionCycles (.base op) = 1) : Runs st 1 1 0 (pure (execInstrBr st op)) := by
  intro fuel
  rw [Nat.add_comm, execute_ordinary_step img (.base op) st _ fuel true (fetch_at st k op kb pc code) step, cyc]
  simp only [pure_bind]

theorem sim_setPC {st : MachineState} {a : AS} (hs : Sim st a) (p : Word) : Sim (st.setPC p) a :=
  ⟨fun r => by rw [MachineState.getReg_setPC]; exact hs.1 r, hs.2.setPC p⟩

theorem step_bne (st : MachineState) (a : AS) (k : Nat) (r1 r2 : Reg) (o : BitVec 13) (hs : Sim st a)
    (code : At k (.BNE r1 r2 o)) (kb : k < 262071) (pc : st.pc = ip k) :
    Step st 1 1 0 (pure (execInstrBr st (.BNE r1 r2 o)))
      (fun u => Sim u a ∧ u.pc = if a.get r1 = a.get r2 then ip (k + 1) else ip k + signExtend13 o) := by
  refine ⟨runs_ctl1 st k _ code kb pc rfl rfl, fun u hu => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff] at hu
  subst hu
  simp only [execInstrBr, hs.1 r1, hs.1 r2]
  by_cases e : a.get r1 = a.get r2
  · simp only [e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, MachineState.setPC]
    exact ⟨sim_setPC hs _, by rw [pc, ip_succ]⟩
  · simp only [e, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]
    exact ⟨sim_setPC hs _, by rw [pc]; rfl⟩

theorem step_jal (st : MachineState) (a : AS) (k : Nat) (rd : Reg) (o : BitVec 21) (hs : Sim st a)
    (code : At k (.JAL rd o)) (kb : k < 262071) (pc : st.pc = ip k) :
    Step st 1 1 0 (pure (execInstrBr st (.JAL rd o)))
      (fun u => Sim u (a.set rd (ip (k + 1))) ∧ u.pc = ip k + signExtend21 o) := by
  refine ⟨runs_ctl1 st k _ code kb pc rfl rfl, fun u hu => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff] at hu
  subst hu
  refine ⟨?_, by simp only [execInstrBr, MachineState.setPC, pc]⟩
  rw [show ip (k + 1) = st.pc + 4 by rw [pc, ip_succ]]
  exact sim_set hs rd (st.pc + 4) (st.pc + signExtend21 o)

theorem step_jalr (st : MachineState) (a : AS) (k : Nat) (rd rs : Reg) (o : BitVec 12) (hs : Sim st a)
    (code : At k (.JALR rd rs o)) (kb : k < 262071) (pc : st.pc = ip k) :
    Step st 1 1 0 (pure (execInstrBr st (.JALR rd rs o)))
      (fun u => Sim u (a.set rd (ip (k + 1))) ∧ u.pc = (a.get rs + signExtend12 o) &&& ~~~1#64) := by
  refine ⟨runs_ctl1 st k _ code kb pc rfl rfl, fun u hu => ?_⟩
  simp only [support_pure, Set.mem_singleton_iff] at hu
  subst hu
  refine ⟨?_, by simp only [execInstrBr, MachineState.setPC, hs.1 rs]⟩
  rw [show ip (k + 1) = st.pc + 4 by rw [pc, ip_succ]]
  exact sim_set hs rd (st.pc + 4) ((st.getReg rs + signExtend12 o) &&& ~~~1#64)

/-! ### 32 parents -/

def hnodes (k : Nat) (m : BitVec 12) : Nat → Nat → MachineState → OracleComp World MachineState
  | _, 0, s => pure s
  | j, c + 1, s => hnode k m j s >>= hnodes k m (j + 1) c

theorem nodes_runs (L k : Nat) (m : BitVec 12) (hk : 2 ≤ k) (ok : ∀ j < 32, NodeOK L k m j)
    (Lb : L + (k + 9) * 32 ≤ 262071) (W N : Nat) (hW : 256 ≤ W) (hW' : W + 8 ≤ 2 ^ 33) (hN : 128 ≤ N)
    (hN' : N + 4 ≤ 2 ^ 33) :
    ∀ (c j : Nat) (st : MachineState) (a : AS), j + c ≤ 32 → Sim st a → st.pc = ip (L + (k + 9) * j) →
      a.get .x25 = wordAddress W → a.get .x26 = wordAddress N → a.get .x5 = 0 → a.get .x11 = 64 →
      a.get .x13 = 0 →
      Step st (c * (k + 9)) (c * (9 + 8 * k)) (c * k) (hnodes k m j c st)
        (fun u => ∃ a', Sim u a' ∧ Keeps a a' ∧ u.pc = ip (L + (k + 9) * (j + c))) := by
  intro c
  induction c with
  | zero =>
    intro j st a _ hs pc _ _ _ _ _
    refine (Step.pure st ⟨a, hs, Keeps.refl a, by simpa using pc⟩).congr (by ring) (by ring) (by ring)
  | succ c ih =>
    intro j st a hjc hs pc h25 h26 h5 h11 h13
    have node := node_runs L k m j hk (ok j (by omega))
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (k + 9) (show j + 1 ≤ 32 by omega)) L) Lb)
      st a W N hs pc h25 h26 h5 h11
      h13 (by omega) (by omega) hW' (by omega) hN'
    refine Step.congr (n := (k + 9) + c * (k + 9)) (c := (9 + 8 * k) + c * (9 + 8 * k)) (q := k + c * k) ?_
      (by ring) (by ring) (by ring)
    refine node.bind (fun u hu => ?_)
    obtain ⟨a1, hs1, kp1, pc1⟩ := hu
    have rest := ih (j + 1) u a1 (by omega) hs1 pc1 ((kp1 _ (by decide) (by decide) (by decide)).trans h25)
      ((kp1 _ (by decide) (by decide) (by decide)).trans h26) ((kp1 _ (by decide) (by decide) (by decide)).trans h5)
      ((kp1 _ (by decide) (by decide) (by decide)).trans h11) ((kp1 _ (by decide) (by decide) (by decide)).trans h13)
    refine rest.mono (fun x ⟨a', hx, kp, px⟩ => ⟨a', hx, kp1.trans kp, by rw [px, show j + 1 + c = j + (c + 1) by omega]⟩)

/-! ### A block and the block loop -/

/-- Every register but the block's scratch and cursor registers `t2`, `a0`, `a2`, `s9`, `s10`. -/
def KeepsL (a a' : AS) : Prop :=
  ∀ r : Reg, r ≠ .x7 → r ≠ .x10 → r ≠ .x12 → r ≠ .x25 → r ≠ .x26 → a'.get r = a.get r

theorem KeepsL.refl (a : AS) : KeepsL a a := fun _ _ _ _ _ _ => rfl

theorem KeepsL.trans {a b c : AS} (h1 : KeepsL a b) (h2 : KeepsL b c) : KeepsL a c :=
  fun r x y z u v => (h2 r x y z u v).trans (h1 r x y z u v)

theorem se_2048 : signExtend12 (off (-2048)) = BitVec.ofNat 64 (2 ^ 64 - 8 * 256) := by decide +kernel
theorem se_1024 : signExtend12 (off (-1024)) = BitVec.ofNat 64 (2 ^ 64 - 8 * 128) := by decide +kernel

def hblock (k : Nat) (m : BitVec 12) (br : Instr) (s : MachineState) : OracleComp World MachineState :=
  hnodes k m 0 32 s >>= fun u => pure (blockTail.foldl execInstrBr u) >>= fun v => pure (execInstrBr v br)

def hloop (k : Nat) (m : BitVec 12) (br : Instr) : Nat → MachineState → OracleComp World MachineState
  | 0, s => pure s
  | c + 1, s => hblock k m br s >>= hloop k m br c

theorem wa_ne {x y : Nat} (hx : x < 2 ^ 61) (hy : y < 2 ^ 61) (h : x ≠ y) : wordAddress x ≠ wordAddress y :=
  fun e => h (wordAddress_injective_of_bound hx hy e)

/-- The block loop of one height: `L` the block's first word, `o` the loop branch's offset. -/
structure LoopCode (L k : Nat) (m : BitVec 12) (o : BitVec 13) : Prop where
  two : 2 ≤ k
  nodes : ∀ j < 32, NodeOK L k m j
  tail : CodeAt (L + 32 * (k + 9)) blockTail
  loop : At (L + 32 * (k + 9) + 2) (.BNE .x26 .x27 o)
  bound : L + 32 * (k + 9) + 3 ≤ 262071
  back : ip (L + 32 * (k + 9) + 2) + signExtend13 o = ip L

theorem loop_runs (L k : Nat) (m : BitVec 12) (o : BitVec 13) (lc : LoopCode L k m o) :
    ∀ (c : Nat) (st : MachineState) (a : AS) (W N : Nat), 0 < c → Sim st a → st.pc = ip L →
      a.get .x25 = wordAddress W → a.get .x26 = wordAddress N → a.get .x27 = wordAddress (N - 128 * c) →
      a.get .x5 = 0 → a.get .x11 = 64 → a.get .x13 = 0 → 256 * c ≤ W → W + 8 ≤ 2 ^ 33 → 128 * c ≤ N →
      N + 4 ≤ 2 ^ 33 →
      Step st (c * (32 * (k + 9) + 3)) (c * (32 * (9 + 8 * k) + 3)) (c * (32 * k))
        (hloop k m (.BNE .x26 .x27 o) c st)
        (fun u => ∃ a', Sim u a' ∧ KeepsL a a' ∧ a'.get .x25 = wordAddress (W - 256 * c) ∧
          a'.get .x26 = wordAddress (N - 128 * c) ∧ u.pc = ip (L + 32 * (k + 9) + 3)) := by
  intro c
  induction c with
  | zero => intro _ _ _ _ h; omega
  | succ c ih =>
    intro st a W N _ hs pc h25 h26 h27 h5 h11 h13 hW hW' hN hN'
    have nodes := nodes_runs L k m lc.two lc.nodes (by have := lc.bound; omega) W N (by omega) hW' (by omega)
      hN' 32 0 st a (by omega) hs (by simpa using pc) h25 h26 h5 h11 h13
    -- the 32 parents, the tail, the branch
    have blk : Step st (32 * (k + 9) + 3) (32 * (9 + 8 * k) + 3) (32 * k) (hblock k m (.BNE .x26 .x27 o) st)
        (fun u => ∃ a', Sim u a' ∧ KeepsL a a' ∧ a'.get .x25 = wordAddress (W - 256) ∧
          a'.get .x26 = wordAddress (N - 128) ∧
          u.pc = if c = 0 then ip (L + 32 * (k + 9) + 3) else ip L) := by
      refine Step.congr (n := 32 * (k + 9) + (2 + 1)) (c := 32 * (9 + 8 * k) + (2 + 1))
        (q := 32 * k + (0 + 0)) ?_ (by ring) (by ring) (by ring)
      refine nodes.bind (fun u hu => ?_)
      obtain ⟨a1, hs1, kp1, pc1⟩ := hu
      have t25 : a1.get .x25 = wordAddress W := (kp1 _ (by decide) (by decide) (by decide)).trans h25
      have t26 : a1.get .x26 = wordAddress N := (kp1 _ (by decide) (by decide) (by decide)).trans h26
      refine (step_ops blockTail u a1 (L + 32 * (k + 9)) hs1 ⟨trivial, trivial, trivial⟩ rfl lc.tail
        (by have := lc.bound; show L + 32 * (k + 9) + 2 ≤ 262071; omega)
        (by rw [pc1]; congr 1; ring)).bind (fun v hv => ?_)
      obtain ⟨hs2, pc2⟩ := hv
      have e25 : a1.get .x25 + signExtend12 (off (-2048)) = wordAddress (W - 256) := by
        rw [t25, se_2048, wa_sub W 256 (by omega) (by omega)]
      have e26 : a1.get .x26 + signExtend12 (off (-1024)) = wordAddress (N - 128) := by
        rw [t26, se_1024, wa_sub N 128 (by omega) (by omega)]
      have g2 : ∀ r : Reg, (arun a1 blockTail).get r = if r = .x26 then wordAddress (N - 128) else
          if r = .x25 then wordAddress (W - 256) else a1.get r := by
        intro r
        simp only [arun, blockTail, List.foldl_cons, List.foldl_nil, astep, AS.get_set, e25]
        simp only [reduceCtorEq, ↓reduceIte, e26, ne_eq, not_false_eq_true, and_true]
      have y26 : (arun a1 blockTail).get .x26 = wordAddress (N - 128) := by rw [g2]; simp
      refine (step_bne v (arun a1 blockTail) (L + 32 * (k + 9) + 2) .x26 .x27 o hs2 lc.loop
        (by have := lc.bound; omega) (by rw [pc2]; rfl)).mono (fun x ⟨hsx, pcx⟩ => ?_)
      have x27 : (arun a1 blockTail).get .x27 = wordAddress (N - 128 * (c + 1)) := by
        rw [g2]; simp only [reduceCtorEq, ↓reduceIte]
        exact (kp1 _ (by decide) (by decide) (by decide)).trans h27
      refine ⟨_, hsx, fun r x7 x10 x12 x25 x26 => ?_, by rw [g2]; simp, by rw [g2]; simp, ?_⟩
      · rw [g2]; simp only [x25, x26, ↓reduceIte]; exact kp1 r x7 x10 x12
      · rw [pcx, y26, x27]
        by_cases c0 : c = 0
        · subst c0
          rw [ite_eq_left (by rw [show N - 128 * (0 + 1) = N - 128 by omega]), ite_eq_left rfl]
        · rw [ite_eq_right (wa_ne (by omega) (by omega) (by omega)), ite_eq_right c0, lc.back]
    by_cases c0 : c = 0
    · subst c0
      refine Step.congr (n := (32 * (k + 9) + 3) + 0) (c := (32 * (9 + 8 * k) + 3) + 0) (q := 32 * k + 0) ?_
        (by ring) (by ring) (by ring)
      refine blk.bind (fun u hu => ?_)
      obtain ⟨a1, hs1, kp1, u25, u26, pcu⟩ := hu
      exact Step.pure u ⟨a1, hs1, kp1, by simpa using u25, by simpa using u26, by simpa using pcu⟩
    · refine Step.congr (n := (32 * (k + 9) + 3) + c * (32 * (k + 9) + 3))
        (c := (32 * (9 + 8 * k) + 3) + c * (32 * (9 + 8 * k) + 3)) (q := 32 * k + c * (32 * k)) ?_
        (by ring) (by ring) (by ring)
      refine blk.bind (fun u hu => ?_)
      obtain ⟨a1, hs1, kp1, u25, u26, pcu⟩ := hu
      rw [ite_eq_right c0] at pcu
      have rest := ih u a1 (W - 256) (N - 128) (by omega) hs1 pcu u25 u26
        (by rw [(kp1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27]; congr 1; omega)
        ((kp1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5)
        ((kp1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11)
        ((kp1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13)
        (by omega) (by omega) (by omega) (by omega)
      refine rest.mono (fun x ⟨a', hx, kp, x25, x26, px⟩ => ⟨a', hx, kp1.trans kp, ?_, ?_, px⟩)
      · rw [x25]; congr 1; omega
      · rw [x26]; congr 1; omega

end CommitGolfCandidate.C9
