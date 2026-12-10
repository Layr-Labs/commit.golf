import CommitGolfCandidate.C9CBlock

/-! # C9: the hardened heights 9..16 of the commit image

From the state after node 65536 (word 258589, cursors `s9`/`s10` at the window and slot of node
65535), the eight heights run in order: heights 9, 10, 11 as inline block loops, heights 12..16 as
`jal ra, L12` into the shared 12-call block loop and `jalr` back. Each height's glue sets the tags
and the end pointer `s11` (the slot after the height's last parent). The exit copies the cursors to
`a0`/`a2`, sets `s2 := s1` and jumps to the leader's narrow slot of node 255 (word 51747).

`hard_runs`: 959,270 steps, 3,518,246 cycles, 365,568 public calls (65,280 parents), for every
oracle answer; afterwards `a0`/`a2` address the window and slot of node 255, `s2 = s1`, and every
register the leader's lane reads is unchanged. -/

namespace CommitGolfCandidate.C9
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim avalid astep ea AValid arun sim_set)
open R1bParents (ip)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Word index of node 0's slot (`treeWord 0`); `s1` holds its address. -/
abbrev T0 : Nat := 536871428

/-- Registers the hardened code writes. -/
def hardRegs : List Reg := [.x1, .x7, .x10, .x12, .x25, .x26, .x27, .x28, .x29]

def KeepsH (a a' : AS) : Prop := ∀ r : Reg, r ∉ hardRegs → a'.get r = a.get r

theorem KeepsH.refl (a : AS) : KeepsH a a := fun _ _ => rfl

theorem KeepsH.trans {a b c : AS} (h1 : KeepsH a b) (h2 : KeepsH b c) : KeepsH a c :=
  fun r h => (h2 r h).trans (h1 r h)

theorem KeepsL.toH {a a' : AS} (h : KeepsL a a') : KeepsH a a' := by
  intro r hr
  apply h r <;> (rintro rfl; exact hr (by decide))

/-- The `lui` value of height `h`'s glue. -/
def luiv (h : Nat) : Word := ((((BitVec.ofNat 20 (2 ^ (17 - h))).zeroExtend 32 <<< 12 : BitVec 32)).signExtend 64)

/-! ### Glue -/

theorem glue_valid (h : Nat) (a : AS) : AValid a (glue h) := by
  refine ⟨trivial, trivial, ?_, trivial, trivial, trivial, trivial⟩
  simp only [avalid, ea, astep, AS.get_x0, se_c62]
  decide

theorem glue_regs (h : Nat) (a : AS) :
    (∀ r : Reg, r ≠ .x27 → r ≠ .x28 → r ≠ .x29 → (arun a (glue h)).get r = a.get r) ∧
    (arun a (glue h)).get .x27 = luiv h + signExtend12 (off (-32)) + a.get .x9 := by
  constructor
  · intro r n27 n28 n29
    simp only [arun, glue, List.foldl_cons, List.foldl_nil, astep, AS.get_set, AS.get_st8, n27, n28, n29,
      false_and, ↓reduceIte]
  · simp only [arun, glue, List.foldl_cons, List.foldl_nil, astep, AS.get_set, AS.get_st8, luiv]
    simp

theorem ne_of_not_mem {r s : Reg} (hr : r ∉ hardRegs) (hs : s ∈ hardRegs) : r ≠ s := by
  rintro rfl; exact hr hs

/-! ### One height -/

def gl (h : Nat) (s : MachineState) : MachineState := (glue h).foldl execInstrBr s

def brOf (o : BitVec 13) : Instr := .BNE .x26 .x27 o

/-- An inline height (9..11): glue, then the block loop. -/
def heightA (h : Nat) (o : BitVec 13) (B : Nat) (s : MachineState) : OracleComp World MachineState :=
  pure (gl h s) >>= hloop (kOf h) (mOf h) (brOf o) B

/-- A called height (12..16): glue, `jal ra, L12`, the 12-call block loop, `jalr` back. -/
def heightC (h : Nat) (jo : BitVec 21) (o : BitVec 13) (B : Nat) (s : MachineState) :
    OracleComp World MachineState :=
  pure (gl h s) >>= fun u => pure (execInstrBr u (.JAL .x1 jo)) >>= fun u2 =>
    hloop 12 127 (brOf o) B u2 >>= fun u3 => pure (execInstrBr u3 (.JALR .x0 .x1 0))

/-- What a height needs and leaves. -/
def HPost (a : AS) (W N pc : Nat) (u : MachineState) : Prop :=
  ∃ a', Sim u a' ∧ KeepsH a a' ∧ a'.get .x25 = wordAddress W ∧ a'.get .x26 = wordAddress N ∧ u.pc = ip pc

theorem heightA_runs (h G : Nat) (o : BitVec 13) (B W N : Nat) (gc : CodeAt G (glue h))
    (lc : LoopCode (G + 6) (kOf h) (mOf h) o)
    (hx27 : luiv h + signExtend12 (off (-32)) + wordAddress T0 = wordAddress (N - 128 * B))
    (st : MachineState) (a : AS) (hs : Sim st a) (pc : st.pc = ip G) (h25 : a.get .x25 = wordAddress W)
    (h26 : a.get .x26 = wordAddress N) (h5 : a.get .x5 = 0) (h11 : a.get .x11 = 64) (h13 : a.get .x13 = 0)
    (h9 : a.get .x9 = wordAddress T0) (hB : 0 < B) (hW : 256 * B ≤ W) (hW' : W + 8 ≤ 2 ^ 33)
    (hN : 128 * B ≤ N) (hN' : N + 4 ≤ 2 ^ 33) :
    Step st (6 + B * (32 * (kOf h + 9) + 3)) (6 + B * (32 * (9 + 8 * kOf h) + 3)) (0 + B * (32 * kOf h))
      (heightA h o B st) (HPost a (W - 256 * B) (N - 128 * B) (G + 6 + 32 * (kOf h + 9) + 3)) := by
  have gb := lc.bound
  refine (step_ops (glue h) st a G hs (glue_valid h a) rfl gc (by show G + 6 ≤ 262071; omega) pc).bind
    (fun u hu => ?_)
  obtain ⟨hsu, pcu⟩ := hu
  obtain ⟨gk, g27⟩ := glue_regs h a
  have kg : ∀ r : Reg, r ∉ hardRegs → (arun a (glue h)).get r = a.get r := fun r hr =>
    gk r (ne_of_not_mem hr (by decide)) (ne_of_not_mem hr (by decide)) (ne_of_not_mem hr (by decide))
  have keep (r : Reg) (hr : r ∉ hardRegs) (v : Word) (e : a.get r = v) : (arun a (glue h)).get r = v :=
    (kg r hr).trans e
  have loop := loop_runs (G + 6) (kOf h) (mOf h) o lc B u (arun a (glue h)) W N hB hsu pcu
    ((gk _ (by decide) (by decide) (by decide)).trans h25) ((gk _ (by decide) (by decide) (by decide)).trans h26)
    (by rw [g27, h9, hx27])
    (keep _ (by decide) _ h5) (keep _ (by decide) _ h11) (keep _ (by decide) _ h13) hW hW' hN hN'
  refine loop.mono (fun x ⟨a', hx, kp, x25, x26, px⟩ => ⟨a', hx, fun r hr => ?_, x25, x26, px⟩)
  exact ((KeepsL.toH kp) r hr).trans (kg r hr)

theorem heightC_runs (h G : Nat) (jo : BitVec 21) (o : BitVec 13) (B W N : Nat) (gc : CodeAt G (glue h))
    (jc : At (G + 6) (.JAL .x1 jo)) (jt : ip (G + 6) + signExtend21 jo = ip 260095)
    (lc : LoopCode 260095 12 127 o) (rc : At 260770 (.JALR .x0 .x1 0))
    (rt : (ip (G + 7) + signExtend12 0) &&& ~~~1#64 = ip (G + 7)) (Gb : G + 7 ≤ 262071)
    (hx27 : luiv h + signExtend12 (off (-32)) + wordAddress T0 = wordAddress (N - 128 * B))
    (st : MachineState) (a : AS) (hs : Sim st a) (pc : st.pc = ip G) (h25 : a.get .x25 = wordAddress W)
    (h26 : a.get .x26 = wordAddress N) (h5 : a.get .x5 = 0) (h11 : a.get .x11 = 64) (h13 : a.get .x13 = 0)
    (h9 : a.get .x9 = wordAddress T0) (hB : 0 < B) (hW : 256 * B ≤ W) (hW' : W + 8 ≤ 2 ^ 33)
    (hN : 128 * B ≤ N) (hN' : N + 4 ≤ 2 ^ 33) :
    Step st (6 + (1 + (B * 675 + 1))) (6 + (1 + (B * 3363 + 1))) (0 + (0 + (B * 384 + 0)))
      (heightC h jo o B st) (HPost a (W - 256 * B) (N - 128 * B) (G + 7)) := by
  refine (step_ops (glue h) st a G hs (glue_valid h a) rfl gc (by show G + 6 ≤ 262071; omega) pc).bind
    (fun u hu => ?_)
  obtain ⟨hsu, pcu⟩ := hu
  obtain ⟨gk, g27⟩ := glue_regs h a
  refine (step_jal u (arun a (glue h)) (G + 6) .x1 jo hsu jc (by omega) pcu).bind (fun u2 hu2 => ?_)
  obtain ⟨hs2, pc2⟩ := hu2
  set a2 := (arun a (glue h)).set .x1 (ip (G + 6 + 1)) with ha2
  have k2' : ∀ r : Reg, r ≠ .x1 → r ≠ .x27 → r ≠ .x28 → r ≠ .x29 → a2.get r = a.get r := by
    intro r n1 n27 n28 n29
    rw [ha2, AS.get_set, ite_eq_right (fun ⟨e, _⟩ => n1 e)]
    exact gk r n27 n28 n29
  have k2 : ∀ r : Reg, r ∉ hardRegs → a2.get r = a.get r := fun r hr =>
    k2' r (ne_of_not_mem hr (by decide)) (ne_of_not_mem hr (by decide)) (ne_of_not_mem hr (by decide))
      (ne_of_not_mem hr (by decide))
  have keep (r : Reg) (hr : r ∉ hardRegs) (v : Word) (e : a.get r = v) : a2.get r = v := (k2 r hr).trans e
  have a2x1 : a2.get .x1 = ip (G + 7) := by rw [ha2, AS.get_set]; simp
  have a2x27 : a2.get .x27 = wordAddress (N - 128 * B) := by
    rw [ha2, AS.get_set, ite_eq_right (by decide), g27, h9, hx27]
  have loop := loop_runs 260095 12 127 o lc B u2 a2 W N hB hs2 (pc2.trans jt)
    ((k2' _ (by decide) (by decide) (by decide) (by decide)).trans h25)
    ((k2' _ (by decide) (by decide) (by decide) (by decide)).trans h26) a2x27
    (keep _ (by decide) _ h5) (keep _ (by decide) _ h11) (keep _ (by decide) _ h13) hW hW' hN hN'
  refine (loop.bind (fun u3 hu3 => ?_))
  obtain ⟨a3, hs3, kp3, x25, x26, pc3⟩ := hu3
  refine (step_jalr u3 a3 260770 .x0 .x1 0 hs3 rc (by decide) pc3).mono (fun x ⟨hsx, pcx⟩ => ?_)
  have a3x1 : a3.get .x1 = ip (G + 7) :=
    (kp3 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a2x1
  refine ⟨a3.set .x0 (ip (260770 + 1)), hsx, fun r hr => ?_, ?_, ?_, by rw [pcx, a3x1, rt]⟩
  · rw [AS.get_set, ite_eq_right (fun ⟨_, h0⟩ => h0 rfl)]
    exact ((KeepsL.toH kp3) r hr).trans (k2 r hr)
  · rw [AS.get_set, ite_eq_right (fun ⟨_, h0⟩ => h0 rfl)]; exact x25
  · rw [AS.get_set, ite_eq_right (fun ⟨_, h0⟩ => h0 rfl)]; exact x26

/-! ### The eight heights and the exit -/

def jOf (G : Nat) : BitVec 21 := BitVec.ofInt 21 (4 * (260095 - (G + 6) : Int))

theorem lc9 : LoopCode 258595 3 2047 (BitVec.ofInt 13 (-(4 * 386))) :=
  ⟨by decide, fun j hj => nodes9 ⟨j, hj⟩, tail9, loop9, by decide, by decide +kernel⟩
theorem lc10 : LoopCode 258988 6 511 (BitVec.ofInt 13 (-(4 * 482))) :=
  ⟨by decide, fun j hj => nodes10 ⟨j, hj⟩, tail10, loop10, by decide, by decide +kernel⟩
theorem lc11 : LoopCode 259477 9 255 (BitVec.ofInt 13 (-(4 * 578))) :=
  ⟨by decide, fun j hj => nodes11 ⟨j, hj⟩, tail11, loop11, by decide, by decide +kernel⟩
theorem lc12 : LoopCode 260095 12 127 (BitVec.ofInt 13 (-(4 * 674))) :=
  ⟨by decide, fun j hj => nodes12 ⟨j, hj⟩, tail12, loop12, by decide, by decide +kernel⟩

def exitOps : List Instr := [.ADDI .x10 .x25 0, .ADDI .x12 .x26 0, .ADDI .x18 .x9 0]
def exitJ : Instr := .JAL .x0 (BitVec.ofInt 21 (4 * (51747 - 260094 : Int)))

theorem exit3 : CodeAt 260091 exitOps := by unfold CodeAt At; decide +kernel
theorem exitj : At 260094 exitJ := by unfold At; decide +kernel

def o9 : BitVec 13 := BitVec.ofInt 13 (-(4 * 386))
def o10 : BitVec 13 := BitVec.ofInt 13 (-(4 * 482))
def o11 : BitVec 13 := BitVec.ofInt 13 (-(4 * 578))
def o12 : BitVec 13 := BitVec.ofInt 13 (-(4 * 674))

/-- The hardened phase: heights 9..16 and the exit. -/
def hard (s : MachineState) : OracleComp World MachineState :=
  heightA 9 o9 1024 s >>= fun s => heightA 10 o10 512 s >>= fun s => heightA 11 o11 256 s >>= fun s =>
  heightC 12 (jOf 260056) o12 128 s >>= fun s => heightC 13 (jOf 260063) o12 64 s >>= fun s =>
  heightC 14 (jOf 260070) o12 32 s >>= fun s => heightC 15 (jOf 260077) o12 16 s >>= fun s =>
  heightC 16 (jOf 260084) o12 8 s >>= fun s =>
  pure (exitOps.foldl execInstrBr s) >>= fun s => pure (execInstrBr s exitJ)

/-- What the hardened phase leaves. -/
def HardPost (a : AS) (u : MachineState) : Prop :=
  ∃ a', Sim u a' ∧ (∀ r : Reg, r ∉ hardRegs → r ≠ .x18 → a'.get r = a.get r) ∧
    a'.get .x10 = wordAddress (T0 + 8 * 255) ∧ a'.get .x12 = wordAddress (T0 + 4 * 255) ∧
    a'.get .x18 = a.get .x9 ∧ u.pc = ip 51747

theorem hard_runs (st : MachineState) (a : AS) (hs : Sim st a) (pc : st.pc = ip 258589)
    (h25 : a.get .x25 = wordAddress (T0 + 8 * 65535)) (h26 : a.get .x26 = wordAddress (T0 + 4 * 65535))
    (h5 : a.get .x5 = 0) (h11 : a.get .x11 = 64) (h13 : a.get .x13 = 0) (h9 : a.get .x9 = wordAddress T0) :
    Step st 959270 3518246 365568 (hard st) (HardPost a) := by
  -- carry the height invariant: the registers below are unchanged
  have carry : ∀ {b b' : AS}, KeepsH b b' → b.get .x5 = 0 → b.get .x11 = 64 → b.get .x13 = 0 →
      b.get .x9 = wordAddress T0 →
      b'.get .x5 = 0 ∧ b'.get .x11 = 64 ∧ b'.get .x13 = 0 ∧ b'.get .x9 = wordAddress T0 :=
    fun kp e5 e11 e13 e9 => ⟨(kp _ (by decide)).trans e5, (kp _ (by decide)).trans e11,
      (kp _ (by decide)).trans e13, (kp _ (by decide)).trans e9⟩
  refine Step.congr (n := (6 + 1024 * (32 * (kOf 9 + 9) + 3)) + ((6 + 512 * (32 * (kOf 10 + 9) + 3)) +
      ((6 + 256 * (32 * (kOf 11 + 9) + 3)) + ((6 + (1 + (128 * 675 + 1))) + ((6 + (1 + (64 * 675 + 1))) +
      ((6 + (1 + (32 * 675 + 1))) + ((6 + (1 + (16 * 675 + 1))) + ((6 + (1 + (8 * 675 + 1))) + (3 + 1)))))))))
    (c := (6 + 1024 * (32 * (9 + 8 * kOf 9) + 3)) + ((6 + 512 * (32 * (9 + 8 * kOf 10) + 3)) +
      ((6 + 256 * (32 * (9 + 8 * kOf 11) + 3)) + ((6 + (1 + (128 * 3363 + 1))) + ((6 + (1 + (64 * 3363 + 1))) +
      ((6 + (1 + (32 * 3363 + 1))) + ((6 + (1 + (16 * 3363 + 1))) + ((6 + (1 + (8 * 3363 + 1))) + (3 + 1)))))))))
    (q := (0 + 1024 * (32 * kOf 9)) + ((0 + 512 * (32 * kOf 10)) + ((0 + 256 * (32 * kOf 11)) +
      ((0 + (0 + (128 * 384 + 0))) + ((0 + (0 + (64 * 384 + 0))) + ((0 + (0 + (32 * 384 + 0))) +
      ((0 + (0 + (16 * 384 + 0))) + ((0 + (0 + (8 * 384 + 0))) + (0 + 0)))))))))
    ?_ (by decide) (by decide) (by decide)
  refine (heightA_runs 9 258589 o9 1024 _ _ glue9 lc9 (by decide +kernel) st a hs pc h25 h26 h5 h11 h13 h9
    (by decide) (by decide) (by decide) (by decide) (by decide)).bind (fun s1 p1 => ?_)
  obtain ⟨b1, hs1, k1, x25, x26, pc1⟩ := p1
  obtain ⟨e5, e11, e13, e9⟩ := carry k1 h5 h11 h13 h9
  refine (heightA_runs 10 258982 o10 512 _ _ glue10 lc10 (by decide +kernel) s1 b1 hs1 pc1 x25 x26 e5 e11 e13
    e9 (by decide) (by decide) (by decide) (by decide) (by decide)).bind (fun s2 p2 => ?_)
  obtain ⟨b2, hs2, k2, x25, x26, pc2⟩ := p2
  obtain ⟨e5, e11, e13, e9⟩ := carry k2 e5 e11 e13 e9
  refine (heightA_runs 11 259471 o11 256 _ _ glue11 lc11 (by decide +kernel) s2 b2 hs2 pc2 x25 x26 e5 e11 e13
    e9 (by decide) (by decide) (by decide) (by decide) (by decide)).bind (fun s3 p3 => ?_)
  obtain ⟨b3, hs3, k3, x25, x26, pc3⟩ := p3
  obtain ⟨e5, e11, e13, e9⟩ := carry k3 e5 e11 e13 e9
  refine (heightC_runs 12 260056 (jOf 260056) o12 128 _ _ glue12 call12 (by decide +kernel) lc12 ret12
    (by decide +kernel) (by decide) (by decide +kernel) s3 b3 hs3 pc3 x25 x26 e5 e11 e13 e9
    (by decide) (by decide) (by decide) (by decide) (by decide)).bind (fun s4 p4 => ?_)
  obtain ⟨b4, hs4, k4, x25, x26, pc4⟩ := p4
  obtain ⟨e5, e11, e13, e9⟩ := carry k4 e5 e11 e13 e9
  refine (heightC_runs 13 260063 (jOf 260063) o12 64 _ _ glue13 call13 (by decide +kernel) lc12 ret12
    (by decide +kernel) (by decide) (by decide +kernel) s4 b4 hs4 pc4 x25 x26 e5 e11 e13 e9
    (by decide) (by decide) (by decide) (by decide) (by decide)).bind (fun s5 p5 => ?_)
  obtain ⟨b5, hs5, k5, x25, x26, pc5⟩ := p5
  obtain ⟨e5, e11, e13, e9⟩ := carry k5 e5 e11 e13 e9
  refine (heightC_runs 14 260070 (jOf 260070) o12 32 _ _ glue14 call14 (by decide +kernel) lc12 ret12
    (by decide +kernel) (by decide) (by decide +kernel) s5 b5 hs5 pc5 x25 x26 e5 e11 e13 e9
    (by decide) (by decide) (by decide) (by decide) (by decide)).bind (fun s6 p6 => ?_)
  obtain ⟨b6, hs6, k6, x25, x26, pc6⟩ := p6
  obtain ⟨e5, e11, e13, e9⟩ := carry k6 e5 e11 e13 e9
  refine (heightC_runs 15 260077 (jOf 260077) o12 16 _ _ glue15 call15 (by decide +kernel) lc12 ret12
    (by decide +kernel) (by decide) (by decide +kernel) s6 b6 hs6 pc6 x25 x26 e5 e11 e13 e9
    (by decide) (by decide) (by decide) (by decide) (by decide)).bind (fun s7 p7 => ?_)
  obtain ⟨b7, hs7, k7, x25, x26, pc7⟩ := p7
  obtain ⟨e5, e11, e13, e9⟩ := carry k7 e5 e11 e13 e9
  refine (heightC_runs 16 260084 (jOf 260084) o12 8 _ _ glue16 call16 (by decide +kernel) lc12 ret12
    (by decide +kernel) (by decide) (by decide +kernel) s7 b7 hs7 pc7 x25 x26 e5 e11 e13 e9
    (by decide) (by decide) (by decide) (by decide) (by decide)).bind (fun s8 p8 => ?_)
  obtain ⟨b8, hs8, k8, x25, x26, pc8⟩ := p8
  have kall : KeepsH a b8 := k1.trans (k2.trans (k3.trans (k4.trans (k5.trans (k6.trans (k7.trans k8))))))
  refine (step_ops exitOps s8 b8 260091 hs8 ⟨trivial, trivial, trivial, trivial⟩ rfl exit3 (by decide)
    pc8).bind (fun s9 p9 => ?_)
  obtain ⟨hs9, pc9⟩ := p9
  refine (step_jal s9 (arun b8 exitOps) 260094 .x0 _ hs9 exitj (by decide) pc9).mono (fun x ⟨hsx, pcx⟩ => ?_)
  have g : ∀ r : Reg, ((arun b8 exitOps).set .x0 (ip (260094 + 1))).get r =
      if r = .x18 then b8.get .x9 else if r = .x12 then b8.get .x26 else if r = .x10 then b8.get .x25
      else b8.get r := by
    intro r
    rw [AS.get_set, ite_eq_right (fun ⟨_, h0⟩ => h0 rfl)]
    simp only [arun, exitOps, List.foldl_cons, List.foldl_nil, astep, AS.get_set, se_c0]
    by_cases r18 : r = .x18
    · subst r18; simp
    · by_cases r12 : r = .x12
      · subst r12; simp
      · by_cases r10 : r = .x10
        · subst r10; simp
        · simp [r18, r12, r10]
  refine ⟨_, hsx, fun r hr n18 => ?_, ?_, ?_, ?_, ?_⟩
  · have n12 : r ≠ .x12 := by rintro rfl; exact hr (by decide)
    have n10 : r ≠ .x10 := by rintro rfl; exact hr (by decide)
    rw [g, ite_eq_right n18, ite_eq_right n12, ite_eq_right n10]
    exact kall r hr
  · rw [g, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; exact x25
  · rw [g, ite_eq_right (by decide), ite_eq_left rfl]; exact x26
  · rw [g, ite_eq_left rfl]; exact (kall _ (by decide))
  · rw [pcx]; decide +kernel

end CommitGolfCandidate.C9
