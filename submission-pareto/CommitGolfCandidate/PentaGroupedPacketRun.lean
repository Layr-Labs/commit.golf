import CommitGolfCandidate.PentaGroupedPacket

/-! Straight-line validity (`walk`) for every loop-body packet (`i < 16777215`) and the
trailing packet (`i = 16777215`). -/
namespace TwoPermutationPrototype.PentaGrouped
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp CommitGolfCandidate
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Quad.Commit
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def walk (post : MachineState → Prop) : List Action → MachineState → Prop
  | [], s => post s
  | a :: rest, s => a.valid s ∧
      match a with
      | .slot _ target => walk post rest (putReg s .x12 (wordAddress target))
      | .offset rd _ _ target | .add rd _ _ target | .sub rd _ _ target =>
          walk post rest (putReg s rd (wordAddress target))
      | .load rd _ _ addr => walk post rest (putReg s rd (memoryView s addr))
      | .store _ value _ addr => walk post rest (putWord s addr (s.getReg value))
      | .perm _ dst => ∀ y : BitVec 1600, walk post rest (writeBits s (wordAddress dst) y)

theorem walk_post (post : MachineState → Prop) (ops : List Action) (s : MachineState)
    (h : walk post ops s) : validOps ops s ∧ ∀ t ∈ support (runOps ops s), post t := by
  induction ops generalizing s with
  | nil =>
    refine ⟨trivial, ?_⟩
    simpa only [runOps, support_pure, Set.mem_singleton_iff, forall_eq] using (show post s from h)
  | cons a rest ih =>
    have restOk : ∀ t ∈ support (a.run s), walk post rest t := by
      cases a <;> simp only [Action.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, forall_eq]
      all_goals first | exact h.2 | intro t hit; obtain ⟨y, _, rfl⟩ := hit; exact h.2 y
    exact ⟨⟨h.1, fun t hit => (ih t (restOk t hit)).1⟩, fun t hit => by
      rw [runOps, mem_support_bind_iff] at hit
      obtain ⟨st, prior, tail⟩ := hit
      exact (ih st (restOk st prior)).2 t tail⟩

theorem ops_pc (ops : List Action) (s t : MachineState) (hit : t ∈ support (runOps ops s)) :
    t.pc = s.pc + BitVec.ofNat 64 (4 * ops.length) := by
  induction ops generalizing s with
  | nil => simp only [runOps, support_pure, Set.mem_singleton_iff] at hit; subst t; simp
  | cons a rest ih =>
    rw [runOps, mem_support_bind_iff] at hit
    obtain ⟨st, one, tail⟩ := hit
    rw [ih st tail, action_pc a s st one, List.length_cons, Nat.mul_add]
    rw [BitVec.ofNat_add, show BitVec.ofNat 64 (4 * 1) = 4#64 from rfl,
      BitVec.add_comm (BitVec.ofNat 64 (4 * rest.length)), BitVec.add_assoc]; rfl

def finish (s t : MachineState) (i : Nat) : Prop :=
  t.getReg .x10 = wordAddress (entryWord (i + 1)) ∧ t.getReg .x20 = wordAddress (cursor (i + 1)) ∧
  t.getReg .x24 = wordAddress keyWord ∧
  t.getReg .x5 = 0 ∧ t.getReg .x11 = 200 ∧ t.getReg .x13 = 1 ∧
  t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧ t.getReg .x28 = s.getReg .x28 ∧ Pinned t ∧ t.getReg .x21 = 6256

def trailingFinish (s t : MachineState) : Prop :=
  t.getReg .x12 = wordAddress (leafWord 16777215) ∧
  t.getReg .x5 = 0 ∧ t.getReg .x11 = 200 ∧ t.getReg .x13 = 1 ∧
  t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9

private theorem word_getReg (s : MachineState) (addr : Nat) (v : Word) (reg : Reg) :
    (putWord s addr v).getReg reg = s.getReg reg := by cases reg <;> rfl

private theorem offset_getReg (s : MachineState) (rd : Reg) (value : Word) (reg : Reg) :
    (putReg s rd value).getReg reg = if rd = reg ∧ reg ≠ .x0 then value else s.getReg reg := by
  simp only [putReg, MachineState.getReg_setPC]
  cases rd <;> cases reg <;> rfl

private theorem pins_reg (rd : Reg) (safe : ∀ j : Fin 15, rd ≠ (pin j).1)
    (s : MachineState) (v : Word) : Pinned (putReg s rd v) ↔ Pinned s := by
  unfold Pinned
  apply forall_congr'
  intro j
  rw [offset_getReg, if_neg (fun h => safe j h.1)]

@[local simp] private theorem pins_store (s : MachineState) (a : Nat) (v : Word) :
    Pinned (putWord s a v) ↔ Pinned s := by simp only [Pinned, word_getReg]

@[local simp] private theorem pins_reply (s : MachineState) (a : Word) (v : BitVec 1600) :
    Pinned (writeBits s a v) ↔ Pinned s := by simp only [Pinned, writeBits_register]

@[local simp] private theorem pins_reg10 (s : MachineState) (v : Word) :
    Pinned (putReg s .x10 v) ↔ Pinned s := pins_reg .x10 (by decide) s v

@[local simp] private theorem pins_reg12 (s : MachineState) (v : Word) :
    Pinned (putReg s .x12 v) ↔ Pinned s := pins_reg .x12 (by decide) s v

@[local simp] private theorem pins_reg14 (s : MachineState) (v : Word) :
    Pinned (putReg s .x14 v) ↔ Pinned s := pins_reg .x14 (by decide) s v

@[local simp] private theorem pins_reg15 (s : MachineState) (v : Word) :
    Pinned (putReg s .x15 v) ↔ Pinned s := pins_reg .x15 (by decide) s v

@[local simp] private theorem pins_reg20 (s : MachineState) (v : Word) :
    Pinned (putReg s .x20 v) ↔ Pinned s := pins_reg .x20 (by decide) s v

@[local simp] private theorem pins_reg31 (s : MachineState) (v : Word) :
    Pinned (putReg s .x31 v) ↔ Pinned s := pins_reg .x31 (by decide) s v

attribute [local irreducible] wordAddress msgWord entryWord cursor genWord sourceWord keyWord leafWord writeBits

theorem packet_walk (s : MachineState) (i : Nat) (limit : i < 16777215) (r : PacketRegs s i) :
    walk (fun t => finish s t i) (plan i) s := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5⟩ := packet_addrs i
  have h0 := heap_address i
  have boundM : msgWord i + 64 ≤ 2^33 := by unfold msgWord; omega
  have boundQ : leafWord i + 25 ≤ 2^33 := by unfold leafWord groupWord; omega
  have boundSource : sourceWord i + 2 ≤ 2^33 := by unfold sourceWord genWord msgWord rank; omega
  have boundGen : genWord i + 25 ≤ 2^33 := by unfold genWord msgWord rank; omega
  have ctrRoom : keyWord + 25 ≤ 2^33 := by unfold keyWord saltWord; decide
  have z : signExtend12 0#12 = 0#64 := rfl
  have x3val : s.getReg .x3 = 2912#64 := by simpa [pin] using r.pins ⟨3, by decide⟩
  obtain ⟨e0, eMid, e10⟩ := entryWord_next i
  have rbc := rebase_cursor i
  change wordAddress (msgWord i + 7) + signExtend12 3840#12 = _ at a0
  change wordAddress (msgWord i + 7) + signExtend12 200#12 = _ at a1
  change wordAddress (msgWord i + 32) + signExtend12 4064#12 = _ at a2
  change wordAddress (msgWord i + 28) + signExtend12 4000#12 = _ at a4
  change wordAddress (msgWord i + 16) + signExtend12 3912#12 = _ at a5
  change wordAddress (msgWord i - 7) + signExtend12 16#12 = _ at a6
  change wordAddress (msgWord i - 7) + signExtend12 368#12 = _ at a7
  change wordAddress (msgWord i) + signExtend12 4064#12 = _ at b0
  change wordAddress (msgWord i) + signExtend12 56#12 = _ at b1
  change wordAddress (msgWord i + 7) + signExtend12 8#12 = _ at b2
  change wordAddress (msgWord i + 7) + signExtend12 16#12 = _ at b3
  change wordAddress (msgWord i + 7) + signExtend12 200#12 = _ at b4
  change wordAddress (msgWord i + 7) + signExtend12 256#12 = _ at b5
  by_cases r0 : rank i = 0
  · have ent : entryWord i = msgWord i + 7 := by unfold entryWord; rw [if_pos (by omega)]
    have ent1 : entryWord (i + 1) = msgWord (i + 1) + 7 := e0 r0
    have x10 := r.msg; rw [ent] at x10
    rw [← ent1] at a7
    by_cases kd : keyed (i % 3740) = true <;> by_cases shift : rebase (i % 3740)
    all_goals simp [plan, within_rank, within_period, r0, kd, shift, walk, finish, Action.valid, offset_getReg,
      word_getReg, writeBits_register, x10, x3val, r.heap, r.counter, r.selector, r.size, r.primitive, r.pins, r.stride, h0]
    all_goals simp only [a0, a1, a2, a3, a4, a5, a6, a7, z, BitVec.add_zero, true_and, and_true]
    all_goals try rw [rbc shift]
    all_goals try rw [no_rebase_cursor i shift]
    all_goals repeat' apply And.intro
    all_goals first | omega | rfl
  · by_cases r1 : rank i = 1
    · have ent : entryWord i = msgWord i + 7 := by unfold entryWord; rw [if_pos (by omega)]
      have ent1 : entryWord (i + 1) = msgWord (i + 1) := eMid r0 (by omega)
      have x10 := r.msg; rw [ent] at x10
      rw [← ent1] at b4
      by_cases shift : rebase (i % 3740)
      all_goals simp [plan, within_rank, within_period, r0, r1, shift, walk, finish, Action.valid, offset_getReg,
        word_getReg, writeBits_register, x10, r.heap, r.counter, r.selector, r.size, r.primitive, r.pins, r.stride, h0]
      all_goals simp only [b3, b4, z, BitVec.add_zero, true_and, and_true]
      all_goals try rw [rbc shift]
      all_goals try rw [no_rebase_cursor i shift]
      all_goals repeat' apply And.intro
      all_goals first | omega | rfl
    · have ent : entryWord i = msgWord i := by unfold entryWord; rw [if_neg (by omega)]
      have x10 := r.msg; rw [ent] at x10
      by_cases near : rank i ≤ 8
      · have ent1 : entryWord (i + 1) = msgWord (i + 1) := eMid r0 (by omega)
        rw [← ent1] at b4
        have src0 : wordAddress (msgWord i + 7) + signExtend12 (sourceImm (i % 3740)) = wordAddress (sourceWord i) := by
          simpa using src_address i 0 (by omega) near
        have src1 : wordAddress (msgWord i + 7) + signExtend12 (sourceImm (i % 3740) + 8#12) = wordAddress (sourceWord i + 1) :=
          src_address i 1 (by omega) near
        by_cases r8 : rank i = 8
        · obtain ⟨p0, p1⟩ := rank8_preload_addrs i r8
          change wordAddress (msgWord i + 7) + signExtend12 2264#12 = _ at p0
          change wordAddress (msgWord i + 7) + signExtend12 2272#12 = _ at p1
          by_cases shift : rebase (i % 3740)
          all_goals simp [plan, within_rank, within_period, r0, r1, near, r8, show ¬rank i = 10 by omega, shift, walk, finish, Action.valid, offset_getReg,
            word_getReg, writeBits_register, x10, r.heap, r.counter, r.selector, r.size, r.primitive, r.pins, r.stride, h0]
          all_goals simp only [b0, b1, b2, b3, b4, src0, src1, p0, p1, z, BitVec.add_zero, true_and, and_true]
          all_goals try rw [rbc shift]
          all_goals try rw [no_rebase_cursor i shift]
          all_goals repeat' apply And.intro
          all_goals first | omega | rfl
        · by_cases shift : rebase (i % 3740)
          all_goals simp [plan, within_rank, within_period, r0, r1, near, r8, show ¬rank i = 10 by omega, shift, walk, finish, Action.valid, offset_getReg,
            word_getReg, writeBits_register, x10, r.heap, r.counter, r.selector, r.size, r.primitive, r.pins, r.stride, h0]
          all_goals simp only [b0, b1, b2, b3, b4, src0, src1, z, BitVec.add_zero, true_and, and_true]
          all_goals try rw [rbc shift]
          all_goals try rw [no_rebase_cursor i shift]
          all_goals repeat' apply And.intro
          all_goals first | omega | rfl
      · by_cases r9 : rank i = 9
        · have ent1 : entryWord (i + 1) = msgWord (i + 1) := eMid r0 (by omega)
          rw [← ent1] at b4
          obtain ⟨q0, q1⟩ := rank9_src_addrs i r9
          change wordAddress (msgWord i - 4) + signExtend12 2080#12 = _ at q0
          change wordAddress (msgWord i - 4) + signExtend12 2088#12 = _ at q1
          by_cases shift : rebase (i % 3740)
          all_goals simp [plan, within_rank, within_period, r0, r1, near, r9, show ¬rank i = 10 by omega, shift, walk, finish, Action.valid, offset_getReg,
            word_getReg, writeBits_register, x10, r.heap, r.counter, r.selector, r.size, r.primitive, r.pins, r.stride, h0]
          all_goals simp only [b0, b1, b2, b3, b4, q0, q1, z, BitVec.add_zero, true_and, and_true]
          all_goals try rw [rbc shift]
          all_goals try rw [no_rebase_cursor i shift]
          all_goals repeat' apply And.intro
          all_goals first | omega | rfl
        · have r10 : rank i = 10 := by have := rank_lt i; omega
          have ent1 : entryWord (i + 1) = msgWord (i + 1) + 7 := e10 r10
          rw [← ent1] at b5
          by_cases shift : rebase (i % 3740)
          all_goals simp [plan, within_rank, within_period, r0, r1, near, r9, r10, shift, walk, finish, Action.valid, offset_getReg,
            word_getReg, writeBits_register, x10, r.heap, r.counter, r.selector, r.size, r.primitive, r.pins, r.stride, h0]
          all_goals simp only [b0, b1, b2, b3, b5, z, BitVec.add_zero, true_and, and_true]
          all_goals try rw [rbc shift]
          all_goals try rw [no_rebase_cursor i shift]
          all_goals repeat' apply And.intro
          all_goals first | omega | rfl

theorem trailing_walk (s : MachineState) (r : PacketRegs s 16777215) :
    walk (fun t => trailingFinish s t) trailingPlan s := by
  obtain ⟨_, _, _, _, _, _, _, _, b0, b1, b2, b3, b4, _⟩ := packet_addrs 16777215
  have h0 : wordAddress (cursor 16777215) + destinationDelta 3315 = wordAddress (leafWord 16777215) :=
    heap_address 16777215
  have ent : entryWord 16777215 = msgWord 16777215 := by
    unfold entryWord rank; simp [show ¬(16777215 % 3740 % 11 ≤ 1) by decide]
  have x10 := r.msg; rw [ent] at x10
  have boundM : msgWord 16777215 + 32 ≤ 2^33 := by unfold msgWord; decide
  have boundQ : leafWord 16777215 + 25 ≤ 2^33 := by unfold leafWord groupWord; decide
  have boundSource : sourceWord 16777215 + 2 ≤ 2^33 := by unfold sourceWord genWord msgWord rank; decide
  have src0 : wordAddress (msgWord 16777215 + 7) + signExtend12 (sourceImm 3315) = wordAddress (sourceWord 16777215) := by
    simpa using src_address 16777215 0 (by decide) (by decide)
  have src1 : wordAddress (msgWord 16777215 + 7) + signExtend12 (sourceImm 3315 + 8#12) =
      wordAddress (sourceWord 16777215 + 1) := src_address 16777215 1 (by decide) (by decide)
  have z : signExtend12 0#12 = 0#64 := rfl
  change wordAddress (msgWord 16777215) + signExtend12 4064#12 = _ at b0
  change wordAddress (msgWord 16777215) + signExtend12 56#12 = _ at b1
  change wordAddress (msgWord 16777215 + 7) + signExtend12 8#12 = _ at b2
  change wordAddress (msgWord 16777215 + 7) + signExtend12 16#12 = _ at b3
  change wordAddress (msgWord 16777215 + 7) + signExtend12 200#12 = _ at b4
  simp [trailingPlan, walk, trailingFinish, Action.valid, offset_getReg, word_getReg, writeBits_register,
    x10, r.heap, r.counter, r.selector, r.size, r.primitive, r.pins, h0, b0, b1, b2, b3, b4, src0, src1, z]
  repeat' apply And.intro
  all_goals first | omega | rfl

end TwoPermutationPrototype.PentaGrouped
