import CommitGolfCandidate.C7Tac

/-! # C7: the split-codec bit reader

`bitRead r` (18 words) reads the next `r` bits of the bit stream into `t3` and stores them as the
top word of the sibling at `ra`: a fast path when the buffer `s7` holds at least `r` bits (`s8`),
otherwise a slow path that loads the next stream word at `s6`. Whatever the stream holds, and
whatever the buffer state, the stored word is below `2^r`; if the stream load faults, the machine
dies. -/

namespace CommitGolfCandidate.C7
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling

set_option autoImplicit false

def bitFast (r : Nat) : List Instr :=
  [.SLLI .x28 .x23 (BitVec.ofNat 6 (64 - r)), .SRLI .x28 .x28 (BitVec.ofNat 6 (64 - r)), .SRLI .x23 .x23 (BitVec.ofNat 6 r),
   .ADDI .x24 .x24 (BitVec.ofNat 12 (4096 - r))]

def bitSlow (r : Nat) : List Instr :=
  [.LD .x30 .x22 0#12, .ADDI .x22 .x22 8#12, .SLL .x29 .x30 .x24, .OR .x28 .x23 .x29,
   .SLLI .x28 .x28 (BitVec.ofNat 6 (64 - r)), .SRLI .x28 .x28 (BitVec.ofNat 6 (64 - r)), .SUB .x29 .x31 .x24,
   .SRL .x23 .x30 .x29, .ADDI .x24 .x24 64#12, .SUB .x24 .x24 .x31, .SD .x1 .x28 24#12]

def bitRead (r : Nat) : List Instr :=
  [.ADDI .x31 .x0 (BitVec.ofNat 12 r), .BLTU .x24 .x31 24#13] ++ bitFast r ++ [.JAL .x0 44#21] ++ bitSlow r

theorem bitRead_length (r : Nat) : (bitRead r).length = 18 := rfl

theorem shl_shr_lt (x : Word) {n : Nat} (hn : n ≤ 64) : ((x <<< n) >>> n).toNat < 2 ^ (64 - n) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show n + (64 - n) = 64 by omega]
  exact Nat.mod_lt _ (by positivity)

theorem bitread_frame (g : Reg) (hg : g ∉ [Reg.x22, .x23, .x24, .x28, .x29, .x30, .x31]) (ops : List Instr)
    (hops : ∀ d ∈ Dsts ops, d ∈ [Reg.x22, .x23, .x24, .x28, .x29, .x30, .x31]) : g ∉ Dsts ops :=
  fun h => hg (hops g h)

/-- **The bit reader.** From `ra = 8D`, the machine dies or reaches the word after the reader
with memory `writeWord m (D+3) t` for some `t < 2^r`, only `s6 s7 s8 t3 t4 t5 t6` changed. -/
theorem bitread (oracle : Oracle) {k r : Nat} (hc : CodeAt k (bitRead r)) (hk : k + 18 ≤ 5830) (hr1 : 1 ≤ r)
    (hr2 : r ≤ 63) {st : MachineState} {a : AS} {rows : List PublicRow} (hs : Sim st a)
    (hpc : st.pc.toNat = 4096 + 4 * k) {D : Nat} (hD : a.get .x1 = BitVec.ofNat 64 (8 * D)) (hD2 : D + 4 ≤ 2 ^ 33)
    {R : Cfg → Prop}
    (hR : ∀ (st' : MachineState) (a' : AS) (t : Word), Sim st' a' → st'.pc.toNat = 4096 + 4 * (k + 18) →
      t.toNat < 2 ^ r → a'.m = writeWord a.m (D + 3) t →
      (∀ g, g ∉ [Reg.x22, .x23, .x24, .x28, .x29, .x30, .x31] → a'.get g = a.get g) → R (st', rows)) :
    Reach oracle (st, rows) R := by
  have c0 : CodeAt k [.ADDI .x31 .x0 (BitVec.ofNat 12 r)] := hc.left.left.left.left
  have c1 : C6.prog.getD (k + 1) .ECALL = .BLTU .x24 .x31 24#13 := (hc.left.left.left.right (xs := [_])).head
  have cF : CodeAt (k + 2) (bitFast r) := hc.left.left.right
  have cJ : C6.prog.getD (k + 6) .ECALL = .JAL .x0 44#21 := hc.left.right.head
  have cS : CodeAt (k + 7) (bitSlow r) := hc.right
  have cSD : CodeAt (k + 17) [.SD .x1 .x28 24#12] := cS.right (xs := (bitSlow r).take 10) (ys := [.SD .x1 .x28 24#12])
  have e33 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  have hsh : (64 - r) % 64 = 64 - r := Nat.mod_eq_of_lt (by omega)
  have hrr : 2 ^ (64 - (64 - r)) = 2 ^ r := by rw [show 64 - (64 - r) = r by omega]
  have fr : ∀ (ops : List Instr), (∀ d ∈ Dsts ops, d ∈ [Reg.x22, .x23, .x24, .x28, .x29, .x30, .x31]) →
      ∀ (b : AS) g, g ∉ [Reg.x22, .x23, .x24, .x28, .x29, .x30, .x31] → (arun b ops).get g = b.get g :=
    fun ops hops b g hg => arun_get_of_not_mem ops b g (bitread_frame g hg ops hops)
  refine reach_arun_then oracle hs hpc rfl c0 (by show k + 1 ≤ 5830; omega) ?_
  intro st1 hs1 hpc1
  have hpc1' : st1.pc.toNat = 4096 + 4 * (k + 1) := hpc1
  have hd := dstep_bltu oracle (rows := rows) hs1 hpc1' (by omega) c1
  refine reach_br oracle hd hs1 (fun _ => ?_) (fun _ => ?_)
  · -- slow path: load the next stream word
    have hpc2 : (st1.setPC (st1.pc + signExtend13 24#13)).pc.toNat = 4096 + 4 * (k + 7) := by
      rw [pc_setPC]; exact (pc_fwd hpc1' (d := 6) (by decide) (by omega)).trans (by omega)
    refine reach_arun oracle (sim_setPC hs1 _) hpc2 rfl cS (by show k + 7 + 11 ≤ 5830; omega)
      (by show 0 < 11; omega) ?_
    intro st2 hs2 hpc2'
    refine hR st2 _ ((arun (arun a [.ADDI .x31 .x0 (BitVec.ofNat 12 r)]) (bitSlow r)).get .x28) hs2
      (hpc2'.trans (by show 4096 + 4 * (k + 7 + 11) = 4096 + 4 * (k + 18); omega)) ?_ ?_ ?_
    · simp (disch := decide) only [bitSlow, arun_cons, arun_nil, astep, AS.get_st8, AS.get_set_ne, AS.get_set_self,
        BitVec.toNat_ofNat, Nat.reducePow, hsh]
      rw [← hrr]
      exact shl_shr_lt _ (by omega)
    · simp (disch := first | decide | omega) only [bitSlow, arun_cons, arun_nil, astep, AS.m_set, AS.m_st8, ea,
        AS.get_set_ne, AS.get_set_self, AS.get_st8, hD, signExtend12, BitVec.reduceSignExtend, BitVec.ofNat_add_ofNat,
        ofNat_toNat_lt, Nat.mul_add_div, Nat.reduceDiv]
    · intro g hg
      rw [fr _ (by simp [Dsts, dst, bitSlow]) _ g hg, fr _ (by simp [Dsts, dst]) _ g hg]
  · -- fast path: the buffer holds enough bits
    have hpc2 : (st1.setPC (st1.pc + 4)).pc.toNat = 4096 + 4 * (k + 2) := by
      rw [pc_setPC]; exact pc_next hpc1' (by omega)
    refine reach_arun_then oracle (sim_setPC hs1 _) hpc2 rfl cF (by show k + 2 + 4 ≤ 5830; omega) ?_
    intro st2 hs2 hpc2'
    have hpc3 : st2.pc.toNat = 4096 + 4 * (k + 6) := hpc2'.trans (by show 4096 + 4 * (k + 2 + 4) = _; omega)
    have hd2 := dstep_jal oracle (rows := rows) hpc3 (by omega) cJ
    refine Reach.step hd2 ?_
    have hpc4 : (st2.setPC (st2.pc + signExtend21 44#21)).pc.toNat = 4096 + 4 * (k + 17) := by
      rw [pc_setPC]; exact (pc_fwd hpc3 (d := 11) (by decide) (by omega)).trans (by omega)
    refine reach_arun oracle (sim_setPC hs2 _) hpc4 rfl cSD (by show k + 17 + 1 ≤ 5830; omega)
      (by show 0 < 1; omega) ?_
    intro st3 hs3 hpc3'
    refine hR st3 _ ((arun (arun a [.ADDI .x31 .x0 (BitVec.ofNat 12 r)]) (bitFast r)).get .x28) hs3
      (hpc3'.trans (by show 4096 + 4 * (k + 17 + 1) = 4096 + 4 * (k + 18); omega)) ?_ ?_ ?_
    · simp (disch := decide) only [bitFast, arun_cons, arun_nil, astep, AS.get_set_ne, AS.get_set_self,
        BitVec.toNat_ofNat, Nat.reducePow, hsh]
      rw [← hrr]
      exact shl_shr_lt _ (by omega)
    · simp (disch := first | decide | omega) only [bitFast, arun_cons, arun_nil, astep, AS.m_set, AS.m_st8, ea,
        AS.get_set_ne, AS.get_set_self, hD, signExtend12, BitVec.reduceSignExtend, BitVec.ofNat_add_ofNat,
        ofNat_toNat_lt, Nat.mul_add_div, Nat.reduceDiv]
    · intro g hg
      rw [fr [.SD .x1 .x28 24#12] (by simp [Dsts, dst]) _ g hg, fr _ (by simp [Dsts, dst, bitFast]) _ g hg,
        fr _ (by simp [Dsts, dst]) _ g hg]

end CommitGolfCandidate.C7
