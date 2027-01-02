import CommitGolfCandidate.C20P.Edge

/-! # C20-P. One DFS edge keeps the invariant. -/
namespace C20P
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem halfword_congr {s t : MachineState} (h : t.mem = s.mem) (a : Word) :
    t.getHalfword a = s.getHalfword a := by
  unfold MachineState.getHalfword MachineState.getMem; rw [h]
theorem byte_congr {s t : MachineState} (h : t.mem = s.mem) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte MachineState.getMem; rw [h]

theorem hw_set_other (s : MachineState) {a y : Nat} (v : BitVec 16) (al : a % 2 = 0) (ay : y % 2 = 0)
    (ha : a + 2 ≤ W64) (hy : y + 2 ≤ W64) (ne : y ≠ a) :
    ((s.setHalfword (bv a) v).getHalfword (bv y)).toNat = (s.getHalfword (bv y)).toNat := by
  rw [getHalfword_bytes _ ay hy, getHalfword_bytes _ ay hy,
    byte_setHalfword _ _ al ha (by omega), byte_setHalfword _ _ al ha (by omega)]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem hw_set_same (s : MachineState) {a : Nat} (c : Nat) (hc : c < 65536) (al : a % 2 = 0)
    (ha : a + 2 ≤ W64) :
    ((s.setHalfword (bv a) (BitVec.ofNat 16 c)).getHalfword (bv a)).toNat = c := by
  rw [getHalfword_bytes _ al ha, byte_setHalfword _ _ al ha (by omega),
    byte_setHalfword _ _ al ha (by omega)]
  rw [if_pos rfl, if_neg (by omega), if_pos rfl]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem edge_step {o : Oracle} {M s : MachineState} {P f g : Nat} {L : List Nat} {p c k : Nat}
    (pc : At P s) (code : covers P (edgeCode (p, c, k)) = true) (h : DInv M f g L s)
    (hp : p < 1024) (hc : c < 1024) (hf : f < 1000)
    (bp : Bit (flagOf M p)) (bc : Bit (flagOf M c)) (hk2 : k = 2 ↔ 256 ≤ c) :
    ∃ t, Reach o s t [] ∧ At (P + (edgeCode (p, c, k)).length) t ∧
      DInv M (f + emit M p c) (g + if k = 1 then emit M p c else 0)
        (L ++ if emit M p c = 1 then [c] else []) t := by
  have fl : ∀ n, n < 1024 → flagOf s n = flagOf M n := fun n hn =>
    h.frame _ (by omega) (Or.inl (by omega))
  have ee : emit s p c = emit M p c := by unfold emit; rw [fl p hp, fl c hc]
  have bp' : Bit (flagOf s p) := by rw [fl p hp]; exact bp
  have bc' : Bit (flagOf s c) := by rw [fl c hc]; exact bc
  obtain ⟨y1, y26, yk, ym⟩ := head_run s (g := g) hp hc h.x21 h.x26 (by omega) bp' bc'
  rw [ee] at y1 y26
  set t1 := seq s (edgeHead p c) with ht1
  have b1 := emit_le M p c
  obtain ⟨ok2, m2, r21, r6, rk⟩ := rest_run t1 k (emit M p c) f g b1 y1
    ((yk .x6 (by decide) (by decide) (by decide)).trans h.x6)
    ((yk .x21 (by decide) (by decide) (by decide)).trans h.x21)
  have ok : linearOK s (edgeCode (p, c, k)) :=
    linear_app (head_ok s hp hc f h.x21 (by omega)) ok2
  obtain ⟨run, at'⟩ := straight (o := o) pc code ok
  have eqs : seq s (edgeCode (p, c, k)) = seq t1 (edgeMid k ++ edgeTail) := by
    simp only [edgeCode, seq_append, ht1]
  rw [eqs] at run at'
  set t := seq t1 (edgeMid k ++ edgeTail) with ht
  have mem : t.mem = (s.setHalfword (bv (8192 + 2 * f)) (BitVec.ofNat 16 c)).mem := m2.trans ym
  have r27 := rest_x27 t1 k (emit M p c) (lcnt L) y1
    ((yk .x27 (by decide) (by decide) (by decide)).trans h.x27)
  refine ⟨t, run, at', ⟨?_, ?_, r6, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [r21]
  · rw [rk .x26 (by decide) (by decide) (by decide) (by decide), y26]
  · rw [List.length_append, h.len]; unfold emit; split <;> simp
  · intro u hu
    rw [halfword_congr mem]
    by_cases hu' : u < f
    · rw [hw_set_other _ _ (by omega) (by omega) (by omega) (by omega) (by omega), ← h.ids u hu',
        List.getElem?_append_left (by rw [h.len]; exact hu')]
    · have uf : u = f := by have := emit_le M p c; omega
      subst uf
      have e1 : emit M p c = 1 := by omega
      rw [hw_set_same _ c (by omega) (by omega) (by omega), e1, if_pos rfl,
        List.getElem?_append_right (by rw [h.len]), h.len, Nat.sub_self]
      rfl
  · intro y hy hr
    rw [byte_congr mem, byte_setHalfword _ _ (by omega) (by omega) hy, if_neg (by omega),
      if_neg (by omega)]
    exact h.frame y hy hr
  · intro r h1 h2 h6 h21 h26 h27
    rw [rk r h1 h6 h21 h27, yk r h1 h2 h26]
    exact h.keep r h1 h2 h6 h21 h26 h27

  · rw [r27]
    congr 1
    unfold lcnt
    rw [List.filter_append, List.length_append]
    have le := emit_le M p c
    by_cases e1 : emit M p c = 1
    · rw [e1]; by_cases kk : k = 2
      · simp [kk, hk2.mp kk]
      · have : ¬ 256 ≤ c := fun h => kk (hk2.mpr h)
        simp [kk, this]
    · have e0 : emit M p c = 0 := by omega
      simp [e0]

end C20P
