import CommitGolfCandidate.C19B.Safe

/-! Compose local transfer certificates to a bound valid for every supported run. -/
namespace C19B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


def Keeps (b : Block) (s n : MachineState) : Prop :=
  ∀ r ∈ b.keep, n.getReg r = s.getReg r

theorem tagSB {i : Instr} (h : isByte i = true) : ∃ a b c, i = .SB a b c := by
  unfold isByte at h
  split at h
  · exact ⟨_,_,_,rfl⟩
  contradiction

theorem tagCall {i : Instr} (h : isCall i = true) : i = .ECALL := by
  unfold isCall at h
  split at h
  · rfl
  contradiction

theorem cnt_byte_safe (s : MachineState) (x : Word) (v : BitVec 8) {t : Nat} (ht : t ≤ 511)
    (out : 1536 ≤ x.toNat ∨ x.toNat + 1 ≤ 1024) :
    cnt (s.setByte x v) t = cnt s t := by
  unfold cnt flags
  congr 1
  apply Finset.filter_congr
  intro j hj
  have le := Finset.mem_Icc.mp hj
  have g := getByte_setByte s (word_lt x) (m := 1024+j) (by omega) v
  have ne : x.toNat ≠ 1024+j := by omega
  simp only [mb, BitVec.ofNat_toNat, BitVec.setWidth_eq, ne, ↓reduceIte] at g ⊢
  rw [g]

theorem transfer {b : Block} {p : Nat} {s n : MachineState} {i : Instr} {fee t : Nat}
    (hp : At p s) (small : p < 14344) (hs : Holds (b.pre p) s) (ok : row b p = true)
    (hi : instr p = some i) (step : Move s i n fee) (ht : t ≤ 511) :
    ∃ (q : Nat × AState) (d : Nat), edge b p d q = true ∧ At q.1 n ∧
      Holds q.2 n ∧ Keeps b s n ∧ cnt n t + fee ≤ cnt s t + d := by
  have low : 4096 + 4 * p + 4 < 18446744073709551616 := by omega
  simp only [row,hi] at ok
  cases step with
  | pub arg answer tag query =>
    simp only [isCall, ↓reduceIte, Bool.and_eq_true] at ok
    obtain ⟨pc,h,regs',fr⟩ := ecall_sound hp low hs ok.1 arg answer
    exact ⟨_,1,ok.2,pc,h,fun r _ => regs' r,by rw [cnt_eq fr ht]⟩
  | @ord i n st =>
    split at ok
    · rename_i e
      cases tagCall e
      contradiction
    split at ok
    · rename_i a v off _
      simp only [ordinaryStep] at st
      split at st
      · cases st
        by_cases hsafe : sbSafe (b.pre p) a off = true
        · simp only [hsafe, ↓reduceIte] at ok
          have am := address_mem hs a off
          simp only [sbSafe, writeOK, Bool.and_eq_true, decide_eq_true_eq] at hsafe
          have out : 1536 ≤ (s.getReg a + signExtend12 off).toNat ∨
              (s.getReg a + signExtend12 off).toNat + 1 ≤ 1024 := by
            have := am.1; have := am.2; omega
          refine ⟨_,0,ok,pc_next hp low,holds_same hs ?_,?_,?_⟩
          · intro r; simp [execInstrBr,getReg_setByte]
          · intro r _; simp [execInstrBr,getReg_setByte]
          · simp only [execInstrBr, cnt_pc]
            rw [cnt_byte_safe _ _ _ ht out]
        · simp [hsafe] at ok
          refine ⟨_,1,ok,pc_next hp low,holds_same hs ?_,?_,?_⟩
          · intro r; simp [execInstrBr,getReg_setByte]
          · intro r _; simp [execInstrBr,getReg_setByte]
          · exact cnt_byte _ _ _ ht
      contradiction
    · split at ok
      · rename_i u hu
        simp only [validEff, Bool.and_eq_true, List.all_eq_true,decide_eq_true_eq] at ok
        obtain ⟨q,mem,pc,h,reg,frame⟩ := absStep_sound hu hp low hs ok.1.1 st
        exact ⟨q,0,ok.2 q mem,pc,h,fun r hr => reg r (ok.1.2 r hr),by rw [cnt_eq frame ht]⟩
      contradiction

theorem stop {p : Nat} {s : MachineState} (hp : At p s) (hi : instr p = some .ECALL)
    (tag : regs s .x5 = 1) : Safe s 0 0 := by
  apply one hp hi
  intro n fee m
  cases m with
  | ord st => contradiction
  | pub _ _ h _ => simp [regs,h] at tag

theorem ordinary {p : Nat} {s : MachineState} {t c : Nat} {i : Instr} (hp : At p s)
    (hi : instr p = some i) (nc : isCall i = false)
    (sem : ordinaryStep s (.base i) =
      if memoryArgumentsValid s i then some (execInstrBr s i) else none)
    (tail : memoryArgumentsValid s i = true → Safe (execInstrBr s i) t c) :
    Safe s (t+1) c := by
  apply one hp hi
  intro n fee m
  cases m with
  | ord st =>
    rw [sem] at st
    split at st
    · cases st
      exact ⟨t,c,by omega,by omega,tail ‹_›⟩
    · contradiction
  | pub _ _ _ _ => contradiction

theorem reject {s : MachineState} (hp : At 5313 s) : Safe s 2 0 := by
  apply ordinary (i := .ADDI .x5 .x0 1) hp rfl rfl rfl
  intro _
  have hp' : At 5314 (execInstrBr s (.ADDI .x5 .x0 1)) := pc_next hp (by decide)
  apply ordinary (i := .ADDI .x10 .x0 1) hp' rfl rfl rfl
  intro _
  have hp'' : At 5315 (execInstrBr (execInstrBr s (.ADDI .x5 .x0 1)) (.ADDI .x10 .x0 1)) :=
    pc_next hp' (by decide)
  exact stop hp'' rfl rfl

theorem span {b : Block} (hb : Valid b) (ordered : b.first ≤ b.stop) {s : MachineState}
    (hp : At b.first s) (hs : Holds (b.pre b.first) s) {t T C : Nat}
    (ht : t ≤ 511) (hT : 2 ≤ T)
    (endB : ∀ n, At b.stop n → Holds (b.pre b.stop) n → Keeps b s n →
       Safe n T (C + cnt n t)) :
    Safe s (T + b.time b.first) (C + cnt s t + b.weight b.first) := by
  suffices run : ∀ fuel p z, b.first ≤ p → p ≤ b.stop → At p z → Holds (b.pre p) z →
      Keeps b s z → b.time p = fuel → Safe z (T + b.time p) (C + cnt z t + b.weight p) by
    exact run _ b.first s le_rfl ordered hp hs (fun _ _ => rfl) rfl
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h f ih =>
    intro p z start finish pc hold keep large
    by_cases done : p = b.stop
    · subst p
      rw [hb.2.1, Nat.add_zero]
      exact (endB z pc hold keep).mono (by omega) le_rfl
    have ok := hb.2.2 p start (by omega)
    cases hi : instr p with
    | none => simp [row,hi] at ok
    | some i =>
      apply one pc hi
      intro n fee move
      obtain ⟨q,d,edgeOk,pc',hold',kept,cost⟩ := transfer pc (by have := hb.1; omega)
        hold ok hi move ht
      unfold edge at edgeOk
      split at edgeOk
      · rename_i bad
        rw [bad] at pc'
        have : d = 0 := of_decide_eq_true edgeOk
        exact ⟨2,0,by
          have tt : 0 < b.time p := by unfold Block.time; split <;> omega
          omega,by omega,reject pc'⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at edgeOk
      obtain ⟨⟨lo,hi',less,pays⟩,le⟩ := edgeOk
      refine ⟨T+b.time q.1,C+cnt n t+b.weight q.1,by omega,by omega,?_⟩
      exact ih (b.time q.1) (by omega) q.1 n lo hi' pc' (holds_of_ale hold' le)
        (fun r hr => (kept r hr).trans (keep r hr)) rfl

end C19B
