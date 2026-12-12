import CommitGolfCandidate.H21CheckLoop
import CommitGolfCandidate.H21CheckInit

/-! # H21 checker prepass (words 0, 1221..1290)

From the checker's entry: `k = 0` goes straight to the one-byte guard at 1156; otherwise the marker `m` (the final
proof byte) is checked (`accepts`), rejected inputs go to the reject path at 364, and accepted ones have their holes
restored (`restore`) before the guard: the state at 1156 has the registers and the bytes of the initial state of
`unsq i`. -/
namespace CommitGolfCandidate.H21
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open CommitGolfCandidate.Layout2 (pc byte addr pc_next proofBase candidate)
open CommitGolfCandidate.Layout2.Quartet (checkImage)

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem loop_run (s7 : MachineState) (n0 m : Nat) (t0 : MachineState) (start : LoopAt s7 n0 m 0 t0)
    (count : s7.getReg .x7 = addr m) (small : m ≤ 128) (room : 534*m ≤ n0+486)
    (fit : proofBase+n0+2*m+2 ≤ MEMORY_BYTES) :
    ∃ t, (∀ b, RunsB checkImage b t0 t (9*m) (9*m)) ∧ LoopAt s7 n0 m m t := by
  have go : ∀ n, n ≤ m → ∃ t, (∀ b, RunsB checkImage b t0 t (9*n) (9*n)) ∧ LoopAt s7 n0 m n t := by
    intro n
    induction n with
    | zero => intro _; exact ⟨t0, fun b => by simpa using runsb_zero checkImage b t0, start⟩
    | succ n ih =>
      intro le
      obtain ⟨t, rt, ht⟩ := ih (by omega)
      obtain ⟨u, ru, hu⟩ := loop_step s7 n0 m n t ht (by omega) count small room fit
      exact ⟨u, fun b => by simpa [Nat.mul_succ] using (rt b).thenDo (ru b), hu⟩
  exact go m le_rfl

/-! ### Initial registers -/

def abiReg (k n : Nat) : Reg → Word
  | .x2 => addr (dataBase (Layout2.candidate.image .check))
  | .x10 => addr Layout2.candidate.layout.message
  | .x11 => addr Layout2.candidate.layout.commitment
  | .x12 => addr Layout2.candidate.layout.trapdoor
  | .x13 => addr Layout2.candidate.layout.indices
  | .x14 => addr Layout2.candidate.layout.values
  | .x15 => addr Layout2.candidate.layout.proof
  | .x16 => addr k
  | .x17 => addr n
  | _ => 0

theorem init_reg (i : CheckInput) (r : Reg) :
    (Layout2.candidate.initialState .check i).getReg r = abiReg i.positions.card i.proof.length r := by
  cases r <;> rfl

theorem init_reg_other (i : CheckInput) (X : Proof) (r : Reg) (h : r ≠ .x17) :
    (Layout2.candidate.initialState .check { i with proof := X }).getReg r = (Layout2.candidate.initialState .check i).getReg r := by
  rw [init_reg, init_reg]
  cases r <;> first | exact absurd rfl h | rfl

theorem init_zero (i : CheckInput) (r : Reg) (h : r = .x6 ∨ r = .x7 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 ∨ r = .x31) :
    (Layout2.candidate.initialState .check i).getReg r = 0 := by
  rw [init_reg]
  rcases h with h|h|h|h|h|h <;> subst h <;> rfl

theorem addr_minus_one (a : Nat) (h1 : 1 ≤ a) (h : a < 2^64) : addr a + signExtend12 4095 = addr (a-1) := by
  have e : (signExtend12 4095 : Word) = addr (2^64-1) := by decide
  rw [e, Layout2.addr_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem toNat_addr (a : Nat) (h : a < 2^64) : (addr a).toNat = a := by
  simp only [addr, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-! ### The restored bytes -/

theorem rb_hole (P : Proof) (n m a t : Nat) (lo : a < n) (h : holeOf a = some t) (lt : t < 2*m) :
    restoreByte P n m a = 0 := by
  simp [restoreByte, lo, h, lt]

theorem rb_keep (P : Proof) (n m a : Nat) (lo : a < n) (h : ∀ t, holeOf a = some t → ¬ t < 2*m) :
    restoreByte P n m a = P[a]?.getD 0 := by
  unfold restoreByte at'
  rw [if_pos lo]
  cases hh : holeOf a with
  | none => rfl
  | some t => simp only; rw [if_neg (h t hh)]

theorem rb_tail (P : Proof) (n m a : Nat) (hi : ¬ a < n) :
    restoreByte P n m a = P[holeBase ((a-n)/2) + (a-n)%2]?.getD 0 := by
  unfold restoreByte at'
  rw [if_neg hi]

theorem restore_bytes (i : CheckInput) (acc : accepts i.positions.card i.proof)
    (s7 : MachineState) (marked : ∀ q, q < 2^64 → byte s7 q =
      if q = proofBase+(i.proof.length-1) then 0 else byte (Layout2.candidate.initialState .check i) q)
    (q : Nat) (hq : q < 2^64) :
    loopMem (byte s7) (i.proof.length-1) (marker i.proof) q =
      byte (Layout2.candidate.initialState .check { i with proof := restore i.proof }) q := by
  have hl : i.proof.length ≠ 0 := acc.1
  have room : 534*marker i.proof ≤ i.proof.length+485 := acc.2.2.2.1
  have mb : marker i.proof ≤ 128 := acc.2.1
  have capb : i.proof.length-1+2*marker i.proof ≤ CAP := acc.2.2.2.2
  have tableFit : proofBase+CAP+300 < Layout2.tableBase := by unfold CAP proofBase Layout2.tableBase; omega
  have rl : (restore i.proof).length = i.proof.length-1+2*marker i.proof := by simp [restore]
  have get (a : Nat) (ha : a < i.proof.length-1+2*marker i.proof) :
      (restore i.proof)[a]?.getD 0 = restoreByte i.proof (i.proof.length-1) (marker i.proof) a := by
    rw [List.getElem?_eq_getElem (by rw [rl]; exact ha)]; simp [restore]
  have sp (x : Nat) (hx : x < 2^64) := initial_split i x hx
  have blank_eq : blank { i with proof := restore i.proof } = blank i := rfl
  rw [initial_split _ q hq, blank_eq]
  dsimp only
  rw [rl]
  have holeIn (j b : Nat) (hj : j < (marker i.proof)) (hb : b < 2) : holeBase j + b < (i.proof.length-1) := by unfold holeBase; omega
  unfold loopMem
  by_cases inProof : proofBase ≤ q ∧ q < proofBase+((i.proof.length-1)+2*(marker i.proof))
  · rw [if_pos inProof, get _ (by omega)]
    by_cases low : q-proofBase < (i.proof.length-1)
    · by_cases hit : holeHit (marker i.proof) (q-proofBase) = true
      · rw [if_pos ⟨inProof.1, by omega, hit⟩]
        rw [hole_hit_iff] at hit
        obtain ⟨t, ht, lt⟩ := hit
        rw [rb_hole _ _ _ _ t low ht lt]
      · rw [if_neg (fun h => hit h.2.2), if_neg (by omega)]
        rw [marked q hq, if_neg (by omega), sp q hq, if_pos ⟨inProof.1, by omega⟩]
        have nh : ∀ t, holeOf (q-proofBase) = some t → ¬ t < 2*(marker i.proof) := by
          intro t ht lt; apply hit; rw [hole_hit_iff]; exact ⟨t, ht, lt⟩
        rw [rb_keep _ _ _ _ low nh]
    · rw [rb_tail _ _ _ _ low]
      rw [if_neg (fun h => by omega), if_pos ⟨by omega, by omega⟩]
      have j2 : (q-proofBase-(i.proof.length-1))/2 < (marker i.proof) := by omega
      have b2 : (q-proofBase-(i.proof.length-1))%2 < 2 := Nat.mod_lt _ (by decide)
      have inside := holeIn _ _ j2 b2
      rw [marked _ (by omega), if_neg (by omega), sp _ (by omega), if_pos ⟨by omega, by omega⟩]
      rw [show proofBase + holeBase ((q-proofBase-(i.proof.length-1))/2) + (q-proofBase-(i.proof.length-1))%2 - proofBase =
        holeBase ((q-proofBase-(i.proof.length-1))/2) + (q-proofBase-(i.proof.length-1))%2 by omega]
  · rw [if_neg inProof]
    rw [if_neg (by omega), if_neg (by omega)]
    rw [marked q hq]
    by_cases at0 : q = proofBase+(i.proof.length-1)
    · rw [if_pos at0, blank_beyond _ _ (by omega) (by omega)]
    · rw [if_neg at0, sp q hq]
      rw [if_neg (by omega)]

end CommitGolfCandidate.H21
