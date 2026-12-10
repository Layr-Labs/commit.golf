import CommitGolfCandidate.C9OFr

/-! # C9 (H4): the whole opening output

Against a fixed oracle, with at least one position and a canonical trapdoor (the fourth word of each
node the opener splits is below `2^r`), the frozen opening image returns exactly one successful
execution whose proof bytes are section A (the words `wA`) followed by section B (the chunks `chB`). -/

namespace CommitGolfCandidate.C8
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec TwoPermutationPrototype TwoPermutationPrototype.RV64
open CommitGolfCandidate.C7 (AS Sim MEq arun AValid IDXw ww_same ww_ne arun_append arun_get_of_not_mem sim_setPC
  wwin_out wwin_in)
open CommitGolfCandidate.C9O (catC catC_lt catC_append bitsOf read_regions)

set_option autoImplicit false

/-- The initial opening memory. -/
abbrev oM0 (td : TD) (P : Positions) : Memory := memoryView (ost0 td P)

/-- The inverse-permutation answer for position `p` (its stored reply, inverted). -/
def yInv (oracle : Oracle) (M : Memory) (p : Nat) : Nat :=
  (oracle.permutation.symm (packBuffer (window M (TDw + 67108885 + 25 * p)))).toNat

/-- A frontier node's section-B chunk. -/
def frChunk (M : Memory) (n : Nat) : Nat × Nat := (C4.nodeWidth 39 46 n, (M (TDw + 4 * n + 3)).toNat)

def recPre (M : Memory) (P : Positions) (j : Nat) : List (Nat × Nat) :=
  (List.range j).flatMap fun j' => recChunks M (posO P j').val

def frPre (M : Memory) (P : Positions) (i : Nat) : List (Nat × Nat) := ((flL P).take i).map (frChunk M)

/-- All section-B chunks. -/
def chB (td : TD) (P : Positions) : List (Nat × Nat) := recPre (oM0 td P) P P.card ++ frPre (oM0 td P) P (FC P)

/-- Section-A word `t`: the records, then three words per frontier node. -/
def wA (oracle : Oracle) (M : Memory) (P : Positions) (t : Nat) : Word :=
  if t < 52 * P.card then recWord M (posO P (t / 52)).val (yInv oracle M (posO P (t / 52)).val) (t % 52)
  else M (TDw + 4 * (flL P).getD ((t - 52 * P.card) / 3) 0 + (t - 52 * P.card) % 3)

/-- The trapdoor is canonical where the opener splits nodes. -/
structure Canon (td : TD) (P : Positions) : Prop where
  recs : ∀ j, j < P.card → ∀ u ∈ lvTab, (oM0 td P (TDw + 4 * sib u.1 (posO P j).val + 3)).toNat < 2 ^ u.2.2
  frs : ∀ i, i < FC P →
    (oM0 td P (TDw + 4 * (flL P).getD i 0 + 3)).toNat < 2 ^ C4.nodeWidth 39 46 ((flL P).getD i 0)

theorem recPre_succ (M : Memory) (P : Positions) (j : Nat) :
    recPre M P (j + 1) = recPre M P j ++ recChunks M (posO P j).val := by
  simp [recPre, List.range_succ, List.flatMap_append]

theorem recPre_fst (M : Memory) (P : Positions) : ∀ j, (catC (recPre M P j)).1 = 610 * j
  | 0 => rfl
  | j + 1 => by rw [recPre_succ, catC_append, recPre_fst M P j, recChunks_fst]; ring

theorem frPre_succ (M : Memory) (P : Positions) {i : Nat} (hi : i < FC P) :
    frPre M P (i + 1) = frPre M P i ++ [frChunk M ((flL P).getD i 0)] := by
  have hl : i < (flL P).length := by rw [flL_length]; exact hi
  unfold frPre
  rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem hl, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl, Option.getD_some]
  rfl

theorem frPre_fst (M : Memory) (P : Positions) (i : Nat) : (catC (frPre M P i)).1 = fT P i := by
  unfold frPre fT frChunk
  exact catC_fst_map _ _ _

/-! ### The loop invariants -/

def QR (oracle : Oracle) (td : TD) (P : Positions) (j : Nat) (a : AS) : Prop :=
  SC (SB P) (610 * j) (catC (recPre (oM0 td P) P j)).2 a ∧
  (∀ t, t < 52 * j → a.m (PRw + t) = wA oracle (oM0 td P) P t) ∧
  (∀ X, 345 ≤ X → X < PRw → a.m X = oM0 td P X)

def QF (oracle : Oracle) (td : TD) (P : Positions) (i : Nat) (a : AS) : Prop :=
  SC (SB P) (610 * P.card + fT P i) (catC (recPre (oM0 td P) P P.card ++ frPre (oM0 td P) P i)).2 a ∧
  (∀ t, t < 52 * P.card + 3 * i → a.m (PRw + t) = wA oracle (oM0 td P) P t) ∧
  (∀ X, 345 ≤ X → X < PRw → a.m X = oM0 td P X)

/-- The final memory: section A and the section-B words. -/
def FF (oracle : Oracle) (td : TD) (P : Positions) (M : Memory) : Prop :=
  (∀ t, t < 52 * P.card + 3 * FC P → M (PRw + t) = wA oracle (oM0 td P) P t) ∧
  (∀ t, 64 * t < oT P → M (SB P / 8 + t) = BitVec.ofNat 64 ((catC (chB td P)).2 / 2 ^ (64 * t)))

theorem qr0 (oracle : Oracle) (td : TD) (P : Positions) (a : AS) (ri : RI td P 0 a) (z : a.get .x23 = 0) :
    QR oracle td P 0 a := by
  refine ⟨⟨⟨ri.x22, ri.x24, ri.x25⟩, ?_, ?_, fun t ht => absurd ht (by omega)⟩,
    fun t ht => absurd ht (by omega), ri.mem⟩
  · rw [z]; simp [recPre, catC]
  · simp [recPre, catC]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
theorem qr_succ (oracle : Oracle) (td : TD) (P : Positions) (hc : Canon td P) (j : Nat) (a : AS)
    (ri : RI td P j a) (q : QR oracle td P j a) :
    QR oracle td P (j + 1) (rOut (oracleAns oracle 0 (invQ (arun a s1R).m (recQ a))) a) := by
  obtain ⟨sc, wq, tq⟩ := q
  have jl := ri.jl
  have hK := cardO_le P
  have hp : (posO P j).val < 16777216 := posO_lt P j
  obtain ⟨-, -, -, hJd, hJe1, hJe2, hT345, hTP, hBig⟩ := rec_bounds jl hK
  have hm : a.m (IDXw + j) = BitVec.ofNat 64 (posO P j).val := by
    rw [tq _ hJe1 hJe2]; exact oview_pos td P jl
  obtain ⟨-, s10, -, -, -, s1m, -⟩ := s1_facts a (X := IDXw + j) hp ri.x14 hJd hm ri.x26 ri.x27
  have hq : recQ a = TDw + 67108885 + 25 * (posO P j).val := by
    unfold recQ
    rw [s10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omg), Nat.mul_div_cancel_left _ (by norm_num)]
  have hw : (window a.m (TDw + 67108885 + 25 * (posO P j).val) : Words 25) =
      window (oM0 td P) (TDw + 67108885 + 25 * (posO P j).val) := by
    funext k
    simp only [window]
    exact tq _ (by omg) (by have := k.isLt; omg)
  have hy : oracleAns oracle 0 (invQ (arun a s1R).m (recQ a)) = yInv oracle (oM0 td P) (posO P j).val := by
    rw [hq, s1m]
    unfold invQ
    rw [hw]
    rfl
  rw [hy]
  obtain ⟨w1, s1, f1⟩ := rOut_content td P j a ri _ _ sc (hc.recs j jl)
  refine ⟨?_, ?_, ?_⟩
  · rw [recPre_succ, catC_append, recPre_fst]; exact s1
  · intro t ht
    by_cases h : t < 52 * j
    · rw [f1 _ (by omg) (by omg), wq t h]
    · obtain ⟨k, rfl⟩ : ∃ k, t = 52 * j + k := ⟨t - 52 * j, by omega⟩
      rw [← Nat.add_assoc, w1 k (by omega)]
      unfold wA
      rw [ite_eq_left (show 52 * j + k < 52 * P.card by omega), show (52 * j + k) / 52 = j by omega,
        show (52 * j + k) % 52 = k by omega]
  · intro X h1 h2
    rw [f1 X h1 (by omg), tq X h1 h2]

theorem qf0 (oracle : Oracle) (td : TD) (P : Positions) (a : AS) (q : QR oracle td P P.card a) :
    QF oracle td P 0 (arun a [.ADDI .x6 .x20 2560#12]) := by
  obtain ⟨sc, wq, tq⟩ := q
  have em : (arun a [.ADDI .x6 .x20 2560#12]).m = a.m := by
    simp [C7.arun_cons, C7.arun_nil, C7.astep, AS.m_set]
  have eg : ∀ g, g ≠ .x6 → (arun a [.ADDI .x6 .x20 2560#12]).get g = a.get g := by
    intro g hg
    simp (disch := decide) only [C7.arun_cons, C7.arun_nil, C7.astep]
    exact AS.get_set_ne _ _ hg
  have e0 : frPre (oM0 td P) P 0 = [] := by simp [frPre]
  refine ⟨?_, fun t ht => by rw [em]; exact wq t (by omega), fun X h1 h2 => by rw [em]; exact tq X h1 h2⟩
  rw [e0, List.append_nil, fT_zero, Nat.add_zero]
  exact sc.transport (fun g hg => eg g (by simp at hg; rcases hg with h | h | h | h <;> subst h <;> decide))
    (fun t _ => by rw [em])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
theorem qf_succ (oracle : Oracle) (td : TD) (P : Positions) (hc : Canon td P) (i : Nat) (a : AS)
    (fi : FI P i a) (q : QF oracle td P i a) : QF oracle td P (i + 1) (frOut a) := by
  obtain ⟨sc, wq, tq⟩ := q
  have il := fi.il
  have hK := cardO_le P
  have hF := FC_le P
  have hn := flL_lt P il
  have hT := fT_le P i
  have hcan := hc.frs i il
  have hsucc := fT_succ P il
  have hpre := frPre_succ (oM0 td P) P il
  generalize hnd : (flL P).getD i 0 = n at hn hcan hsucc hpre
  have hm : a.m (64 + i) = BitVec.ofNat 64 n := by rw [fi.fl i il, hnd]
  have hb : 345 ≤ TDw ∧ TDw + 2 ^ 29 ≤ PRw ∧ PRw ≤ 2 ^ 31 := by unfold TDw PRw; omega
  obtain ⟨hT345, hTP, hPRb⟩ := hb
  have tdn : ∀ k, k < 4 → a.m (TDw + 4 * n + k) = oM0 td P (TDw + 4 * n + k) :=
    fun k hk => tq _ (by omg) (by omg)
  have hcanA : (a.m (TDw + 4 * n + 3)).toNat < 2 ^ C4.nodeWidth 39 46 n := by
    rw [tdn 3 (by norm_num)]; exact hcan
  have x21 : a.get .x21 = BitVec.ofNat 64 (8 * (PRw + 52 * P.card + 3 * i)) :=
    fi.x21.trans (congrArg _ (by ring))
  have hfT : fT P i ≤ 46 * 255 := hT.trans (by omega)
  have hBs : SB P + 8 * ((610 * P.card + fT P i) / 64) + 8 ≤ 2 ^ 36 := by
    have : (610 * P.card + fT P i) / 64 ≤ (610 * P.card + 46 * 255) / 64 := Nat.div_le_div_right (by omega)
    have : (610 * P.card + 46 * 255) / 64 ≤ 610 * P.card / 64 + 184 := by omega
    unfold SB; omg
  have hSB : SB P / 8 = PRw + 52 * P.card + 3 * FC P := by unfold SB; omg
  obtain ⟨w3, s3, f3, -, -, -⟩ := frOut_content a hn fi.x6 hm fi.x8 x21 sc (by omg) (by omg) (by omg)
    (by unfold SB; omg) (by unfold SB; omg) hBs hcanA
  have eA : (catC (recPre (oM0 td P) P P.card ++ frPre (oM0 td P) P i)).1 = 610 * P.card + fT P i := by
    rw [catC_append, recPre_fst, frPre_fst]
  have e1 : catC [frChunk (oM0 td P) n] =
      (C4.nodeWidth 39 46 n, (oM0 td P (TDw + 4 * n + 3)).toNat % 2 ^ C4.nodeWidth 39 46 n) := by
    simp [catC, frChunk]
  rw [Nat.mod_eq_of_lt hcan] at e1
  have key : catC (recPre (oM0 td P) P P.card ++ frPre (oM0 td P) P (i + 1)) =
      (610 * P.card + fT P i + C4.nodeWidth 39 46 n,
        (catC (recPre (oM0 td P) P P.card ++ frPre (oM0 td P) P i)).2 +
          2 ^ (610 * P.card + fT P i) * (oM0 td P (TDw + 4 * n + 3)).toNat) := by
    rw [hpre, ← List.append_assoc, catC_append _ [frChunk (oM0 td P) n], eA, e1]
  refine ⟨?_, ?_, ?_⟩
  · rw [key, hsucc, ← Nat.add_assoc, ← tdn 3 (by norm_num)]
    exact s3
  · intro t ht
    by_cases h : t < 52 * P.card + 3 * i
    · rw [f3 _ (by omg) (Or.inl (by omg)), wq t h]
    · obtain ⟨k, rfl⟩ : ∃ k, t = 52 * P.card + 3 * i + k := ⟨t - (52 * P.card + 3 * i), by omega⟩
      rw [← Nat.add_assoc, ← Nat.add_assoc, w3 k (by omega), tdn k (by omega)]
      unfold wA
      rw [ite_eq_right (show ¬ 52 * P.card + 3 * i + k < 52 * P.card by omega),
        show (52 * P.card + 3 * i + k - 52 * P.card) / 3 = i by omega,
        show (52 * P.card + 3 * i + k - 52 * P.card) % 3 = k by omega, hnd]
  · intro X h1 h2
    rw [f3 X (by omg) (Or.inl (by omg)), tq X h1 h2]

set_option maxRecDepth 65536 in
theorem qF_end (oracle : Oracle) (td : TD) (P : Positions) (a : AS) (_fe : FE P a) (q : QF oracle td P (FC P) a) :
    FF oracle td P (fM P a) := by
  obtain ⟨sc, wq, tq⟩ := q
  have hoT : oT P = 610 * P.card + fT P (FC P) := rfl
  have hK := cardO_le P
  have hF := FC_le P
  have hT := fT_full_le P
  have hSB : SB P / 8 = PRw + 52 * P.card + 3 * FC P := by unfold SB; omega
  have hB8 : SB P % 8 = 0 := by unfold SB; omega
  rw [← hoT] at sc
  unfold FF chB fM
  by_cases h0 : oT P % 64 = 0
  · rw [ite_eq_left h0]
    exact ⟨wq, fun t ht => sc.mem t (by omega)⟩
  · rw [ite_eq_right h0]
    have hPR : PRw = 1577059340 := rfl
    have hbig : SB P + 8 * (oT P / 64) + 8 ≤ 2 ^ 36 := by
      have : oT P / 64 ≤ (610 * 2 ^ 24 + 46 * 255) / 64 := Nat.div_le_div_right (by omega)
      unfold SB; omega
    have em : (arun a [.SD .x22 .x23 0#12]).m = writeWord a.m (SB P / 8 + oT P / 64) (a.get .x23) := by
      simp only [C7.arun_cons, C7.arun_nil, C7.astep, AS.m_st8]
      rw [ea_ofNat sc.ba.x22 (by norm_num) (by omega), Nat.add_zero,
        show (SB P + 8 * (oT P / 64)) / 8 = SB P / 8 + oT P / 64 by omega]
    rw [em]
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [ww_ne _ _ (by omega), wq t ht]
    · by_cases ht' : t < oT P / 64
      · rw [ww_ne _ _ (by omega), sc.mem t ht']
      · have e : t = oT P / 64 := by omega
        subst e
        rw [ww_same, sc.x23]

/-- **The opening against a fixed oracle, its final memory.** -/
theorem opening_memory (oracle : Oracle) (td : TD) (P : Positions) (hK : 1 ≤ P.card) (hc : Canon td P) :
    ∃ (st : MachineState) (cy k : Nat), fixedOracleRun oracle (Artifact.submission.run .opening (td, P)) =
      pure ⟨.success, st, cy, k⟩ ∧ st.getReg .x11 = BitVec.ofNat 64 (oLen P) ∧
      ∃ M, MEq st M ∧ FF oracle td P M :=
  opening_fixed_x oracle td P hK (QR oracle td P) (QF oracle td P) (FF oracle td P)
    (fun a ri z => qr0 oracle td P a ri z) (fun j a ri q => qr_succ oracle td P hc j a ri q)
    (fun a _ q => qf0 oracle td P a q) (fun i a fi q => qf_succ oracle td P hc i a fi q)
    (fun a fe q => qF_end oracle td P a fe q)

end CommitGolfCandidate.C8
