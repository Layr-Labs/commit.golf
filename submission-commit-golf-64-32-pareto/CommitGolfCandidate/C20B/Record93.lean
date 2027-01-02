import CommitGolfCandidate.C20B.SubPath
import CommitGolfCandidate.C20B.Start
import CommitGolfCandidate.C20B.RetainedK
import CommitGolfCandidate.C20B.Order93

/-! P93: value refinement of one executed record (`record93`). Heights 0 … 5 are R1's
(same widths, same nodes since no hardened node lies below them); heights 6 … 14 are
`RetainedK` at the P93 widths. -/

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem gradedHeap_eq93_aux (c : Compression) (T : DigestTape) :
    ∀ k n, 2*LENGTH - n = k → 65536 ≤ n → gradedHeap c T n = GradedParent.P93.gradedHeap93 c T n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n hk hn
    rw [gradedHeap, GradedParent.P93.gradedHeap93]
    by_cases br : 0 < n ∧ n < LENGTH
    · have size : LENGTH = 16777216 := rfl
      have nh : ¬(256 ≤ n ∧ n < 65536) := by omega
      rw [dif_pos br, dif_pos br]
      simp only [nh, if_false, ↓reduceIte]
      rw [ih _ (by omega) (2*n) rfl (by omega), ih _ (by omega) (2*n+1) rfl (by omega)]
    · rw [dif_neg br, dif_neg br]

theorem gradedHeap_eq93 (c : Compression) (T : DigestTape) {n : Nat} (hn : 65536 ≤ n) :
    gradedHeap c T n = GradedParent.P93.gradedHeap93 c T n :=
  gradedHeap_eq93_aux c T _ n rfl hn

theorem sibling_eq93 (td : TD) (o : Oracle) (i : Index) {h : Nat} (hh : h ≤ 5) :
    sibling td o i h = sibling93 td o i h := by
  unfold sibling sibling93
  have w : levelWidth h = GradedParent.P93.levelWidth93 h := by
    unfold levelWidth GradedParent.P93.levelWidth93; split_ifs <;> omega
  rw [w]
  by_cases z : h = 0
  · rw [if_pos z, if_pos z]
  · rw [if_neg z, if_neg z]
    have big : 524288 ≤ ((LENGTH+i.val)/2^h) ^^^ 1 := by
      have := sibling_ge i (h := h) (k := 19) (by omega) (by omega) (by omega); simpa using this
    unfold nodes GradedParent.P93.nodes93
    rw [if_neg (by omega), if_neg (by omega), gradedHeap_eq93 _ _ (by omega)]

theorem sibling_wide93 (td : TD) (o : Oracle) (i : Index) (hs : List Nat) (h : Nat) :
    8 ≤ 8*widths (· / 64) ((h::hs).map (sibling93 td o i)) := by
  have : 3 ≤ GradedParent.P93.levelWidth93 h / 64 := by
    unfold GradedParent.P93.levelWidth93; split_ifs <;> omega
  simp only [List.map_cons,widths,List.sum_cons,sibling93]
  omega

theorem record93_split (td : TD) (o : Oracle) (i : Index) :
    GradedParent.P93.record93 (sparse td) o.compression (perm o) i =
      [saltField td o i] ++ ([sibling td o i 0] ++ ([sibling td o i 1] ++
        ([sibling td o i 2, sibling td o i 3, sibling td o i 4, sibling td o i 5] ++
          [6,7,8,9,10,11,12,13,14].map (sibling93 td o i)))) := by
  rw [sibling_eq93 td o i (by decide : 0 ≤ 5), sibling_eq93 td o i (by decide : 1 ≤ 5),
    sibling_eq93 td o i (by decide : 2 ≤ 5), sibling_eq93 td o i (by decide : 3 ≤ 5),
    sibling_eq93 td o i (by decide : 4 ≤ 5), sibling_eq93 td o i (by decide : 5 ≤ 5)]
  simp [GradedParent.P93.record93, saltField, sibling93, List.range_succ]

theorem Stage.cast_more {l l' : Nat} {o : Oracle} {td : TD} {P Q : MachineState → Prop} {p q : Nat}
    {a b : Fields} (e : a = b) (h : Stage l l' o td P Q p q a) : Stage l l' o td P Q p q b := by
  subst e; exact h

theorem record_stage93' {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) (addr : Nat) :
    Stage 0 392 o r.2 (fun s => Incoming i addr s ∧ Consts s) (TaggedK i) 2939 3432
      ([saltField r.2 o i] ++ ([sibling r.2 o i 0] ++ ([sibling r.2 o i 1] ++
        ([sibling r.2 o i 2, sibling r.2 o i 3, sibling r.2 o i 4, sibling r.2 o i 5] ++
          [6,7,8,9,10,11,12,13,14].map (sibling93 r.2 o i))))) :=
  Stage.join (salt_stage (GradedParent.P93.read_salt93 ok.2) i addr)
    (Stage.join (Stage.keep (buddy_stage o r.2 i))
    (Stage.join (height1 o r.2 i) (StageX.join (StageX.keep (lower_stage o r.2 i))
    (retained_pathK ok i) (sibling_wide93 r.2 o i [7,8,9,10,11,12,13,14] 6))))

/-- **One executed record, P93.** -/
theorem record_stage93 {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches93 o m salts r) (i : Index) (addr : Nat) :
    Stage 0 392 o r.2 (fun s => Incoming i addr s ∧ Consts s) (TaggedK i) 2939 3432
      (GradedParent.P93.record93 (sparse r.2) o.compression (perm o) i) := by
  exact Stage.cast_more (record93_split r.2 o i).symm (record_stage93' ok i addr)

end C20B
