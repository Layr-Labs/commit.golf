import CommitGolfCandidate.C20B.SubPath
import CommitGolfCandidate.C20B.Head
import CommitGolfCandidate.C20B.RetainedK
import CommitGolfCandidate.C20B.FrontLoop

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open CommitGolfCandidate.Graft
open CommitGolfCandidate.Permutation.NonceChain (Key)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048


theorem tag_after_last {o : Oracle} {m : Message} {salts : Key} {r : Published}
    (ok : Matches o m salts r) (i : Index) :
    Stage 176 392 o r.2 (fun s => (Chosen i s ∧ s.getReg .x11 = 64) ∧ Consts s) (TaggedK i) 3246 3425
      ([6,7,8,9,10,11,12,13,14].map (sibling r.2 o i)) :=
  retained_pathK ok i

/-- Full fixed-oracle value refinement of one executed record, with an
arbitrary previous stream prefix and no freshness condition on the group. -/
theorem record_stage {o : Oracle} {m : Message} {salts : Key} {r : Published}
    (ok : Matches o m salts r) (i : Index) (addr : Nat) :
    Stage 0 392 o r.2 (fun s => (Incoming i addr s ∧ KeyBlock r.2 s) ∧ Consts s) (TaggedK i) 2947 3425
      (grecord (gsparse r.2) o.compression o.permutation i) :=
  Stage.join (salt_head i addr) (Stage.join (Stage.keep (buddy_stage o r.2 i))
    (Stage.join (height1 o r.2 i) (StageX.join (StageX.keep (lower_stage o r.2 i))
    (tag_after_last ok i) (sibling_wide r.2 o i [7,8,9,10,11,12,13,14] 6))))

def order (p : Positions) := p.sort (· ≤ ·)
theorem attached_order (p : Positions) :
    (p.attach.sort (fun i j => i.val ≤ j.val)).map Subtype.val = order p := by
  change (p.attach.sort (fun i j => i.val ≤ j.val)).map (Function.Embedding.subtype _) = _
  unfold order
  rw [Finset.map_sort (Function.Embedding.subtype (· ∈ p)) p.attach (fun i j => i.val ≤ j.val) (· ≤ ·) (fun _ _ _ _ => Iff.rfl),Finset.attach_map_val]

theorem records_order (td : TD) (o : Oracle) (p : Positions) :
    recordsFor td o p = (order p).flatMap (grecord (gsparse td) o.compression o.permutation) := by
  rw [← attached_order,List.flatMap_map];rfl

theorem groups_order (p : Positions) :
    sortedGroups p = (order p).map c4Group := by
  rw [← attached_order,List.map_map];rfl

def Indices (s : MachineState) (j : Nat) (xs : List Index) : Prop :=
  ∀ k (h : k < xs.length), wordAt s (17179869184+8*(j+k)) = bv xs[k].val

theorem indices_init (td : TD) (p : Positions) : Indices (init td p) 0 (order p) := by
  intro k hk
  rw [Nat.zero_add]
  exact opening_input_index td p k (by simpa [order] using hk)

theorem Indices.move {s t : MachineState} {j : Nat} {xs : List Index}
    (h : Indices s j xs) (lim : j+xs.length ≤ 16777216) (keep : Protect s t) : Indices t j xs := by
  intro k hk
  refine Eq.trans (keep (bv (17179869184+8*(j+k))) ?_ ?_) (h k hk)
  all_goals rw [bv,BitVec.toNat_ofNat];omega

theorem Indices.tail {s : MachineState} {j : Nat} {i : Index} {xs : List Index}
    (h : Indices s j (i::xs)) : Indices s (j+1) xs := by
  intro k hk
  rw [show j+1+k=j+(k+1) by omega]
  exact h (k+1) (by simp;omega)

end C20B
