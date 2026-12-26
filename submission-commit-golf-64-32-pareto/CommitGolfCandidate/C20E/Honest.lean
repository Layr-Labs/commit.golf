import CommitGolfCandidate.C20E.Load
import CommitGolfCandidate.C20C.Leaf
namespace C20E
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C20C GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
open C20B (fastBits slowBits proofBase slowBase)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

open GradedParent.C4 GradedParent.C18Machine

def honestTape (o : Oracle) (m : Message) (s : CompleteSaltTape120) : DigestTape :=
  fun i => digest o.compression o.permutation i (messageWords m i) (s i)

abbrev ordered (p : Positions) := p.attach.sort (fun i j => i.val ≤ j.val)
abbrev frontier (p : Positions) := capFrontierNodes (sortedGroups p) 1 9

def records (heap : Nat → Digest) (s : CompleteSaltTape120) {p : Positions}
    (xs : List {i // i ∈ p}) := xs.flatMap (fun i => positionFields120 heap i.val (s i.val))
def border (heap : Nat → Digest) (xs : List Nat) := xs.map (fun n => (capWidth n,heap n))
def payload (heap : Nat → Digest) (p : Positions) (s : CompleteSaltTape120) :=
  records heap s (ordered p) ++ border heap (frontier p)

theorem honest_wire (o : Oracle) (m : Message) (s : CompleteSaltTape120) (p : Positions)
    (pos : 0 < p.card) :
    let x := honestCheckInput o m p s
    let heap := gradedHeap o.compression (honestTape o m s)
    x.commitment = heap 1 ∧ x.proof = encodeFields (payload heap p s) := by
  simp only [honestCheckInput,view_eq,c4Builder120,c4Proof120_eq,ite_eq_right pos.ne']
  exact ⟨rfl,rfl⟩

theorem split_widths (heap : Nat → Digest) (p : Positions) (s : CompleteSaltTape120) :
    widths (· / 64) (payload heap p s) = 49*p.card+3*(frontier p).length ∧
    widths (· % 64) (payload heap p s) + 8*leaves16 (frontier p) =
      575*p.card+46*(frontier p).length := by
  have a := widths_positions p heap (fun i => s i.val) (ordered p)
  have b := widths_frontier heap (frontier p)
  have c := (node_sums (frontier p)).2.1
  have l : (ordered p).length = p.card := by simp [ordered]
  dsimp only at a b
  unfold payload records border
  rw [widths_append,widths_append,a.1,b.1,a.2,b.2,l]
  exact ⟨rfl,by omega⟩

theorem capacity (heap : Nat → Digest) (p : Positions) (s : CompleteSaltTape120) :
    (encodeFields (payload heap p s)).length ≤ candidate.sizes.proof := by
  change _ ≤ 8589934592
  rw [encode_len]
  obtain ⟨a,b⟩ := split_widths heap p s
  have c := card_bound p
  have d : (frontier p).length ≤ 256 := frontier_count_le (sortedGroups p)
  omega

theorem honest_decoder (o : Oracle) (m : Message) (s : CompleteSaltTape120) (p : Positions)
    (pos : 0 < p.card) :
    let x := honestCheckInput o m p s
    let fs := payload (gradedHeap o.compression (honestTape o m s)) p s
    x.proof.length ≤ candidate.sizes.proof ∧
    Decoder (candidate.initialState .check x) proofBase (8*slowBase fs) fs := by
  have eq := (honest_wire o m s p pos).2
  have size : (honestCheckInput o m p s).proof.length ≤ candidate.sizes.proof := by
    rw [eq];exact capacity _ _ _
  exact ⟨size,decoder_init _ _ eq size⟩

end C20E
