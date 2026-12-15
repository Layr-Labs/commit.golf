import CommitGolfCandidate.ReconstructedCommitParentsPacking
import CommitGolfCandidate.ReconstructedCommitParentsLine

namespace CommitGolfCandidate.Reconstruction.CommitParents.Image
open CommitGolf
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 5000000
-- Sequential elaboration keeps a single chunk receipt in memory at a time.
set_option Elab.async false



/-- Each receipt compares at most 2048 consecutive encoded bodies of one level at once. The
packed-slice proof transfers this equality to the trusted per-PC decoder. -/

private theorem c0_0 : chunkMatch 0 0 1 := by unfold chunkMatch; decide +kernel

private theorem lvl0 (c : Nat) (hc : 2048*c < unroll 0) :
    chunkMatch 0 (2048*c) (min 2048 (unroll 0-2048*c)) := by
  have hu : unroll 0 = 1 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c0_0
  | k+1, h => omega

private theorem c1_0 : chunkMatch 1 0 2 := by unfold chunkMatch; decide +kernel

private theorem lvl1 (c : Nat) (hc : 2048*c < unroll 1) :
    chunkMatch 1 (2048*c) (min 2048 (unroll 1-2048*c)) := by
  have hu : unroll 1 = 2 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c1_0
  | k+1, h => omega

private theorem c2_0 : chunkMatch 2 0 4 := by unfold chunkMatch; decide +kernel

private theorem lvl2 (c : Nat) (hc : 2048*c < unroll 2) :
    chunkMatch 2 (2048*c) (min 2048 (unroll 2-2048*c)) := by
  have hu : unroll 2 = 4 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c2_0
  | k+1, h => omega

private theorem c3_0 : chunkMatch 3 0 8 := by unfold chunkMatch; decide +kernel

private theorem lvl3 (c : Nat) (hc : 2048*c < unroll 3) :
    chunkMatch 3 (2048*c) (min 2048 (unroll 3-2048*c)) := by
  have hu : unroll 3 = 8 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c3_0
  | k+1, h => omega

private theorem c4_0 : chunkMatch 4 0 16 := by unfold chunkMatch; decide +kernel

private theorem lvl4 (c : Nat) (hc : 2048*c < unroll 4) :
    chunkMatch 4 (2048*c) (min 2048 (unroll 4-2048*c)) := by
  have hu : unroll 4 = 16 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c4_0
  | k+1, h => omega

private theorem c5_0 : chunkMatch 5 0 32 := by unfold chunkMatch; decide +kernel

private theorem lvl5 (c : Nat) (hc : 2048*c < unroll 5) :
    chunkMatch 5 (2048*c) (min 2048 (unroll 5-2048*c)) := by
  have hu : unroll 5 = 32 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c5_0
  | k+1, h => omega

private theorem c6_0 : chunkMatch 6 0 64 := by unfold chunkMatch; decide +kernel

private theorem lvl6 (c : Nat) (hc : 2048*c < unroll 6) :
    chunkMatch 6 (2048*c) (min 2048 (unroll 6-2048*c)) := by
  have hu : unroll 6 = 64 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c6_0
  | k+1, h => omega

private theorem c7_0 : chunkMatch 7 0 128 := by unfold chunkMatch; decide +kernel

private theorem lvl7 (c : Nat) (hc : 2048*c < unroll 7) :
    chunkMatch 7 (2048*c) (min 2048 (unroll 7-2048*c)) := by
  have hu : unroll 7 = 128 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c7_0
  | k+1, h => omega

private theorem c8_0 : chunkMatch 8 0 256 := by unfold chunkMatch; decide +kernel

private theorem lvl8 (c : Nat) (hc : 2048*c < unroll 8) :
    chunkMatch 8 (2048*c) (min 2048 (unroll 8-2048*c)) := by
  have hu : unroll 8 = 256 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c8_0
  | k+1, h => omega

private theorem c9_0 : chunkMatch 9 0 256 := by unfold chunkMatch; decide +kernel

private theorem lvl9 (c : Nat) (hc : 2048*c < unroll 9) :
    chunkMatch 9 (2048*c) (min 2048 (unroll 9-2048*c)) := by
  have hu : unroll 9 = 256 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c9_0
  | k+1, h => omega

private theorem c10_0 : chunkMatch 10 0 512 := by unfold chunkMatch; decide +kernel

private theorem lvl10 (c : Nat) (hc : 2048*c < unroll 10) :
    chunkMatch 10 (2048*c) (min 2048 (unroll 10-2048*c)) := by
  have hu : unroll 10 = 512 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c10_0
  | k+1, h => omega

private theorem c11_0 : chunkMatch 11 0 512 := by unfold chunkMatch; decide +kernel

private theorem lvl11 (c : Nat) (hc : 2048*c < unroll 11) :
    chunkMatch 11 (2048*c) (min 2048 (unroll 11-2048*c)) := by
  have hu : unroll 11 = 512 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c11_0
  | k+1, h => omega

private theorem c12_0 : chunkMatch 12 0 512 := by unfold chunkMatch; decide +kernel

private theorem lvl12 (c : Nat) (hc : 2048*c < unroll 12) :
    chunkMatch 12 (2048*c) (min 2048 (unroll 12-2048*c)) := by
  have hu : unroll 12 = 512 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c12_0
  | k+1, h => omega

private theorem c13_0 : chunkMatch 13 0 256 := by unfold chunkMatch; decide +kernel

private theorem lvl13 (c : Nat) (hc : 2048*c < unroll 13) :
    chunkMatch 13 (2048*c) (min 2048 (unroll 13-2048*c)) := by
  have hu : unroll 13 = 256 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c13_0
  | k+1, h => omega

private theorem c14_0 : chunkMatch 14 0 256 := by unfold chunkMatch; decide +kernel

private theorem lvl14 (c : Nat) (hc : 2048*c < unroll 14) :
    chunkMatch 14 (2048*c) (min 2048 (unroll 14-2048*c)) := by
  have hu : unroll 14 = 256 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c14_0
  | k+1, h => omega

private theorem c15_0 : chunkMatch 15 0 512 := by unfold chunkMatch; decide +kernel

private theorem lvl15 (c : Nat) (hc : 2048*c < unroll 15) :
    chunkMatch 15 (2048*c) (min 2048 (unroll 15-2048*c)) := by
  have hu : unroll 15 = 512 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c15_0
  | k+1, h => omega

private theorem c16_0 : chunkMatch 16 0 1024 := by unfold chunkMatch; decide +kernel

private theorem lvl16 (c : Nat) (hc : 2048*c < unroll 16) :
    chunkMatch 16 (2048*c) (min 2048 (unroll 16-2048*c)) := by
  have hu : unroll 16 = 1024 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c16_0
  | k+1, h => omega

private theorem c17_0 : chunkMatch 17 0 1024 := by unfold chunkMatch; decide +kernel

private theorem lvl17 (c : Nat) (hc : 2048*c < unroll 17) :
    chunkMatch 17 (2048*c) (min 2048 (unroll 17-2048*c)) := by
  have hu : unroll 17 = 1024 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c17_0
  | k+1, h => omega

private theorem c18_0 : chunkMatch 18 0 2048 := by unfold chunkMatch; decide +kernel

private theorem lvl18 (c : Nat) (hc : 2048*c < unroll 18) :
    chunkMatch 18 (2048*c) (min 2048 (unroll 18-2048*c)) := by
  have hu : unroll 18 = 2048 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c18_0
  | k+1, h => omega

private theorem c19_0 : chunkMatch 19 0 2048 := by unfold chunkMatch; decide +kernel

private theorem lvl19 (c : Nat) (hc : 2048*c < unroll 19) :
    chunkMatch 19 (2048*c) (min 2048 (unroll 19-2048*c)) := by
  have hu : unroll 19 = 2048 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c19_0
  | k+1, h => omega

private theorem c20_0 : chunkMatch 20 0 2048 := by unfold chunkMatch; decide +kernel

private theorem c20_1 : chunkMatch 20 2048 2048 := by unfold chunkMatch; decide +kernel

private theorem lvl20 (c : Nat) (hc : 2048*c < unroll 20) :
    chunkMatch 20 (2048*c) (min 2048 (unroll 20-2048*c)) := by
  have hu : unroll 20 = 4096 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c20_0
  | 1, _ => exact c20_1
  | k+2, h => omega

private theorem c21_0 : chunkMatch 21 0 2048 := by unfold chunkMatch; decide +kernel

private theorem c21_1 : chunkMatch 21 2048 2048 := by unfold chunkMatch; decide +kernel

private theorem c21_2 : chunkMatch 21 4096 2048 := by unfold chunkMatch; decide +kernel

private theorem c21_3 : chunkMatch 21 6144 2048 := by unfold chunkMatch; decide +kernel

private theorem c21_4 : chunkMatch 21 8192 2048 := by unfold chunkMatch; decide +kernel

private theorem c21_5 : chunkMatch 21 10240 2048 := by unfold chunkMatch; decide +kernel

private theorem c21_6 : chunkMatch 21 12288 2048 := by unfold chunkMatch; decide +kernel

private theorem c21_7 : chunkMatch 21 14336 2048 := by unfold chunkMatch; decide +kernel

private theorem lvl21 (c : Nat) (hc : 2048*c < unroll 21) :
    chunkMatch 21 (2048*c) (min 2048 (unroll 21-2048*c)) := by
  have hu : unroll 21 = 16384 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c21_0
  | 1, _ => exact c21_1
  | 2, _ => exact c21_2
  | 3, _ => exact c21_3
  | 4, _ => exact c21_4
  | 5, _ => exact c21_5
  | 6, _ => exact c21_6
  | 7, _ => exact c21_7
  | k+8, h => omega

private theorem c22_0 : chunkMatch 22 0 2048 := by unfold chunkMatch; decide +kernel

private theorem c22_1 : chunkMatch 22 2048 2048 := by unfold chunkMatch; decide +kernel

private theorem c22_2 : chunkMatch 22 4096 2048 := by unfold chunkMatch; decide +kernel

private theorem c22_3 : chunkMatch 22 6144 2048 := by unfold chunkMatch; decide +kernel

private theorem c22_4 : chunkMatch 22 8192 2048 := by unfold chunkMatch; decide +kernel

private theorem c22_5 : chunkMatch 22 10240 2048 := by unfold chunkMatch; decide +kernel

private theorem c22_6 : chunkMatch 22 12288 2048 := by unfold chunkMatch; decide +kernel

private theorem c22_7 : chunkMatch 22 14336 2048 := by unfold chunkMatch; decide +kernel

private theorem lvl22 (c : Nat) (hc : 2048*c < unroll 22) :
    chunkMatch 22 (2048*c) (min 2048 (unroll 22-2048*c)) := by
  have hu : unroll 22 = 16384 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c22_0
  | 1, _ => exact c22_1
  | 2, _ => exact c22_2
  | 3, _ => exact c22_3
  | 4, _ => exact c22_4
  | 5, _ => exact c22_5
  | 6, _ => exact c22_6
  | 7, _ => exact c22_7
  | k+8, h => omega

private theorem c23_0 : chunkMatch 23 0 2048 := by unfold chunkMatch; decide +kernel

private theorem c23_1 : chunkMatch 23 2048 2048 := by unfold chunkMatch; decide +kernel

private theorem c23_2 : chunkMatch 23 4096 2048 := by unfold chunkMatch; decide +kernel

private theorem c23_3 : chunkMatch 23 6144 2048 := by unfold chunkMatch; decide +kernel

private theorem c23_4 : chunkMatch 23 8192 2048 := by unfold chunkMatch; decide +kernel

private theorem c23_5 : chunkMatch 23 10240 2048 := by unfold chunkMatch; decide +kernel

private theorem c23_6 : chunkMatch 23 12288 2048 := by unfold chunkMatch; decide +kernel

private theorem c23_7 : chunkMatch 23 14336 2048 := by unfold chunkMatch; decide +kernel

private theorem lvl23 (c : Nat) (hc : 2048*c < unroll 23) :
    chunkMatch 23 (2048*c) (min 2048 (unroll 23-2048*c)) := by
  have hu : unroll 23 = 16384 := by decide
  rw [hu] at hc ⊢
  match c, hc with
  | 0, _ => exact c23_0
  | 1, _ => exact c23_1
  | 2, _ => exact c23_2
  | 3, _ => exact c23_3
  | 4, _ => exact c23_4
  | 5, _ => exact c23_5
  | 6, _ => exact c23_6
  | 7, _ => exact c23_7
  | k+8, h => omega

theorem all_chunks (d : Fin 24) (c : Nat) (hc : 2048*c < unroll d) :
    chunkMatch d (2048*c) (min 2048 (unroll d-2048*c)) := by
  fin_cases d
  · exact lvl0 c hc
  · exact lvl1 c hc
  · exact lvl2 c hc
  · exact lvl3 c hc
  · exact lvl4 c hc
  · exact lvl5 c hc
  · exact lvl6 c hc
  · exact lvl7 c hc
  · exact lvl8 c hc
  · exact lvl9 c hc
  · exact lvl10 c hc
  · exact lvl11 c hc
  · exact lvl12 c hc
  · exact lvl13 c hc
  · exact lvl14 c hc
  · exact lvl15 c hc
  · exact lvl16 c hc
  · exact lvl17 c hc
  · exact lvl18 c hc
  · exact lvl19 c hc
  · exact lvl20 c hc
  · exact lvl21 c hc
  · exact lvl22 c hc
  · exact lvl23 c hc

private theorem limit : ∀ d : Fin 24, start d (unroll d) ≤ 259650 := by decide

theorem node_loaded (d : Fin 24) (i : Fin (unroll d)) :
    Loaded CommitSetup.im (CommitBlocks.addr (start d i)) (body d i) := by
  intro j s pc
  have mono : start d (i.val+1) ≤ start d (unroll d) := by
    unfold start
    gcongr <;> have := i.isLt <;> omega
  have max := limit d
  rw [next_start] at mono
  have fin : start d i+j.val < 259650 := by have := j.isLt;omega
  apply CommitSetup.fetch_at ⟨_,fin⟩ _ _ s
  · change s.pc = CommitBlocks.addr (start d i+j.val)
    unfold CommitBlocks.addr at pc ⊢
    rw [pc,←BitVec.ofNat_add]
    congr 1;omega
  · have hi := i.isLt
    rw [chunk_fetch d (2048*(i.val/2048)) (min 2048 (unroll d-2048*(i.val/2048))) i (by omega) (by omega) j
      (all_chunks d (i.val/2048) (by omega))];exact Atom.decoded _

end CommitGolfCandidate.Reconstruction.CommitParents.Image
