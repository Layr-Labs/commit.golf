import CommitGolfCandidate.F64BOpenHead
import CommitGolfCandidate.F64BPreEnd
import CommitGolfCandidate.F64BPrime
import CommitGolfCandidate.F64BIdentity
import CommitGolfCandidate.C3POpeningFacts

namespace CommitGolfCandidate.F64.BOpening
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp
open TwoPermutationPrototype TwoPermutationPrototype.RV64 TwoPermutationPrototype.PackedOpening
open TwoPermutationPrototype.PackedOpening.Prepass TwoPermutationPrototype.PackedCertificate
open TwoPermutationPrototype.RV64.C3P (pInput pLeaves replyW)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 140000
set_option pp.maxSteps 1000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

private theorem openDataEq : (machineB.image .opening).data = (donorB.image .opening).data := by
  change ArtifactEncoding.decode 8 F64BImage.openingData = ArtifactEncoding.decode 8 F64BDonor.openingData
  have h : F64BImage.openingData = F64BDonor.openingData := rfl
  rw [h]

private theorem initialData (donor : Submission) (c p : Image) (h : p.data = (donor.image .opening).data)
    (td : donor.scheme.Trapdoor) (ps : Positions) :
    (program donor c p).initialState .opening (td,ps) = donor.initialState .opening (td,ps) := by
  simp only [Submission.initialState, Submission.inputBuffers, Riscv.dataBase, program, h] <;> rfl

theorem initOpenEq (td : machineB.scheme.Trapdoor) (ps : Positions) :
    machineB.initialState .opening (td, ps) = donorB.initialState .opening (td, ps) :=
  initialData donorB (F64BImage.submission.image .commit) (F64BImage.submission.image .opening) openDataEq td ps

theorem open_fuel_fits (ps : Positions) (len : Nat) :
    13 + (10 + 252 * ps.card) + (prepassSteps ps.card - 1) + restSteps ps len ≤ 17179934720 := by
  have cardinal : ps.card ≤ 16777216 := by
    have bound : ps.card ≤ LENGTH := by simpa [Index] using Finset.card_le_univ ps
    exact bound
  have cap := opening_cap_cycles_bound (Opening.groupsBefore ps ps.card)
  have tail : R1b.Opening.tailSteps ps.card len ≤ 11192 := by
    unfold R1b.Opening.tailSteps; split_ifs <;> omega
  unfold prepassSteps restSteps restCycles
  omega

private theorem rebuildFromReady (q : MachineState) (ps : Positions)
    (r : PreReady q ps.card (preIdx ps)) : RebuildEntry .B ps (q.setPC (pc 12697)) := by
  refine ⟨rfl, r.x16, r.positive, r.x8, r.x9, ?_⟩
  intro j hj
  have present : j < ps.card := by simpa only [Finset.length_sort] using hj
  rw [read_buffer_memory_congr (q.setPC (pc 12697)) q rfl,
      show 8187289632 + 8*j = 8*(IW+j) by unfold IW; omega, read_one_word, r.idxMem j present]
  simp only [preIdx, dif_pos present] <;> rfl

theorem rebuildEntryOf (td : donorB.scheme.Trapdoor) (ps : Positions) (pos : 0 < ps.card) :
    RebuildEntry .B ps ((setupPrefix (donorB.initialState .opening (td, ps)) 12).setPC (pc 12697)) :=
  rebuildFromReady _ ps (pre_ready donorB paired_opening_abi.toOpeningLayout td ps pos)

private theorem preservedInput (s : Submission) (lay : Opening.OpeningLayout s)
    (td : BitVec (8*s.sizes.trapdoor)) (ps : Positions) (pos : 0 < ps.card) :
    readBuffer ((setupPrefix (s.initialState .opening (td,ps)) 12).setPC (pc 12697))
      Opening.trapdoorBase s.sizes.trapdoor = td := by
  let init := s.initialState .opening (td,ps)
  have nonempty : init.getReg .x16 ≠ 0#64 :=
    (show init.getReg .x16 = BitVec.ofNat 64 ps.card from rfl) ▸ nonempty_count ps pos
  have mem : ((setupPrefix init 12).setPC (pc 12697)).mem = init.mem :=
    (setup12_registers init nonempty).2.2.2.2.2.2.2.2.2.2.2
  have slice := Opening.input_trapdoor_slice s lay td ps 0 s.sizes.trapdoor (by rw [lay.trapdoorSize]; omega)
  exact (read_buffer_memory_congr _ init mem _ _).trans (by
    simpa only [Nat.add_zero, Nat.mul_zero, BitVec.extractLsb'_eq_self] using slice)

theorem inputTrapdoorEq (td : donorB.scheme.Trapdoor) (ps : Positions) (pos : 0 < ps.card) :
    readBuffer ((setupPrefix (donorB.initialState .opening (td, ps)) 12).setPC (pc 12697)) tdBase tdBytes = td :=
  preservedInput donorB paired_opening_abi.toOpeningLayout td ps pos

end CommitGolfCandidate.F64.BOpening
