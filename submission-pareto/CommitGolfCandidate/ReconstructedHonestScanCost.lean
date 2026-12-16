import CommitGolfCandidate.ReconstructedHonestCapStages
import CommitGolfCandidate.ReconstructedHonestCapPrices

/-!
# Path-sensitive price of one cap scan step

One step of the cap scan (words 1470..1469) costs 17 cycles only when the pair
has exactly one occupied child, the only case that increments the pending
counter `x20`; otherwise it costs at most 10.  `checkR` is
`HonestBlocks.check` whose cutpoint test also sees the budget left on that
path, and `soundR` composes it with a continuation bound that may depend on the
reachable end state, as `HonestCuts.bounded` does.
-/

namespace CommitGolfCandidate.Reconstruction.HonestScanCost
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp HonestFlow HonestRegisters HonestAbstract HonestCuts
open HonestBlocks (readOp prune pruned plain fetch_op)
open HonestCapStages (stops file pending)
open HonestCapPrices (Budget)
open CommitBlocks (addr)

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
attribute [local irreducible] ArtifactEncoding.decode

def checkR {n : Nat} (packed : ArtifactEncoding.Packed n) (cut : Word → Bool)
    (post : Word → Known → Nat → Bool) (keep : Word → Reg → Bool) : Nat → Word → Known → Nat → Bool
  | 0, _, _, _ => false
  | h+1, pc, m, budget =>
    match readOp packed pc with
    | none => false
    | some op => plain op && direct op && decide (price op ≤ budget) &&
      (destinations pc m op).all fun next =>
        let facts := prune (keep next) (update m op)
        if cut next then post next facts (budget-price op) else checkR packed cut post keep h next facts (budget-price op)

theorem soundR {n : Nat} (packed : ArtifactEncoding.Packed n) (im : Image)
    (code : im.code = ArtifactEncoding.decode 32 packed) (small : 4096+4*n < 2^64)
    (cut : Word → Bool) (post : Word → Known → Nat → Bool) (keep : Word → Reg → Bool)
    (coins : Bool) (tail : Nat) (height : Nat) :
    ∀ (pc : Word) (m : Known) (budget : Nat), checkR packed cut post keep height pc m budget = true →
    ∀ (s : MachineState), s.pc = pc → Agrees s m →
    (∀ t, Reaches im coins cut s t → ∀ m' rem, post t.pc m' rem = true → Agrees t m' →
      ∀ f r, r ∈ support (execute im f t coins) → r.cycles ≤ rem+tail) →
    ∀ (fuel : Nat) (r : Execution), r ∈ support (execute im fuel s coins) → r.cycles ≤ budget+tail := by
  induction height with
  | zero => intro _ _ _ checked; cases checked
  | succ h ih =>
    intro pc m budget checked s atPC agrees boundary fuel r run
    cases fuel with
    | zero => simp only [execute,support_pure,Set.mem_singleton_iff] at run; subst r; exact Nat.zero_le _
    | succ f =>
      cases opAt : readOp packed pc with
      | none => simp [checkR,opAt] at checked
      | some op =>
        simp only [checkR,opAt,Bool.and_eq_true,decide_eq_true_eq] at checked
        obtain ⟨⟨⟨notCall,direct'⟩,priceBound⟩,next⟩ := checked
        have noCall : op ≠ .base .ECALL := by rintro rfl; cases notCall
        have fetch := fetch_op packed im code small s op (atPC ▸ opAt)
        rw [show f+1=1+f by omega,execute_add,mem_support_bind_iff] at run
        obtain ⟨mid,first,rest⟩ := run
        have ⟨fee,progress⟩ := one im s op m coins fetch noCall direct' agrees mid first
        by_cases cont : mid.exit = .unfinished
        · simp only [resume,cont,ite_true,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at rest
          obtain ⟨out,remain,rfl⟩ := rest
          obtain ⟨target,stronger⟩ := progress cont
          rw [atPC] at target
          have edge := List.all_eq_true.mp next mid.state.pc target
          let m' := prune (keep mid.state.pc) (update m op)
          have consistent : Agrees mid.state m' := pruned _ _ stronger _
          cases done : cut mid.state.pc with
          | true =>
            have accept : post mid.state.pc m' (budget-price op) = true := by simpa only [done,ite_true] using edge
            have b := boundary _ (.hit first cont done) _ _ accept consistent f out remain
            change mid.cycles+out.cycles ≤ _
            omega
          | false =>
            have more : checkR packed cut post keep h mid.state.pc m' (budget-price op) = true := by
              simpa only [done,Bool.false_eq_true,ite_false] using edge
            have b := ih _ _ _ more mid.state rfl consistent
              (fun t w => boundary t (.more first cont done w)) f out remain
            change mid.cycles+out.cycles ≤ _
            omega
        · simp only [resume,cont,ite_false,support_pure,Set.mem_singleton_iff] at rest
          subst r; omega

/-- At the scan guard, either the counter was incremented, or it is unchanged
and at least 7 of the 17 cycles are left. -/
def scanPost (p : Nat) (pc : Word) (m : Known) (rem : Nat) : Bool :=
  pc == addr 1469 && (m .x20 == some (BitVec.ofNat 64 (p+1)) ||
    (m .x20 == some (BitVec.ofNat 64 p) && decide (7 ≤ rem)))

def scanChecked (p : Nat) : Bool :=
  checkR Artifact.openingCode stops (scanPost p) (fun _ r => r == .x20) 17 (addr 1470) (file (pending p)) 17

theorem scan_table : ∀ p : Fin 257, scanChecked p.val = true := by decide +kernel

private theorem agrees_pending (s : MachineState) (p : Nat) (counter : s.getReg .x20 = BitVec.ofNat 64 p) :
    Agrees s (file (pending p)) := by
  intro r v eq
  by_cases key : Reg.x20 = r
  · subst r; simp only [file,pending,ite_true,Option.some.injEq] at eq; exact eq ▸ counter
  · simp [file,pending,key] at eq

/-- One scan step costs at most 17 cycles if it increments the counter and at
most 10 otherwise, on top of a continuation that may differ between the two. -/
theorem scan_cost (p : Fin 257) (s : MachineState) (coins : Bool) (pc : s.pc = addr 1470)
    (counter : s.getReg .x20 = BitVec.ofNat 64 p.val) (T0 T1 : Nat) (le : T0 ≤ T1+7)
    (same : ∀ t, Reaches (Artifact.submission.image .opening) coins stops s t →
      t.getReg .x20 = BitVec.ofNat 64 p.val → Budget t coins T0)
    (more : ∀ t, Reaches (Artifact.submission.image .opening) coins stops s t →
      t.getReg .x20 = BitVec.ofNat 64 (p.val+1) → Budget t coins T1) :
    Budget s coins (17+T1) := by
  intro fuel r run
  have b := soundR Artifact.openingCode (Artifact.submission.image .opening) (Eq.refl (ArtifactEncoding.decode 32 _))
    (by decide) stops (scanPost p.val) (fun _ r => r == .x20) coins T1 17 (addr 1470) _ 17 (scan_table p) s pc
    (agrees_pending s p.val counter) (by
      intro t path m' rem accept agree f r run
      simp only [scanPost,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at accept
      rcases accept.2 with up | ⟨flat,room⟩
      · have := more t path (agree _ _ up) f r run; omega
      · have := same t path (agree _ _ flat) f r run; omega) fuel r run
  omega

end CommitGolfCandidate.Reconstruction.HonestScanCost
