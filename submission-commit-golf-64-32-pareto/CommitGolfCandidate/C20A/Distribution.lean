import CommitGolfCandidate.C20A.Trail
import CommitGolfCandidate.Wave1B.Semantics
import CommitGolfCandidate.GradedReference.CountingCoins

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! No independence assumption about intermediate machine states.
The whole tape is sampled in one go. At a draw, split exactly one head
off the remaining independent function table. -/
open GradedParent GradedTwoPermutation.Sampling
local instance discreteTape {α : Type} : MeasurableSpace α := ⊤
noncomputable local instance tapeSampler {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] :
    SampleableType (ι → α) := by
  classical
  exact SampleableType.ofFintype _

abbrev Table (n : Nat) := Fin n → Salt

theorem headTail {α : Type} (n : Nat) (k : Table (n+1) → ProbComp α) :
    (($ᵗ Table (n+1)) >>= k) =ᵈ
    (do let v ← $ᵗ Salt
        let rest ← $ᵗ Table n
        k (Fin.cons v rest)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Salt)
  apply (uniform_transport_bind (transportOfEquiv e.symm) k).trans
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc,pure_bind]
  rfl

theorem fixedCoins (o : Oracle) {α β : Type} (coins : ProbComp α)
    (k : α → OracleComp World β) :
    fixedOracleRun o ((liftM coins : OracleComp World α) >>= k) =
      (coins >>= fun v => fixedOracleRun o (k v)) := by
  simp only [fixedOracleRun,oracle_run_coins_bind,map_bind]

def outputMem (e : Execution) := view e.state

theorem uncharge (o : Oracle) (z : OracleComp World Execution) (c k : Nat) :
    outputMem <$> fixedOracleRun o (z >>= fun r => pure (r.charge c k)) =
    outputMem <$> fixedOracleRun o z := by
  rw [bind_pure_comp,fixed_oracle_run_map,Functor.map_map];rfl

theorem monotoneFollow {o : Oracle} {w : Salts} {f : Nat} {s : MachineState}
    {q k : Nat} {m : Mem} (h : follow o w f s q = some (k,m)) : q ≤ k := by
  induction f generalizing s q with
  | zero => contradiction
  | succ f ih =>
    rw [follow] at h
    repeat' first | contradiction | split at h | exact ih h | exact Nat.le_trans (Nat.le_succ _) (ih h) | exact Nat.le_trans (by omega) (ih h) | (cases h; rfl) | omega

def split256 : BitVec 256 ≃ Salt × Salt where
  toFun v := (v.extractLsb' 0 128, v.extractLsb' 128 128)
  invFun p := p.2 ++ p.1
  left_inv v := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h : j < 128
    · simp [h, hj]
    · simp [h, show j - 128 < 128 by omega, show 128 + (j - 128) = j by omega, hj]
  right_inv p := by
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and,
        Nat.zero_add, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and,
        show ¬(128 + j < 128) by omega, show 128 + j - 128 = j by omega, ↓reduceIte]

theorem twoHeads {α : Type} (n : Nat) (k : Table (n+2) → ProbComp α) :
    (($ᵗ Table (n+2)) >>= k) =ᵈ
    (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
      ($ᵗ Table n) >>= fun rest =>
        k (Fin.cons (v.extractLsb' 0 128) (Fin.cons (v.extractLsb' 128 128) rest))) := by
  have h1 := headTail (n+1) k
  refine h1.trans ?_
  have h2 : (($ᵗ Salt) >>= fun v0 => ($ᵗ Table (n+1)) >>= fun r => k (Fin.cons v0 r)) =ᵈ
      (($ᵗ Salt) >>= fun v0 => ($ᵗ Salt) >>= fun v1 => ($ᵗ Table n) >>= fun rest =>
        k (Fin.cons v0 (Fin.cons v1 rest))) := by
    apply EvalDistEq.bind_right; intro v0
    exact headTail n (fun r => k (Fin.cons v0 r))
  refine h2.trans ?_
  have h3 := uniform_transport_bind (transportOfEquiv split256.symm) (fun p =>
      ($ᵗ Table n) >>= fun rest => k (Fin.cons p.1 (Fin.cons p.2 rest)))
  refine EvalDistEq.trans ?_ h3
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  rfl

def drawCode (f : Nat) (s : MachineState) (bytes : Nat) : OracleComp World Execution := do
  let v ← liftM ($ᵗ BitVec (8*bytes) : ProbComp (BitVec (8*bytes)))
  let result ← execute img f (writeBits s (s.getReg .x10) v) true
  return result.charge (1+(bytes+7)/8) 0

theorem sampleFollow (o : Oracle) (f : Nat) (s : MachineState) (q n : Nat)
    (source : Table n → Salts) (g : Table n → Mem)
    (align : ∀ t (i : Fin n), source t (q+i.val) = t i)
    (tr : ∀ t, follow o (source t) f s q = some (q+n,g t)) :
    (outputMem <$> fixedOracleRun o (execute img f s true)) =ᵈ
      (($ᵗ Table n) >>= fun t => pure (g t)) := by
  induction f generalizing s q n source g with
  | zero => have z := tr (fun _ => 0);contradiction
  | succ f ih =>
    simp only [follow] at tr
    rw [execute]
    split
    · rename_i h;have u := tr (fun _ => 0);simp [h] at u
    · rename_i h
      simp only [h] at tr
      split
      · rename_i tag
        simp only [tag,↓reduceIte] at tr
        split
        · rename_i hx;have u := tr (fun _ => 0);simp [hx] at u
        · rename_i x hx
          simp only [hx] at tr
          rw [fixed_oracle_run_public,uncharge]
          exact ih (answer o s x) q n source g align tr
      · rename_i nz
        simp only [nz,↓reduceIte] at tr
        split
        · rename_i tag
          simp only [tag,↓reduceIte] at tr
          by_cases hst : s.getReg .x10 = 0
          · simp only [hst,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at tr
            have eq : g = fun _ => view s := funext fun t => (tr t).2.symm
            rw [eq,fixed_oracle_run_pure,map_pure]
            let : MeasurableSpace Mem := ⊤
            exact (EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)).symm
          · have u := tr (fun _ => 0);rw [ite_eq_right hst] at u;contradiction
        · rename_i ne
          simp only [ne,↓reduceIte] at tr
          split
          · rename_i ok
            simp only [ok,↓reduceIte] at tr
            by_cases len : (s.getReg .x11).toNat = 32
            · simp only [len,↓reduceIte] at tr
              match n with
              | 0 =>
                have u := tr (fun _ => 0)
                have small := monotoneFollow u
                omega
              | 1 =>
                have u := tr (fun _ => 0)
                have small := monotoneFollow u
                omega
              | n+2 =>
                change (outputMem <$> fixedOracleRun o (drawCode f s (s.getReg .x11).toNat)) =ᵈ _
                rw [len,drawCode]
                rw [fixedCoins,map_bind]
                apply EvalDistEq.trans _ (twoHeads n (fun t => pure (g t))).symm
                apply EvalDistEq.bind_right
                intro v
                let v0 : Salt := v.extractLsb' 0 128
                let v1 : Salt := v.extractLsb' 128 128
                have hv : v = v1 ++ v0 := by
                  have := split256.left_inv v; simpa [split256, v0, v1] using this.symm
                rw [uncharge]
                conv_lhs => rw [hv]
                exact ih (writeBits s (s.getReg .x10) (v1 ++ v0)) (q+2) n
                  (fun rest => source (Fin.cons v0 (Fin.cons v1 rest)))
                  (fun rest => g (Fin.cons v0 (Fin.cons v1 rest)))
                  (fun t i => by
                    rw [show q+2+i.val=q+i.succ.succ.val by rw [Fin.val_succ,Fin.val_succ];omega,
                      align,Fin.cons_succ,Fin.cons_succ])
                  (fun t => by
                    have a0 : source (Fin.cons v0 (Fin.cons v1 t)) q = v0 := by
                      simpa only [Fin.val_zero,add_zero,Fin.cons_zero] using
                        align (Fin.cons v0 (Fin.cons v1 t)) 0
                    have a1 : source (Fin.cons v0 (Fin.cons v1 t)) (q+1) = v1 := by
                      simpa only [Fin.val_succ,Fin.val_zero,Nat.zero_add,Fin.cons_succ,Fin.cons_zero] using
                        align (Fin.cons v0 (Fin.cons v1 t)) (Fin.succ 0)
                    have e := tr (Fin.cons v0 (Fin.cons v1 t))
                    rw [a0,a1,show q+(n+2)=q+2+n by omega] at e
                    exact e)
            · have u := tr (fun _ => 0);simp [len] at u
          · rename_i no;have u := tr (fun _ => 0);rw [ite_eq_right no] at u;contradiction
    · rename_i ins ne h
      simp only [h] at tr
      split
      · rename_i hx;have u := tr (fun _ => 0);simp [hx] at u
      · rename_i y hy
        simp only [hy] at tr
        rw [uncharge]
        exact ih y q n source g align tr


end C20A
