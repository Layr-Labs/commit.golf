import CommitGolfCandidate.W64CommitBoundary
import CommitGolfCandidate.TwoPermutationOpeningProofBytes
import CommitGolfCandidate.W64UpperLevels
import CommitGolfCandidate.W64RootCopy
import CommitGolfCandidate.W64SerializeAux
import CommitGolfCandidate.W64C7UpperHardAll
import CommitGolfCandidate.W64C7Format

/-! # Full `CommitLaw` for `W64-C7+d14+d8`

Splices:
- `W64.Outer` (`0..1024`)
- `W64.Block` (`0..1024`)
- `W64.Upper.level 15` (`d=15`, `32768..65535`, 238b canonical)
- `W64C7.UpperHard.hardAllTrace` (`d=14..8`, `256..32767`, `C7Tag` `Fin 7`, `1,505,325` cyc, `155,136` calls)
- `W64.Upper.levels 8` (`d=7..0`, `1..255`, 238b canonical)
- `W64.RootCopy` (`11` cyc)

Exact resources: **`503,981,447` cycles**, **`43,593,471` oracle calls**, exit `.success`.
-/
namespace CommitGolfCandidate.W64C7.Commit
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.Sampling
open Grouped (Key chainSalts wordPC)
open W64.Seg W64.Straight
abbrev TD := BitVec (8 * Grouped.actual.sizes.trapdoor)
open W64.Commit (start begin_regs begin_good upperStart upper_regs upper_cursor upper_pc initial_eq abi)
open W64C7.UpperHard (c7Heap HardMem hardAllTrace fixedHardAll)

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 400000
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode QuartetCommit.physicalHeap
private theorem fs_zero (o : Oracle) (s : MachineState) : W64.Upper.finalState o 0 s = s := rfl
private theorem fs_succ (o : Oracle) (k : Nat) (s : MachineState) : W64.Upper.finalState o (k + 1) s = W64.Upper.finalState o k (W64.Upper.fixedLevel o k s) := rfl
private theorem fl_def (o : Oracle) (k : Nat) (s : MachineState) : W64.Upper.fixedLevel o k s = W64.Upper.fixedPasses o k (2 * W64.Upper.count k - 1) (W64.Upper.groups k) (seq s (W64.Upper.cmds k)) := rfl
attribute [local irreducible] W64.Outer.outer W64.Outer.fixedOuter W64.Block.louter W64.Block.fixedLOuter
  W64.Upper.levels W64.Upper.finalState W64.Upper.levelTrace W64.Upper.fixedLevel
  hardAllTrace fixedHardAll Grouped.readyState rootPrefix

local instance {α : Type} : MeasurableSpace α := ⊤

/-! ### `c7Heap` matches `Format.c7HeapFrom` -/

theorem c7Heap_eq_c7HeapFrom (o : Oracle) (msg : Message) (salts : CompleteSaltTape) (j : Nat) :
    c7Heap o msg salts j =
      Format.c7HeapFrom o.compression (QuartetCommit.physicalHeap o msg salts) j := by
  by_cases h15 : 2^15 ≤ j
  · rw [UpperHard.c7Heap, dif_pos h15, Format.c7HeapFrom, dif_pos h15]
  · by_cases h8 : 2^8 ≤ j
    · rw [UpperHard.c7Heap, dif_neg h15, dif_pos h8, Format.c7HeapFrom, dif_neg h15, dif_pos h8]
      rw [c7Heap_eq_c7HeapFrom o msg salts (2 * j), c7Heap_eq_c7HeapFrom o msg salts (2 * j + 1)]
      unfold UpperHard.hardParent; dsimp only
      rw [UpperHard.hardChain_eq_keyAt]
    · by_cases h1 : 1 ≤ j
      · rw [UpperHard.c7Heap, dif_neg h15, dif_neg h8, dif_pos h1,
            Format.c7HeapFrom, dif_neg h15, dif_neg h8, dif_pos h1]
        rw [c7Heap_eq_c7HeapFrom o msg salts (2 * j), c7Heap_eq_c7HeapFrom o msg salts (2 * j + 1)]
      · rw [UpperHard.c7Heap, dif_neg h15, dif_neg h8, dif_neg h1,
            Format.c7HeapFrom, dif_neg h15, dif_neg h8, dif_neg h1]
termination_by 2^15 - j
decreasing_by
  all_goals omega

/-! ### Exact commit trace & resources -/

def lanePhase (s : MachineState) : W64.Seg.Trace := W64.Block.louter 0 1024 (seq s W64.Block.initOps)
def mid (o : Oracle) (m : Message) (k : Key) := W64.Outer.fixedOuter o 0 1024 (start m k)
def stage (o : Oracle) (m : Message) (k : Key) := W64.Block.fixedLOuter o 0 1024 (seq (mid o m k) W64.Block.initOps)

private theorem init_lat (s : MachineState) (r : W64.Outer.At s 1024) : W64.Block.LAt (seq s W64.Block.initOps) 0 := by
  have ix : W64.Tile.first 1024 = W64.Tile.boundary 1023 := by decide
  have msg : s.getReg .x10 = W64.Block.W 4294971448 := by rw [r.msg, ix, W64.Block.msg_value 1023]
  have h := W64.Block.init_regs s msg r.selector r.limit r.counter
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  rw [seq_pc, r.pc]; rfl

private theorem init_run (s : MachineState) (r : W64.Outer.At s 1024) :
    Runs W64.Group.img s (Pure.pure (seq s W64.Block.initOps)) 32 0 := by
  have pc : s.pc = wordPC 181047 := by rw [r.pc]; rfl
  exact W64.Straight.run W64.Group.img s W64.Block.initOps (show Listed W64.Group.img s.pc (ops W64.Block.initOps) from pc ▸ W64.Block.init_site)

def c7Phase (s : MachineState) : W64.Seg.Trace := do
  let u ← W64.Upper.levelTrace 15 (upperStart s)
  let v ← hardAllTrace u
  W64.Upper.levels 8 v

def c7Body (m : Message) (k : Key) : W64.Seg.Trace :=
  W64.Outer.outer 0 1024 (start m k) >>= fun s => lanePhase s >>= c7Phase

def c7Terminal (o : Oracle) (m : Message) (k : Key) : MachineState :=
  W64.Upper.finalState o 8 (fixedHardAll o (W64.Upper.fixedLevel o 15 (upperStart (stage o m k))))
private theorem c7Term_def (o : Oracle) (m : Message) (k : Key) : c7Terminal o m k = W64.Upper.finalState o 8 (fixedHardAll o (W64.Upper.fixedLevel o 15 (upperStart (stage o m k)))) := rfl

def c7Output (s : MachineState) : Execution :=
  ⟨.success, rootPrefix s 10, 503981447, 43593471⟩
private theorem c7Out_state (s : MachineState) : (c7Output s).state = rootPrefix s 10 := rfl

def c7CommitTrace (m : Message) : OracleComp World Execution := do
  let k ← liftM ($ᵗ Key : ProbComp Key)
  let s ← c7Body m k
  return c7Output s

private theorem upper15_steps : W64.Upper.levelSteps 15 = 196624 := by decide +kernel
private theorem upper8_steps : W64.Upper.stepTotal 8 = 1530 := by decide +kernel
private theorem upper8_calls : W64.Upper.callTotal 8 = 255 := by decide +kernel

private theorem phase_run (s : MachineState) (r : W64.Block.LAt s 1024) :
    Runs W64.Group.img s (c7Phase s) (5 + 196624 + UpperHard.totalSteps + 1530) (32768 + UpperHard.totalCalls + 255) := by
  have hpc15 : (upperStart s).pc = wordPC (W64.Upper.start 15) := by simpa [W64.Upper.start] using upper_pc s r
  have h15 := W64.Upper.level_run ⟨15, by decide⟩ (Or.inl rfl) (upperStart s) (upper_regs s r)
    (upper_cursor s r) hpc15
  have h15' := compose (next := fun u => hardAllTrace u >>= W64.Upper.levels 8) h15 (by
    intro u hu
    obtain ⟨ru, cu, pu⟩ := W64.Upper.level_post ⟨15, by decide⟩ (upperStart s) u (upper_regs s r)
      (upper_cursor s r) hpc15 hu
    have pu' : u.pc = wordPC 218238 := by simpa [W64.Upper.pcBefore, W64.Upper.start] using pu
    have hh := UpperHard.hard_all_run u ru (by simpa [W64.Upper.count] using cu) pu'
    exact compose hh (fun v hv => by
      obtain ⟨rv, cv, pv⟩ := UpperHard.hard_all_post u v ru (by simpa [W64.Upper.count] using cu) pu' hv
      have pv' : v.pc = W64.Upper.pcBefore 8 := by simpa [W64.Upper.pcBefore, W64.Upper.start] using pv
      exact W64.Upper.run_all 8 v (le_refl _) rv (fun _ => by simpa using cv) pv'))
  have init := W64.Commit.run_init s r
  have c := compose (next := fun u => W64.Upper.levelTrace 15 u >>= fun w => hardAllTrace w >>= W64.Upper.levels 8) init (by
    intro u hu; simp only [support_pure, Set.mem_singleton_iff] at hu; subst u
    rw [upper15_steps, upper8_steps, upper8_calls] at h15'
    simpa [W64.Upper.count, Nat.add_assoc, bind_assoc] using h15')
  simpa only [c7Phase, Nat.zero_add, pure_bind, Nat.add_assoc, bind_assoc] using c

private theorem lanes_phase_run (s : MachineState) (r : W64.Outer.At s 1024) :
    Runs W64.Group.img s (lanePhase s >>= c7Phase)
      (32 + W64.Block.lsteps 0 1024 + (5 + 196624 + UpperHard.totalSteps + 1530))
      (4032 * 1024 + (32768 + UpperHard.totalCalls + 255)) := by
  have i := init_run s r
  have l := W64.Block.louter_run 0 1024 (seq s W64.Block.initOps) (by decide) (init_lat s r)
  have il := compose (next := W64.Block.louter 0 1024) i (by
    intro u h; simp only [support_pure, Set.mem_singleton_iff] at h; subst u; exact l)
  rw [pure_bind, Nat.zero_add] at il
  exact compose il (fun t h => phase_run t (W64.Block.louter_post 0 1024 _ t (by decide) (init_lat s r) h))

theorem body_run (m : Message) (k : Key) :
    Runs W64.Group.img (start m k) (c7Body m k) 198827098 43593471 := by
  have a := W64.Outer.outer_run 0 1024 (start m k) (by decide) (begin_regs m k)
  have b := compose a (fun t h => lanes_phase_run t (W64.Outer.outer_post 0 1024 (start m k) t (by decide) (begin_regs m k) h))
  rw [UpperHard.exact_steps.1, UpperHard.exact_totals.2,
    show W64.Outer.steps 0 1024 = 185346047 by decide,
    show W64.Block.lsteps 0 1024 = 12863487 by decide] at b
  exact b

theorem body_post (m : Message) (k : Key) (t : MachineState) (hit : t ∈ support (c7Body m k)) :
    W64.Upper.BaseRegs t ∧ t.pc = wordPC 261252 := by
  rw [c7Body, mem_support_bind_iff] at hit
  obtain ⟨s, hs, h⟩ := hit
  have r := W64.Outer.outer_post 0 1024 (start m k) s (by decide) (begin_regs m k) hs
  rw [mem_support_bind_iff] at h
  obtain ⟨u, hu, h⟩ := h
  have ru := W64.Block.louter_post 0 1024 _ u (by decide) (init_lat s r) (by simpa only [lanePhase] using hu)
  rw [c7Phase, mem_support_bind_iff] at h
  obtain ⟨w, hw, h⟩ := h
  have hpc15u : (upperStart u).pc = wordPC (W64.Upper.start 15) := by simpa [W64.Upper.start] using upper_pc u ru
  obtain ⟨rw_, cw, pw⟩ := W64.Upper.level_post ⟨15, by decide⟩ (upperStart u) w (upper_regs u ru) (upper_cursor u ru) hpc15u hw
  have pw' : w.pc = wordPC 218238 := by simpa [W64.Upper.pcBefore, W64.Upper.start] using pw
  rw [mem_support_bind_iff] at h
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨rv, cv, pv⟩ := UpperHard.hard_all_post w v rw_ (by simpa [W64.Upper.count] using cw) pw' hv
  have pv' : v.pc = W64.Upper.pcBefore 8 := by simpa [W64.Upper.pcBefore, W64.Upper.start] using pv
  exact W64.Upper.post_all 8 v t (by decide) rv (fun _ => by simpa using cv) pv' h

theorem counted_body (o : Oracle) (m : Message) (k : Key) :
    o.run (c7Body m k) = pure (c7Terminal o m k, 43593471) := by
  rw [c7Body, oracle_run_bind, W64.Outer.counted_outer _ _ _ _ (by decide), pure_bind]
  dsimp only [lanePhase, c7Phase]
  rw [oracle_run_bind, W64.Block.counted_louter, pure_bind]
  dsimp only [c7Phase]
  rw [oracle_run_bind, W64.Upper.counted_level o ⟨15, by decide⟩, pure_bind]; dsimp only
  rw [oracle_run_bind, UpperHard.counted_hardAll, pure_bind]; dsimp only
  rw [W64.Upper.counted_all _ _ _ (by decide), pure_bind, upper8_calls, UpperHard.exact_totals.2]
  simp only [pure_bind]
  apply congrArg Pure.pure
  apply Prod.ext
  · simp only [c7Terminal, stage, mid, W64.Upper.count]
  · norm_num [W64.Upper.count]

attribute [local irreducible] c7Body c7Output c7Terminal

private theorem charge_body (segment : OracleComp World Execution) (tr : W64.Seg.Trace)
    (rest : MachineState → OracleComp World Execution)
    (price : segment = (do let t ← tr; let z ← rest t; return z.charge (198827098 + 7 * 43593471) 43593471))
    (ends : ∀ t ∈ support tr, rest t = Pure.pure ⟨.success, rootPrefix t 10, 11, 0⟩) :
    (do let z ← segment; return z.charge 41 0) = (do let s ← tr; return c7Output s) := by
  rw [price]
  simp only [bind_assoc, pure_bind]
  apply bind_congr_of_forall_mem_support
  intro t hit
  simp only [ends t hit, pure_bind, c7Output, Execution.charge]

private theorem finish_body (m : Message) (k : Key) (extra : Nat) :
    (do let z ← execute W64.Group.img (198827098 + (11 + extra)) (start m k) true
        return z.charge 41 0) = (do let s ← c7Body m k; return c7Output s) := by
  apply charge_body _ (c7Body m k) (fun s => execute W64.Group.img (11 + extra) s true) (body_run m k (11 + extra))
  intro s hit
  have ⟨r, pc⟩ := body_post m k s hit
  exact W64.execute_root_copy s pc r.heap r.out extra

private theorem from_loaded (m : Message) (extra : Nat) :
    execute W64.Group.img (38 + (198827098 + (11 + extra))) (W64.Commit.loaded m) true = c7CommitTrace m := by
  rw [W64.Setup.setup_run (W64.Commit.loaded m) (abi m)]
  unfold c7CommitTrace
  exact bind_congr (fun k => finish_body m k extra)

private theorem commit_run_eq (p : Submission) (m : Message) :
    p.run .commit m = execute (p.image .commit) (p.steps .commit) (p.initialState .commit m) true := rfl

theorem delivered (m : Message) : Artifact.submission.run .commit m = c7CommitTrace m := by
  let extra : Nat := 1073807360 - (38 + 198827098 + 11)
  have load := congrArg (fun s => execute W64.Group.img (Artifact.submission.steps .commit) s true) (initial_eq m)
  have fuel : Artifact.submission.steps .commit = 38 + (198827098 + (11 + extra)) := by decide
  have next := congrArg (fun n => execute W64.Group.img n (W64.Commit.loaded m) true) fuel
  exact (commit_run_eq Artifact.submission m).trans (load.trans (next.trans (from_loaded m extra)))

theorem resources (m : Message) (z : Execution) (hit : z ∈ support (Artifact.submission.run .commit m)) :
    z.exit = .success ∧ z.cycles = 503981447 ∧ z.oracleCalls = 43593471 := by
  rw [delivered] at hit
  simp only [c7CommitTrace, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hit
  obtain ⟨k, _, s, _, rfl⟩ := hit
  unfold c7Output; exact ⟨rfl, rfl, rfl⟩

theorem counted (o : Oracle) (m : Message) :
    o.run (Artifact.submission.run .commit m) =
      (do let k ← $ᵗ Key; return (c7Output (c7Terminal o m k), 43593471)) := by
  rw [delivered, c7CommitTrace, oracle_run_coins_bind]
  apply bind_congr; intro k
  rw [oracle_run_bind, counted_body, pure_bind]
  simp only [oracle_run_pure, pure_bind, Nat.add_zero]

/-! ### Physical heap proof (`d=7..0` generic over `c7Heap`) -/

private theorem row_content_c7 (o : Oracle) (heap : Nat → BitVec 256) (before : Memory)
    (hrec : ∀ n, 1 ≤ n → n < 256 → heap n = pad238 (o.compression (heap (2 * n + 1) ++ heap (2 * n))))
    (n : Nat) (positive : 0 < n) (hi : n < 256)
    (s : MachineState) (r : ParentRegs s n) (mask : s.getReg .x1 = 16383)
    (content : W64.Upper.LevelMem heap before n s) :
    W64.Upper.LevelMem heap before (n - 1) (W64.Upper.after s n (o.compression (parentInput s n))) := by
  let y := o.compression (parentInput s n)
  have stored := W64.Upper.row_memory s n y r mask (by omega)
  have val : pad238 y = heap n := by
    dsimp only [y]; rw [child_pair, content.nodes (2*n+1) (by omega) (by omega),
      content.nodes (2*n) (by omega) (by omega)]
    exact (hrec n (by omega) hi).symm
  have capacity : 8 * treeWord n + 32 ≤ 2^64 := by unfold treeWord; omega
  constructor
  · intro j jlo jhi
    unfold nodeDigest; rw [read_buffer_memory_congr _ _ stored]
    by_cases eq : j = n
    · subst j
      have w := write_bits_digest (bits := 256) s (8 * treeWord n) 0 (pad238 y) (by decide) (by decide)
      simp only [Nat.add_zero, Nat.mul_zero, BitVec.extractLsb'_eq_self] at w
      exact w.trans val
    · apply Eq.trans _ (content.nodes j (by omega) jhi)
      exact write_bits_read_outside s _ (8 * treeWord n) (8 * treeWord j) 32 capacity
        (by unfold treeWord; omega) (if lt : j < n then Or.inl (by unfold treeWord; omega) else Or.inr (by unfold treeWord; omega))
  · intro w lower upper
    rw [← read_word, read_buffer_memory_congr _ _ stored]
    exact (write_bits_read_outside (bits := 256) s (pad238 y) (8 * treeWord n) (8 * w) 8 capacity
      (by omega) (Or.inr (by unfold treeWord at *; omega))).trans
      ((read_word s w).trans (content.high w lower upper))

/-- `d=7..0` leaves `[512..131072)` completely untouched (even `c238` / `firstTag` bytes)! -/
private theorem levels_lt8_content (o : Oracle) (heap : Nat → BitVec 256) (before : Memory)
    (hrec : ∀ n, 1 ≤ n → n < 256 → heap n = pad238 (o.compression (heap (2 * n + 1) ++ heap (2 * n))))
    (k : Nat) (s : MachineState) (small : k ≤ 8) (r : W64.Upper.BaseRegs s)
    (cur : 0 < k → W64.Upper.Cursor s (2^k - 1)) (pc : s.pc = W64.Upper.pcBefore k)
    (content : W64.Upper.Retains heap before k s) :
    W64.Upper.Retains heap before 0 (W64.Upper.finalState o k s) ∧
    (∀ j, 2^k ≤ j → j < 2^17 → nodeDigest (W64.Upper.finalState o k s) j = nodeDigest s j) := by
  induction k generalizing s with
  | zero => rw [fs_zero]; exact ⟨content, fun _ _ _ => rfl⟩
  | succ k ih =>
    let d : Fin 16 := ⟨k, by omega⟩
    have hcnt_eq : W64.Upper.count k = 2^k := rfl
    have gm := W64.Upper.geometry d
    have hp : s.pc = wordPC (W64.Upper.start k) := by simpa [W64.Upper.pcBefore] using pc
    have next : 2^(k+1) = 2 * W64.Upper.count k := by rw [Nat.pow_succ, Nat.mul_comm]; rfl
    have ce : W64.Upper.Cursor s (2 * W64.Upper.count k - 1) := by rw [← next]; exact cur (by omega)
    let t := seq s (W64.Upper.cmds k)
    have reg := W64.Upper.setup_post d s r ce
    have m0 : W64.Upper.LevelMem heap before (2 * W64.Upper.count k - 1) t :=
      W64.Upper.level_mem_congr (W64.Upper.setup_readonly d s)
        ⟨fun j lo hi => content.nodes j (by rw [next]; omega) hi, content.high⟩
    have hrows_c (m n left : Nat) (x : MachineState) (low : m ≤ n) (hi : n < 256)
        (rx : W64.Upper.RowRegs x (W64.Upper.flag k) n left)
        (mx : W64.Upper.LevelMem heap before n x) :
        W64.Upper.LevelMem heap before (n - m) (W64.Upper.fixedRows o m n x) ∧
        (∀ j, n < j → j < 2^17 → nodeDigest (W64.Upper.fixedRows o m n x) j = nodeDigest x j) := by
      induction m generalizing n x with
      | zero => exact ⟨mx, fun _ _ _ => rfl⟩
      | succ m ihm =>
        let y := o.compression (parentInput x n)
        have good := row_content_c7 o heap before hrec n (by omega) hi x rx.toParentRegs rx.mask mx
        have st_ := W64.Upper.row_memory x n y rx.toParentRegs rx.mask (by omega)
        have ⟨r', keep⟩ := ihm (n - 1) (W64.Upper.after x n y) (by omega) (by omega)
          (W64.Upper.post_row x _ n y left (by omega) rx) good
        refine ⟨by simpa [W64.Upper.fixedRows, show n - 1 - m = n - (m + 1) by omega] using r', ?_⟩
        intro j jlo jhi
        rw [W64.Upper.fixedRows, keep j (by omega) jhi]
        unfold nodeDigest; rw [read_buffer_memory_congr _ _ st_]
        exact write_bits_read_outside x _ (8 * treeWord n) (8 * treeWord j) 32 (by unfold treeWord; omega)
          (by unfold treeWord; omega) (Or.inr (by unfold treeWord; omega))
    have hpass_c (n g : Nat) (x : MachineState) (ent : W64.Upper.PassEntry k n g x)
        (lim : g ≤ W64.Upper.groups k) (inv : n + 1 = W64.Upper.count k + g * W64.Upper.width k)
        (mx : W64.Upper.LevelMem heap before n x) :
        W64.Upper.LevelMem heap before (W64.Upper.count k - 1) (W64.Upper.fixedPasses o k n g x) ∧
        (∀ j, n < j → j < 2^17 → nodeDigest (W64.Upper.fixedPasses o k n g x) j = nodeDigest x j) := by
      induction g generalizing n x with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero] at inv
        exact ⟨by simpa [W64.Upper.fixedPasses, show n = W64.Upper.count k - 1 by omega] using mx,
               fun _ _ _ => rfl⟩
      | succ g ihg =>
        have inv1 := inv; rw [Nat.succ_mul] at inv1
        have hhi : n < 256 := by
          have h2c : 2 * W64.Upper.count k ≤ 256 := by
            have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : k + 1 ≤ 8)
            rw [next] at this; exact this
          have le : (g + 1) * W64.Upper.width k ≤ W64.Upper.groups k * W64.Upper.width k := Nat.mul_le_mul_right _ lim
          have hgw : W64.Upper.groups k * W64.Upper.width k = W64.Upper.count k := gm.2.2.2.2.2.2.1.symm
          omega
        have hcp : 0 < W64.Upper.count k := gm.1
        have ⟨rm, km⟩ := hrows_c (W64.Upper.width k) n (W64.Upper.count k - 1) x (by omega) hhi (ent.live (by omega)) mx
        let rowsEnd := W64.Upper.fixedRows o (W64.Upper.width k) n x
        let u := W64.Upper.fixedTurn o k n (g + 1) x
        have rowsHit : rowsEnd ∈ support (W64.Upper.rows (W64.Upper.width k) n x) := by
          apply writer_support (o.world.withAddCost Oracle.callCost) _ (rowsEnd, W64.Upper.width k)
          change (_, _) ∈ support (o.run (W64.Upper.rows (W64.Upper.width k) n x)); rw [W64.Upper.counted_rows]; simp [rowsEnd]
        have hit : u ∈ support (W64.Upper.turn k n (g + 1) x) := by
          apply writer_support (o.world.withAddCost Oracle.callCost) _ (u, W64.Upper.width k)
          change (_, _) ∈ support (o.run (W64.Upper.turn k n (g + 1) x)); rw [W64.Upper.counted_turn]; simp [u]
        have sp : x.pc = wordPC (W64.Upper.head k) := by simpa only [Nat.succ_ne_zero, ite_false] using ent.pc
        have hwp : 0 < W64.Upper.width k := by
          have hgw' : W64.Upper.groups k * W64.Upper.width k = W64.Upper.count k := gm.2.2.2.2.2.2.1.symm
          by_contra h0; simp [show W64.Upper.width k = 0 by omega] at hgw'; omega
        obtain ⟨r', p'⟩ := W64.Upper.rows_post (W64.Upper.flag k) _ n _ _ x rowsEnd (ent.live (by omega)) sp (by omega) rowsHit
        have endM : u.mem = rowsEnd.mem := (W64.Upper.edge_post d _ _ rowsEnd (by omega) lim r' p').2.1
        have ⟨rf, kf⟩ := ihg (n - W64.Upper.width k) u (W64.Upper.turn_post d _ _ _ _ lim inv ent hit) (by omega) (by omega)
          (W64.Upper.level_mem_congr endM rm)
        exact ⟨rf, fun j jlo jhi => (kf j (by omega) jhi).trans ((read_buffer_memory_congr u rowsEnd endM _ _).trans (km j jlo jhi))⟩
    have hgw_d : W64.Upper.groups k * W64.Upper.width k = W64.Upper.count k := gm.2.2.2.2.2.2.1.symm
    have hpos_g : 0 < W64.Upper.groups k := by
      have hc : 0 < W64.Upper.count k := gm.1
      by_contra h0; simp [show W64.Upper.groups k = 0 by omega] at hgw_d; omega
    have hhead_d : W64.Upper.start k + (W64.Upper.cmds k).length = W64.Upper.head k := by
      unfold W64.Upper.head; rw [W64.Upper.setup_len d]
    have hpc_t : t.pc = wordPC (W64.Upper.head k) := by
      have h1 : t.pc = wordPC (W64.Upper.start k) + BitVec.ofNat 64 (4 * (W64.Upper.cmds k).length) := by
        rw [seq_pc, hp]
      have h2 : wordPC (W64.Upper.start k) + BitVec.ofNat 64 (4 * (W64.Upper.cmds k).length) = wordPC (W64.Upper.head k) := by
        unfold wordPC; rw [← BitVec.ofNat_add]; congr 1; omega
      exact h1.trans h2
    have ent : W64.Upper.PassEntry k (2 * W64.Upper.count k - 1) (W64.Upper.groups k) t :=
      ⟨reg.toBaseRegs, by rw [ite_eq_right (by omega)]; exact hpc_t,
       reg.cursor, fun _ => reg⟩
    have ⟨rl, kl⟩ := hpass_c (2 * W64.Upper.count k - 1) (W64.Upper.groups k) t ent (le_refl _)
      (by have hcp : 0 < W64.Upper.count k := gm.1; omega) m0
    have ret' : W64.Upper.Retains heap before k (W64.Upper.fixedLevel o k s) :=
      ⟨fun j lo hi => by rw [fl_def]; exact rl.nodes j (by rw [hcnt_eq] at *; have : 1 ≤ 2^k := Nat.one_le_two_pow; omega) hi, by rw [fl_def]; exact rl.high⟩
    have hhit : W64.Upper.fixedLevel o k s ∈ support (W64.Upper.levelTrace k s) := by
      apply writer_support (o.world.withAddCost Oracle.callCost) _ (W64.Upper.fixedLevel o k s, W64.Upper.count k)
      change (_, _) ∈ support (o.run (W64.Upper.levelTrace k s)); rw [W64.Upper.counted_level o d]; simp [d]
    obtain ⟨regs, cu, pt⟩ := W64.Upper.level_post d s _ r ce hp hhit
    have ⟨rf, kf⟩ := ih (W64.Upper.fixedLevel o k s) (by omega) regs (fun _ => cu) pt ret'
    rw [fs_succ]
    exact ⟨rf, fun j jlo jhi => (kf j (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : k ≤ k + 1); omega) jhi).trans
      (by rw [fl_def]; exact (kl j (by rw [hcnt_eq] at *; omega) (by omega)).trans (read_buffer_memory_congr t s (W64.Upper.setup_readonly d s) _ _))⟩

/-- `c7Retained`: exact trapdoor specification produced by `W64-C7+d14+d8` commit. -/
def nodeDigest_td (td : TD) (n : Nat) : BitVec 256 := td.extractLsb' (256 * n) 256

structure C7Retained (o : Oracle) (m : Message) (k : Key) (td : TD) : Prop where
  lanes : ∀ g, 65536 ≤ g → g < 131072 → ∀ i, i < 5 →
    nodeDigest_td td (g + W64.Slots.indexSlot g i) =
      QuartetCommit.physicalHeap o m (chainSalts o k) (W64.Slots.indexAt g (W64.Slots.localNode i))
  low : ∀ n, 0 < n → n < 512 →
    Opening.trapdoorHeap (s := Grouped.actual) td n = c7Heap o m (chainSalts o k) n
  mid_c238 : ∀ n, 512 ≤ n → n < 65536 →
    GradedParent.C2.T.Rows.c238 (Opening.trapdoorHeap (s := Grouped.actual) td n) =
      GradedParent.C2.T.Rows.c238 (c7Heap o m (chainSalts o k) n)
  high : ∀ n, 65536 ≤ n → n < 131072 →
    Opening.trapdoorHeap (s := Grouped.actual) td n = c7Heap o m (chainSalts o k) n
  groups : ∀ g, g < 4194304 →
    Grouped.trapdoorGroupReply td g =
      o.permutation (quartetEncode (Quartet.quartetPayload
        (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m (chainSalts o k)) g))
  saved : ∀ j : Fin 3, Grouped.savedKey td j = k.extractLsb' (64 * j.val) 64

private theorem readCommit_mid (s : Submission) (sz : s.sizes = ⟨5100273664, 8959041024⟩)
    (lay : s.layout = ⟨4096, 4294971392, 4294971424, 9395245088, 9529462880, 13824430176⟩) (e : Execution) :
    (s.readCommit e).1 = readBuffer e.state 4294971392 32 ∧
    (s.readCommit e).2.toNat = (readBuffer e.state 4294971424 5100273664).toNat := by
  unfold Submission.readCommit; rw [lay]
  exact ⟨rfl, by rw [sz]⟩

theorem readCommit_eq_actual (e : Execution) :
    Artifact.submission.readCommit e = Grouped.actual.readCommit e := by
  have ha := readCommit_mid Artifact.submission rfl rfl e
  have hb := readCommit_mid Grouped.actual rfl rfl e
  exact Prod.ext (ha.1.trans hb.1.symm) (BitVec.eq_of_toNat_eq (ha.2.trans hb.2.symm))

private theorem physical_actual (o : Oracle) (m : Message) (k : Key) :
    let result := Grouped.actual.readCommit (c7Output (c7Terminal o m k))
    result.1 = c7Heap o m (chainSalts o k) 1 ∧ C7Retained o m k result.2 := by
  let salts := chainSalts o k
  let s0 := mid o m k
  have hit0 : s0 ∈ support (W64.Outer.outer 0 1024 (start m k)) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (s0, (38356 * 1024 : Nat))
    change (_, _) ∈ support (o.run (W64.Outer.outer 0 1024 (start m k))); rw [W64.Outer.counted_outer _ _ _ _ (by decide)]; simp [s0, mid]
  have r0 := W64.Outer.outer_post 0 1024 (start m k) s0 (by decide) (begin_regs m k) hit0
  have good0 := W64.Outer.outer_content o m k 0 1024 (start m k) (by decide) (begin_regs m k) (begin_good o m k)
  let s1 := seq s0 W64.Block.initOps
  have r1 := init_lat s0 r0
  have good1 : Grouped.Good o k m s1.getReg (memoryView s1) (W64.Tile.first 1024) :=
    W64.good_after_parents o k m s0.getReg s1.getReg (memoryView s0) (memoryView s1) _ (by decide) (by decide) good0
      (fun w top low _ => W64.Straight.outside s0 W64.Block.initOps w low top)
  let s := stage o m k
  have hit : s ∈ support (W64.Block.louter 0 1024 s1) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (s, (4032 * 1024 : Nat))
    change (_, _) ∈ support (o.run (W64.Block.louter 0 1024 s1)); rw [W64.Block.counted_louter]; simp [s, stage, s1, s0]
  have r := W64.Block.louter_post 0 1024 s1 s (by decide) r1 hit
  have ⟨good, nodes⟩ := W64.Block.louter_content o m k 0 1024 s1 (by decide) r1 good1 (W64.Commit.empty_roots o m k _)
  let upper := upperStart s
  have init16 : W64.Upper.Retains (QuartetCommit.physicalHeap o m salts) (memoryView s) 16 upper := by
    constructor
    · intro j lo hi
      apply (read_buffer_memory_congr upper s (W64.Commit.unchanged s) _ _).trans
      have eq := nodes j lo hi 0 (by decide)
      simp [W64.Slots.indexSlot, W64.Slots.indexAt, W64.Slots.localNode] at eq
      exact eq
    · intro w _ _; change upper.mem _ = s.mem _; rw [show upper.mem = s.mem from W64.Commit.unchanged s]
  -- Level 15 (unchanged W64)
  let u15 := W64.Upper.fixedLevel o 15 upper
  have hpc15s : upper.pc = wordPC (W64.Upper.start 15) := by simpa [upper, W64.Upper.start] using upper_pc s r
  have ret15 := W64.Upper.level_content o m salts (memoryView s) ⟨15, by decide⟩ upper
    (upper_regs s r) (upper_cursor s r) hpc15s init16
  have hit15 : u15 ∈ support (W64.Upper.levelTrace 15 upper) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (u15, W64.Upper.count 15)
    change (_, _) ∈ support (o.run (W64.Upper.levelTrace 15 upper)); rw [W64.Upper.counted_level o ⟨15, by decide⟩]; simp [u15]
  obtain ⟨r15, c15, p15⟩ := W64.Upper.level_post ⟨15, by decide⟩ upper u15 (upper_regs s r) (upper_cursor s r) hpc15s hit15
  have p15' : u15.pc = wordPC 218238 := by simpa [W64.Upper.pcBefore, W64.Upper.start] using p15
  have hm15 : HardMem (c7Heap o m salts) (memoryView s) 32767 u15 :=
    ⟨fun j lo _ hi => (ret15.nodes j (by change 2^15 ≤ j; omega) (by omega)).trans (UpperHard.c7Heap_ge15 o m salts j (by omega)).symm,
     fun j lo hi => by rw [ret15.nodes j (by change 2^15 ≤ j; omega) (by omega), UpperHard.c7Heap_ge15 o m salts j (by omega)],
     fun j lo hi => (ret15.nodes j (by change 2^15 ≤ j; omega) (by omega)).trans (UpperHard.c7Heap_ge15 o m salts j (by omega)).symm,
     ret15.high⟩
  -- Levels 14..8 (C7Tag Fin 7)
  let u8 := fixedHardAll o u15
  have hm8 := UpperHard.hard_all_content o m salts (memoryView s) u15 r15 (by simpa [W64.Upper.count] using c15) p15' hm15
  have hit8 : u8 ∈ support (hardAllTrace u15) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (u8, UpperHard.totalCalls)
    change (_, _) ∈ support (o.run (hardAllTrace u15)); rw [UpperHard.counted_hardAll]; simp [u8]
  obtain ⟨r8, c8, p8⟩ := UpperHard.hard_all_post u15 u8 r15 (by simpa [W64.Upper.count] using c15) p15' hit8
  have p8' : u8.pc = W64.Upper.pcBefore 8 := by simpa [W64.Upper.pcBefore, W64.Upper.start] using p8
  -- Levels 7..0 (heap8 matches c7Heap on j < 512 and j ≥ 65536, matches u8 on [512..65536))
  let heap8 : Nat → BitVec 256 := fun j => if 512 ≤ j ∧ j < 65536 then nodeDigest u8 j else c7Heap o m salts j
  have hrec8 : ∀ n, 1 ≤ n → n < 256 → heap8 n = pad238 (o.compression (heap8 (2 * n + 1) ++ heap8 (2 * n))) := by
    intro n h1 h256
    simp only [heap8, show ¬ (512 ≤ n ∧ n < 65536) by omega,
      show ¬ (512 ≤ 2 * n + 1 ∧ 2 * n + 1 < 65536) by omega,
      show ¬ (512 ≤ 2 * n ∧ 2 * n < 65536) by omega, ite_false]
    exact UpperHard.c7Heap_lt8 o m salts n h1 h256
  have ret8 : W64.Upper.Retains heap8 (memoryView s) 8 u8 :=
    ⟨fun j lo hi => by
      dsimp only [heap8]
      by_cases hmid : 512 ≤ j ∧ j < 65536
      · rw [if_pos hmid]
      · rw [if_neg hmid]
        by_cases h16 : 65536 ≤ j
        · exact hm8.lanes j h16 hi
        · exact hm8.fresh j (by omega) (by omega) (by omega),
     hm8.high⟩
  have ⟨ret0, kept8⟩ := levels_lt8_content o heap8 (memoryView s) hrec8 8 u8 (le_refl _) r8 (fun _ => by simpa using c8) p8' ret8
  let term := c7Terminal o m k
  have term_eq : term = W64.Upper.finalState o 8 u8 := c7Term_def o m k
  have termHit : term ∈ support (c7Body m k) := by
    apply writer_support (o.world.withAddCost Oracle.callCost) _ (term, (43593471 : Nat))
    change (term, (43593471 : Nat)) ∈ support (o.run (c7Body m k)); rw [counted_body]; simp [term]
  have endRegs := (body_post m k term termHit).1
  let out := Grouped.actual.readCommit (c7Output term)
  have hser := W64.serializeAux term heap8 o
    (pinnedFullLeafDigests (BiPermutation.equiv Block o.permutation) m salts) k
    (c7Output term) (c7Out_state term) endRegs.heap endRegs.out
    (fun n pos hi => by rw [term_eq]; exact ret0.nodes n (by omega) (by omega))
    (W64.Commit.keep_ready _ _ _ s _ (W64.Commit.ready o m k s good) (fun w lo hi =>
      by rw [term_eq]; exact ret0.high w (by unfold Grouped.unitFloor Grouped.cellFirst at lo; omega) hi))
  have hroot : out.1 = c7Heap o m salts 1 := by
    rw [hser.1]; simp [heap8, salts]; rfl
  refine ⟨hroot, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g lo hi i h
    let n := g + W64.Slots.indexSlot g i
    have cap : 65536 ≤ n ∧ n < 5200000 := by unfold n W64.Slots.indexSlot W64.Slots.stripe; split <;> omega
    have htd : out.2 = readBuffer (rootPrefix term 10) 4294971424 Grouped.actual.sizes.trapdoor := by
      change (readBuffer (c7Output term).state 4294971424 Grouped.actual.sizes.trapdoor) = _
      rw [c7Out_state]
    have slice := read_buffer_slice (rootPrefix term 10) 4294971424 Grouped.actual.sizes.trapdoor (32 * n) 32
      (by change 32 * n + 32 ≤ 5100273664; omega)
    rw [show 8 * (32 * n) = 256 * n by omega, show 4294971424 + 32 * n = 8 * treeWord n by unfold treeWord; omega] at slice
    unfold nodeDigest_td
    rw [htd, slice, RV64.root_preserves_heap_buffer term endRegs.out _ 32 (by unfold treeWord; omega) (by unfold treeWord; omega) (by decide)]
    apply Eq.trans _ (nodes g lo hi i h)
    change readBuffer term (8 * treeWord n) 32 = readBuffer s (8 * treeWord n) 32
    apply RV64.aligned_buffer_eq _ _ _ (by decide)
    intro j hj
    rw [term_eq]
    apply (ret0.high (treeWord n + j) (by unfold treeWord; omega) (by unfold treeWord; omega)).trans
    have w := read_digest_word s (8 * treeWord n) j (by omega) hj
    simpa only [memoryView, wordAddress, Nat.mul_add] using w.symm
  · intro n pos hi
    rw [hser.2.1 n pos (by omega)]; simp [heap8, show ¬ (512 ≤ n ∧ n < 65536) by omega, salts]
  · intro n lo hi
    rw [hser.2.1 n (by omega) (by omega)]; simp only [heap8, lo, hi, and_self, ite_true]
    exact hm8.c238_ok n (by omega) hi
  · intro n lo hi
    rw [hser.2.1 n (by omega) hi]; simp [heap8, show ¬ (512 ≤ n ∧ n < 65536) by omega, salts]
  · intro g hg; exact hser.2.2.1 g hg
  · intro j; exact hser.2.2.2 j

theorem physical (o : Oracle) (m : Message) (k : Key) :
    let result := Artifact.submission.readCommit (c7Output (c7Terminal o m k))
    result.1 = c7Heap o m (chainSalts o k) 1 ∧ C7Retained o m k result.2 := by
  show (Artifact.submission.readCommit (c7Output (c7Terminal o m k))).1 = _ ∧ _
  rw [readCommit_eq_actual]; exact physical_actual o m k

noncomputable def c7Stash (o : Oracle) (m : Message) (k : Key) : TD :=
  (Grouped.actual.readCommit (c7Output (c7Terminal o m k))).2

end CommitGolfCandidate.W64C7.Commit
