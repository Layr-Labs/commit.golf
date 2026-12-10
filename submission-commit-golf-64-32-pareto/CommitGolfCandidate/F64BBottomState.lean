import CommitGolfCandidate.F64DetUnique
import CommitGolfCandidate.F64BWordContent
import CommitGolfCandidate.F64BLeafTiles
import CommitGolfCandidate.F64BPostorder
import CommitGolfCandidate.F64BEntry
import CommitGolfCandidate.F64BLow
import CommitGolfCandidate.F64BIdentity

namespace CommitGolfCandidate.F64.BBottom
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp TwoPermutationPrototype TwoPermutationPrototype.Sampling
open TwoPermutationPrototype.RV64 TwoPermutationPrototype.RV64.C3P
open TwoPermutationPrototype.RV64.C3Leaves (memoryView_congr)
open CommitGolfCandidate (read_buffer_memory_congr read_buffer_slice initial_input_byte inputByte aligned_byte)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 220000
set_option pp.maxSteps 1000
set_option autoImplicit false
attribute [local irreducible] execute readBuffer writeBits ArtifactEncoding.decode

abbrev commitImg : Image := F64BImage.submission.image .commit

/-! ### Uniqueness of deterministic runs and macroblock transition -/

open Classical in
noncomputable def postStep (o : Oracle) (m : Nat) (s : MachineState) : MachineState :=
  if h : ∃ t, DetRun o commitImg s (25248 + if m + 1 = 2048 then 2 else 3) t
      (81696 + if m + 1 = 2048 then 2 else 3) 8064 then
    Classical.choose h
  else s

noncomputable def macroStep (o : Oracle) (m : Nat) (s : MachineState) (ws : List PairWord) : MachineState :=
  postStep o m (BFirstPairs.leafBlockDet o m s ws)

noncomputable def macroStates (o : Oracle) : Nat → MachineState → List (List PairWord) → MachineState
  | _, s, [] => s
  | m, s, ws :: rest => macroStates o (m + 1) (macroStep o m s ws) rest

def setupState (msg : Message) : MachineState :=
  Entry.runOpsC ((machineB.initialState .commit msg).setPC (cpc 10272)) Entry.ops

noncomputable def bottomState (o : Oracle) (msg : Message) (w : List (List PairWord)) : MachineState :=
  macroStates o 0 (setupState msg) w

theorem macroStates_append (o : Oracle) (m : Nat) (s : MachineState)
    (a b : List (List PairWord)) :
    macroStates o m s (a ++ b) = macroStates o (m + a.length) (macroStates o m s a) b := by
  induction a generalizing m s with
  | nil => simp [macroStates]
  | cons x xs ih =>
    simp only [List.cons_append, macroStates, List.length_cons]
    rw [ih, show m + 1 + xs.length = m + (xs.length + 1) by omega]

/-! ### Register invariant and probabilistic macroblock execution -/

structure LoopRegsB (s : MachineState) (m : Nat) : Prop where
  pc : s.pc = if m = 2048 then cpc 142047 else cpc 10291
  x8 : s.getReg .x8 = 4294971392
  x9 : s.getReg .x9 = 4294971424
  x10 : s.getReg .x10 = wordAddress (E0 (4 * m))
  x17 : s.getReg .x17 = 2097152
  x20 : s.getReg .x20 = wordAddress (D0 (4 * m) - 25)
  x21 : s.getReg .x21 = wordAddress (D0 8192 - 25)
  x22 : s.getReg .x22 = W (tdBase + 32 * (2 ^ 18 + 128 * m))
  x27 : s.getReg .x27 = 16383

private def halfAt (pairs : Nat → Nat → BitVec 512) (idx : Nat) : BitVec 256 :=
  let b := pairs (idx/64) ((idx%64)/2)
  if idx%2=0 then b.extractLsb' 0 256 else b.extractLsb' 256 256

private theorem joinHalves (pairs : Nat → Nat → BitVec 512) (g i : Nat) (hi : i<32) :
    pairs g i = halfAt pairs (64*g+2*i+1) ++ halfAt pairs (64*g+2*i) := by
  unfold halfAt
  have h1 : (64 * g + 2 * i + 1) / 64 = g := by omega
  have h2 : ((64 * g + 2 * i + 1) % 64) / 2 = i := by omega
  have h3 : (64 * g + 2 * i + 1) % 2 ≠ 0 := by omega
  have h4 : (64 * g + 2 * i) / 64 = g := by omega
  have h5 : ((64 * g + 2 * i) % 64) / 2 = i := by omega
  have h6 : (64 * g + 2 * i) % 2 = 0 := by omega
  simp only [h1, h2, h3, h4, h5, h6, ite_false, ite_true]
  exact (BitVec.extractLsb'_append_extractLsb' (w:=256) (len:=256) (x:=pairs g i)).symm

def trivialLeaves (s : MachineState) (m : Nat) := halfAt (fun g i => readBuffer s (BPostorder.groupRep m g + 400*i) 64)

theorem trivialLeaves_ok (s : MachineState) (m g : Nat) (_hg : g < 128) (i : Nat) (hi : i < 32) :
    readBuffer s (BPostorder.groupRep m g + 400*i) 64 =
      trivialLeaves s m (64*g+2*i+1) ++ trivialLeaves s m (64*g+2*i) :=
  joinHalves (fun g i => readBuffer s (BPostorder.groupRep m g + 400*i) 64) g i hi

theorem postStep_spec (o : Oracle) (m : Nat) (hm : m < 2048) (leaves : Nat → BitVec 256)
    (s : MachineState)
    (hpc : s.pc = cpc 116796)
    (hx5 : s.getReg .x5 = 0) (hx8 : s.getReg .x8 = 4294971392) (hx9 : s.getReg .x9 = 4294971424)
    (hx12 : s.getReg .x12 = wordAddress (D0 (4 * (m + 1)) - 25))
    (hx17 : s.getReg .x17 = 2097152)
    (hx18 : s.getReg .x18 = wordAddress (E0 (4 * m)))
    (hx20 : s.getReg .x20 = wordAddress (D0 (4 * m) - 25))
    (hx21 : s.getReg .x21 = wordAddress (D0 8192 - 25))
    (hx22 : s.getReg .x22 = W (tdBase + 32 * (2 ^ 18 + 128 * m)))
    (hx27 : s.getReg .x27 = 16383)
    (hrep : ∀ g < 128, ∀ i < 32, readBuffer s (BPostorder.groupRep m g + 400 * i) 64 =
      leaves (64 * g + 2 * i + 1) ++ leaves (64 * g + 2 * i)) :
    let t := postStep o m s
    let latchSteps := if m + 1 = 2048 then 2 else 3
    DetRun o commitImg s (25248 + latchSteps) t (81696 + latchSteps) 8064 ∧
      LoopRegsB t (m + 1) ∧
      t.getReg .x5 = 0 ∧ t.getReg .x11 = 64 ∧ t.getReg .x13 = 0 ∧
      (∀ a n, a + n ≤ 2 ^ 64 → (a + n ≤ BPostorder.groupArena m 0 ∨ BPostorder.groupArena m 0 + 32 * 145 ≤ a) →
        readBuffer t a n = readBuffer s a n) ∧
      (∀ g < 128, readBuffer t (BPostorder.groupArena m g) 32 =
        node (parent .B o.compression) (fun i => leaves (64 * g + i)) 6 0) := by
  obtain ⟨t, rT, pcT, x8T, x9T, x10T, x17T, x20T, x21T, x22T, x5T, x11T, x13T, x27T, frT, rootsT⟩ :=
    BPostorder.runPostorderAndLatch o m hm leaves s hpc hx5 hx8 hx9 hx12 hx17 hx18 hx20 hx21 hx22 hx27 hrep
  have hex : ∃ t', DetRun o commitImg s (25248 + if m + 1 = 2048 then 2 else 3) t'
      (81696 + if m + 1 = 2048 then 2 else 3) 8064 := ⟨t, rT⟩
  have hEq : postStep o m s = t := by
    unfold postStep
    rw [dif_pos hex]
    exact detRun_unique (Classical.choose_spec hex) rT
  rw [hEq]
  exact ⟨rT, ⟨pcT, x8T, x9T, x10T, x17T, x20T, x21T, x22T, x27T⟩, x5T, x11T, x13T, frT, rootsT⟩

/-! ### Initial setup facts -/

theorem setup_regs (msg : Message) : LoopRegsB (setupState msg) 0 := by
  let s0 := (machineB.initialState .commit msg).setPC (cpc 10272)
  have h10 : s0.getReg .x10 = 4096 := rfl
  have h11 : s0.getReg .x11 = 4294971392 := rfl
  have h12 : s0.getReg .x12 = 4294971424 := rfl
  have hr := Entry.headerRegs s0 h11 h12
  have hpc : (setupState msg).pc = cpc 10291 := by
    change cpc 10272 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = cpc 10291
    decide
  refine ⟨hpc, hr.1, hr.2.1, ?_, hr.2.2.2.2.2.2.1, ?_, ?_, ?_, hr.2.2.2.2.2.1⟩
  · exact hr.2.2.2.2.2.2.2.trans (h10.trans (by decide))
  · exact hr.2.2.1.trans (by decide)
  · exact hr.2.2.2.1.trans (by decide)
  · exact hr.2.2.2.2.1.trans (by decide)

private theorem initHeaderMem (t : MachineState) :
    (Entry.runOpsC (t.setPC (cpc 10272)) Entry.ops).mem = t.mem := rfl

private theorem setup_mem (msg : Message) : (setupState msg).mem = (machineB.initialState .commit msg).mem :=
  initHeaderMem (machineB.initialState .commit msg)

private theorem initial_zero_td (msg : Message) (a : Nat) (ha : a < tdBytes) :
    readBuffer (machineB.initialState .commit msg) (tdBase + a) 1 = 0 := by
  have hb : (machineB.initialState .commit msg).getByte (BitVec.ofNat 64 (tdBase + a)) = 0 := by
    rw [initial_input_byte machineB .commit msg (tdBase + a) (by unfold tdBase tdBytes at *; omega)]
    unfold inputByte
    have hout : ¬ (machineB.layout.message ≤ tdBase + a ∧ tdBase + a < machineB.layout.message + LENGTH * (LEAF_SIZE / 8)) := by
      change ¬ (4096 ≤ tdBase + a ∧ tdBase + a < 4096 + 16777216 * 256)
      unfold tdBase; omega
    simp only [Submission.inputBuffers, List.find?_cons, List.find?_nil, messageBuffer, hout, decide_false]
    split
    · have hlen : (machineB.image .commit).data.length = 0 := by
        change (ArtifactEncoding.decode 8 F64BImage.commitData).length = 0
        simp only [ArtifactEncoding.length_decode]
      rw [List.getElem?_eq_none (by omega)]; rfl
    · rfl
  simp only [readBuffer, Finset.sum_range_one, Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, hb,
    BitVec.toNat_zero]; rfl

/-! ### Deterministic memory content induction across all 2,048 macroblocks -/

structure MemInv (o : Oracle) (msg : Message) (w : List (List PairWord)) (m : Nat) (s : MachineState) : Prop where
  regs : LoopRegsB s m
  postRegs : 0 < m → s.getReg .x5 = 0 ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0
  msgs : ∀ j (hj : j < 2 ^ 24), 8192 * m ≤ j →
    (window (memoryView s) (512 + 32 * j) : Words 32) = messageWords msg ⟨j, hj⟩
  reps : ∀ j (hj : j < 2 ^ 24), j < 8192 * m →
    readBuffer s (tdBase + replyOffset + 200 * j) 200 = reply o msg (pairedSaltTape w.flatten) ⟨j, hj⟩
  roots : ∀ q, q < 128 * m →
    readBuffer s (tdBase + 32 * (2 ^ 18 + q)) 32 = heap referenceB o msg (pairedSaltTape w.flatten) (2 ^ 18 + q)
  zeros : ∀ a, a < tdBytes →
    (a < 32 * 2 ^ 18 ∨ (32 * (2 ^ 18 + 128 * m + 17) ≤ a ∧ a < replyOffset) ∨ replyOffset + 200 * LENGTH ≤ a) →
    readBuffer s (tdBase + a) 1 = 0

theorem memInv_zero (o : Oracle) (msg : Message) (w : List (List PairWord)) :
    MemInv o msg w 0 (setupState msg) := by
  refine ⟨setup_regs msg, fun h => by omega, ?_, fun _ _ h => by omega, fun _ h => by omega, ?_⟩
  · intro j hj _
    rw [memoryView_congr (setup_mem msg)]
    exact message_window machineB rfl msg j hj
  · intro a ha _
    rw [read_buffer_memory_congr _ _ (setup_mem msg)]
    exact initial_zero_td msg a ha

end CommitGolfCandidate.F64.BBottom
