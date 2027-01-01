import CommitGolfCandidate.P93.Hiding93
import CommitGolfCandidate.P93.Spec

/-! # P93 hiding: `builder93` is a cap build of 28 cap-shaped forward queries

`capBuild93` asks the 22 level-1 windows (over the height-17 nodes, stored by `narrowStore`),
then the 5 level-2 windows, then the root window, and assembles `heap93`.  Every window is
cap-shaped: byte 174 carries the level constant, and byte 198 is byte 22 of the sixth child,
which is zero for a `narrowStore` node and for a missing child. -/
namespace GradedParent.P93
open CommitGolf GradedParent GradedParent.C8 GradedTwoPermutation.Sampling
open GradedTwoPermutation.Sampling.C18
open GradedParent.C2.T GradedParent.C2.T.Rows

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ### Asking a list of windows -/

/-- Ask every window of `ws` in order; continue with the 256-bit prefixes of the answers. -/
def askAll {β : Type} : List Block → (List Digest → CapBuild β) → CapBuild β
  | [], k => k []
  | w :: ws, k => .ask w (fun a => askAll ws (fun ds => k (a.extractLsb' 0 256 :: ds)))

theorem askAll_eval {β : Type} (f : Block → Block) (ws : List Block) (k : List Digest → CapBuild β) :
    (askAll ws k).eval f = (k (ws.map fun w => (f w).extractLsb' 0 256)).eval f := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change (askAll ws (fun ds => k ((f w).extractLsb' 0 256 :: ds))).eval f = _
    rw [ih]
    rfl

theorem askAll_good {β : Type} (ws : List Block) (k : List Digest → CapBuild β) (m : Nat)
    (shaped : ∀ w ∈ ws, CapShaped w) (rest : ∀ ds, (k ds).Good m) :
    (askAll ws k).Good (ws.length + m) := by
  induction ws generalizing k with
  | nil => simp only [List.length_nil, Nat.zero_add]; exact rest []
  | cons w ws ih =>
    refine ⟨by simp, shaped w (by simp), fun a => ?_⟩
    have h := ih (fun ds => k (a.extractLsb' 0 256 :: ds)) (fun w' hw => shaped w' (by simp [hw]))
      (fun ds => rest _)
    simpa [List.length_cons, Nat.add_sub_cancel, Nat.succ_add] using h

/-! ### Window shape -/

theorem capWindow_getLsbD (level : Nat) (cs : List Digest) (i : Nat) :
    (capWindow level cs).getLsbD i =
      BitVec.getLsbD (w64 (capChild cs 5) 2 ++ w64 (capChild cs 5) 3 ++ w64 (capChild cs 5) 1 ++ capConst level ++
        w64 (capChild cs 5) 0 ++ capChild cs 4 ++ capChild cs 3 ++ capChild cs 2 ++ capChild cs 1 ++
        capChild cs 0) i := rfl

theorem capWindow_174 (level : Nat) (cs : List Digest) :
    (capWindow level cs).extractLsb' 1392 5 = (capConst level).extractLsb' 48 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', capWindow_getLsbD]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp only [w64, BitVec.getLsbD_extractLsb', Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceLT, ↓reduceIte, decide_true, decide_false, Bool.true_and, Bool.false_and, Nat.reduceMul]

theorem capWindow_198 (level : Nat) (cs : List Digest) :
    (capWindow level cs).extractLsb' 1584 5 = (capChild cs 5).extractLsb' 176 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', capWindow_getLsbD]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp only [w64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceLT, ↓reduceIte, decide_true, decide_false, Bool.true_and, Bool.false_and, Nat.reduceMul]

theorem capConst_low (level : Nat) (hl : 1 ≤ level ∧ level ≤ 3) :
    (capConst level).extractLsb' 48 5 ≠ 0 := by
  obtain ⟨h1, h3⟩ := hl
  interval_cases level <;> decide

theorem narrowStore_176 (reply : State) : (narrowStore reply).extractLsb' 176 5 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  have h : (narrowStore reply).getLsbD (176 + i) =
      BitVec.getLsbD ((0 : BitVec 18) ++ (swapW23 reply).extractLsb' 0 238) (176 + i + 64) := by
    unfold narrowStore
    rw [swapW23_getLsbD _ _ (by omega), if_neg (by omega), if_pos (by omega)]
  rw [h, BitVec.getLsbD_append, if_neg (by omega)]
  simp

theorem capWindow_shaped (level : Nat) (cs : List Digest) (hl : 1 ≤ level ∧ level ≤ 3)
    (h5 : (capChild cs 5).extractLsb' 176 5 = 0) : CapShaped (capWindow level cs) := by
  refine ⟨?_, ?_⟩
  · rw [capWindow_174]; exact capConst_low level hl
  · rw [capWindow_198, h5]; decide

theorem capChild_short (cs : List Digest) (h : cs.length ≤ 5) : capChild cs 5 = 0 := by
  unfold capChild
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem height17_narrow (compress : Compression) (leaves : DigestTape) (c : Nat) (hc : c < 128) :
    ∃ reply, gradedHeap93 compress leaves (128 + c) = narrowStore reply := by
  have hL : LENGTH = 16777216 := rfl
  rw [gradedHeap93, dif_pos (show 0 < 128 + c ∧ 128 + c < LENGTH by omega),
    if_neg (show ¬(256 ≤ 128 + c ∧ 128 + c < 65536) by omega),
    if_pos (show 128 + c < LENGTH / 2 by omega), if_pos (show 128 + c < 524288 by omega)]
  exact ⟨_, rfl⟩

theorem tWindow_child5 (compress : Compression) (leaves : DigestTape) (j : Nat) :
    (capChild ((tChildren j).map fun c => gradedHeap93 compress leaves (128 + c)) 5).extractLsb' 176 5 = 0 := by
  unfold capChild
  rw [List.getD_eq_getElem?_getD]
  cases h : ((tChildren j).map fun c => gradedHeap93 compress leaves (128 + c))[5]? with
  | none => rfl
  | some d =>
    simp only [Option.getD_some]
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    have hlt : n < 128 := by
      unfold tChildren at hn
      exact of_decide_eq_true (List.mem_filter.mp hn).2
    obtain ⟨reply, hr⟩ := height17_narrow compress leaves n hlt
    rw [hr]
    exact narrowStore_176 reply

/-! ### The cap build of `builder93` -/

/-- The heap with the cap slots read from the answers. -/
def heapOf (compress : Compression) (leaves : DigestTape) (ts us : List Digest) (root : Digest)
    (node : Nat) : Digest :=
  if 128 ≤ node then gradedHeap93 compress leaves node
  else if 32 ≤ node ∧ node < 54 then ts.getD (node - 32) 0
  else if 16 ≤ node ∧ node < 21 then us.getD (node - 16) 0
  else if node = 1 then root
  else 0

def tWindows (compress : Compression) (leaves : DigestTape) : List Block :=
  (List.range 22).map fun j => capWindow 1 ((tChildren j).map fun c => gradedHeap93 compress leaves (128 + c))

def uWindows (ts : List Digest) : List Block :=
  (List.range 5).map fun k => capWindow 2 ((uChildren k).map fun j => ts.getD j 0)

def rootChildren (us : List Digest) : List Digest := (List.range 5).map fun k => us.getD k 0

def capBuild93 : CapBuilder := fun compress positions salts leaves =>
  askAll (tWindows compress leaves) fun ts =>
    askAll (uWindows ts) fun us =>
      askAll [capWindow 3 (rootChildren us)] fun rs =>
        let heap := heapOf compress leaves ts us (rs.getD 0 0)
        .ret (heap 1, c4Proof93 heap positions salts)

theorem capBuild93_good (compress : Compression) (positions : Positions)
    (salts : OpenedSalts120 positions) (leaves : DigestTape) :
    (capBuild93 compress positions salts leaves).Good 28 := by
  have e : 28 = (tWindows compress leaves).length + (5 + (1 + 0)) := by simp [tWindows]
  rw [e]
  apply askAll_good
  · intro w hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
    exact capWindow_shaped 1 _ (by omega) (tWindow_child5 compress leaves j)
  intro ts
  have e2 : 5 + (1 + 0) = (uWindows ts).length + (1 + 0) := by simp [uWindows]
  rw [e2]
  apply askAll_good
  · intro w hw
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
    refine capWindow_shaped 2 _ (by omega) ?_
    rw [capChild_short]
    · rfl
    simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  intro us
  have e3 : 1 + 0 = [capWindow 3 (rootChildren us)].length + 0 := rfl
  rw [e3]
  apply askAll_good
  · intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    refine capWindow_shaped 3 _ (by omega) ?_
    rw [capChild_short]
    · rfl
    simp [rootChildren]
  intro rs
  exact trivial

theorem capBuild93_eval (compress : Compression) (f : Block → Block) (positions : Positions)
    (salts : OpenedSalts120 positions) (leaves : DigestTape) :
    (capBuild93 compress positions salts leaves).eval f = builder93 compress f positions salts leaves := by
  have hts : (tWindows compress leaves).map (fun w => (f w).extractLsb' 0 256) =
      (List.range 22).map (tNode compress f leaves) := by
    simp only [tWindows, List.map_map]; rfl
  have hus (ts : List Digest) (hts' : ts = (List.range 22).map (tNode compress f leaves)) :
      (uWindows ts).map (fun w => (f w).extractLsb' 0 256) =
        (List.range 5).map (uNode compress f leaves) := by
    subst hts'
    simp only [uWindows, List.map_map]
    apply List.map_congr_left
    intro k _
    have hc : (uChildren k).map (fun j => ((List.range 22).map (tNode compress f leaves)).getD j 0) =
        (uChildren k).map (tNode compress f leaves) := by
      apply List.map_congr_left
      intro j hj
      have hj22 : j < 22 := by
        unfold uChildren at hj
        exact of_decide_eq_true (List.mem_filter.mp hj).2
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj22]
      rfl
    simp only [Function.comp_apply, uNode, capNode, hc]
  have hroot : rootChildren ((List.range 5).map (uNode compress f leaves)) =
      (List.range 5).map (uNode compress f leaves) := by
    unfold rootChildren
    apply List.map_congr_left
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (List.mem_range.mp hk)]
    rfl
  change (askAll (tWindows compress leaves) _).eval f = _
  rw [askAll_eval, hts, askAll_eval, hus _ rfl, askAll_eval, hroot]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, CapBuild.eval, builder93]
  have heap : heapOf compress leaves ((List.range 22).map (tNode compress f leaves))
      ((List.range 5).map (uNode compress f leaves))
      ((f (capWindow 3 ((List.range 5).map (uNode compress f leaves)))).extractLsb' 0 256) =
      heap93 compress f leaves := by
    funext node
    unfold heapOf heap93
    split_ifs with h1 h2 h3 h4
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
    · rfl
    · rfl
  rw [heap]

/-- **P93 hiding**: the contract's hiding clause from the P93 view refinement. -/
theorem p93_scheme_hiding (scheme : Scheme) (refines : Refinement93 scheme) :
    scheme.Hiding HIDING_ERROR :=
  cap_scheme_hiding_error scheme builder93 capBuild93
    (fun c f positions salts tape => capBuild93_eval c f positions salts tape)
    capBuild93_good refines

end GradedParent.P93
