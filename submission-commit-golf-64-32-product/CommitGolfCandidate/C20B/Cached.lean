import CommitGolfCandidate.C20B.Root
import CommitGolfCandidate.C19B.OpenCache
import CommitGolfCandidate.C19B.OpenPath

namespace C20B
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 C19B C19B.Op GradedParent GradedParent.C8
open GradedTwoPermutation.Sampling GradedTwoPermutation.Sampling.C18
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

def hintRead (d : TD) (a : Nat) := d.extractLsb' (8*(a-4311744512)) 256

/-- The extra facts are about precisely the serialized trapdoor, not auxiliary advice. -/
def CachedPath (td : TD) (o : Oracle) (i : Index) :=
  Hints (hintRead td) (nodes (sparse td) o.compression) (i.val/64)

theorem cached_path {o : Oracle} {m : Message} {salts : CompleteSaltTape120} {r : Published}
    (ok : Matches o m salts r) (i : Index) : CachedPath r.2 o i := by
  have hi : i.val < 16777216 := i.isLt
  let g := i.val/64
  have hg : g < 262144 := by unfold g; omega
  have h := ok.2.cache g hg
  have cell (j : Nat) : hintRead r.2 (4311744512 + cacheOff g j) = (sparse r.2).cell g j := by
    unfold hintRead; rw [Nat.add_sub_cancel_left]; rfl
  change Hints (hintRead r.2) (nodes (sparse r.2) o.compression) g
  unfold Hints
  rw [show twins g = 4311744512 + cacheOff g 8 by unfold twins cacheOff; omega,
      show 4311744512 + cacheOff g 8 + 32 = 4311744512 + cacheOff g 9 by unfold cacheOff; omega,
      show spare g = 4311744512 + cacheOff g (16-15*(g%2)) by unfold spare cacheOff; omega,
      cell,cell,cell]
  rw [read_node ok.2 _ (by unfold rebuilt; omega) (by unfold TagClass rebuilt;omega),
      read_node ok.2 _ (by unfold rebuilt; omega) (by unfold TagClass rebuilt;omega),
      read_node ok.2 _ (by unfold C19B.retained; omega) (by unfold TagClass C19B.retained;omega)]
  exact h

theorem Stored.hint {td : TD} {s : MachineState} (st : Stored td s) (a : Nat)
    (lo : 4311744512 ≤ a) (hi : a+32 ≤ 16928210944) (al : a%8=0) :
    readBuffer s a 32 = hintRead td a := by
  have eq := st.read (a-4311744512) 32 (by omega) (by omega)
  rw [show 4311744512+(a-4311744512) = a by omega] at eq
  exact eq

/-- In an even group the left half survives, and in an odd group the right
half survives. The required sibling is the *opposite* of bit 5. -/
theorem cached_target (i : Index) :
    ((LENGTH+i.val)/2^5) ^^^ 1 =
      if i.val/32%2 = i.val/64%2 then rebuilt (i.val/64) else C19B.retained (i.val/64) := by
  change ((16777216+i.val)/32) ^^^ 1 = _
  unfold rebuilt C19B.retained
  by_cases e : (16777216+i.val)/32 % 2 = 0
  · rw [Nat.xor_one_of_even (Nat.even_iff.mpr e)]; split <;> omega
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega : (16777216+i.val)/32 % 2 = 1))]; split <;> omega

/-- The same ROM-checked paths in the fixed-oracle evaluator. -/
theorem cache_fixed_walk (o : Oracle) {s t : MachineState} {n : Nat}
    (h : CacheWalk s t n) : FixedCut o s n n 0 (· = t) := by
  induction h with
  | done => exact ⟨_,rfl,fun _ => by simp [Execution.charge]⟩
  | @step s v t p n i pc op ne run cost next ih =>
    have one := fixedOrd (o := o) pc op ne run
    rw [cost] at one
    refine one.bind (m := n) (d := n) (r := 0) ?_
    rintro _ rfl
    exact ih

structure Reload (s t : MachineState) (y : Nat) : Prop where
  keep : Keep s t
  mem : ∀ z : Word, (z.toNat < y ∨ y+32 ≤ z.toNat) → t.mem z = s.mem z
  x2 : t.getReg .x2 = s.getReg .x2
  x15 : t.getReg .x15 = s.getReg .x15
  x22 : t.getReg .x22 = s.getReg .x22
  x24 : t.getReg .x24 = s.getReg .x24

theorem Reload.frame {s t : MachineState} {y : Nat} (k : Reload s t y) (hy : proofBase ≤ y) :
    Frame s t :=
  ⟨k.keep.save.rest,fun z lo hi => k.mem z (Or.inl (by omega))⟩

theorem Reload.stream {s t : MachineState} {y : Nat} (k : Reload s t y) {lag b : Nat} {fs : Fields}
    (str : StreamsL lag (shadow s) b fs) (room : Room b fs)
    (hfast : fastEnd fs ≤ y) (hslow : y+32 ≤ b) : StreamsL lag (shadow t) b fs := by
  have c := str.cursor
  have hfast_mem (x : Nat) (lo : proofBase ≤ x) (hi : x < fastEnd fs) :
      wordAt (shadow t) x = wordAt (shadow s) x := by
    have hyx : x < y := by omega
    have hx64 : x < 2^64 := by
      have h := room.fast
      unfold Window at h
      omega
    unfold wordAt MachineState.getMem
    rw [shadow_mem,shadow_mem]
    exact k.mem (bv x) (Or.inl (by rw [bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]; exact hyx))
  have hslow_mem (x : Nat) (lo : b ≤ x) (hi : x < cursorAt b (slowBits fs)) :
      wordAt (shadow t) x = wordAt (shadow s) x := by
    have hyx : y+32 ≤ x := by omega
    have hx64 : x < 2^64 := by
      have h := room.slow
      unfold Window slowEnd at h
      omega
    unfold wordAt MachineState.getMem
    rw [shadow_mem,shadow_mem]
    exact k.mem (bv x) (Or.inr (by rw [bv,BitVec.toNat_ofNat,two_pow_64,Nat.mod_eq_of_lt (by omega)]; exact hyx))
  have fastW : Written (shadow t) proofBase (fastBits fs) := by
    apply str.fast.move
    intro x lo hi
    exact hfast_mem x lo hi
  have slowW : Written (shadow t) b (slowBits fs) := by
    apply str.slow.move
    intro x lo hi
    exact hslow_mem x lo hi
  have h24 : (shadow t).getReg .x24 = (shadow s).getReg .x24 :=
    (shadow_reg t (by decide)).trans (k.x24.trans (shadow_reg s (by decide)).symm)
  have h15 : (shadow t).getReg .x15 = (shadow s).getReg .x15 :=
    (shadow_reg t (by decide)).trans (k.x15.trans (shadow_reg s (by decide)).symm)
  have h22 : (shadow t).getReg .x22 = (shadow s).getReg .x22 :=
    (shadow_reg t (by decide)).trans (k.x22.trans (shadow_reg s (by decide)).symm)
  have h23 : (shadow t).getReg .x23 = (shadow s).getReg .x23 :=
    (shadow_x23 t).trans (k.x2.trans (shadow_x23 s).symm)
  refine ⟨fastW,slowW,?_,?_⟩
  · rw [h24]; exact str.carry
  · exact ⟨h15.trans c.fast,h22.trans c.slow,h23.trans c.used⟩

theorem compress_cutWide (o : Oracle) {s : MachineState} {p x y n : Nat}
    (pc : At p s) (op : atWord p = some .ECALL) (row : Row x y n s)
    (xa : x%8=0) (ya : y%8=0) (xb : x+64 ≤ 68719476736) (yb : y+40 ≤ 68719476736) :
    FixedCut o s 1 8 1 (fun t => At (p+1) t ∧ RowResult s t y
      (combine o.compression (readBuffer s x 32) (readBuffer s (x+32) 32))) := by
  have bound : p < 38464 := by by_contra h; simp [atWord,h] at op
  apply (fixedOracleCall (o := o) pc op row.tag
    (compression_inputP row.source row.bytes row.dst row.kind xa ya xb yb)).imp
  rintro _ rfl
  rw [row.dst]
  exact ⟨pc_next pc (by omega),write_rowP _ _ ya yb _⟩

theorem cache_fixed (o : Oracle) {s : MachineState} {p : Nat} (pc : At p s)
    (code : covers p cacheCode = true) (jump : atWord (p+6) = some (.JALR .x0 .x1 0))
    (x4 : s.getReg .x4 = 92160#64) :
    FixedCut o s 10 13 0 (fun t => t = cacheState s) := by
  refine (fixedStraight (o := o) pc code (cache_ok s)).bind
    (m := 4) (d := 4) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  exact cache_fixed_walk o (cache_walk s pt jump x4)

end C20B
