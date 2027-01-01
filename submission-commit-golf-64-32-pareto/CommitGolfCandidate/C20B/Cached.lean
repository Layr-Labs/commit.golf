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
  have bound : p < 22080 := by by_contra h; simp [atWord,h] at op
  apply (fixedOracleCall (o := o) pc op row.tag
    (compression_inputP row.source row.bytes row.dst row.kind xa ya xb yb)).imp
  rintro _ rfl
  rw [row.dst]
  exact ⟨pc_next pc (by omega),write_rowP _ _ ya yb _⟩

private theorem cache_fixed (o : Oracle) {s : MachineState} {p : Nat} (pc : At p s)
    (code : covers p cacheCode = true) (jump : atWord (p+6) = some (.JALR .x0 .x1 0))
    (x4 : s.getReg .x4 = 92160#64) :
    FixedCut o s 10 13 0 (fun t => t = cacheState s) := by
  refine (fixedStraight (o := o) pc code (cache_ok s)).bind
    (m := 4) (d := 4) (r := 0) ?_
  rintro _ ⟨pt,rfl⟩
  exact cache_fixed_walk o (cache_walk s pt jump x4)

private theorem route_read (s : MachineState) (a n : Nat) :
    readBuffer (sevenRoute s) a n = readBuffer s a n := rfl

theorem cached_emit (o : Oracle) (td : TD) (i : Index) {s : MachineState} {b : Nat} {fs : Fields}
    (p : Nat) (pc : At p s) (code : covers p cacheCode = true)
    (jump : atWord (p+6) = some (.JALR .x0 .x1 0)) (low : Low s) (k : Consts s) (pick : Chosen i s)
    (stored : Stored td s) (hint : CachedPath td o i) (stream : StreamsL 152 (shadow s) b fs)
    (room : Room b (fs++[(192+48,nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1))]))
    (ahead : fastEnd fs + 80 ≤ b) :
    Reaches o s (fun t => At 3251 t ∧ Keep s t ∧ Frame s t ∧ CachedCursors t ∧
      StreamsL 176 t b (fs++[(192+48,nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1))])) := by
  let g := i.val/64
  have hi : i.val < 16777216 := i.isLt
  have gl : g < 262144 := by unfold g; omega
  have ix : (s.getReg .x19).toNat = i.val := by
    rw [pick.idx,bv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have cr := stream.cursor
  have aw := room.left.fast
  have alo := aw.1
  have ahi := aw.2.1
  have aal := aw.2.2
  have bhi : b + 40 ≤ 68719476736 := by
    have h := room.left.hi
    unfold slowEnd cursorAt at h
    omega
  have h15 : s.getReg .x15 = bv (fastEnd fs - 152) := (shadow_reg s (by decide)).symm.trans cr.fast
  have args := cache_regs low k h15
  dsimp only at args
  rw [ix] at args
  refine (cache_fixed o pc code jump k.x4).reaches.bind ?_
  rintro _ rfl
  let t := cacheState s
  have pt : At (armHash i.val) t := by
    have h := cache_at s
    rw [ix] at h
    exact h
  have row : Row (twins g) (fastEnd fs - 152 + 200) (t.getReg .x6).toNat t :=
    row_any _ _ low.tag args.1 low.bytes args.2.1 low.kind
  have st : Stored td t := stored
  have l := st.hint (twins g) (by unfold twins; omega) (by unfold twins; omega) (by unfold twins; omega)
  have r := st.hint (twins g+32) (by unfold twins; omega) (by unfold twins; omega) (by unfold twins; omega)
  have len : LENGTH = 16777216 := rfl
  refine (compress_cutWide o pt (arm_hash _) row (by unfold twins;omega) (by omega)
    (by unfold twins;omega) (by omega)).reaches.bind ?_
  rintro v1 ⟨pv1,res1⟩
  rw [l.trans hint.1,r.trans hint.2.1] at res1
  refine (trim_cutP o pv1 (arm_sh _) ((res1.2.1 _).trans row.dst) (by omega) (by omega) res1).reaches.bind ?_
  rintro v0 ⟨pv0,res0⟩
  have res : RowResult t v0 (fastEnd fs - 152 + 200) (nodes (sparse td) o.compression (rebuilt g)) := by
    rw [rebuild_node o td (rebuilt g) (by unfold rebuilt;omega) (by unfold rebuilt;omega),
      if_pos (show rebuilt g < LENGTH/2 by unfold rebuilt;omega),projected,
      if_neg (show ¬ ((1:Nat) = 0) by decide)]
    exact res0
  have same : SameRegs t v0 := ⟨fun x lo hi => res.2.2 x (Or.inl (by omega)),res.2.1⟩
  have e19 : (v0.getReg .x19).toNat = i.val := (congrArg BitVec.toNat (same.reg .x19)).trans ix
  have pv1' : At (armHash (v0.getReg .x19).toNat + 2) v0 := by rw [e19]; exact pv0
  refine (cache_fixed_walk o (arm_tail pv1')).reaches.bind ?_
  rintro _ rfl
  let v := sevenRoute v0
  have pv : At 3235 v := rfl
  have kr : Keep v0 v :=
    ⟨⟨⟨Protect.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
  have keep := ((cache_keep s).trans same.keepR).trans kr
  have fr : Frame s v :=
    ⟨keep.save.rest,fun x lo hi => res.2.2 x (Or.inl (by unfold proofBase at hi; omega))⟩
  have val : readBuffer v (chosenAt (fastEnd fs - 152 + 200) i.val) 32 = nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1) := by
    rw [cached_target,chosenAt]; split
    · exact (route_read v0 _ _).trans res.1
    · exact ((fr.stored stored).hint (spare g) (by unfold spare; omega) (by unfold spare; omega)
        (by unfold spare; omega)).trans hint.2.2
  have r15 : v.getReg .x15 = s.getReg .x15 := same.reg .x15
  have r22 : v.getReg .x22 = s.getReg .x22 := same.reg .x22
  have r2 : v.getReg .x2 = s.getReg .x2 := same.reg .x2
  have r24 : v.getReg .x24 = s.getReg .x24 := same.reg .x24
  have r3 : v.getReg .x3 = t.getReg .x3 := same.reg .x3
  have rl : Reload s v (fastEnd fs - 152 + 200) := ⟨keep,fun z hz => res.2.2 z hz,r2,r15,r22,r24⟩
  have moved : StreamsL 152 (shadow v) b fs := rl.stream stream room.left (by omega) (by omega)
  have sep : chosenAt (fastEnd fs - 152 + 200) i.val + 32 ≤ proofBase ∨
      (fastEnd fs + 24 ≤ chosenAt (fastEnd fs - 152 + 200) i.val ∧ chosenAt (fastEnd fs - 152 + 200) i.val + 32 ≤ 68719476736) := by
    unfold chosenAt
    by_cases c : i.val/32%2 = i.val/64%2
    · rw [if_pos c]; exact Or.inr ⟨by omega,by omega⟩
    · rw [if_neg c]; exact Or.inl (by unfold spare proofBase; omega)
  have fa := fastEnd_append fs [(192+48,nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1))]
  simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at fa
  apply (emitB o (p := 3235) pv cache_field (by decide) (by decide) (by decide) (by decide) (by decide)
    (low.keep keep).bytes moved room (r3.trans args.2.2)
    (by unfold chosenAt spare;split <;> omega) sep
    val (local_top o td i (h := 5) (by decide) (by decide))).imp
  rintro z ⟨pz,⟨kz,k10,k27⟩,wz,mz⟩
  have x15z : z.getReg .x15 = v.getReg .x15 := by
    have a1 : z.getReg .x15 = bv (fastEnd (fs++[(192+48,nodes (sparse td) o.compression (((LENGTH+i.val)/2^5) ^^^ 1))]) - (152+24)) := wz.cursor.fast
    rw [a1,r15,h15]
    congr 1
    omega
  exact ⟨pz,keep.trans kz.keepR,fr.trans ⟨kz.rest,fun x _ h => mz x h⟩,
    cached_cursors low k same kz k10 k27 x15z,wz⟩

/-- Height four is written directly to the fast stream. The cached height-five
writer consumes the pending bit count and covers height four's eight-byte overhang. -/
theorem cached_pair (o : Oracle) (td : TD) (i : Index) {w : Nat} {l : List (Nat × Nat × Nat)}
    (hint : CachedPath td o i) (jA : 524288 ≤ ((LENGTH+i.val)/2^4) ^^^ 1 ∧ ((LENGTH+i.val)/2^4) ^^^ 1 < LENGTH/2) :
    StageX 56 128 176 o td (fun s => PreRoot td o i w l (((LENGTH+i.val)/2^4) ^^^ 1) s ∧ Consts s)
      (fun s => ((Chosen i s ∧ s.getReg .x11 = 64 ∧ s.getReg .x13 = 0) ∧ Consts s) ∧ CachedCursors s)
      (postAt (i.val%32)+32) 3251 [sibling td o i 4, sibling td o i 5] := by
  intro s b fs pc pre stored stream room extra
  obtain ⟨⟨L,x,hx,row,xa,xb⟩,k⟩ := pre
  have top := local_top o td i (h := 4) (by decide) (by decide)
  rw [sibling_root td o i (h := 4) (by decide) (by decide),
    sibling_root td o i (h := 5) (by decide) (by decide)] at room extra ⊢
  rw [show ∀ (u v : Nat × Digest), fs ++ [u,v] = (fs ++ [u]) ++ [v] from fun _ _ => by simp] at room extra ⊢
  rw [fastEnd_append,fastEnd_append] at extra
  simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at extra
  refine (root_emitA o td (p := postAt (i.val%32)+32) (r := 48) (j := ((LENGTH+i.val)/2^4) ^^^ 1) pc
    (post_rootA1 _ (by exact Nat.mod_lt _ (by decide))) (post_rootAop _ (by exact Nat.mod_lt _ (by decide)))
    (post_rootAtr _ (by exact Nat.mod_lt _ (by decide))) (post_rootA2 _ (by exact Nat.mod_lt _ (by decide)))
    (post_rootA3 _ (by exact Nat.mod_lt _ (by decide)))
    (by unfold postAt variantAt; have : i.val%32 < 32 := Nat.mod_lt _ (by decide); omega)
    (by decide) (by decide) (by decide) stream
    ⟨L.low.tag,hx,L.low.bytes,L.low.kind,xa,xb⟩ room.left.left (by omega) jA.1 jA.2
    (by simpa using row 0 (by decide)) (by simpa using row 1 (by decide)) top).bind ?_
  rintro t ⟨pt,kt,wt,mt⟩
  have Lt := L.move kt mt
  have ft : Frame s t := ⟨kt.save.rest,fun x _ h => mt x h⟩
  apply (cached_emit o td i _ pt (cacheAt_code _ (by exact Nat.mod_lt _ (by decide)))
    (cacheAt_jump _ (by exact Nat.mod_lt _ (by decide))) Lt.low (k.move ft.rest) Lt.pick (ft.stored stored) hint wt room (by
    rw [fastEnd_append]
    simp only [widths,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega)).imp
  rintro v ⟨pv,kv,fv,base,wv⟩
  have fr := ft.trans fv
  exact ⟨pv,⟨⟨⟨⟨L.pick.env.move fr.rest (kt.trans kv).save.x19,(kt.trans kv).save.x19.trans L.pick.idx⟩,
    (Lt.low.keep kv).bytes,(Lt.low.keep kv).kind⟩,k.move fr.rest⟩,base⟩,fr,wv⟩

end C20B
