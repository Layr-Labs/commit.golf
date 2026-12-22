import CommitGolfCandidate.C20A.Wires

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
attribute [local irreducible] rd put
set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! One literal entry, one private write, and the final pair pass. -/
theorem inAddr {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 16383) (a : Nat) (ha : a ≤ 240) :
    (inputF a).val t j = msgAt (4096*t+j)+a := by
  unfold inputF F.val F.raw modulus msgAt;dsimp;omega

theorem firstStep (b : Ctx) (msg : MessageAt) (t j : Nat) (ht : t ≤ 4095) (hj : j ≤ 8191)
    (d : Data) (lit : Literal msg d.m (4096*t+j)) :
    let n := 4096*t+j
    let e := play b t j d firstOps
    e.q = d.q ∧ Mixed b msg e.m n ∧ Frame d.m e.m (msgAt n) (msgAt n+256) := by
  let n := 4096*t+j
  let a := msgAt n
  have q := part (l := 512) lit 0 (by decide)
  have r := part (l := 512) lit 192 (by decide)
  have mid := part (l := 1024) lit 64 (by decide)
  have b239 := part (l := 8) lit 239 (by decide)
  let m := put d.m (a+32) (qWord b (msg n))
  have eq : rd m (a+192) 512 = (msg n).extractLsb' 1536 512 := by
    unfold m;rw [far _ _ (by omega)];exact r
  have out : (play b t j d firstOps).m = put m (a+192) (rWord b (msg n)) := by
    simp only [play,firstOps,List.foldl_cons,List.foldl_nil,tick,inAddr ht (le_trans hj (by decide)) 0 (by decide),
      inAddr ht (le_trans hj (by decide)) 32 (by decide),inAddr ht (le_trans hj (by decide)) 192 (by decide),q]
    exact congrArg (fun x => put m (a+192) (b.o.compression x)) eq
  refine ⟨rfl,?_,?_⟩
  · rw [out];change Mixed b msg _ n
    unfold Mixed
    refine ⟨?_, ?_, ?_, ?_⟩
    · change rd (put m (a+192) (rWord b (msg n))) (a+32) 256 = qWord b (msg n)
      rw [far m _ (by omega)]; exact selfRead _ _ _
    · change rd (put m (a+192) (rWord b (msg n))) (a+64) 1024 = (msg n).extractLsb' 512 1024
      rw [far m _ (by omega)]; unfold m; rw [far _ _ (by omega)]; exact mid
    · change rd (put m (a+192) (rWord b (msg n))) (a+192) 256 = rWord b (msg n)
      exact selfRead _ _ _
    · change rd (put m (a+192) (rWord b (msg n))) (a+239) 8 = (msg n).extractLsb' 1912 8
      rw [far m _ (by omega)]; unfold m; rw [far _ _ (by omega)]; exact b239
  · rw [out]
    exact Frame.more (Frame.write (by unfold a n;omega) (by unfold a n;omega))
      (by unfold a n;omega) (by unfold a n;omega)

theorem coinStep (b : Ctx) (msg : MessageAt) (t j : Nat) (ht : t ≤ 4095) (hj : j ≤ 16383)
    (d : Data) (pre : Mixed b msg d.m (4096*t+j)) (idx : d.q = 4096*t+j) :
    let n := 4096*t+j
    let e := play b t j d coinOps
    e.q = d.q+1 ∧ Salted b msg e.m n ∧ Frame d.m e.m (msgAt n+224) (msgAt n+240) := by
  simp only [play,coinOps,List.foldl_cons,List.foldl_nil,tick,inAddr ht hj 224 (by decide),idx]
  have frame15 : Frame d.m (put d.m (msgAt (4096*t+j)+224) (b.w (4096*t+j)))
      (msgAt (4096*t+j)+224) (msgAt (4096*t+j)+239) := Frame.write le_rfl (by omega)
  exact ⟨trivial,⟨frame15.mixed pre (by omega),selfRead _ _ _⟩,frame15.grow le_rfl (by omega)⟩

def tagMem (m : Mem) (n : Nat) :=
  put (put m (msgAt n+62) (BitVec.ofNat 16 (n/4096))) (msgAt n+222) (BitVec.ofNat 16 (outAt n))

theorem tagFrame (m : Mem) (n : Nat) : Frame m (tagMem m n) (msgAt n+62) (msgAt n+224) :=
  Frame.more (Frame.write le_rfl (by omega)) (by omega) (by omega)

theorem assembled {m : Mem} {b : Ctx} {msg : MessageAt} {n : Nat}
    (pre : Salted b msg m n) :
    rd (tagMem m n) (msgAt n+32) 64 = lowWord b (msg n) ∧
    rd (tagMem m n) (msgAt n+40) 1600 = wire b (msg n) n := by
  obtain ⟨⟨q,mid,r,b239⟩,salt⟩ := pre
  let a := msgAt n
  let y := tagMem m n
  have fr := tagFrame m n
  have q' : rd y (a+40) 176 = (qWord b (msg n)).extractLsb' 64 176 := by
    rw [show a+40=msgAt n+32+8 by unfold a;omega,fr.read (by omega)]
    exact part q 8 (by decide)
  have ti : rd y (a+62) 16 = BitVec.ofNat 16 (n/4096) := by
    unfold y a tagMem;rw [far _ _ (by omega),selfRead]
  have mi : rd y (a+64) 1024 = (msg n).extractLsb' 512 1024 := by
    unfold y a tagMem;rw [far _ _ (by omega),far _ _ (by omega),mid]
  have ri : rd y (a+192) 240 = (rWord b (msg n)).extractLsb' 0 240 := by
    unfold y a tagMem;rw [far _ _ (by omega),far _ _ (by omega)];exact part r 0 (by decide)
  have ofst : rd y (a+222) 16 = BitVec.ofNat 16 (outAt n) := selfRead _ _ _
  have si : rd y (a+224) 120 = b.w n := (fr.read (by unfold a;omega)).trans salt
  have bi : rd y (a+239) 8 = (msg n).extractLsb' 1912 8 := (fr.read (by unfold a;omega)).trans b239
  have sb : rd y (a+224) 128 = (msg n).extractLsb' 1912 8 ++ b.w n :=
    splitAt _ _ _ _ _ (by omega) bi si
  constructor
  · rw [fr.read (by omega)];exact part q 0 (by decide)
  exact splitAt _ _ _ _ _ (by omega) sb
    (splitAt _ _ _ _ _ (by omega) (splitAt _ _ _ _ _ (by omega)
      (splitAt _ _ _ _ _ (by omega) ofst ri) mi)
      (splitAt _ _ _ _ _ (by omega) ti q'))

theorem xorWindow (m : Mem) (a p : Nat) (u : Word) (y : Reply) (h : rd m a 1600 = y)
    (hp : p ≤ 168) :
    rd (put m (a+p) (rd m (a+p) 64 ^^^ u)) a 1600 = twistWord y u p := by
  subst y
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bit_rd _ _ hj,put,twistWord,BitVec.getLsbD_xor,BitVec.getLsbD_xor,bit_rd _ _ hj,
    BitVec.getLsbD_shiftLeft,decide_eq_true hj,Bool.true_and]
  split
  · rename_i hit
    rw [bit_rd _ _ (by omega),BitVec.zeroExtend,BitVec.getLsbD_setWidth,
      decide_eq_true (show j-8*p<1600 by omega),Bool.true_and,
      show 8*(a+p)+(8*a+j-8*(a+p))=8*a+j by omega,show 8*a+j-8*(a+p)=j-8*p by omega,
      decide_eq_false (show ¬j<8*p by omega)]
    rfl
  · rename_i miss
    by_cases small : j<8*p
    · simp [small]
    · simp only [BitVec.zeroExtend,BitVec.getLsbD_setWidth,BitVec.getLsbD_of_ge u (j-8*p) (by omega),
        Bool.and_false,Bool.xor_false]

def finishLeaf (b : Ctx) (m : Mem) (n : Nat) :=
  let y := tagMem m n
  let u := rd y (msgAt n+32) 64
  let s := put y (outAt n) (b.o.permutation (rd y (msgAt n+40) 1600))
  put s (savedAt n) (rd s (outAt n+win n) 64 ^^^ u)

theorem finishSpec {m : Mem} {b : Ctx} {msg : MessageAt} {n : Nat} (pre : Salted b msg m n) :
    Saved b msg (finishLeaf b m n) n ∧
    Frame (tagMem m n) (finishLeaf b m n) (spanAt n) (spanAt n+208) := by
  obtain ⟨u,x⟩ := assembled pre
  have w : win n ≤ 168 := by unfold win;split <;> omega
  have dis : savedAt n + 8 ≤ outAt n ∨ outAt n + 200 ≤ savedAt n := by
    unfold outAt savedAt;omega
  unfold finishLeaf
  dsimp only
  rw [u,x]
  have r : rd (put (tagMem m n) (outAt n) (b.o.permutation (wire b (msg n) n))) (outAt n) 1600 =
      reply b (msg n) n := selfRead _ _ _
  constructor
  · constructor
    · rw [far _ _ (by omega)];exact r
    · rw [selfRead, part r (win n) (by unfold win;split <;> omega)];rfl
  · exact Frame.more (Frame.write (w := PERMUTATION_WIDTH) (by unfold spanAt outAt;omega)
      (by unfold spanAt outAt PERMUTATION_WIDTH;omega)) (by unfold spanAt savedAt;omega)
      (by unfold spanAt savedAt;omega)

end C20A
