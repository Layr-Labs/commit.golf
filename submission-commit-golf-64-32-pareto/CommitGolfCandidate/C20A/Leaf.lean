import CommitGolfCandidate.C20A.Wires

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
attribute [local irreducible] rd put
set_option maxHeartbeats 400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! One pair entry, one pair private draw, and the final pair pass (Win #2). -/
theorem pairAddr {t j : Nat} (ht : t ≤ 4095) (hj : j ≤ 16383) (a : Nat) (ha : a ≤ 512) :
    (pairF a).val t j = msgAt (4096*t+2*j)+a := by
  unfold pairF F.val F.raw modulus msgAt;dsimp;omega

theorem pairFirstStep (b : Ctx) (msg : MessageAt) (t j : Nat) (ht : t ≤ 4095) (hj : j ≤ 4095)
    (d : Data) (lit0 : Literal msg d.m (4096*t+2*j)) (lit1 : Literal msg d.m (4096*t+2*j+1)) :
    let n := 4096*t+2*j
    let e := play b t j d pairFirstOps
    e.q = d.q ∧ Mixed b msg e.m n ∧ Mixed b msg e.m (n+1) ∧
      Frame d.m e.m (msgAt n) (msgAt n+512) := by
  let n := 4096*t+2*j
  let a := msgAt n
  have h1 : msgAt (n+1) = a + 256 := by unfold a n msgAt; omega
  have q0 := part (l := 512) lit0 0 (by decide)
  have r0 := part (l := 512) lit0 192 (by decide)
  have mid0 := part (l := 1024) lit0 64 (by decide)
  have mid1 := part (l := 1024) lit1 0 (by decide)
  have r1 := part (l := 512) lit1 128 (by decide)
  have q1 := part (l := 512) lit1 192 (by decide)
  rw [h1] at mid1 r1 q1
  let m1 := put d.m (a+32) (qWord b (msg n) n)
  let m2 := put m1 (a+192) (rWord b (msg n) n)
  let m3 := put m2 (a+384) (rWord b (msg (n+1)) (n+1))
  let m4 := put m3 (a+416) (qWord b (msg (n+1)) (n+1))
  have hn0 : (4096*t+2*j) % 2 = 0 := by omega
  have hn1 : (4096*t+2*j+1) % 2 ≠ 0 := by omega
  have eq0 : qWord b (msg n) n = b.o.compression (rd d.m a 512) := by
    unfold qWord; simp only [n, hn0, ↓reduceIte]; exact congrArg b.o.compression q0.symm
  have er0 : rWord b (msg n) n = b.o.compression (rd m1 (a+192) 512) := by
    unfold rWord; simp only [n, hn0, ↓reduceIte]; unfold m1; rw [far _ _ (by omega)]
    exact congrArg b.o.compression r0.symm
  have er1 : rWord b (msg (n+1)) (n+1) = b.o.compression (rd m2 (a+384) 512) := by
    unfold rWord; simp only [n, hn1, ↓reduceIte]
    rw [show a+384 = a+256+128 by omega]
    unfold m2 m1; rw [far _ _ (by omega), far _ _ (by omega)]
    exact congrArg b.o.compression r1.symm
  have eq1 : qWord b (msg (n+1)) (n+1) = b.o.compression (rd m3 (a+448) 512) := by
    unfold qWord; simp only [n, hn1, ↓reduceIte]
    rw [show a+448 = a+256+192 by omega]
    unfold m3 m2 m1; rw [far _ _ (by omega), far _ _ (by omega), far _ _ (by omega)]
    exact congrArg b.o.compression q1.symm
  have out : (play b t j d pairFirstOps).m = m4 := by
    simp only [play,pairFirstOps,List.foldl_cons,List.foldl_nil,tick,
      pairAddr ht (le_trans hj (by decide)) 0 (by decide),
      pairAddr ht (le_trans hj (by decide)) 32 (by decide),
      pairAddr ht (le_trans hj (by decide)) 192 (by decide),
      pairAddr ht (le_trans hj (by decide)) 384 (by decide),
      pairAddr ht (le_trans hj (by decide)) 448 (by decide),
      pairAddr ht (le_trans hj (by decide)) 416 (by decide), add_zero]
    have o0 : b.o.compression (rd d.m a 512) = qWord b (msg n) n := eq0.symm
    change put (put (put (put d.m (a+32) (b.o.compression (rd d.m a 512))) (a+192)
      (b.o.compression (rd (put d.m (a+32) (b.o.compression (rd d.m a 512))) (a+192) 512))) (a+384)
      (b.o.compression (rd (put (put d.m (a+32) (b.o.compression (rd d.m a 512))) (a+192)
        (b.o.compression (rd (put d.m (a+32) (b.o.compression (rd d.m a 512))) (a+192) 512))) (a+384) 512))) (a+416)
      (b.o.compression (rd (put (put (put d.m (a+32) (b.o.compression (rd d.m a 512))) (a+192)
        (b.o.compression (rd (put d.m (a+32) (b.o.compression (rd d.m a 512))) (a+192) 512))) (a+384)
        (b.o.compression (rd (put (put d.m (a+32) (b.o.compression (rd d.m a 512))) (a+192)
          (b.o.compression (rd (put d.m (a+32) (b.o.compression (rd d.m a 512))) (a+192) 512))) (a+384) 512))) (a+448) 512)) = m4
    simp only [o0]
    have o1 : b.o.compression (rd m1 (a+192) 512) = rWord b (msg n) n := er0.symm
    change put (put (put m1 (a+192) (b.o.compression (rd m1 (a+192) 512))) (a+384)
      (b.o.compression (rd (put m1 (a+192) (b.o.compression (rd m1 (a+192) 512))) (a+384) 512))) (a+416)
      (b.o.compression (rd (put (put m1 (a+192) (b.o.compression (rd m1 (a+192) 512))) (a+384)
        (b.o.compression (rd (put m1 (a+192) (b.o.compression (rd m1 (a+192) 512))) (a+384) 512))) (a+448) 512)) = m4
    simp only [o1]
    have o2 : b.o.compression (rd m2 (a+384) 512) = rWord b (msg (n+1)) (n+1) := er1.symm
    change put (put m2 (a+384) (b.o.compression (rd m2 (a+384) 512))) (a+416)
      (b.o.compression (rd (put m2 (a+384) (b.o.compression (rd m2 (a+384) 512))) (a+448) 512)) = m4
    simp only [o2]
    exact congrArg (put m3 (a+416)) eq1.symm
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [out]; unfold Mixed; simp only [n, hn0, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · change rd m4 (a+32) 256 = _
      unfold m4 m3 m2 m1; rw [far _ _ (by omega), far _ _ (by omega), far _ _ (by omega), selfRead]
    · change rd m4 (a+64) 1024 = _
      unfold m4 m3 m2 m1; rw [far _ _ (by omega), far _ _ (by omega), far _ _ (by omega), far _ _ (by omega)]
      exact mid0
    · change rd m4 (a+192) 256 = _
      unfold m4 m3 m2 m1; rw [far _ _ (by omega), far _ _ (by omega), selfRead]
  · rw [out]; unfold Mixed; simp only [n, hn1, ↓reduceIte]; rw [h1]
    refine ⟨?_, ?_, ?_⟩
    · unfold m4 m3 m2 m1; rw [far _ _ (by omega), far _ _ (by omega), far _ _ (by omega), far _ _ (by omega)]
      exact mid1
    · rw [show a+256+128 = a+384 by omega]
      unfold m4 m3 m2 m1; rw [far _ _ (by omega), selfRead]
    · rw [show a+256+160 = a+416 by omega]
      unfold m4 m3 m2 m1; rw [selfRead]
  · rw [out]
    change Frame d.m m4 a (a+512)
    unfold m4 m3 m2 m1
    exact Frame.more (Frame.more (Frame.more (Frame.write (by omega) (by omega))
      (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)

theorem coinPairStep (b : Ctx) (msg : MessageAt) (t j : Nat) (ht : t ≤ 4095) (hj : j ≤ 16383)
    (d : Data) (pre0 : Mixed b msg d.m (4096*t+2*j)) (pre1 : Mixed b msg d.m (4096*t+2*j+1))
    (idx : d.q = 4096*t+2*j) :
    let n := 4096*t+2*j
    let e := play b t j d coinOps
    e.q = d.q+2 ∧ Salted b msg e.m n ∧ Salted b msg e.m (n+1) ∧
      Frame d.m e.m (msgAt n+224) (msgAt n+256) := by
  let n := 4096*t+2*j
  let a := msgAt n
  have ha : (pairF 224).val t j = a + 224 := pairAddr ht hj 224 (by decide)
  simp only [play,coinOps,List.foldl_cons,List.foldl_nil,tick,ha,idx]
  let m' := put d.m (a+224) (b.w (n+1) ++ b.w n)
  have fr : Frame d.m m' (a+224) (a+256) := Frame.write (w := 256) le_rfl (by omega)
  have s0 : rd m' (saltAt n) 128 = b.w n := by
    rw [show saltAt n = a+224 by unfold saltAt a n msgAt; omega]
    have e := inside d.m (b.w (n+1) ++ b.w n) (a := a+224) (b := a+224) (l := 128) le_rfl (by omega)
    simp only [Nat.sub_self, Nat.mul_zero] at e
    exact e.trans BitVec.extractLsb'_append_eq_right
  have s1 : rd m' (saltAt (n+1)) 128 = b.w (n+1) := by
    rw [show saltAt (n+1) = a+240 by unfold saltAt a n msgAt; omega]
    have e := inside d.m (b.w (n+1) ++ b.w n) (a := a+224) (b := a+240) (l := 128) (by omega) (by omega)
    rw [show 8*(a+240-(a+224))=128 by omega] at e
    exact e.trans BitVec.extractLsb'_append_eq_left
  refine ⟨trivial, ⟨fr.mixed pre0 (by rw [if_pos (by omega)]; left; unfold a n; omega), s0⟩,
    ⟨fr.mixed pre1 (by rw [if_neg (by omega)]; right; unfold a n msgAt; omega), s1⟩, fr⟩

def tagMem (m : Mem) (n : Nat) :=
  if n%2=0 then
    put (put m (msgAt n+62) (BitVec.ofNat 16 (n/4096))) (msgAt n+222) (BitVec.ofNat 16 (outAt n))
  else
    put (put m (msgAt n+158) (BitVec.ofNat 16 (n/4096))) (msgAt n+166) (BitVec.ofNat 16 (outAt n))

theorem tagFrame (m : Mem) (n : Nat) :
    Frame m (tagMem m n) (if n%2=0 then msgAt n+62 else msgAt n+158)
      (if n%2=0 then msgAt n+224 else msgAt n+168) := by
  unfold tagMem
  by_cases he : n%2=0
  · simp only [he, ↓reduceIte]; exact Frame.more (Frame.write le_rfl (by omega)) (by omega) (by omega)
  · simp only [he, ↓reduceIte]; exact Frame.more (Frame.write le_rfl (by omega)) (by omega) (by omega)

theorem assembled {m : Mem} {b : Ctx} {msg : MessageAt} {n : Nat}
    (pre : Salted b msg m n) :
    rd (tagMem m n) (if n%2=0 then msgAt n+32 else msgAt n+184) 64 = lowWord b (msg n) n ∧
    rd (tagMem m n) (if n%2=0 then msgAt n+40 else msgAt n - 16) 1600 = wire b (msg n) n := by
  obtain ⟨hm, salt⟩ := pre
  let a := msgAt n
  let y := tagMem m n
  by_cases he : n%2=0
  · unfold Mixed at hm; simp only [he, ↓reduceIte] at hm ⊢
    obtain ⟨q, mid, r⟩ := hm
    have fr : Frame m y (a+62) (a+224) := by simpa [he, y, a] using tagFrame m n
    have q' : rd y (a+40) 176 = (qWord b (msg n) n).extractLsb' 64 176 := by
      rw [show a+40=a+32+8 by omega, fr.read (by omega)]
      exact part q 8 (by decide)
    have ti : rd y (a+62) 16 = BitVec.ofNat 16 (n/4096) := by
      unfold y tagMem; rw [if_pos he, far _ _ (by omega), selfRead]
    have mi : rd y (a+64) 1024 = (msg n).extractLsb' 512 1024 := by
      unfold y tagMem; rw [if_pos he, far _ _ (by omega), far _ _ (by omega), mid]
    have ri : rd y (a+192) 240 = (rWord b (msg n) n).extractLsb' 0 240 := by
      unfold y tagMem; rw [if_pos he, far _ _ (by omega), far _ _ (by omega)]; exact part r 0 (by decide)
    have ofst : rd y (a+222) 16 = BitVec.ofNat 16 (outAt n) := by
      unfold y tagMem; rw [if_pos he, selfRead]
    have si : rd y (a+224) 128 = b.w n := by
      rw [fr.read (by omega), ← show saltAt n = a+224 by unfold saltAt a msgAt; omega]; exact salt
    constructor
    · rw [fr.read (by omega)]; unfold lowWord; rw [if_pos he]; exact part q 0 (by decide)
    · unfold wire; rw [if_pos he]
      exact splitAt _ _ _ _ _ (by omega) si
        (splitAt _ _ _ _ _ (by omega) (splitAt _ _ _ _ _ (by omega)
          (splitAt _ _ _ _ _ (by omega) ofst ri) mi)
          (splitAt _ _ _ _ _ (by omega) ti q'))
  · unfold Mixed at hm; simp only [he, ↓reduceIte] at hm ⊢
    obtain ⟨mid, r, q⟩ := hm
    have fr : Frame m y (a+158) (a+168) := by simpa [he, y, a] using tagFrame m n
    have ha16 : 16 ≤ a := by unfold a msgAt; omega
    have si : rd y (a - 16) 128 = b.w n := by
      rw [fr.read (by omega), ← show saltAt n = a - 16 by unfold saltAt a msgAt; omega]; exact salt
    have mi : rd y a 1024 = (msg n).extractLsb' 0 1024 := by
      rw [fr.read (by omega), mid]
    have ri : rd y (a+128) 240 = (rWord b (msg n) n).extractLsb' 0 240 := by
      rw [fr.read (by omega)]; exact part r 0 (by decide)
    have ti : rd y (a+158) 16 = BitVec.ofNat 16 (n/4096) := by
      unfold y tagMem; rw [if_neg he, far _ _ (by omega), selfRead]
    have qlo : rd y (a+160) 48 = (qWord b (msg n) n).extractLsb' 0 48 := by
      unfold y tagMem; rw [if_neg he, far _ _ (by omega), far _ _ (by omega)]; exact part q 0 (by decide)
    have ofst : rd y (a+166) 16 = BitVec.ofNat 16 (outAt n) := by
      unfold y tagMem; rw [if_neg he, selfRead]
    have qmid : rd y (a+168) 128 = (qWord b (msg n) n).extractLsb' 64 128 := by
      rw [fr.read (by omega), show a+168 = a+160+8 by omega]; exact part q 8 (by decide)
    constructor
    · rw [fr.read (by omega), show a+184 = a+160+24 by omega]
      unfold lowWord; rw [if_neg he]; exact part q 24 (by decide)
    · unfold wire; rw [if_neg he]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [bit_rd _ _ hj]
      simp only [BitVec.getLsbD_append]
      by_cases h1 : j < 128
      · rw [if_pos h1, ← si, bit_rd _ _ h1]
      · rw [if_neg h1]
        by_cases h2 : j - 128 < 1024
        · have hlt : j - 128 < 1280 := by omega
          rw [if_pos hlt, if_pos h2, ← mi, bit_rd _ _ h2]
          congr 1; omega
        · by_cases h3 : j - 128 - 1024 < 240
          · have hlt : j - 128 < 1280 := by omega
            rw [if_pos hlt, if_neg h2, if_pos h3, ← ri, bit_rd _ _ h3]
            congr 1; omega
          · by_cases h4 : j - 128 < 1280
            · rw [if_pos h4, if_neg h2, if_neg h3, ← ti, bit_rd _ _ (by omega)]
              congr 1; omega
            · rw [if_neg h4]
              by_cases h5 : j - 128 - 1280 < 48
              · rw [if_pos h5, ← qlo, bit_rd _ _ h5]
                congr 1; omega
              · rw [if_neg h5]
                by_cases h6 : j - 128 - 1280 - 48 < 16
                · rw [if_pos h6, ← ofst, bit_rd _ _ h6]
                  congr 1; omega
                · rw [if_neg h6, ← qmid, bit_rd _ _ (by omega)]
                  congr 1; omega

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
  let u := rd y (if n%2=0 then msgAt n+32 else msgAt n+184) 64
  let s := put y (outAt n) (b.o.permutation (rd y (if n%2=0 then msgAt n+40 else msgAt n - 16) 1600))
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
