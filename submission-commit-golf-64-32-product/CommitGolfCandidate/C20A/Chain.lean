import CommitGolfCandidate.C20A.Mask

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

/-! Scratch is separate from the heap. The tagged right child keeps the first-call tag
in its top 16 bits; its low 240 bits are unchanged. -/
attribute [local irreducible] rd put
def tagged (m : Mem) (x h : Nat) := put m (x+54) (BitVec.ofNat 16 (h+1))
def prepare (b : Ctx) (m : Mem) (x h : Nat) := hashAt b (tagged m x h) x 0

def initVal (b : Ctx) (h : Nat) (l r : Dg) : Dg :=
  b.o.compression (embedTag (BitVec.ofNat 16 (h+1)) r ++ l)

theorem taggedFrame (m : Mem) (x h : Nat) : Frame m (tagged m x h) (x+54) (x+56) :=
  Frame.write le_rfl (by omega)

theorem prepared {m : Mem} {x : Nat} {l r : Dg} (b : Ctx) (h : Nat)
    (hx : 64 ≤ x) (left : rd m x 256 = l)
    (rightLo : rd m (x+32) 176 = r.extractLsb' 0 176)
    (rightHi : rd m (x+56) 64 = r.extractLsb' 192 64) :
    prepare b m x h = put (tagged m x h) 0 (initVal b h l r) := by
  have a : rd (tagged m x h) x 256 = l := by unfold tagged;rw [far _ _ (by omega),left]
  have u : rd (tagged m x h) (x+32) 176 = r.extractLsb' 0 176 := by
    unfold tagged;rw [far _ _ (by omega)];exact rightLo
  have v : rd (tagged m x h) (x+54) 16 = BitVec.ofNat 16 (h+1) := selfRead _ _ _
  have w : rd (tagged m x h) (x+56) 64 = r.extractLsb' 192 64 := by
    unfold tagged;rw [far _ _ (by omega)];exact rightHi
  have rh : rd (tagged m x h) (x+32) 256 = embedTag (BitVec.ofNat 16 (h+1)) r :=
    splitAt _ _ _ _ _ (by omega) w (splitAt _ _ _ _ _ (by omega) v u)
  have z : rd (tagged m x h) x 512 = embedTag (BitVec.ofNat 16 (h+1)) r ++ l :=
    splitAt _ _ _ _ _ (by omega) rh a
  unfold prepare hashAt
  rw [z];rfl

theorem constantF {n : Nat} (i : Nat) (h : n < modulus) : (con n).val 0 i = n :=
  val_con h _ _

theorem repeatHash (b : Ctx) (i k : Nat) (d : Data) (v : Dg) (tag : BitVec 16)
    (in0 : rd d.m 0 256 = v) (in1 : rd d.m 32 256 = GradedParent.C2.T.swapW23 (tag ++ (0 : BitVec 240))) :
    let e := play b 0 i d (List.replicate k (.hash (con 0) (con 0)))
    e.q = d.q ∧ Frame d.m e.m 0 32 ∧
      b.o.compression (rd e.m 0 512) = hardTail b tag (k+1) v := by
  induction k generalizing d v with
  | zero =>
    have key := splitAt _ _ _ _ _ (by decide) in1 in0
    exact ⟨rfl,fun _ _ => rfl,congrArg b.o.compression key⟩
  | succ k ih =>
    let z := tick b 0 i d (.hash (con 0) (con 0))
    have zmem : z.m = hashAt b d.m 0 0 := by
      simp only [z,tick,constantF i (n:=0) (by decide)];rfl
    have fr : Frame d.m z.m 0 32 := zmem.symm ▸ hashFrame b d.m 0 0
    have key := splitAt _ _ _ _ _ (by decide) in1 in0
    have head : rd z.m 0 256 = b.o.compression (GradedParent.C2.T.swapW23 (tag ++ (0 : BitVec 240)) ++ v) := by
      rw [zmem,hashRead];exact congrArg b.o.compression key
    obtain ⟨q,f,e⟩ := ih z _ head ((fr.read (by decide)).trans in1)
    rw [List.replicate_succ,hardTail]
    exact ⟨q,fr.chain f,e⟩

def hardMid (b : Ctx) (i : Nat) (d : Data) (x h k : Nat) : Data :=
  play b 0 i {d with m := prepare b d.m x h} (List.replicate (k-2) (.hash (con 0) (con 0)))

theorem midSpec (b : Ctx) (i : Nat) (d : Data) (x h k : Nat) (hx : 64 ≤ x) (hk : 2 ≤ k)
    {l r : Dg} (left : rd d.m x 256 = l)
    (rightLo : rd d.m (x+32) 176 = r.extractLsb' 0 176)
    (rightHi : rd d.m (x+56) 64 = r.extractLsb' 192 64)
    (taggedPad : rd d.m 32 256 = GradedParent.C2.T.swapW23 (BitVec.ofNat 16 (h+257) ++ (0 : BitVec 240))) :
    let e := hardMid b i d x h k
    e.q = d.q ∧ Frame d.m (tagged d.m x h) (x+54) (x+56) ∧ Frame (tagged d.m x h) e.m 0 32 ∧
      b.o.compression (rd e.m 0 512) =
        hardTail b (BitVec.ofNat 16 (h+257)) (k-1) (initVal b h l r) := by
  unfold hardMid
  rw [prepared b h hx left rightLo rightHi]
  let z : Data := {d with m := put (tagged d.m x h) 0 (initVal b h l r)}
  have f : Frame (tagged d.m x h) z.m 0 32 := Frame.write le_rfl (by decide)
  have pad : rd z.m 32 256 = GradedParent.C2.T.swapW23 (BitVec.ofNat 16 (h+257) ++ (0 : BitVec 240)) := by
    rw [f.read (by decide)]
    unfold tagged;rw [far _ _ (by omega)];exact taggedPad
  have p := repeatHash b i (k-2) z (initVal b h l r) (BitVec.ofNat 16 (h+257))
    (selfRead _ _ _) pad
  rw [show k-1=k-2+1 by omega]
  exact ⟨p.1,taggedFrame d.m x h,f.chain p.2.1,p.2.2⟩

end C20A
