import CommitGolfCandidate.C20A.UpperStep
import CommitGolfCandidate.C20A.HighCode

namespace C20A
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp C19B C19B.Prover
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048
attribute [local irreducible] rd put

def reps (j : Fin 8) :=
  match j.val with | 0 => 3 | 1 => 3 | 2 => 6 | 3 => 6 | 4 => 12 | _ => 17
def width (j : Fin 8) :=
  match j.val with | 0 => 235 | 1 => 235 | 2 => 233 | 3 => 233 | 4 => 231 | _ => 230
def rowCount (j : Fin 8) := 2^(15-j.val)

theorem rowBounds (j : Fin 8) : 256 ≤ rowCount j ∧ 2 * rowCount j ≤ 65536 := by
  fin_cases j <;> decide

structure Upper (b : Ctx) (tree : Tree) : Prop where
  soft : ∀ n, 0 < n → n < 262144 → (n < 256 ∨ 65536 ≤ n) →
    tree n = keepLow 238 (pairHash b tree n)
  hard : ∀ j : Fin 8, ∀ n, rowCount j ≤ n → n < 2*rowCount j →
    tree n = hardValue b tree (9+j.val) (reps j) (width j) n

private def zeroFT (f : F) : F := ⟨f.b, 0, f.y⟩

private theorem zeroFT_val (t i : Nat) (f : F) : (zeroFT f).val t i = f.val 0 i := by
  simp only [zeroFT, F.val, F.raw, Nat.zero_mul, Nat.mul_zero]

private def zeroActT : Act → Act
  | .hash a d => .hash (zeroFT a) (zeroFT d)
  | .perm a d => .perm (zeroFT a) (zeroFT d)
  | .coin a => .coin (zeroFT a)
  | .sh a d => .sh (zeroFT a) (zeroFT d)
  | .ld29 a => .ld29 (zeroFT a)
  | .ld30 a => .ld30 (zeroFT a)
  | .ld7 a => .ld7 (zeroFT a)
  | .lh7 a => .lh7 (zeroFT a)
  | .sd29 a => .sd29 (zeroFT a)
  | .sd30 a => .sd30 (zeroFT a)
  | .sd7 a => .sd7 (zeroFT a)
  | .sw7 a => .sw7 (zeroFT a)
  | .xor => .xor
  | .mask f => .mask (zeroFT f)
  | .set29 f => .set29 (zeroFT f)

private theorem tick_zeroActT (b : Ctx) (t i : Nat) (d : Data) (a : Act) :
    tick b t i d (zeroActT a) = tick b 0 i d a := by
  cases a <;> dsimp only [zeroActT, tick] <;> repeat rw [zeroFT_val]

private theorem play_zeroActT (b : Ctx) (t i : Nat) (d : Data) (ops : List Act) :
    play b t i d (ops.map zeroActT) = play b 0 i d ops := by
  unfold play
  rw [List.foldl_map, show (fun acc x => tick b t i acc (zeroActT x)) = tick b 0 i from
    funext fun acc => funext fun x => tick_zeroActT b t i acc x]

private theorem maps_zeroActT {b : Ctx} {t i : Nat} {ops : List Act} {P Q : Inv}
    (eq : ops.map zeroActT = ops) (h : Maps b 0 i ops P Q) : Maps b t i ops P Q := by
  intro d hd
  rw [← eq, play_zeroActT]
  exact h d hd

private theorem soft7Ops_zero : soft7Ops.map zeroActT = soft7Ops := rfl

private theorem softOps_zero (n : Nat) : (softOps n).map zeroActT = softOps n := rfl

private theorem hardOps_zero (n h k w : Nat) : (hardOps n h k w).map zeroActT = hardOps n h k w := by
  simp only [hardOps, cutOps, List.map_append, List.map_cons, List.map_nil, List.map_replicate]
  rfl

variable {b : Ctx} {tree : Tree} {a z e : Site} {u u_c m m_in tot c : Nat}

theorem bandEnd {msg : MessageAt} {P : Inv} {n h : Nat}
    (v : Way b 0 a z c P (Layer b msg tree n h n)) :
    Way b 0 a z c P (Band b msg tree n) :=
  fun s hs q pre c' tail => v s hs q pre c' (fun m j hm post => tail m j hm post.close)

theorem softBand (law : Upper b tree) (msg : MessageAt) (u m tot : Nat)
    (hm : u * (m + 1) = tot) (hn : tot ≤ 65536) (ok : 2*tot ≤ 256)
    (enter' : Connects 0 a e u_c []) (loop : Repeats 0 m e z c (batchOps u (softOps tot) u)) :
    Way b 0 a z (u_c+(m+1)*c) (Band b msg tree (2*tot)) (Band b msg tree tot) := by
  apply bandEnd (h:=0)
  apply (enter' b 0 le_rfl _ _ (simpleStart b msg tree tot)).join
  have eq : Layer b msg tree tot 0 tot = Layer b msg tree tot 0 (u * (m + 1)) := by rw [hm]
  rw [eq]
  apply loop b 0 le_rfl (fun i => Layer b msg tree tot 0 (u * i))
  intro i hi
  rw [Nat.mul_succ]
  refine batchMap (P := Layer b msg tree tot 0) u (fun k hk => ?_)
  have hle : u * i ≤ u * m := Nat.mul_le_mul_left u hi
  have hlt : u * i + k < tot := by rw [← hm, Nat.mul_succ]; omega
  exact softMap b msg tree (by omega) hlt (by omega) (by omega) (law.soft _ (by omega) (by omega) (by omega))

/-- Between the two soft bands there is no addressable height-seven layer.
The two temporary outputs occupy the next two height-eight slots. -/
structure Fusion (b : Ctx) (msg : MessageAt) (tree : Tree) (i : Nat) (m : Mem) (q : Nat) : Prop where
  below : Band b msg tree 262144 m q
  done : ∀ j, 65536 ≤ j → j < 65536+i → Known tree m j

private theorem fusionHash (law : Upper b tree) {m : Mem} {x y j : Nat}
    (lo : 65536 ≤ j) (hi : j < 262144)
    (l : rd m x 256 = tree (2*j)) (r : rd m (x+32) 256 = tree (2*j+1)) :
    rd (saveTop b m x y 238) y 256 = tree j ∧ Frame m (saveTop b m x y 238) y (y+32) := by
  constructor
  · rw [law.soft _ (by omega) hi (by omega),← softHash b tree m j x l r]
    exact cutTop (by decide) (hashRead b m x y)
  · exact (hashFrame b m x y).chain (highCutFrame _ _ _)

private def fx (i : Nat) := 4848661456+184320*i
private def fy (i : Nat) := 4313841664+32*i
private theorem fusionMap (law : Upper b tree) (msg : MessageAt) (i : Nat) (hi : i < 65536) :
    Maps b 0 i fusionRow (Fusion b msg tree i) (Fusion b msg tree (i+1)) := by
  intro d p
  let m := saveTop b d.m (fx i+92160) (fy i+32) 238
  let v := saveTop b m (fx i) (fy i) 238
  let w := saveTop b v (fy i) (fy i) 238
  have inp (n : Nat) (lo : 262144 ≤ n) (hi : n < 524288) : rd d.m (nodeAt n) 256 = tree n := by
    have k := (p.below.heap n lo hi (by omega)).1
    simpa only [if_neg (show ¬ TagC n by unfold TagC;omega),Node] using k
  have src (x n : Nat) (lo : 262144 ≤ n) (hn : n < 524288) (eq : x = nodeAt n) :
      rd d.m x 256 = tree n := by rw [eq];exact inp n lo hn
  obtain ⟨r,fr⟩ := fusionHash (y:=fy i+32) (x:=fx i+92160) (j:=2*(65536+i)+1) law
    (by omega) (by omega) (m:=d.m)
    (by exact src _ _ (by omega) (by omega) (by unfold nodeAt fx;omega))
    (by exact src _ _ (by omega) (by omega) (by unfold nodeAt fx;omega))
  change rd m _ _ = _ at r
  change Frame d.m m _ _ at fr
  obtain ⟨l,fl⟩ := fusionHash (y:=fy i) (x:=fx i) (j:=2*(65536+i)) law (by omega) (by omega) (m:=m)
    (by rw [fr.read (by unfold fy fx;omega)];exact src _ _ (by omega) (by omega) (by unfold nodeAt fx;omega))
    (by rw [fr.read (by unfold fy fx;omega)];exact src _ _ (by omega) (by omega) (by unfold nodeAt fx;omega))
  change rd v _ _ = _ at l
  change Frame m v _ _ at fl
  obtain ⟨res,fo⟩ := fusionHash (y:=fy i) (x:=fy i) (j:=65536+i) law (by omega) (by omega) l
    (by rw [fl.read (by omega),r])
  have frame : Frame d.m w (fy i) (fy i+64) :=
    (fr.grow (by omega) (by omega)).chain ((fl.chain fo).grow le_rfl (by omega))
  have eq (j : Nat) (hj : j ≤ 48) : (highF 65536 j).val 0 i = fy i+j := by
    unfold highF F.val F.raw fy modulus;dsimp;omega
  have x0 : (f7 0).val 0 i = fx i := by simp only [f7,F.val,F.raw,fx,modulus];omega
  have x1 : (f7 1).val 0 i = fx i+92160 := by simp only [f7,F.val,F.raw,fx,modulus];omega
  have ev : (play b 0 i d fusionRow).m = w := by
    simp only [fusionRow,play,List.foldl_cons,List.foldl_nil,tick,x0,x1,
      eq 0 (by decide),eq 16 (by decide),eq 32 (by decide),eq 48 (by decide),
      val_con (n:=70368744177663) (by decide),add_zero]
    rfl
  have q : (play b 0 i d fusionRow).q = d.q := rfl
  rw [ev,q]
  refine ⟨⟨p.below.endTape,⟨(frame.read (by unfold fy;omega)).trans p.below.pad.1,
    (frame.read (by unfold fy;omega)).trans p.below.pad.2⟩,?_,?_,?_⟩,?_⟩
  · intro j hj; exact frame.saved (p.below.saved j hj) (by unfold spanAt fy;omega)
  · intro g hg;exact (p.below.cache g hg).move frame (by unfold cellBase blockAt fy;omega)
  · intro j lo hi' keep;exact (p.below.heap j lo hi' keep).frame frame (by unfold nodeAt fy;omega)
  · intro j lo lt
    by_cases e : j=65536+i
    · subst j
      apply Known.ofNode
      · unfold Node;rw [show nodeAt (65536+i) = fy i by unfold nodeAt fy;omega];exact res
      · rw [law.soft _ (by omega) (by omega) (by omega)];exact cleanKeep _ (by decide)
    exact (p.done _ lo (by omega)).frame frame (by unfold nodeAt fy;omega)

theorem fusedBands (law : Upper b tree) (msg : MessageAt) :
    Way b 0 header7 header9 2492444 (Band b msg tree 262144) (Band b msg tree 65536) := by
  have h := check_fusionLoop b (fun j => Fusion b msg tree (256*j)) (by
    intro t ht i hi
    rw [Nat.mul_succ]
    unfold fusionOps
    refine map_subActT (u:=2) (ops:=batchOps 256 fusionRow 256) ?_
    refine batchMap (u:=256) (ops:=fusionRow) (P:=Fusion b msg tree) 256 (fun k hk => ?_)
    exact maps_zeroActT (ops:=fusionRow) rfl (fusionMap law msg _ (by omega)))
  have e := check_fusionEntry b 0 le_rfl (Band b msg tree 262144) (Fusion b msg tree (256*0))
    (fun _ p => ⟨p,by intro j lo hi;omega⟩)
  intro s hs q pre c' tail
  apply (e.join h) s hs q pre c'
  intro u r hu p
  apply tail u r hu
  refine ⟨p.below.endTape,p.below.pad,p.below.saved,p.below.cache,?_⟩
  intro j lo hi keep
  rcases keep with h|h
  · exact p.done j lo h
  · exact p.below.heap j h hi (Or.inr h)

theorem hardBandJ (law : Upper b tree) (msg : MessageAt) (j : Fin 8)
    (u h rep w m m_in u_t tot : Nat)
    (hj : 9 + j.val = h) (hr : reps j = rep) (hw : width j = w) (hut : m_in + 1 = u_t)
    (hm : u * ((m + 1) * u_t) = tot) (hn : tot ≤ 131072) (size : rowCount j = tot)
    (enter' : Connects 0 a e u_c (headerOps h))
    (loop : OuterRepeats m m_in e z c
      ((batchOps u (hardOps tot h rep w) u).map (subActT u_t))) :
    Way b 0 a z (u_c+((m+1)*(u_t*c)+2*m+1)) (Band b msg tree (2*tot)) (Band b msg tree tot) := by
  subst hj; subst hr; subst hw; subst hut
  apply bandEnd (h:=9+j.val)
  apply (enter' b 0 le_rfl _ _ (hardStart b msg tree tot _ (by omega))).join
  have eq : Layer b msg tree tot (9+j.val) tot = Layer b msg tree tot (9+j.val) (u * ((m + 1) * (m_in + 1))) := by rw [hm]
  rw [eq]
  apply loop b (fun idx => Layer b msg tree tot (9+j.val) (u * idx))
  intro t ht i hi
  rw [show u * ((m_in + 1) * t + i + 1) = u * ((m_in + 1) * t + i) + u by rw [Nat.mul_add, Nat.mul_one]]
  apply map_subActT
  refine batchMap (u := u) (ops := hardOps tot (9+j.val) (reps j) (width j))
    (P := Layer b msg tree tot (9+j.val)) u (fun k hk => ?_)
  have hidx : (m_in + 1) * t + i < (m + 1) * (m_in + 1) := by
    have ut := Nat.mul_le_mul_left (m_in + 1) ht
    have hm' : (m + 1) * (m_in + 1) = (m_in + 1) * m + (m_in + 1) := by
      rw [Nat.mul_comm (m + 1) (m_in + 1), Nat.mul_add, Nat.mul_one]
    omega
  have hlt : u * ((m_in + 1) * t + i) + k < tot := by
    have uu := Nat.mul_le_mul_left u (Nat.succ_le_of_lt hidx)
    rw [Nat.mul_succ] at uu
    rw [← hm]; omega
  exact maps_zeroActT (hardOps_zero tot (9+j.val) (reps j) (width j))
    (hardMap b msg tree hn hlt (by omega) (by omega)
      (by unfold reps; fin_cases j <;> simp) (by unfold width; fin_cases j <;> simp)
      (by unfold width; fin_cases j <;> simp)
      (by have r := rowBounds j; rw [size] at r; omega) (law.hard j _ (by omega) (by omega)))

private theorem way_cast {t c' : Nat} {P Q : Inv}
    (h : Way b t a z c P Q) (hc : c = c') : Way b t a z c' P Q :=
  hc ▸ h

set_option maxHeartbeats 5000000 in
theorem highBands (law : Upper b tree) (msg : MessageAt) :
    Way b 0 header7 exitBlock 5230179 (Band b msg tree 262144) (Band b msg tree 1) := by
  have h8 := fusedBands law msg
  have h9 := hardBandJ law msg 0 128 9 3 235 127 1 2 32768 rfl rfl rfl rfl rfl (by decide) rfl check_entry9 check_loop9
  have h10 := hardBandJ law msg 1 128 10 3 235 127 0 1 16384 rfl rfl rfl rfl rfl (by decide) rfl check_entry10 check_loop10
  have h11 := hardBandJ law msg 2 128 11 6 233 63 0 1 8192 rfl rfl rfl rfl rfl (by decide) rfl check_entry11 check_loop11
  have h12 := hardBandJ law msg 3 128 12 6 233 31 0 1 4096 rfl rfl rfl rfl rfl (by decide) rfl check_entry12 check_loop12
  have h13 := hardBandJ law msg 4 128 13 12 231 15 0 1 2048 rfl rfl rfl rfl rfl (by decide) rfl check_entry13 check_loop13
  have h14 := hardBandJ law msg 5 128 14 17 230 7 0 1 1024 rfl rfl rfl rfl rfl (by decide) rfl check_entry14 check_loop14
  have h15 := hardBandJ law msg 6 128 15 17 230 3 0 1 512 rfl rfl rfl rfl rfl (by decide) rfl check_entry15 check_loop15
  have h16 := hardBandJ law msg 7 128 16 17 230 1 0 1 256 rfl rfl rfl rfl rfl (by decide) rfl check_entry16 check_loop16
  have h17 := softBand law msg 128 0 128 rfl (by decide) (by decide) check_entry17 check_loop17
  have h18 := softBand law msg 64 0 64 rfl (by decide) (by decide) check_entry18 check_loop18
  have h19 := softBand law msg 32 0 32 rfl (by decide) (by decide) check_entry19 check_loop19
  have h20 := softBand law msg 16 0 16 rfl (by decide) (by decide) check_entry20 check_loop20
  have h21 := softBand law msg 8 0 8 rfl (by decide) (by decide) check_entry21 check_loop21
  have h22 := softBand law msg 4 0 4 rfl (by decide) (by decide) check_entry22 check_loop22
  have h23 := softBand law msg 2 0 2 rfl (by decide) (by decide) check_entry23 check_loop23
  have h24 := softBand law msg 1 0 1 rfl (by decide) (by decide) check_entry24 check_loop24
  exact way_cast (((h8.join (h9.join h10)).join ((h11.join h12).join (h13.join (h14.join h15)))).join (((h16.join h17).join (h18.join h19)).join ((h20.join h21).join (h22.join (h23.join h24))))) rfl

end C20A
