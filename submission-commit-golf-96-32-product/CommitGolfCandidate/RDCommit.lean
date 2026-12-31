import CommitGolfCandidate.RDCut
import CommitGolfCandidate.RCHigh
import CommitGolfCandidate.RDCache
import CommitGolfCandidate.RungADraw
import CommitGolfCandidate.S5OpenMemory
namespace CommitGolfCandidate.RungD
open CommitGolf CommitGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec R4 RungA
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
attribute [local irreducible] execute readBuffer
abbrev issued (s : MachineState) : Execution := ⟨.success,s,835982706,78464047⟩
def Final (o : Oracle) (m : Message) (r : Tape) (t : MachineState) :=
  readBuffer t 4294971392 32=Late.node (RungC.tree o m r) 24 0 ∧
  Cached 5 o m r (readBuffer t tdAddress 3355443200)
private theorem sliceRead (s : MachineState) (a n : Nat) (lo : tdAddress≤a) (hi : a+n≤7650414624) :
    Late.slice (readBuffer s tdAddress 3355443200) a n=readBuffer s a n := by
  unfold Late.slice
  exact (read_buffer_slice s tdAddress 3355443200 (a-tdAddress) n (by dsimp [tdAddress] at *;omega)).trans
    (congrArg (fun x=>readBuffer s x n) (show tdAddress+(a-tdAddress)=a by omega))
private theorem exited_frame (s : MachineState) (cm:s.getReg .x9=4294971392)
    (src22 : s.getReg .x22 = BitVec.ofNat 64 S5Machine.rootSource) (a n : Nat)
    (lo:tdAddress≤a) (hi:a+n≤7650414624) :
    readBuffer (S5Machine.exited s) a n=readBuffer s a n := by
  obtain ⟨src,dst⟩:=S5Machine.root_registers s src22 cm
  apply R4.readBuffer_congr
  intro j hj
  have top:a+j<2^64:=by omega
  have aligned:tdAddress≤8*((a+j)/8):=by dsimp [tdAddress] at *;omega
  have q:=S5Machine.root_copy_away (S5Machine.rootPrepared s) src dst (BitVec.ofNat 64 (8*((a+j)/8)))
    (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*((a+j)/8)<2^64)];exact aligned)
  change S5Machine.Open.byteAt _ (a+j)=S5Machine.Open.byteAt _ (a+j)
  rw [S5Machine.Open.byte_word, S5Machine.Open.byte_word]
  exact congrArg (fun w=>extractByte w ((a+j)%8)) q

private theorem contents (o : Oracle) (m : Message) (r : Tape) (w z : MachineState)
    (ground : Ground o m r w) (ctx : z.getReg .x9=4294971392)
    (src22 : z.getReg .x22 = BitVec.ofNat 64 S5Machine.rootSource)
    (full : S5Machine.TreeState o.compression (RungA.leafAt o m r) w 24 z)
    (root : readBuffer (S5Machine.exited z) S5Machine.rootDestination 32=S5Machine.treeNode o.compression (RungA.leafAt o m r) 24 0) :
    Final o m r (S5Machine.exited z) := by
  let t:=S5Machine.exited z
  have frame (a n : Nat) (lo:tdAddress≤a) (hi:a+n≤7650414624) :=
    (sliceRead t a n lo hi).trans (exited_frame z ctx src22 a n lo hi)
  refine ⟨root.trans (RungC.refNode o m r 24 0 le_rfl).symm,?_⟩
  constructor
  · intro i hi
    have bounds:=cache_fit i hi
    exact (frame _ _ ((by decide : tdAddress≤Late.rowBase).trans bounds.1)
      (bounds.2.trans (by decide))).trans ((full.salts _ _ bounds.1 bounds.2).trans (ground.leaves i hi))
  · intro i
    have b:=S5Machine.salt_limits i
    exact (frame _ _ ((by decide : tdAddress≤S5Machine.rowBase).trans b.1) (b.2.trans (by decide))).trans
      ((full.salts _ _ b.1 b.2).trans (ground.salts i))
  · intro h lo hi j ok
    have inside:=Late.parent_below_salts h j ok
    have ge : tdAddress≤Late.nodeAddress h j:=by dsimp [tdAddress,Late.nodeAddress];omega
    have val:=full.nodes h hi j ok
    rw [if_neg (by omega)] at val
    exact (frame _ _ ge (inside.trans (by decide))).trans (val.trans (RungC.refNode o m r h j hi).symm)
  · intro h p k pad safe
    have bound:=Late.padValid h p k pad
    have ge : tdAddress≤Late.unusedSlotAddr h p k:=by dsimp [tdAddress,Late.unusedSlotAddr,Late.rowAddress];omega
    obtain ⟨high,rest⟩:=full.pads h p k ⟨pad.height,pad.within,pad.lane,pad.missing⟩
    have low:=rest safe
    have join:=S5Machine.read_join z (S5Machine.unusedSlotAddr h p k) 8 24
    rw [high,low,BitVec.extractLsb'_eq_self] at join
    exact (frame _ _ ge (bound.trans (by decide))).trans join.symm
private theorem extend {o : Oracle} {img : Image} {s w : MachineState} {n c q tail total k : Nat}
    {e : Execution} (pre : R4.DetRun o img s n w c q)
    (post : o.run (execute img tail w true)=pure (e,k)) (split0 : total=n+tail) :
    o.run (execute img total s true)=pure (e.charge c q,q+k) := by
  subst total
  exact (pre tail).trans ((congrArg (fun z : ProbComp (Execution×Nat) =>
    (fun x : Execution×Nat=>(x.1.charge c q,q+x.2)) <$> z) post).trans (by rw [map_pure]))
private theorem charge_draw (t : MachineState) :
    ((⟨.success,t,777261412,78464047⟩ : Execution).charge 58721294 0,0+78464047)=(issued t,78464047) := by
  unfold Execution.charge issued
  simp only [show 58721294+777261412=835982706 by decide,Nat.zero_add]
private theorem charge_high (t : MachineState) :
    ((⟨.success,t,2201235,214059⟩ : Execution).charge 775060177 78249988,78249988+214059)=
    ((⟨.success,t,777261412,78464047⟩ : Execution),78464047) := by
  unfold Execution.charge
  simp only [show 775060177+2201235=777261412 by decide,show 78249988+214059=78464047 by decide]
private theorem uniform {o : Oracle} {image : Image} {init : MachineState} {fuel : Nat}
    (seed end_ : Tape→MachineState)
    (draw : o.run (execute image (16778254+fuel) init true) =ᵈ
      (($ᵗ Tape) >>= fun r=>(fun x : Execution×Nat=>(x.1.charge 58721294 0,x.2)) <$>
        o.run (execute image fuel (seed r) true)))
    (done_ : ∀ r,o.run (execute image fuel (seed r) true)=
      pure ((⟨.success,end_ r,777261412,78464047⟩ : Execution),78464047)) :
    o.run (execute image (16778254+fuel) init true) =ᵈ (($ᵗ Tape) >>= fun r=>pure (issued (end_ r),78464047)) := by
  refine draw.trans ?_
  apply EvalDistEq.bind_right
  intro r
  rw [done_ r,map_pure,charge_draw]
private theorem joined (o : Oracle) (s w z : MachineState)
    (low : MRun o s 227310261 w 775060177 78249988)
    (high : ∀ k,o.run (execute (R4.submission.image .commit) (702822+k) w true)=
      pure ((⟨.success,z,2201235,214059⟩ : Execution),214059)) :
    o.run (execute (R4.submission.image .commit) (2^40-16778254) s true)=
      pure ((⟨.success,z,777261412,78464047⟩ : Execution),78464047) := by
  let fuel:=2^40-16778254-227310261-702822
  have split0 : 2^40-16778254=227310261+(702822+fuel):=by decide
  have run:=extend low (high fuel) split0
  rw [charge_high] at run
  exact run

private theorem suffix (law : LowPhase) (o : Oracle) (m : Message) (r : Tape) (s : MachineState) (seed:AfterDraw m r s) :
    ∃ t,Final o m r t ∧ o.run (execute (R4.submission.image .commit) (2^40-16778254) s true)=
      pure ((⟨.success,t,777261412,78464047⟩ : Execution),78464047) := by
  obtain ⟨w,low,pc,envw,cursors,ground,st,blank⟩:=throughEight law o m r s seed
  obtain ⟨z,ctx,src22,full,path,root⟩:=RungC.High.computed o _ w pc ⟨envw.mode,envw.width,envw.kind⟩ cursors st blank ground.pristine
  exact ⟨S5Machine.exited z,contents o m r w z ground ctx src22 full root,joined o s w _ low path⟩

theorem commitLaw (low : LowPhase) (o : Oracle) (m : Message) :
    ∃ state : Tape→MachineState,
      (o.run (Late.submission.run .commit m) =ᵈ (($ᵗ Tape) >>= fun r=>pure (issued (state r),78464047))) ∧
      ∀ r,Final o m r (state r) := by
  let fuel:=2^40-16778254
  obtain ⟨u,draw,ok⟩:=RungA.draw o m fuel
  have end_ (r : Tape):=suffix low o m r (u r) (ok r)
  refine ⟨fun r=>(end_ r).choose,?_,fun r=>(end_ r).choose_spec.1⟩
  have cut : Late.submission.steps .commit=16778254+fuel := by change 1099511627776=_;decide
  rw [R4.submission_run_commit Late.submission m,cut]
  exact uniform u (fun r=>(end_ r).choose) draw (fun r=>(end_ r).choose_spec.2)
end CommitGolfCandidate.RungD
