import CommitGolfCandidate.D2FullData
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace CommitGolfCandidate.RungD.Tile
/-- Check consecutive slices against the exact outgoing fact log of their predecessor. -/
private theorem verifyAppend (f : Frame) (xs ys : List Action)
    (a : verify 96 f xs=true) (b : verify 96 (finalState f xs) ys=true) : verify 96 f (xs++ys)=true := by
  induction xs generalizing f with
  | nil => exact b
  | cons x xs ih =>
    obtain ⟨ok,rest⟩:=Bool.and_eq_true_iff.mp a
    exact Bool.and_eq_true_iff.mpr ⟨ok,ih _ rest b⟩
private def f1 := finalState (initFrame 96) stripe0
private def f2 := finalState f1 stripe1
private def f3 := finalState f2 stripe2
private def f4 := finalState f3 stripe3
private theorem v0 : verify 96 (initFrame 96) stripe0=true := by decide +kernel
private theorem v1 : verify 96 f1 stripe1=true := by decide +kernel
private theorem v2 : verify 96 f2 stripe2=true := by decide +kernel
private theorem v3 : verify 96 f3 stripe3=true := by decide +kernel
private theorem v4 : verify 96 f4 tailActions=true := by decide +kernel
private theorem allActions : verify 96 (initFrame 96) fullCore=true := by
  unfold fullCore stripeActions
  rw [List.append_assoc,List.append_assoc,List.append_assoc]
  exact verifyAppend _ _ _ v0 (verifyAppend _ _ _ v1 (verifyAppend _ _ _ v2 (verifyAppend _ _ _ v3 v4)))
private theorem outgoing : Good (finalState (initFrame 96) fullCore).facts (rootInput 96++retained 96++fiveFacts)=true := by decide +kernel
theorem fullFacts : CheckCore 96 fullCore := by
  exact ⟨allActions,outgoing,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
end CommitGolfCandidate.RungD.Tile
