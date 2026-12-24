import TOD4_TOD5_S1_ACTUAL_ONE_TRUE_LOCAL_SMOOTHING_ROOM_OWNS_ITS_CLOSED_HEIGHT_CLOCK_AND_GENUINE_PRODUCT_PRICES_R2
import TOD4_TOD5_S1_ACTUAL_THE_SAME_NATIVE_CLOSED_HEIGHT_AND_REAL_INWARD_KERNEL_FIT_ONE_BUFFERED_SMOOTHING_PATCH_R4
namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 9000000 in
/-- The edge mollifier is confined to the very price domain of
the preceding genuine physical clock room. Its target lies
inside the relative closed visible set and its donor samples
are in the open positive original wedge. In particular there
is no call to an arbitrary extension of the weak height across
its finite null edge. -/
theorem ActualS1WrittenPhysicalWeakRoom.actual_the_same_priced_room_pays_a_compact_target_and_real_inward_open_sampling
    {H : ClassificationInput (M:=M) (S:=S)} {π : X→M} {V : (q : M)→TVec q}
    {U : Set X} {φ : ℝ×X→X} {r : ℝ} {A : ActualS1ShortLocalFlowData U φ r} {τ : X→ℝ}
    {E P T : Set X} {D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))}
    {e : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel}
    {W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E}
    (N : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D e W)
    (q : Quotient (actualS1ShortLocalFlowSetoid U φ r A)) (Q : q∈closure D∩W.O)
    (b : ℝ) (b₀ : 0<b) (room : ball (e q) b⊆N.Z) :
    let C := N.Z∩{y|N.lo y≤N.hi y}
    let D' := N.Z∩{y|N.lo y<N.hi y}
    ∃ (d : SpaceModel) (s c ε₀ : ℝ),0<c∧c<s∧s<b∧0<ε₀∧
      let Y := ball (e q) s∩D'
      let K := closedBall (e q) c∩C
      IsOpen Y∧IsCompact K ∧ K⊆closure Y∧closure Y⊆ball (e q) b∩C∧
      Y⊆ball (e q) b∩D'∧
      ∀ ε∈Ioo (0:ℝ) ε₀,∀ x∈K,∀ h : SpaceModel,‖h‖≤ε→x+ε•d-h∈Y := by
  intro C D'
  obtain ⟨d,s,c,bound,c₀,cs,sb,b₀',YO,KY,YK,samples⟩ :=
    N.actual_true_inward_samples_and_the_exact_closed_native_height_share_one_buffered_open_smoothing_patch q Q b b₀ room
  let L := closedBall (e q) c
  have LC : IsCompact L := isCompact_closedBall _ _
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp LC
  have LZ : L⊆N.Z := fun _ x=>room (mem_ball.mpr ((mem_closedBall.mp x).trans_lt (cs.trans sb)))
  let L' : Set L := {x|N.lo x.val≤N.hi x.val}
  have LL : IsClosed L' :=
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp (N.lo_smooth.continuousOn.mono LZ))
      (continuousOn_iff_continuous_domRestrict.mp (N.hi_smooth.continuousOn.mono LZ))
  have Kc : IsCompact (L∩C) := by
    have h : (Subtype.val : L→SpaceModel) '' L'=L∩C := by
      ext x
      constructor
      · rintro ⟨y,Y,rfl⟩
        exact ⟨y.2,LZ y.2,Y⟩
      · intro X
        exact ⟨⟨x,X.1⟩,X.2.2,rfl⟩
    rw [←h]
    exact LL.isCompact.image continuous_subtype_val
  refine ⟨d,s,c,bound,c₀,cs,sb,b₀',YO,Kc,(fun _ x=>KY ⟨x.1,x.2.2⟩),?_,?_,?_⟩
  · intro y Y
    have P := YK Y
    exact ⟨P.1,room P.1,P.2⟩
  · intro y Y
    exact ⟨mem_ball.mpr ((mem_ball.mp Y.1).trans sb),Y.2⟩
  · intro ε εB y Y v V
    exact samples ε εB y ⟨Y.1,Y.2.2⟩ v V

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1WrittenPhysicalWeakRoom.actual_the_same_priced_room_pays_a_compact_target_and_real_inward_open_sampling
