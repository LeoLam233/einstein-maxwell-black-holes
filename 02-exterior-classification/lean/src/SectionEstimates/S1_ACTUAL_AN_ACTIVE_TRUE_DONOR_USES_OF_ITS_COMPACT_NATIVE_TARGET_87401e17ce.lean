import TOD4_TOD5_S1_ACTUAL_ONE_PRICED_CLOSED_PHYSICAL_ROOM_PAYS_OPEN_INWARD_SAMPLES_ON_ITS_SAME_GAP_R2

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Manifold Topology ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 8100000 in
/-- An open smoothing room and the closed support of its
partition can cross the boundary of the positive gap. The
physical price uses only the part of that support in the
actual closed DOC base. That part is precisely in the true
receiver target, including a coincident pair of original
horizon faces. -/
theorem ActualS1WrittenPhysicalWeakRoom.actual_support_points_in_the_true_closed_base_are_read_in_the_same_compact_native_target
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (V : (x : M)→TVec x)
    (U : Set X) (φ : ℝ×X→X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r) (τ : X→ℝ)
    (E P T : Set X) (D : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A)))
    (f : OpenPartialHomeomorph (Quotient (actualS1ShortLocalFlowSetoid U φ r A)) SpaceModel)
    (W : ActualS1ShortClosedWeakRoom U φ r A τ id D P T E)
    (R : ActualS1WrittenPhysicalWeakRoom H π V U φ r A τ E P T D f W)
    (O : Set (Quotient (actualS1ShortLocalFlowSetoid U φ r A))) (OW : O⊆W.O)
    (a : SpaceModel) (ρ : ℝ) (room : MapsTo f O (ball a ρ)) :
    let C := R.Z∩{x|R.lo x≤R.hi x}
    let K := closedBall a ρ∩C
    O∩closure D⊆f.symm '' K ∧
      f.symm '' K⊆closure D∧K⊆f.target := by
  intro C K
  have KT : K⊆f.target := fun _ X=>R.ZE X.2.1
  refine ⟨?_,?_,KT⟩
  · intro q Q
    have qW := OW Q.1
    obtain ⟨y,Y,hy⟩ : q∈f.symm '' R.Z := R.Oread ▸ qW
    have yf : f q=y := by rw [←hy,f.right_inv (R.ZE Y)]
    refine ⟨f q,⟨(ball_subset_closedBall (room Q.1)),?_⟩,?_⟩
    · exact ⟨yf.symm ▸ Y,(R.visible q qW).2.mp Q.2⟩
    · rw [yf,hy]
  · rintro q ⟨x,X,rfl⟩
    have qW : f.symm x∈W.O := by rw [R.Oread]; exact ⟨x,X.2.1,rfl⟩
    apply (R.visible _ qW).2.mpr
    rw [f.right_inv (KT X)]
    exact X.2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.ActualS1WrittenPhysicalWeakRoom.actual_support_points_in_the_true_closed_base_are_read_in_the_same_compact_native_target
