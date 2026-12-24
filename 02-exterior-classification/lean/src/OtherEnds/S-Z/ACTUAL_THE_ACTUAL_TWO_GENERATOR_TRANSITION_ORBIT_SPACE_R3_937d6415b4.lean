import TOD6_OTHER_END_ACTUAL_EVERY_TRUE_NULL_ARC_IN_ONE_ORIGINAL_ORDINARY_SPACETIME_ROOM_HAS_IDENTICAL_ANGULAR_LABELS_AT_ITS_ACTUAL_PHYSICAL_ENDPOINTS_USING_ONLY_THE_ORIGINAL_METRIC_AND_VELOCITY_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.the_label_of_a_second_ordinary_room_reads_only_the_two_source_screen_coordinates_on_its_full_true_null_foliation_box
    (H:ClassificationInput (M:=M) (S:=S)) (Φ:ℝ×(ℝ×ℝ)→M) (π:M→ℝ×ℝ) (O:Set M)
    (native:∀ᶠ q:ℝ×(ℝ×ℝ) in 𝓝 0,Φ q∈O ∧ Φ q∈H.HplusClosed ∧
      MDifferentiableAt RModel STModel (fun t:ℝ=>Φ (t,q.2)) q.1 ∧
      H.g (Φ q) (velocity (fun t:ℝ=>Φ (t,q.2)) q.1) (velocity (fun t:ℝ=>Φ (t,q.2)) q.1)=0)
    (inv:∀a b:ℝ,a≤b→∀γ:ℝ→M,ContinuousOn γ (Icc a b)→MapsTo γ (Icc a b) O→
      MapsTo γ (Icc a b) H.HplusClosed→
      (∀t∈Ioo a b,MDifferentiableAt RModel STModel γ t ∧ H.g (γ t) (velocity γ t) (velocity γ t)=0)→π (γ b)=π (γ a)):
    ∃r>0,∀b∈ball (0:ℝ×ℝ) r,∀ t∈Ioo (-r) r,π (Φ (t,b))=π (Φ (0,b)):=by
  obtain ⟨r,hr,sub⟩:=Metric.nhds_basis_ball.mem_iff.mp native
  refine ⟨r,hr,?_⟩
  intro b hb t ht
  have G{u:ℝ}(hu:u∈Ioo (-r) r):=(sub (show (u,b)∈ball 0 r from by
    change max (dist u 0) (dist b 0)<r
    apply max_lt_iff.mpr
    exact ⟨by rwa [Real.dist_eq,sub_zero,abs_lt],hb⟩))
  have step(a c:ℝ)(ha:a∈Ioo (-r) r)(hc:c∈Ioo (-r) r)(le:a≤c):π (Φ (c,b))=π (Φ (a,b)):=by
    have inner(s:ℝ)(hs:s∈Icc a c):s∈Ioo (-r) r:=⟨ha.1.trans_le hs.1,hs.2.trans_lt hc.2⟩
    apply inv a c le (fun s:ℝ=>Φ (s,b))
    · exact fun s hs=>(G (inner s hs)).2.2.1.continuousAt.continuousWithinAt
    · exact fun s hs=>(G (inner s hs)).1
    · exact fun s hs=>(G (inner s hs)).2.1
    · exact fun s hs=>(G (inner s (Ioo_subset_Icc_self hs))).2.2
  have hz:(0:ℝ)∈Ioo (-r) r:=⟨neg_lt_zero.mpr hr,hr⟩
  rcases le_total 0 t with k|k
  · exact step 0 t hz ht k
  · exact (step t 0 ht hz k).symm
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_label_of_a_second_ordinary_room_reads_only_the_two_source_screen_coordinates_on_its_full_true_null_foliation_box
