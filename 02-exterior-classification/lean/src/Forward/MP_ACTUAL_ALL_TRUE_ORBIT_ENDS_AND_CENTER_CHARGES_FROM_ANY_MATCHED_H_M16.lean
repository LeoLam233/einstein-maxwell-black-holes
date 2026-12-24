import TOD2_FORWARD_MP_ACTUAL_KILLING_NORM_ALONE_RECOGNIZES_ORIGINAL_OUTER_MODEL_END_M15
import TOD2_FORWARD_MP_ACTUAL_ORBIT_END_LABELS_ARE_THE_VERY_SAME_PHYSICAL_CENTER_SIDES_M16
import TOD2_FORWARD_MP_ACTUAL_MATCH_SUPPLIES_SAME_HODGE_AND_ALL_LABELED_CENTER_CHARGES_M12
import integration_tod3.RecoveryActualMatchingMPChartReadsTrueRawHarmonicDevelopedOrbit

/-! Given any matching chart, not necessarily in an oriented Euclidean
rest frame, the actual chosen outer orbit end is uniquely the unbounded
punctured-model end, each remaining actual orbit end is the matching
specific pole, and the same physical Hodge reads all identified center
charges.  No independent flow conjugacy, spatial registration or
pointwise flux premise is used. -/
namespace EMClassification.MPCenters
open Set Filter Function Topology Metric ConverseGlue GeodesicPath Tod3.Recovery KNConverse
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_matching_chart_alone_identifies_the_true_outer_and_all_charged_labeled_inner_ends
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (hk:0<k) (α θ:ℝ)
    (C:ChartDiffeo H.outside (MPregion P)) (m:MatchesMPInAt H P α θ C) :
    ∃T:Option (Fin k)≃TopologicalEnd (OrbitSpace H.flow H.outside),
      IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι (T none)∧
      Nonempty (Fin k≃InnerEnds H.flow H.outside (T none))∧
      (∀K:{A:Set (OrbitSpace H.flow H.outside) // IsCompact A},∃δ>0,∀(j:Fin k) (z:H.outside),
        dist (actualSingleCoulombSpatialProjection (C.toFun z.val)) (P.mpActualEuclideanCenter j)<δ→
        Quotient.mk (orbitSetoid H.flow H.outside) z∈(T (some j)).side K)∧
      ∃B:MetricField M,ActualDualOn H.outside H.g H.F B∧MPPhysicalCenterCharges H P θ C B := by
  have flow (t:ℝ) (x:M) (hx:x∈H.outside):C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0:=
    actual_recovery_matching_MP_full_affine_original_stationary_flow H P α θ C m x hx t
  have esc:=P.mp_actual_raw_stationary_normalization_forces_unbounded_space_in_every_matched_chart H hk α θ C m
  obtain ⟨T,t₀,labels,side⟩:=P.mp_actual_matched_original_stationary_orbit_end_has_each_actual_center_as_labeled H α
    m.1.1.ne' C flow esc
  obtain ⟨B,hB,charges⟩:=P.mp_actual_forward_match_identifies_the_one_oriented_dual_and_every_labeled_center_charge H α θ C m
  exact ⟨T,t₀,labels,side,B,hB,charges⟩
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_matching_chart_alone_identifies_the_true_outer_and_all_charged_labeled_inner_ends
