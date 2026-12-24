import TOD2_REALIZATION_MP_ACTUAL_OPEN_MANIFOLD_SMOOTH_SIGNATURE_R8
import TOD2_REALIZATION_MP_TRUE_NATIVE_CHRISTOFFEL_R13
import TOD6_HORIZON_ACTUAL_AFFINE_METRIC_CONNECTION_SMOOTH_R2

/-! The actual whole Cartesian MP exterior pays the first metric
jet and its Levi-Civita connection, without any assumed AF chart. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_native_punctured_metric_regular_connection_and_jet
    (P:MPCenters k) (x:P.actualMPExteriorOpen) :
    MetricConnectionAt P.actualMPFullNativeMetric x.val∧
    MetricJetAt P.actualMPFullNativeMetric x.val∧(P.actualMPFullNativeMetric x.val).det≠0 := by
  let U:=P.actualMPExteriorOpen
  have C (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>P.actualMPFullNativeMetric z i j) U := by
    intro z Z
    exact ((P.actual_mp_manifold_exterior_native_coefficients_smooth ⟨z,Z⟩).1 i j).contDiffWithinAt
  have sym (z:E) (a b:Ix4):P.actualMPFullNativeMetric z a b=P.actualMPFullNativeMetric z b a:=by
    by_cases Q:a=b
    · subst b
      rfl
    · simp only [actualMPFullNativeMetric,mpStaticNativeMetric,Matrix.diagonal_apply_ne _ Q,
        Matrix.diagonal_apply_ne _ (Ne.symm Q)]
  have D (z:E) (Z:z∈U) : (P.actualMPFullNativeMetric z).det≠0 := by
    have N : 0<P.actualMPFullNativeH z:=P.actualMPAmbientH_pos _
    have H : P.actualMPFullNativeH z≠0:=N.ne'
    simp [actualMPFullNativeMetric,mpStaticNativeMetric,Matrix.det_diagonal,Fin.prod_univ_succ,H]
  obtain ⟨G,J⟩:=horizon_written_metricConnectionAt_of_smooth_coefficients P.actualMPFullNativeMetric
    U.isOpen C D sym x.property
  exact ⟨G,J,D x.val x.property⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_native_punctured_metric_regular_connection_and_jet
