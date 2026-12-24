import TOD6_ACTUAL_HORIZON_WRITTEN_STATE_TRANSPORT

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
open GeodesicPath
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The inverse boost parameter relation is transported into exact
original phase equivariance, with no restriction on a single
chart containing the geodesic segment. -/
theorem actual_horizon_boost_parameter_phase (p : M) (t : ℝ)
    (ht : H.flow.eval t p ∈ (extChartAt STModel p).source)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hL : L.toContinuousLinearMap =
      fderiv ℝ (H.stationWrite t p p) (extChartAt STModel p p))
    (u v : SpaceTimeModel) (hUV : L.symm v = u) :
    let e := extChartAt STModel p
    phaseOut p (e (H.flow.eval t p),v) = H.stationaryPhase t (phaseOut p (e p,u)) := by
  have hUV' : v = L u := by rw [←hUV,L.apply_symm_apply]
  change phaseOut p (extChartAt STModel p (H.flow.eval t p),v) = _
  rw [hUV']
  change phaseOut p (extChartAt STModel p (H.flow.eval t p),L.toContinuousLinearMap u) = _
  rw [hL]
  exact H.actual_horizon_written_state_transport p t ht u

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_boost_parameter_phase

