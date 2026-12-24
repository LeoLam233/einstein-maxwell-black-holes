import TOD6_ACTUAL_HORIZON_AFFINE_RICCI_MAXWELL

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Translation of the original actual metric introduces no
quadratic chart term, so the whole physical Γ operator, not
only its selected slots, is exactly the same at the shifted point. -/
theorem ClassificationInput.actual_corner_translation_reads_whole_physical_gamma
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z x : SpaceTimeModel)
    (hx : z+x ∈ (extChartAt STModel p).target) :
    chartGamma (nullFluxBoxMetric (coordTensor H.g p) z
      (ContinuousLinearEquiv.refl ℝ SpaceTimeModel)) x =
      chartGamma (coordTensor H.g p) (z+x) := by
  let I := ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  let F := coordTensor H.g p
  have hTar : z+I x ∈ (extChartAt STModel p).target := hx
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact horizon_affine_metric_connection_slots F z x I
    (coordTensor_symm H.g H.lorentz p) (chartB_symm H.g H.lorentz p _)
    (actualMetricJetAt H.g H.g_smooth p _ hTar) (actualWritten_lorentz_det_negative H.g H.lorentz p hTar)
    (H.actual_horizon_affine_connection_and_jet p z I hTar).2 u v

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_corner_translation_reads_whole_physical_gamma
