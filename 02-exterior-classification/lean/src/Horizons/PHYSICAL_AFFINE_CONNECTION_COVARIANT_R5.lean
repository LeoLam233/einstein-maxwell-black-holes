import TOD6_AFFINE_WRITTEN_ISOMETRY
import TOD6_HORIZON_CHART_BILINEAR_DETERMINANT_INJECTIVE
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_affine_metric_chartDB_read
    (G : Cov2) (z₀ x : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (h₀ : MetricJetAt G (z₀+L x))
    (h₁ : MetricJetAt (nullFluxBoxMetric G z₀ L) x) (d u v : SpaceTimeModel) :
    chartDB (nullFluxBoxMetric G z₀ L) x d u v =
      chartDB G (z₀+L x) (L d) (L u) (L v) := by
  let F := fun y : SpaceTimeModel => z₀+L y
  let B := fun z => chartB G z (L u) (L v)
  have hRead : (fun y => immersionMetric G F y u v) = B ∘ F := by
    funext y
    have hFy : fderiv ℝ F y = L.toContinuousLinearMap :=
      (L.toContinuousLinearMap.hasFDerivAt.const_add z₀).fderiv
    simp only [immersionMetric,hFy,Function.comp_apply,B]
    rfl
  have hB := (h₀.chartB_diff.clm_apply (differentiableAt_const (L u))).clm_apply
    (differentiableAt_const (L v))
  have hF : HasFDerivAt F L.toContinuousLinearMap x :=
    L.toContinuousLinearMap.hasFDerivAt.const_add z₀
  rw [← (nullArea_affine_writtenIsometry G z₀ x L).metricDerivative h₁ h₀ d u v,immersionDM,hRead,
    (hB.hasFDerivAt.comp x hF).fderiv,ContinuousLinearMap.comp_apply]
  have h := chart_metric_diff_eq h₀ h₀.chartB_diff (L d) (L u) (L v)
  have hB' := ((h₀.chartB_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (L u) (F x))).clm_apply
    (hasFDerivAt_const (L v) (F x))).fderiv
  change fderiv ℝ B (F x) (L d) = _
  rw [hB']
  simpa [ContinuousLinearMap.flip_apply] using h

theorem horizon_affine_metric_connection_slots
    (G : Cov2) (z₀ x : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    (hSym : ∀ z i j, G z i j = G z j i)
    (hSym₀ : ∀ a b, chartB G (z₀+L x) a b = chartB G (z₀+L x) b a)
    (h₀ : MetricJetAt G (z₀+L x)) (hD : (G (z₀+L x)).det < 0)
    (h₁ : MetricJetAt (nullFluxBoxMetric G z₀ L) x) (u v : SpaceTimeModel) :
    L (chartGamma (nullFluxBoxMetric G z₀ L) x u v) =
      chartGamma G (z₀+L x) (L u) (L v) := by
  let G' := nullFluxBoxMetric G z₀ L
  let z := z₀+L x
  apply horizon_chartB_injective_of_det G z (isUnit_iff_ne_zero.mpr hD.ne)
  ext a
  let w := L.symm a
  have hw : L w = a := L.apply_symm_apply a
  have hA := chartGamma_lower (nullArea_affineMetric_det_negative G z₀ x L hD).ne
    (nullArea_affineMetric_symm G z₀ L hSym) w u v
  simp only [horizon_affine_metric_chartDB_read G z₀ x L h₀ h₁,
    nullFluxBoxMetric_bilinear,hw] at hA
  have hB := chartGamma_lower hD.ne hSym a (L u) (L v)
  rw [hSym₀ _ a,hSym₀ _ a]
  linarith only [hA,hB]

end
end EMClassification
#print axioms EMClassification.horizon_affine_metric_chartDB_read
#print axioms EMClassification.horizon_affine_metric_connection_slots
