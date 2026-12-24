import NULL_AREA_GRADIENT_READ
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2

open Set Filter Function Metric
namespace EMClassification
noncomputable section

/-- With the same future time column normalized to one, minus the
physical raised null conormal is a nonzero future null vector. -/
theorem horizon_corner_normalized_raised_conormal_is_future_null
    (G : Cov2) (x : SpaceTimeModel) (W : SpaceTimeModel → SpaceTimeModel)
    (hDet : IsUnit (G x).det)
    (hSym : ∀ u v : SpaceTimeModel, chartB G x u v = chartB G x v u)
    (q : SpaceTimeModel →L[ℝ] ℝ) (hOne : q (W x) = 1)
    (hNull : chartB G x (chartGradient G q x) (chartGradient G q x) = 0) :
    let k := -chartGradient G q x
    k ≠ 0 ∧ chartB G x k k = 0 ∧ ChartCausal G W x k := by
  dsimp only
  let u := chartGradient G q x
  have hPair := chartGradient_pair G q x (W x) hDet
  rw [q.hasFDerivAt.fderiv,hOne] at hPair
  have hTime : chartB G x (-u) (W x) < 0 := by
    rw [map_neg,neg_apply,hSym u (W x),hPair]
    norm_num
  have hNull' : chartB G x (-u) (-u) = 0 := by
    simpa only [map_neg,neg_apply,neg_neg] using hNull
  have hk : -u ≠ 0 := by
    intro h
    rw [h,map_zero,zero_apply] at hTime
    exact (lt_irrefl _ hTime)
  exact ⟨hk,hNull',hNull'.le,hTime⟩

end
end EMClassification
#print axioms EMClassification.horizon_corner_normalized_raised_conormal_is_future_null
