import TOD6_HORIZON_ACTUAL_CORNER_NORMALIZED_RAISED_FUTURE_NULL_R2
open Set Filter Function Metric
namespace EMClassification
noncomputable section

/-- Recover the two future raised vectors from the actual shared
ambient metric, with the exact signed lowering coefficients. -/
theorem other_end_actual_corner_two_raised_conormals_have_exact_signed_lowering
    (G : Cov2) (x : SpaceTimeModel) (W : SpaceTimeModel → SpaceTimeModel)
    (hDet : IsUnit (G x).det)
    (hSym : ∀ u v : SpaceTimeModel, chartB G x u v = chartB G x v u)
    (qNeg qPos : SpaceTimeModel →L[ℝ] ℝ)
    (hNeg : qNeg (W x) = 1) (hPos : qPos (W x) = 1)
    (hNNeg : chartB G x (chartGradient G qNeg x) (chartGradient G qNeg x) = 0)
    (hNPos : chartB G x (chartGradient G qPos x) (chartGradient G qPos x) = 0) :
    let kNeg := -chartGradient G qNeg x
    let kPos := -chartGradient G qPos x
    kNeg ≠ 0 ∧ kPos ≠ 0 ∧ chartB G x kNeg kNeg = 0 ∧ chartB G x kPos kPos = 0 ∧
      ChartCausal G W x kNeg ∧ ChartCausal G W x kPos ∧
      (∀ u, qNeg u = -chartB G x kNeg u) ∧
      (∀ u, (-qPos) u = chartB G x kPos u) := by
  intro kNeg kPos
  obtain ⟨hKNeg,hZNeg,hCNeg⟩ := horizon_corner_normalized_raised_conormal_is_future_null G x W hDet hSym qNeg hNeg hNNeg
  obtain ⟨hKPos,hZPos,hCPos⟩ := horizon_corner_normalized_raised_conormal_is_future_null G x W hDet hSym qPos hPos hNPos
  refine ⟨hKNeg,hKPos,hZNeg,hZPos,hCNeg,hCPos,?_,?_⟩
  · intro u
    have h := chartGradient_pair G qNeg x u hDet
    rw [qNeg.hasFDerivAt.fderiv] at h
    change qNeg u = -chartB G x (-chartGradient G qNeg x) u
    rw [map_neg,neg_apply,neg_neg,hSym _ _,h]
  · intro u
    have h := chartGradient_pair G qPos x u hDet
    rw [qPos.hasFDerivAt.fderiv] at h
    change -qPos u = chartB G x (-chartGradient G qPos x) u
    rw [map_neg,neg_apply,hSym _ _,h]

end
end EMClassification
#print axioms EMClassification.other_end_actual_corner_two_raised_conormals_have_exact_signed_lowering
