import NULL_AREA_GRADIENT_READ
import TOD6_HORIZON_ACTUAL_CORNER_SAME_LIP_NORMALS_NOT_PROPORTIONAL_R2

open Set Filter Function Metric
namespace EMClassification
noncomputable section

/-- Raising the two actual nonproportional conormals with the
same nondegenerate metric preserves their independence. -/
theorem horizon_corner_same_actual_metric_raised_pair_independent
    (G : Cov2) (x time axis : SpaceTimeModel) (hDet : IsUnit (G x).det)
    (P Q : SpaceTimeModel →L[ℝ] ℝ) (hP : P time = 1) (hQ : Q time = 1)
    (hGap : P axis < Q axis) :
    ∀ c : ℝ, chartGradient G Q x ≠ c • chartGradient G P x := by
  intro c h
  apply horizon_corner_same_lip_normal_covectors_not_proportional P Q time axis hP hQ hGap c
  ext y
  have p₀ := chartGradient_pair G P x y hDet
  have q₀ := chartGradient_pair G Q x y hDet
  rw [P.hasFDerivAt.fderiv] at p₀
  rw [Q.hasFDerivAt.fderiv,h,map_smul,smul_eq_mul,p₀] at q₀
  exact q₀.symm

end
end EMClassification
#print axioms EMClassification.horizon_corner_same_actual_metric_raised_pair_independent
