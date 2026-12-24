import TOD2_NORM_HARMONIC_ACTUAL_WEIGHTED_C1_SOURCE_PRICE_R2
import TOD2_NORM_ANALYSIS_ACTUAL_PARAMETER_INTEGRAL_AXES

/-! No extra kernel estimate is needed for the first derivative's
two-point α price: the true weighted Hessian norm controls it on
the same receiving ball. -/
namespace EMClassification
open Set Filter Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_gradient_Holder_from_true_Hessian
    (u:SpaceModel→ℝ) (δ α A B:ℝ) (D0:0≤δ) (a0:0≤α) (a1:α≤1)
    (A0:0≤A) (B0:0≤B) (U:ContDiff ℝ 2 u)
    (D:∀x i,|graphDir (endUnitAxis i) u x|≤A*normHarmonicRadius x^(-δ))
    (H:∀x i j,|graphDir (endUnitAxis j) (graphDir (endUnitAxis i) u) x|≤
      B*normHarmonicRadius x^(-δ-1)) (i:Ix3) :
    NormHarmonicSourcePrice δ α
      ((1+(2:ℝ)^(δ+1)+2*(2:ℝ)^α)*(A+(∑j:Ix3,‖normActualEuclideanAxisProjection j‖)*B))
      (graphDir (endUnitAxis i) u) := by
  let P := ∑j:Ix3,‖normActualEuclideanAxisProjection j‖
  have P0 : 0≤P := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  let f := graphDir (endUnitAxis i) u
  have F : Differentiable ℝ f :=
    ((U.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have D' (x:SpaceModel) : |f x|≤(A+P*B)*normHarmonicRadius x^(-δ) :=
    (D x i).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg P0 B0)) (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _))
  have M (x:SpaceModel) : ‖fderiv ℝ f x‖≤(A+P*B)*normHarmonicRadius x^(-δ-1) := by
    rw [←norm_actual_axis_covector_reads_same_CLM (fderiv ℝ f x)]
    have Q := norm_actual_axis_covector_op_bound (fun j=>fderiv ℝ f x (endUnitAxis j)) _
      (fun j=>H x i j)
    exact Q.trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left A0)
        (Real.rpow_nonneg (norm_harmonic_radius_positive x).le _))
  exact norm_actual_harmonic_same_radius_first_derivative_price f δ α (A+P*B)
    D0 a0 a1 (add_nonneg A0 (mul_nonneg P0 B0)) F D' M

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_gradient_Holder_from_true_Hessian
