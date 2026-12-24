import TOD2_NORM_ANALYSIS_ACTUAL_EUCLIDEAN_FINITE_AXIS_DERIVATIVE_R4

/-! Finite actual spatial axes control the true operator norm, including
derivatives which take values in another derivative space. -/
namespace EMClassification
open Set Filter Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_space_euclidean_axis_expansion (v:SpaceModel) :
    (∑i:Ix3,v i • endUnitAxis i)=v := by
  apply PiLp.ext
  intro j
  have A (i:Ix3) : endUnitAxis i j=(if i=j then 1 else 0) := rfl
  simp [A,mul_ite]

theorem norm_actual_spatial_linear_norm_from_axes
    {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A:SpaceModel→L[ℝ]Y) (C:ℝ) (C0:0≤C)
    (B:∀i:Ix3,‖A (endUnitAxis i)‖≤C) :
    ‖A‖≤C*(∑i:Ix3,‖normActualEuclideanAxisProjection i‖) := by
  let S:=∑i:Ix3,‖normActualEuclideanAxisProjection i‖
  have S0 : 0≤S := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  apply A.opNorm_le_bound (mul_nonneg C0 S0)
  intro x
  have E := norm_actual_space_euclidean_axis_expansion x
  calc
    ‖A x‖=‖∑i:Ix3,x i • A (endUnitAxis i)‖ := by
      calc
        _=‖A (∑i:Ix3,x i • endUnitAxis i)‖ := congrArg (fun y=>‖A y‖) E.symm
        _=_ := by rw [map_sum]; simp only [map_smul]
    _≤∑i:Ix3,‖x i • A (endUnitAxis i)‖ := norm_sum_le _ _
    _≤∑i:Ix3,‖normActualEuclideanAxisProjection i‖*‖x‖*C := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul ((normActualEuclideanAxisProjection i).le_opNorm x)
        (B i) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _=C*S*‖x‖ := by
      simp only [←Finset.sum_mul]
      unfold S
      ring

theorem norm_actual_hessian_reads_same_second_axis
    (u:SpaceModel→ℝ) (x:SpaceModel) (H:DifferentiableAt ℝ (fderiv ℝ u) x) (i j:Ix3) :
    (fderiv ℝ (fderiv ℝ u) x (endUnitAxis i)) (endUnitAxis j)=
      graphDir (endUnitAxis i) (graphDir (endUnitAxis j) u) x := by
  have E := H.hasFDerivAt.clm_apply (hasFDerivAt_const (c:=endUnitAxis j) x)
  change _=fderiv ℝ (fun z=>fderiv ℝ u z (endUnitAxis j)) x (endUnitAxis i)
  rw [E.fderiv]
  simp

theorem norm_actual_spatial_hessian_norm_from_true_second_axes
    (u:SpaceModel→ℝ) (x:SpaceModel) (H:DifferentiableAt ℝ (fderiv ℝ u) x)
    (C:ℝ) (C0:0≤C) (B:∀i j:Ix3,|graphDir (endUnitAxis i) (graphDir (endUnitAxis j) u) x|≤C) :
    ‖fderiv ℝ (fderiv ℝ u) x‖≤C*(∑i:Ix3,‖normActualEuclideanAxisProjection i‖)^2 := by
  let S:=∑i:Ix3,‖normActualEuclideanAxisProjection i‖
  have S0 : 0≤S := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  calc
    _≤(C*S)*S := by
      apply norm_actual_spatial_linear_norm_from_axes _ _ (mul_nonneg C0 S0)
      intro i
      apply norm_actual_spatial_linear_norm_from_axes _ _ C0
      intro j
      rw [norm_actual_hessian_reads_same_second_axis u x H i j,Real.norm_eq_abs]
      exact B i j
    _=_ := by change C*S*S=C*S^2; ring

end
end EMClassification
#print axioms EMClassification.norm_actual_spatial_linear_norm_from_axes
#print axioms EMClassification.norm_actual_hessian_reads_same_second_axis
#print axioms EMClassification.norm_actual_spatial_hessian_norm_from_true_second_axes

