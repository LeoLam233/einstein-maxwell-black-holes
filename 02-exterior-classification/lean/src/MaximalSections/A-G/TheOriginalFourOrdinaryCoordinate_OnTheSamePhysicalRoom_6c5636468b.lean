import C30RTod5TheSameActualSpacetimeComponentTwoJetsControlBothWholeMatrixDerivativeOperatorsForItsRealNonstationaryHeightSourceR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel

theorem c30rTod5_each_literal_four_axis_value_is_paid_by_the_same_euclidean_physical_tangent
    (u:E)(i:Ix4):‖u i‖≤‖u‖:=by
  have h:‖u i‖^2≤∑j:Ix4,‖u j‖^2:=
    Finset.single_le_sum (fun j _=>sq_nonneg ‖u j‖) (Finset.mem_univ i)
  rw [PiLp.norm_eq_of_L2]
  exact (Real.sqrt_sq (norm_nonneg (u i))).symm.le.trans (Real.sqrt_le_sqrt h)

private theorem tod5_the_four_true_coordinate_columns_pay_a_linear_operator_bound_in_the_real_physical_euclidean_space
    {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    (L:E→L[ℝ]F)(C:ℝ)(C0:0≤C)(read:∀i:Ix4,‖L (eAxis i)‖≤C):‖L‖≤4*C:=by
  refine L.opNorm_le_bound (mul_nonneg (by norm_num) C0) (fun v=>?_ )
  have q:L v=∑i:Ix4,v i • L (eAxis i):=by
    conv_lhs => rw [←sum_smul_eAxis v]
    simp only [map_sum,map_smul]
  rw [q]
  calc
    _≤∑i:Ix4,‖v i • L (eAxis i)‖:=norm_sum_le _ _
    _≤∑_:Ix4,‖v‖*C:=Finset.sum_le_sum (fun i _=>by
      rw [norm_smul]
      exact mul_le_mul (c30rTod5_each_literal_four_axis_value_is_paid_by_the_same_euclidean_physical_tangent v i)
        (read i) (norm_nonneg _) (norm_nonneg _))
    _=_:=by norm_num [Ix4,Finset.sum_const,nsmul_eq_mul] <;> ring

/-- Turn the original written first and second coordinate words
into the full Fréchet two-jet used by the actual nonlinear flux
estimates. The same derivative's norm is bounded; the physical
component function and its four basis directions are not changed. -/
theorem c30rTod5_actual_ordinary_scalar_coordinate_words_up_to_two_control_every_frechet_operator_at_the_same_event
    (f:E→ℝ)(z:E)(C:ℝ)(C0:0≤C)(fs:ContDiffAt ℝ ∞ f z)
    (zero:|f z|≤C)(one:∀i:Ix4,|fderiv ℝ f z (eAxis i)|≤C)
    (two:∀i j:Ix4,|fderiv ℝ (fun x=>fderiv ℝ f x (eAxis i)) z (eAxis j)|≤C):
    ∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n f z‖≤16*C:=by
  have v₀:‖f z‖≤C:=by simpa only [Real.norm_eq_abs] using zero
  have v₁:‖fderiv ℝ f z‖≤4*C:=
    tod5_the_four_true_coordinate_columns_pay_a_linear_operator_bound_in_the_real_physical_euclidean_space
      _ C C0 (fun i=>by simpa only [Real.norm_eq_abs] using one i)
  let D:=fderiv ℝ (fderiv ℝ f) z
  have fd:ContDiffAt ℝ 1 (fderiv ℝ f) z:=fs.fderiv_right (m:=1) (by simp)
  have a(i j:Ix4):‖D (eAxis j) (eAxis i)‖≤C:=by
    let A:=ContinuousLinearMap.apply ℝ ℝ (eAxis i)
    have hd:HasFDerivAt (fun x=>fderiv ℝ f x (eAxis i)) (A.comp D) z:=
      A.hasFDerivAt.comp z (fd.differentiableAt one_ne_zero).hasFDerivAt
    have h:=two i j
    rw [hd.fderiv] at h
    rw [Real.norm_eq_abs]
    exact h
  have V:‖D‖≤4*(4*C):=
    tod5_the_four_true_coordinate_columns_pay_a_linear_operator_bound_in_the_real_physical_euclidean_space
      D (4*C) (by positivity) (fun j=>
        tod5_the_four_true_coordinate_columns_pay_a_linear_operator_bound_in_the_real_physical_euclidean_space
          (D (eAxis j)) C C0 (fun i=>a i j))
  intro n h
  interval_cases n
  · rw [norm_iteratedFDeriv_zero]
    exact v₀.trans (by linarith only [C0])
  · rw [norm_iteratedFDeriv_one]
    exact v₁.trans (by linarith only [C0])
  · change ‖iteratedFDeriv ℝ (1+1) f z‖≤_
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
    exact V.trans_eq (by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_literal_four_axis_value_is_paid_by_the_same_euclidean_physical_tangent
#print axioms EMClassification.Tod4.c30rTod5_actual_ordinary_scalar_coordinate_words_up_to_two_control_every_frechet_operator_at_the_same_event
