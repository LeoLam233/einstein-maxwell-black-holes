import C30RTod5TheTrueNonlinearOuterFlatSwitchKeepsUniformOldPressureAndEveryFasterPhysicalMixedInverseColumnR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- The original inverse mixed column enjoys the faster harmonic
decay because it is the spatial inverse applied to the same physical
mixed metric row, multiplied by its bounded time-time inverse. -/
theorem c30rTod5_the_actual_inverse_shift_is_the_same_physical_covariant_mixed_column_times_the_true_spatial_inverse_and_time_coefficient
    (G:Matrix Ix4 Ix4 ℝ)(gu:IsUnit G.det)
    (A:Matrix Ix3 Ix3 ℝ)(eq:A=actualFillingAdaptedSpatialMetric G)(au:IsUnit A.det):
    ∀i:Ix3,(G⁻¹) i.succ 0= -(G⁻¹) 0 0*∑j:Ix3,(A⁻¹) i j*G j.succ 0:=by
  let q:Ix3→ℝ:=fun i=>(G⁻¹) i.succ 0
  let p:Ix3→ℝ:=fun i=>G i.succ 0
  let a:ℝ:= -(G⁻¹) 0 0
  have row:A.mulVec q=a • p:=by
    funext i
    have h:=congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i.succ 0) (Matrix.mul_nonsing_inv G gu)
    rw [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,if_neg (Fin.succ_ne_zero i)] at h
    rw [eq]
    change (∑j:Ix3,G i.succ j.succ*(G⁻¹) j.succ 0)=-(G⁻¹) 0 0*G i.succ 0
    rw [neg_mul,mul_comm ((G⁻¹) 0 0) (G i.succ 0)]
    exact eq_neg_of_add_eq_zero_right h
  have back:=congrArg (fun w:Ix3→ℝ=>(A⁻¹).mulVec w) row
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ au,Matrix.one_mulVec,Matrix.mulVec_smul] at back
  exact fun i=>congrFun back i

theorem c30rTod5_the_original_covariant_mixed_harmonic_price_is_inherited_by_the_actual_inverse_shift_without_a_loss_of_radial_order
    (G:Matrix Ix4 Ix4 ℝ)(gu:IsUnit G.det)
    (A:Matrix Ix3 Ix3 ℝ)(eq:A=actualFillingAdaptedSpatialMetric G)(au:IsUnit A.det)
    (C T B f:ℝ)(cp:0≤C)(tp:0≤T)(BP:0≤B)(fp:0≤f)
    (a:∀i j,|(A⁻¹) i j|≤C)(time:|(G⁻¹) 0 0|≤T)
    (shift:∀i:Ix3,|G i.succ 0|≤B*f):
    ∀i:Ix3,|(G⁻¹) i.succ 0|≤(3*T*C*B)*f:=by
  intro i
  rw [c30rTod5_the_actual_inverse_shift_is_the_same_physical_covariant_mixed_column_times_the_true_spatial_inverse_and_time_coefficient G gu A eq au i,abs_mul,abs_neg]
  have h:|∑j:Ix3,(A⁻¹) i j*G j.succ 0|≤3*(C*(B*f)):=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑j:Ix3,C*(B*f):=Finset.sum_le_sum (fun j _=>by
        rw [abs_mul];exact mul_le_mul (a i j) (shift j) (abs_nonneg _) cp)
      _=_:=by simp [Finset.card_univ]
  exact (mul_le_mul time h (abs_nonneg _) tp).trans_eq (by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_inverse_shift_is_the_same_physical_covariant_mixed_column_times_the_true_spatial_inverse_and_time_coefficient
#print axioms EMClassification.Tod4.c30rTod5_the_original_covariant_mixed_harmonic_price_is_inherited_by_the_actual_inverse_shift_without_a_loss_of_radial_order
