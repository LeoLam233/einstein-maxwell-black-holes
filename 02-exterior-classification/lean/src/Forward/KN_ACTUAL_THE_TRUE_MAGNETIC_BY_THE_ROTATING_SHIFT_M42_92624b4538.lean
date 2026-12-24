import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_PURE_ELECTRIC_SPATIAL_HODGE_DENSITY_IGNORES_ARBITRARY_ROTATING_ADM_SHIFT_WITHOUT_ZERO_SHIFT_OR_RADIAL_TANGENCY_M40

/-! The spatial star density gives more than the scalar Gauss law.
The Hodge time row is i_X star_h(du), using the measured original X.
There is no assumed magnetic twist gradient or preselected angular
functional form in this identity. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 Tod4.LeviTable RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
attribute [local simp] eps_eq01 eps_eq02 eps_eq03 eps_eq12 eps_eq13 eps_eq23 eps1203 eps1230 eps2301 eps2310 eps3102 eps3120

theorem kn_actual_nonrotating_electric_wedge_dual_has_no_temporal_row_on_any_metric_spatial_basis
    (N:ℝ) (h:SpinRealMatrix) (p:Tangent) (np:0<N) (hp:0<h.det) (i:Ix3):
    let g:=actualRecoveryStaticBlock (N^2) h
    let F:=actualRecoveryStaticElectricSlots (-N) p
    physicalPointDual g F 1 0 i.succ=0 := by
  intro g F
  let R:=(g⁻¹*F)*g⁻¹.transpose
  have gi:g⁻¹=actualRecoveryStaticBlock ((N^2)⁻¹) h⁻¹:=actual_recovery_static_block_inverse (N^2) h (pow_ne_zero 2 np.ne') (isUnit_iff_ne_zero.mpr hp.ne')
  have r (j k:Ix3):R j.succ k.succ=0:=by
    change ((g⁻¹*F)*g⁻¹.transpose) j.succ k.succ=0
    rw [gi]
    simp [F,actualRecoveryStaticBlock,actualRecoveryStaticElectricSlots,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ]
  change signedHodgeMatrix _ R 0 i.succ=0
  have r12:R 1 2=0:=r 0 1
  have r13:R 1 3=0:=r 0 2
  have r21:R 2 1=0:=r 1 0
  have r23:R 2 3=0:=r 1 2
  have r31:R 3 1=0:=r 2 0
  have r32:R 3 2=0:=r 2 1
  fin_cases i <;> norm_num [signedHodgeMatrix,Fin.sum_univ_four,r12,r13,r21,r23,r31,r32]

theorem kn_actual_rotating_dual_time_row_is_contraction_by_the_same_measured_spatial_shift_not_an_independent_twist_gradient
    (N:ℝ) (h:SpinRealMatrix) (p X:Tangent) (np:0<N) (hp:0<h.det) (i:Ix3):
    let g:=actualRecoveryStaticBlock (N^2) h
    let F:=actualRecoveryStaticElectricSlots (-N) p
    let J:=knActualUnitDetADMShear X
    let G:=J.transpose*g*J
    physicalPointDual G F 1 0 i.succ=∑k:Ix3,X k*physicalPointDual G F 1 k.succ i.succ := by
  intro g F J G
  let D:=physicalPointDual g F 1
  have ds:J.det=1:=(kn_actual_rotating_physical_ADM_shear_has_unit_determinant_and_fixes_all_spatial_two_form_slots X F).1
  have neg:g.det<0:=by rw [show g.det= -(N^2)*h.det from actual_recovery_the_original_static_metric_determinant_is_minus_lapse_squared_times_its_own_spatial_volume N h];exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos np)) hp
  have neg':G.det<0:=by change (J.transpose*g*J).det<0;simpa only [Matrix.det_mul,Matrix.det_transpose,ds,one_mul,mul_one] using neg
  have T:physicalPointDual G F 1=J.transpose*D*J:=physicalPointDual_covariant g G F F J 1 1 (Or.inl rfl) (Or.inl rfl) neg neg' rfl
    (kn_actual_the_genuine_negative_temporal_electric_wedge_is_unchanged_by_the_entire_nonzero_physical_ADM_shift X p N).symm (by rw [ds];norm_num)
  have ss (j k:Ix3):(J.transpose*D*J) j.succ k.succ=D j.succ k.succ:=
    (kn_actual_rotating_physical_ADM_shear_has_unit_determinant_and_fixes_all_spatial_two_form_slots X D).2 j k
  have right:(J.transpose*D*J) 0 i.succ=(J.transpose*D) 0 i.succ:=by simp [Matrix.mul_apply,J,knActualUnitDetADMShear]
  have zero:D 0 i.succ=0:=kn_actual_nonrotating_electric_wedge_dual_has_no_temporal_row_on_any_metric_spatial_basis N h p np hp i
  rw [T,right]
  simp only [ss]
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  change 1*D 0 i.succ+∑k:Ix3,X k*D k.succ i.succ=_
  rw [zero,mul_zero,zero_add]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_rotating_dual_time_row_is_contraction_by_the_same_measured_spatial_shift_not_an_independent_twist_gradient
