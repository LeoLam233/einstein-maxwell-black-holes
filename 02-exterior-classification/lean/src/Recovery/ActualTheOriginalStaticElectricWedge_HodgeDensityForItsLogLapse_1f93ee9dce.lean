import integration_tod3.RecoveryActualStaticSameFieldHessianZero
import integration_tod3.RecoveryActualTheSamePhysicalZeroSpinCostOnTheLocalNativeSectionForcesItsOriginalSpacetimePrimitive
import TOD4_LEVI_TABLE_R3

namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 Tod4.LeviTable RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

attribute [local simp] eps_eq01 eps_eq02 eps_eq03 eps_eq12 eps_eq13 eps_eq23 eps1203 eps1230 eps2301 eps2310 eps3102 eps3120

theorem actual_recovery_the_actual_spatial_cyclic_rows_of_the_written_Lorentz_Hodge_are_the_raised_temporal_rows
    (d:ℝ) (W:FourMatrix) (i:Ix3) :
    signedHodgeMatrix d W (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ=
      (d/2)*(W 0 i.succ-W i.succ 0) := by
  fin_cases i <;> norm_num [signedHodgeMatrix,horizontalCyclicFirst,horizontalCyclicSecond,Fin.sum_univ_four,sub_eq_add_neg]

theorem actual_recovery_the_original_static_metric_determinant_is_minus_lapse_squared_times_its_own_spatial_volume
    (N:ℝ) (h:SpinRealMatrix) : (actualRecoveryStaticBlock (N^2) h).det= -(N^2)*h.det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [actualRecoveryStaticBlock,Matrix.submatrix]
  exact Or.inl rfl

theorem actual_recovery_true_static_electric_wedge_raised_time_row_uses_the_same_spatial_inverse
    (N:ℝ) (h:SpinRealMatrix) (p:Ix3→ℝ) (hn:N≠0) (hd:IsUnit h.det) (i:Ix3) :
    let G:=actualRecoveryStaticBlock (N^2) h
    let F:=actualRecoveryStaticElectricSlots (-N) p
    let R:=(G⁻¹*F)*(G⁻¹).transpose
    R 0 i.succ=(∑j:Ix3,h⁻¹ i j*p j)/N ∧ R i.succ 0= -((∑j:Ix3,h⁻¹ i j*p j)/N) := by
  intro G F R
  have gi:G⁻¹=actualRecoveryStaticBlock ((N^2)⁻¹) h⁻¹:=actual_recovery_static_block_inverse (N^2) h (pow_ne_zero _ hn) hd
  unfold R
  rw [gi]
  constructor <;> simp [F,actualRecoveryStaticElectricSlots,actualRecoveryStaticBlock,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ] <;> field_simp [hn]

theorem actual_recovery_native_static_Maxwell_Hodge_on_the_real_slice_is_exactly_its_oriented_log_lapse_flux_density
    (N:ℝ) (h:SpinRealMatrix) (p:Ix3→ℝ) (hp:0<N) (hd:0<h.det) (sg:ℝ) (i:Ix3):
    physicalPointDual (actualRecoveryStaticBlock (N^2) h) (actualRecoveryStaticElectricSlots (-N) p) sg
      (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ=sg*Real.sqrt h.det*(∑j:Ix3,h⁻¹ i j*p j) := by
  let G:=actualRecoveryStaticBlock (N^2) h
  let F:=actualRecoveryStaticElectricSlots (-N) p
  let R:=(G⁻¹*F)*(G⁻¹).transpose
  have vol:Real.sqrt (-G.det)=N*Real.sqrt h.det:=by
    rw [show G.det= -(N^2)*h.det from actual_recovery_the_original_static_metric_determinant_is_minus_lapse_squared_times_its_own_spatial_volume N h,
      neg_mul,neg_neg,Real.sqrt_mul (sq_nonneg N),Real.sqrt_sq hp.le]
  obtain ⟨r,s⟩:=actual_recovery_true_static_electric_wedge_raised_time_row_uses_the_same_spatial_inverse N h p hp.ne' (isUnit_iff_ne_zero.mpr hd.ne') i
  change signedHodgeMatrix (sg*Real.sqrt (-G.det)) R (horizontalCyclicFirst i).succ (horizontalCyclicSecond i).succ=_
  rw [actual_recovery_the_actual_spatial_cyclic_rows_of_the_written_Lorentz_Hodge_are_the_raised_temporal_rows,vol]
  change (sg*(N*Real.sqrt h.det)/2)*(((G⁻¹*F)*G⁻¹.transpose) 0 i.succ-((G⁻¹*F)*G⁻¹.transpose) i.succ 0)=_
  rw [r,s]
  field_simp [hp.ne'];ring

#print axioms actual_recovery_the_actual_spatial_cyclic_rows_of_the_written_Lorentz_Hodge_are_the_raised_temporal_rows
#print axioms actual_recovery_native_static_Maxwell_Hodge_on_the_real_slice_is_exactly_its_oriented_log_lapse_flux_density
end
end EMClassification.Tod3.Recovery