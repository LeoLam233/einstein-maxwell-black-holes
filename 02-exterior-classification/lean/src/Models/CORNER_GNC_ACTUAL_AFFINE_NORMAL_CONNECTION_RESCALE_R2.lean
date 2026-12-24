import TOD6_HORIZON_GENERATOR_ACTUAL_PULLED_ETA_R2
import TOD2_CORNER_GNC_ACTUAL_ORIGINAL_GAUSSIAN_JETS_BASE_R2

/-! The affine and nonaffine generator read the same actual
normal connection. Changing scales adds precisely d log c,
prior to any use of the horizon rigidity or period. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_covariant_vector_slot_rescales_same_field
    (G:Cov2) (V:SpaceTimeModel→SpaceTimeModel) (c:SpaceTimeModel→ℝ)
    (z u:SpaceTimeModel) (D:DifferentiableAt ℝ V z) (C:DifferentiableAt ℝ c z) :
    chartCovariantVectorSlot G (fun w=>c w • V w) z u=
      c z • chartCovariantVectorSlot G V z u+(fderiv ℝ c z u) • V z := by
  have F := (C.hasFDerivAt.smul D.hasFDerivAt).fderiv
  change fderiv ℝ (fun w=>c w • V w) z=_ at F
  simp only [chartCovariantVectorSlot_apply]
  rw [F]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,map_smul,smul_add]
  abel

theorem gnc_actual_rescaling_normal_connection_reads_log_derivative
    (G:Cov2) (V:SpaceTimeModel→SpaceTimeModel) (c:SpaceTimeModel→ℝ)
    (z t u:SpaceTimeModel) (D:DifferentiableAt ℝ V z) (C:DifferentiableAt ℝ c z)
    (c0:c z≠0) (N:chartB G z (V z) t≠0) :
    horizonGeneratorConnectionForm G (fun w=>c w • V w) z t u=
      horizonGeneratorConnectionForm G V z t u+fderiv ℝ c z u/c z := by
  unfold horizonGeneratorConnectionForm
  rw [gnc_actual_covariant_vector_slot_rescales_same_field G V c z u D C]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  field_simp [c0,N]

theorem gnc_actual_same_exponential_affine_scale_log_is_fixed_time_covector
    (κ:ℝ) (z u:SpaceTimeModel) :
    let c:=fun w=>Real.exp (-κ*axisRead 0 w)
    fderiv ℝ c z u/c z= -κ*axisRead 0 u := by
  intro c
  have D := ((axisRead 0).hasFDerivAt (x:=z)).const_mul (-κ) |>.exp
  have E : HasFDerivAt c (Real.exp (-κ*axisRead 0 z) • ((-κ) • axisRead 0)) z := D
  rw [E.fderiv]
  simp only [smul_apply,smul_eq_mul]
  change Real.exp (-κ*axisRead 0 z)*(-κ*axisRead 0 u)/Real.exp (-κ*axisRead 0 z)=_
  field_simp [Real.exp_ne_zero]

theorem gnc_actual_fixed_exponential_affine_normal_connection
    (G:Cov2) (V:SpaceTimeModel→SpaceTimeModel) (κ:ℝ)
    (z t u:SpaceTimeModel) (D:DifferentiableAt ℝ V z) (N:chartB G z (V z) t≠0) :
    let c:=fun w=>Real.exp (-κ*axisRead 0 w)
    horizonGeneratorConnectionForm G (fun w=>c w • V w) z t u=
      horizonGeneratorConnectionForm G V z t u-κ*axisRead 0 u := by
  intro c
  have C : DifferentiableAt ℝ c z := ((axisRead 0).differentiableAt.const_mul (-κ)).exp
  have c0 : c z≠0 := Real.exp_ne_zero _
  rw [gnc_actual_rescaling_normal_connection_reads_log_derivative G V c z t u D C c0 N,
    gnc_actual_same_exponential_affine_scale_log_is_fixed_time_covector]
  ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_rescaling_normal_connection_reads_log_derivative
#print axioms EMClassification.WedgeEdge.gnc_actual_fixed_exponential_affine_normal_connection

