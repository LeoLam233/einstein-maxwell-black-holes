import TOD2_NORM_HARMONIC_ACTUAL_SAME_PHYSICAL_REST_PRIMITIVE_READ_R9

/-! Smoothness of the same scalar primitive follows from its
actual smooth tensor derivative. No locally substituted potential
or higher independent regularity hypothesis is needed. -/
namespace EMClassification
open Set Filter Function
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem norm_actual_physical_stationary_row_as_coordinate_covector
    (B:Cov2) (x:SpaceTimeModel) :
    chartB B x (eAxis 0)=∑j:Ix4,B x 0 j • axisRead j := by
  apply ContinuousLinearMap.ext
  intro v
  rw [←sum_smul_eAxis v]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [chartB_axes]
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [axisRead,eAxis]
  · intro j _ N
    simp [axisRead,eAxis,N]
  · simp

theorem norm_actual_same_primitive_smooth_from_actual_tensor_derivative
    (Ω:Set SpaceTimeModel) (o:IsOpen Ω) (f:SpaceTimeModel→ℝ) (B:Cov2)
    (F:∀x∈Ω,HasFDerivAt f (chartB B x (eAxis 0)) x)
    (S:∀j:Ix4,ContDiffOn ℝ ∞ (fun x=>B x 0 j) Ω) :
    ContDiffOn ℝ ∞ f Ω := by
  have R : ContDiffOn ℝ ∞ (fun x=>chartB B x (eAxis 0)) Ω := by
    rw [show (fun x=>chartB B x (eAxis 0))=(fun x=>∑j:Ix4,B x 0 j • axisRead j) from
      funext (norm_actual_physical_stationary_row_as_coordinate_covector B)]
    exact ContDiffOn.sum (fun j _=>(S j).smul contDiffOn_const)
  rw [contDiffOn_infty]
  intro n
  cases n with
  | zero =>
      simpa only [Nat.cast_zero,contDiffOn_zero] using
        (show ContinuousOn f Ω from fun x X=>(F x X).continuousAt.continuousWithinAt)
  | succ n =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen o]
      exact ⟨fun x X=>(F x X).differentiableAt.differentiableWithinAt,by simp,
        (R.of_le (by simp)).congr (fun x X=>(F x X).fderiv)⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_physical_stationary_row_as_coordinate_covector
#print axioms EMClassification.norm_actual_same_primitive_smooth_from_actual_tensor_derivative

