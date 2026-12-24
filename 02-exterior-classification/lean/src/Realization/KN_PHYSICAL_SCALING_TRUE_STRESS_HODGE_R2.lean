import TOD2_REALIZATION_KN_PHYSICAL_SCALING_ACTUAL_CONNECTION_R2

/-! In four dimensions the genuine dyonic Maxwell tensor scales by
M, the metric by M². The stress is unchanged and the physical
Hodge-dual two-form scales by M, with its real volume density. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_physical_scale_true_raiseTwo
    (g F:Cov2) (y:SpaceTimeModel) (M:ℝ) (M0:M≠0) (G:IsUnit (g y).det)
    (i j:Ix4) :
    raiseTwo (knScaleWrittenTensor (M^2) g) (knScaleWrittenTensor M F) y i j=
      (M^3)⁻¹*raiseTwo g F y i j := by
  have J : (M^2 • g y)⁻¹=(M^2)⁻¹ • (g y)⁻¹ :=
    kn_scaling_actual_inverse (g y) G (M^2) (pow_ne_zero _ M0)
  unfold raiseTwo
  simp only [knScaleWrittenTensor,J,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  field_simp [M0]

theorem kn_physical_scale_actual_stress_is_unchanged
    (g F:Cov2) (y:SpaceTimeModel) (M:ℝ) (M0:M≠0) (G:IsUnit (g y).det)
    (i j:Ix4) :
    emStress (knScaleWrittenTensor (M^2) g) (knScaleWrittenTensor M F) y i j=
      emStress g F y i j := by
  have J : (M^2 • g y)⁻¹=(M^2)⁻¹ • (g y)⁻¹ :=
    kn_scaling_actual_inverse (g y) G (M^2) (pow_ne_zero _ M0)
  unfold emStress
  simp_rw [kn_physical_scale_true_raiseTwo g F y M M0 G]
  simp only [knScaleWrittenTensor,J,Matrix.smul_apply,smul_eq_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    field_simp [M0]
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    field_simp [M0]

theorem kn_physical_scale_actual_hodge_same_volume
    (g F:Cov2) (y:SpaceTimeModel) (M:ℝ) (M0:0<M)
    (G:(g y).det<0) (i j:Ix4) :
    hodgeTwo (knScaleWrittenTensor (M^2) g) (knScaleWrittenTensor M F) y i j=
      M*hodgeTwo g F y i j := by
  have t : Real.sqrt (-(knScaleWrittenTensor (M^2) g y).det)=
      M^4*Real.sqrt (-(g y).det) := by
    unfold knScaleWrittenTensor
    rw [Matrix.det_smul]
    change Real.sqrt (-((M^2)^4*(g y).det))=_
    rw [show -((M^2)^4*(g y).det)=(M^4)^2*(-(g y).det) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos (pow_pos M0 _)]
  have hG : IsUnit (g y).det := isUnit_iff_ne_zero.mpr G.ne
  unfold hodgeTwo
  rw [t]
  simp only [kn_physical_scale_true_raiseTwo g F y M M0.ne' hG,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  field_simp [M0.ne']

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_physical_scale_true_raiseTwo
#print axioms EMClassification.KNConverse.kn_physical_scale_actual_stress_is_unchanged
#print axioms EMClassification.KNConverse.kn_physical_scale_actual_hodge_same_volume
