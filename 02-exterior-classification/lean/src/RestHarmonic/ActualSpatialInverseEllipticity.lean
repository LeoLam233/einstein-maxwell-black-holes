import integration_tod3.RestActualAnnularQuadraticHolder
import integration_tod3.RestActualAnnularHessianAbsorb
import integration_tod3.RestActualHarmonicMetricDoubledRate
import integration_tod3.RestActualMaxwellSchurRecovery

/-! In the actual stationary slice the principal matrix is the
spatial block of the same inverse Lorentz metric. In dimension
three an entrywise defect at most 1/18 keeps half of the
Euclidean coercivity. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_spatial_coercivity_from_entry_price
    (A : Matrix Ix3 Ix3 ℝ) (v : SpaceModel)
    (H : ∀ a b,|A a b-(if a=b then 1 else 0)|≤1/18) :
    (1/2:ℝ)*‖v‖^2≤spinPhysicalQuadratic A (fun i=>v i) := by
  let q (a b : Ix3) := (A a b-(if a=b then 1 else 0))*v a*v b
  have Q (a b : Ix3) : |q a b|≤(1/18:ℝ)*‖v‖*‖v‖ :=
    rest_abs_mul_three _ _ _ _ _ _ (H a b) (PiLp.norm_apply_le v a) (PiLp.norm_apply_le v b)
  have B := rest_abs_finite_double_sum_le q _ Q
  have B' : |∑ a,∑ b,q a b|≤(1/2:ℝ)*‖v‖^2 := by
    refine B.trans_eq ?_
    norm_num
    ring
  have E : spinPhysicalQuadratic A (fun i=>v i)=‖v‖^2+∑ a,∑ b,q a b := by
    unfold spinPhysicalQuadratic q
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [sub_mul,Finset.sum_sub_distrib]
    have e (a : Ix3) : (∑ b : Ix3,(if a=b then 1 else 0)*v a*v b)=v a^2 := by
      have J (b : Ix3) : (if a=b then 1 else 0)*v a*v b=(if a=b then v a^2 else 0) := by
        by_cases h : a=b
        · subst b
          simp [pow_two]
        · simp [h]
      simp_rw [J]
      simp
    simp_rw [e]
    ring
  have N := (abs_le.mp B').1
  linarith only [E,N]

theorem rest_actual_eta_equals_original_flat : ηLorentzFour=originalRestFlatMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ηLorentzFour,Recovery.mpChartDiagonal,originalRestFlatMetric,Matrix.diagonal_apply]

theorem rest_actual_flat_inverse_is_flat :
    (originalRestFlatMetric)⁻¹=originalRestFlatMetric := by
  have D : IsUnit originalRestFlatMetric.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [←rest_actual_eta_equals_original_flat,ηLorentzFour_det]
    norm_num
  have E := Matrix.nonsing_inv_mul originalRestFlatMetric D
  calc
    (originalRestFlatMetric)⁻¹=(originalRestFlatMetric)⁻¹*1 := (mul_one _).symm
    _=(originalRestFlatMetric)⁻¹*(originalRestFlatMetric*originalRestFlatMetric) := by
      rw [rest_original_flat_involution]
    _=originalRestFlatMetric := by rw [←mul_assoc,E,one_mul]

theorem rest_actual_spatial_inverse_symmetric
    (G : Matrix Ix4 Ix4 ℝ) (hG : G.transpose=G) (a b : Ix3) :
    restSpatialBlock (G⁻¹) a b=restSpatialBlock (G⁻¹) b a := by
  have E : (G⁻¹).transpose=G⁻¹ := by rw [Matrix.transpose_nonsing_inv,hG]
  exact congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M b.succ a.succ) E

#print axioms rest_actual_spatial_coercivity_from_entry_price
#print axioms rest_actual_eta_equals_original_flat
#print axioms rest_actual_spatial_inverse_symmetric
end
end EMClassification.Tod3.RestHarmonic