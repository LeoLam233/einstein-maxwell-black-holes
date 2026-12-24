import integration_tod3.SpinActualDistinguishedCylinderLogHeightHasPhysicalGradientControl
import integration_tod3.SpinActualMarkedDiracVariableScalar

/-! The cylindrical weight is controlled in the chosen physical Spin(3)
lift, not just in a separately constructed triangular orthonormal
frame. An arbitrary actual coframe with PᵀP=h reads the identical
inverse quadratic. In the original Cartesian chart the derivative of
log|x| is handled without changing the spacetime units. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford PairedGeometry SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6600000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_any_native_registered_coframe_gives_the_inverse_physical_metric_price_of_a_scalar_jet
    (F : ActualC30RMarkedSpinLift A) (p : M) (c : SpaceModel→ℝ)
    (y : SpaceModel) (hy : y∈(A.chart p).target) :
    let d := normCutSpatialPartial c y
    let w := F.nativeScalarGradient p c y
    dot w w=spinPhysicalQuadratic (A.metric p y)⁻¹ d := by
  intro d w
  let P := F.coframe p y
  let h := A.metric p y
  have gram : P.transpose*P=h := F.coframeMetric p y hy
  have pu : IsUnit P.det := F.coframe_rank_in_own_target p hy
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr (A.metricPositive p y hy).ne'
  have wE : w=(P⁻¹).transpose.mulVec d := by
    funext i
    unfold w ActualC30RMarkedSpinLift.nativeScalarGradient
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actualMarkedFrameRow,Matrix.mulVec,
      dotProduct,Matrix.transpose_apply,d,normCutSpatialPartial,P]
    exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)
  have q : h*(P⁻¹*(P⁻¹).transpose)=1 := by
    calc
      _=P.transpose*(P*P⁻¹)*(P⁻¹).transpose := by
        rw [←gram]
        simp only [Matrix.mul_assoc]
      _=P.transpose*(P⁻¹).transpose := by rw [Matrix.mul_nonsing_inv _ pu,Matrix.mul_one]
      _=(P⁻¹*P).transpose := (Matrix.transpose_mul _ _).symm
      _=1 := by rw [Matrix.nonsing_inv_mul _ pu,Matrix.transpose_one]
  have q' : P⁻¹*(P⁻¹).transpose=h⁻¹ := by
    calc
      _=(h⁻¹*h)*(P⁻¹*(P⁻¹).transpose) := by rw [Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]
      _=h⁻¹ := by rw [Matrix.mul_assoc,q,Matrix.mul_one]
  have join : dot w w=dot3 w w := by
    rw [actual_native_spin_dot_as_sum,dot3,Fin.sum_univ_three]
  rw [join,wE,actual_spin_transpose_pairing_mulVec,Matrix.mulVec_mulVec,q',
    actual_spin_physical_quadratic_reads_dot_mulVec]

theorem actual_spin_the_true_unscaled_log_radius_gradient_is_uniformly_paid_in_the_existing_spin_frame
    (F : ActualC30RMarkedSpinLift A) (p : M) (y : SpaceModel)
    (hy : y∈(A.chart p).target) (y₀ : y≠0) (K : ℝ) (K₀ : 0≤K)
    (inverse : ∀ i j,|((‖y‖^2 • A.metric p y)⁻¹) i j|≤K) :
    let w := F.nativeScalarGradient p (fun z=>Real.log ‖z‖) y
    dot w w≤9*K := by
  intro w
  let r := ‖y‖
  let h := A.metric p y
  let d := normCutSpatialPartial (fun z : SpaceModel=>Real.log ‖z‖) y
  have r₀ : 0<r := norm_pos_iff.mpr y₀
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr (A.metricPositive p y hy).ne'
  have R : (r^2 • h)⁻¹=(r^2)⁻¹ • h⁻¹ := Matrix.inv_smul' (A:=h) (Units.mk0 (r^2) (pow_ne_zero 2 r₀.ne')) hu
  have id : spinPhysicalQuadratic ((r^2 • h)⁻¹) (r • d)=spinPhysicalQuadratic h⁻¹ d := by
    rw [R]
    unfold spinPhysicalQuadratic
    simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    field_simp [r₀.ne']
  have slots (i : Ix3) : |(r • d) i|≤1 := by
    change |r*normCutSpatialPartial (fun z : SpaceModel=>Real.log ‖z‖) y i|≤1
    rw [actual_spin_distinguished_true_log_radius_has_native_cartesian_derivative y y₀]
    change |r*((r^2)⁻¹*y i)|≤1
    rw [show r*((r^2)⁻¹*y i)=y i/r by field_simp [r₀.ne'],abs_div,abs_of_pos r₀]
    exact (div_le_one r₀).mpr (by simpa only [Real.norm_eq_abs,r] using PiLp.norm_apply_le y i)
  have B := actual_spin_outer_bounded_cartesian_physical_quadratic ((r^2 • h)⁻¹) (r • d) K 1
    K₀ zero_le_one inverse slots
  have E := actual_spin_any_native_registered_coframe_gives_the_inverse_physical_metric_price_of_a_scalar_jet F p
    (fun z : SpaceModel=>Real.log ‖z‖) y hy
  change dot w w=spinPhysicalQuadratic h⁻¹ d at E
  rw [E,←id]
  exact (le_abs_self _).trans (B.trans_eq (by ring))

#print axioms actual_spin_any_native_registered_coframe_gives_the_inverse_physical_metric_price_of_a_scalar_jet
#print axioms actual_spin_the_true_unscaled_log_radius_gradient_is_uniformly_paid_in_the_existing_spin_frame
end
end EMClassification.Tod3.SpinEnd
