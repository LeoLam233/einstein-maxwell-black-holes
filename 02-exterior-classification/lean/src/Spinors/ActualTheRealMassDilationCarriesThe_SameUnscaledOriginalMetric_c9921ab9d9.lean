import integration_tod3.SpinActualOneOriginalCartesianADMWindowPaysBothTheUnscaledTrueMaxwellFluxAndTheAngularRadialDiracPriceFromItsRealFields
import integration_tod3.RestActualMassUnitErnstFirstSlots
import integration_tod3.SpinActualPhysicalCutoffGradient

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2050000

theorem actual_spin_the_true_old_cartesian_native_gradient_after_mass_dilation_is_the_correct_multiple_in_the_same_physical_triad
    (h:SpatialCov2) (Λ:SpaceModel→ℝ) (m:ℝ) (x:SpaceModel)
    (d:DifferentiableAt ℝ Λ (m • x)):
    actualNativeFrameD (fun z=>h (m • z)) (fun z=>Λ (m • z)) x=m • actualNativeFrameD h Λ (m • x):=by
  have ax (j:Ix3):normCutSpatialPartial (fun z=>Λ (m • z)) x j=m*normCutSpatialPartial Λ (m • x) j:=
    rest_actual_graphDir_constant_spatial_dilation Λ m x (endUnitAxis j) d
  change (actualSpinFrame (h (m • x))).transpose.mulVec (fun j=>normCutSpatialPartial (fun z=>Λ (m • z)) x j)=m • (actualSpinFrame (h (m • x))).transpose.mulVec (fun j=>normCutSpatialPartial Λ (m • x) j)
  rw [show (fun j=>normCutSpatialPartial (fun z=>Λ (m • z)) x j)=m • (fun j=>normCutSpatialPartial Λ (m • x) j) from funext ax,Matrix.mulVec_smul]

theorem actual_spin_the_radial_contraction_consumes_one_mass_from_the_true_Maxwell_field_and_restores_the_old_physical_radius_exactly
    (h:SpatialCov2) (E:SpaceModel→Tangent) (m:ℝ) (x w:SpaceModel):
    actualNativeElectricCoefficient (fun z=>h (m • z)) (fun z=>m • E (m • z)) x w=
      actualNativeElectricCoefficient h E (m • x) (m • w):=by
  unfold actualNativeElectricCoefficient
  rw [Matrix.mulVec_smul]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>by simp only [Pi.smul_apply,PiLp.smul_apply,smul_eq_mul];ring)

theorem actual_spin_the_whole_unscaled_two_field_error_and_the_summable_angular_price_survive_return_from_the_positive_true_original_ADM_mass_unit
    {Y:Type*} {f:Filter Y} (m:ℝ) (mp:0<m) (h:SpatialCov2) (Λ:SpaceModel→ℝ) (E:SpaceModel→Tangent) (x:Y→SpaceModel)
    (far:Tendsto (fun i=>‖m • x i‖) f atTop)
    (smooth:∀ᶠi in f,DifferentiableAt ℝ Λ (m • x i)) (K:ℝ) (kp:0≤K):
    let h₁:=fun z=>h (m • z)
    let L₁:=fun z=>Λ (m • z)
    let E₁:=fun z=>m • E (m • z)
    Tendsto (fun i=>L₁ (x i) • E₁ (x i)-actualNativeFrameD h₁ L₁ (x i)) f (𝓝 0) →
    (∀ᶠi in f,|actualNativeElectricCoefficient h₁ E₁ (x i) (x i)/2-1|≤K*((1+Real.log ‖x i‖)/‖x i‖))→
    Tendsto (fun i=>Λ (m • x i) • E (m • x i)-actualNativeFrameD h Λ (m • x i)) f (𝓝 0) ∧
    ∀ᶠi in f,|actualNativeElectricCoefficient h E (m • x i) (m • x i)/2-1|≤
      (K*m*(1+|Real.log m|))*((1+Real.log ‖m • x i‖)/‖m • x i‖):=by
  intro h₁ L₁ E₁ V J
  constructor
  · have rr:=V.const_smul m⁻¹
    rw [smul_zero] at rr
    apply rr.congr'
    filter_upwards [smooth] with i d
    dsimp only [h₁,L₁,E₁]
    rw [actual_spin_the_true_old_cartesian_native_gradient_after_mass_dilation_is_the_correct_multiple_in_the_same_physical_triad h Λ m (x i) d]
    rw [smul_comm (Λ (m • x i)) m,←smul_sub,smul_smul,inv_mul_cancel₀ mp.ne',one_smul]
  · filter_upwards [J,far.eventually_ge_atTop 1] with i hi rr
    have r0:0<‖m • x i‖:=zero_lt_one.trans_le rr
    have eq:‖m • x i‖=m*‖x i‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos mp]
    have x0:0<‖x i‖:=by rw [eq] at r0;exact pos_of_mul_pos_right r0 mp.le
    have lx:Real.log ‖x i‖=Real.log ‖m • x i‖-Real.log m:=by rw [eq,Real.log_mul mp.ne' x0.ne'];ring
    have log0:0≤Real.log ‖m • x i‖:=Real.log_nonneg rr
    have lg:1+Real.log ‖x i‖≤(1+|Real.log m|) * (1+Real.log ‖m • x i‖):=by
      rw [lx]
      nlinarith only [neg_le_abs (Real.log m),mul_nonneg (abs_nonneg (Real.log m)) log0]
    rw [actual_spin_the_radial_contraction_consumes_one_mass_from_the_true_Maxwell_field_and_restores_the_old_physical_radius_exactly] at hi
    refine hi.trans ?_
    calc _=K*m*(1+Real.log ‖x i‖)/‖m • x i‖:=by rw [eq];field_simp [mp.ne',x0.ne'] <;> ring
         _≤K*m*((1+|Real.log m|) * (1+Real.log ‖m • x i‖))/‖m • x i‖:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lg (mul_nonneg kp mp.le)) r0.le
         _=_:=by ring
#print axioms actual_spin_the_true_old_cartesian_native_gradient_after_mass_dilation_is_the_correct_multiple_in_the_same_physical_triad
#print axioms actual_spin_the_radial_contraction_consumes_one_mass_from_the_true_Maxwell_field_and_restores_the_old_physical_radius_exactly
#print axioms actual_spin_the_whole_unscaled_two_field_error_and_the_summable_angular_price_survive_return_from_the_positive_true_original_ADM_mass_unit
end
end EMClassification.Tod3.SpinEnd
