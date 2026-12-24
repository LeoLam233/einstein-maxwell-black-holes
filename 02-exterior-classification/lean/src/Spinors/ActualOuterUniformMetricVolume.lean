import integration_tod3.SpinActualUniformPhysicalExteriorDiracDensity
import integration_tod3.SpinActualOuterScaledMetricFrameBounds

/-! Zero-order data from the same original h are sufficient for
one uniform physical registered exterior: the inverse and volume
density are consequences, not separate limits. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 RestHarmonic SpinClifford SwitchedFlux
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6450000

theorem actual_outer_scaled_matrix_identity_controls_all_real_slots
    (g : ℝ→SpinRealMatrix) (G : Tendsto g atTop (𝓝 1)) :
    ∀ᶠ r in atTop,∀ i j,|g r i j|≤2 := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  have H := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp G) i)) j
  have A := continuous_abs.continuousAt.tendsto.comp H
  have Q : |(1:SpinRealMatrix) i j|<2 := by
    rw [Matrix.one_apply]
    split <;> norm_num
  exact A.eventually_le_const Q

theorem actual_outer_same_scaled_metric_produces_late_uniform_control
    (h : SpatialCov2) (Λ : SpaceModel→ℝ)
    (sc : ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→
      Tendsto (fun r=>r^2 • h (x r)) atTop (𝓝 1))
    (lc : ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→
      Tendsto (fun r=>Λ (x r)/r) atTop (𝓝 1))
    (e : SpaceModel) (e₁ : ‖e‖=1) :
    ∃ R : ℝ,∀ y : SpaceModel,R≤‖y‖→
      ‖y‖/2≤Λ y ∧ (1:ℝ)/2≤‖y‖^3*actualHorizontalChartDensity h y ∧
      (∀ i j,|(‖y‖^2 • h y) i j|≤2) ∧
      (∀ i j,|((‖y‖^2 • h y)⁻¹) i j|≤2) := by
  apply actual_outer_uniform_exterior_from_all_true_moving_spheres _ ?_ e e₁
  intro x rad
  have G := sc x rad
  have L := (lc x rad).eventually_const_le (by norm_num : (1:ℝ)/2<1)
  have H := actual_outer_scaled_matrix_identity_controls_all_real_slots _ G
  have I := actual_outer_scaled_matrix_identity_controls_all_real_slots _
    (actual_spin_outer_scaled_inverse_tends_identity _ G)
  let d := fun r=>Real.sqrt ((r^2 • h (x r)).det)
  have D : Tendsto d atTop (𝓝 1) := by
    have C : Continuous (fun h : SpinRealMatrix=>h.det) := continuous_id.matrix_det
    have J := Real.continuous_sqrt.continuousAt.tendsto.comp (C.continuousAt.tendsto.comp G)
    change Tendsto d atTop (𝓝 (Real.sqrt ((1:SpinRealMatrix).det))) at J
    simpa only [Matrix.det_one,Real.sqrt_one] using J
  have DE := D.eventually_const_le (by norm_num : (1:ℝ)/2<1)
  filter_upwards [rad,eventually_gt_atTop (0:ℝ),L,H,I,DE] with r rr r₀ L' H' I' D'
  rw [rr]
  refine ⟨?_,?_,H',I'⟩
  · have K := (le_div_iff₀ r₀).mp L'
    linarith only [K]
  · have Z : (r^2 • h (x r)).det=(r^3)^2*(h (x r)).det := by
      rw [Matrix.det_smul,Fintype.card_fin]
      ring
    unfold d at D'
    rw [Z,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤r^3)] at D'
    exact D'

theorem actual_outer_choose_one_log_radius_for_both_fixed_prices (R K : ℝ) (K₀ : 0≤K) :
    ∃ s : ℝ,0≤s ∧ R<Real.exp s ∧ 2*K*Real.exp (-s/2)≤1/2 := by
  let s := max (Real.log (1+max 0 R)) (2*Real.log (1+4*K))
  have r0 : 0<1+max 0 R := by have t := le_max_left 0 R; linarith
  have R' : R<1+max 0 R := by have t := le_max_right (0:ℝ) R; linarith
  have k0 : 0<1+4*K := by positivity
  refine ⟨s,(Real.log_nonneg (by have t := le_max_left 0 R; linarith)).trans (le_max_left _ _),?_,?_⟩
  · exact R'.trans_le (by
      rw [←Real.exp_log r0]
      exact Real.exp_le_exp.mpr (le_max_left _ _))
  · have L : -s/2≤ -Real.log (1+4*K) := by
      have h := le_max_right (Real.log (1+max 0 R)) (2*Real.log (1+4*K))
      linarith only [h]
    have T := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr L) (show 0≤2*K by positivity)
    rw [Real.exp_neg,Real.exp_log k0,←div_eq_mul_inv] at T
    refine T.trans ((div_le_iff₀ k0).mpr ?_)
    linarith only

#print axioms actual_outer_scaled_matrix_identity_controls_all_real_slots
#print axioms actual_outer_same_scaled_metric_produces_late_uniform_control
#print axioms actual_outer_choose_one_log_radius_for_both_fixed_prices
end
end EMClassification.Tod3.SpinEnd