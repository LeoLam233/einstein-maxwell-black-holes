import integration_tod3.RestActualPhysicalFiniteNewtonIteration
import integration_tod3.RestNewtonActualHarmonicFarRays

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Tod4 RestNewton
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section
set_option autoImplicit false

/-! The readout of the same original field is uniform in
angular direction: the sampling point may vary arbitrarily
on each true radius sphere. It is not only a fixed-ray limit. -/
theorem rest_actual_critical_moving_sphere_monopole
    (W : SpaceModel→ℝ) (b C A : ℝ) (init : actualRestInitialJets W b C)
    (source : actualRestCriticalSourceBound (graphCoreLaplacian W) A)
    (x : ℝ→SpaceModel) (radius : ∀ᶠ r in atTop,‖x r‖=r) :
    let μ := actualRestCriticalCoefficient W
    Tendsto (fun r : ℝ=>r*W (x r)) atTop (𝓝 μ) ∧
    ∀ i : Ix3,Tendsto (fun r : ℝ=>r^2*graphDir (endUnitAxis i) W (x r)+μ*((x r) i/r))
      atTop (𝓝 0) := by
  let μ := actualRestCriticalCoefficient W
  let V := (volume : Measure SpaceModel).real (closedBall 0 1)
  constructor
  · let K₁ := graphNewtonScale*A*(2*V+32*Real.pi)
    let K₂ := graphNewtonScale*A*(8*Real.pi)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
      (actual_rest_affine_log_over_radius_zero K₁ K₂)
    filter_upwards [eventually_ge_atTop (2:ℝ),radius] with r hr hR
    have r0 : 0<r := by linarith only [hr]
    have H := (actual_rest_same_field_critical_mass_and_gradient W b C A init source (x r)
      (hR.symm▸hr)).1
    change |W (x r)-μ*‖x r‖⁻¹|≤graphNewtonScale*actualRestCriticalRemainderPrice A ‖x r‖ at H
    rw [hR] at H
    rw [Real.norm_eq_abs]
    change |r*W (x r)-μ|≤_
    rw [show r*W (x r)-μ=r*(W (x r)-μ*r⁻¹) by field_simp [r0.ne'],
      abs_mul,abs_of_nonneg r0.le]
    refine (mul_le_mul_of_nonneg_left H r0.le).trans_eq ?_
    unfold actualRestCriticalRemainderPrice K₁ K₂ V
    field_simp [r0.ne']
  · intro i
    let K₁ := graphNewtonScale*A*(32*V+72*Real.pi)
    let K₂ := graphNewtonScale*A*(128*Real.pi)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
      (actual_rest_affine_log_over_radius_zero K₁ K₂)
    filter_upwards [eventually_ge_atTop (2:ℝ),radius] with r hr hR
    have r0 : 0<r := by linarith only [hr]
    have H := (actual_rest_same_field_critical_mass_and_gradient W b C A init source (x r)
      (hR.symm▸hr)).2 i
    change |graphDir (endUnitAxis i) W (x r)+μ*‖x r‖^(-3:ℝ)*(x r) i|≤
      actualRestWeightedCenteredPrice 2 4 graphNewtonScale (32*graphNewtonScale) A ‖x r‖
        (V+4*Real.pi*Real.log (‖x r‖/2)) at H
    rw [hR,actual_rest_critical_gradient_exact_price A r hr] at H
    rw [Real.norm_eq_abs,sub_zero]
    change |r^2*graphDir (endUnitAxis i) W (x r)+μ*((x r) i/r)|≤_
    have Eq : r^2*graphDir (endUnitAxis i) W (x r)+μ*((x r) i/r)=
        r^2*(graphDir (endUnitAxis i) W (x r)+μ*r^(-3:ℝ)*(x r) i) := by
      rw [show (-3:ℝ)= -(↑(3:ℕ):ℝ) by norm_num,Real.rpow_neg r0.le,Real.rpow_natCast]
      field_simp [r0.ne']
    rw [Eq,abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq ?_
    unfold K₁ K₂ V
    field_simp [r0.ne']

theorem rest_actual_original_critical_read_on_any_moving_sphere
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (k : RestPhysicalComponent)
    (x : ℝ→SpaceModel) (radius : ∀ᶠ r in atTop,‖x r‖=r) :
    let μ := actualRestCriticalCoefficient (restOuterFilledTail L.radius (C.state τ k))
    Tendsto (fun r : ℝ=>r*C.state τ k (x r)) atTop (𝓝 μ) ∧
    ∀ i : Ix3,Tendsto (fun r : ℝ=>r^2*graphDir (endUnitAxis i) (C.state τ k) (x r)+μ*((x r) i/r))
      atTop (𝓝 0) := by
  let w := C.state τ k
  let W := restOuterFilledTail L.radius w
  obtain ⟨P,Q⟩ := rest_actual_critical_moving_sphere_monopole W 1 (L.initialPrice k)
    (L.sourcePrice k) (L.initial k) (L.critical k) x radius
  have E : ∀ᶠ r in atTop,2*L.radius<‖x r‖ := by
    filter_upwards [eventually_gt_atTop (2*L.radius),radius] with r hr hR
    rwa [hR]
  constructor
  · exact P.congr' (E.mono (fun r hr=>by
      change r*W (x r)=r*w (x r)
      exact congrArg (fun a : ℝ=>r*a) (rest_actual_filled_tail_same_zeroth_first L.radius L.radius_pos w (x r) hr).1))
  · intro i
    exact (Q i).congr' (E.mono (fun r hr=>by
      change r^2*graphDir (endUnitAxis i) W (x r)+_=r^2*graphDir (endUnitAxis i) w (x r)+_
      exact congrArg (fun a : ℝ=>r^2*a+actualRestCriticalCoefficient W*((x r) i/r))
        ((rest_actual_filled_tail_same_zeroth_first L.radius L.radius_pos w (x r) hr).2 i)))

#print axioms rest_actual_critical_moving_sphere_monopole
#print axioms rest_actual_original_critical_read_on_any_moving_sphere
end
end EMClassification.Tod3.RestHarmonic