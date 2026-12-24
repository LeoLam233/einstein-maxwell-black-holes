import integration_tod3.RestNewtonActualSameFieldRates
import integration_tod3.RestNewtonActualQuantitativeRates
import integration_tod3.RecoveryActualOuterChordEstimate

/-! Genuine far rays for the same W and the same critical source.
The weighted metric derivative must converge to -δ_{ik} B,
which is why a zeroth-only monopole does not pay the harmonic
coordinate identity. -/
namespace EMClassification.Tod3.RestNewton
open Filter Set MeasureTheory Metric Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

theorem actual_rest_log_half_over_radius_zero :
    Tendsto (fun r : ℝ=>Real.log (r/2)/r) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ=>Real.sqrt (r/2)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop (2*(max M 0)^2)] with r h
    have p : 0≤r/2 := by linarith only [h,sq_nonneg (max M 0)]
    have z : (max M 0)^2≤r/2 := by linarith only [h]
    exact (le_max_left _ _).trans (by
      rw [←Real.sq_sqrt p] at z
      exact (sq_le_sq₀ (le_max_right _ _) (Real.sqrt_nonneg _)).1 z)
  apply squeeze_zero'
    ((eventually_ge_atTop (2:ℝ)).mono (fun r h=>div_nonneg
      (Real.log_nonneg (by linarith only [h])) (by linarith only [h])))
    ?_ (tendsto_inv_atTop_zero.comp ht)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with r h
  let s := r/2
  have r0 : 0<r := by linarith only [h]
  have s0 : 0<s := half_pos r0
  have e : Real.log s=Real.log (Real.sqrt s)+Real.log (Real.sqrt s) := by
    rw [←Real.log_mul (Real.sqrt_pos.2 s0).ne' (Real.sqrt_pos.2 s0).ne',
      ←sq,Real.sq_sqrt s0.le]
  have p := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 s0)
  have L : Real.log s≤2*Real.sqrt s := by linarith only [e,p]
  calc
    _≤(2*Real.sqrt s)/r := (div_le_div_iff_of_pos_right r0).2 L
    _=(Real.sqrt (r/2))⁻¹ := by
      have P : 0<Real.sqrt (r/2) := Real.sqrt_pos.2 (half_pos r0)
      change (2*Real.sqrt (r/2))/r=(Real.sqrt (r/2))⁻¹
      field_simp [r0.ne',P.ne']
      nlinarith only [Real.sq_sqrt (half_pos r0).le]

theorem actual_rest_affine_log_over_radius_zero (a b : ℝ) :
    Tendsto (fun r : ℝ=>(a+b*Real.log (r/2))/r) atTop (𝓝 0) := by
  have i : Tendsto (fun r : ℝ=>a*r⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul a
  have h : Tendsto (fun r : ℝ=>b*(Real.log (r/2)/r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using actual_rest_log_half_over_radius_zero.const_mul b
  have I := i.add h
  rw [zero_add] at I
  exact I.congr (fun r=>by ring)

theorem actual_rest_axis_length_and_slot (r : ℝ) (r0 : 0≤r) (a i : Ix3) :
    ‖r • endUnitAxis a‖=r ∧ (r • endUnitAxis a : SpaceModel) i=r*(if i=a then 1 else 0) := by
  constructor
  · rw [norm_smul,Real.norm_of_nonneg r0,Recovery.actual_recovery_end_axis_norm,mul_one]
  · change r*endUnitAxis a i=_
    have E : endUnitAxis a i=if a=i then (1:ℝ) else 0 := rfl
    rw [E]
    by_cases h : a=i
    · subst a
      simp
    · simp only [h,Ne.symm h,ite_false]

theorem actual_rest_critical_ray_same_metric_value
    (W : SpaceModel→ℝ) (b C A : ℝ) (init : actualRestInitialJets W b C)
    (Hs : actualRestCriticalSourceBound (graphCoreLaplacian W) A)
    (a : Ix3) :
    Tendsto (fun r : ℝ=>r*W (r • endUnitAxis a)) atTop (𝓝 (actualRestCriticalCoefficient W)) := by
  let μ := actualRestCriticalCoefficient W
  let V := (volume : Measure SpaceModel).real (closedBall 0 1)
  let K₁ := graphNewtonScale*A*(2*V+32*Real.pi)
  let K₂ := graphNewtonScale*A*(8*Real.pi)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
    (actual_rest_affine_log_over_radius_zero K₁ K₂)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
  have r0 : 0<r := by linarith only [hr]
  let x := r • endUnitAxis a
  have xx : ‖x‖=r := (actual_rest_axis_length_and_slot r r0.le a a).1
  have H := (actual_rest_same_field_critical_mass_and_gradient W b C A init Hs x (xx.symm▸hr)).1
  change |W x-μ*‖x‖⁻¹|≤graphNewtonScale*actualRestCriticalRemainderPrice A ‖x‖ at H
  rw [xx] at H
  rw [Real.norm_eq_abs]
  change |r*W x-μ|≤_
  rw [show r*W x-μ=r*(W x-μ*r⁻¹) by field_simp [r0.ne'],
    abs_mul,abs_of_nonneg r0.le]
  refine (mul_le_mul_of_nonneg_left H r0.le).trans_eq ?_
  unfold actualRestCriticalRemainderPrice K₁ K₂ V
  field_simp [r0.ne']

theorem actual_rest_critical_ray_same_metric_derivative
    (W : SpaceModel→ℝ) (b C A : ℝ) (init : actualRestInitialJets W b C)
    (Hs : actualRestCriticalSourceBound (graphCoreLaplacian W) A)
    (a i : Ix3) :
    Tendsto (fun r : ℝ=>r^2*graphDir (endUnitAxis i) W (r • endUnitAxis a))
      atTop (𝓝 (if i=a then -actualRestCriticalCoefficient W else 0)) := by
  let μ := actualRestCriticalCoefficient W
  let V := (volume : Measure SpaceModel).real (closedBall 0 1)
  let K₁ := graphNewtonScale*A*(32*V+72*Real.pi)
  let K₂ := graphNewtonScale*A*(128*Real.pi)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
    (actual_rest_affine_log_over_radius_zero K₁ K₂)
  filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
  have r0 : 0<r := by linarith only [hr]
  let x := r • endUnitAxis a
  have xx : ‖x‖=r := (actual_rest_axis_length_and_slot r r0.le a i).1
  have xi : x i=r*(if i=a then 1 else 0) := (actual_rest_axis_length_and_slot r r0.le a i).2
  have H := (actual_rest_same_field_critical_mass_and_gradient W b C A init Hs x (xx.symm▸hr)).2 i
  change |graphDir (endUnitAxis i) W x+μ*‖x‖^(-3:ℝ)*x i|≤
    actualRestWeightedCenteredPrice 2 4 graphNewtonScale (32*graphNewtonScale) A ‖x‖
      (V+4*Real.pi*Real.log (‖x‖/2)) at H
  rw [xx,actual_rest_critical_gradient_exact_price A r hr] at H
  rw [Real.norm_eq_abs]
  change |r^2*graphDir (endUnitAxis i) W x-(if i=a then -μ else 0)|≤_
  have id : r^2*graphDir (endUnitAxis i) W x-(if i=a then -μ else 0)=
      r^2*(graphDir (endUnitAxis i) W x+μ*r^(-3:ℝ)*x i) := by
    rw [xi,show (-3:ℝ)= -(↑(3:ℕ):ℝ) by norm_num,Real.rpow_neg r0.le,Real.rpow_natCast]
    by_cases E : i=a
    · simp only [E,ite_true,mul_one,sub_neg_eq_add]
      field_simp [r0.ne']
    · simp [E]
  rw [id,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq ?_
  unfold K₁ K₂ V
  field_simp [r0.ne']

#print axioms actual_rest_log_half_over_radius_zero
#print axioms actual_rest_critical_ray_same_metric_value
#print axioms actual_rest_critical_ray_same_metric_derivative
end
end EMClassification.Tod3.RestNewton
