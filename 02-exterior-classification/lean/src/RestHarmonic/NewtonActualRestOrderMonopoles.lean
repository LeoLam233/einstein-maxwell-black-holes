import integration_tod3.RestNewtonActualWeightedCentered
import integration_tod3.RestNewtonActualCriticalMonopole
import integration_tod3.RestNewtonActualSubcritical
import integration_tod3.RestNewtonActualGradientMoments

/-! The original two Newton improvements with the same source:
supercritical before the final iteration, and the exact first
gradient at the logarithmic critical iteration. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter Function Metric MeasureTheory Tod4
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false

theorem actual_rest_weighted_Newton_kernel (x : SpaceModel) :
    |graphNewtonPotential x|≤graphNewtonScale*‖x‖^(-1:ℝ) := by
  have a : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  rw [actualNewton_potential_length,abs_mul,abs_neg,abs_of_nonneg a,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),Real.rpow_neg_one]

theorem actual_rest_weighted_Newton_measurable : Measurable graphNewtonPotential := by
  rw [funext actualNewton_potential_length]
  exact measurable_const.mul measurable_norm.inv

theorem actual_rest_weighted_Newton_gradient_measurable (i : Ix3) :
    Measurable (fun z=>graphNewtonGradient z i) := by
  let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  rw [funext (fun z=>actual_rest_Newton_gradient_exact_norm_slots z i)]
  exact (measurable_const.mul (measurable_norm.pow_const _)).mul P.continuous.measurable

theorem actual_rest_weighted_Newton_inner_difference
    (x y : SpaceModel) (x0 : 0<‖x‖) (hy : ‖y‖≤‖x‖/2) :
    |graphNewtonPotential (x-y)-graphNewtonPotential x|≤
      (2*graphNewtonScale)*‖x‖^(-1-1:ℝ)*‖y‖ := by
  have a : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have h := actual_rest_inner_subtracted_kernel_price x y x0 hy
  rw [actualNewton_potential_length,actualNewton_potential_length,
    ←mul_sub,abs_mul,abs_neg,abs_of_nonneg a]
  change graphNewtonScale*|actualRestNewtonRenormalizedKernel x y|≤_
  refine (mul_le_mul_of_nonneg_left h a).trans_eq ?_
  rw [show (-1-1:ℝ)= -(↑(2:ℕ):ℝ) by norm_num,Real.rpow_neg (norm_nonneg x),Real.rpow_natCast]
  ring

theorem actual_rest_weighted_gradient_inner_difference
    (x y : SpaceModel) (i : Ix3) (x0 : 0<‖x‖) (hy : ‖y‖≤‖x‖/2) :
    |graphNewtonGradient (x-y) i-graphNewtonGradient x i|≤
      (32*graphNewtonScale)*‖x‖^(-2-1:ℝ)*‖y‖ := by
  have h : (x-y)-x= -y := by abel
  have P := actual_rest_Newton_gradient_far_segment_difference x (x-y) i (norm_pos_iff.mp x0)
    (by rw [h,norm_neg]; exact hy)
  simpa only [h,norm_neg,show (-2-1:ℝ)= -3 by norm_num] using P

theorem actual_rest_supercritical_first_moment
    (t s : ℝ) (t3 : 3<t) (t4 : t<4) (s1 : 1≤s) :
    (∫ y in closedBall (0:SpaceModel) s,‖y‖*actualRestSourceWeight t y)≤
      (volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*s^(4-t)/(4-t) := by
  let p := t-3
  let U := closedBall (0:SpaceModel) s
  have p0 : 0<p := by dsimp [p]; linarith only [t3]
  have p1 : p<1 := by dsimp [p]; linarith only [t4]
  obtain ⟨MI,MB⟩ := actual_rest_subcritical_true_truncated_mass p s p0 p1 s1
  have W (y : SpaceModel) : ‖y‖*actualRestSourceWeight t y≤actualRestShortSourceDecay p y := by
    unfold actualRestSourceWeight actualRestShortSourceDecay
    have pY : 0<(1+‖y‖:ℝ) := by positivity
    calc
      _≤(1+‖y‖)*(1+‖y‖)^(-t) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg pY.le _)
      _=(1+‖y‖)^(1:ℝ)*(1+‖y‖)^(-t) := by rw [Real.rpow_one]
      _=(1+‖y‖)^(1-t) := by rw [←Real.rpow_add pY,sub_eq_add_neg]
      _=_ := by rw [show 1-t= -2-p by unfold p; ring]
  have J : IntegrableOn (fun y=>‖y‖*actualRestSourceWeight t y) U volume :=
    (continuous_norm.mul (actual_rest_source_weight_is_continuous t)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have M := integral_mono_ae J MI
    (ae_of_all (volume.restrict U) W)
  refine M.trans (MB.trans_eq ?_)
  rw [show 1-p=4-t by unfold p; ring]

theorem actual_rest_critical_first_moment_weighted (s : ℝ) (hs : 1≤s) :
    (∫ y in closedBall (0:SpaceModel) s,‖y‖*actualRestSourceWeight 4 y)≤
      (volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*Real.log s := by
  have eq : (fun y=>‖y‖*actualRestSourceWeight 4 y)=actualRestCriticalMomentDensity := by
    funext y
    unfold actualRestSourceWeight actualRestCriticalMomentDensity
    rw [show (-4:ℝ)= -(↑(4:ℕ):ℝ) by norm_num,Real.rpow_neg (by positivity : 0≤(1+‖y‖:ℝ)),
      Real.rpow_natCast, div_eq_mul_inv]
  rw [eq]
  exact (actual_rest_critical_true_truncated_first_moment s hs).2

theorem actual_rest_supercritical_same_Newton_monopole
    (f : SpaceModel→ℝ) (t C : ℝ) (t3 : 3<t) (t4 : t<4) (C0 : 0≤C)
    (fm : Measurable f) (fs : ∀y,|f y|≤C*actualRestSourceWeight t y)
    (x : SpaceModel) (r2 : 2≤‖x‖) :
    let J := (volume : Measure SpaceModel).real (closedBall 0 1)+
      4*Real.pi*(‖x‖/2)^(4-t)/(4-t)
    Integrable (fun y=>graphNewtonPotential (x-y)*f y) volume ∧
    |(∫ y,graphNewtonPotential (x-y)*f y)-graphNewtonPotential x*(∫ y,f y)|≤
      actualRestWeightedCenteredPrice 1 t graphNewtonScale (2*graphNewtonScale) C ‖x‖ J := by
  have x0 : 0<‖x‖ := by linarith only [r2]
  have sx : 1≤‖x‖/2 := by linarith only [r2]
  have a : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have hJ := actual_rest_supercritical_first_moment t (‖x‖/2) t3 t4 sx
  obtain ⟨I,P⟩ := actual_rest_weighted_centered_same_source
    graphNewtonPotential f 1 t graphNewtonScale (2*graphNewtonScale) C _
      zero_lt_one (by norm_num) t3 a (by positivity) C0 actual_rest_weighted_Newton_measurable fm
      actual_rest_weighted_Newton_kernel fs x x0
      (fun y=>actual_rest_weighted_Newton_inner_difference x y x0) hJ
  exact actual_rest_weighted_kernel_plus_same_mass _ f x I
    (actual_rest_weighted_source_integrable f t C t3 C0 fm fs) _ P

theorem actual_rest_critical_gradient_Newton_monopole
    (f : SpaceModel→ℝ) (C : ℝ) (H : actualRestCriticalSourceBound f C)
    (x : SpaceModel) (r2 : 2≤‖x‖) (i : Ix3) :
    let J := (volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*Real.log (‖x‖/2)
    Integrable (fun y=>graphNewtonGradient (x-y) i*f y) volume ∧
    |(∫ y,graphNewtonGradient (x-y) i*f y)-graphNewtonGradient x i*(∫ y,f y)|≤
      actualRestWeightedCenteredPrice 2 4 graphNewtonScale (32*graphNewtonScale) C ‖x‖ J := by
  let k := fun z=>graphNewtonGradient z i
  have x0 : 0<‖x‖ := by linarith only [r2]
  have sx : 1≤‖x‖/2 := by linarith only [r2]
  have a : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have fs (y : SpaceModel) : |f y|≤C*actualRestSourceWeight 4 y := by
    unfold actualRestSourceWeight
    rw [show (-4:ℝ)= -(↑(4:ℕ):ℝ) by norm_num,Real.rpow_neg (by positivity : 0≤(1+‖y‖:ℝ)),
      Real.rpow_natCast,←div_eq_mul_inv]
    exact H.2.2 y
  have hJ := actual_rest_critical_first_moment_weighted (‖x‖/2) sx
  obtain ⟨I,P⟩ := actual_rest_weighted_centered_same_source
    k f 2 4 graphNewtonScale (32*graphNewtonScale) C _
      (by norm_num) (by norm_num) (by norm_num) a (by positivity) H.1
      (actual_rest_weighted_Newton_gradient_measurable i) H.2.1
      (fun y=>actual_rest_Newton_gradient_size y i) fs x x0
      (fun y=>actual_rest_weighted_gradient_inner_difference x y i x0) hJ
  exact actual_rest_weighted_kernel_plus_same_mass k f x I
    (actual_rest_critical_source_is_integrable f C H) _ P

#print axioms actual_rest_supercritical_first_moment
#print axioms actual_rest_supercritical_same_Newton_monopole
#print axioms actual_rest_critical_gradient_Newton_monopole
end
end EMClassification.Tod3.RestNewton
