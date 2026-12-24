import TOD2_NORM_HARMONIC_NEWTON_TRUE_WHOLE_GRADIENT_INTEGRAL_R2
import TOD2_NORM_HARMONIC_ACTUAL_NO_RECENTER_SPLIT_R2
import TOD2_NORM_HARMONIC_ACTUAL_NEWTON_KERNEL_MEASURABILITY_R2

/-! The original gradient integral has a single global weighted
bound, including the origin where a raw r^-δ estimate says nothing.
At bounded centers use the true translated local pole integral and
the same far r^-3-δ budget. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4 Tod3.RestNewton
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_true_whole_gradient_uniform_weight
    (δ:ℝ) (δ0:0<δ) (δ1:δ<1) :
    ∃ D≥0,∀ (f:SpaceModel→ℝ) (A:ℝ),0≤A→Measurable f→
      (∀y,|f y|≤A*normHarmonicRadius y^(-(1+δ)))→∀ (x:SpaceModel) (i:Ix3),
      Integrable (fun y=>graphNewtonGradient (x-y) i*f y) volume ∧
      (∫ y,|graphNewtonGradient (x-y) i*f y|)≤D*A*normHarmonicRadius x^(-δ) := by
  let a := graphNewtonScale
  let D0 := a*((4*Real.pi)*4)+4*a*((4*Real.pi)*(2:ℝ)^(-δ)/δ)
  let D1 := 4*a*(4*Real.pi)*
    ((1/2:ℝ)^(2-δ)/(2-δ)+(1/2:ℝ)^(-1-δ)+(2:ℝ)^(-δ)/δ)
  let D := (max D0 D1)*(2:ℝ)^δ
  have a0 : 0≤a := by unfold a graphNewtonScale;positivity
  have D00 : 0≤D0 := by unfold D0;positivity
  refine ⟨D,by unfold D;positivity,?_⟩
  intro f A A0 F B x i
  have H (y:SpaceModel) (hy:y≠0) : |f y|≤A*‖y‖^(-1-δ) := by
    have M : ‖y‖≤normHarmonicRadius y := by unfold normHarmonicRadius;linarith
    rw [show -1-δ= -(1+δ) by ring]
    exact (B y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) M (by linarith only [δ0])) A0)
  have F0 (y:SpaceModel) : |f y|≤A := by
    have M : 1≤normHarmonicRadius y := by unfold normHarmonicRadius;linarith [norm_nonneg y]
    have Q := Real.rpow_le_rpow_of_nonpos zero_lt_one M (by linarith only [δ0] : -(1+δ)≤0)
    simpa only [Real.one_rpow,mul_one] using (B y).trans (mul_le_mul_of_nonneg_left Q A0)
  let ρ := normHarmonicRadius x
  have ρ0 : 0<ρ := norm_harmonic_radius_positive x
  by_cases X:‖x‖≤1
  · let S : Set SpaceModel := {y|2<‖y‖}
    let k := fun y=>graphNewtonGradient (x-y) i*f y
    let u := Sᶜ.indicator k
    let v := S.indicator k
    let U := fun y=>a*A*actualRestNewtonNear x 4 (-2) y
    have UP := actual_rest_Newton_shifted_near_power x 4 (-2) (by norm_num) (by norm_num)
    have UM : Integrable U volume := UP.1.const_mul _
    have UP0 (y:SpaceModel) : 0≤actualRestNewtonNear x 4 (-2) y := by
      unfold actualRestNewtonNear graphNewtonNearHolder
      exact indicator_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) _
    have DOM (y:SpaceModel) : |u y|≤U y := by
      by_cases Y:y∈Sᶜ
      · have yR : ‖y‖≤2 := le_of_not_gt (show ¬2<‖y‖ from Y)
        have XY : ‖y-x‖<4 := by
          have K := norm_sub_le y x
          linarith only [K,X,yR]
        have E : actualRestNewtonNear x 4 (-2) y=‖x-y‖^(-2:ℝ) := by
          by_cases h:y=x
          · subst y
            simp [actualRestNewtonNear,graphNewtonNearHolder,Real.zero_rpow (by norm_num : (-2:ℝ)≠0)]
          · rw [actual_rest_Newton_near_power_at_nonzero_point x y 4 (-2) h XY,norm_sub_rev]
        rw [show u y=k y from indicator_of_mem Y _,show k y=graphNewtonGradient (x-y) i*f y from rfl,
          abs_mul,show U y=a*A*actualRestNewtonNear x 4 (-2) y from rfl,E]
        exact (mul_le_mul (actual_rest_Newton_gradient_size (x-y) i) (F0 y) (abs_nonneg _)
          (mul_nonneg a0 (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by unfold a;ring)
      · rw [show u y=0 from indicator_of_notMem Y _,abs_zero]
        exact mul_nonneg (mul_nonneg a0 A0) (UP0 y)
    have Um : Measurable u :=
      (((norm_actual_newton_gradient_measurable i).comp (measurable_const.sub measurable_id)).mul F).indicator
        (measurableSet_lt measurable_const measurable_norm).compl
    have Ui : Integrable u volume := UM.mono' Um.aestronglyMeasurable
      (Eventually.of_forall fun y=>by simpa only [Real.norm_eq_abs] using DOM y)
    have Vp := norm_actual_gradient_source_far_tail f x i 2 δ A (by norm_num)
      (by linarith only [X]) δ0 A0 F (fun y Y=>H y (norm_pos_iff.mp (by linarith only [Y])))
    have Vi : Integrable v volume := Vp.1
    have E : k=u+v := by
      funext y
      by_cases Y:y∈S <;> simp [u,v,Y,Pi.add_apply]
    have Abs (y:SpaceModel) : |k y|=|u y|+|v y| := by
      by_cases Y:y∈S <;> simp [u,v,Y]
    have E0 : Integrable k volume := by rw [E];exact Ui.add Vi
    have B0 : (∫y,|k y|)≤D0*A := by
      simp_rw [Abs]
      rw [integral_add Ui.abs Vi.abs]
      refine (add_le_add (integral_mono Ui.abs UM DOM) Vp.2).trans_eq ?_
      unfold U D0 a
      rw [integral_const_mul,UP.2]
      norm_num
      ring
    have ρ2 : ρ≤2 := by unfold ρ normHarmonicRadius;linarith only [X]
    have G : (1:ℝ)≤(2:ℝ)^δ*ρ^(-δ) := by
      have M := Real.rpow_le_rpow_of_nonpos ρ0 ρ2 (neg_nonpos.mpr δ0.le)
      have Q := mul_le_mul_of_nonneg_left M (Real.rpow_nonneg (by norm_num : 0≤(2:ℝ)) δ)
      rw [←Real.rpow_add (by norm_num : 0<(2:ℝ)),add_neg_cancel,Real.rpow_zero] at Q
      exact Q
    refine ⟨E0,B0.trans ?_⟩
    calc
      _≤D0*A*((2:ℝ)^δ*ρ^(-δ)) := by
        have N := mul_le_mul_of_nonneg_left G (mul_nonneg D00 A0)
        simpa only [mul_one] using N
      _=D0*((2:ℝ)^δ*A*ρ^(-δ)) := by ring
      _≤D*A*ρ^(-δ) := by
        unfold D
        calc
          _≤max D0 D1*((2:ℝ)^δ*A*ρ^(-δ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _=_ := by ring
  · have x1 : 1<‖x‖ := lt_of_not_ge X
    have x0 : 0<‖x‖ := zero_lt_one.trans x1
    have K := norm_actual_harmonic_whole_gradient_original_integral f x i δ A x0 δ0 δ1 A0 F H
    have K' : (∫y,|graphNewtonGradient (x-y) i*f y|)≤D1*A*‖x‖^(-δ) :=
      K.2.trans_eq (by unfold D1 a;ring)
    have L : ρ/2≤‖x‖ := by unfold ρ normHarmonicRadius;linarith only [x1]
    have M := Real.rpow_le_rpow_of_nonpos (half_pos ρ0) L (neg_nonpos.mpr δ0.le)
    have M' : ‖x‖^(-δ)≤(2:ℝ)^δ*ρ^(-δ) := M.trans_eq (by
      rw [Real.div_rpow ρ0.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul,mul_comm])
    have D10 : 0≤D1 := by
      have P : 0<2-δ := by linarith only [δ1]
      unfold D1
      positivity
    refine ⟨K.1,K'.trans ((mul_le_mul_of_nonneg_left M' (mul_nonneg D10 A0)).trans ?_)⟩
    calc
      _=D1*((2:ℝ)^δ*A*ρ^(-δ)) := by ring
      _≤max D0 D1*((2:ℝ)^δ*A*ρ^(-δ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _=D*A*ρ^(-δ) := by unfold D;ring

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_true_whole_gradient_uniform_weight
