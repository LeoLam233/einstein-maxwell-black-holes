import TOD2_NORM_HARMONIC_ACTUAL_NEWTON_KERNEL_MEASURABILITY_R2
import integration_tod3.RestNewtonActualNearCriticalMoment

/-! The nonlocal part at the same physical radius: exclude only a
small ball about the receiving point, and pay the whole source's
actual r^(-1-δ) volume in the rest of the near region. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4 Tod3.RestNewton
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_separated_middle_Hessian
    (f:SpaceModel→ℝ) (x:SpaceModel) (i j:Ix3) (S:Set SpaceModel)
    (R ell δ C:ℝ) (R0:0<R) (ell0:0<ell) (δ0:0<δ) (δ1:δ<1) (C0:0≤C)
    (MS:MeasurableSet S) (FM:Measurable f)
    (data:∀y,y≠0→|f y|≤C*‖y‖^(-1-δ))
    (region:∀y∈S,‖y‖<R ∧ ell≤‖x-y‖) :
    Integrable (S.indicator (fun y=>graphNewtonHessian (x-y) i j*f y)) volume ∧
      (∫ y,|(S.indicator (fun z=>graphNewtonHessian (x-z) i j*f z)) y|)≤
        ((4*graphNewtonScale*C)*ell^(-3:ℝ))*((4*Real.pi)*R^(2-δ)/(2-δ)) := by
  let W := S.indicator (fun y=>graphNewtonHessian (x-y) i j*f y)
  let Q := actualRestNewtonNear 0 R (-1-δ)
  let K := (4*graphNewtonScale*C)*ell^(-3:ℝ)
  have K0 : 0≤K := by unfold K graphNewtonScale;positivity
  have Qpack := actual_rest_Newton_shifted_near_power 0 R (-1-δ) R0 (by linarith)
  have Q0 (y:SpaceModel) : 0≤Q y := by
    unfold Q actualRestNewtonNear graphNewtonNearHolder
    exact indicator_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _) _
  have WM : Measurable W :=
    (((norm_actual_newton_hessian_measurable i j).comp
      (measurable_const.sub measurable_id)).mul FM).indicator MS
  have Dom (y:SpaceModel) (Y:y≠0) : |W y|≤K*Q y := by
    by_cases Sys:y∈S
    · have d := (region y Sys).2
      have ne : x-y≠0 := norm_pos_iff.mp (ell0.trans_le d)
      have G := (norm_actual_harmonic_hessian_kernel_pointwise (x-y) i j ne).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ell0 d (by norm_num))
          (by unfold graphNewtonScale;positivity))
      have E : Q y=‖y‖^(-1-δ) := by
        simpa only [Q,sub_zero] using actual_rest_Newton_near_power_at_nonzero_point
          (0:SpaceModel) y R (-1-δ) Y (by simpa only [sub_zero] using (region y Sys).1)
      rw [show W y=graphNewtonHessian (x-y) i j*f y from indicator_of_mem Sys _,abs_mul]
      exact (mul_le_mul G (data y Y) (abs_nonneg _) (by unfold graphNewtonScale;positivity)).trans_eq
        (by rw [E];unfold K;ring)
    · rw [show W y=0 from indicator_of_notMem Sys _,abs_zero]
      exact mul_nonneg K0 (Q0 y)
  have N : ∀ᵐ y ∂(volume : Measure SpaceModel),y≠(0:SpaceModel) := by rw [ae_iff];simp
  have A := N.mono Dom
  have WI : Integrable W volume := (Qpack.1.const_mul K).mono' WM.aestronglyMeasurable
    (A.mono fun _ h=>by rw [Real.norm_eq_abs];exact h)
  refine ⟨WI,?_⟩
  have E := integral_mono_ae WI.abs (Qpack.1.const_mul K) A
  rw [integral_const_mul,Qpack.2] at E
  simpa only [div_eq_mul_inv,mul_assoc,W,Q,K,show (-1-δ:ℝ)+3=2-δ by ring] using E

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_separated_middle_Hessian
