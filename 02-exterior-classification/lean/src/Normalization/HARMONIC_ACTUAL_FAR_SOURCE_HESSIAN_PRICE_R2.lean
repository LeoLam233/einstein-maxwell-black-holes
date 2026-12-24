import TOD2_NORM_HARMONIC_ACTUAL_NEWTON_KERNEL_MEASURABILITY_R2

/-! Real Hessian far integral, with the correct additional inverse
radius. It composes with the same separated middle estimate. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4 Tod3.RestNewton
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_far_Hessian_source_price
    (f:SpaceModel→ℝ) (x:SpaceModel) (i j:Ix3) (R δ C:ℝ)
    (Rp:0<R) (RX:2*‖x‖≤R) (D0:0<δ) (C0:0≤C)
    (Fm:Measurable f) (H:∀ y,R<‖y‖→|f y|≤C*‖y‖^(-1-δ)) :
    let S : Set SpaceModel := {y|R<‖y‖}
    Integrable (S.indicator (fun z=>graphNewtonHessian (x-z) i j*f z)) volume ∧
    (∫ y,|(S.indicator (fun z=>graphNewtonHessian (x-z) i j*f z)) y|)≤
      (32*graphNewtonScale*C)*((4*Real.pi)*R^(-1-δ)/(1+δ)) := by
  let S : Set SpaceModel := {y|R<‖y‖}
  let W := S.indicator (fun z=>graphNewtonHessian (x-z) i j*f z)
  let B := fun y:SpaceModel=>actualRestRadialTail R (-4-δ) ‖y‖
  let A := 32*graphNewtonScale*C
  have A0 : 0≤A := by unfold A graphNewtonScale;positivity
  have Q := actual_rest_true_radial_power_tail_integrable R (-4-δ) Rp (by linarith only [D0])
  have BI : Integrable (fun y=>A*B y) volume := Q.1.const_mul _
  have Sa : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have WM : Measurable W :=
    (((norm_actual_newton_hessian_measurable i j).comp
      (measurable_const.sub measurable_id)).mul Fm).indicator Sa
  have H' (y:SpaceModel) : |W y|≤A*B y := by
    by_cases Y:y∈S
    · have yp : 0<‖y‖ := Rp.trans Y
      have P := norm_actual_harmonic_hessian_kernel_far_point x y i j yp
        (RX.trans (show R≤‖y‖ from le_of_lt Y))
      rw [show W y=graphNewtonHessian (x-y) i j*f y from indicator_of_mem Y _,
        show B y=‖y‖^(-4-δ) from indicator_of_mem (show ‖y‖∈Ioi R from Y) _,abs_mul]
      calc
        _≤(32*graphNewtonScale*‖y‖^(-3:ℝ))*(C*‖y‖^(-1-δ)) :=
          mul_le_mul P (H y Y) (abs_nonneg _) (by unfold graphNewtonScale;positivity)
        _=_ := by
          rw [←show (-3:ℝ)+(-1-δ)= -4-δ by ring,Real.rpow_add yp]
          unfold A
          ring
    · rw [show W y=0 from indicator_of_notMem Y _,
        show B y=0 from indicator_of_notMem (show ‖y‖∉Ioi R from Y) _,abs_zero,mul_zero]
  have WI : Integrable W volume := BI.mono' WM.aestronglyMeasurable
    (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs];exact H' y)
  refine ⟨WI,?_⟩
  have E := integral_mono WI.abs BI H'
  rw [integral_const_mul] at E
  change _≤A*(∫ y:SpaceModel,actualRestRadialTail R (-4-δ) ‖y‖) at E
  rw [Q.2,show (-4-δ:ℝ)+3= -1-δ by ring,show -(-1-δ:ℝ)=1+δ by ring] at E
  exact E

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_far_Hessian_source_price
