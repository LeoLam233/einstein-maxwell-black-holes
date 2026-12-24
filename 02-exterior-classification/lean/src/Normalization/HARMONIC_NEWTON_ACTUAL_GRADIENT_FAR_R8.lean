import TOD2_NORM_HARMONIC_NEWTON_ANCHORED_FAR_TAIL_R3
import integration_tod3.RestNewtonActualGradientMoments

/-! True first-order Newton kernel for the original non-L¹ end
source, with r⁻² kernel power and the exact 4π radial normalization. -/
namespace EMClassification
open Set Filter MeasureTheory
open Tod4 Tod3.RestNewton
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_gradient_kernel_far_point
    (x y:SpaceModel) (i:Ix3) (h0:0<‖y‖) (H:2*‖x‖≤‖y‖) :
    |graphNewtonGradient (x-y) i|≤(4*graphNewtonScale)*‖y‖^(-2:ℝ) := by
  have b : ‖y‖/2≤‖x-y‖ := by
    have E := norm_sub_le x (x-y)
    rw [show x-(x-y)=y by abel] at E
    linarith only [H,E]
  have a := actual_rest_Newton_gradient_size (x-y) i
  have c := Real.rpow_le_rpow_of_nonpos (half_pos h0) b (by norm_num : (-2:ℝ)≤0)
  refine a.trans ((mul_le_mul_of_nonneg_left c (by unfold graphNewtonScale;positivity)).trans_eq ?_)
  rw [show ‖y‖/2=(1/2:ℝ)*‖y‖ by ring,Real.mul_rpow (by norm_num : 0≤(1/2:ℝ)) h0.le]
  have v : (1/2:ℝ)^(-2:ℝ)=4 := by
    rw [show (-2:ℝ)= -(2:ℝ) by norm_num,Real.rpow_neg (by norm_num : 0≤(1/2:ℝ)),Real.rpow_two]
    norm_num
  rw [v]
  ring

theorem norm_actual_gradient_source_far_tail
    (f:SpaceModel→ℝ) (x:SpaceModel) (i:Ix3) (R δ C:ℝ)
    (R0:0<R) (edges:2*‖x‖≤R) (δ0:0<δ) (C0:0≤C)
    (fm:Measurable f) (H:∀ y,R<‖y‖→|f y|≤C*‖y‖^(-1-δ)) :
    let S : Set SpaceModel := {y|R<‖y‖}
    Integrable (S.indicator (fun y=>graphNewtonGradient (x-y) i*f y)) volume ∧
    (∫ y,|(S.indicator (fun y=>graphNewtonGradient (x-y) i*f y)) y|)≤
      (4*graphNewtonScale*C)*((4*Real.pi)*R^(-δ)/δ) := by
  let S : Set SpaceModel := {y|R<‖y‖}
  let E := S.indicator (fun y=>graphNewtonGradient (x-y) i*f y)
  let c := 4*graphNewtonScale*C
  let Q := fun y:SpaceModel=>actualRestRadialTail R (-3-δ) ‖y‖
  have K := actual_rest_true_radial_power_tail_integrable R (-3-δ) R0 (by linarith)
  have cs : 0≤c := by unfold c graphNewtonScale;positivity
  have Ms : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have G : Measurable (fun z:SpaceModel=>graphNewtonGradient z i) := by
    simp_rw [actual_rest_Newton_gradient_exact_norm_slots]
    let L : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    have m : Measurable (fun z:SpaceModel=>z i) := L.continuous.measurable
    have E : (fun z:SpaceModel=>‖z‖^(-3:ℝ))=(fun z:SpaceModel=>(‖z‖^3)⁻¹) := by
      funext z
      rw [show (-3:ℝ)= -(3:ℝ) by norm_num,Real.rpow_neg (norm_nonneg _)]
      exact congrArg (fun z:ℝ=>z⁻¹) (Real.rpow_natCast ‖z‖ 3)
    have R : Measurable (fun z:SpaceModel=>‖z‖^(-3:ℝ)) := by
      rw [E]
      exact (measurable_norm.pow_const _).inv
    exact (measurable_const.mul R).mul m
  have EM : Measurable E := ((G.comp (measurable_const.sub measurable_id)).mul fm).indicator Ms
  have Dom (y:SpaceModel) : |E y|≤c*Q y := by
    by_cases Y:y∈S
    · have h0 : 0<‖y‖ := R0.trans Y
      rw [show E y=graphNewtonGradient (x-y) i*f y from indicator_of_mem Y _,
        show Q y=‖y‖^(-3-δ) from indicator_of_mem (show ‖y‖∈Ioi R from Y) _,abs_mul]
      calc
        _≤((4*graphNewtonScale)*‖y‖^(-2:ℝ))*(C*‖y‖^(-1-δ)) :=
          mul_le_mul (norm_actual_gradient_kernel_far_point x y i h0 (edges.trans Y.le))
            (H y Y) (abs_nonneg _) (by unfold graphNewtonScale;positivity)
        _=c*‖y‖^(-3-δ) := by
          unfold c
          rw [←show (-(2:ℝ))+(-1-δ)=(-3-δ) by ring, Real.rpow_add h0]
          ring
    · rw [show E y=0 from indicator_of_notMem Y _,
        show Q y=0 from indicator_of_notMem (show ‖y‖∉Ioi R from Y) _,abs_zero,mul_zero]
  have L : Integrable E volume := (K.1.const_mul c).mono' EM.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y=>by rw [Real.norm_eq_abs];exact Dom y)
  refine ⟨L,?_⟩
  have B := integral_mono L.abs (K.1.const_mul c) Dom
  have P : (∫ y,c*Q y)=c*((4*Real.pi)*R^(-δ)/δ) := by
    rw [integral_const_mul,K.2,show (-3-δ)+3= -δ by ring,neg_neg]
  rw [P] at B
  exact B

end
end EMClassification
#print axioms EMClassification.norm_actual_gradient_kernel_far_point
#print axioms EMClassification.norm_actual_gradient_source_far_tail