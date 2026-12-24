import TOD4_SCHAUDER_NEWTON_ACTUAL_COMPENSATED_RAW_L1_R2
import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_HOLDER_R9

/-! The two-scale C30R bound for the actual compensated Newton
operator. Its inner part becomes small by the common Hölder
modulus; its outer true annulus sees only the sup error. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualNewton_compensated_sub_same (u v : SpaceModel→ℝ) (x : SpaceModel) (i j : Ix3)
    (hu : Integrable (fun y=>graphNewtonHessian y i j*graphNewtonSubtractedSource u x y))
    (hv : Integrable (fun y=>graphNewtonHessian y i j*graphNewtonSubtractedSource v x y)) :
    actualNewtonCompensatedHessian (u-v) x i j=
      actualNewtonCompensatedHessian u x i j-actualNewtonCompensatedHessian v x i j := by
  have E : (fun y=>graphNewtonHessian y i j*graphNewtonSubtractedSource (u-v) x y)=
      (fun y=>graphNewtonHessian y i j*graphNewtonSubtractedSource u x y-
        graphNewtonHessian y i j*graphNewtonSubtractedSource v x y) := by
    funext y
    unfold graphNewtonSubtractedSource
    by_cases h : y∈graphNewtonAnnulus 0 1
    · simp only [indicator_of_mem h,Pi.sub_apply]
      ring
    · simp only [indicator_of_notMem h,Pi.sub_apply,sub_zero]
      ring
  unfold actualNewtonCompensatedHessian
  rw [E]
  simp only [Pi.sub_apply]
  rw [integral_sub hu hv]
  ring

theorem actualNewton_actual_two_scale_nonnegative_cap
    (u : SpaceModel→ℝ) (hu : Measurable u) (x : SpaceModel) (α a R S B C : ℝ)
    (hα : 0<α) (ha : 0<a) (haR : a≤R) (h₁R : 1≤R)
    (hSR : ‖x‖+S≤R) (hSupp : tsupport u⊆closedBall (0:SpaceModel) S)
    (hB : 0≤B) (hU : ∀ y,|u y|≤B) (hC : 0≤C)
    (hH : ∀ y,|u (x-y)-u x|≤C*‖y‖^α) (i j : Ix3) :
    |actualNewtonCompensatedHessian u x i j|≤
      4*C*((2*a)^α/α)+B*(2*(∫ y in graphNewtonCenteredOpenClosedAnnulus 0 a R,
        |graphNewtonHessian y i j|)+1/3) := by
  let K := fun y=>graphNewtonHessian y i j
  let F := fun y=>K y*(u (x-y)-u x)
  let D := graphNewtonCenteredOpenClosedAnnulus 0 a R
  have I (W : Set SpaceModel) :
      |∫ y in W,F y|≤∫ y in W,|F y| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ:=(volume : Measure SpaceModel).restrict W) F
  have DS : D⊆graphNewtonAnnulus a R := by
    intro y hy
    change a<‖y-(0:SpaceModel)‖ ∧ ‖y-(0:SpaceModel)‖≤R at hy
    rw [sub_zero] at hy
    exact ⟨hy.1.le,hy.2⟩
  have iK : IntegrableOn K D := (actualNewtonHessian_integrable_annulus a R ha i j).mono_set DS
  have G : (∫ y in D,|F y|)≤(2*B)*(∫ y in D,|K y|) := by
    rw [←integral_const_mul]
    apply integral_mono
      (actualNewton_Hessian_integrable_outer_annulus u hu x B a R ha hB hU i j).abs
      (iK.abs.const_mul _)
    intro y
    change |K y*(u (x-y)-u x)|≤2*B*|K y|
    rw [abs_mul,mul_comm (|K y|)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have H := (abs_sub (u (x-y)) (u x)).trans (add_le_add (hU _) (hU _))
    linarith only [H]
  have N := (I (closedBall (0:SpaceModel) a)).trans
    (actualNewton_Hessian_near_closed_price u hu x α a C hα ha hC hH i j).2
  have Far := (I D).trans G
  have m : |(if i=j then (1/3:ℝ) else 0)*u x|≤B/3 := by
    split_ifs with hij
    · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
      exact (mul_le_mul_of_nonneg_left (hU x) (by norm_num)).trans_eq (by ring)
    · simp only [zero_mul,abs_zero]
      positivity
  unfold actualNewtonCompensatedHessian
  rw [actualNewton_compensated_integral_split_at_real_radii
    u hu x α a R S B C hα ha haR h₁R hSR hSupp hB hU hC hH i j]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add N Far) m).trans_eq (by unfold D K; ring))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_compensated_sub_same
#print axioms EMClassification.Tod4.actualNewton_actual_two_scale_nonnegative_cap
