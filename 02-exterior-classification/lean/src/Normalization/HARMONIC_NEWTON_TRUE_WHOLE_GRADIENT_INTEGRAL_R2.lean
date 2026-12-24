import TOD2_NORM_HARMONIC_NEWTON_ACTUAL_GRADIENT_NEAR_R9

/-! All-space absolute integral of the original Newton gradient,
with the same source and both actual spatial regions. -/
namespace EMClassification
open Set Filter MeasureTheory Metric
open Tod4 Tod3.RestNewton
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem norm_actual_harmonic_whole_gradient_original_integral
    (f:SpaceModel→ℝ) (x:SpaceModel) (i:Ix3) (δ C:ℝ)
    (r0:0<‖x‖) (δ0:0<δ) (δ1:δ<1) (C0:0≤C)
    (fm:Measurable f) (H:∀ y,y≠0→|f y|≤C*‖y‖^(-1-δ)) :
    let r := ‖x‖
    let L := 4*graphNewtonScale*C*(4*Real.pi)*
      ((1/2:ℝ)^(2-δ)/(2-δ)+(1/2:ℝ)^(-1-δ)+(2:ℝ)^(-δ)/δ)
    Integrable (fun y=>graphNewtonGradient (x-y) i*f y) volume ∧
      (∫ y,|graphNewtonGradient (x-y) i*f y|)≤L*r^(-δ) := by
  let r := ‖x‖
  let A : Set SpaceModel := {y|‖y‖≤2*r}
  let B : Set SpaceModel := {y|2*r<‖y‖}
  let u := fun y=>graphNewtonGradient (x-y) i*f y
  let a := graphNewtonScale
  have rP : 0<r := r0
  have near := norm_actual_gradient_source_near_field f x i δ C r0 δ0 δ1 C0 fm H
  have far := norm_actual_gradient_source_far_tail f x i (2*r) δ C (by positivity)
    (show 2*‖x‖≤2*r from le_rfl) δ0 C0 fm
    (fun y hy=>H y (norm_pos_iff.mp ((show 0<2*r by positivity).trans hy)))
  have E : u=A.indicator u+B.indicator u := by
    funext y
    by_cases h:‖y‖≤2*r
    · rw [Pi.add_apply,indicator_of_mem (show y∈A from h),
        indicator_of_notMem (show y∉B from not_lt.mpr h),add_zero]
    · rw [Pi.add_apply,indicator_of_notMem (show y∉A from h),
        indicator_of_mem (show y∈B from lt_of_not_ge h),zero_add]
  have I : Integrable (A.indicator u) volume := near.1
  have J : Integrable (B.indicator u) volume := far.1
  have absE : (fun y=>|u y|)=(fun y=>|(A.indicator u) y|+|(B.indicator u) y|) := by
    funext y
    by_cases h:‖y‖≤2*r
    · rw [indicator_of_mem (show y∈A from h),
        indicator_of_notMem (show y∉B from not_lt.mpr h),abs_zero,add_zero]
    · rw [indicator_of_notMem (show y∉A from h),
        indicator_of_mem (show y∈B from lt_of_not_ge h),abs_zero,zero_add]
  have IJ : Integrable u volume := by
    rw [E]
    exact I.add J
  refine ⟨IJ,?_⟩
  change (∫ y,|u y|)≤_
  rw [absE,integral_add I.abs J.abs]
  have H0 := add_le_add near.2 far.2
  refine H0.trans_eq ?_
  change ((4*a*C)/r^2)*((4*Real.pi)*(r/2)^(2-δ)/(2-δ))+
    (a*C*(r/2)^(-1-δ))*((4*Real.pi)*(4*r))+
    (4*a*C)*((4*Real.pi)*(2*r)^(-δ)/δ)=_
  rw [show r/2=(1/2:ℝ)*r by ring,Real.mul_rpow (by norm_num : 0≤(1/2:ℝ)) rP.le,
    Real.mul_rpow (by norm_num : 0≤(1/2:ℝ)) rP.le,
    Real.mul_rpow (by norm_num : 0≤(2:ℝ)) rP.le]
  have R₂ : r^(2-δ)=(r^2)*r^(-δ) := by
    rw [sub_eq_add_neg,Real.rpow_add rP,Real.rpow_two]
  have R₁ : r^(-1-δ)=r⁻¹*r^(-δ) := by
    rw [sub_eq_add_neg,Real.rpow_add rP,Real.rpow_neg rP.le,Real.rpow_one]
  rw [R₂,R₁]
  field_simp [rP.ne',δ0.ne',show (2:ℝ)-δ≠0 by linarith only [δ1]]
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_whole_gradient_original_integral
