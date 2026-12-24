import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_DISPLACEMENT_SECOND_DECAY_R3
import TOD2_NORM_HARMONIC_ACTUAL_SAME_PHYSICAL_INVERSE_FIRST_DECAY_R4
import TOD2_NORM_HARMONIC_ACTUAL_SAME_INVERSE_SECOND_DIFFERENTIAL_R2
import TOD2_NORM_HARMONIC_ACTUAL_PHYSICAL_REST_FOUR_SMOOTH_WAVES_R2

/-! Uniform two actual inverse jets attached to the same four anchored
harmonic waves. Their input is the derivative price already returned in
the genuine Newton construction, not a regularity premise on the inverse. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped ContDiff Topology BigOperators NNReal
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel

theorem norm_actual_same_small_harmonic_inverse_has_two_weighted_jets
    (u:Ix4→SpaceModel→ℝ) (δ C:ℝ) (δ0:0≤δ) (C0:0≤C)
    (U0:∀i,u i 0=0) (H:∀i,ContDiff ℝ 2 (u i))
    (G:∀i:Ix4,∀j:Ix3,∀x:SpaceModel,|graphDir (endUnitAxis j) (u i) x|≤C*normHarmonicRadius x^(-δ))
    (HH:∀i:Ix4,∀j k:Ix3,∀x:SpaceModel,
      |graphDir (endUnitAxis j) (graphDir (endUnitAxis k) (u i)) x|≤C*normHarmonicRadius x^(-(1+δ)))
    (V:Set X) (o:IsOpen V) (J:X→X)
    (S:ContDiffOn ℝ ∞ J V)
    (I:∀x∈V,normActualRestWholeHarmonicCoordinates u (J x)=x)
    (small:C*normActualRestWholeShearBudget<1) :
    ∃ p:ℝ≥0,∃ q K D:ℝ, q<1 ∧ 0≤K ∧ 0≤D ∧
      LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u) ∧
      ∀x∈V,
        ‖fderiv ℝ J x‖≤(1-q)⁻¹ ∧
        ‖fderiv ℝ J x-ContinuousLinearMap.id ℝ X‖≤K*normHarmonicRadius (normOriginalRestDensitySpatialCL x)^(-δ) ∧
        ‖fderiv ℝ (fderiv ℝ J) x‖≤D*normHarmonicRadius (normOriginalRestDensitySpatialCL x)^(-δ-1) := by
  let q:=C*normActualRestWholeShearBudget
  let p:ℝ≥0:=⟨C*normOriginalRestShearBudget,mul_nonneg C0 norm_original_rest_shear_budget_nonneg⟩
  let K:=C*normActualRestWholeShearBudget*(1+(p:ℝ))^δ/(1-q)
  let D:=C*normActualWholeShearHessianBudget*(1+(p:ℝ))^(1+δ)/(1-q)^3
  have q1 : q<1 := small
  have q0 : 0≤q := mul_nonneg C0 norm_actual_rest_whole_shear_budget_nonneg
  have qP : 0<1-q := sub_pos.mpr q1
  have B0 := norm_actual_whole_shear_hessian_budget_nonneg
  have K0 : 0≤K := by unfold K;positivity
  have D0 : 0≤D := by unfold D;positivity
  have M : LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u) :=
    norm_actual_original_rest_correction_vector_small_lipschitz u δ C δ0 C0 H (fun i=>G i.succ)
  have L := norm_actual_rest_whole_harmonic_displacement_small_lipschitz u δ C δ0 C0 H G
  have Q (x:X) : ‖fderiv ℝ (normActualRestWholeHarmonicDisplacement u) (J x)‖≤q :=
    norm_fderiv_le_of_lipschitz ℝ L
  have U := norm_actual_whole_displacement_is_smooth_two u H
  refine ⟨p,q,K,D,q1,K0,D0,M,?_⟩
  intro x hx
  have Jx := (S.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)
  have J₂ : ContDiffOn ℝ 2 J V := S.of_le (by simp)
  have A₀ := (norm_actual_same_small_written_inverse_first_differential_price
    (normActualRestWholeHarmonicDisplacement u) J V o x hx (U.differentiable (by decide) _) Jx I q (Q x) q1).2.1
  have J₁ := norm_actual_same_four_harmonic_inverse_first_decay u δ C q δ0 C0 q1 U0 H G p M V o J S I
    (fun x _=>Q x) x hx
  have J₂₀ := norm_actual_same_inverse_second_differential_bound (normActualRestWholeHarmonicDisplacement u)
    J V o x hx U J₂ I q (Q x) q1
  let Y:=normOriginalRestDensitySpatialCL
  have E := norm_actual_whole_displacement_second_derivative_decay u H (J x) (1+δ) C C0
    (fun i j k=>HH i j k (Y (J x)))
  have W := norm_actual_harmonic_same_inverse_negative_power_transfer u U0 p M x (J x) (I x hx) (1+δ) (by linarith)
  have C₁ : 0≤C*normActualWholeShearHessianBudget := mul_nonneg C0 B0
  refine ⟨A₀,J₁,?_⟩
  calc
    _≤‖fderiv ℝ (fderiv ℝ (normActualRestWholeHarmonicDisplacement u)) (J x)‖/(1-q)^3 := J₂₀
    _≤(C*normActualWholeShearHessianBudget)*normHarmonicRadius (Y (J x))^(-(1+δ))/(1-q)^3 :=
      div_le_div_of_nonneg_right E (pow_nonneg qP.le _)
    _≤(C*normActualWholeShearHessianBudget)*((1+(p:ℝ))^(1+δ)*normHarmonicRadius (Y x)^(-(1+δ)))/(1-q)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left W C₁) (pow_nonneg qP.le _)
    _=_ := by rw [show -(1+δ)= -δ-1 by ring]; unfold D Y; ring

end
end EMClassification
#print axioms EMClassification.norm_actual_same_small_harmonic_inverse_has_two_weighted_jets

