import TOD2_NORM_HARMONIC_ACTUAL_WHOLE_DISPLACEMENT_FIRST_DECAY_R3
import TOD2_NORM_HARMONIC_ACTUAL_INVERSE_SAME_RADIAL_WEIGHTS_R2

/-! First-order falloff in the final physical chart, retaining the
one real chart inverse and one four-wave displacement. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped ContDiff Topology NNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_same_four_harmonic_inverse_first_decay
    (u:Ix4→SpaceModel→ℝ) (δ C q:ℝ) (δ0:0≤δ) (C0:0≤C) (q1:q<1)
    (U0:∀i,u i 0=0) (H:∀i,ContDiff ℝ 2 (u i))
    (G:∀i:Ix4,∀j:Ix3,∀x:SpaceModel,|graphDir (endUnitAxis j) (u i) x|≤C*normHarmonicRadius x^(-δ))
    (p:ℝ≥0) (M:LipschitzWith p (normOriginalRestHarmonicSpatialDisplacement u))
    (V:Set SpaceTimeModel) (o:IsOpen V) (J:SpaceTimeModel→SpaceTimeModel)
    (S:ContDiffOn ℝ ∞ J V)
    (J0:∀x∈V,normActualRestWholeHarmonicCoordinates u (J x)=x)
    (Q:∀x∈V,‖fderiv ℝ (normActualRestWholeHarmonicDisplacement u) (J x)‖≤q) :
    ∀x∈V,
      ‖fderiv ℝ J x-ContinuousLinearMap.id ℝ SpaceTimeModel‖≤
        (C*normActualRestWholeShearBudget*(1+(p:ℝ))^δ/(1-q))*
          normHarmonicRadius (normOriginalRestDensitySpatialCL x)^(-δ) := by
  intro x X
  let U:=normActualRestWholeHarmonicDisplacement u
  let y:=J x
  let L:=normOriginalRestDensitySpatialCL
  have D (i:Ix4) : DifferentiableAt ℝ (u i) (L y) := (H i).differentiable (by decide) _
  have UD : DifferentiableAt ℝ U y := by
    unfold U normActualRestWholeHarmonicDisplacement
    have F : ContDiff ℝ 2 (fun z:SpaceTimeModel=>∑ i:Ix4,u i (L z) • eAxis i) := by
      apply ContDiff.sum
      intro i _
      exact ((H i).comp L.contDiff).smul contDiff_const
    exact F.differentiable (by decide) y
  have JD : DifferentiableAt ℝ J x := (S.contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have A := (norm_actual_same_small_written_inverse_first_differential_price U J V o x X UD JD J0 q (Q x X) q1).2.2
  have E := norm_actual_whole_displacement_first_derivative_decay u y δ C C0 D (fun i j=>G i j (L y))
  have W := norm_actual_harmonic_same_inverse_negative_power_transfer u U0 p M x y (J0 x X) δ δ0
  have C₁ : 0≤C*normActualRestWholeShearBudget := mul_nonneg C0 norm_actual_rest_whole_shear_budget_nonneg
  calc
    _≤‖fderiv ℝ U y‖/(1-q) := A
    _≤(C*normActualRestWholeShearBudget)*normHarmonicRadius (L y)^(-δ)/(1-q) :=
      div_le_div_of_nonneg_right E (sub_nonneg.mpr q1.le)
    _≤(C*normActualRestWholeShearBudget)*((1+(p:ℝ))^δ*normHarmonicRadius (L x)^(-δ))/(1-q) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left W C₁) (sub_nonneg.mpr q1.le)
    _=_ := by ring

end
end EMClassification
#print axioms EMClassification.norm_actual_same_four_harmonic_inverse_first_decay
