import TOD2_NORM_RADIAL_FINAL_POSITIVE_R2
import TOD2_NORM_LIFT_UNIFORM_R4
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The Banach parameter type carries a max norm, but the C30R
radial weights use the actual Euclidean planar radius. This module
keeps them separate and identifies the very same radial weight
used by the final positive integral. -/
namespace EMClassification
open Set Filter Function MeasureTheory
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 3480

def normOriginalPlanarRadius (x : NormPlane) : ℝ := Real.sqrt (x.1^2+x.2^2)

theorem norm_original_planar_radius_scale (x : NormPlane) (s : ℝ) (hs : 0≤s) :
    normOriginalPlanarRadius (s • x)=s*normOriginalPlanarRadius x := by
  unfold normOriginalPlanarRadius
  change Real.sqrt ((s*x.1)^2+(s*x.2)^2)=_
  rw [show (s*x.1)^2+(s*x.2)^2=s^2*(x.1^2+x.2^2) by ring,
    Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs]

theorem norm_original_transverse_radius_rescale (Z : ℝ) (x : NormPlane) (s : ℝ) :
    normTransverseRadius Z (s • x)=normLiftRadius Z (s*normOriginalPlanarRadius x) := by
  unfold normTransverseRadius normLiftRadius normOriginalPlanarRadius
  change Real.sqrt (Z^2+(s*x.1)^2+(s*x.2)^2)=_
  congr 1
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0≤x.1^2+x.2^2)]
  ring

theorem norm_original_transverse_radius_ge_scaled_end (Z : ℝ) (x : NormPlane) (s : ℝ)
    (hs : 0≤s) (h₁ : s≤1) :
    s*normTransverseRadius Z x≤normTransverseRadius Z (s • x) := by
  have θ : s^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (add_nonneg hs zero_le_one)]
  unfold normTransverseRadius
  conv_lhs => rw [←Real.sqrt_sq hs,←Real.sqrt_mul (sq_nonneg s)]
  apply Real.sqrt_le_sqrt
  change s^2*(Z^2+x.1^2+x.2^2)≤Z^2+(s*x.1)^2+(s*x.2)^2
  nlinarith only [mul_nonneg (sub_nonneg.mpr θ) (sq_nonneg Z)]

theorem norm_original_transverse_physical_radial_strip
    (Z : ℝ) (x : NormPlane) (s y : ℝ)
    (h : |y|≤normTransverseRadius Z (s • x)/2) :
    normTransverseRadius Z (s • x)/2≤normTransverseRadius (Z+y) (s • x) ∧
    normTransverseRadius (Z+y) (s • x)≤(3/2)*normTransverseRadius Z (s • x) := by
  rw [norm_original_transverse_radius_rescale] at h
  rw [norm_original_transverse_radius_rescale,norm_original_transverse_radius_rescale]
  exact norm_lift_radius_bootstrap h

end
end EMClassification
#print axioms EMClassification.norm_original_planar_radius_scale
#print axioms EMClassification.norm_original_transverse_radius_rescale
#print axioms EMClassification.norm_original_transverse_radius_ge_scaled_end
#print axioms EMClassification.norm_original_transverse_physical_radial_strip
