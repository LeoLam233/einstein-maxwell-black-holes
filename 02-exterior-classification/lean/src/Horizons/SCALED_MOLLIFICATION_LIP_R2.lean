import TOD6_HORIZON_SCALED_MOLLIFICATION_R3

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

theorem horizonScaledMollification_integrable_section
    (f K : SpaceModel → ℝ) (hf : Continuous f)
    (hK : HasCompactSupport K) (hKc : Continuous K)
    (r : ℝ) (x : SpaceModel) :
    Integrable (fun z => f (x-r • z)*K z) (volume : Measure SpaceModel) := by
  have h : Continuous (fun z : SpaceModel => x-r • z) :=
    continuous_const.sub (r • ContinuousLinearMap.id ℝ SpaceModel).continuous
  exact ((hf.comp h).mul hKc).integrable_of_hasCompactSupport hK.mul_left

/-- The fixed nonnegative unit-mass kernel preserves the exact
global Lipschitz constant, independently of its radius. -/
theorem horizonScaledMollification_lipschitz
    (f K : SpaceModel → ℝ) {C : NNReal} (hf : LipschitzWith C f)
    (hK : HasCompactSupport K) (hKc : Continuous K)
    (hKPos : ∀ z, 0 ≤ K z) (hMass : (∫ z : SpaceModel, K z) = 1)
    (r : ℝ) : LipschitzWith C (horizonScaledMollification f K r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx := horizonScaledMollification_integrable_section f K hf.continuous hK hKc r x
  have hy := horizonScaledMollification_integrable_section f K hf.continuous hK hKc r y
  rw [Real.dist_eq]
  unfold horizonScaledMollification
  rw [← integral_sub hx hy]
  let D := fun z => f (x-r • z)*K z-f (y-r • z)*K z
  have hPt (z : SpaceModel) : |D z| ≤ ((C:ℝ)*dist x y)*K z := by
    dsimp [D]
    rw [← sub_mul,abs_mul,abs_of_nonneg (hKPos _),← Real.dist_eq]
    exact mul_le_mul_of_nonneg_right (by simpa only [dist_sub_right] using hf.dist_le_mul (x-r • z) (y-r • z))
      (hKPos z)
  calc
    |∫ z, D z| ≤ ∫ z, |D z| := abs_integral_le_integral_abs
    _ ≤ ∫ z, ((C:ℝ)*dist x y)*K z :=
      integral_mono (hx.sub hy).abs ((hKc.integrable_of_hasCompactSupport hK).const_mul _) hPt
    _ = (C:ℝ)*dist x y := by rw [integral_const_mul,hMass,mul_one]

theorem horizonScaledMollification_fderiv_uniform
    (f K : SpaceModel → ℝ) {C : NNReal} (hf : LipschitzWith C f)
    (hK : HasCompactSupport K) (hKc : Continuous K)
    (hKPos : ∀ z, 0 ≤ K z) (hMass : (∫ z : SpaceModel, K z) = 1)
    (r : ℝ) (x : SpaceModel) :
    ‖fderiv ℝ (horizonScaledMollification f K r) x‖ ≤ C :=
  norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (horizonScaledMollification_lipschitz f K hf hK hKc hKPos hMass r)

end
end EMClassification
#print axioms EMClassification.horizonScaledMollification_integrable_section
#print axioms EMClassification.horizonScaledMollification_lipschitz
#print axioms EMClassification.horizonScaledMollification_fderiv_uniform
