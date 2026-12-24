import TOD6_HORIZON_SCALED_MOLLIFICATION_LIP_R2

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Unit mass and positivity give the uniform first-order error of
the actual scaled mollifier on the original Lipschitz function. -/
theorem horizonScaledMollification_uniform_approximation
    (f K : SpaceModel → ℝ) {C : NNReal} (hf : LipschitzWith C f)
    (hK : HasCompactSupport K) (hKc : Continuous K)
    (hKPos : ∀ z, 0 ≤ K z) (hMass : (∫ z : SpaceModel, K z) = 1)
    {M r : ℝ} (hr : 0 ≤ r)
    (hK₀ : ∀ z, M < ‖z‖ → K z = 0) (x : SpaceModel) :
    |horizonScaledMollification f K r x - f x| ≤ (C:ℝ)*r*M := by
  let D := fun z : SpaceModel => (f (x-r • z)-f x)*K z
  have hInt := horizonScaledMollification_integrable_section f K hf.continuous hK hKc r x
  have hKint : Integrable K (volume : Measure SpaceModel) := hKc.integrable_of_hasCompactSupport hK
  have hc : Integrable (fun z => f x*K z) volume := hKint.const_mul _
  have hD : Integrable D volume := by
    convert hInt.sub hc using 1
    funext z
    change (f (x-r • z)-f x)*K z = f (x-r • z)*K z-f x*K z
    ring
  have hRead : horizonScaledMollification f K r x-f x = ∫ z, D z := by
    unfold horizonScaledMollification
    simp only [D,sub_mul]
    rw [integral_sub hInt hc,integral_const_mul,hMass,mul_one]
  rw [hRead]
  have hPt (z : SpaceModel) : |D z| ≤ ((C:ℝ)*r*M)*K z := by
    by_cases hz : M < ‖z‖
    · simp [D,hK₀ z hz]
    · have hB := hf.dist_le_mul (x-r • z) x
      have hzdist : dist (x-r • z) x = r*‖z‖ := by
        rw [dist_eq_norm,show x-r • z-x = -(r • z) by abel,norm_neg,norm_smul,
          Real.norm_eq_abs,abs_of_nonneg hr]
      rw [Real.dist_eq,hzdist] at hB
      have hBt : |f (x-r • z)-f x| ≤ (C:ℝ)*r*M := by
        apply hB.trans
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt hz) (mul_nonneg C.property hr)
      rw [show D z = (f (x-r • z)-f x)*K z from rfl,abs_mul,abs_of_nonneg (hKPos z)]
      exact mul_le_mul_of_nonneg_right hBt (hKPos z)
  calc
    |∫ z, D z| ≤ ∫ z, |D z| := abs_integral_le_integral_abs
    _ ≤ ∫ z, ((C:ℝ)*r*M)*K z := integral_mono hD.abs (hKint.const_mul _) hPt
    _ = _ := by rw [integral_const_mul,hMass,mul_one]

theorem horizonScaledMollification_uniform_value
    (f K : SpaceModel → ℝ) (hf : Continuous f)
    (hK : HasCompactSupport K) (hKc : Continuous K)
    (hKPos : ∀ z, 0 ≤ K z) (hMass : (∫ z : SpaceModel, K z) = 1)
    {M : ℝ} (hM : ∀ z, |f z| ≤ M) (r : ℝ) (x : SpaceModel) :
    |horizonScaledMollification f K r x| ≤ M := by
  have hInt := horizonScaledMollification_integrable_section f K hf hK hKc r x
  have hKint : Integrable K (volume : Measure SpaceModel) := hKc.integrable_of_hasCompactSupport hK
  unfold horizonScaledMollification
  calc
    |∫ z : SpaceModel, f (x-r • z)*K z| ≤ ∫ z, |f (x-r • z)*K z| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z, M*K z := integral_mono hInt.abs (hKint.const_mul _) (fun z => by
      rw [abs_mul,abs_of_nonneg (hKPos z)]
      exact mul_le_mul_of_nonneg_right (hM _) (hKPos z))
    _ = M := by rw [integral_const_mul,hMass,mul_one]

end
end EMClassification
#print axioms EMClassification.horizonScaledMollification_uniform_approximation
#print axioms EMClassification.horizonScaledMollification_uniform_value