import TOD4_GRAPH_ACTUAL_OUTER_SAME_HEIGHT_DILATION_WORDS_R2
import TOD4_SCHAUDER_ACTUAL_SMALL_HEIGHT_TRUE_LINEAR_THIRD_JET

/-! Return the small scaled height estimate to the original
Cartesian graph without changing its height or any derivative.
The linear scaled budget C/R pays precisely R^{-k} for every
true word of length k in the original coordinates. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_same_scaled_linear_height_budget_returns_native_word
    (z : SpaceModel) (R C : ℝ) (R₀ : 0<R)
    (u : SpaceModel→ℝ) (O V : Set SpaceModel) (Oo : IsOpen O) (Vo : IsOpen V)
    (m : MapsTo (actualGraphOuterDilation z R) V O) (uc : ContDiffOn ℝ ∞ u O)
    (x : SpaceModel) (X : x∈V) (I : List Ix3)
    (small : |actualGraphIteratedAxisDerivative I (fun y=>R⁻¹*u (actualGraphOuterDilation z R y)) x|≤C/R) :
    |actualGraphIteratedAxisDerivative I u (actualGraphOuterDilation z R x)|≤C/(R^I.length) := by
  have E := actualGraph_outer_same_height_axis_words_scale z R R⁻¹ u O V Oo Vo m uc I X
  rw [E,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr R₀),
    abs_of_pos (pow_pos R₀ _)] at small
  have p : 0<R^I.length := pow_pos R₀ _
  apply (le_div_iff₀ p).mpr
  have Z := mul_le_mul_of_nonneg_left small R₀.le
  let W := actualGraphIteratedAxisDerivative I u (actualGraphOuterDilation z R x)
  have K : R * (R⁻¹*R^I.length*|W|)=|W| * R^I.length := by
    calc
      _ = (R*R⁻¹)*(R^I.length*|W|) := by ring
      _ = _ := by rw [mul_inv_cancel₀ R₀.ne',one_mul,mul_comm]
  have M : R*(C/R)=C := by field_simp [R₀.ne']
  rw [K,M] at Z
  exact Z

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_scaled_linear_height_budget_returns_native_word