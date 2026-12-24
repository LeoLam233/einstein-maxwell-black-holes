import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL
import Mathlib.Tactic.Ring

open Set Filter Function
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- The physical written gradient is formed with the inverse of
the same coordinate tensor that occurs in the EM equation. -/
def chartGradient (G : Cov2) (φ : SpaceTimeModel → ℝ)
    (x : SpaceTimeModel) : SpaceTimeModel :=
  WithLp.toLp 2 ((G x)⁻¹.mulVec (fun i => chartPartial φ x i))

theorem chartGradient_pair (G : Cov2) (φ : SpaceTimeModel → ℝ)
    (x k : SpaceTimeModel) (hG : IsUnit (G x).det) :
    chartB G x k (chartGradient G φ x) = fderiv ℝ φ x k := by
  let P := fun i => chartPartial φ x i
  let Q := (G x)⁻¹.mulVec P
  have hread : (G x).mulVec Q = P := by
    dsimp only [Q]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hG,Matrix.one_mulVec]
  calc
    chartB G x k (chartGradient G φ x) = ∑ i, k i * ((G x).mulVec Q) i := by
      rw [chartB_eval]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ j, G x i j * (k i * Q j)) = k i * ((G x).mulVec Q) i
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, k i * chartPartial φ x i := by rw [hread]
    _ = fderiv ℝ φ x k := by
      conv_rhs => rw [← sum_smul_eAxis k]
      simp only [map_sum,map_smul,smul_eq_mul,chartPartial]

theorem chartGradient_ray_test_jet {G : Cov2} {φ : SpaceTimeModel → ℝ}
    {X : ℝ → SpaceTimeModel} {s : ℝ} {k : SpaceTimeModel}
    (hφ : DifferentiableAt ℝ φ (X s)) (hX : HasDerivAt X k s)
    (hG : IsUnit (G (X s)).det) :
    HasDerivAt (φ ∘ X) (chartB G (X s) k (chartGradient G φ (X s))) s := by
  rw [chartGradient_pair _ _ _ _ hG]
  exact hφ.hasFDerivAt.comp_hasDerivAt s hX

end
end EMClassification

#print axioms EMClassification.chartGradient_pair
#print axioms EMClassification.chartGradient_ray_test_jet
