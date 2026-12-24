import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem horizon_generator_tube_linear_longitudinal_price
    (G : Cov2) (Ψ : E → SpaceTimeModel) (x n s : E)
    (K : SpaceTimeModel) (a da κ : ℝ)
    (hG : MetricJetAt G (Ψ x)) (hDet : (G (Ψ x)).det ≠ 0)
    (hSym : ∀ u v, chartB G (Ψ x) u v = chartB G (Ψ x) v u)
    (hΨ : ContDiffAt ℝ (1+1) Ψ x)
    (hPair : chartB G (Ψ x) (fderiv ℝ Ψ x n) K = 1)
    (hAcc : immersionA G Ψ x s = (da+a*κ) • K)
    (hRead : immersionDM G Ψ x s n s = da) :
    immersionDM G Ψ x n s s = -2*a*κ := by
  have h := immersionA_koszul (j:=Ψ) hG hDet hSym hΨ n s
  rw [hAcc,map_smul,smul_eq_mul,hPair,mul_one,hRead] at h
  linarith only [h]

end
end EMClassification
#print axioms EMClassification.horizon_generator_tube_linear_longitudinal_price
