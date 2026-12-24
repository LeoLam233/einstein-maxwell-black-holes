import NULL_AREA_ACTUAL_BRANCH_AE_FLUX

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section

theorem nullArea_base_sum_smul_writtenAxis (v : SpaceModel) :
    (∑ i : Fin 3, v i • nullAreaWrittenAxis i) = v := by
  let Q := EuclideanSpace.basisFun (Fin 3) ℝ
  have h : ∀ i : Fin 3, Q i = nullAreaWrittenAxis i := by
    intro i
    change EuclideanSpace.basisFun (Fin 3) ℝ i = nullAreaWrittenAxis i
    rw [EuclideanSpace.basisFun_apply]
    rfl
  simp_rw [← h]
  exact Q.toBasis.sum_repr v

/-- Read the Euclidean branch normal as the same vertical-minus-three
horizontal expression integrated in the divergence calculation. -/
theorem nullArea_graphFluxDensity_linear_read (b ρ : SpaceModel → ℝ)
    (V : SpaceModel → ℝ × SpaceModel) (x : SpaceModel) :
    nullAreaGraphFluxDensity b ρ V x =
      ρ x * ((V x).1 - fderiv ℝ b x (V x).2) := by
  unfold nullAreaGraphFluxDensity
  have he := congrArg (fderiv ℝ b x) (nullArea_base_sum_smul_writtenAxis (V x).2)
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm ((V x).2 _)] at he
  rw [he]

end
end EMClassification
#print axioms EMClassification.nullArea_base_sum_smul_writtenAxis
#print axioms EMClassification.nullArea_graphFluxDensity_linear_read
