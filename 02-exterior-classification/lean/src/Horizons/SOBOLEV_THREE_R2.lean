import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import MODEL_FOUNDATION_R3

open MeasureTheory
namespace EMClassification
noncomputable section

/-- The precise three-dimensional 2→6 Sobolev slot used for
the C30R logarithmic energy iteration on graph bases. -/
theorem horizon_sobolev_three_smooth :
    ∃ C : NNReal, ∀ u : SpaceModel → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u 6 volume ≤ C * eLpNorm (fderiv ℝ u) 2 volume := by
  let μ : Measure SpaceModel := volume
  refine ⟨eLpNormLESNormFDerivOfEqInnerConst μ 2,?_⟩
  intro u hu hK
  have hDim : Module.finrank ℝ SpaceModel = 3 := finrank_euclideanSpace_fin
  have hh := eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hu hK
    (p:=(2:NNReal)) (p':=(6:NNReal)) (by norm_num) (by rw [hDim]; norm_num)
    (by rw [hDim]; norm_num)
  norm_cast at hh ⊢

end
end EMClassification
#print axioms EMClassification.horizon_sobolev_three_smooth
