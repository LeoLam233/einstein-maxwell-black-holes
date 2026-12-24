import NULL_AREA_ACTUAL_BRANCH_AE_FLUX
import NULL_AREA_HORIZONTAL_BOX_FRAME_R2

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section

theorem nullArea_fluxBoxFrame_one_symm_coords (v : SpaceTimeModel) :
    let J := fluxBoxFrame 1 (by norm_num)
    (J.symm v).1 = v 0 ∧ ∀ i : Fin 3, (J.symm v).2 i = v i.succ := by
  dsimp only
  constructor
  · change 1 * v 0 = v 0
    exact one_mul _
  · intro i
    rfl

/-- Read the weighted-coordinate graph formula as the original
geometric graph covector with the physical density factored out. -/
theorem nullArea_weighted_graphDensity_read
    (b : SpaceModel → ℝ) (ρ : SpaceTimeModel → ℝ) (V : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceModel) :
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun y : SpaceModel => J (b y,y)
    let W := fun y : SpaceModel =>
      (ρ (X y) * V (X y) 0, WithLp.toLp 2 (fun i : Fin 3 => ρ (X y) * V (X y) i.succ))
    nullAreaGraphFluxDensity b 1 W x =
      nullAreaGraphFluxDensity b (ρ ∘ X) (fun y => J.symm (V (X y))) x := by
  dsimp only
  rw [nullAreaGraphFluxDensity,nullAreaGraphFluxDensity,Pi.one_apply,one_mul]
  rw [(nullArea_fluxBoxFrame_one_symm_coords _).1]
  simp_rw [(nullArea_fluxBoxFrame_one_symm_coords _).2]
  rw [mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [Function.comp_apply]
  ring

end
end EMClassification
#print axioms EMClassification.nullArea_fluxBoxFrame_one_symm_coords
#print axioms EMClassification.nullArea_weighted_graphDensity_read
