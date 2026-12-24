import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_FRAME_COLUMNS_INVERSE

open Set Function
namespace EMClassification
noncomputable section

abbrev OriginalGeneratorTubeParameters := ℝ × ((ℝ × ℝ) × ℝ)

def horizonTubeParameterRegroup :
    OriginalGeneratorTubeParameters ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ({ toFun := fun q => ((q.1,q.2.1.1),(q.2.1.2,q.2.2))
     invFun := fun q => (q.1.1,((q.1.2,q.2.1),q.2.2))
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
    OriginalGeneratorTubeParameters ≃ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ))).toContinuousLinearEquiv

theorem horizon_generator_original_tube_parameters_finrank :
    Module.finrank ℝ OriginalGeneratorTubeParameters = Module.finrank ℝ SpaceTimeModel := by
  change Module.finrank ℝ (ℝ × ((ℝ × ℝ) × ℝ)) = _
  simp only [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin]

theorem LightScreen.actual_original_tube_parameter_columns_equiv
    {B : ChartBilinear} {k X Y : SpaceTimeModel} (h : LightScreen B k X Y)
    (hs : ∀ u v, B u v = B v u) (hk : B k k = 0)
    {n : SpaceTimeModel} (h1 : B k n = 1) (h2 : B X n = 0) (h3 : B Y n = 0) :
    ∃ A : OriginalGeneratorTubeParameters ≃L[ℝ] SpaceTimeModel,
      ∀ a : OriginalGeneratorTubeParameters, A a =
        a.1 • k + a.2.1.1 • X + a.2.1.2 • Y + a.2.2 • n := by
  obtain ⟨F,hF⟩ := h.actual_tube_jacobian_columns_equiv hs hk h1 h2 h3
  refine ⟨horizonTubeParameterRegroup.trans F,?_⟩
  intro a
  exact hF (horizonTubeParameterRegroup a)

end
end EMClassification
#print axioms EMClassification.horizon_generator_original_tube_parameters_finrank
#print axioms EMClassification.LightScreen.actual_original_tube_parameter_columns_equiv