import NULL_AREA_AFFINE_PARAMETER_INTEGRAL_R4

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- Time-label product reordering of the actual determinant-one
affine ray frame, preserving restricted integrability as well as
signed and absolute integrals. -/
theorem nullArea_affineLabelTime_restrict
    (A : Set LabelPlane) (hA : MeasurableSet A) (w : LabelPlane × ℝ → ℝ) :
    let F := fun c : SpaceModel => ((rayParameterFrame.symm c).2,(rayParameterFrame.symm c).1)
    let D : Set (LabelPlane × ℝ) := A ×ˢ univ
    (IntegrableOn (w ∘ F) (F ⁻¹' D) ↔
      Integrable w ((volume : Measure LabelPlane).restrict A |>.prod volume)) ∧
    (∫ x in F ⁻¹' D, w (F x)) =
      ∫ p, w p ∂((volume : Measure LabelPlane).restrict A |>.prod volume) := by
  classical
  let e := rayParameterFrame.symm.toHomeomorph.toMeasurableEquiv
  let f : (ℝ × LabelPlane) ≃ᵐ (LabelPlane × ℝ) := MeasurableEquiv.prodComm
  let E := e.trans f
  let D : Set (LabelPlane × ℝ) := A ×ˢ univ
  have he : MeasurePreserving e := rayParameterFrame_symm_measurePreserving
  have hf : MeasurePreserving f := Measure.measurePreserving_swap
  have hE : MeasurePreserving E := hf.comp he
  have hD : MeasurableSet D := hA.prod MeasurableSet.univ
  have hED : MeasurableSet (E ⁻¹' D) := hD.preimage E.measurable
  have hM : (volume : Measure (LabelPlane × ℝ)).restrict D =
      ((volume : Measure LabelPlane).restrict A |>.prod volume) := by
    exact (Measure.restrict_prod_eq_prod_univ A).symm
  have hEq : (E ⁻¹' D).indicator (w ∘ E) = D.indicator w ∘ E := by
    funext x
    change (E ⁻¹' D).indicator (w ∘ E) x = D.indicator w (E x)
    rw [Set.indicator_apply,Set.indicator_apply]
    by_cases h : E x ∈ D
    · rw [ite_eq_left (show x ∈ E ⁻¹' D from h),ite_eq_left h]
      rfl
    · rw [ite_eq_right (show x ∉ E ⁻¹' D from h),ite_eq_right h]
  change (IntegrableOn (w ∘ E) (E ⁻¹' D) ↔ Integrable w _) ∧
    (∫ x in E ⁻¹' D, w (E x)) = ∫ p, w p ∂_
  rw [← hM]
  refine ⟨?_,?_⟩
  · change IntegrableOn (w ∘ E) (E ⁻¹' D) ↔ IntegrableOn w D
    rw [← integrable_indicator_iff hED,← integrable_indicator_iff hD,hEq]
    constructor
    · intro h
      have ht := hE.symm.integrable_comp_of_integrable h
      apply ht.congr
      exact Eventually.of_forall (fun y => by simp only [Function.comp_apply,E.apply_symm_apply])
    · exact hE.integrable_comp_of_integrable
  · rw [← integral_indicator hED,← integral_indicator hD]
    change (∫ x, (E ⁻¹' D).indicator (w ∘ E) x) = _
    rw [hEq]
    exact hE.integral_comp' (D.indicator w)

end
end EMClassification
#print axioms EMClassification.nullArea_affineLabelTime_restrict
