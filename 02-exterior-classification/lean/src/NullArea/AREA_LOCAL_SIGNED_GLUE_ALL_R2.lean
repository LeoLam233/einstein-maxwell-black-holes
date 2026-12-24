import NULL_AREA_LOCAL_SIGNED_GLUE_R4

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The entirely critical or empty regular branch case is included:
it gives zero graph flux and zero open-parameter integral. -/
theorem nullArea_local_signed_glue_all
    (F : SpaceModel → SpaceModel) (q : SpaceModel → ℝ)
    {R C T : Set SpaceModel} (hR : MeasurableSet R)
    (hInj : InjOn F R) (hC : MeasurableSet C) (hdisj : Disjoint R C)
    (hReg : ∀ x ∈ R, ContDiffAt ℝ (1+1) F x ∧ ContDiffAt ℝ (1+1) q x ∧
      (fderiv ℝ F x).det ≠ 0)
    (hCut : volume (F '' T) = 0) (hCrit : volume (F '' C) = 0)
    (v w : SpaceModel → ℝ) (hV : IntegrableOn v (F '' R ∪ F '' T ∪ F '' C))
    (hW0 : ∀ x ∈ C, w x = 0)
    (hPoint : ∀ (e : OpenPartialHomeomorph SpaceModel SpaceModel) (A : Set SpaceModel),
      (e : SpaceModel → SpaceModel) = F → MeasurableSet A → A ⊆ R → A ⊆ e.source →
      (∀ y ∈ F '' A, DifferentiableAt ℝ (q ∘ e.symm) y) →
      ∀ᵐ x ∂volume.restrict A, |(fderiv ℝ F x).det| * v (F x) = w x) :
    IntegrableOn w (R ∪ C) ∧
      (∫ x in R ∪ C, w x) = ∫ x in F '' R ∪ F '' T ∪ F '' C, v x := by
  by_cases h : R.Nonempty
  · exact nullArea_local_signed_glue F q hR h hInj hC hdisj hReg hCut hCrit v w hV hW0 hPoint
  · have hR0 := Set.not_nonempty_iff_eq_empty.mp h
    have hzero : w =ᵐ[volume.restrict C] (0 : SpaceModel → ℝ) := by
      filter_upwards [ae_restrict_mem hC] with x hx
      exact hW0 x hx
    have hIC : IntegrableOn w C := (integrable_zero _ _ _).congr hzero.symm
    have hZero : (∫ x in C, w x) = 0 := (integral_congr_ae hzero).trans (by simp)
    rw [hR0,empty_union,image_empty]
    refine ⟨hIC,?_⟩
    rw [(nullArea_flux_drop_null_images volume F (A:=∅) hCut hCrit v).2]
    simpa using hZero

end
end EMClassification
#print axioms EMClassification.nullArea_local_signed_glue_all
