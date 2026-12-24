import TOD6_HORIZON_ACTUAL_CORNER_PHYSICAL_CONORMAL_CONTINUOUS_AFFINE
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Arbitrary actual tangent written vectors to one continued sheet
are the range of the derivative of its own height immersion. -/
theorem other_end_actual_one_written_sheet_tangent_kernel_exact
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (z : SpaceTimeModel)
    (b : SpaceModel → ℝ) (x : SpaceModel) (hb : DifferentiableAt ℝ b x) :
    let J := fun y => z+L (b y,y)
    ∀ t : SpaceTimeModel,
      originalCornerAmbientConormal L (fderiv ℝ b x) t = 0 ↔
        ∃ y : SpaceModel, fderiv ℝ J x y = t := by
  intro J t
  have read (y : SpaceModel) : fderiv ℝ J x y = L (fderiv ℝ b x y,y) := by
    have h := (L.hasFDerivAt.comp x (hb.hasFDerivAt.prodMk (hasFDerivAt_id x))).const_add z
    have he := h.fderiv
    exact congrArg (fun A : SpaceModel →L[ℝ] SpaceTimeModel => A y) he
  constructor
  · intro ht
    let e := (L.symm t).2
    have hTime : (L.symm t).1 = fderiv ℝ b x e := by
      apply sub_eq_zero.mp
      exact ht
    refine ⟨e,?_⟩
    rw [read,←hTime]
    change L (L.symm t) = t
    exact L.apply_symm_apply t
  · rintro ⟨y,hy⟩
    rw [←hy,read]
    unfold originalCornerAmbientConormal
    simp [originalCornerCommonBoxConormal]

end
end EMClassification
#print axioms EMClassification.other_end_actual_one_written_sheet_tangent_kernel_exact